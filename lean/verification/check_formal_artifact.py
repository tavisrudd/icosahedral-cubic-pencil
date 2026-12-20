#!/usr/bin/env python3
"""Check the static trust boundary of the Lean companion to the icosahedral cubic pencil.

Two modes:

    python3 verification/check_formal_artifact.py --source-only
    python3 verification/check_formal_artifact.py --axiom-log AXIOM_AUDIT_STDOUT

The source-only mode checks the Lean sources, the claim map and the expected
axiom list against each other and against the manuscript.  The axiom-log mode
additionally parses the captured standard output of the axiom-audit module and
requires it to equal the expected axiom list exactly.

Two kinds of manuscript statement need a rule of their own:

* Each introduction theorem restates later results and is followed by a sentence
  "This is ..." or "This combines ..." that cites them.  Its row lists them in
  `restates` and registers no terminals.  The checker requires that list to
  equal the labels cited by `\\ref` in the sentence, and the row's coverage to
  be the one that follows from the rows it lists.
* Mathematical assertions in running prose are recorded as `prose_claims` rows.
  Each row carries a verbatim manuscript passage as its anchor.  The anchor must
  occur exactly once in the manuscript, after comments are removed and
  whitespace is normalized, and its digest must match the recorded one, so the
  check fails as soon as the passage is edited or removed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SOURCE_ROOT = ROOT / "TavisRuddFiniteGeom"
CLAIMS = ROOT / "verification" / "claims.json"
EXPECTED_AXIOMS = ROOT / "verification" / "expected_axioms.txt"
MANUSCRIPT = ROOT.parent / "icosahedral_cubic_pencil.tex"
AXIOM_AUDIT = (
    SOURCE_ROOT / "Papers" / "IcosahedralCubicPencil" / "Verification" / "AxiomAudit.lean"
)
LEAN_README = ROOT / "README.md"
SCHEMA = "icosahedral-cubic-pencil-lean-claims-v1"

FORBIDDEN = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "project axiom": re.compile(r"(?m)^\s*axiom\s+"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "implemented_by": re.compile(r"\bimplemented_by\b"),
    "extern": re.compile(r"@\[extern"),
    "opaque declaration": re.compile(r"(?m)^\s*opaque\s+"),
    "kernel skipping": re.compile(r"\bdebug\.skipKernelTC\b"),
    "reduceBool": re.compile(r"\bLean\.ofReduceBool\b|\bofReduceBool\b"),
    "task identifier": re.compile(r"\bC[0-9]{2,}\b"),
}

# The series standard admits only Lean's three standard axioms.
ADMISSIBLE_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

THEOREM_ENVIRONMENTS = ("theorem", "proposition", "lemma", "corollary", "definition")
ALLOWED_COVERAGE = {"absent", "fragment", "conditional_deduction", "complete"}
ROW_FIELDS = ("objects", "hypotheses", "conclusion", "cautions")


def fail(message: str) -> None:
    print(f"ERROR: {message}", file=sys.stderr)
    raise SystemExit(1)


def normalized(text: str) -> str:
    return " ".join(text.split())


def manuscript_text() -> str:
    """The manuscript with comments removed."""
    return re.sub(r"(?<!\\)%.*", "", MANUSCRIPT.read_text(encoding="utf-8"))


def manuscript_environments(text: str) -> dict[str, str]:
    """Map each theorem-like manuscript environment's semantic label to its body."""
    environments: dict[str, str] = {}
    pattern = re.compile(
        r"\\begin\{(" + "|".join(THEOREM_ENVIRONMENTS) + r")\}"
        r"(?:\[[^\]]*\])?(.*?)\\end\{\1\}",
        re.DOTALL,
    )
    for match in pattern.finditer(text):
        found = re.findall(r"\\label\{((?:thm|prop|lem|cor|def):[^}]+)\}", match.group(2))
        if len(found) != 1:
            fail(f"a {match.group(1)} environment has {len(found)} semantic labels")
        label = found[0]
        if label in environments:
            fail(f"duplicate manuscript label {label}")
        environments[label] = match.group(2)
    return environments


def manuscript_restatements(text: str) -> dict[str, list[str]]:
    """Map each restating theorem to the labels cited by the sentence after it.

    Only commands with one braced argument may stand between the end of the
    environment and the sentence "This is ..." or "This combines ...".
    """
    restatements: dict[str, list[str]] = {}
    sentence = re.compile(
        r"\\end\{theorem\}\s*(?:\\[A-Za-z]+\{[^}]*\}\s*)*"
        r"\\noindent\s+This\s+(?:is|combines)\s+([^.]*)\."
    )
    for match in sentence.finditer(text):
        statement = text[text.rindex(r"\begin{theorem}", 0, match.start()):match.start()]
        label = re.findall(r"\\label\{(thm:[^}]+)\}", statement)[0]
        restatements[label] = re.findall(r"\\ref\{([^}]+)\}", match.group(1))
    return restatements


def restated_coverage(coverages: set[str]) -> str:
    """The coverage of a restatement, from the coverages of what it restates."""
    return next(iter(coverages)) if len(coverages) == 1 else "fragment"


def statement_digest(body: str) -> str:
    """Digest of a manuscript statement or anchor, ignoring layout."""
    return hashlib.sha256(normalized(body).encode("utf-8")).hexdigest()


def reviewer_sources(manifest: dict[str, object]) -> tuple[Path, ...]:
    """Resolve the declared reviewer modules inside this package."""
    modules = manifest.get("reviewer_modules")
    if not isinstance(modules, list) or not modules or not all(isinstance(x, str) for x in modules):
        fail("claim map declares no reviewer module list")
    if len(modules) != len(set(modules)):
        fail("claim map repeats a reviewer module")
    result = tuple(ROOT / (module.replace(".", "/") + ".lean") for module in modules)
    for source in result:
        if not source.is_relative_to(SOURCE_ROOT) or not source.is_file():
            fail(f"reviewer module does not resolve inside the package: {source}")
    aggregator = manifest.get("reviewer_module")
    if not isinstance(aggregator, str) or not aggregator:
        fail("claim map declares no reviewer aggregator")
    aggregator_source = ROOT / (aggregator.replace(".", "/") + ".lean")
    if not aggregator_source.is_file():
        fail("reviewer aggregator does not resolve inside the package")
    aggregator_text = aggregator_source.read_text(encoding="utf-8")
    for module in modules:
        if f"import {module}" not in aggregator_text:
            fail(f"reviewer aggregator does not import {module}")
    return result


def terminal_signatures(interface_sources: tuple[Path, ...]) -> dict[str, str]:
    """The statement text of each reviewer terminal, by name.

    A terminal's signature runs from its declaration keyword to the assignment
    that opens its proof; the docstring above it is excluded, so a prose
    improvement does not read as a change of statement.
    """
    signatures: dict[str, str] = {}
    for source in interface_sources:
        current: str | None = None
        collected: list[str] = []
        for line in source.read_text(encoding="utf-8").splitlines():
            opening = re.match(r"^(?:noncomputable\s+)?(?:theorem|def)\s+([A-Za-z0-9_']+)", line)
            if opening:
                current = opening.group(1)
                collected = [line]
                if ":=" in line:
                    signatures[current] = normalized(" ".join(collected))
                    current = None
                continue
            if current is not None:
                collected.append(line)
                if ":=" in line:
                    signatures[current] = normalized(" ".join(collected))
                    current = None
    return signatures


def terminal_digest(declarations: list[str], signatures: dict[str, str], namespace: str) -> str:
    """Digest of the statements of one row's terminals, in the recorded order."""
    payload = []
    for declaration in declarations:
        name = declaration[len(namespace) + 1:]
        if name not in signatures:
            fail(f"no signature found for terminal {declaration}")
        payload.append(signatures[name])
    return hashlib.sha256("\n".join(payload).encode("utf-8")).hexdigest()


def check_public_docstrings(source: Path, text: str) -> None:
    lines = text.splitlines()
    declaration = re.compile(
        r"^(?:noncomputable\s+)?(?:theorem|lemma|def|structure|inductive|class|abbrev)\s+"
        r"([A-Za-z0-9_'.]+)"
    )
    comment_depth = 0
    for index, line in enumerate(lines):
        if comment_depth:
            comment_depth += line.count("/-") - line.count("-/")
            continue
        if line.lstrip().startswith("--"):
            continue
        opening_comments = line.count("/-")
        closing_comments = line.count("-/")
        if opening_comments > closing_comments:
            comment_depth += opening_comments - closing_comments
            continue
        match = declaration.match(line)
        if match is None:
            continue
        previous = index - 1
        while previous >= 0 and (
            not lines[previous].strip() or lines[previous].lstrip().startswith("@[")
        ):
            previous -= 1
        if previous < 0 or not lines[previous].rstrip().endswith("-/"):
            fail(
                f"{source.relative_to(ROOT)}:{index + 1} public declaration "
                f"{match.group(1)} has no immediately preceding docstring"
            )
        opening = previous
        while opening >= 0 and "/--" not in lines[opening]:
            opening -= 1
        if opening < 0:
            fail(
                f"{source.relative_to(ROOT)}:{index + 1} public declaration "
                f"{match.group(1)} has a non-doc comment"
            )


def expected_axioms() -> dict[str, tuple[str, ...]]:
    result: dict[str, tuple[str, ...]] = {}
    for line_number, raw in enumerate(EXPECTED_AXIOMS.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if ":" not in line:
            fail(f"expected_axioms.txt:{line_number} has no colon")
        declaration, payload = (part.strip() for part in line.split(":", 1))
        if declaration in result:
            fail(f"duplicate expected-axiom row for {declaration}")
        axioms = () if payload == "none" else tuple(
            part.strip() for part in payload.split(",") if part.strip()
        )
        inadmissible = set(axioms) - ADMISSIBLE_AXIOMS
        if inadmissible:
            fail(f"{declaration} expects inadmissible axioms {sorted(inadmissible)}")
        result[declaration] = axioms
    return result


def observed_axioms(path: Path) -> dict[str, tuple[str, ...]]:
    text = path.read_text(encoding="utf-8")
    result: dict[str, tuple[str, ...]] = {}
    pattern = re.compile(
        r"'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        re.DOTALL,
    )
    for match in pattern.finditer(text):
        declaration = match.group(1)
        payload = match.group(3)
        axioms = () if payload is None else tuple(
            part.strip() for part in payload.replace("\n", " ").split(",") if part.strip()
        )
        if declaration in result:
            fail(f"axiom log repeats {declaration}")
        result[declaration] = axioms
    return result


def check_row(identifier: str, row: dict, terminals: set[str], registered: set[str]) -> None:
    coverage = row.get("coverage")
    if coverage not in ALLOWED_COVERAGE:
        fail(f"invalid coverage for {identifier}")
    for field in ROW_FIELDS:
        if not isinstance(row.get(field), str) or not row[field].strip():
            fail(f"{identifier} has no nonempty {field}")
    declarations = row.get("declarations")
    if not isinstance(declarations, list):
        fail(f"{identifier} has no declaration list")
    if coverage == "absent" and declarations:
        fail(f"absent claim {identifier} registers declarations")
    if "restates" in row:
        if declarations:
            fail(f"restatement {identifier} registers declarations")
    elif coverage != "absent" and not declarations:
        fail(f"covered claim {identifier} registers no declarations")
    for declaration in declarations:
        if declaration not in terminals:
            fail(f"unresolved declaration {declaration}")
        if declaration in registered:
            fail(f"terminal registered more than once: {declaration}")
        registered.add(declaration)


def check_terminal_digest(identifier: str, row: dict, signatures: dict[str, str],
                          namespace: str) -> None:
    if not row["declarations"]:
        if row.get("terminal_digest") is not None:
            fail(f"claim {identifier} has no terminals but records a terminal digest")
        return
    recorded = row.get("terminal_digest")
    current = terminal_digest(row["declarations"], signatures, namespace)
    if recorded != current:
        fail(
            f"the terminals of {identifier} have changed since its claim-map row was "
            f"reviewed: recorded {recorded}, current {current}"
        )


def main() -> None:
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--source-only", action="store_true")
    mode.add_argument("--axiom-log", type=Path)
    args = parser.parse_args()

    manifest = json.loads(CLAIMS.read_text(encoding="utf-8"))
    if manifest.get("schema") != SCHEMA:
        fail("unexpected claims schema")
    interface_sources = reviewer_sources(manifest)
    namespace = manifest.get("terminal_namespace")
    if namespace != "TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil":
        fail("unexpected terminal namespace")

    sources = sorted(SOURCE_ROOT.rglob("*.lean"))
    if not sources:
        fail("no Lean sources found")
    for source in sources:
        text = source.read_text(encoding="utf-8")
        for label, pattern in FORBIDDEN.items():
            if pattern.search(text):
                fail(f"{source.relative_to(ROOT)} contains forbidden {label}")
        check_public_docstrings(source, text)

    interface_text = "\n".join(source.read_text(encoding="utf-8") for source in interface_sources)
    terminals = {
        f"{namespace}.{match.group(1)}"
        for match in re.finditer(
            r"(?m)^(?:noncomputable\s+)?(?:theorem|def)\s+([A-Za-z0-9_']+)", interface_text
        )
    }
    audited = set(
        re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", AXIOM_AUDIT.read_text(encoding="utf-8"))
    )
    if audited != terminals:
        fail(
            "axiom audit terminal mismatch: "
            f"missing={sorted(terminals - audited)} extra={sorted(audited - terminals)}"
        )

    text = manuscript_text()
    environments = manuscript_environments(text)
    claims = manifest.get("claims", [])
    labels = [claim.get("manuscript_label") for claim in claims]
    if len(labels) != len(set(labels)):
        fail("duplicate manuscript labels in claim map")
    if set(labels) != set(environments):
        fail(
            "manuscript claim-map mismatch: "
            f"missing={sorted(set(environments) - set(labels))} "
            f"extra={sorted(set(labels) - set(environments))}"
        )

    restatements = manuscript_restatements(text)
    recorded_restatements = {
        claim["manuscript_label"]: claim["restates"] for claim in claims if "restates" in claim
    }
    if recorded_restatements != restatements:
        fail(
            f"restatement mismatch: manuscript={restatements} recorded={recorded_restatements}"
        )
    coverages = {claim["manuscript_label"]: claim.get("coverage") for claim in claims}
    for label, targets in restatements.items():
        if not targets:
            fail(f"restatement {label} cites no numbered statement")
        for target in targets:
            if target not in environments or target in restatements:
                fail(f"restatement {label} does not cite a later result: {target}")
        implied = restated_coverage({coverages[target] for target in targets})
        if coverages[label] != implied:
            fail(f"restatement {label} records coverage {coverages[label]}, expected {implied}")

    flat = normalized(text)
    prose_claims = manifest.get("prose_claims", [])
    if any("restates" in claim for claim in prose_claims):
        fail("a prose claim cannot be recorded as a restatement")
    identifiers = [claim.get("claim_id") for claim in prose_claims]
    if len(identifiers) != len(set(identifiers)) or not all(
        isinstance(identifier, str) and identifier for identifier in identifiers
    ):
        fail("prose claims need distinct nonempty identifiers")
    for claim in prose_claims:
        anchor = claim.get("anchor")
        if not isinstance(anchor, str) or not anchor.strip():
            fail(f"prose claim {claim['claim_id']} has no anchor")
        occurrences = flat.count(normalized(anchor))
        if occurrences != 1:
            fail(f"prose claim {claim['claim_id']} anchor occurs {occurrences} times")
        if claim.get("statement_digest") != statement_digest(anchor):
            fail(f"prose claim {claim['claim_id']} anchor digest is stale")

    registered: set[str] = set()
    for claim in claims:
        label = claim["manuscript_label"]
        check_row(label, claim, terminals, registered)
        current_statement = statement_digest(environments[label])
        if claim.get("statement_digest") != current_statement:
            fail(
                f"the statement of {label} has changed since its claim-map row was "
                f"reviewed: recorded {claim.get('statement_digest')}, current {current_statement}"
            )
    for claim in prose_claims:
        check_row(claim["claim_id"], claim, terminals, registered)

    signatures = terminal_signatures(interface_sources)
    for claim in claims:
        check_terminal_digest(claim["manuscript_label"], claim, signatures, namespace)
    for claim in prose_claims:
        check_terminal_digest(claim["claim_id"], claim, signatures, namespace)

    machinery = manifest.get("machinery")
    if not isinstance(machinery, list):
        fail("claim map has no machinery list")
    for entry in machinery:
        declaration = entry.get("declaration")
        if declaration not in terminals:
            fail(f"unresolved machinery declaration {declaration}")
        if declaration in registered:
            fail(f"terminal registered more than once: {declaration}")
        if not isinstance(entry.get("reason"), str) or not entry["reason"].strip():
            fail(f"machinery declaration {declaration} has no nonempty reason")
        recorded = entry.get("terminal_digest")
        if recorded != terminal_digest([declaration], signatures, namespace):
            fail(f"the statement of machinery terminal {declaration} has changed")
        registered.add(declaration)
    if registered != terminals:
        fail(
            "claim-map terminal mismatch: "
            f"missing={sorted(terminals - registered)} extra={sorted(registered - terminals)}"
        )

    expected = expected_axioms()
    if set(expected) != terminals:
        fail(
            "expected-axiom terminal mismatch: "
            f"missing={sorted(terminals - set(expected))} extra={sorted(set(expected) - terminals)}"
        )
    if args.axiom_log is not None:
        observed = observed_axioms(args.axiom_log)
        if observed != expected:
            fail(f"axiom output mismatch: expected={expected} observed={observed}")

    every_row = claims + prose_claims
    counts = {
        coverage: sum(row["coverage"] == coverage for row in every_row)
        for coverage in sorted(ALLOWED_COVERAGE)
    }
    snapshot = (
        f"Checked coverage snapshot: {len(claims)} environment claims and "
        f"{len(prose_claims)} prose claims; {counts['absent']} absent; "
        f"{counts['fragment']} fragmentary; {counts['conditional_deduction']} conditional; "
        f"{counts['complete']} complete; {len(terminals)} reviewer terminals, of which "
        f"{len(machinery)} are machinery serving no current manuscript claim."
    )
    if snapshot not in normalized(LEAN_README.read_text(encoding="utf-8")):
        fail(f"README.md has a stale or missing checked coverage snapshot; expected: {snapshot}")
    mode_name = "axiom-log" if args.axiom_log is not None else "source-only"
    print(
        f"PASS mode={mode_name} sources={len(sources)} terminals={len(terminals)} "
        f"environment_claims={len(claims)} prose_claims={len(prose_claims)} "
        f"machinery={len(machinery)} coverage={counts}"
    )


if __name__ == "__main__":
    main()
