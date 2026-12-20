export SOURCE_DATE_EPOCH = 1767225600
export FORCE_SOURCE_DATE = 1

TEXSHELL ?= nix develop .\#manuscript --command
LATEXMK ?= $(TEXSHELL) latexmk
LATEXMK_FLAGS ?= -xelatex -interaction=nonstopmode -halt-on-error
PYTHON ?= nix develop .\#manuscript --command python3
UVPY ?= uv run --no-project --with sympy==1.14.0 python -I
UVNP ?= uv run --no-project --with numpy==2.5.4 python -I
GP ?= nix shell nixpkgs\#pari --command gp -q -f
SOURCE := icosahedral_cubic_pencil.tex

.PHONY: all check evidence hashes manuscript warnings clean distclean

all: manuscript

check: hashes evidence manuscript warnings

hashes:
	cd verification && for d in dictionary theorem-a modular klein universal-section prime11; do (cd $$d && sha256sum -c --quiet SHA256SUMS) || exit 1; done
	sha256sum -c --quiet verification/SHA256SUMS
	grep -qF "$$(sha256sum verification/SHA256SUMS | cut -d' ' -f1)" $(SOURCE)

evidence:
	cd verification/dictionary && $(UVPY) dictionary.py --check
	cd verification/theorem-a && $(UVPY) theorem_a.py --check
	cd verification/theorem-a && $(UVPY) check_modp.py | cmp - check_modp.json
	cd verification/modular && for f in modular fermat lattice cm27; do $(UVPY) $$f.py | cmp - $$f.json || exit 1; done
	cd verification/modular && $(UVPY) reconstruct.py --h 1 3 27 --limit 17 --count 4965 | cmp - reconstruct.json
	cd verification/modular && $(UVNP) pointcount.py | cmp - pointcount.json
	cd verification/klein && $(UVPY) klein.py | cmp - klein.json
	cd verification/klein && $(UVNP) klein_count.py | cmp - klein_count.json
	cd verification/universal-section && $(GP) sections.gp < /dev/null | cmp - sections.out
	cd verification/universal-section && $(GP) generic.gp < /dev/null | cmp - generic.out
	cd verification/universal-section && $(GP) specialize.gp < /dev/null 2>/dev/null | cmp - specialize.out
	cd verification/prime11 && python3 -I prime11.py --check

manuscript: $(SOURCE) clebsch-series-coda.tex
	$(LATEXMK) $(LATEXMK_FLAGS) $(SOURCE)

warnings: manuscript
	@if grep -En 'Overfull|Underfull|LaTeX Warning|Package .* Warning|undefined references|Citation .* undefined' icosahedral_cubic_pencil.log; then \
		exit 1; \
	fi

clean:
	$(LATEXMK) -c $(SOURCE)

distclean:
	$(LATEXMK) -C $(SOURCE)
