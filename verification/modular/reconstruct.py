"""Find one prime separating a finite list of pencil members over Q."""
import argparse
from fractions import Fraction
from itertools import combinations_with_replacement
import json
from math import gcd

from sympy import Poly, primerange, symbols


def smooth(h, p):
    """Degree-six Jacobian criterion on the five independent coordinates."""
    x = symbols("x0:5")
    y = x + (-sum(x),)
    orbit = ((0, 1, 3), (0, 1, 5), (0, 2, 3), (0, 2, 4), (0, 4, 5),
             (1, 2, 4), (1, 2, 5), (1, 3, 4), (2, 3, 5), (3, 4, 5))
    cubic = (h-1)*sum(t**3 for t in y) + 6*sum(y[i]*y[j]*y[k] for i, j, k in orbit)
    pivots = {}
    for t in x:
        quad = Poly(cubic.diff(t), *x, modulus=p).terms()
        for indices in combinations_with_replacement(range(5), 4):
            row = {tuple(exp[i]+indices.count(i) for i in range(5)): int(c) % p
                   for exp, c in quad if c}
            while row:
                lead = max(row)
                a = row[lead]
                if lead not in pivots:
                    inv = pow(a, -1, p)
                    pivots[lead] = {k: v*inv % p for k, v in row.items()}
                    break
                for k, v in pivots[lead].items():
                    r = (row.get(k, 0)-a*v) % p
                    if r:
                        row[k] = r
                    else:
                        row.pop(k, None)
            if len(pivots) == 210:
                return True
    return False


def trace(z, p, chi):
    d = z - 5
    a = -27*d*d*(z+3)*(z+27) % p
    b = 54*d**3*(z+27)*(z*z+18*z-27) % p
    return -sum(chi[((x*x+a)*x+b) % p] for x in range(p))


def lookup(values, limit):
    for p in primerange(7, limit+1):
        if p % 3 != 2 or any(h.denominator % p == 0 for h in values):
            continue
        chi = [0]+[-1]*(p-1)
        for x in range(1, (p+1)//2):
            chi[x*x % p] = 1
        rows, seen, absolute = [], set(), {}
        for h in values:
            r = h.numerator * pow(h.denominator, -1, p) % p
            z = r*r % p
            if z in (0, 5, -27 % p):
                break
            a = trace(z, p, chi)
            orbit = min(h*h, 729/(h*h))
            if a in seen or absolute.setdefault(abs(a), orbit) != orbit:
                break
            seen.add(a)
            rows.append(dict(h=str(h), z=str(h*h), residue=r, trace=a,
                             count=1+p+p*p+p**3-5*p*a))
        else:
            if all(smooth(row["residue"], p) for row in rows):
                return dict(prime=p, rows=rows)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--h", type=Fraction, nargs="+", help="nonzero values of 3/t")
    source.add_argument("--height", type=int, help="positive numerator and denominator bound")
    parser.add_argument("--limit", required=True, type=int, help="inclusive prime bound")
    parser.add_argument("--count", type=int, help="decode an observed projective point count")
    args = parser.parse_args()
    if args.height is not None:
        if args.height < 1:
            parser.error("height must be positive")
        values = {Fraction(i, j) for i in range(1, args.height+1)
                  for j in range(1, args.height+1) if gcd(i, j) == 1}
    else:
        values = {abs(h) for h in args.h}
    if 0 in values:
        parser.error("h=0 is singular")
    result = lookup(sorted(values), args.limit)
    if result is None:
        parser.error("no separating prime through the supplied limit")
    if args.count is not None:
        matches = [r["z"] for r in result["rows"] if r["count"] == args.count]
        if not matches:
            parser.error("count absent from this list at p=%d" % result["prime"])
        result["decoded_z"] = matches[0]
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
