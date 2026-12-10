#!/usr/bin/env python3
"""Klein's member of the pencil at the prime above 11 (exact, standard library only).

Certifies, with t the pencil parameter of X_t = {s + t c = 0}:
  1. z^2 - 10 z + 729 = (z - 5)^2 mod 11 (minimal polynomial of the Klein parameter z = 5 +- 8 sqrt(-11));
  2. at the prime (sqrt(-11)) of Q(sqrt(-11)), t = +-(4 -+ sqrt(-11))/9 reduces to t = +-4/9 = +-2 in F_11,
     and t^2 = 4 = 9/5 in F_11: the chordal pair;
  3. the cubic 2 s + 7 c over F_11 (the matching-quotient cubic of the Clebsch series, placed in the
     Paley model by the certificate of chordal-conference-reconstruction) is proportional to s - 2 c = s + 9 c,
     the reduction of one Klein member; the other sign of c gives s + 2 c.

Replay: python3 -I prime11.py > prime11.json ; python3 -I prime11.py --check
"""
import json
import os
import sys

p = 11
inv = lambda a: pow(a % p, -1, p)

# 1. (z - 5)^2 = z^2 - 10 z + 25, and 729 = 25 mod 11
min_poly_is_square = (729 - 25) % p == 0 and (-10 - (-10)) % p == 0
# 2. reduction of t: sqrt(-11) -> 0, so t -> +-4/9
t_red = (4 * inv(9)) % p
t_sq = (t_red * t_red) % p
chordal_t_sq = (9 * inv(5)) % p
# 3. 2 s + 7 c  ~  s + (7/2) c
ratio = (7 * inv(2)) % p
out = {
    "minimal_polynomial_square_mod_11": min_poly_is_square,
    "t_reduction": t_red,
    "t_reduction_squared": t_sq,
    "chordal_t_squared_mod_11": chordal_t_sq,
    "klein_member_reduces_to_chordal": t_sq == chordal_t_sq,
    "matching_quotient_cubic_t": ratio,
    "matching_quotient_cubic_is_klein_reduction": ratio in (t_red, (-t_red) % p),
}
out["verdict"] = "PASS" if all(v for k, v in out.items() if isinstance(v, bool)) else "FAIL"
text = json.dumps(out, indent=1, sort_keys=True) + "\n"
if "--check" in sys.argv:
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "prime11.json")) as fh:
        ok = fh.read() == text and out["verdict"] == "PASS"
    if not ok:
        sys.exit("prime11.py --check: MISMATCH")
    print("prime11.py --check: OK")
else:
    sys.stdout.write(text)
