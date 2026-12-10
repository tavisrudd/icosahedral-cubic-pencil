\\ Closed forms of the two sections of R over Q(h) used in the paper (exact, PARI/GP).
\\ R : y^2 = x^3 + A x + B with z = h^2, d = z - 5 (model of sym5-fano-family).
\\ P1, P2 are the images of the points x = (h+1)/2 and x = 2/(h-1) of the genus-two curve
\\ D_h : y^2 = f_h(x^2) under the quotient map (u, r) -> (k^2 (al u^2 + be/3), k^3 al r).
\\ Replay (from this directory):
\\   nix shell nixpkgs#pari --command gp -q -f sections.gp > sections.out
z = 'h^2; d = z - 5;
A = -27*d^2*(z+3)*(z+27); B = 54*d^3*(z+27)*(z^2+18*z-27);
K = -('h-1)^2*('h^2-5)/(36*('h^2+3)^3);
g = 16*'h*'v^3 - ('h^4+18*'h^2-24*'h-27)*'v^2 - ('h^4+18*'h^2+24*'h-27)*'v - 16*'h;
f = K*g; al = polcoef(f, 3, 'v); be = polcoef(f, 2, 'v); k = 18*(z+3)/('h-1);
img(u, r) = [k^2*(al*u^2 + be/3), k^3*al*r];
u2 = 2/('h-1); r2 = ('h^2-5)/(3*('h-1)^2);
u1 = ('h+1)/2; r1 = ('h-1)*('h^2-5)/24;
if (simplify(r2^2 - subst(f, 'v, u2^2)) != 0, error("P2 source not on D_h"));
if (simplify(r1^2 - subst(f, 'v, u1^2)) != 0, error("P1 source not on D_h"));
P2 = img(u2, r2); P1 = img(u1, r1);
C2 = [3*('h-3)*('h^2-5)*('h^3+'h^2+19*'h+3)/('h-1)^2, -864*'h*('h^2-5)^2/('h-1)^3];
C1 = [3*('h^2-5)*('h^2-12*'h-9), -108*'h*('h^2-5)^2];
oncurve(P) = simplify(P[2]^2 - (P[1]^3 + A*P[1] + B)) == 0;
print("P2 closed form: ", simplify(P2 - C2) == [0, 0]);
print("P1 closed form: ", simplify(P1 - C1) == [0, 0]);
print("P2 on R: ", oncurve(C2));
print("P1 on R: ", oncurve(C1));
quit;
