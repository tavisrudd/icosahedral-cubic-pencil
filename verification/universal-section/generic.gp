\\ Exact generic proof that the presentation torsor is the descent image of the section P2.
\\
\\ Over the function field Q(h): R : y^2 = x^3 + A x + B (paper model, z = h^2, d = z - 5),
\\ phi : R -> E the 3-isogeny with kernel x0 = 3 d (z+27) (Velu, PARI ellisogeny),
\\ P2 = image of the point x = 2/(h-1) of D_h (closed form checked in sections.gp).
\\ The x-coordinates on E of phi^-dual^{-1}(P2) = phi([3]^{-1} P2) are the roots of a cubic
\\ delta(Y) over Q(h) (squarefree part of a resultant).  The presentation cover is the rho-line with
\\ h = (5 - 9 rho^2) / (rho (rho^2 + 3))  (Theorem 1.1: t = 3/h = 3 rho (rho^2+3)/(5 - 9 rho^2)).
\\ Claim: after substituting h = h(rho), delta(Y) has a linear factor Y - X(rho) over Q(rho).
\\ Then Q(rho) is the field of a point of phi^-dual^{-1}(P2), i.e. the rho-torsor IS delta(P2):
\\ xi = delta(P2) in H^1(Q(h), ker phi^-dual) up to sign.
\\ Replay (from this directory):
\\   taskset -c 0-2,4-14,16-23 nix shell nixpkgs#pari --command gp -q -f generic.gp > generic.out
\\ variable priority (creation order): X, Y above x, v, rho, h
['X, 'Y, 'x, 'v, 'rho, 'h];
default(parisize, 2000000000);
default(parisizemax, 16000000000);
z = 'h^2; d = z - 5;
A = -27*d^2*(z+3)*(z+27); B = 54*d^3*(z+27)*(z^2+18*z-27);
R = ellinit([0, 0, 0, A, B]);
\\ section P2
K = -('h-1)^2*('h^2-5)/(36*('h^2+3)^3);
g = 16*'h*'v^3 - ('h^4+18*'h^2-24*'h-27)*'v^2 - ('h^4+18*'h^2+24*'h-27)*'v - 16*'h;
f = K*g; al = polcoef(f, 3, 'v); be = polcoef(f, 2, 'v);
k = 18*(z+3)/('h-1);
x0 = 2/('h-1); v0 = x0^2;
r = (('h^2-5)/(3*('h-1)^2));        \\ y-coordinate of the D_h point (report item 3)
if (simplify(r^2 - subst(f, 'v, v0)) != 0, error("D_h point check failed"));
P2 = [k^2*(al*v0 + be/3), k^3*al*r];
if (simplify(P2[2]^2 - (P2[1]^3 + A*P2[1] + B)) != 0, error("P2 not on R"));
print("P2 on R over Q(h): ok");
\\ 3-isogeny phi with kernel x = 3 d (z+27)
kx = 3*d*(z+27);
if (simplify(subst(elldivpol(R, 3, 'x), 'x, kx)) != 0, error("kernel point not 3-torsion"));
iso = ellisogeny(R, 'x - kx);
phix = iso[2][1] / iso[2][3]^2;
\\ delta cubic
f3 = elldivpol(R, 3, 'X); f4 = elldivpol(R, 4, 'X);
gX = ('X - P2[1]) * f3^2 - f4;
nu = numerator(subst(phix, 'x, 'X)); de = denominator(subst(phix, 'x, 'X));
res = polresultant(numerator(gX), nu - 'Y*de, 'X);
fa = factor(res);
cub = 0; for (i = 1, #fa~, if (poldegree(fa[i, 1], 'Y) == 3, cub = fa[i, 1]));
if (cub == 0, error("no cubic factor in Y"));
print("delta cubic: degree in Y = 3, degree in h = ", poldegree(cub, 'h));
\\ substitute h = h(rho)
hr = (5 - 9*'rho^2) / ('rho*('rho^2 + 3));
cr = numerator(subst(cub, 'h, hr));
fr = factor(cr);
lin = [];
for (i = 1, #fr~, if (poldegree(fr[i, 1], 'Y) == 1, lin = concat(lin, [fr[i, 1]])));
print("factors over Q(rho) by Y-degree: ", vector(#fr~, i, poldegree(fr[i, 1], 'Y)));
{
if (#lin == 0, print("RESULT: no linear factor; xi != delta(P2) over Q(h)"),
  my(L = lin[1], Xr = -polcoef(L, 0, 'Y) / polcoef(L, 1, 'Y));
  if (poldegree(cub, 'Y) != 3 || #factor(cub)~ != 1, error("delta cubic not irreducible over Q(h)"));
  print("delta cubic irreducible over Q(h): yes");
  print("RESULT: linear factor over Q(rho); the root is X(rho) = ", Xr);
  print("degree of X(rho) (num, den): ", [poldegree(numerator(Xr), 'rho), poldegree(denominator(Xr), 'rho)]));
}
quit;
