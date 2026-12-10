\\ Specializations: compare the presentation field with the fields of the phi-dual preimages of
\\ P1 and P2 at rational h (exact, PARI/GP).  phi : R -> E is the 3-isogeny with kernel
\\ x = 3 d (z+27); the preimage phi-dual^{-1}(P) = phi([3]^{-1} P) is computed by its x-coordinates
\\ on E (a cubic factor of a resultant), and fields are compared with nfisisom.
\\ Replay (from this directory):
\\   nix shell nixpkgs#pari --command gp -q -f specialize.gp > specialize.out
default(parisize, 400000000);
cubicof(h0, P) = {
  my(z = h0^2, d = z - 5, A = -27*d^2*(z+3)*(z+27), B = 54*d^3*(z+27)*(z^2+18*z-27));
  my(R = ellinit([0,0,0,A,B]), kx = 3*d*(z+27), iso = ellisogeny(R, 'x - kx));
  my(phix = iso[2][1]/iso[2][3]^2);
  my(f3 = elldivpol(R, 3, 'X), f4 = elldivpol(R, 4, 'X), g = ('X - P[1])*f3^2 - f4);
  my(nu = numerator(subst(phix, 'x, 'X)), de = denominator(subst(phix, 'x, 'X)));
  my(res = polresultant(g, nu - 'Y*de, 'X), fa = factor(res), c = 0);
  for (i = 1, #fa~, if (poldegree(fa[i,1], 'Y) == 3, c = fa[i,1]));
  c;
}
P1(h) = [3*(h^2-5)*(h^2-12*h-9), -108*h*(h^2-5)^2];
P2(h) = [3*(h-3)*(h^2-5)*(h^3+h^2+19*h+3)/(h-1)^2, -864*h*(h^2-5)^2/(h-1)^3];
same(f, g) = if (f == 0 || g == 0 || !polisirreducible(f) || !polisirreducible(g), -1, nfisisom(f, g) != 0);
{
for (k = 1, 2, my(h0 = [3, 7][k], a = numerator(h0), b = denominator(h0));
  my(pres = polredabs(3*a*'Y^3 + 27*b*'Y^2 + 9*a*'Y - 15*b));
  my(c1 = cubicof(h0, P1(h0)), c2 = cubicof(h0, P2(h0)));
  print("h = ", h0, ": presentation field = delta(P2): ", same(pres, c2),
        "; presentation field = delta(P1): ", same(pres, c1)));
}
quit;
