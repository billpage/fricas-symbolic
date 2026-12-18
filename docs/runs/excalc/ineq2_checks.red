% Recorded run: the algebra behind Kurt Pagani's inequality on a Riemannian
% manifold (ineq2.red, his file, unchanged). The step that matters is r5 = 0:
% the square of omega = d f + Phi'(f) *(v _| eta) splits into |d f|^2, a term
% in |v _| eta|^2 and an exact form plus Phi(f) d(v _| eta). See README.md.
% The run passes if the status is ok and the last two lines are
%   CHECKS 8
%   FAILURES {}

off nat;
in "ineq2.red"$            % defines eq1..eq7, q1, q2, r1..r5

nchecks := 0$  fails := {}$
% want = 1: ex must be 0;  want = 0: it must not be.
procedure chk(lbl, ex, want);
  begin scalar ok;
    nchecks := nchecks + 1;
    ok := if ex = 0 then 1 else 0;
    if ok neq want then fails := lbl . fails;
  end$

% Must pass.
chk("r5 = 0", r5, 1)$
chk("Leibniz: r4 = (-1)^n Phi'(f) (v _| eta) ^ d f",
    r4 - (-1)**n*@(!Phi,f)*((v _| eta)^d f), 1)$
% sgn is EXCALC's sign of the metric (det g / |det g|), left symbolic here.
chk("** on 1-forms: # # d f = (-1)^(n-1) sgn d f",
    # # d f - (-1)**(n-1)*sgn*d f, 1)$
chk("d d f = 0", d d f, 1)$

% Must fail.
% 1. The session's typo: q undeclared, so q ^ # q is a scalar times #1.
q2b := q ^ # q$
r5b := (q2b - d f ^ # d f)
       - sgn*(-1)**(2*n)*@(!Phi,f)**2 ^ (v _| eta) ^ hodge(v _| eta)
       - 2*sgn*(-1)**n*r4$
chk("mf: r5 with q in place of q1", r5b, 0)$
% 2. The cross term with the wrong sign.
chk("mf: r2 + 2 sgn (-1)^n r4", r2 + 2*sgn*(-1)**n*r4, 0)$
% 3. The cross term without the metric sign sgn.
chk("mf: r2 - 2 (-1)^n r4", r2 - 2*(-1)**n*r4, 0)$
% 4. The wrong sign of ** on 1-forms.
chk("mf: # # d f = (-1)^n sgn d f", # # d f - (-1)**n*sgn*d f, 0)$

write "CHECKS ", nchecks$
write "FAILURES ", fails$
end;
