% Recorded run: the identities of Kurt Pagani's session ineq0 (alpha a p-form,
% beta a (p+1)-form, dimension n), with must-fail variants. See README.md.
% The run passes if the status is ok and the last two lines are
%   CHECKS 9
%   FAILURES {}
off nat;
load_package excalc;
nchecks := 0$  fails := {}$
% want = 1: ex must be 0;  want = 0: it must not be.
procedure chk(lbl, ex, want);
  begin scalar ok;
    nchecks := nchecks + 1;
    ok := if ex = 0 then 1 else 0;
    if ok neq want then fails := lbl . fails;
  end$

pform alpha=p, beta=p+1;
spacedim n;

% The double Hodge star on p-forms. sgn is EXCALC's sign of the metric,
% left symbolic in this part. EXCALC writes (-1)^(p(n-p)) as (-1)^(n p + p^2).
chk("# # alpha = (-1)^(n p + p^2) sgn alpha",
    # # alpha - (-1)**(n*p+p**2)*sgn*alpha, 1)$
% Limitation, recorded as want = 0: REDUCE does not see that -p^2 and p^2
% have the same parity, so the textbook form (-1)^(p(n-p)) is not recognised.
chk("limitation: (-1)^(p(n-p)) not identified with (-1)^(n p + p^2)",
    # # alpha - (-1)**(p*(n-p))*sgn*alpha, 0)$
chk("mf: # # alpha = (-1)^(n p) sgn alpha", # # alpha - (-1)**(n*p)*sgn*alpha, 0)$

% Leibniz rule for d on alpha ^ # beta.
chk("d(alpha ^ # beta) = d alpha ^ # beta + (-1)^p alpha ^ d # beta",
    d(alpha ^ # beta) - (d alpha ^ # beta) - (-1)**p*(alpha ^ d # beta), 1)$
chk("mf: Leibniz with (-1)^(p+1)",
    d(alpha ^ # beta) - (d alpha ^ # beta) - (-1)**(p+1)*(alpha ^ d # beta), 0)$

% From here on a Riemannian metric, as in the session.
sgn := 1$
omega := d alpha + # beta$
% The cross terms of omega ^ # omega, in the transcript's normal form.
dexp := -(-1)**(n**2+p**2)*(# d alpha ^ # beta)
        - (-1)**(n*p+n+p**2)*(d alpha ^ beta)$

% Part 1: only the rule of the transcript, (-1)**(2*(n*p+p**2)) = 1.
let (-1)**(2*(n*p+p**2)) = 1;
d1 := omega ^ # omega - d alpha ^ # d alpha - beta ^ # beta;
chk("mf: without (-1)**(2*n) = 1 the beta ^ # beta terms remain", d1 - dexp, 0)$

% Part 2: with the rule (-1)**(2*n) = 1 as well.
let (-1)**(2*n) = 1;
d2 := omega ^ # omega - d alpha ^ # d alpha - beta ^ # beta;
chk("cross terms D", d2 - dexp, 1)$
chk("mf: cross terms D, sign of the second term",
    d2 + (-1)**(n**2+p**2)*(# d alpha ^ # beta)
       - (-1)**(n*p+n+p**2)*(d alpha ^ beta), 0)$
% Limitation, recorded as want = 0: with n^2 and p^2 replaced by n and p
% (same parity), REDUCE no longer recognises D. FW26 would decide this.
chk("limitation: (-1)^(n^2+p^2) not identified with (-1)^(n+p)",
    d2 + (-1)**(n+p)*(# d alpha ^ # beta) + (-1)**(n*p+n+p)*(d alpha ^ beta), 0)$

write "CHECKS ", nchecks$
write "FAILURES ", fails$
end;
