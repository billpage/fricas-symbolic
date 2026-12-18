% Recorded run: the 23 identities of Kurt Pagani's formulary_r4.red (Maxwell's
% equations in exterior forms on R^4, signature (-,-,-,+)), each as a must-pass
% check, and five must-fail variants with one sign or term changed.
% See README.md in this directory. Run with the REDUCE skill's runner:
%   python3 run_reduce.py formulary_r4_checks.red
% The run passes if the status is ok and the last two lines are
%   CHECKS 28
%   FAILURES {}

off nat;
in "formulary_r4.red"$     % Kurt's file, unchanged; it ends with check := {...}

nchecks := 0$  fails := {}$
% want = 1: the equation must hold; want = 0: it must not.
% chkeqs is Kurt's: 1 if lhs = rhs after simplification, else 0.
procedure chk(lbl, equ, want);
  begin scalar ok;
    nchecks := nchecks + 1;
    ok := chkeqs(equ);
    if ok neq want then fails := lbl . fails;
  end$

% Must pass: eqs(1) .. eqs(23) of the formulary.
for i := 1:23 do chk(i, eqs(i), 1)$

% Must fail: one sign or one term changed.
chk("mf: ** F = +F", ##!F = !F, 0)$
chk("mf: d J, sign of the right side (eqs 12)",
    d !J = (tmp:=vecfrm(@(rho_0,x(4))+ div3 vec3(j),3))^sigma(4), 0)$
chk("mf: d F with +curl H (eqs 13)",
    d !F = vecfrm(div3 vec3(!D),3) +
           (tmp:=vecfrm(map(@(~a,x(4)),vec3(!D)),2)+
                 vecfrm(curl3 vec3(!H),2))^sigma(4), 0)$
chk("mf: lap A4 with +@44 A (eqs 23)",
    lap !A4 = t23A+t23B - vecfrm(lap3(!Phi)-@(!Phi,x(4),x(4)),0)^sigma(4), 0)$
chk("mf: * rho_3 = +rho_0 dx4 (eqs 9)",
    # (tmp:=vecfrm(rho_0,3)) = (tmp:=vecfrm(rho_0,0))^sigma(4), 0)$

% Kurt's examples: Maxwell's equations component by component.
example_eq0$

write "CHECKS ", nchecks$
write "FAILURES ", fails$
end;
