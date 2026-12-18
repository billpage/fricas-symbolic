% Kurt Pagani's TeXmacs session ineq0 (REDUCE CSL revision 7287), rebuilt from
% the PDF of the session, in its order. The original .red file is lost.
% One line is added, marked below: without it a fresh session keeps terms
% (-1)**(2*n)*beta^#(beta) - beta^#(beta) that are cancelled in the transcript
% (see README.md). The checks are in ineq0_checks.red.
off nat;
load_package excalc;
sgn := 1;
let (-1)**(2*q) = 1;
pform(alpha)=p;
pform(beta)=p+1;
exdegree alpha;
omega:=d alpha + # beta;
spacedim n;
let (-1)**(2*n) = 1;   % added: the third line of the ineq1 session
!W := omega ^ # omega;
!A := d alpha ^ # d alpha;
!B := beta ^ # beta;
!C := d (alpha ^ # beta);
!D := !W - !A - !B;
let (-1)**(2*(n*p+p**2)) = 1;
!D;
!C - !D;
# # alpha;
(alpha ^ # beta);
(# d alpha ^ # beta) - (d alpha ^ # # beta);
end;
