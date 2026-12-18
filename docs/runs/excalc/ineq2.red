load_package excalc;


spacedim n;

%% even exponents => 1
%% for all p let (-1)**(2*p) = 1;
let (-1)**(2*n) = 1; 

pform {f,!Phi}=0,eta=n;
pform omega=1, alpha=n-1;
fdomain !Phi=!Phi(f);
tvector v;

%% One form omega def
eq1:= omega = d f + @(!Phi,f) ^ hodge(v _| eta) ;

%% Build w ^ # w
eq2:=map(~w ^ # ~w, eq1);

%% (n-1) form alpha def
eq3:=alpha=!Phi ^  (v _| eta);

%% d alpha
eq4:=d eq3;

%% substract Phi ^ d i_v eta
eq5:=eq4 - !Phi ^d (v _| eta);

%% multiply with 2*sgn*(-1)**n
eq6:=2*sgn*(-1)**n * eq5;

%% add equation 2 and 6 and swap;
eq7:=eq2+eq6;
eq7:=rhs eq7 = lhs eq7;

map(hodge, eq1);
d map(hodge, eq1);

d eq1;

q1 := d f + @(!Phi,f) ^ hodge(v _| eta) ;
q2 := q1 ^ # q1 ;
r1 := q2 - d f ^ # d f;
r2 := r1 - sgn * (-1)**(2*n) * @(!Phi,f)**2 ^ (v _| eta) ^ hodge(v _| eta);

r3 := d (!Phi ^  (v _| eta));
r4 := !Phi ^ d (v _| eta) - r3;

r5:=r2 - 2*sgn*(-1)**n * r4 ;   %% =0 ??



;END;

