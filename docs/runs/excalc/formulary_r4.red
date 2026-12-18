%%% 06-JUL-2025: changed grad,div,curl to grad3,div3,curl3 
%%% since these operators have already been defined at startup ??? 

load_package excalc;
spacedim 4;
indexrange {i1,i2,i3,i4}={1,2,3,4};
pform x(i)=0;

coframe sigma(1) = d x(1), 
        sigma(2) = d x(2), 
        sigma(3) = d x(3), 
        sigma(4) = d x(4) 
with signature -1,-1,-1,1 ;

%% Define the forms D,H,rho,j and J,F,A,Phi.
<<
pform !H(i1) = 0;
pform !D(i1) = 0;
pform rho_0  = 0;
pform j(i1)  = 0;
pform !A(i1) = 0;
pform !Phi   = 0;

fdomain !H=!H(x(i1)), !D=!D(x(i1));
fdomain j=j(x(i1)), rho_0=rho_0(x(i1));
fdomain !A=!A(x(i1)), !Phi=!Phi(x(i1));

hh:=!H(-1)*sigma(1)+!H(-2)*sigma(2)+!H(-3)*sigma(3);
dd:=!D(-1)*sigma(2)^sigma(3)-!D(-2)*sigma(1)^sigma(3)+
    !D(-3)*sigma(1)^sigma(2);
jj:=j(-1)*sigma(2)^sigma(3)-j(-2)*sigma(1)^sigma(3)+
    j(-3)*sigma(1)^sigma(2);
rho:=rho_0*sigma(1)^sigma(2)^sigma(3);

aa:=!A(-1)*sigma(1)+!A(-2)*sigma(2)+!A(-3)*sigma(3);


!F:=dd-hh^sigma(4);
!J:=rho-jj^sigma(4);
!A4:=aa - !Phi^sigma(4);
>>;

%% Define the basis forms (for factoring)
%% si, sij, ... are lists
%% access single element: bi(i), bij(i,j), ... 
%% Define them as factors.
<<
array bi(4), bij(4,4), bijk(4,4,4), bijkl(1) ;
si   := for i:=1:4 collect bi(i):= sigma(i);
sij  := for i:=1:3 join for j:=i+1:4 collect bij(i,j):= sigma(i)^ sigma(j);
sijk := for i:=1:3 join for j:=i+1:4 join for k:=j+1:4 
           collect bijk(i,j,k):= sigma(i)^ sigma(j)^ sigma(k);
sijkl := for i:=1:1 collect bijkl(i):= sigma(1)^sigma(2)^sigma(3)^sigma(4); 

factor si;
factor sij;
factor sijk;
factor sijkl;
>>;


%% Write form equations with right hand side "0" as coefficient
%% equations. Type "example_eq0" for an example;
procedure writeEq0(eqs);
begin 
  p:=exdegree lhs eqs;
  meq:={};
  if p=1 then meq:=foreach q in si    collect coeffn(lhs eqs,q,1) = 0 ;
  if p=2 then meq:=foreach q in sij   collect coeffn(lhs eqs,q,1) = 0 ;
  if p=3 then meq:=foreach q in sijk  collect coeffn(lhs eqs,q,1) = 0 ;
  if p=4 then meq:=foreach q in sijkl collect coeffn(lhs eqs,q,1) = 0 ;
  foreach q in meq do write q;
end $

%% Example for writeEq0
let example_eq0 = <<
writeEq0(d !F - !J = 0 )$
writeEq0(d # !F = 0)$
>> $
%% example_eq0 $
%%%%%%%%%%%%%%%%


%% Create a vector in R3 from the 0-form zfrm
%% Note: x(4) is a parameter
%% Type example_vec3 for an example.
procedure vec3(zfrm); 
{zfrm(-1),zfrm(-2),zfrm(-3)}$

%% Example for vec3
let example_vec3 = <<
write vec3(!H)$
write vec3(!D)$
>> $
%% example_vec3 $
%%%%%%%%%%%%%%%%%


%% Define div, curl3 and grad3=nabla for three vectors
%% Acts (e.g.) on output of vec3 (lists with 3 elements).
procedure div3(v);
@(first v,x(1))+@(second v,x(2))+@(third v,x(3))$

procedure curl3(v);
{@(third  v,x(2)) - @(second v, x(3)), 
 @(first  v,x(3)) - @(third  v, x(1)),
 @(second v,x(1)) - @(first  v, x(2))}$
 
procedure grad3(f);
{@(f,x(1)), @(f,x(2)), @(f,x(3))}$

%% Examples for div, curl3, grad3
let example_dcg = <<
write curl3 curl3 vec3(!H)$
write div3 vec3(!D)$
write grad3 rho_0$
write curl3 vec3(j)$
>> $
%% example_dcg $
%%%%%%%%%%%%%%%%


%% Define lap3
procedure lap3(f);
  @(f,x(1),x(1))+ @(f,x(2),x(2)) + @(f,x(3),x(3))$


%% Define d3 = d - dx(4)^@(_,x(4)) the ext diff in R3.
procedure d3(pfrm);
begin
pdf4:=@(pfrm,x(4))$  %% necessary to store in var, otherwise erroneous (^).
return(d pfrm - sigma(4)^pdf4)$
end$ 

%% Examples for d3
let example_d3 = <<
write d3 hh$
write d3 dd$
write d3 rho$
write d3 jj$
write d3 rho_0$
>> $
%% example_d3 $
%%%%%%%%%%%%%%%

%% Define vecfrm(obj3,p), p=0,1,2,3.
%% obj3=scalar f => vecfrm(f,0)=f
%%     =scalar f => vecfrm(f,3)=f dx123 
%% obj3=vector v => vecfrm(v,1)=v1 dx1 + v2 dx2 + v3 dx3
%%     =vector v => vecfrm(v,2)= v1 dx23 - v2 dx13 + v3 dx12
%%
procedure vecfrm(obj3,p);
begin
 if p=0 then return(obj3);
 if p=3 then return(obj3 * sigma(1)^sigma(2)^sigma(3));
 if p=1 then return(first  obj3 * sigma(1) + 
                    second obj3 * sigma(2) +
                    third  obj3 * sigma(3));
 if p=2 then return(first  obj3 * sigma(2)^sigma(3) - 
                    second obj3 * sigma(1)^sigma(3) +
                    third  obj3 * sigma(1)^sigma(2));
 write "error";
end$

%% Examples for vecfrm
let example_vecfrm = <<
write vecfrm(rho_0,0)$
write vecfrm(rho_0,3)$
write vecfrm(vec3(!H),1)$
write vecfrm(vec3(!D),2)$
write vecfrm(div3 vec3(!H),3)$
>> $
%% example_vecfrm $
%%%%%%%%%%%%%%%%%%%


%% Some rules
operator cod,lap$
let cod ~a => # d # ~a $
let lap ~a => d cod ~a + cod d ~a $

%% Define chkEq(eqs) 
procedure chkEqs(equ);
if lhs(equ)=rhs(equ) then 1 else 0$
%if lhs(equ)=rhs(equ) then write ok else write "** error"$

%% Equations to check
%% See work/
% Note: tmp:= ... is necessary!
array eqs(50)$
eqs(1):= !J = vecfrm(rho_0,3) - (tmp:=vecfrm(vec3(j),2))^sigma(4)$
eqs(2):= !F = vecfrm(vec3(!D),2) - (tmp:=vecfrm(vec3(!H),1))^sigma(4)$
eqs(3):= #!F = vecfrm(vec3(!H),2) + (tmp:=vecfrm(vec3(!D),1))^sigma(4)$
eqs(4):= !A4 = vecfrm(vec3(!A),1) - (tmp:=vecfrm(!Phi,0))^sigma(4)$

eqs(5):= ##!F = -!F$
eqs(6):= # (tmp:=vecfrm(vec3(!D),2)) = (tmp:=vecfrm(vec3(!D),1))^sigma(4)$
eqs(7):= # (tmp:= (tmp:=vecfrm(vec3(!H),1))^sigma(4)) = - vecfrm(vec3(!H),2)$
eqs(8):= # (tmp:= (tmp:=vecfrm(vec3(!D),2))^sigma(4)) = - vecfrm(vec3(!D),1)$
eqs(9):= # (tmp:=vecfrm(rho_0,3)) =  - (tmp:=vecfrm(rho_0,0))^sigma(4)$
eqs(10):= # (tmp:=vecfrm(vec3(!A),1)) = - (tmp:=vecfrm(vec3(!A),2))^sigma(4)$
eqs(11):= # (tmp:= (tmp:=vecfrm(!Phi,0))^sigma(4)) = - vecfrm(!Phi,3)$

eqs(12):= d !J = (tmp:=-vecfrm(@(rho_0,x(4))+ div3 vec3(j),3))^sigma(4)$

eqs(13):= d !F = vecfrm(div3 vec3(!D),3) + 
                 (tmp:=vecfrm(map(@(~a,x(4)),vec3(!D)),2)- 
                       vecfrm(curl3 vec3(!H),2))^sigma(4)$ 
                       
eqs(14):= d # !F = vecfrm(div3 vec3(!H),3) + 
                   (tmp:=vecfrm(map(@(~a,x(4)),vec3(!H)),2)+ 
                         vecfrm(curl3 vec3(!D),2))^sigma(4)$ 

eqs(15):= d !A4 = vecfrm(curl3 vec3(!A),2) -
                  (tmp:=vecfrm(grad3 !Phi,1)+
                        vecfrm(map(@(~a,x(4)),vec3(!A)),1))^sigma(4)$
                        
eqs(16):= # d !A4 = vecfrm(grad3 !Phi,2)+vecfrm(map(@(~a,x(4)),vec3(!A)),2)+
                    (tmp:=vecfrm(curl3 vec3(!A),1))^sigma(4)$  
                       
                     
eqs(17):= d # d !A4 = vecfrm(div3 grad3 !Phi,3)+vecfrm(@(div3 vec3(!A),x(4)),3) +
          (tmp:=vecfrm(curl3 curl3 vec3(!A),2) +
                vecfrm(map(@(~a,x(4)),grad3 !Phi),2) +
                vecfrm(map(@(~a,x(4),x(4)),vec3(!A)),2))^sigma(4)$
% Note: do not use df(~,x,2) !! Only @ works. Use @(~,x(4),x(4)) ...

% Note: co-d = # d # for all degrees for n=spacedim=4
eqs(18):= # d # d !A4 = -(vecfrm(curl3 curl3 vec3(!A),1) +
                          vecfrm(map(@(~a,x(4)),grad3 !Phi),1) +
                          vecfrm(map(@(~a,x(4),x(4)),vec3(!A)),1))-
                          (tmp:=vecfrm(div3 grad3 !Phi,0)+
                               vecfrm(@(div3 vec3(!A),x(4)),0))^sigma(4)$
                       
eqs(19):= d # !A4 = -(tmp:=vecfrm(@(!Phi,x(4)),3)+
                           vecfrm(div3 vec3(!A),3))^sigma(4)$
eqs(20):= # d # !A4 = vecfrm(@(!Phi,x(4)),0)+vecfrm(div3 vec3(!A),0)$
eqs(21):= d # d # !A4 = vecfrm(grad3 @(!Phi,x(4)),1)+
                        vecfrm(grad3 div3 vec3(!A),1)+
                        (tmp:=vecfrm(@(!Phi,x(4),x(4)),0)+
                              vecfrm(@(div3 vec3(!A),x(4)),0))^sigma(4)$
                        
eqs(22):= lap !A4 = rhs(eqs(18))+rhs(eqs(21))$  

t23A:=vecfrm(map(lap3(~q),vec3(!A)),1) $
t23B:=vecfrm(map(@(~w,x(4),x(4)),vec3(!A)),1)$
eqs(23):= lap !A4 = t23A-t23B - vecfrm(lap3(!Phi)-@(!Phi,x(4),x(4)),0)^sigma(4)$
                               
%%%
check:=for i:=1:23 collect chkeqs(eqs(i));




;end;

