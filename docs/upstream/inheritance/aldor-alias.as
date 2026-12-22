-- Which ways of naming a domain give the same type in Aldor?
-- Compile with -DTYPED, -DUNTYPED, -DDEFINE or -DMACRO:
--    aldor -DTYPED -laldor aldor-alias.as
-- f compiles only if A and Base are the same type for the compiler.
#include "aldor"

Box(S: Type): with { bx: S -> % } == add {
	Rep == S;
	bx(s: S): % == per s;
}

Base: with { num: MachineInteger -> % } == add {
	Rep == MachineInteger;
	num(n: MachineInteger): % == per n;
}

#if TYPED
A: with { num: MachineInteger -> % } == Base;
#endif
#if UNTYPED
A == Base;
#endif
#if DEFINE
define A: with { num: MachineInteger -> % } == Base;
#endif
#if MACRO
A ==> Base;
#endif

f(x: Box A): Box Base == x;
