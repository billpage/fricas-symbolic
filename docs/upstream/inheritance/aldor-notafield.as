-- As notafield.spad, in Aldor.  Must NOT compile with -DSHORT or -DADD:
--    aldor -DSHORT -laldor aldor-notafield.as
#include "aldor"

Base: with { num: MachineInteger -> % } == add {
	Rep == MachineInteger;
	num(n: MachineInteger): % == per n;
}

#if SHORT
NoFoo: with { num: MachineInteger -> %; foo: % -> % } == Base;
#endif
#if ADD
NoFoo: with { num: MachineInteger -> %; foo: % -> % } == Base add {
	num(n: MachineInteger): % == num(n)$Base pretend %;
}
#endif
