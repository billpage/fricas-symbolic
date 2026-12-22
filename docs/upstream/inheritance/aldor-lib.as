-- A library that exports a domain and two other names for it.
-- Compile first:  aldor -Fao aldor-lib.as ; used by aldor-client.as.
#include "aldor"

Box(S: Type): with { bx: S -> % } == add {
	Rep == S;
	bx(s: S): % == per s;
}

Base: with { num: MachineInteger -> % } == add {
	Rep == MachineInteger;
	num(n: MachineInteger): % == per n;
}

Same == Base;                                         -- a synonym
Other: with { num: MachineInteger -> % } == Base;     -- a new type
