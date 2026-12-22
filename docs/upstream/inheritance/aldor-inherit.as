-- The examples of sortedbox.spad and taggedbox.spad in Aldor alone,
-- without FriCAS.  Run:  aldor -grun -laldor aldor-inherit.as
#include "aldor"
#include "aldorio"

define Ord: Category == with { less?: (%, %) -> Boolean };

-- A sorted list; member? relies on the order of S.
SortedBox(S: Ord): with {
	box: List S -> %;
	member?: (S, %) -> Boolean;
} == add {
	Rep == List S;
	import from Rep;
	local ins(x: S, l: List S): List S == {
		empty? l => cons(x, l);
		less?(x, first l) => cons(x, l);
		cons(first l, ins(x, rest l));
	}
	box(l: List S): % == {
		r: List S := empty;
		for x in l repeat r := ins(x, r);
		per r;
	}
	member?(s: S, b: %): Boolean == {
		for x in rep b repeat {
			if not less?(x, s) then return not less?(s, x);
		}
		false;
	}
}

-- Each instance numbers its elements and compares by number.
TaggedBox(S: Ord): with {
	tbox: S -> %;
	same?: (%, %) -> Boolean;
} == add {
	Rep == MachineInteger;
	import from Rep, List S;
	seen: List S := empty;
	tbox(s: S): % == {
		free seen;
		n: MachineInteger := #seen;
		for x in seen repeat {
			if not less?(x, s) and not less?(s, x) then return per n;
			n := n - 1;
		}
		seen := cons(s, seen);
		per(#seen);
	}
	same?(x: %, y: %): Boolean == rep x = rep y;
}

define HasBox: Category == Ord with {
	num: MachineInteger -> %;
	toBox: List % -> SortedBox %;
	tag: % -> TaggedBox %;
}

EBase: HasBox == add {
	Rep == MachineInteger;
	import from Rep;
	less?(x: %, y: %): Boolean == rep x < rep y;
	num(n: MachineInteger): % == per n;
	toBox(l: List %): SortedBox % == box(l)$SortedBox(%);
	tag(x: %): TaggedBox % == tbox(x)$TaggedBox(%);
}

-- the order reversed, toBox inherited
DRev: HasBox == EBase add {
	less?(x: %, y: %): Boolean ==
		less?(y pretend EBase, x pretend EBase)$EBase;
}

-- as DRev, with toBox defined again
DRev2: HasBox == EBase add {
	less?(x: %, y: %): Boolean ==
		less?(y pretend EBase, x pretend EBase)$EBase;
	toBox(l: List %): SortedBox % == box(l)$SortedBox(%);
}

-- the short form, with a declared type
EAlias: HasBox == EBase;

-- without a declared type: a synonym
ESame == EBase;

check(D: HasBox)(name: String): () == {
	import from MachineInteger, D, List D, SortedBox D, TaggedBox D, Boolean;
	l: List D := [num i for i in 1..5];
	b := toBox l;
	stdout << name << ": inherited toBox:";
	for x in l repeat stdout << " " << member?(x, b);
	c := box(l)$SortedBox(D);
	stdout << "; box in SortedBox(D):";
	for x in l repeat stdout << " " << member?(x, c);
	u := tag(num(1)$D)$D;
	v := tbox(num(2)$D)$TaggedBox(D);
	stdout << "; tag 1 = tbox 2: " << same?(u, v) << newline;
}

import from String;
check(EBase)("EBase ");
check(EAlias)("EAlias");
check(ESame)("ESame ");
check(DRev)("DRev  ");
check(DRev2)("DRev2 ");
