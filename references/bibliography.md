# Bibliography

Works cited in the specification and notes. Links and DOIs have not yet been checked; please add verified ones.

## Universal algebra and term rewriting

- G. Birkhoff, "On the structure of abstract algebras", *Proc. Cambridge Phil. Soc.* 31 (1935) 433–454.
- D. E. Knuth, P. B. Bendix, "Simple word problems in universal algebras", in J. Leech (ed.), *Computational Problems in Abstract Algebra*, Pergamon (1970) 263–297.
- M. H. A. Newman, "On theories with a combinatorial definition of 'equivalence'", *Ann. of Math.* 43 (1942) 223–243.
- G. Huet, "Confluent reductions: abstract properties and applications to term rewriting systems", *J. ACM* 27(4) (1980) 797–821.
- G. E. Peterson, M. E. Stickel, "Complete sets of reductions for some equational theories", *J. ACM* 28(2) (1981) 233–264.
- J.-P. Jouannaud, H. Kirchner, "Completion of a set of rules modulo a set of equations", *SIAM J. Comput.* 15(4) (1986) 1155–1194.
- J.-P. Jouannaud, C. Marché, "Termination and completion modulo associativity, commutativity and identity", *Theoret. Comput. Sci.* 104 (1992) 29–51.
- N. Dershowitz, J.-P. Jouannaud, "Rewrite systems", in *Handbook of Theoretical Computer Science*, vol. B, Elsevier (1990) 243–320.
- J. W. Klop, "Term rewriting systems", in *Handbook of Logic in Computer Science*, vol. 2, Oxford (1992).
- A. Rubio, R. Nieuwenhuis, "A total AC-compatible ordering based on RPO", *Theoret. Comput. Sci.* 142 (1995) 209–227.
- D. Benanav, D. Kapur, P. Narendran, "Complexity of matching problems", *J. Symbolic Computation* 3 (1987) 203–216.
- F. Baader, T. Nipkow, *Term Rewriting and All That*, Cambridge University Press (1998).
- P. Burmeister, *A Model Theoretic Oriented Approach to Partial Algebras*, Akademie-Verlag, Berlin (1986). Partial algebras and their congruences; spec §3.3.
- J. A. Bergstra, J. V. Tucker, "The rational numbers as an abstract data type", *J. ACM* 54(2) (2007), article 7. Meadows: $`0^{-1} = 0`$; rationale §9.
- J. Carlström, "Wheels — on division by zero", *Math. Struct. in Comp. Sci.* 14(1) (2004) 143–184. Rationale §9.

## Computer algebra

- R. W. Gosper, "Decision procedure for indefinite hypergeometric summation", *Proc. Natl. Acad. Sci. USA* 75 (1978) 40–42.
- S. M. Watt, "Algorithms for symbolic polynomials", in *Computer Algebra in Scientific Computing (CASC 2006)*, LNCS 4194, Springer (2006) 302 ff.; doi:10.1007/11870814_26. Polynomials whose exponents are integer-valued polynomials in parameters; future work FW26.
- S. M. Watt, "Two families of algorithms for symbolic polynomials", in *Challenges in Symbolic Computation Software*, Dagstuhl Seminar Proceedings 06271 (2006) 1–20; doi:10.4230/DagSemProc.06271.15. GCD and factorization of symbolic polynomials; FW26.
- S. M. Watt, "Specialization of symbolic polynomials" (2017), https://cs.uwaterloo.ca/~smwatt/pub/reprints/2017-cai-sympol-specialize.pdf (venue not yet checked). Evaluation of the parameters as a homomorphism, and what it preserves; FW26.
- S. M. Watt, "On the future of computer algebra systems at the threshold of 2010", ASCM 2009 / MACIS 2009, Fukuoka (2009), https://cs.uwaterloo.ca/~smwatt/pub/reprints/2009-macis-nextcas.pdf. §5, "The Great Unknown": symbols of unknown type; rationale §7.
- R. H. Risch, "Algebraic properties of the elementary functions of analysis", *Amer. J. Math.* 101(4) (1979) 743–759. The structure theorem: when elementary functions satisfy an algebraic relation; the independence of kernels, assumptions note §5.
- E. Schrüfer, *EXCALC: A Differential Geometry Package*, REDUCE User's Manual §20.21, https://reduce-algebra.sourceforge.io/manual/manualse147.html. Forms of symbolic degree and an unspecified dimension; future work §5, FW19, FW20.
- FriCAS sources, release 1.4.0: `rule.spad`, `expr.spad`, `fspace.spad`, `integrat.spad`, `combfunc.spad`, `unittest.spad`. https://github.com/fricas/fricas

## Spad, Aldor and type systems

Links in this section were checked on 2026-12-21. All are cited in [`docs/upstream/inheritance/`](../docs/upstream/inheritance/README.md).

- S. R. Balzac, J. H. Davenport, P. Gianni, R. D. Jenks, V. S. Miller, S. C. Morrison, M. Rothstein, C. J. Sundaresan, R. S. Sutor, B. M. Trager, *Scratchpad II Abbreviated Primer and Examples*, IBM Thomas J. Watson Research Center (edition of 28 June 1984). Scan: https://github.com/daly/axiom, `books/Newsletter.June84.pdf`. Domains, `add` and the condition on representations: "11 Keys to Scratchpad II", keys 10 and 11.
- *Aldor User Guide*, LaTeX sources in https://github.com/aldorlang/aldor, `aldor/aldorug`. `%`, `%%`, `add` and domain inheritance.
- E. Poll, S. Thompson, "The Type System of Aldor", Technical Report 11-99, Computing Laboratory, University of Kent at Canterbury (1999), https://kar.kent.ac.uk/21800/. Transparent and opaque definitions, equality of types.
- W. R. Cook, W. L. Hill, P. S. Canning, "Inheritance is not subtyping", *POPL* (1990) 125–135, https://www.cs.utexas.edu/~wcook/papers/InheritanceSubtyping90/CookPOPL90.pdf. The type of `self` under inheritance.
- axiom-developer, "Aldor %% bindings", 2006-03-14 and 15, https://lists.nongnu.org/archive/html/axiom-developer/2006-03/msg00143.html and msg00160.html.

## Category theory and logic

- S. Mac Lane, I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*, Springer Universitext (1992). Subobjects, images and pullbacks (ch. IV); assumptions as subobjects, FW27.
- M. Presburger, "Über die Vollständigkeit eines gewissen Systems der Arithmetik ganzer Zahlen, in welchem die Addition als einzige Operation hervortritt", *Comptes Rendus du I congrès de Mathématiciens des Pays Slaves*, Warszawa (1929) 92–101. Decidability of linear integer arithmetic; FW27.
- Yu. V. Matiyasevich, "Enumerable sets are Diophantine", *Soviet Math. Doklady* 11 (1970) 354–358. Hilbert's tenth problem; FW27.

## Operator calculus

- Z. Oziewicz, G. A. Vázquez Coutiño, "Categorical analysis", arXiv:math/0101115 (2001). Quasi-derivations, $`D(xy) = (Dx)y + x\,Dy + (Dx)(Dy)`$; future work FW15.

## Discussion

- fricas-devel, "Symbolic (unevaluated) Expressions", 2016-11-14 to 2017-02-25. https://groups.google.com/g/fricas-devel
- fricas-devel, "fricas: trigonometric simplification.", 2017-01-25 to 2017-02-21.
- fricas-devel, "[ANN] fricas-symbolic 0.1.0: symbolic (unevaluated) expressions for FriCAS", from 2026-12-12; Kurt Pagani's messages of 2026-12-13 and 2026-12-15 point to EXCALC, to Watt (2009, 2017) and to Oziewicz and Vázquez Coutiño (2001).
- FriCAS wiki: SandBoxSymbolicExpressions, SandBoxSymbolicTrig. https://wiki.fricas.org
