# Exports without an implementation in the FriCAS library

Supplement to problem 6 of the [list of FriCAS problems](../README.md). FriCAS `master` at `50fcb9c9`, 2026-12-22: 208 unconditional exports in 80 constructors have no code in the capsule, are not exported by the add-domain and have no default. A call stops with "Internal Error … is missing from domain".

## The compiler change

Branch `claude/upstream-missing-exports` on fricas-dev (`a5be480`). The Spad compiler has a report "Missing Exported Functions", but the list it prints, `$CheckVectorList`, was never filled. The branch fills it (`missingExports` in `src/interp/define.boot`). It is a warning; the constructor is still compiled. Conditional exports are not checked.

How the list was made and checked:

- Every `.spad` file of the library was compiled with the change, against the finished library.
- It was compared with [`library-checks.lisp`](../inheritance/library-checks.lisp), which reads the databases and was checked against `compiledLookup`. The two agree except in cases that were traced: two exports of `ModuleMonomial` that it inherits from a `Record`, which the script does not know; two of `UnivariateFormalPowerSeries` that are missing in its parent and reported there; and eight that appear under a wrong name in the database (problem 17).
- While FriCAS itself is built, the first database does not say which defaults have code. The check then accepts a default by name and signature. It reports 192 of the 208 then, and nothing else.
- Clean build, and `make check` with the same results as `master`.

## The list

Some may be deliberate, such as `=` where equality cannot be decided (`AnonymousFunction`). Others are documented operations that were never written, such as `binomial`, `poisson` and `geometric` in `RandomIntegerDistributions`, which are missing in the sources of 2007 too.

```
AlgebraGivenByStructuralConstants
    powerAssociative? : () -> Boolean
AlgebraicFunctionField
    ramified? : UP -> Boolean
    ramified? : F -> Boolean
    ramifiedAtInfinity? : () -> Boolean
    singular? : UP -> Boolean
    singular? : F -> Boolean
    singularAtInfinity? : () -> Boolean
AnonymousFunction
    = : (%,%) -> Boolean
AssociationList
    distance : (%,%) -> Integer
BrowserInformation
    group_by_condition : List Record(form: SExpression,condition: SExpression) -> List Record(grp_tag: SExpression,constrs: List Record(form: SExpression,condition: SExpression))
ChainComplex
    = : (%,%) -> Boolean
CoChainComplex
    = : (%,%) -> Boolean
CubicalComplexFactory
    moebiusBand : () -> FiniteCubicalComplex Integer
    kleinBottle : () -> FiniteCubicalComplex Integer
DirichletRing
    characteristic : () -> NonNegativeInteger
    = : (%,%) -> Boolean
Distribution
    = : (%,%) -> Boolean
DoubleFloat
    wilsonW : (%,%,%,%,%,%) -> %
    racahR : (%,%,%,%,%,%) -> %
    meixnerP : (%,%,%,%) -> %
    meixnerM : (%,%,%,%) -> %
    laguerreL : (%,%,%) -> %
    krawtchoukK : (%,%,%,%) -> %
    jacobiP : (%,%,%,%) -> %
    hermiteH : (%,%) -> %
    hahnS : (%,%,%,%,%) -> %
    hahnR : (%,%,%,%,%) -> %
    hahnQ : (%,%,%,%,%) -> %
    hahn_p : (%,%,%,%,%,%) -> %
    charlierC : (%,%,%) -> %
    riemannZeta : % -> %
    lerchPhi : (%,%,%) -> %
    jacobiTheta : (%,%) -> %
    jacobiZeta : (%,%) -> %
    kelvinKer : (%,%) -> %
    kelvinKei : (%,%) -> %
    kelvinBer : (%,%) -> %
    kelvinBei : (%,%) -> %
    legendreQ : (%,%,%) -> %
    legendreP : (%,%,%) -> %
    kummerU : (%,%,%) -> %
    kummerM : (%,%,%) -> %
    lommelS2 : (%,%,%) -> %
    lommelS1 : (%,%,%) -> %
    hankelH2 : (%,%) -> %
    hankelH1 : (%,%) -> %
    struveL : (%,%) -> %
    struveH : (%,%) -> %
    weberE : (%,%) -> %
    angerJ : (%,%) -> %
    whittakerW : (%,%,%) -> %
    whittakerM : (%,%,%) -> %
    weierstrassPInverse : (%,%,%) -> %
    weierstrassZeta : (%,%,%) -> %
    weierstrassSigma : (%,%,%) -> %
    polylog : (%,%) -> %
    Gamma : (%,%) -> %
    Beta : (%,%,%) -> %
    diracDelta : % -> %
    unitStep : % -> %
FiniteFieldCyclicGroupExtensionByPolynomial
    rank : () -> PositiveInteger
    coordinates : (%,Vector %) -> Vector GF
FiniteFieldExtensionByPolynomial
    rank : () -> PositiveInteger
    coordinates : (%,Vector %) -> Vector GF
FiniteFieldNormalBasisExtensionByPolynomial
    rank : () -> PositiveInteger
    coordinates : (%,Vector %) -> Vector GF
FiniteMoebiusFunction
    = : (%,%) -> Boolean
FinitePoset
    isAntiChain? : % -> Boolean
    isChain? : % -> Boolean
    lowerSet : % -> %
    upperSet : % -> %
    + : (%,%) -> %
    addArrow! : (%,Record(name: String,arrType: NonNegativeInteger,fromOb: NonNegativeInteger,toOb: NonNegativeInteger,xOffset: Integer,yOffset: Integer,map: List NonNegativeInteger)) -> %
    addObject! : (%,S) -> %
FortranCode
    = : (%,%) -> Boolean
FortranType
    = : (%,%) -> Boolean
FourierSeries
    characteristic : () -> NonNegativeInteger
FractionalIdealAsModule
    = : (%,%) -> Boolean
FreeDivisionAlgebra
    rightFamily : % -> List OutputForm
    exquo : (%,%) -> Union(%,failed)
FullPartialFractionExpansion
    = : (%,%) -> Boolean
FunctionGraph
    flatten : DirectedGraph % -> %
    addArrow! : (%,String,NonNegativeInteger,NonNegativeInteger,List NonNegativeInteger) -> %
    addArrow! : (%,Record(name: String,arrType: NonNegativeInteger,fromOb: NonNegativeInteger,toOb: NonNegativeInteger,xOffset: Integer,yOffset: Integer,map: List NonNegativeInteger)) -> %
GeneralQuaternion
    reducedSystem : Matrix % -> Matrix R
    reducedSystem : (Matrix %,Vector %) -> Record(mat: Matrix R,vec: Vector R)
GeneralTriangularSet
    zeroSetSplitIntoTriangularSystems : List P -> List Record(close: %,open: List P)
    zeroSetSplit : List P -> List %
GeneralizedFiniteMoebiusFunction
    canonicalMoebiusFunction : List P -> %
GeneralizedUnivariatePowerSeries
    construct : List Record(k: Expon,c: Coef) -> %
GraphImage
    = : (%,%) -> Boolean
HyperellipticFiniteDivisor
    divisor : (F,F,Integer) -> %
ILogic
    _|_ : () -> %
    T : () -> %
IdealDecompositionPackage
    prime? : PolynomialIdeal(Fraction Integer,DirectProduct(# vl,NonNegativeInteger),OrderedVariableList vl,DistributedMultivariatePolynomial(vl,Fraction Integer)) -> Boolean
IndexedBits
    true : () -> %
    false : () -> %
InnerPrimeField
    coordinates : (%,Vector %) -> Vector %
    rank : () -> PositiveInteger
InnerSparseUnivariatePowerSeries
    center : % -> Coef
    variable : % -> Symbol
    pole? : % -> Boolean
    construct : List Record(k: Integer,c: Coef) -> %
    coerce : % -> OutputForm
InnerTaylorSeries
    coerce : % -> OutputForm
IntegrationResult
    = : (%,%) -> Boolean
JetBundlePolynomial
    differentiate : (%,Symbol) -> %
JetBundleXExpression
    function : (Symbol,List %) -> %
JetDifferential
    lie : (JetVectorField(JB,D),%) -> %
    = : (%,%) -> Boolean
JetLazyFunction
    exquo : (%,%) -> Union(%,failed)
JetVectorField
    = : (%,%) -> Boolean
KeyedAccessFile
    flush : % -> Void
LatticeJoinOfMeets
    _|_ : () -> %
    T : () -> %
LatticeMeetOfJoins
    _|_ : () -> %
    T : () -> %
List
    distance : (%,%) -> Integer
MachineFloat
    bits : () -> PositiveInteger
    order : % -> Integer
    float : (Integer,Integer,PositiveInteger) -> %
    / : (%,Integer) -> %
    convert : % -> String
    convert : % -> DoubleFloat
    convert : % -> Float
ModMonic
    characteristic : () -> NonNegativeInteger
MultifunctionGraph
    flatten : DirectedGraph % -> %
    addArrow! : (%,String,NonNegativeInteger,NonNegativeInteger,List NonNegativeInteger) -> %
    addArrow! : (%,Record(name: String,arrType: NonNegativeInteger,fromOb: NonNegativeInteger,toOb: NonNegativeInteger,xOffset: Integer,yOffset: Integer,map: List NonNegativeInteger)) -> %
MultivariateSquareFree
    check : (List Record(factor: SparseUnivariatePolynomial R,exponent: NonNegativeInteger),List Record(factor: SparseUnivariatePolynomial R,exponent: NonNegativeInteger)) -> Boolean
Octonion
    elt : (%,Integer) -> R
    powerAssociative? : () -> Boolean
    coordinates : (%,Vector %) -> Vector R
    someBasis : () -> Vector %
OpenMathError
    = : (%,%) -> Boolean
Palette
    = : (%,%) -> Boolean
PendantTree
    distance : (%,%) -> Integer
    map : (S -> S,%) -> %
    empty : () -> %
    copy : % -> %
PlaneAlgebraicCurvePlot
    yRange : % -> Segment DoubleFloat
    xRange : % -> Segment DoubleFloat
PolynomialIdeal
    backOldPos : Record(mval: Matrix F,invmval: Matrix F,genIdeal: %) -> %
    generalPosition : (%,List VarSet) -> Record(mval: Matrix F,invmval: Matrix F,genIdeal: %)
QuasiAlgebraicSet
    = : (%,%) -> Boolean
RadicalFunctionField
    ramifiedAtInfinity? : () -> Boolean
    singularAtInfinity? : () -> Boolean
RandomIntegerDistributions
    binomial : (Integer,Fraction Integer) -> () -> Integer
    poisson : Fraction Integer -> () -> Integer
    geometric : Fraction Integer -> () -> Integer
RegularTriangularSet
    lastSubResultantElseSplit : (P,P,%) -> Union(P,List %)
    invertibleElseSplit? : (P,%) -> Union(Boolean,List %)
    zeroSetSplitIntoTriangularSystems : List P -> List Record(close: %,open: List P)
SingleInteger
    true : () -> %
    false : () -> %
SparseMultivariateTaylorSeries
    polynomial : (%,NonNegativeInteger,NonNegativeInteger) -> Polynomial Coef
    polynomial : (%,NonNegativeInteger) -> Polynomial Coef
    order : (%,Var,NonNegativeInteger) -> NonNegativeInteger
    order : (%,Var) -> NonNegativeInteger
    eval : (%,List Equation %) -> %
    construct : List Record(k: IndexedExponents Var,c: Coef) -> %
    degree : % -> IndexedExponents Var
    leadingMonomial : % -> %
    leadingCoefficient : % -> Coef
SparseUnivariateTaylorSeries
    construct : List Record(k: NonNegativeInteger,c: Coef) -> %
SplittingTree
    distance : (%,%) -> Integer
SquareFreeRegularTriangularSet
    lastSubResultantElseSplit : (P,P,%) -> Union(P,List %)
    invertibleElseSplit? : (P,%) -> Union(Boolean,List %)
    zeroSetSplitIntoTriangularSystems : List P -> List Record(close: %,open: List P)
Stream
    new : (NonNegativeInteger,S) -> %
SuchThat
    = : (%,%) -> Boolean
SymmetryAnalysis
    linearize : List JetBundleExpression JetBundleSymAna(JB1,xi,eta) -> List JetBundleLinearFunction(JetBundleSymAna(JB1,xi,eta),JetBundleXExpression JetBundleSymAna(JB1,xi,eta))
    detSysNS : List JetBundleExpression JB1 -> List JetBundleExpression JetBundleSymAna(JB1,xi,eta)
    detSysNS : (List JetBundleExpression JB1,JetVectorField(JB1,JetBundleExpression JB1)) -> List JetBundleExpression JB1
SystemODESolver
    solveInField : (Matrix LO,Vector F,(LO,F) -> Record(particular: Union(F,failed),basis: List F)) -> Record(particular: Union(Vector F,failed),basis: List Vector F)
TexFormat
    convert : (OutputForm,Integer,OutputForm) -> %
    = : (%,%) -> Boolean
ThreeDimensionalMatrix
    map : (R -> R,%) -> %
ThreeDimensionalViewport
    = : (%,%) -> Boolean
ThreeSpace
    lllp : % -> List List List Point R
    = : (%,%) -> Boolean
Tree
    cyclic? : % -> Boolean
TwoDimensionalViewport
    getPickedPoints : % -> List Point DoubleFloat
    = : (%,%) -> Boolean
UndirectedGraph
    flatten : DirectedGraph % -> %
UnivariateLaurentSeriesConstructor
    construct : List Record(k: Integer,c: Coef) -> %
UnivariatePuiseuxSeriesConstructor
    construct : List Record(k: Fraction Integer,c: Coef) -> %
    coerce : % -> OutputForm
UnivariateTaylorSeries
    construct : List Record(k: NonNegativeInteger,c: Coef) -> %
WeightedGraph
    flatten : DirectedGraph % -> %
    addArrow! : (%,String,NonNegativeInteger,NonNegativeInteger,List NonNegativeInteger) -> %
XPBWPolynomial
    maxdeg : % -> FreeMonoid VarSet
    monomial : (R,FreeMonoid VarSet) -> %
    rquo : (%,%) -> %
    rquo : (%,FreeMonoid VarSet) -> %
    rquo : (%,VarSet) -> %
    lquo : (%,%) -> %
    lquo : (%,FreeMonoid VarSet) -> %
    lquo : (%,VarSet) -> %
    coef : (%,%) -> R
    coef : (%,FreeMonoid VarSet) -> R
    mindegTerm : % -> Record(k: FreeMonoid VarSet,c: R)
    mindeg : % -> FreeMonoid VarSet
    * : (VarSet,%) -> %
    coerce : FreeMonoid VarSet -> %
    retractIfCan : % -> Union(FreeMonoid VarSet,failed)
    retractIfCan : % -> Union(R,failed)
    characteristic : () -> NonNegativeInteger
```
