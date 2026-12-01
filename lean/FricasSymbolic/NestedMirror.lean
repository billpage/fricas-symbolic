import FricasSymbolic.RingMirror

/-!
# The nested rungs of `GeneralSymbolicExpression`, mirrored from the Spad code

Plan §5.3 (option 2) and §5.8; decision 0015. The rungs P4, P4 + M4 and P4 + M5
(`linear`, with `powers`, with `quotients`) normalise bottom-up: each arithmetic
constructor of `GeneralSymbolicExpression(R, A)` (`src/algebra/gsexpr.spad`) takes the
normal forms of its operands apart into a linear combination (`lfac`) or a power product
(`pfac`), combines the data, and rebuilds a tree (`linBuild`, `prodBuild`). A sum that is a
factor is stored as content times primitive part (`primSum`), and a product with a negative
coefficient as the negation of the positive one (`snorm`).

This file follows that code clause by clause on the trees of part 2 (`Order.Tree`, the
`InputForm` of a node), for `R = Integer` and `A` within `identities`, `numerals`,
`associativity`, `commutativity`, `linear`, `powers`, `quotients` (`annihilation`,
`involutions`, `ring` and `field` are not mirrored). The node's head (`hd`) is read off its
form: a numeral is a leaf (`%lift`), and the constructors never build a node whose form is a
numeral. The `value` field of a node (its value in `Expression R`) is not mirrored; it does
not affect the form.

The functions are `partial` (mutually recursive, as in the Spad code): they are for
evaluation, and the differential test `Check` runs the same pseudo-random terms through
them and through FriCAS (`lean/crosscheck/ringcheck.spad`, which works for any `A`).
-/

namespace FricasSymbolic.NestedMirror

open FricasSymbolic.Order Tree
open FricasSymbolic.RingMirror (teq isNum numNode intNode arith intExp insertLt sortLt facNode
  mulChain)

/-- The axiom groups the mirror covers. -/
structure NAx where
  id : Bool := true
  num : Bool := true
  assoc : Bool := true
  comm : Bool := true
  linr : Bool := true
  powr : Bool := false
  quor : Bool := false

/-- The head of a node: `%lift` for leaves (numerals, symbols), the operator otherwise. -/
def hd (t : Tree) : String :=
  if isNum t then "%lift" else
  match t with
  | node (sym h) _ => h
  | _ => "%lift"

def kids : Tree → List Tree
  | node _ l => l
  | _ => []

/-- `numVal`. -/
def nv (t : Tree) : ℚ := Order.Tree.val t

/-- `lit?`. -/
def lit (t : Tree) (q : ℚ) : Bool := isNum t && nv t == q

/-- `sum?`. -/
def isSum (t : Tree) : Bool := hd t == "+" || hd t == "-"

def first (l : List Tree) : Tree := l.headD (int 0)
def second (l : List Tree) : Tree := (l.drop 1).headD (int 0)

/-- `chain(s, t)`: the operands of a left-nested chain of `s`. -/
partial def chain (s : String) (t : Tree) : List Tree :=
  if hd t == s then chain s (first (kids t)) ++ [second (kids t)] else [t]

/-- Insertion of a term into a list sorted by its monomial. -/
def insertM (a : Tree × ℚ) : List (Tree × ℚ) → List (Tree × ℚ)
  | [] => [a]
  | b :: bs => if lt a.1 b.1 then a :: b :: bs else b :: insertM a bs

def sortM (l : List (Tree × ℚ)) : List (Tree × ℚ) := l.foldr insertM []

/-- `mergeF`: factors with the same base merged, exponent sum `0` dropped. -/
def mergeF (fs : List (Tree × ℤ)) : List (Tree × ℤ) :=
  let ms := fs.foldl (fun acc (b, e) =>
    match acc.findIdx? (fun g => teq g.1 b) with
    | some i => acc.modify i (fun g => (g.1, g.2 + e))
    | none => acc ++ [(b, e)]) []
  ms.filter (·.2 ≠ 0)

/-- `mergeT`: terms with the same monomial merged, coefficient sum `0` dropped. -/
def mergeT (ts : List (Tree × ℚ)) : List (Tree × ℚ) :=
  let ms := ts.foldl (fun acc (m, c) =>
    match acc.findIdx? (fun g => teq g.1 m) with
    | some i => acc.modify i (fun g => (g.1, g.2 + c))
    | none => acc ++ [(m, c)]) []
  ms.filter (·.2 ≠ 0)

/-- `prodBuild`: the numeral, the factors with positive exponent sorted, over the factors
with negative exponent sorted. -/
def prodBuild (c : ℚ) (fs : List (Tree × ℤ)) : Tree :=
  if c = 0 then numNode 0 else
  let ms := mergeF fs
  let pl := sortLt ((ms.filter (0 < ·.2)).map fun (b, e) => facNode b e)
  let nl := sortLt ((ms.filter (·.2 < 0)).map fun (b, e) => facNode b (-e))
  let num := mulChain c pl
  if nl = [] then num else arith "/" [num, mulChain 1 nl]

/-- `acNormal`: operands sorted, numerals folded, zero factors (under `linear`) and
identities dropped, built left-nested. -/
def acNormal (A : NAx) (s : String) (l0 : List Tree) : Tree :=
  let l1 := sortLt l0
  let l2 :=
    if A.num then
      let ns := l1.filter isNum
      if ns.length > 1 then
        let c := (ns.drop 1).foldl (fun c t => if s = "+" then c + nv t else c * nv t)
          (nv (first ns))
        numNode c :: l1.filter (fun t => !isNum t)
      else l1
    else l1
  let unit : ℚ := if s = "+" then 0 else 1
  if s = "*" && A.linr && l2.any (lit · 0) then numNode 0 else
  let l3 := if A.id then l2.filter (fun t => !lit t unit) else l2
  match l3 with
  | [] => numNode unit
  | r :: rs => rs.foldl (fun acc t => arith s [acc, t]) r

/-- `linBuild` with the product `numNode(pc) * m` passed in (it is `*` itself when `powers`
is not in `A`). -/
def linBuildWith (A : NAx) (mulc : ℚ → Tree → Tree) (pfacF : Tree → ℚ × List (Tree × ℤ))
    (c0 : ℚ) (ts : List (Tree × ℚ)) : Tree :=
  let ms := sortM (mergeT ts)
  match ms with
  | [] => numNode c0
  | _ =>
    let trm (m : Tree) (c : ℚ) : Tree :=
      let pc := |c|
      if pc = 1 then m
      else if A.powr then (let pm := pfacF m; prodBuild (pc * pm.1) (mergeF pm.2))
      else mulc pc m
    let step (acc : Option Tree) (mc : Tree × ℚ) : Option Tree :=
      let t := trm mc.1 mc.2
      match acc with
      | none => some (if 0 < mc.2 then t else arith "-" [t])
      | some a => some (if 0 < mc.2 then arith "+" [a, t] else arith "-" [a, t])
    let acc := (ms.foldl step none).getD (numNode 0)
    if c0 = 0 then acc
    else if 0 < c0 then arith "+" [acc, numNode |c0|] else arith "-" [acc, numNode |c0|]

mutual

/-- `pfac`: a normal form as a numeral times factors `b^e`. -/
partial def pfac (A : NAx) (t : Tree) : ℚ × List (Tree × ℤ) :=
  if isNum t then (nv t, [])
  else if hd t == "*" then
    (chain "*" t).foldl (fun acc f => let r := pfac A f; (acc.1 * r.1, acc.2 ++ r.2)) (1, [])
  else if A.quor && hd t == "/" then
    let n := pfac A (first (kids t))
    let d := pfac A (second (kids t))
    (n.1 / d.1, n.2 ++ d.2.map fun (b, e) => (b, -e))
  else match intExp t with
  | some k =>
    if 1 ≤ k || A.quor then
      let r := pfac A (first (kids t))
      (r.1 ^ k, r.2.map fun (b, e) => (b, e * k))
    else pfacSum A t
  | none => pfacSum A t

/-- The last clauses of `pfac`: a sum is content times its primitive part. -/
partial def pfacSum (A : NAx) (t : Tree) : ℚ × List (Tree × ℤ) :=
  if A.linr && isSum t then
    let r := primSum A t
    if isSum r.2 then (r.1, [(r.2, 1)])
    else let q := pfac A r.2; (r.1 * q.1, q.2)
  else (1, [(t, 1)])

/-- `coefMono`: a term as (monomial, coefficient). -/
partial def coefMono (A : NAx) (t : Tree) : Tree × ℚ :=
  if A.powr then
    let r := pfac A t
    (prodBuild 1 r.2, r.1)
  else if hd t == "*" then
    let fs := chain "*" t
    if isNum (first fs) then
      let rs := fs.drop 1
      ((rs.drop 1).foldl (fun m f => arith "*" [m, f]) (first rs), nv (first fs))
    else (t, 1)
  else (t, 1)

/-- `lfac`: a normal form as a constant plus terms `c·m`. -/
partial def lfac (A : NAx) (t : Tree) : ℚ × List (Tree × ℚ) :=
  if isNum t then (nv t, [])
  else if hd t == "+" then
    let a := lfac A (first (kids t))
    let b := lfac A (second (kids t))
    (a.1 + b.1, a.2 ++ b.2)
  else if hd t == "-" && (kids t).length = 2 then
    let a := lfac A (first (kids t))
    let b := lfac A (second (kids t))
    (a.1 - b.1, a.2 ++ b.2.map fun (m, c) => (m, -c))
  else if hd t == "-" then
    let a := lfac A (first (kids t))
    (-a.1, a.2.map fun (m, c) => (m, -c))
  else
    let r := coefMono A t
    if isNum r.1 then (r.2 * nv r.1, []) else (0, [r])

/-- `linBuild`. -/
partial def linBuild (A : NAx) (c0 : ℚ) (ts : List (Tree × ℚ)) : Tree :=
  linBuildWith A (fun c m => nMul A (numNode c) m) (pfac A) c0 ts

/-- `scaled`. -/
partial def scaled (A : NAx) (c : ℚ) (x : Tree) : Tree :=
  let a := lfac A x
  linBuild A (c * a.1) (a.2.map fun (m, d) => (m, c * d))

/-- `mulNormal`: a numeral times a sum is distributed under `linear`. -/
partial def mulNormal (A : NAx) (c : ℚ) (fs : List (Tree × ℤ)) : Tree :=
  let ms := mergeF fs
  match ms with
  | [(b, 1)] => if A.linr && c ≠ 1 && isSum b then scaled A c b else prodBuild c ms
  | _ => prodBuild c ms

/-- `primSum`: a sum as content times primitive part (decision 0015). -/
partial def primSum (A : NAx) (t : Tree) : ℚ × Tree :=
  let a := lfac A t
  let ts := sortM a.2
  let qs := ts.map (·.2) ++ (if a.1 ≠ 0 then [a.1] else [])
  let d : ℕ := qs.foldl (fun d q => Nat.lcm d q.den) 1
  let g : ℕ := qs.foldl (fun g q => Nat.gcd g (q.num * ((d / q.den : ℕ) : ℤ)).natAbs) 0
  let k0 : ℚ := (g : ℚ) / d
  let k : ℚ := if (ts.headD (int 0, 1)).2 < 0 then -k0 else k0
  if k = 1 then (1, t)
  else (k, linBuild A (a.1 / k) (ts.map fun (m, c) => (m, c / k)))

/-- `snorm`: a product with a negative coefficient is the negation of the positive one. -/
partial def snorm (A : NAx) (r : Tree) : Tree :=
  if !A.linr || isNum r || isSum r then r
  else
    let cm := coefMono A r
    if cm.2 < 0 then linBuild A 0 [cm] else r

/-- `x * y`. -/
partial def nMul (A : NAx) (x y : Tree) : Tree :=
  if A.num && isNum x && isNum y then numNode (nv x * nv y)
  else if A.id && lit x 1 then y
  else if A.id && lit y 1 then x
  else if A.powr then
    let a := pfac A x
    let b := pfac A y
    snorm A (mulNormal A (a.1 * b.1) (a.2 ++ b.2))
  else if A.comm && A.assoc && A.linr then
    let ops := (chain "*" x ++ chain "*" y).foldl (fun ops o =>
      if hd o == "+" || hd o == "-" then
        let s := primSum A o
        ops ++ (numNode s.1 :: chain "*" s.2)
      else ops ++ [o]) []
    let r := acNormal A "*" ops
    let cm := coefMono A r
    if cm.2 ≠ 1 && isSum cm.1 then scaled A cm.2 cm.1 else snorm A r
  else if A.comm && A.assoc then acNormal A "*" (chain "*" x ++ chain "*" y)
  else arith "*" [x, y]

end

/-- `x + y`. -/
partial def nAdd (A : NAx) (x y : Tree) : Tree :=
  if A.num && isNum x && isNum y then numNode (nv x + nv y)
  else if A.linr then
    let a := lfac A x
    let b := lfac A y
    linBuild A (a.1 + b.1) (a.2 ++ b.2)
  else if A.id && lit x 0 then y
  else if A.id && lit y 0 then x
  else if A.comm && A.assoc then acNormal A "+" (chain "+" x ++ chain "+" y)
  else arith "+" [x, y]

/-- `- x`. -/
partial def nNeg (A : NAx) (x : Tree) : Tree :=
  if A.num && isNum x then numNode (-nv x)
  else if A.id && lit x 0 then numNode 0
  else if A.linr then scaled A (-1) x
  else arith "-" [x]

/-- `x - y`. -/
partial def nSub (A : NAx) (x y : Tree) : Tree :=
  if A.num && isNum x && isNum y then numNode (nv x - nv y)
  else if A.linr then
    let a := lfac A x
    let b := lfac A y
    linBuild A (a.1 - b.1) (a.2 ++ b.2.map fun (m, c) => (m, -c))
  else if A.id && lit y 0 then x
  else if A.id && lit x 0 then nNeg A y
  else arith "-" [x, y]

/-- `x / y`. -/
partial def nDiv (A : NAx) (x y : Tree) : Tree :=
  if A.num && isNum x && isNum y then numNode (nv x / nv y)
  else if A.quor then
    let a := pfac A x
    let b := pfac A y
    snorm A (mulNormal A (a.1 / b.1) (a.2 ++ b.2.map fun (f, e) => (f, -e)))
  else if A.id && lit y 1 then x
  else arith "/" [x, y]

/-- `x ^ n`. -/
partial def nPow (A : NAx) (x : Tree) (n : ℤ) : Tree :=
  if A.num && isNum x then numNode (nv x ^ n)
  else if A.id && n = 1 then x
  else if A.id && n = 0 then numNode 1
  else if A.powr && (1 ≤ n || (A.quor && n ≠ 0)) then
    let a := pfac A x
    snorm A (mulNormal A (a.1 ^ n) (a.2.map fun (f, e) => (f, e * n)))
  else arith "^" [x, intNode n]

/-! ## The differential test (with `lean/crosscheck/ringcheck.spad`) -/

namespace Check

open FricasSymbolic.RingMirror.Check (nxt pick checksum)

def leaf (safe : Bool) : RingMirror.Check.GenM Tree := do
  let j ← pick 7
  return match j with
    | 0 => if safe then numNode 3 else numNode 0
    | 1 => numNode 1
    | 2 => numNode 2
    | 3 => numNode (-1)
    | 4 => sym "x"
    | 5 => sym "y"
    | _ => sym "z"

/-- The generator of `LeanRingCheck(A)`. -/
def gen (A : NAx) : ℕ → Bool → RingMirror.Check.GenM Tree
  | 0, safe => leaf safe
  | d + 1, true => do
    let k ← pick 4
    match k with
    | 1 => do let a ← gen A d true; let b ← gen A d true; return nMul A a b
    | 2 => do
      let e : ℤ := ((← pick 5 : ℕ) : ℤ) - 1
      let a ← gen A d true
      return nPow A a e
    | 3 => do let a ← gen A d true; return nNeg A a
    | _ => leaf true
  | d + 1, false => do
    let k ← pick 9
    match k with
    | 1 => do let a ← gen A d false; let b ← gen A d false; return nAdd A a b
    | 2 => do let a ← gen A d false; let b ← gen A d false; return nSub A a b
    | 3 => do let a ← gen A d false; return nNeg A a
    | 4 => do let a ← gen A d false; let b ← gen A d false; return nMul A a b
    | 5 => do
      let a ← gen A d false; let c : ℚ := ((← pick 4 : ℕ) : ℚ) + 1
      return nDiv A a (numNode c)
    | 6 => do let a ← gen A d false; let b ← gen A d true; return nDiv A a b
    | 7 => do
      let e : ℤ := ((← pick 5 : ℕ) : ℤ) - 1
      let a ← gen A d (decide (e < 0))
      return nPow A a e
    | _ => leaf false

def forms (A : NAx) (s0 n d : ℕ) : List String :=
  (((List.range n).mapM fun _ => gen A d false).run' s0).map RingMirror.str

/-- `[n, checksum]`, as `run(s0, n, d)$LeanRingCheck(A)` returns it. -/
def run (A : NAx) (s0 n d : ℕ) : List ℕ := [n, checksum (forms A s0 n d)]

/-- P4: `[identities, numerals, associativity, commutativity, linear]`. -/
def P4 : NAx := {}
/-- P4 + M4: with `powers`. -/
def P4M4 : NAx := { powr := true }
/-- P4 + M5: with `powers` and `quotients`. -/
def P4M5 : NAx := { powr := true, quor := true }

end Check

end FricasSymbolic.NestedMirror
