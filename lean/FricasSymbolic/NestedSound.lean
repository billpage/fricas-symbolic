import FricasSymbolic.NestedMirror
import FricasSymbolic.Nested
import FricasSymbolic.RingReadback

/-!
# The mirror of P4 + M4 is sound

Plan §5.9, steps 2 and 3, for the rung P4 + M4 (`identities`, `numerals`, `associativity`,
`commutativity`, `linear`, `powers`).

* `rdQ : Tree → Q` reads a tree as a class of terms modulo the rules (`Nested.Q`), clause by
  clause as the mirror takes trees apart: a numeral is its value, `+`, `-`, `*` and a power
  with a positive integer exponent are the operations of `Q`, and an atom (a symbol, a
  quotient, a power with an exponent below `1`) is the class of the term it stands for.
* **Soundness** (`nf_sound`): if the mirror's normaliser `nf` (the constructors of
  `NestedMirror` applied bottom-up) returns a tree for a defined term `t`, the tree reads as
  the class of `t`. So two defined terms with the same normal form are equal under the rules
  (`nf_eq_imp`), which is the "→" half of (N1)/(N2) for the code.

The functions of the mirror are defined with `partial_fixpoint`; the statements here are
partial correctness, proved with `pfac.partial_correctness`, one property for each function
of the mutual block.
-/

namespace FricasSymbolic.NestedSound

open FricasSymbolic.Order Tree
open FricasSymbolic.NestedMirror
open FricasSymbolic.Nested
open FricasSymbolic.Field
open FricasSymbolic.RingMirror (isNum numNode intNode arith intExp sortLt facNode mulChain
  isNum_numNode val_numNode isNum_node2 numeralForm_node2)

/-! ## Atoms: classes of terms that the mirror does not take apart -/

/-- A context `f` whose definedness depends only on the value of the hole keeps classes. -/
theorem cls_congr1 (f : Term → Term)
    (hf : ∀ a a', GStep nA nG a a' → GStep nA nG (f a) (f a'))
    (hval : ∀ x y, phiF x = phiF y → phiF (f x) = phiF (f y)) {a a' : Term}
    (h : NEq a a') : cls (f a) = cls (f a') := by
  have hv : phiF (f a) = phiF (f a') := hval _ _ (NEq.val h)
  by_cases hd : DF (f a)
  · have hd' := DF_of_val hv hd
    rw [cls_eq hd, cls_eq hd']
    exact Quotient.sound (NEq.lift_val f hf hval h hd)
  · have hd' : ¬ DF (f a') := fun h' => hd (DF_of_val hv.symm h')
    simp [cls, hd, hd']

/-- Division of classes: the class of `a / b`, `0` if it is undefined. -/
noncomputable def divQ : Q → Q → Q :=
  Quotient.lift₂ (fun s t : NT => cls (.div s.1 t.1)) (by
    intro a b a' b' ha hb
    exact (cls_congr1 (fun z => .div z b.1) (fun _ _ h => GStep.div_l _ h)
      (fun _ _ h => phiF_div_l h) ha).trans
      (cls_congr1 (fun z => .div a'.1 z) (fun _ _ h => GStep.div_r _ h)
      (fun _ _ h => phiF_div_r h) hb))

theorem divQ_mk (a b : Term) (ha : DF a) (hb : DF b) : divQ (mkQ a ha) (mkQ b hb) = cls (.div a b) :=
  rfl

/-- A power with an integer exponent, as an atom: the class of `a ^ n`. -/
noncomputable def zpowQ (n : ℤ) : Q → Q :=
  Quotient.lift (fun s : NT => cls (.pow s.1 n)) (by
    intro a a' ha
    exact cls_congr1 (fun z => .pow z n) (fun _ _ h => GStep.pow n h)
      (fun _ _ h => phiF_pow_c h) ha)

theorem zpowQ_mk (n : ℤ) (a : Term) (ha : DF a) : zpowQ n (mkQ a ha) = cls (.pow a n) := rfl

/-! ## Reading a tree as a class -/

/-- `rdQ`: a tree read as a class, as the mirror takes it apart (`lfac`, `pfac`). -/
noncomputable def rdQ (t : Tree) : Q :=
  if isNum t then Tree.val t • (1 : Q) else
  match t with
  | sym s => cls (.var s)
  | node (sym "+") [a] => rdQ a
  | node (sym "+") (a :: b :: _) => rdQ a + rdQ b
  | node (sym "-") [a, b] => rdQ a - rdQ b
  | node (sym "-") (a :: _) => - rdQ a
  | node (sym "*") [a, b] => rdQ a * rdQ b
  | node (sym "/") [a, b] => divQ (rdQ a) (rdQ b)
  | node (sym "^") [b, e] =>
    match intExp (node (sym "^") [b, e]) with
    | some k => if 1 ≤ k then rdQ b ^ k.toNat else zpowQ k (rdQ b)
    | none => 0
  | _ => 0

theorem ite_false' {α : Type*} {c : Bool} (h : c = false) (a b : α) :
    (if c = true then a else b) = b := by simp [h]

theorem rdQ_num {t : Tree} (h : isNum t = true) : rdQ t = Tree.val t • (1 : Q) := by
  unfold rdQ; simp [h]

theorem rdQ_numNode (q : ℚ) : rdQ (numNode q) = q • (1 : Q) := by
  rw [rdQ_num (isNum_numNode q), val_numNode]

theorem rdQ_int0 : rdQ (int 0) = 0 := by
  rw [rdQ_num (by rfl)]; simp [Tree.val, numeralForm]

theorem rdQ_add (a b : Tree) : rdQ (arith "+" [a, b]) = rdQ a + rdQ b := by
  rw [arith, rdQ, ite_false' (isNum_node2 (h := "+") (by decide) a b)]

theorem rdQ_sub (a b : Tree) : rdQ (arith "-" [a, b]) = rdQ a - rdQ b := by
  rw [arith, rdQ, ite_false' (isNum_node2 (h := "-") (by decide) a b)]

theorem rdQ_mul (a b : Tree) : rdQ (arith "*" [a, b]) = rdQ a * rdQ b := by
  rw [arith, rdQ, ite_false' (isNum_node2 (h := "*") (by decide) a b)]

theorem rdQ_neg (a : Tree) : rdQ (arith "-" [a]) = - rdQ a := by
  have h1 : numeralForm (node (sym "-") [a]) = (numeralForm a).map fun p => (p.1, -p.2) := by
    simp [numeralForm]
  by_cases h : isNum a = true
  · have h2 : isNum (node (sym "-") [a]) = true := by
      simp only [isNum, h1, Option.isSome_map]; exact h
    rw [arith, rdQ_num h2, rdQ_num h]
    simp only [Tree.val, h1]
    cases hn : numeralForm a <;> simp [neg_smul]
  · have h2 : isNum (node (sym "-") [a]) = false := by
      simp only [isNum, h1, Option.isSome_map]; simpa [isNum] using h
    rw [arith, rdQ, ite_false' h2]; simp

/-- The head of a node that is not a numeral. -/
theorem hd_spec {t : Tree} {h : String} (hh : hd t = h) (hn : h ≠ "%lift") :
    isNum t = false ∧ ∃ l, t = node (sym h) l := by
  unfold hd at hh
  by_cases hi : isNum t = true
  · simp only [hi, ↓reduceIte] at hh; exact absurd hh.symm hn
  · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hh
    refine ⟨by simpa using hi, ?_⟩
    rcases t with _ | _ | _ | _ | _ | ⟨f, l⟩
    all_goals try (dsimp only at hh; exact absurd hh.symm hn)
    rcases f with _ | _ | g | _ | _ | _
    all_goals try (dsimp only at hh; exact absurd hh.symm hn)
    dsimp only at hh; exact ⟨l, by rw [hh]⟩

theorem rdQ_plus (l : List Tree) (hn : isNum (node (sym "+") l) = false) :
    rdQ (node (sym "+") l) = rdQ (first l) + rdQ (second l) := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;>
    (rw [rdQ, ite_false' hn] <;> simp [first, second, rdQ_int0])

theorem rdQ_minus2 (a b : Tree) : rdQ (node (sym "-") [a, b]) = rdQ a - rdQ b :=
  rdQ_sub a b

theorem rdQ_minus1 (l : List Tree) (hn : isNum (node (sym "-") l) = false)
    (hl : l.length ≠ 2) : rdQ (node (sym "-") l) = - rdQ (first l) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · rw [rdQ, ite_false' hn] <;> simp [first, rdQ_int0]
  · rw [rdQ, ite_false' hn] <;> simp [first]
  · simp at hl
  · rw [rdQ, ite_false' hn] <;> simp [first]

theorem rdQ_chain (t : Tree) : ((chain "*" t).map rdQ).prod = rdQ t := by
  induction t using chain.induct "*" with
  | case1 h a b hh iha =>
    rw [chain, ite_eq_left_iff.2 (fun h => absurd hh h)]
    have ⟨_, l, hl⟩ := hd_spec (beq_iff_eq.1 hh) (by decide)
    simp only [node.injEq, sym.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    rw [List.map_append, List.prod_append, iha, List.map_singleton, List.prod_singleton]
    exact (rdQ_mul a b).symm
  | case2 h a b hh => rw [chain, ite_eq_right_iff.2 (fun h => absurd h hh)]; simp
  | case3 t ht =>
    have : chain "*" t = [t] := by
      unfold chain; split
      · next h a b => exact absurd rfl (ht h a b)
      · rfl
    simp [this]

theorem intExp_int (b : Tree) (n : ℕ) : intExp (node (sym "^") [b, int n]) = some n := by
  simp [intExp, numeralForm]

theorem rdQ_pow (b e : Tree) {k : ℤ} (he : intExp (node (sym "^") [b, e]) = some k)
    (hk : 1 ≤ k) : rdQ (node (sym "^") [b, e]) = rdQ b ^ k.toNat := by
  rw [rdQ, ite_false' (isNum_node2 (h := "^") (by decide) b e)]; simp [he, hk]

theorem rdQ_facNode (b : Tree) (n : ℕ) (hn : n ≠ 0) : rdQ (facNode b n) = rdQ b ^ n := by
  unfold facNode
  by_cases h1 : n = 1
  · subst h1; simp
  · have h1' : ¬ ((n : ℤ) = 1) := by exact_mod_cast h1
    have : intNode (n : ℤ) = int (n : ℤ) := by simp [intNode]
    rw [ite_eq_right h1', arith, this, rdQ_pow b _ (intExp_int b n) (by omega)]
    simp

theorem rdQ_foldl_mul (rs : List Tree) (r : Tree) :
    rdQ (rs.foldl (fun acc t => arith "*" [acc, t]) r) = rdQ r * (rs.map rdQ).prod := by
  induction rs generalizing r with
  | nil => simp
  | cons t rs ih => rw [List.foldl_cons, ih, rdQ_mul]; simp [mul_assoc]

theorem rdQ_mulChain (c : ℚ) (fs : List Tree) : rdQ (mulChain c fs) = c • (fs.map rdQ).prod := by
  unfold mulChain
  by_cases h : c ≠ 1 ∨ fs = []
  · simp only [h, ↓reduceIte, rdQ_foldl_mul, rdQ_numNode, smul_mulQ, one_mul]
  · simp only [h, ↓reduceIte]
    simp only [ne_eq, not_or, not_not] at h
    obtain ⟨rfl, hfs⟩ := h
    obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil hfs
    simp [rdQ_foldl_mul]

/-! ## Lists: merging and sorting keep sums and products -/

theorem mergeF_eq' (fs : List (Tree × ℤ)) : NestedMirror.mergeF fs = RingMirror.mergeF fs := rfl

theorem sortLt_perm (l : List Tree) : (sortLt l).Perm l := by
  rw [RingMirror.sortLt_eq]; exact RingMirror.foldr_insBy_perm id l

theorem sortM_perm (l : List (Tree × ℚ)) : (sortM l).Perm l := by
  have : sortM l = l.foldr (RingMirror.insBy (fun x : Tree × ℚ => x.1)) [] := by
    unfold sortM; congr 1; funext a l
    induction l with
    | nil => rfl
    | cons b bs ih => simp [insertM, RingMirror.insBy, ih]
  rw [this]; exact RingMirror.foldr_insBy_perm _ l

/-- The sum of a list of terms `c·m`. -/
noncomputable def tsum (l : List (Tree × ℚ)) : Q := (l.map fun x => x.2 • rdQ x.1).sum

/-- The product of a list of factors `b^n`. -/
noncomputable def fprod (L : List (Tree × ℕ)) : Q := (L.map fun x => rdQ x.1 ^ x.2).prod

/-- A list of factors with natural exponents, as the mirror stores it. -/
def castL (L : List (Tree × ℕ)) : List (Tree × ℤ) := L.map fun x => (x.1, (x.2 : ℤ))

theorem tsum_append (a b : List (Tree × ℚ)) : tsum (a ++ b) = tsum a + tsum b := by
  simp [tsum]

theorem tsum_perm {a b : List (Tree × ℚ)} (h : a.Perm b) : tsum a = tsum b :=
  (h.map _).sum_eq

theorem tsum_map_smul (c : ℚ) (l : List (Tree × ℚ)) :
    tsum (l.map fun x => (x.1, c * x.2)) = c • tsum l := by
  induction l with
  | nil => simp [tsum]
  | cons x l ih =>
    simp only [tsum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, smul_add, smul_smul]

theorem tsum_neg (l : List (Tree × ℚ)) : tsum (l.map fun x => (x.1, -x.2)) = - tsum l := by
  have := tsum_map_smul (-1) l
  simp only [neg_one_mul, neg_one_smul] at this; exact this

theorem tsum_mergeT (ts : List (Tree × ℚ)) : tsum (mergeT ts) = tsum ts := by
  have e : mergeT ts = (ts.foldl (fun acc x => RingMirror.mins id x acc) []).filter
      (·.2 ≠ 0) := by
    unfold mergeT; dsimp only; congr 2; funext acc x
    rcases x with ⟨m, c⟩
    exact RingMirror.step_eq id (m, c) acc
  have hf : ∀ l : List (Tree × ℚ), tsum (l.filter (·.2 ≠ 0)) = tsum l := by
    intro l
    induction l with
    | nil => simp [tsum]
    | cons x l ih =>
      simp only [tsum] at ih ⊢
      simp only [List.filter_cons]
      split_ifs with h <;> simp_all
  rw [e, hf]
  have := RingMirror.sum_foldl_mins id (fun t (c : ℚ) => c • rdQ t)
    (fun t a b => add_smul a b _) ts []
  simpa [tsum] using this

theorem fprod_mergeN (L : List (Tree × ℕ)) : fprod (RingMirror.mergeN L) = fprod L :=
  RingMirror.prod_mergeN rdQ L

theorem mergeF_castL (L : List (Tree × ℕ)) :
    NestedMirror.mergeF (castL L) = castL (RingMirror.mergeN L) := RingMirror.mergeF_cast L

theorem mergeN_pos (L : List (Tree × ℕ)) : ∀ x ∈ RingMirror.mergeN L, x.2 ≠ 0 := by
  intro x hx; unfold RingMirror.mergeN at hx; simpa using (List.mem_filter.1 hx).2

theorem castL_append (L M : List (Tree × ℕ)) : castL (L ++ M) = castL L ++ castL M := by
  simp [castL]

theorem fprod_append (L M : List (Tree × ℕ)) : fprod (L ++ M) = fprod L * fprod M := by
  simp [fprod]

/-- `prodBuild` on natural exponents: the numeral times the product of the factors. -/
theorem rdQ_prodBuild (c : ℚ) (L : List (Tree × ℕ)) :
    rdQ (prodBuild c (castL L)) = c • fprod L := by
  unfold prodBuild
  by_cases hc : c = 0
  · simp [hc, rdQ_numNode]
  simp only [hc, ↓reduceIte, mergeF_castL]
  set M := RingMirror.mergeN L
  have hM := mergeN_pos L
  have hneg : (castL M).filter (fun x => decide (x.2 < 0)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp [castL] at hx
    obtain ⟨a, n, _, rfl⟩ := hx; simp
  have hpos : (castL M).filter (fun x => decide (0 < x.2)) = castL M := by
    rw [List.filter_eq_self]; intro x hx; simp only [castL, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; have := hM y (by simpa using hy); simp; omega
  simp only [hneg, hpos, List.map_nil, sortLt, List.foldr_nil, ↓reduceIte]
  rw [← sortLt, rdQ_mulChain, ((sortLt_perm _).map rdQ).prod_eq, ← fprod_mergeN]
  congr 1
  simp only [castL, List.map_map, fprod]
  apply congrArg List.prod
  apply List.map_congr_left
  intro x hx
  exact rdQ_facNode x.1 x.2 (hM x hx)

/-! ## Building a sum -/

/-- A term of `sumOf` with its sign. -/
noncomputable def sv (y : Tree × ℚ) : Q := if 0 < y.2 then rdQ y.1 else - rdQ y.1

theorem rdQ_sumOf (c0 : ℚ) (ms : List (Tree × ℚ)) :
    rdQ (sumOf c0 ms) = c0 • (1 : Q) + (ms.map sv).sum := by
  unfold sumOf
  rcases ms with _ | ⟨⟨t, c⟩, rest⟩
  · simp [rdQ_numNode]
  dsimp only
  have hfold : ∀ (l : List (Tree × ℚ)) (a : Tree),
      rdQ (l.foldl (fun a (x : Tree × ℚ) => if 0 < x.2 then arith "+" [a, x.1]
        else arith "-" [a, x.1]) a) = rdQ a + (l.map sv).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro a
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.sum_cons, sv]
      split_ifs <;> simp [rdQ_add, rdQ_sub, sub_eq_add_neg, add_assoc]
  have hfirst : rdQ (if 0 < c then t else arith "-" [t]) = sv (t, c) := by
    simp only [sv]; split_ifs <;> simp [rdQ_neg]
  have hc : ∀ acc : Tree, rdQ (if c0 = 0 then acc else if 0 < c0 then arith "+" [acc, numNode |c0|]
      else arith "-" [acc, numNode |c0|]) = rdQ acc + c0 • (1 : Q) := by
    intro acc
    by_cases hz : c0 = 0
    · simp [hz]
    · by_cases h0 : 0 < c0
      · simp only [hz, h0, ↓reduceIte, rdQ_add, rdQ_numNode, abs_of_pos h0]
      · simp only [hz, h0, ↓reduceIte, rdQ_sub, rdQ_numNode,
          abs_of_nonpos (le_of_not_gt h0), neg_smul, sub_neg_eq_add]
  rw [hc, hfold, hfirst]
  simp only [List.map_cons, List.sum_cons]
  abel

theorem sum_sv {l r : List (Tree × ℚ)}
    (h : List.Forall₂ (fun x y => y.2 = x.2 ∧ rdQ y.1 = |x.2| • rdQ x.1) l r) :
    (r.map sv).sum = tsum l := by
  induction h with
  | nil => simp [tsum]
  | cons hxy _ ih =>
    rename_i x y _ _
    obtain ⟨e1, e2⟩ := hxy
    simp only [tsum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    simp only [sv, e1, e2]
    split_ifs with h0
    · rw [abs_of_pos h0]
    · rw [abs_of_nonpos (le_of_not_gt h0), neg_smul, neg_neg]

/-! ## The content of a sum -/

theorem foldl_lcm_dvd (qs : List ℚ) (d0 : ℕ) :
    d0 ∣ qs.foldl (fun d q => Nat.lcm d q.den) d0 ∧
      ∀ q ∈ qs, q.den ∣ qs.foldl (fun d q => Nat.lcm d q.den) d0 := by
  induction qs generalizing d0 with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.lcm d0 q.den)
    refine ⟨(Nat.dvd_lcm_left _ _).trans h1, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (Nat.dvd_lcm_right _ _).trans h1
    · exact h2 x hx

theorem foldl_lcm_pos (qs : List ℚ) (d0 : ℕ) (h : 0 < d0) :
    0 < qs.foldl (fun d q => Nat.lcm d q.den) d0 := by
  induction qs generalizing d0 with
  | nil => simpa
  | cons q qs ih => exact ih _ (Nat.lcm_pos h q.den_pos)

theorem foldl_gcd_zero {α : Type*} (f : α → ℕ) (l : List α) (g0 : ℕ)
    (h : l.foldl (fun g x => Nat.gcd g (f x)) g0 = 0) : g0 = 0 ∧ ∀ x ∈ l, f x = 0 := by
  induction l generalizing g0 with
  | nil => simpa using h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih _ h
    rw [Nat.gcd_eq_zero_iff] at h1
    exact ⟨h1.1, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h1.2) (h2 y)⟩

/-- A content `0` comes only from a sum whose coefficients are all `0`. -/
theorem contentOf_eq_zero {c0 : ℚ} {ts : List (Tree × ℚ)} (h : contentOf c0 ts = 0) :
    c0 = 0 ∧ ∀ x ∈ ts, x.2 = 0 := by
  unfold contentOf at h
  dsimp only at h
  set qs := ts.map (·.2) ++ (if c0 ≠ 0 then [c0] else [])
  set d := qs.foldl (fun d q => Nat.lcm d q.den) 1
  have hd : 0 < d := foldl_lcm_pos qs 1 one_pos
  have hdv := (foldl_lcm_dvd qs 1).2
  set g := qs.foldl (fun g q => Nat.gcd g (q.num * ((d / q.den : ℕ) : ℤ)).natAbs) 0
  have hk : (g : ℚ) / d = 0 := by
    split_ifs at h
    · exact neg_eq_zero.1 h
    · exact h
  have hg : g = 0 := by
    rw [div_eq_zero_iff] at hk
    rcases hk with hk | hk
    · exact_mod_cast hk
    · exact absurd hk (by exact_mod_cast hd.ne')
  have hall := (foldl_gcd_zero _ qs 0 hg).2
  have hq : ∀ q ∈ qs, q = 0 := by
    intro q hq
    have e := hall q hq
    rw [Int.natAbs_eq_zero, mul_eq_zero] at e
    rcases e with e | e
    · exact Rat.num_eq_zero.1 e
    · have : 0 < d / q.den := Nat.div_pos (Nat.le_of_dvd hd (hdv q hq)) q.den_pos
      omega
  refine ⟨?_, fun x hx => hq _ (List.mem_append_left _ (List.mem_map_of_mem hx))⟩
  by_contra hc
  exact hc (hq c0 (List.mem_append_right _ (by simp [hc])))

theorem tsum_zero {ts : List (Tree × ℚ)} (h : ∀ x ∈ ts, x.2 = 0) : tsum ts = 0 := by
  unfold tsum
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  simp [h x hx]

/-! ## The constructors of P4 + M4 are sound -/

/-- The axioms of P4 + M4. -/
abbrev A4 : NAx := Check.P4M4

/-- `q` is the numeral `r.1` times the factors `r.2`, whose exponents are natural numbers. -/
def PFr (q : Q) (r : ℚ × List (Tree × ℤ)) : Prop := ∃ L, r.2 = castL L ∧ q = r.1 • fprod L

/-- What each function of the mutual block computes, on classes. -/
def M1 (t : Tree) (r : ℚ × List (Tree × ℤ)) : Prop := PFr (rdQ t) r
def M3 (t : Tree) (r : ℚ × Tree) : Prop := rdQ t = r.1 • rdQ r.2
def M4 (c0 : ℚ) (ts : List (Tree × ℚ)) (r : Tree) : Prop := rdQ r = c0 • (1 : Q) + tsum ts
def M5 (a r : List (Tree × ℚ)) : Prop :=
  List.Forall₂ (fun x y => y.2 = x.2 ∧ rdQ y.1 = |x.2| • rdQ x.1) a r
def M6 (m : Tree) (c : ℚ) (r : Tree) : Prop := rdQ r = |c| • rdQ m
def M7 (x y r : Tree) : Prop := rdQ r = rdQ x * rdQ y
def M8 (c : ℚ) (x r : Tree) : Prop := rdQ r = c • rdQ x
def M9 (t : Tree) (r : ℚ × List (Tree × ℚ)) : Prop := rdQ t = r.1 • (1 : Q) + tsum r.2
def M10 (t : Tree) (r : Tree × ℚ) : Prop := rdQ t = r.2 • rdQ r.1
def M11 (_ _ : List Tree) : Prop := True
def M12 (r r' : Tree) : Prop := rdQ r' = rdQ r
def M13 (c : ℚ) (fs : List (Tree × ℤ)) (r : Tree) : Prop := ∀ L, fs = castL L → rdQ r = c • fprod L
def M14 (a : List Tree) (r : ℚ × List (Tree × ℤ)) : Prop := PFr ((a.map rdQ).prod) r

theorem intExp_spec {t : Tree} {k : ℤ} (h : intExp t = some k) :
    ∃ b e, t = node (sym "^") [b, e] := by
  unfold intExp at h; split at h
  · exact ⟨_, _, rfl⟩
  · simp at h

theorem lit_one {x : Tree} (h : lit x 1 = true) : rdQ x = 1 := by
  simp only [lit, Bool.and_eq_true, beq_iff_eq] at h
  rw [rdQ_num h.1]; unfold nv at h; rw [h.2, one_smul]

theorem fprod_pow (L : List (Tree × ℕ)) (n : ℕ) :
    fprod L ^ n = fprod (L.map fun x => (x.1, x.2 * n)) := by
  induction L with
  | nil => simp [fprod]
  | cons x L ih =>
    simp only [fprod, List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_pow, ih, pow_mul]

theorem castL_map_mul (L : List (Tree × ℕ)) (k : ℤ) (hk : 0 ≤ k) :
    (castL L).map (fun x => match x with | (b, e) => (b, e * k))
      = castL (L.map fun x => (x.1, x.2 * k.toNat)) := by
  simp only [castL, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro x _; simp [Int.toNat_of_nonneg hk]

theorem sound4 :
    (∀ t r, pfac A4 t = some r → M1 t r) ∧ (∀ t r, pfacSum A4 t = some r → M1 t r) ∧
    (∀ t r, primSum A4 t = some r → M3 t r) ∧ (∀ c0 ts r, linBuild A4 c0 ts = some r → M4 c0 ts r) ∧
    (∀ a r, termTrees A4 a = some r → M5 a r) ∧ (∀ m c r, termTree A4 m c = some r → M6 m c r) ∧
    (∀ x y r, nMul A4 x y = some r → M7 x y r) ∧ (∀ c x r, scaled A4 c x = some r → M8 c x r) ∧
    (∀ t r, lfac A4 t = some r → M9 t r) ∧ (∀ t r, coefMono A4 t = some r → M10 t r) ∧
    (∀ a r, mulOps A4 a = some r → M11 a r) ∧ (∀ r r', snorm A4 r = some r' → M12 r r') ∧
    (∀ c fs r, mulNormal A4 c fs = some r → M13 c fs r) ∧
    (∀ a r, pfacChain A4 a = some r → M14 a r) := by
  apply pfac.mutual_partial_correctness A4 M1 M1 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13 M14
  -- pfac
  · intro pfac pfacSum pfacChain h1 h2 h14 t r h
    by_cases hn : isNum t = true
    · simp only [hn, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨[], rfl, by simp [fprod, rdQ_num hn, nv]⟩
    rw [ite_false' (by simpa using hn)] at h
    by_cases hm : (hd t == "*") = true
    · rw [ite_eq_left hm] at h
      have := h14 _ _ h; rwa [M14, rdQ_chain] at this
    rw [ite_eq_right hm] at h
    simp only [show A4.quor = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.or_false, decide_eq_true_eq] at h
    cases he : intExp t with
    | none => rw [he] at h; exact h2 _ _ h
    | some k =>
      rw [he] at h; dsimp only at h
      by_cases hk : 1 ≤ k
      · rw [ite_eq_left hk] at h
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨r1, e1, rfl⟩ := h
        obtain ⟨b, e, rfl⟩ := intExp_spec he
        obtain ⟨L, a1, b1⟩ := h1 _ _ e1
        refine ⟨L.map fun x => (x.1, x.2 * k.toNat), ?_, ?_⟩
        · rw [a1]; exact castL_map_mul L k (by omega)
        · rw [rdQ_pow b e he hk]
          simp only [kids, first, List.headD_cons] at b1
          rw [b1, smul_powQ, fprod_pow]
          congr 1
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      · rw [ite_eq_right hk] at h; exact h2 _ _ h
  -- pfacSum
  · intro pfac primSum h1 h3 t r h
    by_cases hs : (A4.linr && isSum t) = true
    · rw [ite_eq_left hs] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨r1, e1, h⟩ := h
      have b1 : rdQ t = r1.1 • rdQ r1.2 := h3 _ _ e1
      by_cases hs2 : isSum r1.2 = true
      · simp only [hs2, ↓reduceIte, Option.pure_def, Option.some.injEq] at h; subst h
        exact ⟨[(r1.2, 1)], rfl, by simp [b1, fprod]⟩
      · simp only [hs2, Bool.false_eq_true, ↓reduceIte,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨q, e2, rfl⟩ := h
        obtain ⟨L, a2, b2⟩ := h1 _ _ e2
        exact ⟨L, a2, by rw [b1, b2, smul_smul]⟩
    · rw [ite_eq_right hs, Option.some.injEq] at h; subst h
      exact ⟨[(t, 1)], rfl, by simp [fprod]⟩
  -- primSum
  · intro linBuild lfac h4 h9 t r h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, e1, h⟩ := h
    have b1 : rdQ t = a.1 • (1 : Q) + tsum a.2 := h9 _ _ e1
    have hp : tsum (sortM a.2) = tsum a.2 := tsum_perm (sortM_perm _)
    by_cases hk1 : contentOf a.1 (sortM a.2) = 1
    · simp only [hk1, ↓reduceIte, Option.pure_def, Option.some.injEq] at h; subst h
      simp [M3]
    simp only [hk1, ↓reduceIte, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p, e2, rfl⟩ := h
    have b2 := h4 _ _ _ e2
    simp only [M4] at b2
    show rdQ t = contentOf a.1 (sortM a.2) • rdQ p
    set k := contentOf a.1 (sortM a.2) with hk
    by_cases hk0 : k = 0
    · obtain ⟨c0, hz⟩ := contentOf_eq_zero hk0
      rw [hk0, zero_smul, b1, c0, zero_smul, ← hp, tsum_zero hz, add_zero]
    · have e : ((sortM a.2).map fun x => match x with | (m, c) => (m, c / k))
          = (sortM a.2).map fun x => (x.1, k⁻¹ * x.2) := by
        apply List.map_congr_left; intro x _; simp [div_eq_inv_mul]
      rw [e, tsum_map_smul, hp] at b2
      rw [b2, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hk0, mul_inv_cancel₀ hk0,
        one_smul, b1]
  -- linBuild
  · intro termTrees h5 c0 ts r h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ms, e1, rfl⟩ := h
    rw [M4, rdQ_sumOf, sum_sv (h5 _ _ e1), tsum_perm (sortM_perm _), tsum_mergeT]
  -- termTrees
  · intro termTrees termTree h5 h6 a r h
    rcases a with _ | ⟨⟨m, c⟩, ts⟩
    · simp only [Option.some.injEq] at h; subst h; exact List.Forall₂.nil
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨t, e1, rest, e2, rfl⟩ := h
      exact List.Forall₂.cons ⟨rfl, h6 _ _ _ e1⟩ (h5 _ _ e2)
  -- termTree
  · intro pfac nMul h1 _ m c r h
    dsimp only at h
    by_cases hc : |c| = 1
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h; simp [M6, hc]
    simp only [hc, ↓reduceIte, show A4.powr = true from rfl, Option.bind_eq_bind,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨pm, e1, rfl⟩ := h
    obtain ⟨L, a1, b1⟩ := h1 _ _ e1
    rw [M6, a1, mergeF_castL, rdQ_prodBuild, fprod_mergeN, b1, smul_smul]
  -- nMul
  · intro pfac scaled coefMono mulOps snorm mulNormal h1 _ _ _ h12 h13 x y r h
    by_cases hxy : (A4.num && isNum x && isNum y) = true
    · simp only [hxy, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [show A4.num = true from rfl, Bool.true_and, Bool.and_eq_true] at hxy
      rw [M7, rdQ_numNode, rdQ_num hxy.1, rdQ_num hxy.2, smul_mulQ, mul_smulQ, one_mul,
        smul_smul, nv, nv, mul_comm]
    rw [ite_eq_right hxy] at h
    by_cases hx : (A4.id && lit x 1) = true
    · simp only [hx, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [show A4.id = true from rfl, Bool.true_and] at hx
      rw [M7, lit_one hx, one_mul]
    rw [ite_eq_right hx] at h
    by_cases hy : (A4.id && lit y 1) = true
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [show A4.id = true from rfl, Bool.true_and] at hy
      rw [M7, lit_one hy, mul_one]
    rw [ite_eq_right hy] at h
    simp only [show A4.powr = true from rfl, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, e1, b, e2, r0, e3, e4⟩ := h
    obtain ⟨La, a1, b1⟩ := h1 _ _ e1
    obtain ⟨Lb, a2, b2⟩ := h1 _ _ e2
    have b3 := h13 _ _ _ e3 (La ++ Lb) (by rw [a1, a2, castL_append])
    rw [M7, h12 _ _ e4, b3, b1, b2, fprod_append, smul_mulQ, mul_smulQ, smul_smul]
  -- scaled
  · intro linBuild lfac h4 h9 c x r h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, e1, e2⟩ := h
    have b2 := h4 _ _ _ e2
    have e : (a.2.map fun x => match x with | (m, d) => (m, c * d))
        = a.2.map fun x => (x.1, c * x.2) := by
      apply List.map_congr_left; intro x _; rfl
    rw [M4, e, tsum_map_smul] at b2
    rw [M8, b2, h9 _ _ e1, smul_add, smul_smul]
  -- lfac
  · intro lfac coefMono h9 h10 t r h
    by_cases hn : isNum t = true
    · simp only [hn, ↓reduceIte, Option.some.injEq] at h; subst h
      simp [M9, rdQ_num hn, tsum, nv]
    rw [ite_false' (by simpa using hn)] at h
    by_cases hp : (hd t == "+") = true
    · rw [ite_eq_left hp] at h
      obtain ⟨hn', l, rfl⟩ := hd_spec (beq_iff_eq.1 hp) (by decide)
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a, e1, b, e2, rfl⟩ := h
      simp only [kids] at e1 e2
      rw [M9, rdQ_plus l hn', h9 _ _ e1, h9 _ _ e2, tsum_append, add_smul]
      abel
    rw [ite_eq_right hp] at h
    by_cases hm2 : (hd t == "-" && decide ((kids t).length = 2)) = true
    · rw [ite_eq_left hm2] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm2
      obtain ⟨hn', l, rfl⟩ := hd_spec hm2.1 (by decide)
      obtain ⟨a', b', rfl⟩ : ∃ a b, l = [a, b] := by
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [kids] at hm2
        exact ⟨a, b, rfl⟩
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a, e1, b, e2, rfl⟩ := h
      simp only [kids, first, second, List.headD_cons, List.drop_succ_cons, List.drop_zero] at e1 e2
      rw [M9, rdQ_minus2, h9 _ _ e1, h9 _ _ e2]
      rw [tsum_append, tsum_neg, sub_smul]
      abel
    rw [ite_eq_right hm2] at h
    by_cases hm : (hd t == "-") = true
    · rw [ite_eq_left hm] at h
      obtain ⟨hn', l, rfl⟩ := hd_spec (beq_iff_eq.1 hm) (by decide)
      have hl : l.length ≠ 2 := by
        intro hl; apply hm2; simp [hm, kids, hl]
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a, e1, rfl⟩ := h
      simp only [kids] at e1
      rw [M9, rdQ_minus1 l hn' hl, h9 _ _ e1]
      rw [tsum_neg, neg_smul, neg_add]
    rw [ite_eq_right hm] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, e1, h⟩ := h
    have b1 : rdQ t = r1.2 • rdQ r1.1 := h10 _ _ e1
    by_cases hn1 : isNum r1.1 = true
    · simp only [hn1, ↓reduceIte, Option.pure_def, Option.some.injEq] at h; subst h
      simp [M9, b1, rdQ_num hn1, tsum, smul_smul, nv]
    · simp only [hn1, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
        Option.some.injEq] at h; subst h
      simp [M9, b1, tsum]
  -- coefMono
  · intro pfac h1 t r h
    simp only [show A4.powr = true from rfl, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨r1, e1, rfl⟩ := h
    obtain ⟨L, a1, b1⟩ := h1 _ _ e1
    rw [M10, a1, rdQ_prodBuild, one_smul, b1]
  -- mulOps
  · intros; trivial
  -- snorm
  · intro linBuild coefMono h4 h10 r r' h
    by_cases hs : (!A4.linr || isNum r || isSum r) = true
    · rw [ite_eq_left hs, Option.some.injEq] at h; subst h; rfl
    rw [ite_eq_right hs] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨cm, e1, h⟩ := h
    by_cases hneg : cm.2 < 0
    · rw [ite_eq_left hneg] at h
      rw [M12, h4 _ _ _ h, h10 _ _ e1]; simp [tsum]
    · rw [ite_eq_right hneg, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  -- mulNormal
  · intro scaled h8 c fs r h L hL
    subst hL
    rw [mergeF_castL] at h
    have hM : fprod L = fprod (RingMirror.mergeN L) := (fprod_mergeN L).symm
    split at h
    · next b hb =>
      obtain ⟨⟨b', n⟩, hb', hn⟩ : ∃ y, RingMirror.mergeN L = [y] ∧ (y.1, (y.2 : ℤ)) = (b, 1) := by
        rcases hm : RingMirror.mergeN L with _ | ⟨y, _ | ⟨z, l⟩⟩ <;> simp [hm, castL] at hb
        exact ⟨y, rfl, by simp [hb]⟩
      simp only [Prod.mk.injEq] at hn
      obtain ⟨rfl, hn⟩ := hn
      have hn1 : n = 1 := by exact_mod_cast hn
      subst hn1
      have hf : fprod L = rdQ b' := by rw [hM, hb']; simp [fprod]
      split_ifs at h
      · rw [h8 _ _ _ h, hf]
      · rw [Option.some.injEq] at h; subst h
        have := rdQ_prodBuild c [(b', 1)]
        simp only [castL, List.map_cons, List.map_nil, Nat.cast_one] at this
        rw [this, hf]; simp [fprod]
    · rw [Option.some.injEq] at h; subst h
      rw [rdQ_prodBuild, hM]
  -- pfacChain
  · intro pfac pfacChain h1 h14 a r h
    rcases a with _ | ⟨f, fs⟩
    · simp only [Option.some.injEq] at h; subst h; exact ⟨[], rfl, by simp [fprod]⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨r1, e1, r2, e2, rfl⟩ := h
      obtain ⟨L1, a1, b1⟩ := h1 _ _ e1
      obtain ⟨L2, a2, b2⟩ := h14 _ _ e2
      refine ⟨L1 ++ L2, by simp [castL_append, a1, a2], ?_⟩
      simp only [List.map_cons, List.prod_cons, b1, b2, fprod_append, smul_mulQ, mul_smulQ,
        smul_smul, mul_comm r2.1]

theorem pfac_sound {t : Tree} {r} (h : pfac A4 t = some r) : PFr (rdQ t) r := sound4.1 t r h
theorem lfac_sound {t : Tree} {r} (h : lfac A4 t = some r) : rdQ t = r.1 • (1 : Q) + tsum r.2 :=
  sound4.2.2.2.2.2.2.2.2.1 t r h
theorem linBuild_sound {c0 ts r} (h : linBuild A4 c0 ts = some r) :
    rdQ r = c0 • (1 : Q) + tsum ts := sound4.2.2.2.1 c0 ts r h
theorem scaled_sound {c x r} (h : scaled A4 c x = some r) : rdQ r = c • rdQ x :=
  sound4.2.2.2.2.2.2.2.1 c x r h
theorem nMul_sound {x y r} (h : nMul A4 x y = some r) : rdQ r = rdQ x * rdQ y :=
  sound4.2.2.2.2.2.2.1 x y r h
theorem snorm_sound {r r'} (h : snorm A4 r = some r') : rdQ r' = rdQ r :=
  sound4.2.2.2.2.2.2.2.2.2.2.2.1 r r' h
theorem mulNormal_sound {c fs r} (h : mulNormal A4 c fs = some r) (L : List (Tree × ℕ))
    (hL : fs = castL L) : rdQ r = c • fprod L :=
  sound4.2.2.2.2.2.2.2.2.2.2.2.2.1 c fs r h L hL

theorem nAdd_sound {x y r : Tree} (h : nAdd A4 x y = some r) : rdQ r = rdQ x + rdQ y := by
  unfold nAdd at h
  by_cases hxy : (A4.num && isNum x && isNum y) = true
  · simp only [hxy, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [show A4.num = true from rfl, Bool.true_and, Bool.and_eq_true] at hxy
    rw [rdQ_numNode, rdQ_num hxy.1, rdQ_num hxy.2, nv, nv, add_smul]
  rw [ite_eq_right hxy] at h
  simp only [show A4.linr = true from rfl, ↓reduceIte, Option.bind_eq_bind,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, e1, b, e2, e3⟩ := h
  rw [linBuild_sound e3, lfac_sound e1, lfac_sound e2, tsum_append, add_smul]; abel

theorem nSub_sound {x y r : Tree} (h : nSub A4 x y = some r) : rdQ r = rdQ x - rdQ y := by
  unfold nSub at h
  by_cases hxy : (A4.num && isNum x && isNum y) = true
  · simp only [hxy, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [show A4.num = true from rfl, Bool.true_and, Bool.and_eq_true] at hxy
    rw [rdQ_numNode, rdQ_num hxy.1, rdQ_num hxy.2, nv, nv, sub_smul]
  rw [ite_eq_right hxy] at h
  simp only [show A4.linr = true from rfl, ↓reduceIte, Option.bind_eq_bind,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, e1, b, e2, e3⟩ := h
  rw [linBuild_sound e3, lfac_sound e1, lfac_sound e2]
  rw [tsum_append, tsum_neg, sub_smul]; abel

theorem nNeg_sound {x r : Tree} (h : nNeg A4 x = some r) : rdQ r = - rdQ x := by
  unfold nNeg at h
  by_cases hx : (A4.num && isNum x) = true
  · simp only [hx, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [show A4.num = true from rfl, Bool.true_and] at hx
    rw [rdQ_numNode, rdQ_num hx, nv, neg_smul]
  rw [ite_eq_right hx] at h
  by_cases h0 : (A4.id && lit x 0) = true
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [show A4.id = true from rfl, Bool.true_and, lit, Bool.and_eq_true,
      beq_iff_eq] at h0
    rw [rdQ_numNode, rdQ_num h0.1]; unfold nv at h0; rw [h0.2]; simp
  rw [ite_eq_right h0] at h
  simp only [show A4.linr = true from rfl, ↓reduceIte] at h
  rw [scaled_sound h, neg_one_smul]

/-! ## Atoms and numerals on classes -/

theorem cls_div {a b : Term} (ha : DF a) (hb : DF b) : cls (.div a b) = divQ (cls a) (cls b) := by
  rw [cls_eq ha, cls_eq hb, divQ_mk]

theorem cls_zpow {a : Term} (ha : DF a) (n : ℤ) : cls (.pow a n) = zpowQ n (cls a) := by
  rw [cls_eq ha, zpowQ_mk]

theorem smul_one_eq (q : ℚ) : q • (1 : Q) = mkQ (.num q) (DF_num q) := (numQ q).symm

/-- A class equal to a numeral is that numeral. -/
theorem neq_num {a : Term} (ha : DF a) {q : ℚ} (h : cls a = q • (1 : Q)) : NEq a (.num q) :=
  neq_of_cls ha (DF_num q) (by rw [h, cls_eq (DF_num q), numQ])

theorem phiF_of_num {a : Term} (ha : DF a) {q : ℚ} (h : cls a = q • (1 : Q)) :
    phiF a = some (q : FF) := (NEq.val (neq_num ha h)).trans (phiF_num q)

theorem intExp_intNode (b : Tree) (n : ℤ) : intExp (node (sym "^") [b, intNode n]) = some n := by
  unfold intNode
  split_ifs with h
  · simp [intExp, numeralForm]
  · have : (0 : ℤ) ≤ n := by omega
    simp [intExp, numeralForm]

/-! ## The normal form is sound -/

theorem nf_sound (t : Term) : DF t → ∀ r, NestedMirror.nf A4 t = some r → rdQ r = cls t := by
  induction t with
  | num q =>
    intro h r e; simp only [NestedMirror.nf, Option.some.injEq] at e; subst e
    rw [rdQ_numNode, cls_eq h, numQ]
  | var s =>
    intro h r e; simp only [NestedMirror.nf, Option.some.injEq] at e; subst e
    rw [rdQ, ite_false' (show isNum (sym s) = false from rfl)]
  | add a b iha ihb =>
    intro h r e
    obtain ⟨ha, hb⟩ := DF_add_iff.1 h
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, e⟩ := e
    rw [nAdd_sound e, iha ha x ex, ihb hb y ey, cls_eq ha, cls_eq hb, cls_eq h, mkQ_add]
  | sub a b iha ihb =>
    intro h r e
    obtain ⟨ha, hb⟩ := DF_sub_iff.1 h
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, e⟩ := e
    rw [nSub_sound e, iha ha x ex, ihb hb y ey, cls_eq ha, cls_eq hb, cls_eq h, subQ]
  | neg a iha =>
    intro h r e
    have ha := DF_neg_iff.1 h
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, e⟩ := e
    rw [nNeg_sound e, iha ha x ex, cls_eq ha, cls_eq h, mkQ_neg]
  | mul a b iha ihb =>
    intro h r e
    obtain ⟨ha, hb⟩ := DF_mul_iff.1 h
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, e⟩ := e
    rw [nMul_sound e, iha ha x ex, ihb hb y ey, cls_eq ha, cls_eq hb, cls_eq h, mkQ_mul]
  | div a b iha ihb =>
    intro h r e
    obtain ⟨v, hv⟩ := h
    obtain ⟨p, q, hp, hq, hq0, rfl⟩ := phiF_div.1 hv
    have ha : DF a := ⟨p, hp⟩
    have hb : DF b := ⟨q, hq⟩
    have hd : DF (.div a b) := ⟨_, hv⟩
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, e⟩ := e
    have bx := iha ha x ex
    have byy := ihb hb y ey
    rw [cls_div ha hb, ← bx, ← byy]
    unfold nDiv at e
    by_cases hxy : (A4.num && isNum x && isNum y) = true
    · simp only [hxy, ↓reduceIte, Option.some.injEq] at e; subst e
      simp only [show A4.num = true from rfl, Bool.true_and, Bool.and_eq_true] at hxy
      rw [rdQ_num hxy.1] at bx; rw [rdQ_num hxy.2] at byy
      have hy0 : Tree.val y ≠ 0 := by
        intro h0
        have := phiF_of_num hb byy.symm
        rw [hq] at this
        simp only [Option.some.injEq] at this
        apply hq0; rw [this, h0]; simp
      rw [rdQ_numNode, rdQ_num hxy.1, rdQ_num hxy.2]
      unfold nv
      rw [smul_one_eq, smul_one_eq, smul_one_eq, divQ_mk]
      have hd' : DF (Term.div (.num (Tree.val x)) (.num (Tree.val y))) :=
        DF_div (DF_num _) (phiF_num _) (by exact_mod_cast hy0)
      rw [cls_eq hd']
      exact (stQ (rtQ (Root.num_div _ _ rfl hy0)) hd' (DF_num _)).symm
    rw [ite_eq_right hxy] at e
    simp only [show A4.quor = false from rfl, Bool.false_eq_true, ↓reduceIte] at e
    by_cases hy1 : (A4.id && lit y 1) = true
    · simp only [hy1, ↓reduceIte, Option.some.injEq] at e; subst e
      simp only [show A4.id = true from rfl, Bool.true_and] at hy1
      rw [lit_one hy1, bx, cls_eq ha, oneQ_def, divQ_mk]
      have hd' : DF (Term.div a (.num 1)) := DF_div ha (phiF_num 1) (by simp)
      rw [cls_eq hd']
      exact (stQ (rtQ (Root.id_div _ rfl)) hd' ha).symm
    rw [ite_eq_right hy1, Option.some.injEq] at e; subst e
    have hn : isNum (arith "/" [x, y]) = false := by
      simp only [show A4.num = true from rfl, Bool.true_and, Bool.and_eq_true, not_and] at hxy
      cases x <;> cases y <;> simp_all [arith, isNum, numeralForm]
    rw [arith] at hn ⊢
    rw [rdQ, ite_false' hn]
  | pow a n iha =>
    intro h r e
    obtain ⟨v, hv⟩ := h
    obtain ⟨p, hp, hpn, rfl⟩ := phiF_pow.1 hv
    have ha : DF a := ⟨p, hp⟩
    have hd : DF (.pow a n) := ⟨_, hv⟩
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, e⟩ := e
    have bx := iha ha x ex
    unfold nPow at e
    by_cases hx : (A4.num && isNum x) = true
    · simp only [hx, ↓reduceIte, Option.some.injEq] at e; subst e
      simp only [show A4.num = true from rfl, Bool.true_and] at hx
      rw [rdQ_num hx] at bx
      have hpv := phiF_of_num ha bx.symm
      rw [hp, Option.some.injEq] at hpv
      subst hpv
      have hok : ¬ (Tree.val x = 0 ∧ n < 0) := by
        rintro ⟨h0, hn⟩; apply hpn; simp [h0, hn]
      rw [rdQ_numNode, cls_zpow ha, ← bx, nv, smul_one_eq, smul_one_eq, zpowQ_mk]
      have hd' : DF (Term.pow (.num (Tree.val x)) n) := DF_pow (phiF_num _) (by
        rintro ⟨h0, hn⟩; exact hok ⟨by exact_mod_cast h0, hn⟩)
      rw [cls_eq hd']
      exact (stQ (rtQ (Root.num_pow _ _ rfl hok)) hd' (DF_num _)).symm
    rw [ite_eq_right hx] at e
    by_cases h1 : (A4.id && decide (n = 1)) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at e; subst e
      simp only [show A4.id = true from rfl, Bool.true_and, decide_eq_true_eq] at h1
      subst h1
      rw [bx, cls_eq ha, cls_eq hd]
      exact (stQ (rtQ (Root.id_pow1 _ rfl)) hd ha).symm
    rw [ite_eq_right h1] at e
    by_cases h0 : (A4.id && decide (n = 0)) = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at e; subst e
      simp only [show A4.id = true from rfl, Bool.true_and, decide_eq_true_eq] at h0
      subst h0
      rw [rdQ_numNode, cls_eq hd, ← numQ]
      exact (stQ (rtQ (Root.id_pow0 _ rfl)) hd (DF_num 1)).symm
    rw [ite_eq_right h0] at e
    simp only [show A4.id = true from rfl, Bool.true_and, decide_eq_true_eq] at h1 h0
    by_cases hp1 : 1 ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      simp only [show A4.powr = true from rfl, Bool.true_and, hp1, decide_true, Bool.true_or,
        ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨c, e1, r0, e2, e3⟩ := e
      obtain ⟨L, a1, b1⟩ := pfac_sound e1
      have b2 := mulNormal_sound e2 (L.map fun x => (x.1, x.2 * k))
        (by rw [a1]; have := castL_map_mul L k (by omega); simpa using this)
      rw [snorm_sound e3, b2, ← fprod_pow, zpow_natCast, ← smul_powQ, ← b1, bx, cls_eq ha,
        cls_eq hd, mkQ_pow_nat]
    · simp only [show A4.powr = true from rfl, show A4.quor = false from rfl, hp1, decide_false,
        Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at e
      subst e
      rw [cls_zpow ha, ← bx, arith, rdQ, ite_false' (isNum_node2 (h := "^") (by decide) _ _)]
      simp [intExp_intNode, hp1]

theorem nf_eq_imp {s t : Term} (hs : DF s) (ht : DF t) {r : Tree} (h1 : NestedMirror.nf A4 s = some r)
    (h2 : NestedMirror.nf A4 t = some r) : NEq s t :=
  neq_of_cls hs ht ((nf_sound s hs r h1).symm.trans (nf_sound t ht r h2))

end FricasSymbolic.NestedSound
