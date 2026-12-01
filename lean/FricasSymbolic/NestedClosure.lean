import FricasSymbolic.NestedCanon

/-!
# The mirror of P4 + M4 produces normal forms

Plan §5.9, step 4, second half, for the rung P4 + M4: on normal forms the functions of the
mirror return what one expects (`lfac` the terms of a sum, `pfac` the factors of a product,
`linBuild` a sum in normal form), so the constructors map normal forms to normal forms, and
`nf t` is a normal form for every defined term. With `NestedCanon.NF_inj` this gives
canonicity: defined terms equal under the rules have the same normal form.
-/

namespace FricasSymbolic.NestedClosure

set_option linter.unusedSectionVars false

open FricasSymbolic.Order Tree
open FricasSymbolic.NestedMirror
open FricasSymbolic.Nested
open FricasSymbolic.Field
open FricasSymbolic.NestedSound
open FricasSymbolic.NestedCanon
open FricasSymbolic.RingMirror (isNum numNode intNode arith intExp sortLt facNode mulChain
  isNum_numNode val_numNode isNum_node2 numeralForm_node2 mins)

/-! ## Merging and sorting terms -/

theorem mergeT_eq (ts : List (Tree × ℚ)) :
    mergeT ts = (ts.foldl (fun acc x => mins id x acc) []).filter (·.2 ≠ 0) := by
  unfold mergeT; dsimp only; congr 2; funext acc x
  rcases x with ⟨m, c⟩
  exact RingMirror.step_eq id (m, c) acc

/-- `mergeT` keeps a list with distinct monomials and coefficients not `0`. -/
theorem mergeT_self {ts : List (Tree × ℚ)} (hk : (ts.map (·.1)).Nodup) (hc : ∀ x ∈ ts, x.2 ≠ 0) :
    mergeT ts = ts := by
  have key : ∀ (L acc : List (Tree × ℚ)), (acc.map (·.1) ++ L.map (·.1)).Nodup →
      L.foldl (fun acc x => mins id x acc) acc = acc ++ L := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      intro acc h
      have hx : x.1 ∉ acc.map (·.1) := by
        intro hm; rw [List.nodup_append] at h
        exact h.2.2 _ hm _ (by simp) rfl
      have hm : mins id x acc = acc ++ [x] := by
        clear h ih
        induction acc with
        | nil => rfl
        | cons y acc ih2 =>
          simp only [List.map_cons, List.mem_cons, not_or] at hx
          simp only [mins, id, Ne.symm hx.1, ↓reduceIte, List.cons_append, ih2 hx.2]
      simp only [List.foldl_cons, hm]
      rw [ih _ (by simpa using h)]; simp
  rw [mergeT_eq, key ts [] (by simpa using hk), List.nil_append, List.filter_eq_self]
  intro x hx; simpa using hc x hx

theorem mergeT_nodup (ts : List (Tree × ℚ)) : ((mergeT ts).map (·.1)).Nodup := by
  rw [mergeT_eq]
  exact (RingMirror.nodup_foldl id ts [] (by simp)).sublist ((List.filter_sublist).map _)

theorem mergeT_ne (ts : List (Tree × ℚ)) : ∀ x ∈ mergeT ts, x.2 ≠ 0 := by
  intro x hx; rw [mergeT_eq] at hx; simpa using (List.mem_filter.1 hx).2

theorem mergeT_origin {ts : List (Tree × ℚ)} {y : Tree × ℚ} (hy : y ∈ mergeT ts) :
    ∃ z ∈ ts, z.1 = y.1 := by
  rw [mergeT_eq] at hy
  simpa using RingMirror.origin_foldl id ts [] y (List.mem_filter.1 hy).1

theorem sortM_eq (l : List (Tree × ℚ)) :
    sortM l = l.foldr (RingMirror.insBy (fun x : Tree × ℚ => x.1)) [] := by
  unfold sortM; congr 1; funext a l
  induction l with
  | nil => rfl
  | cons b bs ih => simp [insertM, RingMirror.insBy, ih]

/-- Two strictly sorted lists with the same elements are equal. -/
theorem eq_of_perm_strict {α : Type*} {r : α → α → Prop} (hasym : ∀ a b, r a b → r b a → False) :
    ∀ {l1 l2 : List α}, l1.Perm l2 → l1.Pairwise r → l2.Pairwise r → l1 = l2
  | [], _, h, _, _ => List.Perm.nil_eq h
  | a :: l1, [], h, _, _ => absurd h.symm (List.Perm.nil_eq · |> fun e => by simp at e)
  | a :: l1, b :: l2, h, h1, h2 => by
    by_cases hab : a = b
    · subst hab
      rw [eq_of_perm_strict hasym (List.Perm.cons_inv h) (List.pairwise_cons.1 h1).2
        (List.pairwise_cons.1 h2).2]
    · exfalso
      have ha : a ∈ l2 := by
        have := h.subset (List.mem_cons_self ..)
        rcases List.mem_cons.1 this with e | e
        · exact absurd e hab
        · exact e
      have hb : b ∈ l1 := by
        have := h.symm.subset (List.mem_cons_self ..)
        rcases List.mem_cons.1 this with e | e
        · exact absurd e.symm hab
        · exact e
      exact hasym a b ((List.pairwise_cons.1 h1).1 b hb) ((List.pairwise_cons.1 h2).1 a ha)

/-- Sorting a list with distinct monomials sorts it strictly. -/
theorem sortM_strict {l : List (Tree × ℚ)} (hk : (l.map (·.1)).Nodup) :
    ((sortM l).map (·.1)).Pairwise (fun a b => lt a b = true) := by
  have hs : (sortM l).Pairwise fun x y => lt y.1 x.1 = false := by
    rw [sortM_eq]; exact RingMirror.foldr_insBy_sorted _ l
  have hn : ((sortM l).map (·.1)).Nodup := ((sortM_perm l).map _).nodup_iff.2 hk
  rw [List.pairwise_map]
  have hn' := List.pairwise_map.1 hn
  refine (hs.and hn').imp fun ⟨h1, h2⟩ => ?_
  rcases O2_total h2 with h | h
  · exact h
  · rw [h] at h1; exact absurd h1 (by simp)

/-- Sorting a strictly sorted list does nothing. -/
theorem sortM_id {l : List (Tree × ℚ)} (h : (l.map (·.1)).Pairwise (fun a b => lt a b = true)) :
    sortM l = l := by
  have hk : (l.map (·.1)).Nodup := nodup_of_lt h
  have h1 := List.pairwise_map.1 (sortM_strict hk)
  have h2 := List.pairwise_map.1 h
  exact eq_of_perm_strict (fun a b hab hba => absurd (lt_asymm' hab) (by simp [hba]))
    (sortM_perm l) h1 h2

/-! ## `pfac` on products -/

theorem A4_quor : A4.quor = false := rfl
theorem A4_linr : A4.linr = true := rfl
theorem A4_powr : A4.powr = true := rfl
theorem A4_num : A4.num = true := rfl
theorem A4_id : A4.id = true := rfl

theorem pfac_num {t : Tree} (h : isNum t = true) : pfac A4 t = some (Tree.val t, []) := by
  rw [pfac.eq_1, ite_eq_left h]; rfl

/-- An atom is its own factor. -/
theorem pfac_atom {b : Tree} (hn : isNum b = false) (hm : hd b ≠ "*")
    (he : ∀ k, intExp b = some k → k < 1) (hs : isSum b = false) :
    pfac A4 b = some (1, [(b, 1)]) := by
  rw [pfac.eq_1, ite_false' hn, ite_eq_right (by simpa using hm)]
  simp only [A4_quor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  have hS : pfacSum A4 b = some (1, [(b, 1)]) := by
    rw [pfacSum.eq_1]; simp [A4_linr, hs]
  cases hk : intExp b with
  | none => exact hS
  | some k =>
    have := he k hk
    simp only [decide_eq_true_eq]; rw [ite_eq_right (by omega)]; exact hS

theorem intNode_nat (e : ℕ) : intNode (e : ℤ) = int e := by simp [intNode]

theorem facNode_ge2 (b : Tree) {e : ℕ} (he : 2 ≤ e) :
    facNode b (e : ℤ) = node (sym "^") [b, int e] := by
  unfold facNode; rw [ite_eq_right (by omega), arith, intNode_nat]

theorem facNode_one (b : Tree) : facNode b ((1 : ℕ) : ℤ) = b := by simp [facNode]

theorem pfac_facNode {b : Tree} {e : ℕ} (he : 2 ≤ e) (hb : pfac A4 b = some (1, [(b, 1)])) :
    pfac A4 (facNode b (e : ℤ)) = some (1, [(b, (e : ℤ))]) := by
  rw [facNode_ge2 b he, pfac.eq_1,
    ite_false' (isNum_node2 (h := "^") (by decide) b (int e)),
    ite_eq_right (by rw [show node (sym "^") [b, int e] = arith "^" [b, int e] from rfl,
      hd_node2 (by decide)]; decide)]
  simp only [A4_quor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  have hi : intExp (arith "^" [b, intNode (e : ℤ)]) = some e := intExp_intNode b e
  rw [show node (sym "^") [b, int e] = arith "^" [b, intNode e] by rw [intNode_nat]; rfl, hi]
  simp [arith, kids, first, hb, show (1 : ℤ) ≤ e by omega]

theorem hd_foldl_mul {r : Tree} {rs : List Tree} (h : rs ≠ []) :
    hd (rs.foldl (fun acc t => arith "*" [acc, t]) r) = "*" := by
  induction rs generalizing r with
  | nil => exact absurd rfl h
  | cons t rs ih =>
    rw [List.foldl_cons]
    by_cases h' : rs = []
    · subst h'; exact hd_node2 (by decide) _ _
    · exact ih h'

theorem isNum_foldl_mul (r : Tree) {rs : List Tree} (h : rs ≠ []) :
    isNum (rs.foldl (fun acc t => arith "*" [acc, t]) r) = false := by
  induction rs generalizing r with
  | nil => exact absurd rfl h
  | cons t rs ih =>
    rw [List.foldl_cons]
    by_cases h' : rs = []
    · subst h'; exact isNum_node2 (by decide) _ _
    · exact ih _ h'

theorem chain_ne {t : Tree} (h : hd t ≠ "*") : chain "*" t = [t] := by
  unfold chain; split
  · rw [ite_eq_right (by simpa using h)]
  · rfl

theorem chain_foldl (r : Tree) (rs : List Tree) :
    chain "*" (rs.foldl (fun acc t => arith "*" [acc, t]) r) = chain "*" r ++ rs := by
  induction rs generalizing r with
  | nil => simp
  | cons t rs ih =>
    rw [List.foldl_cons, ih, arith, chain, ite_eq_left (by
      rw [show node (sym "*") [r, t] = arith "*" [r, t] from rfl, hd_node2 (by decide)]; rfl)]
    simp

theorem pfacChain_ones {g : Tree → Tree × ℤ} :
    ∀ {l : List Tree}, (∀ f ∈ l, pfac A4 f = some (1, [g f])) →
      pfacChain A4 l = some (1, l.map g)
  | [], _ => by rw [pfacChain.eq_1]; rfl
  | f :: l, h => by
    rw [pfacChain.eq_2, h f (by simp), pfacChain_ones (fun x hx => h x (by simp [hx]))]
    simp

/-- `pfac` of a product built by `mulChain` gives back the numeral and the factors. -/
theorem pfac_mulChain {c : ℚ} (hc : c ≠ 0) {pl : List Tree} {g : Tree → Tree × ℤ}
    (h : ∀ f ∈ pl, hd f ≠ "*" ∧ pfac A4 f = some (1, [g f])) :
    pfac A4 (mulChain c pl) = some (c, pl.map g) := by
  have hnum : hd (numNode c) ≠ "*" := by
    unfold hd; rw [ite_eq_left (isNum_numNode c)]; decide
  unfold mulChain
  by_cases h1 : c ≠ 1 ∨ pl = []
  · simp only [h1, ↓reduceIte]
    by_cases hp : pl = []
    · subst hp; simp only [List.foldl_nil, List.map_nil]
      rw [pfac_num (isNum_numNode c), val_numNode]
    · rw [pfac.eq_1, ite_false' (isNum_foldl_mul _ hp), ite_eq_left (by rw [hd_foldl_mul hp]; rfl),
        chain_foldl, chain_ne hnum, List.singleton_append]
      rw [pfacChain.eq_2, pfac_num (isNum_numNode c), val_numNode,
        pfacChain_ones (fun f hf => (h f hf).2)]
      simp
  · simp only [h1, ↓reduceIte]
    push Not at h1
    obtain ⟨rfl, hp⟩ := h1
    obtain ⟨f, rs, rfl⟩ := List.exists_cons_of_ne_nil hp
    by_cases hr : rs = []
    · subst hr; simp [(h f (by simp)).2]
    · rw [pfac.eq_1, ite_false' (isNum_foldl_mul _ hr), ite_eq_left (by rw [hd_foldl_mul hr]; rfl),
        chain_foldl, chain_ne (h f (by simp)).1, List.singleton_append]
      rw [pfacChain_ones (fun x hx => (h x (by simpa using hx)).2)]

/-- Read a factor tree back as base and exponent. -/
def dec : Tree → Tree × ℕ
  | Order.Tree.node (Order.Tree.sym "^") [b, Order.Tree.int k] =>
    if 2 ≤ k then (b, k.toNat) else (node (sym "^") [b, int k], 1)
  | t => (t, 1)

/-- What `pfac` needs of a base. -/
def BaseShape (b : Tree) : Prop :=
  isNum b = false ∧ hd b ≠ "*" ∧ (∀ x k, b ≠ node (sym "^") [x, int k]) ∧
    pfac A4 b = some (1, [(b, 1)])

theorem dec_base {b : Tree} (h : ∀ x k, b ≠ node (sym "^") [x, int k]) : dec b = (b, 1) := by
  unfold dec; split
  · next x k => exact absurd rfl (h x k)
  · rfl

theorem facNode_props {b : Tree} (hb : BaseShape b) {e : ℕ} (he : e ≠ 0) :
    hd (facNode b (e : ℤ)) ≠ "*" ∧ pfac A4 (facNode b (e : ℤ)) = some (1, [(b, (e : ℤ))]) ∧
      dec (facNode b (e : ℤ)) = (b, e) := by
  by_cases h1 : e = 1
  · subst h1; rw [facNode_one]; exact ⟨hb.2.1, by simpa using hb.2.2.2, dec_base hb.2.2.1⟩
  · have h2 : 2 ≤ e := by omega
    refine ⟨?_, pfac_facNode h2 hb.2.2.2, ?_⟩
    · rw [facNode_ge2 b h2, show node (sym "^") [b, int e] = arith "^" [b, int e] from rfl,
        hd_node2 (by decide)]; decide
    · rw [facNode_ge2 b h2]; simp [dec, h2]

/-- `pfac` of a product gives back its numeral and its factors. -/
theorem pfac_prodBuild {c : ℚ} (hc : c ≠ 0) {M : List (Tree × ℕ)} (hM : MonoOK M)
    (hb : ∀ f ∈ M, BaseShape f.1) :
    ∃ M', M'.Perm M ∧ pfac A4 (prodBuild c (castL M)) = some (c, castL M') := by
  have hneg : (castL M).filter (fun x => decide (x.2 < 0)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp only [castL, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx; simp
  have hpos : (castL M).filter (fun x => decide (0 < x.2)) = castL M := by
    rw [List.filter_eq_self]; intro x hx; simp only [castL, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; have := hM.2.2.1 y hy; simp; omega
  set F : Tree × ℕ → Tree := fun x => facNode x.1 (x.2 : ℤ)
  have hpl : ((castL M).map fun x => facNode x.1 x.2) = M.map F := by
    simp [castL, F, Function.comp_def]
  set pl := sortLt (M.map F)
  have hperm : pl.Perm (M.map F) := sortLt_perm _
  have hmem : ∀ f ∈ pl, ∃ y ∈ M, f = F y := by
    intro f hf; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hperm.subset hf); exact ⟨y, hy, rfl⟩
  have key := pfac_mulChain (c := c) hc (pl := pl)
    (g := fun t => ((dec t).1, ((dec t).2 : ℤ))) (by
      intro f hf
      obtain ⟨y, hy, rfl⟩ := hmem f hf
      obtain ⟨h1, h2, h3⟩ := facNode_props (hb y hy) (hM.2.2.1 y hy)
      exact ⟨h1, by rw [h2, h3]⟩)
  refine ⟨pl.map dec, ?_, ?_⟩
  · have : (M.map F).map dec = M := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id M]
      apply List.map_congr_left; intro y hy
      exact (facNode_props (hb y hy) (hM.2.2.1 y hy)).2.2
    rw [← this]; exact hperm.map _
  · unfold prodBuild
    rw [ite_eq_right hc]
    simp only [mergeF_castL, mergeN_self hM.2.1 hM.2.2.1, hneg, hpos, List.map_nil]
    rw [show sortLt [] = [] from rfl, ite_eq_left rfl, hpl, key]
    simp [castL, Function.comp_def]

/-! ## `lfac` on sums -/

theorem lfac_num {t : Tree} (h : isNum t = true) : lfac A4 t = some (Tree.val t, []) := by
  rw [lfac.eq_1, ite_eq_left h]; rfl

theorem lfac_add (a b : Tree) :
    lfac A4 (arith "+" [a, b]) = (lfac A4 a).bind fun x => (lfac A4 b).bind fun y =>
      some (x.1 + y.1, x.2 ++ y.2) := by
  rw [lfac.eq_1, ite_false' (show isNum (arith "+" [a, b]) = false from
    isNum_node2 (h := "+") (by decide) a b),
    ite_eq_left (by rw [hd_node2 (by decide)]; rfl)]
  rfl

theorem lfac_sub (a b : Tree) :
    lfac A4 (arith "-" [a, b]) = (lfac A4 a).bind fun x => (lfac A4 b).bind fun y =>
      some (x.1 - y.1, x.2 ++ y.2.map fun z => (z.1, -z.2)) := by
  rw [lfac.eq_1, ite_false' (show isNum (arith "-" [a, b]) = false from
    isNum_node2 (h := "-") (by decide) a b),
    ite_eq_right (by rw [hd_node2 (by decide)]; decide),
    ite_eq_left (by rw [hd_node2 (by decide)]; rfl)]
  rfl

theorem isNum_neg {a : Tree} (h : isNum a = false) : isNum (arith "-" [a]) = false := by
  have h1 : numeralForm (node (sym "-") [a]) = (numeralForm a).map fun p => (p.1, -p.2) := by
    simp [numeralForm]
  simp only [arith, isNum, h1, Option.isSome_map]; simpa [isNum] using h

theorem hd_neg {a : Tree} (h : isNum a = false) : hd (arith "-" [a]) = "-" := by
  unfold hd; rw [ite_false' (isNum_neg h)]; rfl

theorem lfac_neg {a : Tree} (h : isNum a = false) :
    lfac A4 (arith "-" [a]) = (lfac A4 a).bind fun x =>
      some (-x.1, x.2.map fun z => (z.1, -z.2)) := by
  rw [lfac.eq_1, ite_false' (isNum_neg h), ite_eq_right (by rw [hd_neg h]; decide),
    ite_eq_right (by simp [kids, arith]), ite_eq_left (by rw [hd_neg h]; rfl)]
  rfl

/-- A product with factors of a monomial is not a numeral and not a sum. -/
theorem prodBuild_shape {c : ℚ} (hc : c ≠ 0) {M : List (Tree × ℕ)} (hM : MonoOK M)
    (hb : ∀ f ∈ M, BaseShape f.1) :
    isNum (prodBuild c (castL M)) = false ∧ isSum (prodBuild c (castL M)) = false := by
  have hpos : (castL M).filter (fun x => decide (0 < x.2)) = castL M := by
    rw [List.filter_eq_self]; intro x hx; simp only [castL, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; have := hM.2.2.1 y hy; simp; omega
  have hneg : (castL M).filter (fun x => decide (x.2 < 0)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp only [castL, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx; simp
  have hstar : ∀ t : Tree, hd t = "*" → isNum t = false ∧ isSum t = false := by
    intro t ht
    have := hd_spec ht (by decide)
    exact ⟨this.1, by simp [isSum, ht]⟩
  unfold prodBuild
  rw [ite_eq_right hc]
  simp only [mergeF_castL, mergeN_self hM.2.1 hM.2.2.1, hneg, hpos, List.map_nil]
  rw [show sortLt [] = [] from rfl, ite_eq_left rfl]
  set pl := sortLt ((castL M).map fun x => facNode x.1 x.2)
  have hlen : pl.length = M.length := by
    rw [(sortLt_perm _).length_eq]; simp [castL]
  have hne : pl ≠ [] := by
    intro h; rw [h] at hlen; exact hM.1 (List.length_eq_zero_iff.1 hlen.symm)
  unfold mulChain
  by_cases h1 : c ≠ 1 ∨ pl = []
  · simp only [h1, ↓reduceIte]; exact hstar _ (hd_foldl_mul hne)
  · simp only [h1, ↓reduceIte]
    push Not at h1
    obtain ⟨_, _⟩ := h1
    obtain ⟨f, rs, hfr⟩ := List.exists_cons_of_ne_nil hne
    rw [hfr]
    by_cases hr : rs = []
    · subst hr
      simp only [List.foldl_nil]
      -- a single factor
      obtain ⟨y, rfl⟩ : ∃ y, M = [y] := by
        rw [hfr] at hlen; simp at hlen
        exact List.length_eq_one_iff.1 hlen.symm
      have hfp : f ∈ pl := by rw [hfr]; simp
      have hf : f ∈ (castL [y]).map fun x => facNode x.1 x.2 := (sortLt_perm _).subset hfp
      simp only [castL, List.map_cons, List.map_nil, List.mem_singleton] at hf
      subst hf
      have hy := hb y (by simp)
      by_cases he : y.2 = 1
      · rw [he]; simp only [Nat.cast_one, facNode, ↓reduceIte]
        refine ⟨hy.1, hM.2.2.2 y.1 ?_⟩
        rw [← he]
      · have h2 : 2 ≤ y.2 := by have := hM.2.2.1 y (by simp); omega
        rw [facNode_ge2 _ h2, show node (sym "^") [y.1, int y.2] = arith "^" [y.1, int y.2]
          from rfl]
        exact ⟨isNum_node2 (h := "^") (by decide) _ _, by simp [isSum, hd_node2]⟩
    · exact hstar _ (hd_foldl_mul hr)

theorem isSum_false {t : Tree} (h : isSum t = false) : hd t ≠ "+" ∧ hd t ≠ "-" := by
  simp only [isSum, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h; exact h

theorem coefMono_eq (t : Tree) :
    coefMono A4 t = (pfac A4 t).bind fun r => some (prodBuild 1 r.2, r.1) := by
  rw [coefMono.eq_1, ite_eq_left A4_powr]; rfl

/-- `lfac` of the tree of a term `|c|·m`. -/
theorem lfac_termT {M : List (Tree × ℕ)} {c : ℚ} (hc : c ≠ 0) (hM : MonoOK M)
    (hb : ∀ f ∈ M, BaseShape f.1) : lfac A4 (termT M c) = some (0, [(monoTree M, |c|)]) := by
  obtain ⟨M', hp, e⟩ := pfac_prodBuild (abs_ne_zero.2 hc) hM hb
  obtain ⟨h1, h2⟩ := prodBuild_shape (abs_ne_zero.2 hc) hM hb
  obtain ⟨h3, h4⟩ := isSum_false h2
  have hm : prodBuild 1 (castL M') = monoTree M := (prodBuild_perm 1 hp.symm hM.2.1 hM.2.2.1).symm
  have hn1 : isNum (monoTree M) = false := (prodBuild_shape one_ne_zero hM hb).1
  unfold termT at *
  rw [lfac.eq_1, ite_false' h1, ite_eq_right (by simpa using h3),
    ite_eq_right (by simp [h4]), ite_eq_right (by simpa using h4)]
  show (coefMono A4 _).bind _ = _
  rw [coefMono_eq, e]
  simp only [Option.bind_some, hm, hn1, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem lfac_fold {L' : List (List (Tree × ℕ) × ℚ)} (hL : ∀ p ∈ L', p.2 ≠ 0 ∧ MonoOK p.1)
    (hb : ∀ p ∈ L', ∀ f ∈ p.1, BaseShape f.1) :
    ∀ (acc : Tree) (a0 : ℚ) (pre : List (Tree × ℚ)), lfac A4 acc = some (a0, pre) →
      lfac A4 ((L'.map fun p => (termT p.1 p.2, p.2)).foldl
        (fun a (x : Tree × ℚ) => if 0 < x.2 then arith "+" [a, x.1] else arith "-" [a, x.1]) acc)
        = some (a0, pre ++ keysL L') := by
  induction L' with
  | nil => intro acc a0 pre h; simpa [keysL] using h
  | cons p L' ih =>
    intro acc a0 pre h
    simp only [List.map_cons, List.foldl_cons]
    have hp := hL p (by simp)
    have ht := lfac_termT hp.1 hp.2 (hb p (by simp))
    rw [ih (fun q hq => hL q (by simp [hq])) (fun q hq => hb q (by simp [hq])) _ a0
      (pre ++ [(monoTree p.1, p.2)])]
    · simp [keysL]
    · split_ifs with h0
      · rw [lfac_add, h, ht]; simp [abs_of_pos h0]
      · rw [lfac_sub, h, ht]; simp [abs_of_nonpos (le_of_not_gt h0)]

/-- `lfac` of a sum in normal form gives back its constant and its terms. -/
theorem lfac_sumT {c0 : ℚ} {L : List (List (Tree × ℕ) × ℚ)} (hL : ∀ p ∈ L, p.2 ≠ 0 ∧ MonoOK p.1)
    (hb : ∀ p ∈ L, ∀ f ∈ p.1, BaseShape f.1) : lfac A4 (sumT c0 L) = some (c0, keysL L) := by
  unfold sumT sumOf
  rcases L with _ | ⟨p, L'⟩
  · simp only [List.map_nil]; rw [lfac_num (isNum_numNode c0), val_numNode]; rfl
  simp only [List.map_cons]
  have hp := hL p (by simp)
  have hbp := hb p (by simp)
  have ht := lfac_termT hp.1 hp.2 hbp
  have hfirst : lfac A4 (if 0 < p.2 then termT p.1 p.2 else arith "-" [termT p.1 p.2])
      = some (0, [(monoTree p.1, p.2)]) := by
    split_ifs with h0
    · rw [ht, abs_of_pos h0]
    · rw [lfac_neg (a := termT p.1 p.2) (by unfold termT; exact (prodBuild_shape (abs_ne_zero.2 hp.1) hp.2 hbp).1), ht]
      simp [abs_of_nonpos (le_of_not_gt h0)]
  have hf := lfac_fold (L' := L') (fun q hq => hL q (by simp [hq]))
    (fun q hq => hb q (by simp [hq])) _ 0 _ hfirst
  have e : keysL (p :: L') = [(monoTree p.1, p.2)] ++ keysL L' := by simp [keysL]
  by_cases h0 : c0 = 0
  · simp only [h0, ↓reduceIte]; rw [e]; exact hf
  by_cases h1 : 0 < c0
  · simp only [h0, h1, ↓reduceIte]
    rw [lfac_add, hf, lfac_num (isNum_numNode _), val_numNode, e]
    simp [abs_of_pos h1]
  · simp only [h0, h1, ↓reduceIte]
    rw [lfac_sub, hf, lfac_num (isNum_numNode _), val_numNode, e]
    simp [abs_of_nonpos (le_of_not_gt h1)]

/-! ## `linBuild` builds sums in normal form -/

/-- The data of a monomial the mirror can rebuild. -/
def MonoB (M : List (Tree × ℕ)) : Prop := MonoOK M ∧ ∀ f ∈ M, BaseShape f.1

theorem MonoB.perm {M M' : List (Tree × ℕ)} (h : MonoB M) (hp : M'.Perm M) : MonoB M' := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  refine ⟨⟨?_, (hp.map _).nodup_iff.2 h2, fun f hf => h3 f (hp.subset hf), ?_⟩,
    fun f hf => h5 f (hp.subset hf)⟩
  · intro e; subst e; exact h1 (List.Perm.nil_eq hp).symm
  · intro b e; subst e; exact h4 b (List.perm_singleton.1 hp.symm)

theorem termTree_mono {M : List (Tree × ℕ)} (hM : MonoB M) {c : ℚ} (_hc : c ≠ 0) :
    termTree A4 (monoTree M) c = some (termT M c) := by
  rw [termTree.eq_1]
  by_cases h1 : |c| = 1
  · rw [ite_eq_left h1]; unfold termT monoTree; rw [h1]
  rw [ite_eq_right h1, ite_eq_left A4_powr]
  obtain ⟨M', hp, e⟩ := pfac_prodBuild one_ne_zero hM.1 hM.2
  have hM' := hM.perm hp
  unfold monoTree
  rw [e]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, mul_one, mergeF_castL,
    mergeN_self hM'.1.2.1 hM'.1.2.2.1, Option.some.injEq]
  exact prodBuild_perm _ hp hM'.1.2.1 hM'.1.2.2.1

/-- `termTrees` of the terms of a sum. -/
theorem termTrees_keys {L : List (List (Tree × ℕ) × ℚ)} (hL : ∀ p ∈ L, p.2 ≠ 0 ∧ MonoB p.1) :
    termTrees A4 (keysL L) = some (L.map fun p => (termT p.1 p.2, p.2)) := by
  induction L with
  | nil => rw [keysL, List.map_nil, termTrees.eq_1]; rfl
  | cons p L ih =>
    have hp := hL p (by simp)
    rw [keysL, List.map_cons, termTrees.eq_2, termTree_mono hp.2 hp.1, ← keysL,
      ih fun q hq => hL q (by simp [hq])]
    rfl

/-- The terms the mirror is given, each a monomial it can rebuild, with bases in `B`. -/
def TermsB (B : Tree → Prop) (ts : List (Tree × ℚ)) : Prop :=
  ∀ x ∈ ts, ∃ M, MonoB M ∧ (∀ f ∈ M, B f.1) ∧ x.1 = monoTree M

theorem TermsB.append {B : Tree → Prop} {a b : List (Tree × ℚ)} (ha : TermsB B a) (hb : TermsB B b) :
    TermsB B (a ++ b) := by
  intro x hx; rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

theorem TermsB.map {B : Tree → Prop} {a : List (Tree × ℚ)} (ha : TermsB B a) (f : ℚ → ℚ) :
    TermsB B (a.map fun x => (x.1, f x.2)) := by
  intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ha y hy

/-- `linBuild` returns a sum in normal form (or a numeral). -/
theorem linBuild_nf {B : Tree → Prop} {c0 : ℚ} {ts : List (Tree × ℚ)} (hts : TermsB B ts) :
    ∃ L, SumOK L ∧ (∀ p ∈ L, MonoB p.1 ∧ ∀ f ∈ p.1, B f.1) ∧
      linBuild A4 c0 ts = some (sumT c0 L) := by
  set l := sortM (mergeT ts)
  have hperm : l.Perm (mergeT ts) := sortM_perm _
  have hstrict : (l.map (·.1)).Pairwise (fun a b => lt a b = true) := sortM_strict (mergeT_nodup ts)
  have hne : ∀ x ∈ l, x.2 ≠ 0 := fun x hx => mergeT_ne ts x (hperm.subset hx)
  have hval : ∀ x ∈ l, ∃ M, (MonoB M ∧ ∀ f ∈ M, B f.1) ∧ x.1 = monoTree M := by
    intro x hx
    obtain ⟨z, hz, ez⟩ := mergeT_origin (hperm.subset hx)
    obtain ⟨M, hM, hB, e⟩ := hts z hz
    exact ⟨M, ⟨hM, hB⟩, ez ▸ e⟩
  have key : ∀ (l : List (Tree × ℚ)), (∀ x ∈ l, x.2 ≠ 0) →
      (∀ x ∈ l, ∃ M, (MonoB M ∧ ∀ f ∈ M, B f.1) ∧ x.1 = monoTree M) →
      ∃ L, keysL L = l ∧ ∀ p ∈ L, p.2 ≠ 0 ∧ MonoB p.1 ∧ ∀ f ∈ p.1, B f.1 := by
    intro l
    induction l with
    | nil => intro _ _; exact ⟨[], rfl, by simp⟩
    | cons x l ih =>
      intro h1 h2
      obtain ⟨M, hM, e⟩ := h2 x (by simp)
      obtain ⟨L, hL, hL'⟩ := ih (fun y hy => h1 y (by simp [hy])) (fun y hy => h2 y (by simp [hy]))
      refine ⟨(M, x.2) :: L, by simp [keysL, ← hL, ← e], ?_⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨h1 x (by simp), hM⟩
      · exact hL' p hp
  obtain ⟨L, hL, hL'⟩ := key l hne hval
  refine ⟨L, ⟨?_, fun p hp => ⟨(hL' p hp).1, (hL' p hp).2.1.1⟩⟩, fun p hp => (hL' p hp).2, ?_⟩
  · have : L.map (fun p => monoTree p.1) = l.map (·.1) := by
      rw [← hL]; simp [keysL, Function.comp_def]
    rw [this]; exact hstrict
  · rw [linBuild.eq_1, show sortM (mergeT ts) = keysL L from hL.symm,
      termTrees_keys fun p hp => ⟨(hL' p hp).1, (hL' p hp).2.1⟩]
    rfl

/-- `linBuild` of the terms of a sum in normal form rebuilds the sum. -/
theorem linBuild_keys {c0 : ℚ} {L : List (List (Tree × ℕ) × ℚ)} (s : SumOK L)
    (hb : ∀ p ∈ L, MonoB p.1) : linBuild A4 c0 (keysL L) = some (sumT c0 L) := by
  have hk : (keysL L).map (·.1) = L.map fun p => monoTree p.1 := by
    simp [keysL, Function.comp_def]
  have hL : ∀ p ∈ L, p.2 ≠ 0 ∧ MonoB p.1 := fun p hp => ⟨(s.2 p hp).1, hb p hp⟩
  rw [linBuild.eq_1, mergeT_self (by rw [hk]; exact nodup_of_lt s.1) (by
      intro x hx; simp only [keysL, List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx; exact (s.2 p hp).1),
    sortM_id (by rw [hk]; exact s.1), termTrees_keys hL]
  rfl

/-! ## `primSum` and `pfac` on sums in normal form -/

theorem contentOf_neg {c0 : ℚ} {m : Tree} {c : ℚ} {ts : List (Tree × ℚ)} (hc : c < 0) :
    contentOf c0 ((m, c) :: ts) < 0 := by
  rw [contentOf_eq]
  simp only [List.headD_cons, hc, ↓reduceIte, neg_neg_iff_pos]
  exact lt_of_le_of_ne (rg_nonneg _) (rg_ne_zero (q := c) (by simp [qsOf]) hc.ne).symm

theorem contentOf_ne {c0 : ℚ} {m : Tree} {c : ℚ} {ts : List (Tree × ℚ)} (hc : c ≠ 0) :
    contentOf c0 ((m, c) :: ts) ≠ 0 := fun h =>
  hc ((contentOf_eq_zero h).2 (m, c) (by simp))

/-- `primSum` of a sum in normal form: its content, and the sum divided by it. -/
theorem primSum_sumT {c0 : ℚ} {L : List (List (Tree × ℕ) × ℚ)} (s : SumOK L) (hne : L ≠ [])
    (hb : ∀ p ∈ L, MonoB p.1) :
    primSum A4 (sumT c0 L) = some (if contentOf c0 (keysL L) = 1 then (1, sumT c0 L) else
      (contentOf c0 (keysL L), sumT (c0 / contentOf c0 (keysL L))
        (L.map fun p => (p.1, p.2 / contentOf c0 (keysL L))))) := by
  have hL : ∀ p ∈ L, p.2 ≠ 0 ∧ MonoOK p.1 := fun p hp => ⟨(s.2 p hp).1, (s.2 p hp).2⟩
  have hk : (keysL L).map (·.1) = L.map fun p => monoTree p.1 := by
    simp [keysL, Function.comp_def]
  have hk0 : contentOf c0 (keysL L) ≠ 0 := by
    obtain ⟨p, L', rfl⟩ := List.exists_cons_of_ne_nil hne
    simpa [keysL] using contentOf_ne (c0 := c0) (m := monoTree p.1)
      (ts := keysL L') (s.2 p (by simp)).1
  rw [primSum.eq_1, lfac_sumT hL (fun p hp => (hb p hp).2)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [sortM_id (by rw [hk]; exact s.1)]
  by_cases h1 : contentOf c0 (keysL L) = 1
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, ↓reduceIte]
    have e : ((keysL L).map fun x => match x with | (m, c) => (m, c / contentOf c0 (keysL L)))
        = keysL (L.map fun p => (p.1, p.2 / contentOf c0 (keysL L))) := by
      simp [keysL, Function.comp_def]
    have s' : SumOK (L.map fun p => (p.1, p.2 / contentOf c0 (keysL L))) := by
      refine ⟨by simpa [Function.comp_def] using s.1, ?_⟩
      intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨div_ne_zero (s.2 q hq).1 hk0, (s.2 q hq).2⟩
    rw [e, linBuild_keys s' (by intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact hb q hq)]
    rfl

/-! ## Bases -/

theorem sum_shape {t : Tree} (h : isSum t = true) :
    isNum t = false ∧ hd t ≠ "*" ∧ intExp t = none ∧ ∀ x k, t ≠ node (sym "^") [x, int k] := by
  have hh : hd t = "+" ∨ hd t = "-" := by
    simp only [isSum, Bool.or_eq_true, beq_iff_eq] at h; exact h
  rcases hh with h1 | h1 <;> obtain ⟨hn, l, rfl⟩ := hd_spec h1 (by decide) <;>
    exact ⟨hn, by rw [h1]; decide, by simp [intExp], fun x k e => by simp at e⟩

/-- `pfac` of a primitive sum is the sum itself. -/
theorem pfac_psum {b : Tree} (hs : isSum b = true) (hp : primSum A4 b = some (1, b)) :
    pfac A4 b = some (1, [(b, 1)]) := by
  obtain ⟨hn, hm, hi, _⟩ := sum_shape hs
  rw [pfac.eq_1, ite_false' hn, ite_eq_right (by simpa using hm)]
  simp only [A4_quor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hi]
  rw [pfacSum.eq_1, ite_eq_left (by simp [A4_linr, hs]), hp]
  simp [hs]

theorem prodBuild_single (a : Tree) : prodBuild 1 (castL [(a, 1)]) = a := by
  have e1 : NestedMirror.mergeF (castL [(a, 1)]) = castL [(a, 1)] := by
    rw [mergeF_castL, mergeN_self (by simp) (by simp)]
  unfold prodBuild
  simp only [one_ne_zero, ↓reduceIte, e1]
  simp [castL, sortLt, RingMirror.insertLt, facNode, mulChain]

theorem sumT_atom (a : Tree) : sumT 0 [([(a, 1)], 1)] = a := by
  simp [sumT, sumOf, termT, prodBuild_single]

/-- A sum with one positive term is the product. -/
theorem sumT_pos {M : List (Tree × ℕ)} {c : ℚ} (hc : 0 < c) : sumT 0 [(M, c)] = termT M c := by
  simp [sumT, sumOf, hc]

theorem sumT_neg {M : List (Tree × ℕ)} {c : ℚ} (hc : c < 0) :
    sumT 0 [(M, c)] = arith "-" [termT M c] := by
  simp [sumT, sumOf, not_lt.2 hc.le]

theorem isSum_psum {c0 : ℚ} {L : List (List (Tree × ℕ) × ℚ)}
    (h2 : 2 ≤ L.length + (if c0 = 0 then 0 else 1)) : isSum (sumT c0 L) = true :=
  isSum_sumOf (by simpa using h2)

/-- Every base is one `pfac` keeps whole. -/
theorem NF_base (n : ℕ) : ∀ b, NF n true b → BaseShape b := by
  induction n with
  | zero =>
    intro b h; cases h
    exact ⟨isNum_sym _, by simp [hd, isNum_sym], fun x k e => by simp at e,
      pfac_atom (isNum_sym _) (by simp [hd, isNum_sym]) (by simp [intExp]) (isSum_sym _)⟩
  | succ n ih =>
    intro b h
    cases h with
    | sym _ s =>
      exact ⟨isNum_sym _, by simp [hd, isNum_sym], fun x k e => by simp at e,
        pfac_atom (isNum_sym _) (by simp [hd, isNum_sym]) (by simp [intExp]) (isSum_sym _)⟩
    | div hx hy hxy hl =>
      rename_i x y
      have hn := isNum_div hxy
      have hh : hd (arith "/" [x, y]) = "/" := by unfold hd; rw [ite_false' hn]; rfl
      refine ⟨hn, by rw [hh]; decide, fun x k e => by simp [arith] at e, pfac_atom hn
        (by rw [hh]; decide) (fun k e => by simp [intExp, arith] at e) (isSum_div hxy)⟩
    | pow hx hn he =>
      rename_i x e
      have hn' := isNum_node2 (h := "^") (by decide) x (intNode e)
      have hh : hd (arith "^" [x, intNode e]) = "^" := hd_node2 (by decide) _ _
      refine ⟨hn', by rw [hh]; decide, fun y k h => ?_, pfac_atom hn' (by rw [hh]; decide)
        (fun k h => ?_) (isSum_pow x e)⟩
      · simp only [arith, node.injEq, List.cons.injEq, and_true, true_and] at h
        obtain ⟨-, h⟩ := h
        unfold intNode at h; rw [ite_eq_left he] at h; simp at h
      · have : intExp (arith "^" [x, intNode e]) = some e := intExp_intNode x e
        rw [this] at h; simp only [Option.some.injEq] at h; omega
    | psum c0 L s hb h2 hc =>
      have hs := isSum_psum h2
      obtain ⟨hn, hm, _, hp⟩ := sum_shape hs
      have hne : L ≠ [] := by rintro rfl; split_ifs at h2 <;> simp at h2
      have hpr := primSum_sumT (c0 := c0) s hne (fun p hp => ⟨(s.2 p hp).2, fun f hf => ih _ (hb p hp f hf)⟩)
      rw [hc] at hpr; simp only [↓reduceIte] at hpr
      exact ⟨hn, hm, hp, pfac_psum hs hpr⟩

theorem atom_nf {n : ℕ} {a : Tree} (h : NF n true a) (hs : isSum a = false) :
    NF (n + 1) false a := by
  have := NF.sum 0 [([(a, 1)], 1)] ⟨by simp, by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨one_ne_zero, by simp, by simp, by simp, fun b e => by
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e; rw [← e]; exact hs⟩⟩
    (by intro p hp f hf; simp only [List.mem_singleton] at hp; subst hp
        simp only [List.mem_singleton] at hf; subst hf; exact h) (by simp)
  rwa [sumT_atom] at this

/-- A base is also a normal form. -/
theorem NF_base_nf {n : ℕ} {b : Tree} (h : NF n true b) : NF (n + 1) false b := by
  have h' := h
  cases h with
  | sym _ s => exact atom_nf h' (isSum_sym s)
  | div _ _ hxy _ => exact atom_nf h' (isSum_div hxy)
  | pow _ _ _ => exact atom_nf h' (isSum_pow _ _)
  | psum c0 L s hb h2 _ =>
    exact (NF.sum c0 L s hb (by rintro rfl; split_ifs at h2 <;> simp at h2)).mono

/-! ## `lfac` and `pfac` on normal forms -/

/-- A base at some level. -/
def NB (b : Tree) : Prop := ∃ m, NF m true b

theorem NB.shape {b : Tree} (h : NB b) : BaseShape b := NF_base _ b h.choose_spec

theorem lfac_ok {n : ℕ} {x : Tree} (h : NF n false x) :
    ∃ a, lfac A4 x = some a ∧ TermsB NB a.2 := by
  cases h with
  | num _ q => exact ⟨_, lfac_num (isNum_numNode q), by intro y hy; simp at hy⟩
  | sum c0 L s hb _ =>
    refine ⟨_, lfac_sumT (fun p hp => ⟨(s.2 p hp).1, (s.2 p hp).2⟩)
      (fun p hp f hf => NF_base _ _ (hb p hp f hf)), ?_⟩
    intro y hy
    simp only [keysL, List.mem_map] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    exact ⟨p.1, ⟨(s.2 p hp).2, fun f hf => NF_base _ _ (hb p hp f hf)⟩,
      fun f hf => ⟨_, hb p hp f hf⟩, rfl⟩

theorem pfac_of_sum {t : Tree} (hs : isSum t = true) :
    pfac A4 t = (primSum A4 t).bind fun r => if isSum r.2 = true then some (r.1, [(r.2, 1)])
      else (pfac A4 r.2).bind fun q => some (r.1 * q.1, q.2) := by
  obtain ⟨hn, hm, hi, _⟩ := sum_shape hs
  rw [pfac.eq_1, ite_false' hn, ite_eq_right (by simpa using hm)]
  simp only [A4_quor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hi]
  rw [pfacSum.eq_1, ite_eq_left (by simp [A4_linr, hs])]
  rfl

/-- The factors `pfac` returns: positive exponents, bases. -/
def FacOK (fs : List (Tree × ℤ)) : Prop := ∃ F, fs = castL F ∧ ∀ f ∈ F, f.2 ≠ 0 ∧ NB f.1

theorem FacOK.append {a b : List (Tree × ℤ)} (ha : FacOK a) (hb : FacOK b) : FacOK (a ++ b) := by
  obtain ⟨F, rfl, hF⟩ := ha; obtain ⟨G, rfl, hG⟩ := hb
  refine ⟨F ++ G, (castL_append F G).symm, fun f hf => ?_⟩
  rcases List.mem_append.1 hf with h | h
  · exact hF f h
  · exact hG f h

theorem facOK_prod {c : ℚ} (hc : c ≠ 0) {M : List (Tree × ℕ)} (hM : MonoOK M)
    (hb : ∀ f ∈ M, NB f.1) : ∃ a, pfac A4 (prodBuild c (castL M)) = some a ∧ FacOK a.2 := by
  obtain ⟨M', hp, e⟩ := pfac_prodBuild hc hM (fun f hf => (hb f hf).shape)
  exact ⟨_, e, M', rfl, fun f hf => ⟨hM.2.2.1 f (hp.subset hf), hb f (hp.subset hf)⟩⟩

theorem pfac_ok {n : ℕ} {x : Tree} (h : NF n false x) :
    ∃ a, pfac A4 x = some a ∧ FacOK a.2 := by
  cases h with
  | num _ q => exact ⟨_, pfac_num (isNum_numNode q), [], rfl, by simp⟩
  | @sum m c0 L s hb hne =>
    have hB : ∀ p ∈ L, MonoB p.1 := fun p hp => ⟨(s.2 p hp).2, fun f hf => NF_base _ _ (hb p hp f hf)⟩
    have hNB : ∀ p ∈ L, ∀ f ∈ p.1, NB f.1 := fun p hp f hf => ⟨_, hb p hp f hf⟩
    obtain ⟨q, L', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hq0 : q.2 ≠ 0 := (s.2 q (by simp)).1
    have hkeys : keysL (q :: L') = (monoTree q.1, q.2) :: keysL L' := rfl
    by_cases hsz : 2 ≤ (q :: L').length + (if c0 = 0 then 0 else 1)
    · -- a sum: `pfac` returns its content and its primitive part
      have hs := isSum_psum hsz
      rw [pfac_of_sum hs, primSum_sumT s hne hB]
      set k := contentOf c0 (keysL (q :: L'))
      by_cases hk1 : k = 1
      · simp only [hk1, ↓reduceIte, Option.bind_some, hs]
        exact ⟨_, rfl, [(sumT c0 (q :: L'), 1)], rfl, by
          intro f hf; simp only [List.mem_singleton] at hf; subst hf
          exact ⟨one_ne_zero, _, .psum c0 _ s hb hsz (by rw [← hk1])⟩⟩
      · have hk0 : k ≠ 0 := by
          simpa [k, hkeys] using contentOf_ne (c0 := c0) (m := monoTree q.1) (ts := keysL L') hq0
        set Lk := (q :: L').map fun p => (p.1, p.2 / k)
        have sk : SumOK Lk := by
          refine ⟨by simpa [Lk, Function.comp_def] using s.1, ?_⟩
          intro p hp; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
          exact ⟨div_ne_zero (s.2 r hr).1 hk0, (s.2 r hr).2⟩
        have hszk : 2 ≤ Lk.length + (if c0 / k = 0 then 0 else 1) := by
          simpa [Lk, div_eq_zero_iff, hk0] using hsz
        have hck : contentOf (c0 / k) (keysL Lk) = 1 := by
          have e1 : keysL Lk = ((monoTree q.1, q.2) :: keysL L').map
              fun x => (x.1, k⁻¹ * x.2) := by
            simp [Lk, keysL, Function.comp_def, div_eq_inv_mul]
          rw [e1, div_eq_inv_mul, contentOf_smul k⁻¹ (inv_ne_zero hk0) c0 _ _ hq0, ← hkeys]
          exact inv_mul_cancel₀ hk0
        have hpk : NF (m + 1) true (sumT (c0 / k) Lk) :=
          .psum _ _ sk (by intro p hp f hf; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
                           exact hb r hr f hf) hszk hck
        have hs' := isSum_psum hszk
        simp only [hk1, ↓reduceIte, Option.bind_some, hs']
        exact ⟨_, rfl, [(sumT (c0 / k) Lk, 1)], rfl, by
          intro f hf; simp only [List.mem_singleton] at hf; subst hf
          exact ⟨one_ne_zero, _, hpk⟩⟩
    · -- a single term
      have hL' : L' = [] := by
        rcases L' with _ | ⟨r, L'⟩
        · rfl
        · simp at hsz; omega
      have hc0 : c0 = 0 := by
        by_contra hc; subst hL'; simp [hc] at hsz
      subst hL' hc0
      obtain ⟨M, c⟩ := q
      have hM : MonoOK M := (s.2 (M, c) (by simp)).2
      have hbM : ∀ f ∈ M, NB f.1 := hNB (M, c) (by simp)
      rcases lt_or_gt_of_ne hq0 with hneg | hpos
      · -- a negative term: `pfac` divides by the content, which is negative
        have hs : isSum (sumT 0 [(M, c)]) = true := by
          rw [sumT_neg hneg]
          have := hd_neg (a := termT M c) (prodBuild_shape (abs_ne_zero.2 hq0) hM
            (fun f hf => (hbM f hf).shape)).1
          simp [isSum, this]
        rw [pfac_of_sum hs, primSum_sumT s hne hB]
        set k := contentOf 0 (keysL [(M, c)])
        have hkn : k < 0 := contentOf_neg (c0 := 0) (m := monoTree M) (ts := []) hneg
        have hpos' : 0 < c / k := div_pos_of_neg_of_neg hneg hkn
        simp only [show k ≠ 1 by intro e; rw [e] at hkn; norm_num at hkn, ↓reduceIte,
          Option.bind_some, List.map_cons, List.map_nil, zero_div]
        rw [sumT_pos hpos']
        have hs' : isSum (termT M (c / k)) = false :=
          (prodBuild_shape (abs_ne_zero.2 hpos'.ne') hM (fun f hf => (hbM f hf).shape)).2
        simp only [hs', Bool.false_eq_true, ↓reduceIte]
        obtain ⟨a, ea, F, hF, hF'⟩ := facOK_prod (c := |c / k|) (abs_ne_zero.2 hpos'.ne') hM hbM
        unfold termT
        rw [ea]
        exact ⟨_, rfl, F, hF, hF'⟩
      · rw [sumT_pos hpos]
        exact facOK_prod (abs_ne_zero.2 hq0) hM hbM

/-! ## The constructors map normal forms to normal forms -/

/-- A normal form at some level. -/
def NFF (x : Tree) : Prop := ∃ n, NF n false x

theorem level_max {L : List (List (Tree × ℕ) × ℚ)} (h : ∀ p ∈ L, ∀ f ∈ p.1, NB f.1) :
    ∃ m, ∀ p ∈ L, ∀ f ∈ p.1, NF m true f.1 := by
  have one : ∀ M : List (Tree × ℕ), (∀ f ∈ M, NB f.1) → ∃ m, ∀ f ∈ M, NF m true f.1 := by
    intro M
    induction M with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons f M ih =>
      intro hM
      obtain ⟨m, hm⟩ := ih fun g hg => hM g (by simp [hg])
      obtain ⟨k, hk⟩ := hM f (by simp)
      refine ⟨max m k, fun g hg => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hk.le (le_max_right _ _)
      · exact (hm g hg).le (le_max_left _ _)
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons p L ih =>
    obtain ⟨m, hm⟩ := ih fun q hq => h q (by simp [hq])
    obtain ⟨k, hk⟩ := one p.1 (h p (by simp))
    refine ⟨max m k, fun q hq f hf => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (hk f hf).le (le_max_right _ _)
    · exact (hm q hq f hf).le (le_max_left _ _)

theorem nff_sumT {c0 : ℚ} {L : List (List (Tree × ℕ) × ℚ)} (s : SumOK L)
    (hb : ∀ p ∈ L, ∀ f ∈ p.1, NB f.1) : NFF (sumT c0 L) := by
  rcases L with _ | ⟨p, L'⟩
  · exact ⟨0, by simpa [sumT, sumOf] using NF.num 0 c0⟩
  · obtain ⟨m, hm⟩ := level_max hb
    exact ⟨m + 1, .sum c0 _ s hm (by simp)⟩

theorem linBuild_ok {c0 : ℚ} {ts : List (Tree × ℚ)} (hts : TermsB NB ts) {r : Tree}
    (h : linBuild A4 c0 ts = some r) : NFF r := by
  obtain ⟨L, s, hL, e⟩ := linBuild_nf (c0 := c0) hts
  rw [e, Option.some.injEq] at h; subst h
  exact nff_sumT s fun p hp => (hL p hp).2

/-- `snorm` leaves a normal form alone. -/
theorem snorm_nf {n : ℕ} {r r' : Tree} (h : NF n false r) (e : snorm A4 r = some r') : r' = r := by
  rw [snorm.eq_1] at e
  by_cases hs : (!A4.linr || isNum r || isSum r) = true
  · rw [ite_eq_left hs, Option.some.injEq] at e; exact e.symm
  rw [ite_eq_right hs] at e
  simp only [A4_linr, Bool.not_true, Bool.false_or, Bool.or_eq_true, not_or,
    Bool.not_eq_true] at hs
  cases h with
  | num _ q => exact absurd (isNum_numNode q) (by simp [hs.1])
  | sum c0 L s hb hne =>
    -- not a sum, so a single positive term
    have hsz : ¬ 2 ≤ L.length + (if c0 = 0 then 0 else 1) := fun h2 =>
      absurd (isSum_psum h2) (by simp [hs.2])
    obtain ⟨q, L', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hL' : L' = [] := by
      rcases L' with _ | ⟨r, L'⟩
      · rfl
      · simp at hsz; omega
    have hc0 : c0 = 0 := by by_contra hc; subst hL'; simp [hc] at hsz
    subst hL' hc0
    obtain ⟨M, c⟩ := q
    have hM : MonoOK M := (s.2 (M, c) (by simp)).2
    have hbM : ∀ f ∈ M, BaseShape f.1 := fun f hf => NF_base _ _ (hb (M, c) (by simp) f hf)
    have hq0 : c ≠ 0 := (s.2 (M, c) (by simp)).1
    have hpos : 0 < c := by
      rcases lt_or_gt_of_ne hq0 with hneg | hpos
      · exfalso
        rw [sumT_neg hneg] at hs
        have := hd_neg (a := termT M c) (prodBuild_shape (abs_ne_zero.2 hq0) hM hbM).1
        simp [isSum, this] at hs
      · exact hpos
    rw [sumT_pos hpos] at e ⊢
    obtain ⟨M', _, ep⟩ := pfac_prodBuild (abs_ne_zero.2 hq0) hM hbM
    unfold termT at e ⊢
    rw [coefMono_eq, ep] at e
    simp only [Option.bind_eq_bind, Option.bind_some, not_lt.2 (abs_nonneg c), ↓reduceIte,
      Option.pure_def, Option.some.injEq] at e
    exact e.symm

/-- A product built from factors, then normalised by `snorm`, is a normal form. -/
theorem prod_snorm_ok {c : ℚ} {G : List (Tree × ℕ)} (hG : MonoOK G) (hb : ∀ f ∈ G, NB f.1)
    {r' : Tree} (e : snorm A4 (prodBuild c (castL G)) = some r') : NFF r' := by
  by_cases hc : c = 0
  · subst hc
    have : prodBuild 0 (castL G) = numNode 0 := by simp [prodBuild]
    rw [this] at e
    rw [snorm.eq_1, ite_eq_left (by simp [isNum_numNode]), Option.some.injEq] at e
    subst e; exact ⟨0, .num 0 0⟩
  have hbs : ∀ f ∈ G, BaseShape f.1 := fun f hf => (hb f hf).shape
  obtain ⟨m, hm⟩ := level_max (L := [(G, c)]) (by simpa using hb)
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · obtain ⟨h1, h2⟩ := prodBuild_shape hc hG hbs
    rw [snorm.eq_1, ite_eq_right (by simp [A4_linr, h1, h2])] at e
    obtain ⟨G', hp, ep⟩ := pfac_prodBuild hc hG hbs
    rw [coefMono_eq, ep] at e
    simp only [Option.bind_eq_bind, Option.bind_some, hneg, ↓reduceIte] at e
    refine linBuild_ok ?_ e
    intro y hy; simp only [List.mem_singleton] at hy; subst hy
    have hG' : MonoB G' := MonoB.perm ⟨hG, hbs⟩ hp
    exact ⟨G', hG', fun f hf => hb f (hp.subset hf), rfl⟩
  · have hnf : NF (m + 1) false (prodBuild c (castL G)) := by
      have := NF.sum 0 [(G, c)] ⟨by simp, by simpa using ⟨hc, hG⟩⟩ (by simpa using hm) (by simp)
      rwa [sumT_pos hpos, termT, abs_of_pos hpos] at this
    rw [snorm_nf hnf e]; exact ⟨_, hnf⟩

/-- `mulNormal` and then `snorm`, on factors of normal forms, give a normal form. -/
theorem mulNormal_ok {c : ℚ} {fs : List (Tree × ℤ)} (hf : FacOK fs) {r r' : Tree}
    (e1 : mulNormal A4 c fs = some r) (e2 : snorm A4 r = some r') : NFF r' := by
  obtain ⟨F, rfl, hF⟩ := hf
  set G := RingMirror.mergeN F
  have hGk : (G.map (·.1)).Nodup := by
    have := RingMirror.nodup_foldl id F [] (by simp)
    simpa [G, RingMirror.mergeN] using this.sublist ((List.filter_sublist).map _)
  have hGe : ∀ f ∈ G, f.2 ≠ 0 := mergeN_pos F
  have hGb : ∀ f ∈ G, NB f.1 := by
    intro f hf
    have hf' : f ∈ F.foldl (fun acc x => mins id x acc) [] := by
      simp only [G, RingMirror.mergeN] at hf; exact (List.mem_filter.1 hf).1
    obtain ⟨z, hz, ez⟩ := RingMirror.origin_foldl id F [] f hf'
    simp only [List.nil_append] at hz
    rw [← ez]; exact (hF z hz).2
  rw [mulNormal.eq_1, mergeF_castL] at e1
  have mono_of : G ≠ [] → (∀ b, G ≠ [(b, 1)]) → MonoOK G := fun h1 h2 =>
    ⟨h1, hGk, hGe, fun b e => absurd e (h2 b)⟩
  split at e1
  · next b hb =>
    have hG : G = [(b, 1)] := by
      have hb' : castL G = [(b, 1)] := hb
      rcases hm : G with _ | ⟨y, _ | ⟨z, l⟩⟩ <;> rw [hm] at hb' <;> simp [castL] at hb'
      obtain ⟨h1, h2⟩ := hb'
      simp only [List.cons.injEq, and_true]
      exact Prod.ext h1 (by exact_mod_cast h2)
    have hbB : NB b := hGb (b, 1) (by simp [hG])
    split_ifs at e1 with hsc
    · -- `c ≠ 1` times a sum: distributed by `scaled`
      simp only [A4_linr, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hsc
      obtain ⟨k, hk⟩ := hbB
      obtain ⟨a, ea, ta⟩ := lfac_ok (NF_base_nf hk)
      rw [scaled.eq_1, ea] at e1
      simp only [Option.bind_eq_bind, Option.bind_some] at e1
      have hr := linBuild_ok (ta.map (c * ·)) e1
      obtain ⟨n, hn⟩ := hr
      rw [snorm_nf hn e2]; exact ⟨n, hn⟩
    · rw [Option.some.injEq] at e1; subst e1
      by_cases hs : isSum b = true
      · have hc1 : c = 1 := by
          by_contra hc1; apply hsc; simp [A4_linr, hc1, hs]
        subst hc1
        have e3 : prodBuild 1 [(b, 1)] = b := by
          have := prodBuild_single b; simpa [castL] using this
        rw [e3] at e2
        obtain ⟨k, hk⟩ := hbB
        rw [snorm_nf (NF_base_nf hk) e2]; exact ⟨_, NF_base_nf hk⟩
      · have hG' : MonoOK G := ⟨by simp [hG], hGk, hGe, fun b' e => by
          rw [hG] at e; simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e
          subst e; simpa using hs⟩
        have : prodBuild c [(b, 1)] = prodBuild c (castL G) := by simp [hG, castL]
        rw [this] at e2
        exact prod_snorm_ok hG' hGb e2
  · next hb =>
    rw [Option.some.injEq] at e1; subst e1
    by_cases hG0 : G = []
    · have hc0 : castL (RingMirror.mergeN F) = [] := by
        show castL G = []; rw [hG0]; rfl
      have : prodBuild c (castL G) = numNode c ∨ prodBuild c (castL G) = numNode 0 := by
        show prodBuild c (castL (RingMirror.mergeN F)) = _ ∨ _
        rw [hc0]
        by_cases hc : c = 0
        · right; simp [prodBuild, hc]
        · left; simp [prodBuild, hc, NestedMirror.mergeF, sortLt, mulChain]
      have hnum : isNum (prodBuild c (castL G)) = true := by
        rcases this with h | h <;> rw [h] <;> exact isNum_numNode _
      rw [snorm.eq_1, ite_eq_left (by
        simp [show isNum (prodBuild c (castL (RingMirror.mergeN F))) = true from hnum]),
        Option.some.injEq] at e2
      subst e2
      rcases this with h | h <;> rw [h] <;> exact ⟨0, .num 0 _⟩
    · exact prod_snorm_ok (mono_of hG0 fun b e => hb b (by show castL G = _; rw [e]; rfl)) hGb e2

theorem nff_num (q : ℚ) : NFF (numNode q) := ⟨0, .num 0 q⟩

theorem nAdd_ok {x y r : Tree} (hx : NFF x) (hy : NFF y) (h : nAdd A4 x y = some r) : NFF r := by
  rw [nAdd.eq_1] at h
  by_cases hn : (A4.num && isNum x && isNum y) = true
  · rw [ite_eq_left hn, Option.some.injEq] at h; subst h; exact nff_num _
  rw [ite_eq_right hn, ite_eq_left A4_linr] at h
  obtain ⟨n1, h1⟩ := hx; obtain ⟨n2, h2⟩ := hy
  obtain ⟨a, ea, ta⟩ := lfac_ok h1; obtain ⟨b, eb, tb⟩ := lfac_ok h2
  simp only [ea, eb, Option.bind_eq_bind, Option.bind_some] at h
  exact linBuild_ok (ta.append tb) h

theorem nSub_ok {x y r : Tree} (hx : NFF x) (hy : NFF y) (h : nSub A4 x y = some r) : NFF r := by
  rw [nSub.eq_1] at h
  by_cases hn : (A4.num && isNum x && isNum y) = true
  · rw [ite_eq_left hn, Option.some.injEq] at h; subst h; exact nff_num _
  rw [ite_eq_right hn, ite_eq_left A4_linr] at h
  obtain ⟨n1, h1⟩ := hx; obtain ⟨n2, h2⟩ := hy
  obtain ⟨a, ea, ta⟩ := lfac_ok h1; obtain ⟨b, eb, tb⟩ := lfac_ok h2
  simp only [ea, eb, Option.bind_eq_bind, Option.bind_some] at h
  exact linBuild_ok (ta.append (tb.map (- ·))) h

theorem nNeg_ok {x r : Tree} (hx : NFF x) (h : nNeg A4 x = some r) : NFF r := by
  rw [nNeg.eq_1] at h
  by_cases hn : (A4.num && isNum x) = true
  · rw [ite_eq_left hn, Option.some.injEq] at h; subst h; exact nff_num _
  rw [ite_eq_right hn] at h
  by_cases h0 : (A4.id && lit x 0) = true
  · rw [ite_eq_left h0, Option.some.injEq] at h; subst h; exact nff_num _
  rw [ite_eq_right h0, ite_eq_left A4_linr, scaled.eq_1] at h
  obtain ⟨n1, h1⟩ := hx
  obtain ⟨a, ea, ta⟩ := lfac_ok h1
  simp only [ea, Option.bind_eq_bind, Option.bind_some] at h
  exact linBuild_ok (ta.map ((-1) * ·)) h

theorem nMul_ok {x y r : Tree} (hx : NFF x) (hy : NFF y) (h : nMul A4 x y = some r) : NFF r := by
  rw [nMul.eq_1] at h
  by_cases hn : (A4.num && isNum x && isNum y) = true
  · rw [ite_eq_left hn, Option.some.injEq] at h; subst h; exact nff_num _
  rw [ite_eq_right hn] at h
  by_cases h1 : (A4.id && lit x 1) = true
  · rw [ite_eq_left h1, Option.some.injEq] at h; subst h; exact hy
  rw [ite_eq_right h1] at h
  by_cases h2 : (A4.id && lit y 1) = true
  · rw [ite_eq_left h2, Option.some.injEq] at h; subst h; exact hx
  rw [ite_eq_right h2, ite_eq_left A4_powr] at h
  obtain ⟨n1, hx⟩ := hx; obtain ⟨n2, hy⟩ := hy
  obtain ⟨a, ea, fa⟩ := pfac_ok hx; obtain ⟨b, eb, fb⟩ := pfac_ok hy
  simp only [ea, eb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨r0, e1, e2⟩ := h
  exact mulNormal_ok (fa.append fb) e1 e2

theorem nDiv_ok {x y r : Tree} (hx : NFF x) (hy : NFF y) (h : nDiv A4 x y = some r) : NFF r := by
  rw [nDiv.eq_1] at h
  by_cases hn : (A4.num && isNum x && isNum y) = true
  · rw [ite_eq_left hn, Option.some.injEq] at h; subst h; exact nff_num _
  rw [ite_eq_right hn] at h
  simp only [A4_quor, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (A4.id && lit y 1) = true
  · rw [ite_eq_left h1, Option.some.injEq] at h; subst h; exact hx
  rw [ite_eq_right h1, Option.some.injEq] at h; subst h
  obtain ⟨n1, hx⟩ := hx; obtain ⟨n2, hy⟩ := hy
  have hxy : ¬ (isNum x = true ∧ isNum y = true) := by
    rintro ⟨a, b⟩; apply hn; simp [A4_num, a, b]
  have hl : lit y 1 = false := by simpa [A4_id] using h1
  exact ⟨_, NF_base_nf (.div (hx.le (le_max_left n1 n2)) (hy.le (le_max_right n1 n2)) hxy hl)⟩

theorem nPow_ok {x r : Tree} {n : ℤ} (hx : NFF x) (h : nPow A4 x n = some r) : NFF r := by
  rw [nPow.eq_1] at h
  by_cases hn : (A4.num && isNum x) = true
  · rw [ite_eq_left hn, Option.some.injEq] at h; subst h; exact nff_num _
  rw [ite_eq_right hn] at h
  by_cases h1 : (A4.id && decide (n = 1)) = true
  · rw [ite_eq_left h1, Option.some.injEq] at h; subst h; exact hx
  rw [ite_eq_right h1] at h
  by_cases h0 : (A4.id && decide (n = 0)) = true
  · rw [ite_eq_left h0, Option.some.injEq] at h; subst h; exact nff_num _
  rw [ite_eq_right h0] at h
  simp only [A4_id, Bool.true_and, decide_eq_true_eq] at h1 h0
  obtain ⟨m, hx⟩ := hx
  by_cases hp : 1 ≤ n
  · simp only [A4_powr, hp, decide_true, Bool.true_or, Bool.and_self, ↓reduceIte] at h
    obtain ⟨a, ea, F, hF, hF'⟩ := pfac_ok hx
    simp only [ea, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨r0, e1, e2⟩ := h
    refine mulNormal_ok ⟨F.map fun f => (f.1, f.2 * n.toNat), ?_, ?_⟩ e1 e2
    · rw [hF]; exact castL_map_mul F n (by omega)
    · intro f hf; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      exact ⟨Nat.mul_ne_zero (hF' g hg).1 (by omega), (hF' g hg).2⟩
  · simp only [A4_powr, A4_quor, hp, decide_false, Bool.false_and, Bool.or_false,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hnx : isNum x = false := by simpa [A4_num] using hn
    exact ⟨_, NF_base_nf (.pow hx hnx (by omega))⟩

/-- `nf` returns normal forms. -/
theorem nf_ok : ∀ (t : Term) {r : Tree}, NestedMirror.nf A4 t = some r → NFF r := by
  intro t
  induction t with
  | num q => intro r e; simp only [NestedMirror.nf, Option.some.injEq] at e; subst e; exact nff_num q
  | var s =>
    intro r e; simp only [NestedMirror.nf, Option.some.injEq] at e; subst e
    exact ⟨_, NF_base_nf (.sym 0 s)⟩
  | add a b iha ihb =>
    intro r e
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, e⟩ := e
    exact nAdd_ok (iha ex) (ihb ey) e
  | sub a b iha ihb =>
    intro r e
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, e⟩ := e
    exact nSub_ok (iha ex) (ihb ey) e
  | neg a iha =>
    intro r e
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, e⟩ := e
    exact nNeg_ok (iha ex) e
  | mul a b iha ihb =>
    intro r e
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, e⟩ := e
    exact nMul_ok (iha ex) (ihb ey) e
  | div a b iha ihb =>
    intro r e
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, e⟩ := e
    exact nDiv_ok (iha ex) (ihb ey) e
  | pow a n iha =>
    intro r e
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, e⟩ := e
    exact nPow_ok (iha ex) e

/-! ## Canonicity -/

/-- **Canonicity of the mirror of P4 + M4.** Defined terms equal under the rules have the same
normal form. -/
theorem nf_canonical {s t : Term} (hs : DF s) (ht : DF t) (h : NEq s t) {r1 r2 : Tree}
    (h1 : NestedMirror.nf A4 s = some r1) (h2 : NestedMirror.nf A4 t = some r2) : r1 = r2 := by
  obtain ⟨n, hn⟩ := nf_ok s h1
  obtain ⟨m, hm⟩ := nf_ok t h2
  exact NF_inj hn hm (nf_rdV_eq hs ht h h1 h2)

/-- For defined terms whose normal forms the mirror returns: the normal forms are equal exactly
when the terms are equal under the rules. -/
theorem nf_eq_iff {s t : Term} (hs : DF s) (ht : DF t) {r1 r2 : Tree}
    (h1 : NestedMirror.nf A4 s = some r1) (h2 : NestedMirror.nf A4 t = some r2) :
    r1 = r2 ↔ NEq s t :=
  ⟨fun e => nf_eq_imp hs ht h1 (e ▸ h2), fun h => nf_canonical hs ht h h1 h2⟩

end FricasSymbolic.NestedClosure
