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

end FricasSymbolic.NestedClosure
