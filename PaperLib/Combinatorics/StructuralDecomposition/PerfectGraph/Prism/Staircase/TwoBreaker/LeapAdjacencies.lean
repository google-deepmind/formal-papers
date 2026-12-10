/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.MaximalSet
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Adjacencies given by the leap

The leap `a, b` found for two adjacent stars has a fixed pattern of edges to the antipath. This file
reads that pattern back into `G`.

## Main results

* `leap_adjacencies`: the edges of the leap vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Elementary plumbing -/

/-- Indexing a list at provably-equal indices gives the same element. -/
private theorem getElem_idx_eq {W : Type*} {l : List W} {i j : ℕ} (hij : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst hij; rfl

/-- The length of `b₁ :: (q ++ [a₁])` is `q.length + 2`. -/
private theorem length_cons_append {W : Type*} (b₁ a₁ : W) (q : List W) :
    (b₁ :: (q ++ [a₁])).length = q.length + 2 := by
  simp

/-- Indexing `b₁ :: (q ++ [a₁])` at `i + 1` gives `q[i]`. -/
private theorem getElem_succ_cons_append {W : Type*} (b₁ a₁ : W) (q : List W) {i : ℕ}
    (hi : i < q.length) (h : i + 1 < (b₁ :: (q ++ [a₁])).length) :
    (b₁ :: (q ++ [a₁]))[i + 1]'h = q[i]'hi := by
  rw [List.getElem_cons_succ, List.getElem_append_left hi]

omit [Fintype V] [DecidableEq V] in
/-- `¬ Gᶜ.Adj x y` together with `x ≠ y` is `G.Adj x y`. -/
private theorem adj_of_not_compl_adj {G : SimpleGraph V} {x y : V} (hne : x ≠ y)
    (hc : ¬ Gᶜ.Adj x y) : G.Adj x y := by
  by_contra hcon
  exact hc ((SimpleGraph.compl_adj G x y).mpr ⟨hne, hcon⟩)

omit [DecidableEq V] [Fintype V] in
/-- An interior vertex of the banister lies outside `Q`. -/
private theorem leap_vertex_not_mem_Q {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {a : V}
    (ha : a ∈ interior R₀) : a ∉ Q :=
  open scoped Classical in
  h.not_mem_Q_of_mem_banister a (interior_subset ha)

omit [DecidableEq V] [Fintype V] in
/-- Suppose `a, b` in the interior of the banister form a leap in the complement for `b₁ :: (q ++
[a₁])`, where `q` is an antipath from the left star `u` to the right star `v` with interior in `Q`.
Then `a` sees `u` and not `v`, `b` sees `v` and not `u`, both `a` and `b` see every interior vertex
of `q`, and neither lies on `q`. -/
theorem leap_adjacencies [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V}
    {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {u v a₁ b₁ a b : V} {q : List V}
    (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    (hq : IsAntipathFrom G q u v) (hqlen : 3 ≤ pathLength q)
    (hqQ : ∀ z ∈ interior q, z ∈ Q)
    (ha : a ∈ interior R₀) (hb : b ∈ interior R₀)
    (hleap : IsLeapForPath Gᶜ (b₁ :: (q ++ [a₁])) b a) :
    (¬ G.Adj a v) ∧ G.Adj b v ∧ (¬ G.Adj b u) ∧ G.Adj a u ∧
      (∀ w ∈ interior q, G.Adj a w ∧ G.Adj b w) ∧
      a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ (∀ w ∈ q, a ≠ w ∧ b ≠ w) := by
  have := Fintype.ofFinite V
  classical
  have hpl : pathLength q = q.length - 1 := pathLength.eq_1 q
  have hq4 : 4 ≤ q.length := by omega
  have hn : (b₁ :: (q ++ [a₁])).length = q.length + 2 := length_cons_append b₁ a₁ q
  obtain ⟨-, -, -, -, hbadj, haadj⟩ := hleap
  have h1lt : (1 : ℕ) < (b₁ :: (q ++ [a₁])).length := by omega
  have hmlt : q.length < (b₁ :: (q ++ [a₁])).length := by omega
  have hp1 : (b₁ :: (q ++ [a₁]))[1]'h1lt = u := by
    rw [getElem_idx_eq (j := 0 + 1) (by omega) h1lt (by omega),
      getElem_succ_cons_append b₁ a₁ q (by omega)]
    exact getElem_zero_of_head? hq.head?_eq (by omega)
  have hpv : (b₁ :: (q ++ [a₁]))[q.length]'hmlt = v := by
    rw [getElem_idx_eq (j := (q.length - 1) + 1) (by omega) hmlt (by omega),
      getElem_succ_cons_append b₁ a₁ q (by omega)]
    exact getElem_last_of_getLast? hq.getLast?_eq (by omega)
  obtain ⟨aA, haA⟩ := h.strip_stepConnected.nonempty.1
  obtain ⟨bB, hbB⟩ := h.strip_stepConnected.nonempty.2
  have hneu : ∀ x ∈ interior R₀, x ≠ u := fun x hx he =>
    h.interior_anticomplete_strip hx (Or.inl (Or.inl haA)) (he ▸ hu.complete aA haA)
  have hnev : ∀ x ∈ interior R₀, x ≠ v := fun x hx he =>
    h.interior_anticomplete_strip hx (Or.inl (Or.inr hbB)) (he ▸ hv.complete bB hbB)
  have hanu := hneu a ha; have hbnu := hneu b hb
  have hanv := hnev a ha; have hbnv := hnev b hb
  have hanw : ∀ w ∈ interior q, a ≠ w := fun w hw he => leap_vertex_not_mem_Q h ha (he ▸ hqQ w hw)
  have hbnw : ∀ w ∈ interior q, b ≠ w := fun w hw he => leap_vertex_not_mem_Q h hb (he ▸ hqQ w hw)
  have hbu : Gᶜ.Adj b u := hp1 ▸ (hbadj 1 h1lt).mpr (Or.inr (Or.inl rfl))
  have hav : Gᶜ.Adj a v := hpv ▸ (haadj q.length hmlt).mpr (Or.inr (Or.inl (by omega)))
  have hnau : ¬ Gᶜ.Adj a u := fun hcon => by
    rw [← hp1] at hcon; rcases (haadj 1 h1lt).mp hcon with h' | h' | h' <;> omega
  have hnbv : ¬ Gᶜ.Adj b v := fun hcon => by
    rw [← hpv] at hcon; rcases (hbadj q.length hmlt).mp hcon with h' | h' | h' <;> omega
  have hint : ∀ w ∈ interior q, G.Adj a w ∧ G.Adj b w := by
    intro w hw
    obtain ⟨k, hk, hk1, hk2, hkw⟩ := exists_getElem_of_mem_interior hq.isPathList hw
    have hklt : k + 1 < (b₁ :: (q ++ [a₁])).length := by omega
    have hpw : (b₁ :: (q ++ [a₁]))[k + 1]'hklt = w :=
      (getElem_succ_cons_append b₁ a₁ q hk hklt).trans hkw
    refine ⟨adj_of_not_compl_adj (hanw w hw) fun hcon => ?_,
      adj_of_not_compl_adj (hbnw w hw) fun hcon => ?_⟩
    · rw [← hpw] at hcon; rcases (haadj (k + 1) hklt).mp hcon with h' | h' | h' <;> omega
    · rw [← hpw] at hcon; rcases (hbadj (k + 1) hklt).mp hcon with h' | h' | h' <;> omega
  have hqne : ∀ w ∈ q, a ≠ w ∧ b ≠ w := by
    intro w hw
    by_cases hwu : w = u
    · exact ⟨hwu ▸ hanu, hwu ▸ hbnu⟩
    by_cases hwv : w = v
    · exact ⟨hwv ▸ hanv, hwv ▸ hbnv⟩
    have hwint := (mem_interior_iff_of_pathFrom hq).mpr ⟨hw, hwu, hwv⟩
    exact ⟨hanw w hwint, hbnw w hwint⟩
  exact ⟨((SimpleGraph.compl_adj G a v).mp hav).2, adj_of_not_compl_adj hbnv hnbv,
    ((SimpleGraph.compl_adj G b u).mp hbu).2, adj_of_not_compl_adj hanu hnau,
    hint, hanu, hanv, hbnu, hbnv, hqne⟩

end PaperLib.PerfectGraph
