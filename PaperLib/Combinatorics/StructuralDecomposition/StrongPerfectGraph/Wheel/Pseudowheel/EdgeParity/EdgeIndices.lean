/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleCompleteEdgeCount
import Mathlib.Data.List.GetD
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Counting complete edges by index

The `Y`-complete edges of an induced path are exactly its consecutive pairs of `Y`-complete
vertices. This file counts them by their positions along the path, and counts the `Y`-complete ends
of the path.

## Main definitions

* `completeEdgeIndices`: positions of the complete edges

## Main results

* `ncard_yEdges_eq_ncard_completeEdgeIndices`: the two counts agree
* `ncard_complete_ends`: the number of complete ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The set of indices `k` such that the `k`-th and `(k + 1)`-st vertices of `p` both exist and are
`Y`-complete. -/
@[expose] def completeEdgeIndices (G : SimpleGraph V) (Y : Set V) (p : List V) : Set ℕ :=
  {k : ℕ | ∃ hk : k + 1 < p.length,
    VertexComplete G (p[k]'(Nat.lt_of_succ_lt hk)) Y ∧ VertexComplete G (p[k + 1]'hk) Y}

/-- For an induced path, the number of `Y`-complete edges equals the number of indices of
consecutive `Y`-complete pairs. Two vertices of an induced path are adjacent exactly when their
positions differ by one. -/
theorem ncard_yEdges_eq_ncard_completeEdgeIndices {G : SimpleGraph V} {Y : Set V} {p : List V}
    (hp : IsPathList G p) :
    (yEdges G Y p).ncard = (completeEdgeIndices G Y p).ncard := by
  classical
  obtain ⟨hne, hnd, hadj⟩ := hp
  have hpos : 0 < p.length := List.length_pos_of_ne_nil hne
  set d : V := p[0]'hpos with hd
  set f : ℕ → Sym2 V := fun k => s(p.getD k d, p.getD (k + 1) d) with hf
  have hgetD : ∀ (k : ℕ) (hk : k < p.length), p.getD k d = p[k]'hk :=
    fun k hk => List.getD_eq_getElem p d hk
  -- `f` sends the index set onto the edge set.
  have himg : yEdges G Y p = f '' completeEdgeIndices G Y p := by
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, rfl, hadjuv, huY, hvY⟩
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hv
      rcases (hadj a b ha hb).mp hadjuv with hab | hba
      · refine ⟨a, ⟨by omega, ?_, ?_⟩, ?_⟩
        · exact huY
        · have : (p[a + 1]'(by omega)) = (p[b]'hb) := by congr 1
          rw [this]; exact hvY
        · simp only [hf]
          rw [hgetD a ha, hgetD (a + 1) (by omega)]
          congr 2
      · refine ⟨b, ⟨by omega, ?_, ?_⟩, ?_⟩
        · exact hvY
        · have : (p[b + 1]'(by omega)) = (p[a]'ha) := by congr 1
          rw [this]; exact huY
        · simp only [hf]
          rw [hgetD b hb, hgetD (b + 1) (by omega)]
          rw [show (p[b + 1]'(by omega)) = (p[a]'ha) by congr 1]
          exact Sym2.eq_swap
    · rintro ⟨k, ⟨hk, hkY, hk1Y⟩, rfl⟩
      refine ⟨p.getD k d, ?_, p.getD (k + 1) d, ?_, rfl, ?_, ?_, ?_⟩
      · rw [hgetD k (by omega)]; exact List.getElem_mem _
      · rw [hgetD (k + 1) hk]; exact List.getElem_mem _
      · rw [hgetD k (by omega), hgetD (k + 1) hk]
        exact (hadj k (k + 1) (by omega) hk).mpr (Or.inl rfl)
      · rw [hgetD k (by omega)]; exact hkY
      · rw [hgetD (k + 1) hk]; exact hk1Y
  -- `f` is injective on the index set.
  have hinj : Set.InjOn f (completeEdgeIndices G Y p) := by
    rintro k ⟨hk, -, -⟩ l ⟨hl, -, -⟩ hkl
    simp only [hf] at hkl
    rw [hgetD k (by omega), hgetD (k + 1) hk, hgetD l (by omega), hgetD (l + 1) hl] at hkl
    have hinj' : ∀ (a b : ℕ) (ha : a < p.length) (hb : b < p.length),
        ((p[a]'ha) = (p[b]'hb) ↔ a = b) := by
      intro a b ha hb
      exact List.Nodup.getElem_inj_iff hnd
    rcases Sym2.eq_iff.mp hkl with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact (hinj' _ _ _ _).mp h1
    · exact absurd ((hinj' _ _ _ _).mp h2) (by have := (hinj' _ _ _ _).mp h1; omega)
  rw [himg, Set.InjOn.ncard_image hinj]

open Classical in
/-- For distinct `p₁` and `pₙ`, the number of `Y`-complete vertices among them is the sum of one for
each that is `Y`-complete. -/
theorem ncard_complete_ends {G : SimpleGraph V} {Y : Set V} {p₁ pₙ : V} (hne : p₁ ≠ pₙ) :
    {w : V | (w = p₁ ∨ w = pₙ) ∧ VertexComplete G w Y}.ncard =
      (if VertexComplete G p₁ Y then 1 else 0) + (if VertexComplete G pₙ Y then 1 else 0) := by
  classical
  by_cases h1 : VertexComplete G p₁ Y <;> by_cases h2 : VertexComplete G pₙ Y
  · have hset : {w : V | (w = p₁ ∨ w = pₙ) ∧ VertexComplete G w Y} = {p₁, pₙ} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h => h.1, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, h1⟩
      · exact ⟨Or.inr rfl, h2⟩
    rw [hset, Set.ncard_pair hne, ite_eq_left h1, ite_eq_left h2]
  · have hset : {w : V | (w = p₁ ∨ w = pₙ) ∧ VertexComplete G w Y} = {p₁} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hw⟩
        · rfl
        · exact absurd hw h2
      · rintro rfl
        exact ⟨Or.inl rfl, h1⟩
    rw [hset, Set.ncard_singleton, ite_eq_left h1, ite_eq_right h2]
  · have hset : {w : V | (w = p₁ ∨ w = pₙ) ∧ VertexComplete G w Y} = {pₙ} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hw⟩
        · exact absurd hw h1
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, h2⟩
    rw [hset, Set.ncard_singleton, ite_eq_right h1, ite_eq_left h2]
  · have hset : {w : V | (w = p₁ ∨ w = pₙ) ∧ VertexComplete G w Y} = (∅ : Set V) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl)
      · exact h1
      · exact h2
    rw [hset, Set.ncard_empty, ite_eq_right h1, ite_eq_right h2]

end PaperLib.PerfectGraph
