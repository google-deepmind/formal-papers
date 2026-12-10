/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddCompleteEdges.CounterexampleStructure
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Facts about the antipath blocks

This file collects small facts about the antipath blocks: the first block starts with two named
vertices, the two sets are disjoint, and the sets used for a smaller counterexample are
anticonnected.

## Main results

* `anticonnectedSet_firstMissSet`: the sets are anticonnected

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- A vertex lies in `p.drop k` if and only if it is `p[i]` for some `i ≥ k`. -/
theorem mem_drop_iff_exists_index (p : List V) (k : ℕ) (v : V) :
    v ∈ p.drop k ↔ ∃ i, ∃ hi : i < p.length, k ≤ i ∧ p[i]'hi = v := by
  constructor
  · intro hv
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
    have hki : k + i < p.length := by simp only [List.length_drop] at hi; omega
    exact ⟨k + i, hki, by omega, (List.getElem_drop ..).symm.trans he⟩
  · rintro ⟨i, hi, hki, rfl⟩
    have hsub : i - k < (p.drop k).length := by rw [List.length_drop]; omega
    have he : (p.drop k)[i-k]'hsub = p[i]'hi := by
      simp only [List.getElem_drop]
      congr 1
      omega
    exact he ▸ List.getElem_mem hsub

/-- The first block starts with `x₁` followed by a second vertex `x₂`. -/
theorem AntipathBlocks.exists_qX_eq_cons_cons {G : SimpleGraph V} {X Y : Set V} (b : AntipathBlocks
    G X Y) :
    ∃ x₂ r, b.qX = b.x₁ :: x₂ :: r := by
  have hlen := b.hXlong
  cases hx : b.qX with
  | nil => simp [hx] at hlen
  | cons x q =>
    have he : x = b.x₁ := by simpa [hx] using b.hxhead
    cases q with
    | nil => simp [hx] at hlen
    | cons x₂ r => exact ⟨x₂, r, by simp [he]⟩

/-- The sets `X` and `Y` are disjoint, since the antipath has no repeated vertex. -/
theorem AntipathBlocks.disjoint {G : SimpleGraph V} {X Y : Set V}
    (b : AntipathBlocks G X Y) : Disjoint X Y := by
  apply Set.disjoint_left.mpr
  intro v hvX hvY
  exact (List.nodup_append.mp b.hanti.nodup).2.2 v
    ((b.hXverts v).mpr hvX) v ((b.hYverts v).mpr hvY) rfl

/-- Removing the first vertex leaves exactly the tail of the whole antipath. -/
private theorem tail_set [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (b : AntipathBlocks G X Y) :
    (X \ {b.x₁}) ∪ Y = {v | v ∈ (b.qX ++ b.qY).drop 1} := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x₂, r, hx⟩ := AntipathBlocks.exists_qX_eq_cons_cons b
  have hnd := b.hanti.nodup
  rw [hx] at hnd
  have hn : b.x₁ ∉ x₂ :: (r ++ b.qY) := (List.nodup_cons.mp hnd).1
  ext v
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  rw [← b.hXverts, ← b.hYverts, hx]
  simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.mem_cons,
    List.mem_append] at hn ⊢
  constructor
  · rintro (⟨hv | hv | hv, hne⟩ | hv)
    · exact (hne hv).elim
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  · intro hv
    have hne : v ≠ b.x₁ := by intro he; subst v; exact hn hv
    rcases hv with hv | hv | hv
    · exact Or.inl ⟨Or.inr (Or.inl hv), hne⟩
    · exact Or.inl ⟨Or.inr (Or.inr hv), hne⟩
    · exact Or.inr hv

/-- The first-miss set `W` equals the prefix of the dropped antipath up to `t₀`. -/
private theorem W_set [Finite V] {G : SimpleGraph V} {X Y : Set V} {p₁ : V}
    (b : AntipathBlocks G X Y) (t : FirstMissContext p₁ b) :
    firstMissSet b t = {v | v ∈ ((b.qX ++ b.qY).drop 1).take (b.qX.length - 1 + t.t₀)} := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x₂, r, hx⟩ := AntipathBlocks.exists_qX_eq_cons_cons b
  have hnd := b.hanti.nodup
  rw [hx] at hnd
  have hn : b.x₁ ∉ x₂ :: (r ++ b.qY) := (List.nodup_cons.mp hnd).1
  have htail : X \ {b.x₁} = {v | v ∈ x₂ :: r} := by
    ext v
    rw [Set.mem_sdiff, Set.mem_singleton_iff, ← b.hXverts, hx]
    simp only [Set.mem_ofPred_eq, List.mem_cons]
    constructor
    · rintro ⟨hv | hv, hne⟩
      · exact (hne hv).elim
      · exact hv
    · intro hv
      refine ⟨Or.inr hv, ?_⟩
      intro he
      subst v
      apply hn
      exact List.mem_append_left b.qY (List.mem_cons.mpr hv)
  rw [firstMissSet, htail, hx]
  simp only [List.cons_append, List.drop_succ_cons, List.drop_zero,
    List.length_cons, Nat.add_sub_cancel]
  have he : x₂ :: (r ++ b.qY) = (x₂ :: r) ++ b.qY := rfl
  rw [he, List.take_append]
  simp only [List.length_cons, Nat.add_sub_cancel_left]
  rw [List.take_of_length_le (l := x₂ :: r) (by simp only [List.length_cons]; omega)]
  ext v
  simp [or_assoc]

/-- Both `W` and `W ∪ Y` are anticonnected. -/
theorem anticonnectedSet_firstMissSet [Finite V] {G : SimpleGraph V} {X Y : Set V} {p₁ : V}
    (b : AntipathBlocks G X Y) (t : FirstMissContext p₁ b) :
    AnticonnectedSet G (firstMissSet b t) ∧ AnticonnectedSet G (firstMissSet b t ∪ Y) := by
  classical
  have := Fintype.ofFinite V
  have hchain := isChain_of_isPathList b.hanti.isAntipathList
  have hunion : firstMissSet b t ∪ Y = (X \ {b.x₁}) ∪ Y := by
    ext v
    constructor
    · rintro ((hv | hv) | hv)
      · exact Or.inl hv
      · exact Or.inr ((b.hYverts v).mp (List.take_subset _ _ hv))
      · exact Or.inr hv
    · rintro (hv | hv)
      · exact Or.inl (Or.inl hv)
      · exact Or.inr hv
  constructor
  · rw [W_set]
    exact connectedSet_setOf_mem_of_isChain
      ((hchain.drop 1).take _)
  · rw [hunion, tail_set]
    exact connectedSet_setOf_mem_of_isChain (hchain.drop 1)

end PaperLib.PerfectGraph
