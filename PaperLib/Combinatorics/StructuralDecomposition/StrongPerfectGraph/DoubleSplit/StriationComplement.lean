/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# Striations under complementation

A striation `L` of `G` consists of strips `S₁, …, S_m` of `G` and antistrips `T₁, …, T_n`, which are
strips of the complement. Many arguments about striations say that the same holds by taking
complements. This file supplies that transfer. Exchanging the strips and antistrips turns a
striation of `G` into a striation of the complement, and keeps maximality. A set `X` resolves `L`
exactly when the rest of `V(L)` is local for the exchanged striation in the complement.

## Main definitions

* `MaximalStriationHypotheses`: the hypotheses on `G` and a maximal striation

## Main results

* `IsStriation.compl`: striations
* `MaximalStriationHypotheses.compl`: the hypotheses in the complement
* `IsStriation.resolves_iff_local_compl`: resolving and local sets

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V ι κ : Type*} {G : SimpleGraph V} {S : ι → StripTriple V} {T : κ → StripTriple V}

/-- The vertex set of a striation does not depend on the order of the two families. -/
theorem striationVertices_swap (S : ι → StripTriple V) (T : κ → StripTriple V) :
    striationVertices T S = striationVertices S T :=
  Set.union_comm _ _

/-! ### Parallel and co-parallel exchange under complementation -/

/-- If the strip `S` is parallel to the antistrip `T` in `G`, and their vertex sets are disjoint,
then `T` is co-parallel to `S` in the complement. -/
private theorem ParallelStripAntistrip.compl {S T : StripTriple V}
    (h : ParallelStripAntistrip G S T) (hd : Disjoint S.vertices T.vertices) :
    CoParallel Gᶜ T S where
  complete_left := SimpleGraph.isCompleteBetween_compl_iff.mpr ⟨hd.symm.mono T.left_subset
    (Set.union_subset S.right_subset S.middle_subset), h.anticomplete_left⟩
  complete_right := SimpleGraph.isCompleteBetween_compl_iff.mpr ⟨hd.symm.mono T.right_subset
    (Set.union_subset S.left_subset S.middle_subset), h.anticomplete_right⟩
  anticomplete_left := anticomplete_compl_of_complete h.complete_right
  anticomplete_right := anticomplete_compl_of_complete h.complete_left

/-- For triples `S` and `T` with disjoint vertex sets, `T` is parallel to `S` in `Gᶜ` exactly when
`S` is co-parallel to `T` in `G`. -/
private theorem parallel_compl {S T : StripTriple V} (hd : Disjoint S.vertices T.vertices) :
    ParallelStripAntistrip Gᶜ T S ↔ CoParallel G S T := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h := ParallelStripAntistrip.compl h hd.symm
    rwa [compl_compl] at h
  · exact coParallel_reverse_left.mp
      (ParallelStripAntistrip.compl (T := T.reverse) h (T.vertices_reverse ▸ hd))

/-- For triples `S` and `T` with disjoint vertex sets, `T` is co-parallel to `S` in `Gᶜ` exactly
when `S` is parallel to `T` in `G`. -/
private theorem coParallel_compl {S T : StripTriple V} (hd : Disjoint S.vertices T.vertices) :
    CoParallel Gᶜ T S ↔ ParallelStripAntistrip G S T := by
  rw [← parallel_compl hd.symm, compl_compl]

/-! ### Twists -/

/-- The condition for a twist, read as a statement about a table with two rows and two columns,
stays the same when rows and columns are exchanged. -/
private theorem twist_prop_iff {p11 c11 p12 c12 p21 c21 p22 c22 : Prop} :
    (((c11 ∧ c12 ∨ p11 ∧ p12) ∧ (c21 ∧ p22 ∨ p21 ∧ c22)) ∨
      ((c21 ∧ c22 ∨ p21 ∧ p22) ∧ (c11 ∧ p12 ∨ p11 ∧ c12))) ↔
    (((p11 ∧ p21 ∨ c11 ∧ c21) ∧ (p12 ∧ c22 ∨ c12 ∧ p22)) ∨
      ((p12 ∧ p22 ∨ c12 ∧ c22) ∧ (p11 ∧ c21 ∨ c11 ∧ p21))) := by
  tauto

/-- If each of `S₁, S₂` is disjoint from each of `T₁, T₂`, then `(S₁, S₂, T₁, T₂)` is a twist in `G`
exactly when `(T₁, T₂, S₁, S₂)` is a twist in the complement. -/
theorem isTwist_compl {S₁ S₂ T₁ T₂ : StripTriple V}
    (hd11 : Disjoint S₁.vertices T₁.vertices)
    (hd12 : Disjoint S₁.vertices T₂.vertices)
    (hd21 : Disjoint S₂.vertices T₁.vertices)
    (hd22 : Disjoint S₂.vertices T₂.vertices) :
    IsTwist Gᶜ T₁ T₂ S₁ S₂ ↔ IsTwist G S₁ S₂ T₁ T₂ := by
  simp only [IsTwist, AgreeOn, DisagreeOn]
  rw [parallel_compl hd11, parallel_compl hd12, parallel_compl hd21, parallel_compl hd22,
    coParallel_compl hd11, coParallel_compl hd12, coParallel_compl hd21, coParallel_compl hd22]
  exact twist_prop_iff

/-! ### Striations -/

/-- Exchanging the strips and antistrips of a striation of `G` gives a striation of the complement
of `G`. -/
theorem IsStriation.compl (h : IsStriation G S T) : IsStriation Gᶜ T S where
  nontrivial_strips := h.nontrivial_antistrips
  nontrivial_antistrips := h.nontrivial_strips
  isStrip := h.isAntistrip
  isAntistrip i := by
    rw [IsAntistrip, compl_compl]
    exact h.isStrip i
  disjoint_strips := h.disjoint_antistrips
  disjoint_strip_antistrip j i := (h.disjoint_strip_antistrip i j).symm
  odd_of_isSRung := h.odd_of_isSRung_compl
  odd_of_isSRung_compl i p := by
    rw [compl_compl]
    exact h.odd_of_isSRung i
  anticomplete_strips hj := anticomplete_compl_of_complete (h.complete_antistrips hj)
  complete_antistrips hi :=
    SimpleGraph.isCompleteBetween_compl_iff.mpr ⟨h.disjoint_strips hi, h.anticomplete_strips hi⟩
  parallel_or_coParallel j i :=
    have hd := h.disjoint_strip_antistrip i j
    (h.parallel_or_coParallel i j).symm.imp (parallel_compl hd).mpr (coParallel_compl hd).mpr
  exists_isTwist_of_strips {j j'} hj :=
    have hd := h.disjoint_strip_antistrip
    have ⟨i, i', hi, ht⟩ := h.exists_isTwist_of_antistrips hj
    ⟨i, i', hi, (isTwist_compl (hd i j) (hd i j') (hd i' j) (hd i' j')).mpr ht⟩
  exists_isTwist_of_antistrips {i i'} hi :=
    have hd := h.disjoint_strip_antistrip
    have ⟨j, j', hj, ht⟩ := h.exists_isTwist_of_strips hi
    ⟨j, j', hj, (isTwist_compl (hd i j) (hd i j') (hd i' j) (hd i' j')).mpr ht⟩

/-- If some striation of the complement has vertex set `W`, then so has some striation of `G`. -/
private theorem hasStriationOn_of_compl {W : Set V} (h : HasStriationOn Gᶜ W) :
    HasStriationOn G W := by
  obtain ⟨m, n, S, T, h, rfl⟩ := h
  have h := h.compl
  rw [compl_compl] at h
  exact ⟨n, m, T, S, h, striationVertices_swap S T⟩

/-- If `(S, T)` is a maximal striation of `G`, then `(T, S)` is a maximal striation of the
complement. -/
private theorem maximalStriation_compl (h : MaximalStriation G S T) : MaximalStriation Gᶜ T S where
  toIsStriation := h.toIsStriation.compl
  not_ssubset hW hlt := h.not_ssubset (hasStriationOn_of_compl hW)
    (striationVertices_swap S T ▸ hlt)

/-! ### The hypotheses on a graph with a maximal striation -/

/-- The hypotheses on `G` and a striation `(S, T)`. The graph `G` is Berge, no `K₄`-enlargement
appears in `G` or its complement, neither `G` nor its complement has an overshadowed appearance of
`K₄`, and `(S, T)` is a maximal striation. -/
structure MaximalStriationHypotheses (G : SimpleGraph V) (S : ι → StripTriple V)
    (T : κ → StripTriple V) : Prop extends MaximalStriation G S T where
  /-- The graph is Berge. -/
  isBerge : IsBerge G
  /-- No `K₄`-enlargement appears in the graph or its complement. -/
  not_enlargementAppears : ¬ EnlargementAppearsInEither G (⊤ : SimpleGraph (Fin 4))
  /-- The graph has no overshadowed appearance of `K₄`. -/
  not_hasOvershadowedAppearance : ¬ HasOvershadowedAppearance G (⊤ : SimpleGraph (Fin 4))
  /-- The complement has no overshadowed appearance of `K₄`. -/
  not_hasOvershadowedAppearance_compl : ¬ HasOvershadowedAppearance Gᶜ (⊤ : SimpleGraph (Fin 4))

/-- The hypotheses still hold when `G` is replaced by its complement and the strips and antistrips
are exchanged. -/
theorem MaximalStriationHypotheses.compl (h : MaximalStriationHypotheses G S T) :
    MaximalStriationHypotheses Gᶜ T S where
  toMaximalStriation := maximalStriation_compl h.toMaximalStriation
  isBerge := h.isBerge.compl
  not_enlargementAppears h' :=
    h.not_enlargementAppears (enlargementAppearsInEither_compl.mp h')
  not_hasOvershadowedAppearance := h.not_hasOvershadowedAppearance_compl
  not_hasOvershadowedAppearance_compl := by
    rw [compl_compl]
    exact h.not_hasOvershadowedAppearance

/-! ### Sets that resolve and local sets -/

/-- The set `X` resolves the striation `L` of `G` exactly when `V(L) \ X` is local for the exchanged
striation in the complement. -/
theorem IsStriation.resolves_iff_local_compl (hL : IsStriation G S T) {X : Set V} :
    ResolvesStriation G S T X ↔ LocalForStriation Gᶜ T S (striationVertices S T \ X) := by
  have hmeet : ∀ j, ((striationVertices S T \ X) ∩ (T j).vertices).Nonempty ↔
      ¬ (T j).vertices ⊆ X := fun j => (exists_congr fun v =>
    ⟨fun hv => ⟨hv.2, hv.1.2⟩, fun hv =>
      ⟨⟨antistrip_subset_striationVertices S T j hv.1, hv.2⟩, hv.1⟩⟩).trans Set.not_subset.symm
  refine ⟨fun h => ⟨fun hj hj' => ?_, fun i p hp => ?_, ?_⟩, fun h => ⟨fun hj hj' => ?_,
    fun i p hp => ?_, fun hu hw huw => ?_⟩⟩
  · exact h.eq_of_not_subset ((hmeet _).mp hj) ((hmeet _).mp hj')
  · rw [compl_compl] at hp
    exact (h.exists_mem i hp).imp fun v hv => ⟨hv.1, fun hv' => hv'.2 hv.2⟩
  · rintro w ⟨⟨-, hwX⟩, hwT⟩ u ⟨⟨-, huX⟩, huS⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwT
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp huS
    exact ⟨((hL.disjoint_strip_antistrip i j).ne_of_mem hi hj).symm, fun hwu =>
      (h.mem_or_mem huS hwT hwu.symm).elim huX hwX⟩
  · exact h.eq_of_nonempty ((hmeet _).mpr hj) ((hmeet _).mpr hj')
  · obtain ⟨v, hvp, hv⟩ := h.exists_notMem i (by rwa [compl_compl])
    exact ⟨v, hvp, by_contra fun hvX => hv ⟨hp.mem_striationVertices_left hvp, hvX⟩⟩
  · by_contra! hX
    exact (h.isCompleteBetween ⟨⟨Or.inr hw, hX.2⟩, hw⟩ ⟨⟨Or.inl hu, hX.1⟩, hu⟩).2 huw.symm

/-- For `X ⊆ V(L)`, the set `X` is local for the striation `L` of `G` exactly when `V(L) \ X`
resolves the exchanged striation in the complement. -/
theorem IsStriation.local_iff_resolves_compl (hL : IsStriation G S T) {X : Set V}
    (hX : X ⊆ striationVertices S T) :
    LocalForStriation G S T X ↔ ResolvesStriation Gᶜ T S (striationVertices S T \ X) := by
  rw [hL.compl.resolves_iff_local_compl, compl_compl, striationVertices_swap S T,
    Set.sdiff_sdiff_cancel_left hX]

/-! ### Neighbours in the complement -/

/-- For a vertex `v` off `L`, the neighbours of `v` in `L` in the complement are the vertices of `L`
that are not neighbours of `v` in `G`. -/
theorem compl_neighborSet_inter {v : V} {L : Set V} (hv : v ∉ L) :
    Gᶜ.neighborSet v ∩ L = L \ (G.neighborSet v ∩ L) := by
  rw [SimpleGraph.neighborSet_compl]
  grind

end PaperLib.PerfectGraph
