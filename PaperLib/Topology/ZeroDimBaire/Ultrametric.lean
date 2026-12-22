module

public import PaperLib.Topology.ZeroDimBaire.EllisPartition
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import PaperLib.Topology.Instances.SequenceMetric
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Ultranormality and Disjoint Clopen Refinements for Ultrametric Spaces

This module proves the classical theorem of de Groot (1956) and Ellis (1970) that every
pseudo-ultrametric space `(X, d)` (`[PseudoMetricSpace X] [IsUltrametricDist X]`), without any
separability or countability hypothesis, is ultranormal (`UltranormalSpace X`): any two disjoint
closed subsets can be separated by a clopen subset. Combining this with Stone's paracompactness
theorem for pseudometrizable spaces and Ellis's clopen refinement theorem yields precise and
nonempty-block pairwise-disjoint clopen refinements of arbitrary open coverings of
pseudo-ultrametric spaces. We also deduce ultranormality of countable products `ℕ → A` of
discrete spaces (including Cantor space `ℕ → Bool` and the non-separable product `ℕ → ℝ` with
discrete `ℝ`), and note that the Euclidean metric on `ℝ` is not an ultrametric.

## Main declarations

- `UltranormalSpace.of_isUltrametricDist`: every `[PseudoMetricSpace X] [IsUltrametricDist X]`
  is an `UltranormalSpace`.
- `UltranormalSpace.of_pseudoMetricSpace_isUltrametricDist`,
  `UltranormalSpace.of_metricSpace_isUltrametricDist`: ultranormality for topological spaces
  admitting a compatible pseudo-ultrametric or ultrametric.
- `UltranormalSpace.exists_precise_pairwiseDisjoint_isClopen_refinement_of_isUltrametricDist`,
  `UltranormalSpace.exists_pairwiseDisjoint_isClopen_refinement_of_isUltrametricDist`:
  pairwise-disjoint clopen refinements of open coverings in pseudo-ultrametric spaces.
- `UltranormalSpace.ultranormalSpace_pi_nat_of_discrete`: ultranormality of countable products
  `ℕ → A` of discrete spaces, together with examples `ultranormalSpace_pi_nat_bool`,
  `ultranormalSpace_pi_nat_real`, and `not_isUltrametricDist_real`.

## References

* Yoshito Ishiki, *Spaces of metrics are Baire*, arXiv:2402.04565 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Function Set TopologicalSpace Topology

universe u

namespace UltranormalSpace

section UltrametricUltranormal

/-- Every pseudo-ultrametric space is ultranormal: disjoint closed subsets `A` and `B` are
separated by a clopen union of open balls around the points of `A`. -/
theorem of_isUltrametricDist (X : Type*) [PseudoMetricSpace X] [IsUltrametricDist X] :
    UltranormalSpace X where
  exists_isClopen_of_disjoint A B hA hB hAB := by
    have hball : ∀ x ∈ A, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Bᶜ := by
      intro x hx
      exact Metric.isOpen_iff.mp hB.isOpen_compl x (Set.disjoint_left.mp hAB hx)
    choose r hr_pos hr_sub using hball
    let V : Set X := ⋃ x : A, Metric.ball x.val (r x.val x.property)
    have hVo : IsOpen V := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hAV : A ⊆ V := fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
    have hVB : Disjoint V B := by
      refine Set.disjoint_left.mpr fun y hyV hyB ↦ ?_
      obtain ⟨x, hxV⟩ := mem_iUnion.mp hyV
      exact hr_sub x.val x.property hxV hyB
    have hVc : IsClosed V := by
      rw [← closure_subset_iff_isClosed]
      intro y hy
      by_cases hyA : y ∈ A
      · exact hAV hyA
      · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hA.isOpen_compl y hyA
        obtain ⟨z, hzV, hz_ball⟩ := Metric.mem_closure_iff.mp hy δ hδ_pos
        obtain ⟨x, hxV⟩ := mem_iUnion.mp hzV
        have hxz : dist z x.val < r x.val x.property := Metric.mem_ball.mp hxV
        have hyz : dist y z < δ := hz_ball
        have hyx_ge : δ ≤ dist y x.val := by
          by_contra! hlt
          exact hδ_sub (Metric.mem_ball.mpr (by simpa [dist_comm] using hlt)) x.property
        have htri : dist y x.val ≤ max (dist y z) (dist z x.val) :=
          IsUltrametricDist.dist_triangle_max y z x.val
        have hyx_le_zx : dist y x.val ≤ dist z x.val := by
          rcases le_max_iff.mp htri with h1 | h2
          · exact False.elim (not_lt_of_ge hyx_ge (h1.trans_lt hyz))
          · exact h2
        have hxy : dist y x.val < r x.val x.property := hyx_le_zx.trans_lt hxz
        exact mem_iUnion.mpr ⟨x, Metric.mem_ball.mpr hxy⟩
    exact ⟨V, ⟨hVc, hVo⟩, hAV, hVB⟩

/-- A topological space whose topology is induced by a pseudo-ultrametric is ultranormal. -/
theorem of_pseudoMetricSpace_isUltrametricDist {X : Type*} [t : TopologicalSpace X]
    (m : PseudoMetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = t)
    (hu : @IsUltrametricDist X m.toDist) :
    UltranormalSpace X := by
  rw [← hm]
  exact @of_isUltrametricDist X m hu

/-- A topological space whose topology is induced by an ultrametric is ultranormal. -/
theorem of_metricSpace_isUltrametricDist {X : Type*} [t : TopologicalSpace X]
    (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = t)
    (hu : @IsUltrametricDist X m.toDist) :
    UltranormalSpace X :=
  of_pseudoMetricSpace_isUltrametricDist m.toPseudoMetricSpace hm hu

/-- Every open covering `(U i)_{i ∈ ι}` of a pseudo-ultrametric space admits a precise
pairwise-disjoint clopen refinement `(D i)_{i ∈ ι}` indexed by the same type `ι`. -/
theorem exists_precise_pairwiseDisjoint_isClopen_refinement_of_isUltrametricDist
    {X : Type u} [PseudoMetricSpace X] [IsUltrametricDist X] {ι : Type*}
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hUc : (⋃ i, U i) = Set.univ) :
    ∃ D : ι → Set X,
      (∀ i, IsClopen (D i)) ∧
      Pairwise (Disjoint on D) ∧
      (⋃ i, D i) = Set.univ ∧
      (∀ i, D i ⊆ U i) := by
  have _ : UltranormalSpace X := of_isUltrametricDist X
  exact exists_precise_pairwiseDisjoint_isClopen_refinement U hUo hUc

/-- Every open covering `(U i)_{i ∈ ι}` of a pseudo-ultrametric space `X : Type u` admits a
pairwise-disjoint refinement `(O j)_{j ∈ J}` by nonempty clopen subsets with `Nonempty (J ↪ X)`. -/
theorem exists_pairwiseDisjoint_isClopen_refinement_of_isUltrametricDist
    {X : Type u} [PseudoMetricSpace X] [IsUltrametricDist X] {ι : Type*}
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hUc : (⋃ i, U i) = Set.univ) :
    ∃ (J : Type u) (O : J → Set X),
      Nonempty (J ↪ X) ∧
      (∀ j, IsClopen (O j)) ∧
      (∀ j, (O j).Nonempty) ∧
      Pairwise (Disjoint on O) ∧
      (⋃ j, O j) = Set.univ ∧
      (∀ j, ∃ i, O j ⊆ U i) := by
  have _ : UltranormalSpace X := of_isUltrametricDist X
  exact exists_pairwiseDisjoint_isClopen_refinement U hUo hUc

end UltrametricUltranormal

section Examples

/-- For any discrete topological space `A`, the countable product `ℕ → A` is ultranormal via the
first-difference ultrametric. -/
theorem ultranormalSpace_pi_nat_of_discrete (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    UltranormalSpace (ℕ → A) :=
  of_metricSpace_isUltrametricDist (PiNat.invFirstDiffMetricSpace A) rfl
    (PiNat.isUltrametricDist_invFirstDiffMetricSpace A)

/-- Cantor space `ℕ → Bool` is ultranormal. -/
theorem ultranormalSpace_pi_nat_bool : UltranormalSpace (ℕ → Bool) :=
  ultranormalSpace_pi_nat_of_discrete Bool

/-- The non-separable product `ℕ → ℝ` (with the discrete topology on `ℝ`) is ultranormal. -/
theorem ultranormalSpace_pi_nat_real :
    @UltranormalSpace (ℕ → ℝ) (@Pi.topologicalSpace ℕ (fun _ ↦ ℝ) (fun _ ↦ ⊥)) :=
  @ultranormalSpace_pi_nat_of_discrete ℝ ⊥ (@DiscreteTopology.mk ℝ ⊥ rfl)

/-- The Euclidean metric on `ℝ` is not an ultrametric. -/
theorem not_isUltrametricDist_real : ¬ IsUltrametricDist ℝ := fun _ ↦
  not_ultranormalSpace_real (of_isUltrametricDist ℝ)

end Examples

end UltranormalSpace
