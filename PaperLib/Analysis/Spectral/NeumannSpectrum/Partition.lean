/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Geometry
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Product

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Domain Partitions, Buser's Neumann Lower Bound, and Product Monotonicity

This module develops measure-theoretic open partitions of Euclidean domains, the zero-mean
Poincaré–Rayleigh variational characterization of the first nontrivial Neumann eigenvalue
`μ_1(Ω)` (without assuming connectedness of `Ω`), Buser's domain-partition lower bound for higher
Neumann eigenvalues, and factorwise monotonicity of Neumann eigenvalues on Euclidean product
domains under standard Lean axioms:

* **Measure-theoretic open partitions** (`Spectral.IsMeasurePartition`): a finite family
  `Ω_0, …, Ω_{m - 1}` (`1 ≤ m`) of nonempty open subsets of `Ω ⊆ ℝ^n` whose pairwise intersections
  and uncovered remainder `Ω \ ⋃_i Ω_i` have Lebesgue measure zero. Because nonempty open sets in
  `ℝ^n` have strictly positive Lebesgue measure, the pieces are automatically pairwise disjoint
  (`Spectral.IsMeasurePartition.pairwiseDisjoint`), and Bochner set integrals decompose additively
  (`Spectral.IsMeasurePartition.setIntegral_eq_sum`,
  `Spectral.IsMeasurePartition.sum_setIntegral_le`).
* **Zero-mean variational inequality for `μ_1(Ω)`**
  (`Spectral.neumannEigenvalue_one_eq_zero_of_not_isPreconnected`,
  `Spectral.neumannEigenvalue_one_mul_norm_value_sq_le_of_integral_eq_zero`): on any nonempty
  finite-volume open set `Ω ⊆ ℝ^n` (`1 ≤ n`) with compact embedding `W^{1,2}(Ω) ↪ L²(Ω)`, every
  `u ∈ W^{1,2}(Ω)` with `∫_Ω u = 0` satisfies `μ_1(Ω) ‖u‖_{L²(Ω)}² ≤ ‖∇u‖_{L²(Ω)}²` (handling
  both preconnected `Ω` via Poincaré–Wirtinger constancy of `ker ∇` and disconnected `Ω` where
  `μ_1(Ω) = 0`).
* **Buser's partition lower bound** (`Spectral.buser_finsetInf_le_neumannEigenvalue`,
  `Spectral.buser_exists_le_neumannEigenvalue`): for any `IsMeasurePartition Ω Ωi` into `m` pieces
  with compact embeddings `W^{1,2}(Ω_i) ↪ L²(Ω_i)` and any `k ≥ m`,
  `min_{0 ≤ i < m} μ_1(Ω_i) ≤ μ_k(Ω)`.
* **Product-domain eigenvalue monotonicity** (`Spectral.neumannEigenvalue_prodOpen_le_left`,
  `Spectral.neumannEigenvalue_prodOpen_le_right`): when the complementary factor has finite volume,
  `μ_k(Ω₁ × Ω₂) ≤ μ_k(Ω₁)` and `μ_k(Ω₁ × Ω₂) ≤ μ_k(Ω₂)` for every `k ∈ ℕ`.

## Main declarations

* `Spectral.IsMeasurePartition`, `Spectral.isMeasurePartition_def`,
  `Spectral.isMeasurePartition_iff`, `Spectral.IsMeasurePartition.pairwiseDisjoint`,
  `Spectral.IsMeasurePartition.setIntegral_eq_sum`,
  `Spectral.IsMeasurePartition.sum_setIntegral_le`
* `Spectral.neumannEigenvalue_one_eq_zero_of_not_isPreconnected`
* `Spectral.neumannEigenvalue_one_mul_norm_value_sq_le_of_integral_eq_zero`
* `Spectral.buser_finsetInf_le_neumannEigenvalue`, `Spectral.buser_exists_le_neumannEigenvalue`
* `Spectral.neumannEigenvalue_prodOpen_le_left`, `Spectral.neumannEigenvalue_prodOpen_le_right`

## References

* P. Buser, *Geometry and spectra of compact Riemann surfaces*, Progress in Mathematics, vol. 106,
  Birkhäuser Boston, 1992, Theorem 8.2.1.
* Kei Funano, *A note on the distribution of Neumann eigenvalues of the Laplacian on a Euclidean
  convex domain*, arXiv:2603.16135 (2026) (source licensed under CC BY 4.0).
-/

open scoped Topology InnerProductSpace NNReal ENNReal
open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE

namespace Spectral

public section

/-! ### Section 1: Measure-Theoretic Open Partitions -/

section MeasurePartition

/-- A finite family `Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))` is a **measure-theoretic open
partition** of `Ω` if `1 ≤ m`, every piece `Ωi i` is nonempty and contained in `Ω`, pairwise
intersections have Lebesgue measure zero, and `Ω \ ⋃ i, Ωi i` has Lebesgue measure zero. -/
@[expose]
def IsMeasurePartition {n m : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Ωi : Fin m → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  1 ≤ m ∧
  (∀ i, (Ωi i : Set (EuclideanSpace ℝ (Fin n))).Nonempty) ∧
  (∀ i, Ωi i ≤ Ω) ∧
  (∀ i j, i ≠ j →
    MeasureTheory.volume
      ((Ωi i : Set (EuclideanSpace ℝ (Fin n))) ∩ (Ωi j : Set (EuclideanSpace ℝ (Fin n)))) = 0) ∧
  MeasureTheory.volume
    ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      ⋃ i, (Ωi i : Set (EuclideanSpace ℝ (Fin n)))) = 0

theorem isMeasurePartition_def {n m : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Ωi : Fin m → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    IsMeasurePartition Ω Ωi =
      (1 ≤ m ∧
        (∀ i, (Ωi i : Set (EuclideanSpace ℝ (Fin n))).Nonempty) ∧
        (∀ i, Ωi i ≤ Ω) ∧
        (∀ i j, i ≠ j →
          MeasureTheory.volume
            ((Ωi i : Set (EuclideanSpace ℝ (Fin n))) ∩
              (Ωi j : Set (EuclideanSpace ℝ (Fin n)))) = 0) ∧
        MeasureTheory.volume
          ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
            ⋃ i, (Ωi i : Set (EuclideanSpace ℝ (Fin n)))) = 0) :=
  rfl

@[simp, grind =]
theorem isMeasurePartition_iff {n m : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Ωi : Fin m → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    IsMeasurePartition Ω Ωi ↔
      1 ≤ m ∧
        (∀ i, (Ωi i : Set (EuclideanSpace ℝ (Fin n))).Nonempty) ∧
        (∀ i, Ωi i ≤ Ω) ∧
        (∀ i j, i ≠ j →
          MeasureTheory.volume
            ((Ωi i : Set (EuclideanSpace ℝ (Fin n))) ∩
              (Ωi j : Set (EuclideanSpace ℝ (Fin n)))) = 0) ∧
        MeasureTheory.volume
          ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
            ⋃ i, (Ωi i : Set (EuclideanSpace ℝ (Fin n)))) = 0 :=
  Iff.rfl

/-- Distinct pieces of an `IsMeasurePartition` are genuinely disjoint as sets, since any nonempty
open intersection in `ℝ^n` would have strictly positive Lebesgue measure. -/
theorem IsMeasurePartition.pairwiseDisjoint {n m : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {Ωi : Fin m → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hP : IsMeasurePartition Ω Ωi) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (Ωi i : Set (EuclideanSpace ℝ (Fin n)))
      (Ωi j : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne_emp
  have hne : ((Ωi i : Set (EuclideanSpace ℝ (Fin n))) ∩
      (Ωi j : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
    Set.ne_empty_iff_nonempty.mp hne_emp
  have hpos : 0 < volume ((Ωi i : Set (EuclideanSpace ℝ (Fin n))) ∩
      (Ωi j : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((Ωi i).isOpen.inter (Ωi j).isOpen).measure_pos volume hne
  exact hpos.ne' (hP.2.2.2.1 i j hij)

/-- **Additivity of Bochner set integrals over a measure-theoretic open partition**: for every
Bochner-integrable function `f` on `Ω`, `∫_Ω f = ∑ i, ∫_{Ω_i} f`. -/
theorem IsMeasurePartition.setIntegral_eq_sum {n m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {Ωi : Fin m → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hP : IsMeasurePartition Ω Ωi) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin n))) MeasureTheory.volume) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x =
      ∑ i : Fin m, ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), f x := by
  have hae_cov : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ ⋃ i : Fin m, (Ωi i : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [ae_iff, Measure.restrict_apply' (s := (Ω : Set (EuclideanSpace ℝ (Fin n))))
      Ω.isOpen.measurableSet]
    have hset : {x | ¬ x ∈ ⋃ i : Fin m, (Ωi i : Set (EuclideanSpace ℝ (Fin n)))} ∩
          (Ω : Set (EuclideanSpace ℝ (Fin n))) =
        (Ω : Set (EuclideanSpace ℝ (Fin n))) \
          ⋃ i : Fin m, (Ωi i : Set (EuclideanSpace ℝ (Fin n))) := by
      ext x; simp [and_comm]
    rw [hset]
    exact hP.2.2.2.2
  have hae_sum : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      f x = ∑ i : Fin m, (Ωi i : Set (EuclideanSpace ℝ (Fin n))).indicator f x := by
    filter_upwards [hae_cov] with x hx
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx
    rw [Finset.sum_eq_single i₀]
    · exact (Set.indicator_of_mem hi₀ f).symm
    · intro j _ hji₀
      have hnot : x ∉ (Ωi j : Set (EuclideanSpace ℝ (Fin n))) :=
        Set.disjoint_left.mp (hP.pairwiseDisjoint hji₀.symm) hi₀
      exact Set.indicator_of_notMem hnot f
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot
  have hint_ind (i : Fin m) :
      Integrable ((Ωi i : Set (EuclideanSpace ℝ (Fin n))).indicator f)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hf.indicator (Ωi i).isOpen.measurableSet
  calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x
      = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ∑ i : Fin m, (Ωi i : Set (EuclideanSpace ℝ (Fin n))).indicator f x :=
        integral_congr_ae hae_sum
    _ = ∑ i : Fin m, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (Ωi i : Set (EuclideanSpace ℝ (Fin n))).indicator f x :=
        integral_finsetSum Finset.univ fun i _ ↦ hint_ind i
    _ = ∑ i : Fin m, ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), f x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_indicator (Ωi i).isOpen.measurableSet,
          Measure.restrict_restrict (Ωi i).isOpen.measurableSet,
          Set.inter_eq_self_of_subset_left (SetLike.coe_subset_coe.mpr (hP.2.2.1 i))]

/-- **Subadditivity / inequality form of set integrals over a measure-theoretic open partition**:
for any integrable real-valued function `f` on `Ω`, `∑ i, ∫_{Ω_i} f ≤ ∫_Ω f`. -/
theorem IsMeasurePartition.sum_setIntegral_le {n m : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {Ωi : Fin m → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hP : IsMeasurePartition Ω Ωi) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin n))) MeasureTheory.volume) :
    ∑ i : Fin m, ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), f x ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x :=
  (hP.setIntegral_eq_sum hf).symm.le

end MeasurePartition

/-! ### Section 2: Zero-Mean Variational Characterization of `μ_1(Ω)` -/

section ZeroMeanVariational

private theorem lp_two_norm_sq_eq_integral {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact real_inner_self_eq_norm_sq (f x)

/-- Construct an element of `W^{1,2}(Ω)` with zero weak gradient from a clopen subset `S ⊆ Ω` on a
finite-volume open set `Ω ⊆ ℝ^n`. -/
private noncomputable def clopenIndicatorW1p {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (S S' : Set (EuclideanSpace ℝ (Fin n)))
    (hS : IsOpen S) (hS' : IsOpen S')
    (hunion : (Ω : Set (EuclideanSpace ℝ (Fin n))) = S ∪ S')
    (hdisj : Disjoint S S') :
    W1p volume Ω 2 :=
  let f : EuclideanSpace ℝ (Fin n) → ℝ := S.indicator (fun _ ↦ 1)
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have hf2 : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    MemLp.of_bound
      ((measurable_const.indicator hS.measurableSet).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ S
        · simp [f, Set.indicator_of_mem hx]
        · simp [f, Set.indicator_of_notMem hx])
  W1p.mk (hf2.toLp f) 0 (by
    have hderiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
      intro x hxΩ
      rw [hunion] at hxΩ
      rcases hxΩ with hxS | hxS'
      · have hev : f =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
          filter_upwards [hS.mem_nhds hxS] with y hy
          exact Set.indicator_of_mem hy _
        exact (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hev
      · have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hS'.mem_nhds hxS'] with y hy
          exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hy) _
        exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
    have hfd_zero : Set.EqOn (fderiv ℝ f) 0 (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      fun x hx ↦ (hderiv x hx).fderiv
    have hloc : LocallyIntegrableOn (fderiv ℝ f)
        (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
      have h0 : LocallyIntegrableOn (0 : EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
        continuousOn_const.locallyIntegrableOn Ω.isOpen.measurableSet
      exact h0.congr ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr
        (Filter.Eventually.of_forall hfd_zero.symm))
    have hw := hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := Ω) hloc
      (fun x hx ↦ (hderiv x hx).differentiableAt)
    have hw0 : HasWeakFDerivOn volume Ω f (fun _ ↦ innerSL ℝ (0 : EuclideanSpace ℝ (Fin n))) := by
      refine hw.congr_ae_deriv ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr
        (Filter.Eventually.of_forall fun x hx ↦ ?_))
      rw [hfd_zero hx, map_zero]
      rfl
    have h1 := hw0.congr_ae hf2.coeFn_toLp.symm
    refine h1.congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    rw [hx, Pi.zero_apply])

private theorem value_clopenIndicatorW1p_ae {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (S S' : Set (EuclideanSpace ℝ (Fin n)))
    (hS : IsOpen S) (hS' : IsOpen S')
    (hunion : (Ω : Set (EuclideanSpace ℝ (Fin n))) = S ∪ S')
    (hdisj : Disjoint S S') :
    W1p.value (clopenIndicatorW1p Ω hfin S S' hS hS' hunion hdisj) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] S.indicator (fun _ ↦ (1 : ℝ)) := by
  dsimp only [clopenIndicatorW1p]
  rw [W1p.value_mk]
  exact MemLp.coeFn_toLp _

private theorem gradient_clopenIndicatorW1p {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (S S' : Set (EuclideanSpace ℝ (Fin n)))
    (hS : IsOpen S) (hS' : IsOpen S')
    (hunion : (Ω : Set (EuclideanSpace ℝ (Fin n))) = S ∪ S')
    (hdisj : Disjoint S S') :
    W1p.gradient (clopenIndicatorW1p Ω hfin S S' hS hS' hunion hdisj) = 0 := by
  dsimp only [clopenIndicatorW1p]
  exact W1p.gradient_mk ..

/-- **Vanishing of `μ_1(Ω)` on disconnected domains**: if `Ω ⊆ ℝ^n` is a finite-volume open set
that is not preconnected, then `μ_1(Ω) = 0`. -/
theorem neumannEigenvalue_one_eq_zero_of_not_isPreconnected {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : MeasureTheory.volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (hnc : ¬ IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    TauCeti.PDE.neumannEigenvalue Ω 1 = 0 := by
  change ¬ ∀ (U V : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → IsOpen V →
    (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ U ∪ V →
    ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ U).Nonempty →
    ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ V).Nonempty →
    ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ (U ∩ V)).Nonempty at hnc
  push Not at hnc
  obtain ⟨U, V, hU, hV, hcov, hneU, hneV, hdisjUV⟩ := hnc
  set S₁ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ U
  set S₂ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ V
  have hS₁_open : IsOpen S₁ := Ω.isOpen.inter hU
  have hS₂_open : IsOpen S₂ := Ω.isOpen.inter hV
  have hunion : (Ω : Set (EuclideanSpace ℝ (Fin n))) = S₁ ∪ S₂ := by
    ext x
    simp only [S₁, S₂, Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun hx ↦ (hcov hx).imp (fun hu ↦ ⟨hx, hu⟩) (fun hv ↦ ⟨hx, hv⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact Set.eq_empty_iff_forall_notMem.mp hdisjUV x ⟨hx1.1, hx1.2, hx2.2⟩
  let e₁ : W1p volume Ω 2 := clopenIndicatorW1p Ω hfin S₁ S₂ hS₁_open hS₂_open hunion hdisj
  let e₂ : W1p volume Ω 2 :=
    clopenIndicatorW1p Ω hfin S₂ S₁ hS₂_open hS₁_open (hunion.trans (Set.union_comm _ _))
      hdisj.symm
  have hli : LinearIndependent ℝ ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hval0 : c 0 • W1p.value e₁ + c 1 • W1p.value e₂ = 0 := by
      have h := congr_arg (W1p.value (mu := volume) (Omega := Ω) (p := 2)) hc
      simpa only [map_add, map_smul, map_zero] using h
    have hae0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        c 0 * S₁.indicator (fun _ ↦ (1 : ℝ)) x + c 1 * S₂.indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
      have hsum_ae : (c 0 • W1p.value e₁ + c 1 • W1p.value e₂ :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ c 0 * W1p.value e₁ x + c 1 * W1p.value e₂ x := by
        filter_upwards [Lp.coeFn_add (c 0 • W1p.value e₁) (c 1 • W1p.value e₂),
          Lp.coeFn_smul (c 0) (W1p.value e₁), Lp.coeFn_smul (c 1) (W1p.value e₂)]
          with x hadd hsm0 hsm1
        rw [hadd, Pi.add_apply, hsm0, hsm1, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
      have hz_ae : (c 0 • W1p.value e₁ + c 1 • W1p.value e₂ :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
        rw [hval0]
        exact Lp.coeFn_zero _ _ _
      filter_upwards [hsum_ae.symm.trans hz_ae,
        value_clopenIndicatorW1p_ae Ω hfin S₁ S₂ hS₁_open hS₂_open hunion hdisj,
        value_clopenIndicatorW1p_ae Ω hfin S₂ S₁ hS₂_open hS₁_open
          (hunion.trans (Set.union_comm _ _)) hdisj.symm] with x hx0 hv1 hv2
      dsimp only [e₁, e₂] at hx0
      rw [← hv1, ← hv2, hx0, Pi.zero_apply]
    rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hae0
    intro i
    fin_cases i
    · by_contra hc0
      have hsub : S₁ ⊆ {x | ¬ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
          c 0 * S₁.indicator (fun _ ↦ (1 : ℝ)) x +
            c 1 * S₂.indicator (fun _ ↦ (1 : ℝ)) x = 0)} := by
        intro x hx1 hok
        have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hx1.1
        have hx2 : x ∉ S₂ := Set.disjoint_left.mp hdisj hx1
        have h := hok hxΩ
        rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2,
          mul_one, mul_zero, add_zero] at h
        exact hc0 h
      have hpos : 0 < volume S₁ := hS₁_open.measure_pos volume hneU
      exact absurd (measure_mono_null hsub (ae_iff.mp hae0)) hpos.ne'
    · by_contra hc1
      have hsub : S₂ ⊆ {x | ¬ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
          c 0 * S₁.indicator (fun _ ↦ (1 : ℝ)) x +
            c 1 * S₂.indicator (fun _ ↦ (1 : ℝ)) x = 0)} := by
        intro x hx2 hok
        have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hx2.1
        have hx1 : x ∉ S₁ := Set.disjoint_right.mp hdisj hx2
        have h := hok hxΩ
        rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2,
          mul_zero, mul_one, zero_add] at h
        exact hc1 h
      have hpos : 0 < volume S₂ := hS₂_open.measure_pos volume hneV
      exact absurd (measure_mono_null hsub (ae_iff.mp hae0)) hpos.ne'
  let W : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ (Set.range ![e₁, e₂])
  have : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range ![e₁, e₂])
  have hdim : Module.finrank ℝ W = 1 + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hle0 : neumannEigenvalue Ω 1 ≤ 0 := by
    refine neumannEigenvalue_le_of_finrank hdim fun u hu _ ↦ ?_
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hg0 : W1p.gradient (c 0 • e₁ + c 1 • e₂) = 0 := by
      rw [map_add, map_smul, map_smul, gradient_clopenIndicatorW1p, gradient_clopenIndicatorW1p,
        smul_zero, smul_zero, add_zero]
    rw [hg0, norm_zero, zero_pow two_ne_zero, zero_mul]
  exact le_antisymm hle0 (neumannEigenvalue_nonneg Ω 1)

/-- **Zero-mean Poincaré–Rayleigh inequality for `μ_1(Ω)`**: for `1 ≤ n`, any nonempty finite-volume
open set `Ω ⊆ ℝ^n` with compact Sobolev embedding `W^{1,2}(Ω) ↪ L²(Ω)`, and any `u ∈ W^{1,2}(Ω)`
satisfying `∫_Ω u = 0`, one has `μ_1(Ω) ‖u‖_{L²(Ω)}² ≤ ‖∇u‖_{L²(Ω)}²`. -/
theorem neumannEigenvalue_one_mul_norm_value_sq_le_of_integral_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : MeasureTheory.volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (hK : IsCompactOperator
      (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Ω) (p := 2)))
    (u : TauCeti.W1p MeasureTheory.volume Ω 2)
    (hmean : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value u x = 0) :
    TauCeti.PDE.neumannEigenvalue Ω 1 * ‖TauCeti.W1p.value u‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  by_cases hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · obtain ⟨basis, μ, eigvec, _, hmono_μ, _, hval, heig_μ, hμ⟩ :=
      exists_neumann_hilbertBasis hn hne hK
    have hμ0 : μ 0 = 0 := by
      rw [hμ 0, neumannEigenvalue_zero_eq_zero hne hfin]
    have hgrad0 : W1p.gradient (eigvec 0) = 0 := by
      have hself := heig_μ 0 (eigvec 0)
      rw [neumannDirichletBilin_self, hμ0, zero_mul] at hself
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hself)
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad0
    have hortho0 : ⟪basis 0, W1p.value u⟫_ℝ = 0 := by
      rw [← hval 0, L2.inner_def]
      have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.value (eigvec 0) x, W1p.value u x⟫_ℝ =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), c * W1p.value u x := by
        refine integral_congr_ae ?_
        filter_upwards [hc] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hcongr, integral_const_mul, hmean, mul_zero]
    rw [← hμ 1]
    exact mul_norm_value_sq_le_norm_gradient_sq_of_ortho hmono_μ hval heig_μ 1 u fun j hj ↦ by
      have hj0 : j = 0 := by omega
      rwa [hj0]
  · rw [neumannEigenvalue_one_eq_zero_of_not_isPreconnected hfin hconn, zero_mul]
    positivity

end ZeroMeanVariational

/-! ### Section 3: Buser's Domain-Partition Lower Bound -/

section BuserPartition

/-- **Buser's partition lower bound (`Finset.inf'` form)**: if `Ω ⊆ ℝ^n` (`1 ≤ n`) is a nonempty
finite-volume open set with compact embedding `W^{1,2}(Ω) ↪ L²(Ω)`, partitioned up to measure zero
by `m` open pieces `Ω_0, …, Ω_{m - 1}` each having compact embedding `W^{1,2}(Ω_i) ↪ L²(Ω_i)`,
then for every `k ≥ m`, `min_{0 ≤ i < m} μ_1(Ω_i) ≤ μ_k(Ω)`. -/
theorem buser_finsetInf_le_neumannEigenvalue {n m k : ℕ} (hn : 1 ≤ n) (hmk : m ≤ k)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : MeasureTheory.volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (hK : IsCompactOperator
      (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Ω) (p := 2)))
    {Ωi : Fin m → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hpart : IsMeasurePartition Ω Ωi)
    (hKi : ∀ i, IsCompactOperator
      (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Ωi i) (p := 2))) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpart.1⟩⟩)
      (fun i ↦ TauCeti.PDE.neumannEigenvalue (Ωi i) 1) ≤
    TauCeti.PDE.neumannEigenvalue Ω k := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  obtain ⟨basis, μ, eigvec, _, _, _, hval, heig_μ, hμ⟩ :=
    exists_neumann_hilbertBasis hn hne hK
  have hmono : Monotone (neumannEigenvalue Ω) := monotone_neumannEigenvalue hn hne hK
  let M : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.pi fun i : Fin m ↦
      ∑ j : Fin (m + 1),
        (∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), W1p.value (eigvec j.val) x) •
          LinearMap.proj j
  have hlt_dim : Module.finrank ℝ (Fin m → ℝ) < Module.finrank ℝ (Fin (m + 1) → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]
    omega
  have hker_ne : LinearMap.ker M ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt_dim
  obtain ⟨c, hc_ker, hc_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne
  have hMc : M c = 0 := LinearMap.mem_ker.mp hc_ker
  let u : W1p volume Ω 2 := ∑ j : Fin (m + 1), c j • eigvec j.val
  have hvu : W1p.value u = ∑ j : Fin (m + 1), c j • basis j.val := by
    dsimp only [u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hval j.val]
  have hortho_sum : ∀ j₁ : Fin (m + 1),
      ∑ j₂ : Fin (m + 1), ⟪basis j₁.val, c j₂ • basis j₂.val⟫_ℝ = c j₁ := by
    intro j₁
    rw [Finset.sum_eq_single j₁]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, basis.orthonormal.1 j₁.val, one_pow,
        mul_one]
    · intro j₂ _ hj₂
      have hval_ne : j₂.val ≠ j₁.val := fun heq ↦ hj₂ (Fin.ext heq)
      rw [inner_smul_right, basis.orthonormal.2 hval_ne.symm, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ j₁) hnot
  have hnorm_u : ‖W1p.value u‖ ^ 2 = ∑ j : Fin (m + 1), c j ^ 2 := by
    rw [hvu, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_sum, hortho_sum j, RCLike.conj_to_real, sq]
  have hnorm_pos : 0 < ‖W1p.value u‖ ^ 2 := by
    rw [hnorm_u]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (c j))
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  have hgrad_u : ‖W1p.gradient u‖ ^ 2 ≤ neumannEigenvalue Ω k * ‖W1p.value u‖ ^ 2 := by
    have hbilin_u : ∀ v : W1p volume Ω 2,
        neumannDirichletBilin Ω u v =
          ∑ j : Fin (m + 1), c j * neumannDirichletBilin Ω (eigvec j.val) v := by
      intro v
      dsimp only [u]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hgrad_eq : ‖W1p.gradient u‖ ^ 2 =
        ∑ j : Fin (m + 1), neumannEigenvalue Ω j.val * c j ^ 2 := by
      rw [← neumannDirichletBilin_self Ω u, hbilin_u u]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heig_μ j.val u, hμ j.val, neumannL2Bilin_apply, hval j.val, hvu, inner_sum, hortho_sum j]
      ring
    rw [hgrad_eq, hnorm_u, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hmono (by omega : j.val ≤ k)) (sq_nonneg (c j))
  set μ_min : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpart.1⟩⟩)
    (fun i ↦ neumannEigenvalue (Ωi i) 1)
  have hvu_sum_ae : (W1p.value u :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ∑ j : Fin (m + 1), c j * W1p.value (eigvec j.val) x := by
    have hvu_eig : W1p.value u = ∑ j : Fin (m + 1), c j • W1p.value (eigvec j.val) := by
      rw [hvu]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hval j.val]
    have hlp_sum : ∀ (s : Finset (Fin (m + 1))),
        ((∑ j ∈ s, c j • W1p.value (eigvec j.val) :
            Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ ∑ j ∈ s, c j * W1p.value (eigvec j.val) x := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℝ 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
        rw [hx, Pi.zero_apply, Finset.sum_empty]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • W1p.value (eigvec a.val))
            (∑ j ∈ s, c j • W1p.value (eigvec j.val)),
          Lp.coeFn_smul (c a) (W1p.value (eigvec a.val)), ih] with x hadd hsm hsum
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_insert ha]
    rw [hvu_eig]
    exact hlp_sum Finset.univ
  have hpiece : ∀ i : Fin m,
      μ_min * ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.value u x‖ ^ 2 ≤
        ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient u x‖ ^ 2 := by
    intro i
    have hsub_i : (Ωi i : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin n))) := SetLike.coe_subset_coe.mpr (hpart.2.2.1 i)
    have hfin_i : volume (Ωi i : Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
      (measure_mono hsub_i).trans_lt hfin
    let u_i : W1p volume (Ωi i) 2 := W1p.restrictL (hpart.2.2.1 i) u
    have hmean_i : ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), W1p.value u_i x = 0 := by
      have hae_i : W1p.value u_i =ᵐ[volume.restrict (Ωi i : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ ∑ j : Fin (m + 1), c j * W1p.value (eigvec j.val) x :=
        (W1p.value_restrictL_ae (hpart.2.2.1 i) u).trans
          (ae_mono (Measure.restrict_mono hsub_i le_rfl) hvu_sum_ae)
      have hint_j : ∀ j : Fin (m + 1),
          Integrable (fun x ↦ c j * W1p.value (eigvec j.val) x)
            (volume.restrict (Ωi i : Set (EuclideanSpace ℝ (Fin n)))) := fun j ↦
        (((Lp.memLp (W1p.value (eigvec j.val))).integrable one_le_two).mono_measure
          (Measure.restrict_mono hsub_i le_rfl)).const_mul (c j)
      rw [integral_congr_ae hae_i, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
      have hMc_i : M c i = 0 := congr_fun hMc i
      dsimp only [M] at hMc_i
      simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul] at hMc_i
      calc ∑ j : Fin (m + 1), ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))),
              c j * W1p.value (eigvec j.val) x
          = ∑ j : Fin (m + 1),
              (∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), W1p.value
                  (eigvec j.val) x) * c j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [integral_const_mul, mul_comm]
        _ = 0 := hMc_i
    have hvar_i := neumannEigenvalue_one_mul_norm_value_sq_le_of_integral_eq_zero
      hn (hpart.2.1 i) hfin_i (hKi i) u_i hmean_i
    have hmin_le : μ_min ≤ neumannEigenvalue (Ωi i) 1 := Finset.inf'_le _ (Finset.mem_univ i)
    have hle_i : μ_min * ‖W1p.value u_i‖ ^ 2 ≤ ‖W1p.gradient u_i‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hmin_le (sq_nonneg _)).trans hvar_i
    rw [lp_two_norm_sq_eq_integral, lp_two_norm_sq_eq_integral] at hle_i
    have hv_eq : ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.value u_i x‖ ^ 2 =
        ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.value u x‖ ^ 2 :=
      integral_congr_ae ((W1p.value_restrictL_ae (hpart.2.2.1 i) u).mono fun _ hx ↦ by
        dsimp only [u_i]; rw [hx])
    have hg_eq : ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient u_i x‖ ^ 2 =
        ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient u x‖ ^ 2 :=
      integral_congr_ae ((W1p.gradient_restrictL_ae (hpart.2.2.1 i) u).mono fun _ hx ↦ by
        dsimp only [u_i]; rw [hx])
    rwa [hv_eq, hg_eq] at hle_i
  have hsum_val : ∑ i : Fin m,
      ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.value u x‖ ^ 2 =
      ‖W1p.value u‖ ^ 2 := by
    rw [← hpart.setIntegral_eq_sum (Lp.memLp (W1p.value u)).norm.integrable_sq,
      ← lp_two_norm_sq_eq_integral]
  have hsum_grad : ∑ i : Fin m,
      ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient u x‖ ^ 2 =
      ‖W1p.gradient u‖ ^ 2 := by
    rw [← hpart.setIntegral_eq_sum (Lp.memLp (W1p.gradient u)).norm.integrable_sq,
      ← lp_two_norm_sq_eq_integral]
  have htot : μ_min * ‖W1p.value u‖ ^ 2 ≤ neumannEigenvalue Ω k * ‖W1p.value u‖ ^ 2 := by
    calc μ_min * ‖W1p.value u‖ ^ 2
        = ∑ i : Fin m, μ_min *
            ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.value u x‖ ^ 2 := by
          rw [← Finset.mul_sum, hsum_val]
      _ ≤ ∑ i : Fin m,
            ∫ x in (Ωi i : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient u x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hpiece i
      _ = ‖W1p.gradient u‖ ^ 2 := hsum_grad
      _ ≤ neumannEigenvalue Ω k * ‖W1p.value u‖ ^ 2 := hgrad_u
  exact le_of_mul_le_mul_right htot hnorm_pos

/-- **Buser's partition lower bound (existential form)**: under the hypotheses of
`buser_finsetInf_le_neumannEigenvalue`, there exists a piece `Ω_i` with `μ_1(Ω_i) ≤ μ_k(Ω)`. -/
theorem buser_exists_le_neumannEigenvalue {n m k : ℕ} (hn : 1 ≤ n) (hmk : m ≤ k)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : MeasureTheory.volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (hK : IsCompactOperator
      (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Ω) (p := 2)))
    {Ωi : Fin m → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hpart : IsMeasurePartition Ω Ωi)
    (hKi : ∀ i, IsCompactOperator
      (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Ωi i) (p := 2))) :
    ∃ i : Fin m,
      TauCeti.PDE.neumannEigenvalue (Ωi i) 1 ≤ TauCeti.PDE.neumannEigenvalue Ω k := by
  have hinf := buser_finsetInf_le_neumannEigenvalue hn hmk hne hfin hK hpart hKi
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpart.1⟩⟩)
    (fun i ↦ neumannEigenvalue (Ωi i) 1)
  exact ⟨i, hi ▸ hinf⟩

end BuserPartition

/-! ### Section 4: Product-Domain Eigenvalue Monotonicity -/

section ProductMonotonicity

/-- **Left-factor Neumann eigenvalue monotonicity on product domains**: if `Ω₂ ⊆ ℝ^{n₂}` has
finite volume, then `μ_k(Ω₁ × Ω₂) ≤ μ_k(Ω₁)` for every `k ∈ ℕ`. -/
theorem neumannEigenvalue_prodOpen_le_left {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {Ω₁ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n₁))}
    {Ω₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n₂))}
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))).Nonempty)
    (hne₂ : (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))).Nonempty)
    (hfin₂ : MeasureTheory.volume (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))) < ⊤)
    (hK₁ : IsCompactOperator
      (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Ω₁) (p := 2)))
    (hK₂ : IsCompactOperator
      (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Ω₂) (p := 2)))
    (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue (TauCeti.PDE.prodOpen Ω₁ Ω₂) k ≤
      TauCeti.PDE.neumannEigenvalue Ω₁ k := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set lam : ℝ := neumannEigenvalue Ω₁ k + ε
  have hlam_pos : 0 < lam := add_pos_of_nonneg_of_pos (neumannEigenvalue_nonneg Ω₁ k) hε
  have hμ₂0 : neumannEigenvalue Ω₂ 0 = 0 := neumannEigenvalue_zero_eq_zero hne₂ hfin₂
  have h0_mem : 0 ∈ (finite_setOf_neumannEigenvalue_lt hn₂ hne₂ hK₂ lam).toFinset := by
    rw [Set.Finite.mem_toFinset]
    change neumannEigenvalue Ω₂ 0 < lam
    rwa [hμ₂0]
  have hcount_le : neumannCounting Ω₁ lam ≤ neumannCounting (prodOpen Ω₁ Ω₂) lam := by
    rw [neumannCounting_prodOpen_eq_sum hn₁ hn₂ hne₁ hne₂ hK₁ hK₂ lam]
    have hsingle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le
      (neumannCounting Ω₁ (lam - neumannEigenvalue Ω₂ j))) h0_mem
    rwa [hμ₂0, sub_zero] at hsingle
  have hk_lt : neumannEigenvalue Ω₁ k < lam := lt_add_of_pos_right _ hε
  have hk_count : k + 1 ≤ neumannCounting (prodOpen Ω₁ Ω₂) lam :=
    ((neumannEigenvalue_lt_iff hn₁ hne₁ hK₁ k lam).mp hk_lt).trans hcount_le
  exact ((neumannEigenvalue_lt_iff (by omega : 1 ≤ n₁ + n₂) (nonempty_prodOpen hne₁ hne₂)
    (isCompactOperator_valueL_prodOpen hn₁ hn₂ hne₁ hne₂ hK₁ hK₂) k lam).mpr hk_count).le

/-- **Right-factor Neumann eigenvalue monotonicity on product domains**: if `Ω₁ ⊆ ℝ^{n₁}` has
finite volume, then `μ_k(Ω₁ × Ω₂) ≤ μ_k(Ω₂)` for every `k ∈ ℕ`. -/
theorem neumannEigenvalue_prodOpen_le_right {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {Ω₁ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n₁))}
    {Ω₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n₂))}
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))).Nonempty)
    (hne₂ : (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))).Nonempty)
    (hfin₁ : MeasureTheory.volume (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))) < ⊤)
    (hK₁ : IsCompactOperator
      (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Ω₁) (p := 2)))
    (hK₂ : IsCompactOperator
      (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Ω₂) (p := 2)))
    (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue (TauCeti.PDE.prodOpen Ω₁ Ω₂) k ≤
      TauCeti.PDE.neumannEigenvalue Ω₂ k := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set lam : ℝ := neumannEigenvalue Ω₂ k + ε
  have hμ₁0 : neumannEigenvalue Ω₁ 0 = 0 := neumannEigenvalue_zero_eq_zero hne₁ hfin₁
  have hfin_prod :
      ({p : ℕ × ℕ | neumannEigenvalue Ω₁ p.1 + neumannEigenvalue Ω₂ p.2 < lam}).Finite := by
    refine ((finite_setOf_neumannEigenvalue_lt hn₁ hne₁ hK₁ lam).prod
      (finite_setOf_neumannEigenvalue_lt hn₂ hne₂ hK₂ lam)).subset fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_prod] at hp ⊢
    exact ⟨by linarith [neumannEigenvalue_nonneg Ω₂ p.2],
      by linarith [neumannEigenvalue_nonneg Ω₁ p.1]⟩
  have hinj : Function.Injective (fun j : ℕ ↦ ((0 : ℕ), j)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsub : (fun j : ℕ ↦ ((0 : ℕ), j)) '' {j : ℕ | neumannEigenvalue Ω₂ j < lam} ⊆
      {p : ℕ × ℕ | neumannEigenvalue Ω₁ p.1 + neumannEigenvalue Ω₂ p.2 < lam} := by
    rintro _ ⟨j, hj, rfl⟩
    change neumannEigenvalue Ω₁ 0 + neumannEigenvalue Ω₂ j < lam
    rw [hμ₁0, zero_add]
    exact hj
  have hcount_le : neumannCounting Ω₂ lam ≤ neumannCounting (prodOpen Ω₁ Ω₂) lam := by
    rw [neumannCounting_eq_ncard hn₂ hne₂ hK₂ lam,
      neumannCounting_prodOpen hn₁ hn₂ hne₁ hne₂ hK₁ hK₂ lam,
      ← Set.ncard_image_of_injective _ hinj]
    exact Set.ncard_le_ncard hsub hfin_prod
  have hk_lt : neumannEigenvalue Ω₂ k < lam := lt_add_of_pos_right _ hε
  have hk_count : k + 1 ≤ neumannCounting (prodOpen Ω₁ Ω₂) lam :=
    ((neumannEigenvalue_lt_iff hn₂ hne₂ hK₂ k lam).mp hk_lt).trans hcount_le
  exact ((neumannEigenvalue_lt_iff (by omega : 1 ≤ n₁ + n₂) (nonempty_prodOpen hne₁ hne₂)
    (isCompactOperator_valueL_prodOpen hn₁ hn₂ hne₁ hne₂ hK₁ hK₂) k lam).mpr hk_count).le

end ProductMonotonicity

end

end Spectral
