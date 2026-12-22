/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Fourier.Laplacian.Symbol

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj

/-!
# Self-Adjoint Euclidean Laplacian, Pure Absolute Continuity, and High-Dimensional Schwartz Range

For any finite-dimensional real inner product space `E` equipped with its Borel Haar measure
`volume`, this module constructs the canonical unbounded self-adjoint Euclidean Laplacian
`MeasureTheory.euclideanLaplacian E` (`Δ`) and free Schrödinger Hamiltonian
`MeasureTheory.freeHamiltonian E` (`-Δ`) on `Lp ℂ 2 (volume : Measure E)` by conjugating the
maximal real multiplication operator `mulRealLp volume TauCeti.laplacianSymbol` (`ξ ↦ -4π²‖ξ‖²`)
via the unitary `L²` Fourier transform `MeasureTheory.Lp.fourierTransformₗᵢ E ℂ`.

We identify their operator domain with the Bessel-potential Sobolev space `H²(E)`
(`TemperedDistribution.MemSobolev 2 2`), show compatibility with the distributional and Schwartz
Laplacians (specializing on `ℝ` to `-f''`), compute their spectra `(-∞, 0]` and `[0, ∞)` and prove
pure absolute continuity when `[Nontrivial E]`, establish the high-dimensional Schwartz range
theorem `𝓢(E, ℂ) ⊆ rng Δ` for `5 ≤ Module.finrank ℝ E` with 1D sharpness on `ℝ`, and analyze
bounded-set spectral truncations `LinearPMap.spectralTruncate` (`A P^A(s)`) and their compression
`LinearPMap.spectralTruncateRestrict`, specializing to `(-Δ) P^{-Δ}([0, 1])` on `L²(ℝ)`.

## Main declarations

* **Range-restricted PVMs and bounded-set spectral truncations:**
  `TauCeti.ProjValMeasure.instIsClosedRangeProj`, `TauCeti.ProjValMeasure.restrictRange`,
  `LinearPMap.instIsClosedRangeRealSpectralPVMProj`,
  `LinearPMap.spectralTruncateSymbol`, `LinearPMap.spectralTruncate`,
  `LinearPMap.isSelfAdjoint_spectralTruncate`, `LinearPMap.proj_mem_domain_of_isBounded`,
  `LinearPMap.spectralTruncate_apply_eq_apply_proj`, `LinearPMap.spectralTruncateRestrict`,
  `LinearPMap.isSelfAdjoint_spectralTruncateRestrict`,
  `LinearPMap.realSpectralPVM_spectralTruncateRestrict`,
  `LinearPMap.absolutelyContinuousSubspace_spectralTruncateRestrict_eq_top`,
  `LinearPMap.not_finiteDimensional_range_proj_of_Ioo_subset_spectrum`.
* **Ambient `L²(E)` geometry, Euclidean Laplacian, and free Schrödinger Hamiltonian:**
  `MeasureTheory.realSpectralPVM_mulRealLp`, `MeasureTheory.mulRealLp_neg`,
  `MeasureTheory.separableSpace_lp_two_volume`, `MeasureTheory.nontrivial_lp_two_volume`,
  `MeasureTheory.not_finiteDimensional_lp_two_volume`, `MeasureTheory.euclideanLaplacian`,
  `MeasureTheory.freeHamiltonian`, `MeasureTheory.mem_euclideanLaplacian_domain_iff_memSobolev`,
  `MeasureTheory.mem_freeHamiltonian_domain_iff_memSobolev`,
  `MeasureTheory.toTemperedDistribution_euclideanLaplacian_apply`,
  `MeasureTheory.euclideanLaplacian_schwartz_toLp`, `MeasureTheory.freeHamiltonian_schwartz_toLp`,
  `MeasureTheory.freeHamiltonian_real_schwartz_toLp`,
  `MeasureTheory.coeFn_freeHamiltonian_real_schwartz_toLp`,
  `MeasureTheory.isSelfAdjoint_euclideanLaplacian`, `MeasureTheory.isSelfAdjoint_freeHamiltonian`,
  `MeasureTheory.re_inner_euclideanLaplacian_nonpos`,
  `MeasureTheory.re_inner_freeHamiltonian_nonneg`,
  `MeasureTheory.spectrum_euclideanLaplacian`, `MeasureTheory.spectrum_freeHamiltonian`.
* **Pure absolute continuity, high-dimensional Schwartz range, and 1D truncation:**
  `MeasureTheory.map_volume_laplacianSymbol_absolutelyContinuous`,
  `MeasureTheory.absolutelyContinuousSubspace_euclideanLaplacian_eq_top`,
  `MeasureTheory.absolutelyContinuousSubspace_freeHamiltonian_eq_top`,
  `MeasureTheory.purePointSubspace_euclideanLaplacian_eq_bot`,
  `MeasureTheory.purePointSubspace_freeHamiltonian_eq_bot`,
  `MeasureTheory.schwartz_toLp_mem_range_euclideanLaplacian`,
  `MeasureTheory.schwartz_toLp_mem_range_freeHamiltonian`,
  `MeasureTheory.not_mem_range_euclideanLaplacian_real_of_fourier_zero_ne_zero`,
  `MeasureTheory.exists_schwartz_not_mem_range_euclideanLaplacian_real`,
  `MeasureTheory.truncatedFreeHamiltonian1D`, `MeasureTheory.freeHamiltonian1DIccSubspace`,
  `MeasureTheory.compressedFreeHamiltonian1D`,
  `MeasureTheory.exists_ne_zero_truncatedFreeHamiltonian1D_eq_zero`,
  `MeasureTheory.not_finiteDimensional_freeHamiltonian1DIccSubspace`,
  `MeasureTheory.absolutelyContinuousSubspace_compressedFreeHamiltonian1D_eq_top`.

## References

* Moacir Aloisio, Silas L. Carvalho, César R. de Oliveira, Genilson Santana, *Slow dynamics for
  self-adjoint semigroups and unitary evolution groups*, arXiv:2105.07534 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology FourierTransform
open scoped InnerProductSpace ENNReal LinearPMap SchwartzMap Laplacian LineDeriv

/-! ### 1. Range-restricted projection-valued measures -/

namespace TauCeti.ProjValMeasure

section RestrictRange

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The range of every spectral projection `P.proj s hs` is a closed subspace of `H`. -/
scoped instance instIsClosedRangeProj (P : ProjValMeasure X H) (s : Set X) (hs : MeasurableSet s) :
    IsClosed ((P.proj s hs).range : Set H) := by
  rw [show ((P.proj s hs).range : Set H) = {ψ : H | P.proj s hs ψ = ψ} from
    Set.ext (P.mem_range_proj_iff hs)]
  exact isClosed_eq (P.proj s hs).continuous continuous_id

private lemma proj_mapsTo_range_proj (P : ProjValMeasure X H) {s B : Set X}
    (hs : MeasurableSet s) (hB : MeasurableSet B) :
    ∀ ψ ∈ (P.proj s hs).range, P.proj B hB ψ ∈ (P.proj s hs).range := by
  intro ψ hψ; rw [P.mem_range_proj_iff hs] at hψ ⊢
  calc P.proj s hs (P.proj B hB ψ) = (P.proj B hB * P.proj s hs) ψ := by
        rw [← P.proj_mul_comm s B hs hB]; rfl
    _ = P.proj B hB ψ := by change P.proj B hB (P.proj s hs ψ) = _; rw [hψ]

/-- Restriction of `P : ProjValMeasure X H` to the closed subspace `(P.proj s hs).range`. -/
def restrictRange (P : ProjValMeasure X H) (s : Set X) (hs : MeasurableSet s) :
    ProjValMeasure X ↥((P.proj s hs).range) where
  proj B hB := (P.proj B hB).restrict (P.proj_mapsTo_range_proj hs hB)
  diag ψ := P.diag (ψ : H)
  diag_finite ψ := P.diag_finite (ψ : H)
  inner_proj B hB ψ := by
    rw [Submodule.coe_inner, ContinuousLinearMap.coe_restrict_apply]
    exact P.inner_proj B hB (ψ : H)
  proj_univ := by ext ψ; simp [P.proj_univ]
  proj_inter B₁ B₂ hB₁ hB₂ := by
    ext ψ
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.coe_restrict_apply] using
      DFunLike.congr_fun (P.proj_inter B₁ B₂ hB₁ hB₂) (ψ : H)

theorem restrictRange_def (P : ProjValMeasure X H) (s : Set X) (hs : MeasurableSet s) :
    (P.restrictRange s hs).diag = fun ψ : ↥((P.proj s hs).range) ↦ P.diag (ψ : H) := (rfl)

@[simp, grind =]
theorem restrictRange_diag (P : ProjValMeasure X H) (s : Set X) (hs : MeasurableSet s)
    (ψ : ↥((P.proj s hs).range)) : (P.restrictRange s hs).diag ψ = P.diag (ψ : H) := (rfl)

@[simp, grind =]
theorem coe_restrictRange_proj_apply (P : ProjValMeasure X H) (s : Set X) (hs : MeasurableSet s)
    (B : Set X) (hB : MeasurableSet B) (ψ : ↥((P.proj s hs).range)) :
    ((P.restrictRange s hs).proj B hB ψ : H) = P.proj B hB (ψ : H) := (rfl)

/-- Integration against `P.restrictRange s hs` agrees in `H` with integration against `P`. -/
theorem coe_integral_restrictRange_apply (P : ProjValMeasure X H) (s : Set X)
    (hs : MeasurableSet s) (f : BoundedBorelFunction X) (ψ : ↥((P.proj s hs).range)) :
    ((P.restrictRange s hs).integral f ψ : H) = P.integral f (ψ : H) := by
  have hmaps (g : BoundedBorelFunction X) :
      ∀ φ ∈ (P.proj s hs).range, P.integral g φ ∈ (P.proj s hs).range := fun φ hφ ↦ by
    rw [P.mem_range_proj_iff hs] at hφ ⊢
    have hcomm := (P.forall_commute_integral_iff (P.proj s hs)).mpr
      (fun C hC ↦ P.proj_mul_comm s C hs hC) g
    calc P.proj s hs (P.integral g φ) = (P.integral g * P.proj s hs) φ := by
          rw [← hcomm.eq]; rfl
      _ = P.integral g φ := by change P.integral g (P.proj s hs φ) = _; rw [hφ]
  let Φ : BoundedBorelFunction X → ↥((P.proj s hs).range) →L[ℂ] ↥((P.proj s hs).range) :=
    fun g ↦ (P.integral g).restrict (hmaps g)
  have hcont : Continuous Φ := by
    let L : BoundedBorelFunction X →ₗ[ℂ]
        (↥((P.proj s hs).range) →L[ℂ] ↥((P.proj s hs).range)) :=
      { toFun := Φ
        map_add' := fun _ _ ↦ by ext u; simp [Φ]
        map_smul' := fun _ _ ↦ by ext u; simp [Φ] }
    refine (L.mkContinuous 1 fun g ↦ ?_).continuous
    rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun u ↦ ?_
    rw [← Submodule.norm_coe]
    exact ((P.integral g).le_opNorm (u : H)).trans (mul_le_mul_of_nonneg_right
      (P.norm_integral_le (norm_nonneg g) g.norm_coe_le_norm) (norm_nonneg (u : H)))
  have heq : ⇑(P.restrictRange s hs).integral = Φ := by
    refine ((P.restrictRange s hs).eq_integral_of_continuous hcont fun sf ↦ ?_).symm
    ext u
    change P.integral (BoundedBorelFunction.ofSimpleFunc sf) (u : H) =
      ((P.restrictRange s hs).integral (BoundedBorelFunction.ofSimpleFunc sf) u : H)
    rw [P.integral_ofSimpleFunc, (P.restrictRange s hs).integral_ofSimpleFunc,
      sum_apply, sum_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by
      simp only [_root_.smul_apply, SetLike.val_smul, coe_restrictRange_proj_apply]
  exact congrArg Subtype.val (DFunLike.congr_fun (congrFun heq f) ψ)

end RestrictRange

end TauCeti.ProjValMeasure

/-! ### 2. Bounded-set spectral truncation of unbounded self-adjoint operators -/

namespace LinearPMap

open TauCeti (BoundedBorelFunction ProjValMeasure)
open scoped TauCeti.ProjValMeasure

section SpectralTruncate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectral projection subspace `((A.realSpectralPVM hA).proj s hs).range` of a self-adjoint
operator `A` is closed in `H`. -/
instance instIsClosedRangeRealSpectralPVMProj (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (s : Set ℝ) (hs : MeasurableSet s) :
    _root_.IsClosed (((A.realSpectralPVM hA).proj s hs).range : Set H) :=
  (A.realSpectralPVM hA).instIsClosedRangeProj s hs

/-- Bounded Borel symbol `r ↦ s.indicator (fun t ↦ (t : ℂ)) r` on a bounded measurable `s ⊆ ℝ`. -/
def spectralTruncateSymbol (s : Set ℝ) (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s) :
    BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (s.indicator fun t : ℝ ↦ (t : ℂ))
    (Complex.continuous_ofReal.measurable.indicator hs)
    (by
      obtain ⟨C, hC0, hC⟩ := hbdd.exists_pos_norm_lt
      refine ⟨C, hC0.le, fun t ↦ ?_⟩
      by_cases ht : t ∈ s
      · rw [indicator_of_mem ht, Complex.norm_real]; exact (hC t ht).le
      · rw [indicator_of_notMem ht, norm_zero]; exact hC0.le)

theorem spectralTruncateSymbol_def (s : Set ℝ) (hs : MeasurableSet s)
    (hbdd : Bornology.IsBounded s) :
    (spectralTruncateSymbol s hs hbdd : ℝ → ℂ) = s.indicator fun t : ℝ ↦ (t : ℂ) :=
  funext fun _ ↦ BoundedBorelFunction.ofFunction_apply ..

@[simp, grind =]
theorem spectralTruncateSymbol_apply (s : Set ℝ) (hs : MeasurableSet s)
    (hbdd : Bornology.IsBounded s) (r : ℝ) :
    spectralTruncateSymbol s hs hbdd r = s.indicator (fun t : ℝ ↦ (t : ℂ)) r :=
  BoundedBorelFunction.ofFunction_apply ..

/-- **Bounded-set spectral truncation** `A P^A(s) = ∫_s λ dP^A(λ)` of an unbounded self-adjoint
operator `A : H →ₗ.[ℂ] H` over a bounded Borel set `s ⊆ ℝ`. -/
def spectralTruncate (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (s : Set ℝ) (hs : MeasurableSet s)
    (hbdd : Bornology.IsBounded s) : H →L[ℂ] H :=
  (A.realSpectralPVM hA).integral (spectralTruncateSymbol s hs hbdd)

theorem spectralTruncate_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (s : Set ℝ)
    (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s) :
    A.spectralTruncate hA s hs hbdd =
      (A.realSpectralPVM hA).integral (spectralTruncateSymbol s hs hbdd) := (rfl)

/-- Every bounded-set spectral truncation `A.spectralTruncate hA s hs hbdd` is self-adjoint. -/
theorem isSelfAdjoint_spectralTruncate {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {s : Set ℝ}
    (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s) :
    IsSelfAdjoint (A.spectralTruncate hA s hs hbdd) := by
  change star ((A.realSpectralPVM hA).integral (spectralTruncateSymbol s hs hbdd)) = _
  rw [← map_star]; congr 1; ext r; by_cases hr : r ∈ s <;> simp [hr]

/-- For any bounded measurable `s ⊆ ℝ`, `(A.realSpectralPVM hA).proj s hs` maps `H` into `dom A`. -/
theorem proj_mem_domain_of_isBounded {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {s : Set ℝ}
    (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s) (ψ : H) :
    (A.realSpectralPVM hA).proj s hs ψ ∈ A.domain := by
  rw [mem_domain_iff_integrable_sq_realSpectralPVM hA, (A.realSpectralPVM hA).diag_proj s hs ψ]
  obtain ⟨C, _, hC⟩ := hbdd.exists_pos_norm_lt
  refine Integrable.mono' (g := fun _ : ℝ ↦ C ^ 2) (integrable_const (C ^ 2))
    (continuous_pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with r hr
  rw [Real.norm_of_nonneg (sq_nonneg r)]
  simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg r) (hC r hr).le 2

/-- `A.spectralTruncate hA s hs hbdd` coincides pointwise with `ψ ↦ A (P^A(s) ψ)`. -/
theorem spectralTruncate_apply_eq_apply_proj {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {s : Set ℝ}
    (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s) (ψ : H) :
    A.spectralTruncate hA s hs hbdd ψ =
      A ⟨(A.realSpectralPVM hA).proj s hs ψ, proj_mem_domain_of_isBounded hA hs hbdd ψ⟩ := by
  refine ext_inner_left ℂ fun φ ↦ ?_
  rw [inner_apply_eq_integral_realSpectralPVM hA
      ⟨(A.realSpectralPVM hA).proj s hs ψ, proj_mem_domain_of_isBounded hA hs hbdd ψ⟩ φ]
  change _ = ∫ᵛ t : ℝ, (t : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
    (A.realSpectralPVM hA).polarizedComplexMeasure φ ((A.realSpectralPVM hA).proj s hs ψ)]
  rw [← (A.realSpectralPVM hA).integral_indicator hs,
    (A.realSpectralPVM hA).polarizedComplexMeasure_integral_right _ φ ψ,
    VectorMeasure.integral_withDensity_mul ((BoundedBorelFunction.indicator s hs 1).integrable _),
    show (fun t : ℝ ↦ (t : ℂ) * BoundedBorelFunction.indicator s hs 1 t) =
      ⇑(spectralTruncateSymbol s hs hbdd) from funext fun t ↦ by by_cases ht : t ∈ s <;> simp [ht],
    (A.realSpectralPVM hA).integral_polarizedComplexMeasure_eq_inner_integral, spectralTruncate_def]

/-- `A.spectralTruncate hA s hs hbdd` annihilates every vector in `ker (P^A(s))`. -/
theorem spectralTruncate_apply_of_proj_eq_zero {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {s : Set ℝ}
    (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s) {ψ : H}
    (hψ : (A.realSpectralPVM hA).proj s hs ψ = 0) : A.spectralTruncate hA s hs hbdd ψ = 0 := by
  rw [spectralTruncate_apply_eq_apply_proj hA hs hbdd ψ,
    show (⟨(A.realSpectralPVM hA).proj s hs ψ,
      proj_mem_domain_of_isBounded hA hs hbdd ψ⟩ : A.domain) = 0 from Subtype.ext hψ, map_zero]

/-- `A.spectralTruncate hA s hs hbdd` leaves `((A.realSpectralPVM hA).proj s hs).range`
invariant. -/
theorem spectralTruncate_mapsTo_range_proj {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {s : Set ℝ}
    (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s) :
    ∀ ψ ∈ ((A.realSpectralPVM hA).proj s hs).range,
      A.spectralTruncate hA s hs hbdd ψ ∈ ((A.realSpectralPVM hA).proj s hs).range := by
  intro ψ _; set P := A.realSpectralPVM hA
  rw [P.mem_range_proj_iff hs, spectralTruncate_def, ← P.integral_indicator hs,
    ← mul_apply_eq_comp, ← map_mul]
  congr 2; ext r; by_cases hr : r ∈ s <;> simp [hr]

/-- **Compressed spectral truncation**: the bounded operator obtained by restricting
`A.spectralTruncate hA s hs hbdd` to `((A.realSpectralPVM hA).proj s hs).range`. -/
def spectralTruncateRestrict (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (s : Set ℝ)
    (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s) :
    ↥(((A.realSpectralPVM hA).proj s hs).range) →L[ℂ]
      ↥(((A.realSpectralPVM hA).proj s hs).range) :=
  (A.spectralTruncate hA s hs hbdd).restrict (spectralTruncate_mapsTo_range_proj hA hs hbdd)

theorem spectralTruncateRestrict_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (s : Set ℝ)
    (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s) :
    A.spectralTruncateRestrict hA s hs hbdd =
      (A.spectralTruncate hA s hs hbdd).restrict
        (spectralTruncate_mapsTo_range_proj hA hs hbdd) := (rfl)

@[simp, grind =]
theorem coe_spectralTruncateRestrict_apply (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (s : Set ℝ)
    (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s)
    (ψ : ↥(((A.realSpectralPVM hA).proj s hs).range)) :
    (A.spectralTruncateRestrict hA s hs hbdd ψ : H) = A.spectralTruncate hA s hs hbdd (ψ : H) :=
  (rfl)

/-- The compressed spectral truncation `A.spectralTruncateRestrict hA s hs hbdd` is self-adjoint. -/
theorem isSelfAdjoint_spectralTruncateRestrict {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {s : Set ℝ}
    (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s) :
    IsSelfAdjoint (A.spectralTruncateRestrict hA s hs hbdd) := by
  have hadj : (A.spectralTruncate hA s hs hbdd).adjoint = A.spectralTruncate hA s hs hbdd :=
    (ContinuousLinearMap.star_eq_adjoint _).symm.trans (isSelfAdjoint_spectralTruncate hA hs hbdd)
  rw [ContinuousLinearMap.isSelfAdjoint_iff', spectralTruncateRestrict_def,
    ContinuousLinearMap.adjoint_restrict (spectralTruncate_mapsTo_range_proj hA hs hbdd)
      (fun x hx ↦ by rw [hadj]; exact spectralTruncate_mapsTo_range_proj hA hs hbdd x hx)]
  ext x; simp [hadj]

/-- **Spectral measure of the compressed truncation**: the real spectral PVM of
`A.spectralTruncateRestrict hA s hs hbdd` is `(A.realSpectralPVM hA).restrictRange s hs`. -/
theorem realSpectralPVM_spectralTruncateRestrict {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {s : Set ℝ} (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s) :
    (A.spectralTruncateRestrict hA s hs hbdd).realSpectralPVM
        (isSelfAdjoint_spectralTruncateRestrict hA hs hbdd) =
      (A.realSpectralPVM hA).restrictRange s hs := by
  set P := A.realSpectralPVM hA
  have hT := isSelfAdjoint_spectralTruncateRestrict hA hs hbdd
  have hz : (-Complex.I).im ≠ 0 := by simp
  let rSym := ProjValMeasure.resolventSymbol (-Complex.I) hz
  rw [← realSpectralPVM_toPMap_top hT]; symm
  refine eq_realSpectralPVM_of_integral_resolvent (isSelfAdjoint_toPMap_top hT) (hz := hz) ?_
  have hprod : ((-Complex.I) • (1 : BoundedBorelFunction ℝ) - spectralTruncateSymbol s hs hbdd) *
      rSym * BoundedBorelFunction.indicator s hs 1 =
      BoundedBorelFunction.indicator s hs 1 := by
    ext r
    have hne : -Complex.I - (r : ℂ) ≠ 0 := fun h0 ↦ hz (by simpa using congrArg Complex.im h0)
    by_cases hr : r ∈ s
    · simp only [_root_.mul_apply, _root_.sub_apply, _root_.smul_apply, _root_.one_apply,
        smul_eq_mul, mul_one, spectralTruncateSymbol_apply, indicator_of_mem hr, rSym,
        ProjValMeasure.resolventSymbol_apply, BoundedBorelFunction.indicator_apply]
      exact mul_inv_cancel₀ hne
    · simp [hr]
  symm; refine resolvent_eq_of_isResolventAt ⟨fun _ ↦ trivial, fun ψ ↦ ?_, fun ψ ↦ ?_⟩
  · apply Subtype.ext
    have hψs : P.integral (BoundedBorelFunction.indicator s hs 1) (ψ : H) = (ψ : H) := by
      rw [P.integral_indicator hs]; exact (P.mem_range_proj_iff hs (ψ : H)).mp ψ.property
    change (-Complex.I) • (((P.restrictRange s hs).integral rSym ψ : H)) -
      A.spectralTruncate hA s hs hbdd (((P.restrictRange s hs).integral rSym ψ : H)) = (ψ : H)
    rw [P.coe_integral_restrictRange_apply s hs rSym ψ, spectralTruncate_def]
    calc (-Complex.I) • P.integral rSym (ψ : H) -
            P.integral (spectralTruncateSymbol s hs hbdd) (P.integral rSym (ψ : H))
        = (P.integral ((-Complex.I) • 1 - spectralTruncateSymbol s hs hbdd) *
            P.integral rSym) (ψ : H) := by
            rw [_root_.map_sub P.integral, _root_.map_smul P.integral, map_one P.integral]
            simp [mul_apply_eq_comp]
      _ = P.integral (((-Complex.I) • 1 - spectralTruncateSymbol s hs hbdd) * rSym *
            BoundedBorelFunction.indicator s hs 1) (ψ : H) := by
            conv_rhs => rw [map_mul, mul_apply_eq_comp, hψs, map_mul]
      _ = (ψ : H) := by rw [hprod, hψs]
  · apply Subtype.ext
    have hψs : P.integral (BoundedBorelFunction.indicator s hs 1) (ψ.val : H) = (ψ.val : H) := by
      rw [P.integral_indicator hs]; exact (P.mem_range_proj_iff hs (ψ.val : H)).mp ψ.val.property
    change ((P.restrictRange s hs).integral rSym
        ((-Complex.I) • ψ.val - ⟨A.spectralTruncate hA s hs hbdd (ψ.val : H), _⟩) : H) = (ψ.val : H)
    rw [P.coe_integral_restrictRange_apply s hs rSym]
    change P.integral rSym ((-Complex.I) • (ψ.val : H) -
      A.spectralTruncate hA s hs hbdd (ψ.val : H)) = (ψ.val : H)
    rw [spectralTruncate_def]
    calc P.integral rSym ((-Complex.I) • (ψ.val : H) -
            P.integral (spectralTruncateSymbol s hs hbdd) (ψ.val : H))
        = (P.integral rSym *
            P.integral ((-Complex.I) • 1 - spectralTruncateSymbol s hs hbdd)) (ψ.val : H) := by
            rw [_root_.map_sub P.integral, _root_.map_smul P.integral, map_one P.integral]
            simp [mul_apply_eq_comp]
      _ = P.integral (((-Complex.I) • 1 - spectralTruncateSymbol s hs hbdd) * rSym *
            BoundedBorelFunction.indicator s hs 1) (ψ.val : H) := by
            conv_rhs =>
              rw [mul_comm (_ - _) rSym, map_mul, mul_apply_eq_comp, hψs, map_mul]
      _ = (ψ.val : H) := by rw [hprod, hψs]

/-- If `A` has purely absolutely continuous spectrum on `s`, then the compressed operator
`A.spectralTruncateRestrict hA s hs hbdd` has purely absolutely continuous spectrum. -/
theorem absolutelyContinuousSubspace_spectralTruncateRestrict_eq_top {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {s : Set ℝ} (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s)
    (hac : (A.realSpectralPVM hA).IsPurelyAbsolutelyContinuousOn s) :
    ((A.spectralTruncateRestrict hA s hs hbdd).realSpectralPVM
      (isSelfAdjoint_spectralTruncateRestrict hA hs hbdd)).absolutelyContinuousSubspace = ⊤ := by
  rw [realSpectralPVM_spectralTruncateRestrict hA hs hbdd, Submodule.eq_top_iff']
  intro ψ
  rw [ProjValMeasure.mem_absolutelyContinuousSubspace_iff, ProjValMeasure.restrictRange_diag]
  have hproj : (A.realSpectralPVM hA).proj s hs (ψ : H) = (ψ : H) :=
    ((A.realSpectralPVM hA).mem_range_proj_iff hs (ψ : H)).mp ψ.property
  have hdiag : (A.realSpectralPVM hA).diag (ψ : H) =
      ((A.realSpectralPVM hA).diag (ψ : H)).restrict s := by
    conv_lhs => rw [← hproj]
    exact (A.realSpectralPVM hA).diag_proj s hs (ψ : H)
  rw [hdiag]; exact (ProjValMeasure.isPurelyAbsolutelyContinuousOn_iff _ _).mp hac (ψ : H)

/-- If `s ⊆ ℝ` contains `(a, b)` (`a < b`) lying in the real spectrum of self-adjoint `A`, then
`((A.realSpectralPVM hA).proj s hs).range` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_range_proj_of_Ioo_subset_spectrum {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {s : Set ℝ} (hs : MeasurableSet s) {a b : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ s) (hspec : Set.Ioo a b ⊆ Complex.ofReal ⁻¹' A.spectrum) :
    ¬ FiniteDimensional ℂ ↥(((A.realSpectralPVM hA).proj s hs).range) := by
  set P := A.realSpectralPVM hA
  have hba : 0 < b - a := sub_pos.mpr hab
  let B : ℕ → Set ℝ := fun n ↦ Set.Ioo (a + (b - a) / (n + 2 : ℝ)) (a + (b - a) / (n + 1 : ℝ))
  have hB_meas (n : ℕ) : MeasurableSet (B n) := measurableSet_Ioo
  have hB_sub_Ioo (n : ℕ) : B n ⊆ Set.Ioo a b := fun r hr ↦ by
    have h1 : 0 < (b - a) / (n + 2 : ℝ) := by positivity
    have h2 : (b - a) / (n + 1 : ℝ) ≤ b - a :=
      div_le_self hba.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hB_ne (n : ℕ) : P.proj (B n) (hB_meas n) ≠ 0 := by
    have hlt : a + (b - a) / (n + 2 : ℝ) < a + (b - a) / (n + 1 : ℝ) := by gcongr; linarith
    obtain ⟨r, hr⟩ := Set.nonempty_Ioo.mpr hlt
    exact realSpectralPVM_proj_ne_zero_of_isOpen hA isOpen_Ioo ⟨r, hr, hspec (hB_sub_Ioo n hr)⟩
  have hchoose (n : ℕ) : ∃ v : H, P.proj (B n) (hB_meas n) v ≠ 0 := by
    by_contra hall; push Not at hall; exact hB_ne n (ContinuousLinearMap.ext hall)
  choose v hv using hchoose
  let w : ℕ → H := fun n ↦ (‖P.proj (B n) (hB_meas n) (v n)‖⁻¹ : ℂ) • P.proj (B n) (hB_meas n) (v n)
  have hw_mem (n : ℕ) : w n ∈ (P.proj s hs).range := by
    refine (P.proj s hs).range.smul_mem _ ?_
    rw [P.mem_range_proj_iff hs, ← mul_apply_eq_comp, P.proj_inter s (B n) hs (hB_meas n),
      P.proj_congr (Set.inter_eq_right.mpr ((hB_sub_Ioo n).trans hsub)) (hs.inter (hB_meas n))
        (hB_meas n)]
  let e : ℕ → ↥((P.proj s hs).range) := fun n ↦ ⟨w n, hw_mem n⟩
  have hlt_disj : ∀ {m n : ℕ}, m < n → Disjoint (B m) (B n) := fun {m n} hmn ↦ by
    rw [Set.disjoint_left]; intro r hrm hrn
    have hm2_nat : m + 2 ≤ n + 1 := by omega
    have hm2_le : (m + 2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hm2_nat
    have hdiv := div_le_div_of_nonneg_left hba.le (by positivity : (0 : ℝ) < m + 2) hm2_le
    linarith [hrm.1, hrn.2]
  have hdisj : ∀ ⦃m n : ℕ⦄, m ≠ n → Disjoint (B m) (B n) := fun m n hmn ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hlt_disj hlt
    · exact absurd rfl hmn
    · exact (hlt_disj hgt).symm
  have horth : Orthonormal ℂ e := ⟨fun n ↦ by
      rw [← Submodule.norm_coe]
      change ‖(‖P.proj (B n) (hB_meas n) (v n)‖ : ℂ)⁻¹ • P.proj (B n) (hB_meas n) (v n)‖ = 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv n))],
    fun {m n} hmn ↦ by
      change ⟪e m, e n⟫_ℂ = 0
      rw [Submodule.coe_inner]; change ⟪w m, w n⟫_ℂ = 0
      dsimp only [w]; rw [inner_smul_left, inner_smul_right]
      suffices h0 : ⟪P.proj (B m) (hB_meas m) (v m), P.proj (B n) (hB_meas n) (v n)⟫_ℂ = 0 by
        rw [h0, mul_zero, mul_zero]
      have hsa := P.isSelfAdjoint_proj (B m) (hB_meas m)
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hsa.star_eq, ← mul_apply_eq_comp, P.proj_inter (B m) (B n) (hB_meas m) (hB_meas n),
        P.proj_congr (hdisj hmn).inter_eq ((hB_meas m).inter (hB_meas n)) MeasurableSet.empty,
        P.proj_empty]; simp⟩
  intro hfd
  have : Finite ℕ := horth.linearIndependent.finite
  exact _root_.not_finite ℕ

end SpectralTruncate

end LinearPMap

/-! ### 3. `mulRealLp` spectral PVM bridge and ambient `L²(E)` properties -/

namespace MeasureTheory

section MulRealBridge

variable {X : Type*} [MeasurableSpace X]

private lemma realSpectralPVM_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →ₗ.[ℂ] H} (hAB : A = B) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) : A.realSpectralPVM hA = B.realSpectralPVM hB := by
  subst hAB; rfl

/-- `LinearPMap.realSpectralPVM` of `mulRealLp μ f` coincides with `mulRealLpPVM μ f hf`. -/
theorem realSpectralPVM_mulRealLp (μ : Measure X) (f : X → ℝ) (hf : Measurable f) :
    (mulRealLp μ f).realSpectralPVM (isSelfAdjoint_mulRealLp μ f hf.aemeasurable) =
      mulRealLpPVM μ f hf :=
  (LinearPMap.eq_realSpectralPVM_of_integral_resolvent
    (isSelfAdjoint_mulRealLp μ f hf.aemeasurable) (hz := by simp)
    (resolvent_mulRealLp_eq_integral_mulRealLpPVM μ f hf (by simp)).symm).symm

/-- Negating the symbol negates the maximal real multiplication operator `mulRealLp μ f`. -/
theorem mulRealLp_neg (μ : Measure X) (f : X → ℝ) : mulRealLp μ (-f) = - mulRealLp μ f := by
  have hdom : (mulRealLp μ (-f)).domain = (- mulRealLp μ f).domain := by
    ext g; rw [LinearPMap.neg_domain, mem_mulRealLp_domain_iff, mem_mulRealLp_domain_iff]
    rw [show (fun x ↦ ((-f) x : ℂ) * g x) = - fun x ↦ (f x : ℂ) * g x by ext x; simp, memLp_neg_iff]
  refine LinearPMap.ext hdom fun g hg1 hg2 ↦ ?_
  rw [LinearPMap.neg_apply]; refine Lp.ext ?_
  filter_upwards [coeFn_mulRealLp_apply μ (-f) ⟨g, hg1⟩, Lp.coeFn_neg (mulRealLp μ f ⟨g, hg2⟩),
    coeFn_mulRealLp_apply μ f ⟨g, hg2⟩] with x h1 h2 h3
  rw [h1, h2]; change ((-f) x : ℂ) * g x = -((mulRealLp μ f ⟨g, hg2⟩ : X → ℂ) x)
  rw [h3]; simp

end MulRealBridge

section EuclideanLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- For every finite-dimensional real inner product space `E`, `Lp ℂ 2 (volume : Measure E)` is a
separable Hilbert space. -/
theorem separableSpace_lp_two_volume :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 (volume : Measure E)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

variable (E) in
/-- `Lp ℂ 2 (volume : Measure E)` is nontrivial. -/
theorem nontrivial_lp_two_volume : Nontrivial (Lp ℂ 2 (volume : Measure E)) := by
  have hfin : (volume : Measure E) (Metric.ball (0 : E) 1) ≠ ∞ := ne_of_lt measure_ball_lt_top
  let u₀ : Lp ℂ 2 (volume : Measure E) :=
    indicatorConstLp 2 Metric.isOpen_ball.measurableSet hfin (1 : ℂ)
  refine ⟨⟨u₀, 0, fun h0 ↦ ?_⟩⟩
  have hpos : 0 < (volume : Measure E) (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hnorm : ‖u₀‖ = 0 := by rw [h0, norm_zero]
  rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul] at hnorm
  exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin) _).ne' hnorm

/-! ### 4. Unbounded Euclidean Laplacian and free Hamiltonian on `L²(E)` -/

variable (E) in
/-- The canonical unbounded self-adjoint **Euclidean Laplacian** `Δ` on
`Lp ℂ 2 (volume : Measure E)`, obtained by conjugating `mulRealLp volume TauCeti.laplacianSymbol`
(`ξ ↦ -4π²‖ξ‖²`) by `(Lp.fourierTransformₗᵢ E ℂ).symm`. -/
def euclideanLaplacian : Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (mulRealLp (volume : Measure E) TauCeti.laplacianSymbol).conj
    (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toLinearEquiv

variable (E) in
theorem euclideanLaplacian_def :
    euclideanLaplacian E =
      (mulRealLp (volume : Measure E) TauCeti.laplacianSymbol).conj
        (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toLinearEquiv := (rfl)

/-- `u` lies in `(euclideanLaplacian E).domain` iff `𝓕 u` lies in the domain of
`mulRealLp volume TauCeti.laplacianSymbol`. -/
theorem mem_euclideanLaplacian_domain_iff_mulRealLp_domain (u : Lp ℂ 2 (volume : Measure E)) :
    u ∈ (euclideanLaplacian E).domain ↔
      Lp.fourierTransformₗᵢ E ℂ u ∈
        (mulRealLp (volume : Measure E) TauCeti.laplacianSymbol).domain := by
  rw [euclideanLaplacian_def, LinearPMap.mem_conj_domain_iff]
  rfl

@[simp, grind =]
theorem mem_euclideanLaplacian_domain_iff_fourier (u : Lp ℂ 2 (volume : Measure E)) :
    u ∈ (euclideanLaplacian E).domain ↔
      Lp.fourierTransformₗᵢ E ℂ u ∈
        mulRealLpDomain (volume : Measure E) TauCeti.laplacianSymbol := by
  rw [mem_euclideanLaplacian_domain_iff_mulRealLp_domain, mulRealLp_domain_eq]

/-- Fourier intertwining law `𝓕 (Δ u) = mulRealLp volume laplacianSymbol (𝓕 u)`. -/
theorem fourierTransform_euclideanLaplacian_apply (u : (euclideanLaplacian E).domain) :
    Lp.fourierTransformₗᵢ E ℂ (euclideanLaplacian E u) =
      mulRealLp (volume : Measure E) TauCeti.laplacianSymbol
        ⟨Lp.fourierTransformₗᵢ E ℂ (u : Lp ℂ 2 (volume : Measure E)),
          (mem_euclideanLaplacian_domain_iff_mulRealLp_domain _).mp u.property⟩ := by
  change Lp.fourierTransformₗᵢ E ℂ
      ((mulRealLp (volume : Measure E) TauCeti.laplacianSymbol).conj
        (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toLinearEquiv
        ⟨(u : Lp ℂ 2 (volume : Measure E)), u.property⟩) = _
  rw [LinearPMap.conj_apply]
  change Lp.fourierTransformₗᵢ E ℂ ((Lp.fourierTransformₗᵢ E ℂ).symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

variable (E) in
/-- The **free Schrödinger Hamiltonian** `-Δ` on `Lp ℂ 2 (volume : Measure E)`. -/
def freeHamiltonian : Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
  - euclideanLaplacian E

variable (E) in
theorem freeHamiltonian_def : freeHamiltonian E = - euclideanLaplacian E := (rfl)

@[simp, grind =]
theorem freeHamiltonian_domain_eq : (freeHamiltonian E).domain = (euclideanLaplacian E).domain :=
  by rw [freeHamiltonian_def, LinearPMap.neg_domain]

@[simp, grind =]
theorem freeHamiltonian_apply (u : (freeHamiltonian E).domain) :
    freeHamiltonian E u =
      - euclideanLaplacian E ⟨(u : Lp ℂ 2 (volume : Measure E)),
        (SetLike.ext_iff.mp (freeHamiltonian_domain_eq (E := E)) _).mp u.property⟩ := (rfl)

/-- `freeHamiltonian E` equals the inverse-Fourier unitary conjugate of multiplication by
`-⇑TauCeti.laplacianSymbol` (`ξ ↦ 4π²‖ξ‖²`). -/
theorem freeHamiltonian_eq_unitaryConj_mulRealLp :
    freeHamiltonian E =
      (mulRealLp (volume : Measure E) (-⇑TauCeti.laplacianSymbol)).conj
        (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toLinearEquiv := by
  rw [mulRealLp_neg, freeHamiltonian_def, euclideanLaplacian_def]
  refine LinearPMap.ext (by ext u; simp [LinearPMap.mem_conj_domain_iff]) fun u _ _ ↦ ?_
  rw [LinearPMap.neg_apply, LinearPMap.conj_apply, LinearPMap.conj_apply,
    LinearPMap.neg_apply, map_neg]

/-- **Self-adjointness of the Euclidean Laplacian** on `Lp ℂ 2 (volume : Measure E)`. -/
theorem isSelfAdjoint_euclideanLaplacian : IsSelfAdjoint (euclideanLaplacian E) :=
  (isSelfAdjoint_mulRealLp (volume : Measure E) TauCeti.laplacianSymbol
    TauCeti.laplacianSymbol.continuous.measurable.aemeasurable).conj
      (Lp.fourierTransformₗᵢ E ℂ).symm

/-- **Self-adjointness of the free Schrödinger Hamiltonian** on `Lp ℂ 2 (volume : Measure E)`. -/
theorem isSelfAdjoint_freeHamiltonian : IsSelfAdjoint (freeHamiltonian E) := by
  rw [freeHamiltonian_eq_unitaryConj_mulRealLp]
  exact (isSelfAdjoint_mulRealLp (volume : Measure E) (-⇑TauCeti.laplacianSymbol)
    TauCeti.laplacianSymbol.continuous.neg.measurable.aemeasurable).conj
      (Lp.fourierTransformₗᵢ E ℂ).symm

/-- **Sobolev `H²(E)` domain identity**: `u ∈ (euclideanLaplacian E).domain` iff the tempered
distribution of `u` belongs to `TemperedDistribution.MemSobolev 2 2`. -/
theorem mem_euclideanLaplacian_domain_iff_memSobolev (u : Lp ℂ 2 (volume : Measure E)) :
    u ∈ (euclideanLaplacian E).domain ↔
      TemperedDistribution.MemSobolev 2 2 (Lp.toTemperedDistribution u) := by
  rw [mem_euclideanLaplacian_domain_iff_fourier, mem_mulRealLpDomain_iff,
    TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  set v : Lp ℂ 2 (volume : Measure E) := Lp.fourierTransformₗᵢ E ℂ u
  have hv_eq : 𝓕 (u : 𝓢'(E, ℂ)) = (v : 𝓢'(E, ℂ)) := Lp.fourier_toTemperedDistribution_eq u
  let w₂ : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)
  have hw₂_temp : w₂.HasTemperateGrowth := by dsimp only [w₂]; fun_prop
  have hw₂_cont : Continuous w₂ := by dsimp only [w₂]; fun_prop
  have hw₂_eq (ξ : E) : w₂ ξ = 1 - ((4 * Real.pi ^ 2)⁻¹ : ℂ) * (TauCeti.laplacianSymbol ξ : ℂ) := by
    have hpos : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    have hrpow : (1 + ‖ξ‖ ^ 2 : ℝ) ^ ((2 : ℝ) / 2) = 1 + ‖ξ‖ ^ 2 := by norm_num
    dsimp only [w₂]; rw [hrpow, TauCeti.laplacianSymbol_apply]; push_cast; field_simp [hpos]; ring
  constructor
  · intro hm
    have hg_mem : MemLp (fun ξ ↦ w₂ ξ * v ξ) 2 (volume : Measure E) := by
      rw [show (fun ξ ↦ w₂ ξ * v ξ) = fun ξ ↦ (v : E → ℂ) ξ -
        ((4 * Real.pi ^ 2)⁻¹ : ℂ) * ((TauCeti.laplacianSymbol ξ : ℂ) * v ξ) by
          ext ξ; rw [hw₂_eq ξ]; ring]
      exact (Lp.memLp v).sub (hm.const_mul _)
    refine ⟨hg_mem.toLp (fun ξ ↦ w₂ ξ * v ξ), ?_⟩
    rw [hv_eq]; ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw₂_temp v φ, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp] with ξ hξ; simp only [hξ, smul_eq_mul]
  · rintro ⟨f', hf'⟩; rw [hv_eq] at hf'
    have hloc : LocallyIntegrable (fun ξ ↦ w₂ ξ * v ξ) (volume : Measure E) := fun x ↦ by
      obtain ⟨K, hK_comp, hK_mem⟩ := exists_compact_mem_nhds x
      obtain ⟨M, _, hM⟩ := (hK_comp.image_of_continuousOn hw₂_cont.continuousOn).isBounded
        |>.exists_pos_norm_lt
      have hv_int : IntegrableOn (v : E → ℂ) K volume :=
        ((Lp.memLp v).locallyIntegrable one_le_two).integrableOn_isCompact hK_comp
      refine ⟨K, hK_mem, (hv_int.norm.const_mul M).mono'
        (hw₂_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)).restrict ?_⟩
      filter_upwards [ae_restrict_mem hK_comp.measurableSet] with ξ hξ
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM (w₂ ξ) ⟨ξ, hξ, rfl⟩).le (norm_nonneg _)
    have hae : (f' : E → ℂ) =ᵐ[volume] fun ξ ↦ w₂ ξ * v ξ :=
      Lp.ae_eq_of_toTemperedDistribution_apply_eq f' hloc fun φ ↦ by
        rw [← hf', Lp.smulLeftCLM_toTemperedDistribution_apply hw₂_temp v φ]; simp [smul_eq_mul]
    have hm_w : MemLp (fun ξ ↦ w₂ ξ * v ξ) 2 (volume : Measure E) := (Lp.memLp f').ae_eq hae
    have hl_eq : (fun ξ ↦ (TauCeti.laplacianSymbol ξ : ℂ) * v ξ) =
        fun ξ ↦ (-(4 * Real.pi ^ 2 : ℂ)) * (w₂ ξ * v ξ - v ξ) := by
      ext ξ; rw [hw₂_eq ξ]
      have hpos : (4 * Real.pi ^ 2 : ℂ) ≠ 0 := mod_cast (by positivity : (4 * Real.pi ^ 2 : ℝ) ≠ 0)
      field_simp [hpos]; ring
    rw [hl_eq]; exact (hm_w.sub (Lp.memLp v)).const_mul _

/-- **Sobolev `H²(E)` domain identity for `freeHamiltonian E`**. -/
theorem mem_freeHamiltonian_domain_iff_memSobolev (u : Lp ℂ 2 (volume : Measure E)) :
    u ∈ (freeHamiltonian E).domain ↔
      TemperedDistribution.MemSobolev 2 2 (Lp.toTemperedDistribution u) := by
  rw [freeHamiltonian_domain_eq]; exact mem_euclideanLaplacian_domain_iff_memSobolev u

/-- On its `H²(E)` domain, `euclideanLaplacian E` agrees with the distributional Laplacian `Δ`. -/
theorem toTemperedDistribution_euclideanLaplacian_apply (u : (euclideanLaplacian E).domain) :
    ((euclideanLaplacian E u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      Δ ((u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  suffices hF : 𝓕 ((euclideanLaplacian E u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      𝓕 (Δ ((u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))) by
    simpa using congrArg (𝓕⁻ : 𝓢'(E, ℂ) → 𝓢'(E, ℂ)) hF
  rw [Lp.fourier_toTemperedDistribution_eq]
  change ((Lp.fourierTransformₗᵢ E ℂ (euclideanLaplacian E u) :
    Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = _
  rw [fourierTransform_euclideanLaplacian_apply u,
    TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    RCLike.real_smul_eq_coe_smul (K := ℂ), FourierTransform.fourier_smul,
    TemperedDistribution.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, Lp.fourier_toTemperedDistribution_eq]
  have htemp : (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  ext φ
  rw [Lp.toTemperedDistribution_apply, _root_.smul_apply,
    Lp.smulLeftCLM_toTemperedDistribution_apply htemp
      (𝓕 (u : Lp ℂ 2 (volume : Measure E))) φ, ← smul_eq_mul, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulRealLp_apply (volume : Measure E) TauCeti.laplacianSymbol
    ⟨Lp.fourierTransformₗᵢ E ℂ (u : Lp ℂ 2 (volume : Measure E)),
      (mem_euclideanLaplacian_domain_iff_mulRealLp_domain _).mp u.property⟩] with ξ hξ
  rw [hξ]
  change φ ξ • ((TauCeti.laplacianSymbol ξ : ℂ) *
      (Lp.fourierTransformₗᵢ E ℂ (u : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) =
    ((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) * (φ ξ • ((‖ξ‖ ^ 2 : ℝ) : ℂ) •
      (Lp.fourierTransformₗᵢ E ℂ (u : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ)
  rw [TauCeti.laplacianSymbol_apply]; simp only [smul_eq_mul]; push_cast; ring

/-- Every Schwartz function `f : 𝓢(E, ℂ)` maps into `(euclideanLaplacian E).domain`. -/
theorem schwartz_toLp_mem_euclideanLaplacian_domain (f : 𝓢(E, ℂ)) :
    f.toLp 2 volume ∈ (euclideanLaplacian E).domain := by
  rw [mem_euclideanLaplacian_domain_iff_memSobolev, Lp.toTemperedDistribution_toLp_eq]
  exact f.memSobolev

/-- Every Schwartz function `f : 𝓢(E, ℂ)` maps into `(freeHamiltonian E).domain`. -/
theorem schwartz_toLp_mem_freeHamiltonian_domain (f : 𝓢(E, ℂ)) :
    f.toLp 2 volume ∈ (freeHamiltonian E).domain := by
  rw [freeHamiltonian_domain_eq]; exact schwartz_toLp_mem_euclideanLaplacian_domain f

/-- **Action of `euclideanLaplacian E` on Schwartz space**: `Δ (f.toLp) = (Δ f).toLp`. -/
@[simp]
theorem euclideanLaplacian_schwartz_toLp (f : 𝓢(E, ℂ)) :
    euclideanLaplacian E ⟨f.toLp 2 volume, schwartz_toLp_mem_euclideanLaplacian_domain f⟩ =
      (Δ f).toLp 2 volume := by
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  rw [fourierTransform_euclideanLaplacian_apply]
  change _ = 𝓕 ((Δ f).toLp 2 volume); rw [SchwartzMap.toLp_fourier_eq]
  set gf : 𝓢(E, ℂ) := 𝓕 f
  have h1 : Lp.fourierTransformₗᵢ E ℂ (f.toLp 2 volume) = gf.toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq f
  have htemp_real : (TauCeti.laplacianSymbol : E → ℝ).HasTemperateGrowth := by
    rw [show (TauCeti.laplacianSymbol : E → ℝ) = fun ξ : E ↦ -(4 * Real.pi ^ 2) * ‖ξ‖ ^ 2 by
      ext ξ; simp [TauCeti.laplacianSymbol_apply, mul_assoc]]
    fun_prop
  have htemp : (fun ξ : E ↦ (TauCeti.laplacianSymbol ξ : ℂ)).HasTemperateGrowth := by
    rw [show (fun ξ : E ↦ (TauCeti.laplacianSymbol ξ : ℂ)) =
      fun ξ : E ↦ ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) by
        ext ξ; rw [TauCeti.laplacianSymbol_apply]; push_cast; ring]
    fun_prop
  have hfourier : (𝓕 (Δ f) : 𝓢(E, ℂ)) =
      SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (TauCeti.laplacianSymbol ξ : ℂ)) gf := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM_laplacianSymbol,
      ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ htemp_real,
      SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    rfl
  refine Lp.ext ?_
  filter_upwards [coeFn_mulRealLp_apply (volume : Measure E) TauCeti.laplacianSymbol
      ⟨Lp.fourierTransformₗᵢ E ℂ (f.toLp 2 volume), _⟩,
    (show ⇑(Lp.fourierTransformₗᵢ E ℂ (f.toLp 2 volume)) =ᵐ[volume] ⇑gf from
      h1 ▸ gf.coeFn_toLp (p := 2) (by norm_num) volume),
    (𝓕 (Δ f) : 𝓢(E, ℂ)).coeFn_toLp (p := 2) (by norm_num) volume] with ξ hm h2 h3
  rw [hm, h2, h3, hfourier, SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul]

/-- **Action of `freeHamiltonian E` on Schwartz space**: `(-Δ) (f.toLp) = (- Δ f).toLp`. -/
theorem freeHamiltonian_schwartz_toLp (f : 𝓢(E, ℂ)) :
    freeHamiltonian E ⟨f.toLp 2 volume, schwartz_toLp_mem_freeHamiltonian_domain f⟩ =
      (- Δ f).toLp 2 volume := by
  rw [freeHamiltonian_apply, euclideanLaplacian_schwartz_toLp]
  exact ((SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_neg (Δ f)).symm

/-- On `ℝ`, the Schwartz Laplacian `Δ f` equals `derivCLM ℂ ℂ (derivCLM ℂ ℂ f)`. -/
theorem laplacian_real_schwartz_eq_derivCLM (f : 𝓢(ℝ, ℂ)) :
    Δ f = SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ f) := by
  let b : OrthonormalBasis (Fin 1) ℝ ℝ :=
    (stdOrthonormalBasis ℝ ℝ).reindex (finCongr (Module.finrank_self ℝ))
  have hderiv (g : 𝓢(ℝ, ℂ)) : (∂_{(1 : ℝ)} g : 𝓢(ℝ, ℂ)) = SchwartzMap.derivCLM ℂ ℂ g := by
    ext x; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.derivCLM_apply,
      fderiv_apply_one_eq_deriv]
  have hb_sq : (b 0) ^ 2 = 1 := by
    have hn : ‖b 0‖ = 1 := b.orthonormal.1 0
    rw [Real.norm_eq_abs] at hn
    nlinarith [sq_abs (b 0)]
  rw [SchwartzMap.laplacian_eq_sum b, Fin.sum_univ_one]
  have hsmul : b 0 = b 0 • (1 : ℝ) := by simp
  conv_lhs => rw [hsmul]
  rw [LineDeriv.lineDerivOp_left_smul, LineDeriv.lineDerivOp_left_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (b 0) (∂_{(1 : ℝ)} f), LineDeriv.lineDerivOp_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul,
    show (RCLike.ofReal (b 0) : ℂ) * (RCLike.ofReal (b 0) : ℂ) = 1 by
      rw [← RCLike.ofReal_mul, ← sq, hb_sq, RCLike.ofReal_one],
    one_smul, hderiv, hderiv]

/-- **1D action of `freeHamiltonian ℝ` on Schwartz space**: sends `f.toLp` to `(-f'').toLp`. -/
theorem freeHamiltonian_real_schwartz_toLp (f : 𝓢(ℝ, ℂ)) :
    freeHamiltonian ℝ ⟨f.toLp 2 volume, schwartz_toLp_mem_freeHamiltonian_domain f⟩ =
      (- SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ f)).toLp 2 volume := by
  rw [freeHamiltonian_schwartz_toLp, laplacian_real_schwartz_eq_derivCLM]

/-- Pointwise almost-everywhere 1D differential formula `freeHamiltonian ℝ (f.toLp) =ᵐ -f''`. -/
theorem coeFn_freeHamiltonian_real_schwartz_toLp (f : 𝓢(ℝ, ℂ)) :
    ⇑(freeHamiltonian ℝ ⟨f.toLp 2 volume, schwartz_toLp_mem_freeHamiltonian_domain f⟩) =ᵐ[volume]
      - deriv (deriv (f : ℝ → ℂ)) := by
  rw [freeHamiltonian_real_schwartz_toLp]
  filter_upwards [(- SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ f)).coeFn_toLp
      (p := 2) (by norm_num) volume]
    with x hx
  rw [hx, neg_apply, SchwartzMap.derivCLM_apply, Pi.neg_apply]; rfl

/-- **Nonpositivity of the Euclidean Laplacian**: `Re ⟪u, Δ u⟫ ≤ 0` on `dom Δ`. -/
theorem re_inner_euclideanLaplacian_nonpos (u : (euclideanLaplacian E).domain) :
    (⟪(u : Lp ℂ 2 (volume : Measure E)), euclideanLaplacian E u⟫_ℂ).re ≤ 0 := by
  rw [← (Lp.fourierTransformₗᵢ E ℂ).inner_map_map
      (u : Lp ℂ 2 (volume : Measure E)) (euclideanLaplacian E u),
    fourierTransform_euclideanLaplacian_apply u]
  set g : (mulRealLp (volume : Measure E) TauCeti.laplacianSymbol).domain :=
    ⟨Lp.fourierTransformₗᵢ E ℂ (u : Lp ℂ 2 (volume : Measure E)),
      (mem_euclideanLaplacian_domain_iff_mulRealLp_domain _).mp u.property⟩
  change (⟪(g : Lp ℂ 2 (volume : Measure E)),
    mulRealLp (volume : Measure E) TauCeti.laplacianSymbol g⟫_ℂ).re ≤ 0
  rw [inner_mulRealLp_eq_integral_diag (volume : Measure E) TauCeti.laplacianSymbol
      TauCeti.laplacianSymbol.continuous.measurable,
    integral_complex_ofReal, Complex.ofReal_re, mulRealLpPVM_diag,
    integral_map TauCeti.laplacianSymbol.continuous.measurable.aemeasurable
      continuous_id'.aestronglyMeasurable]
  exact integral_nonpos fun ξ ↦ by
    simp only [TauCeti.laplacianSymbol_apply, Pi.zero_apply, Left.neg_nonpos_iff]; positivity

/-- **Nonnegativity of the free Schrödinger Hamiltonian**: `0 ≤ Re ⟪u, (-Δ) u⟫` on `dom (-Δ)`. -/
theorem re_inner_freeHamiltonian_nonneg (u : (freeHamiltonian E).domain) :
    0 ≤ (⟪(u : Lp ℂ 2 (volume : Measure E)), freeHamiltonian E u⟫_ℂ).re := by
  rw [freeHamiltonian_apply, inner_neg_right, Complex.neg_re, Left.nonneg_neg_iff]
  exact re_inner_euclideanLaplacian_nonpos ⟨(u : Lp ℂ 2 (volume : Measure E)),
    (SetLike.ext_iff.mp (freeHamiltonian_domain_eq (E := E)) _).mp u.property⟩

/-! ### 5. Spectrum and pure absolute continuity for `[Nontrivial E]` -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma image_laplacianSymbol_univ [Nontrivial E] :
    TauCeti.laplacianSymbol '' (Set.univ : Set E) = Set.Iic (0 : ℝ) := by
  ext r; constructor
  · rintro ⟨ξ, -, rfl⟩; rw [Set.mem_Iic, TauCeti.laplacianSymbol_apply]
    linarith [show 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by positivity]
  · intro hr; rw [Set.mem_Iic] at hr
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := Real.sqrt (-r) / (2 * Real.pi * ‖v‖)
    have ht_nn : 0 ≤ t := by positivity
    refine ⟨t • v, Set.mem_univ _, ?_⟩
    rw [TauCeti.laplacianSymbol_apply, norm_smul, Real.norm_of_nonneg ht_nn,
      show t * ‖v‖ = Real.sqrt (-r) / (2 * Real.pi) by dsimp only [t]; field_simp [hv_pos.ne'],
      div_pow, Real.sq_sqrt (neg_nonneg.mpr hr)]
    have hpi : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    field_simp [hpi]; ring

/-- **Spectrum of the Euclidean Laplacian**: for `[Nontrivial E]`,
`(euclideanLaplacian E).spectrum = Complex.ofReal '' (-∞, 0]`. -/
theorem spectrum_euclideanLaplacian [Nontrivial E] :
    (euclideanLaplacian E).spectrum = Complex.ofReal '' Set.Iic (0 : ℝ) := by
  rw [euclideanLaplacian_def,
    LinearPMap.spectrum_conj (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv,
    spectrum_mulRealLp_eq_ofReal_essentialRange (volume : Measure E) TauCeti.laplacianSymbol
      TauCeti.laplacianSymbol.continuous.measurable.aemeasurable,
    essentialRange_eq_closure_image_of_continuousOn (volume : Measure E) isOpen_univ (by simp)
      (fun U hU _ hUne ↦ (hU.measure_pos volume hUne).ne')
      TauCeti.laplacianSymbol.continuous.continuousOn,
    image_laplacianSymbol_univ (E := E), isClosed_Iic.closure_eq]

/-- **Spectrum of the free Schrödinger Hamiltonian**: for `[Nontrivial E]`,
`(freeHamiltonian E).spectrum = Complex.ofReal '' [0, ∞)`. -/
theorem spectrum_freeHamiltonian [Nontrivial E] :
    (freeHamiltonian E).spectrum = Complex.ofReal '' Set.Ici (0 : ℝ) := by
  rw [freeHamiltonian_eq_unitaryConj_mulRealLp,
    LinearPMap.spectrum_conj (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv,
    spectrum_mulRealLp_eq_ofReal_essentialRange (volume : Measure E) (-⇑TauCeti.laplacianSymbol)
      TauCeti.laplacianSymbol.continuous.neg.measurable.aemeasurable,
    essentialRange_eq_closure_image_of_continuousOn (volume : Measure E) isOpen_univ (by simp)
      (fun U hU _ hUne ↦ (hU.measure_pos volume hUne).ne')
      TauCeti.laplacianSymbol.continuous.neg.continuousOn]
  have himg : (-⇑TauCeti.laplacianSymbol : E → ℝ) '' (Set.univ : Set E) = Set.Ici (0 : ℝ) := by
    rw [show (-⇑TauCeti.laplacianSymbol : E → ℝ) = Neg.neg ∘ ⇑TauCeti.laplacianSymbol from rfl,
      Set.image_comp, image_laplacianSymbol_univ (E := E), Set.image_neg_Iic, neg_zero]
  rw [himg, isClosed_Ici.closure_eq]

/-- For nontrivial `E`, `Lp ℂ 2 (volume : Measure E)` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_lp_two_volume [Nontrivial E] :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (volume : Measure E)) := by
  intro hfd
  have : FiniteDimensional ℂ (Lp ℂ 2 (volume : Measure E)) := hfd
  exact LinearPMap.not_finiteDimensional_range_proj_of_Ioo_subset_spectrum
    isSelfAdjoint_freeHamiltonian MeasurableSet.univ zero_lt_one (Set.subset_univ _)
    (fun r hr ↦ by
      rw [Set.mem_preimage, spectrum_freeHamiltonian (E := E)]
      exact ⟨r, hr.1.le, rfl⟩)
    inferInstance

/-- Real spectral PVM of `euclideanLaplacian E` as the inverse-Fourier unitary conjugate of
`mulRealLpPVM volume TauCeti.laplacianSymbol`. -/
theorem realSpectralPVM_euclideanLaplacian :
    (euclideanLaplacian E).realSpectralPVM isSelfAdjoint_euclideanLaplacian =
      (mulRealLpPVM (volume : Measure E) TauCeti.laplacianSymbol
        TauCeti.laplacianSymbol.continuous.measurable).unitaryConj
        (Lp.fourierTransformₗᵢ E ℂ).symm := by
  have hsa := isSelfAdjoint_mulRealLp (volume : Measure E) TauCeti.laplacianSymbol
    TauCeti.laplacianSymbol.continuous.measurable.aemeasurable
  have h1 := realSpectralPVM_congr (euclideanLaplacian_def E) isSelfAdjoint_euclideanLaplacian
    (hsa.conj (Lp.fourierTransformₗᵢ E ℂ).symm)
  rw [h1, LinearPMap.realSpectralPVM_unitaryConj _ hsa, realSpectralPVM_mulRealLp]

/-- Real spectral PVM of `freeHamiltonian E` as the inverse-Fourier unitary conjugate of
`mulRealLpPVM volume (-⇑TauCeti.laplacianSymbol)`. -/
theorem realSpectralPVM_freeHamiltonian :
    (freeHamiltonian E).realSpectralPVM isSelfAdjoint_freeHamiltonian =
      (mulRealLpPVM (volume : Measure E) (-⇑TauCeti.laplacianSymbol)
        TauCeti.laplacianSymbol.continuous.neg.measurable).unitaryConj
        (Lp.fourierTransformₗᵢ E ℂ).symm := by
  have hsa := isSelfAdjoint_mulRealLp (volume : Measure E) (-⇑TauCeti.laplacianSymbol)
    TauCeti.laplacianSymbol.continuous.neg.measurable.aemeasurable
  have h1 := realSpectralPVM_congr (freeHamiltonian_eq_unitaryConj_mulRealLp (E := E))
    isSelfAdjoint_freeHamiltonian (hsa.conj (Lp.fourierTransformₗᵢ E ℂ).symm)
  rw [h1, LinearPMap.realSpectralPVM_unitaryConj _ hsa, realSpectralPVM_mulRealLp]

private lemma volume_preimage_quad_slice_eq_zero (c : ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (hB0 : (volume : Measure ℝ) B = 0) :
    (volume : Measure ℝ) {t : ℝ | 4 * Real.pi ^ 2 * (t ^ 2 + c) ∈ B} = 0 := by
  let f : ℝ → ℝ := fun t ↦ 4 * Real.pi ^ 2 * (t ^ 2 + c)
  have hf : Measurable f := by dsimp only [f]; fun_prop
  let g_inv : ℝ → ℝ := fun r ↦ Real.sqrt (r / (4 * Real.pi ^ 2) - c)
  have hpi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have hinv : ∀ t ∈ Set.Ioi (0 : ℝ), g_inv (f t) = t := fun t ht ↦ by
    dsimp only [g_inv, f]
    rw [mul_div_cancel_left₀ _ hpi.ne', add_sub_cancel_right, Real.sqrt_sq ht.le]
  have hdiff : DifferentiableOn ℝ g_inv (f '' Set.Ioi (0 : ℝ)) := by
    rintro r ⟨t, ht, rfl⟩
    have hsub_pos : 0 < f t / (4 * Real.pi ^ 2) - c := by
      dsimp only [f]; rw [mul_div_cancel_left₀ _ hpi.ne', add_sub_cancel_right]
      exact sq_pos_of_pos ht
    have hlin : DifferentiableAt ℝ (fun x : ℝ ↦ x / (4 * Real.pi ^ 2) - c) (f t) :=
      (differentiableAt_id.div_const (4 * Real.pi ^ 2)).sub (differentiableAt_const c)
    exact ((Real.hasDerivAt_sqrt hsub_pos.ne').differentiableAt.comp (f t)
      hlin).differentiableWithinAt
  have hpos_null : (volume : Measure ℝ) (f ⁻¹' B ∩ Set.Ioi 0) = 0 := by
    have h := map_restrict_volume_absolutelyContinuous_of_leftInverse hf hinv hdiff hB0
    rwa [Measure.map_apply hf hB, Measure.restrict_apply (hf hB)] at h
  have hneg_null : (volume : Measure ℝ) (f ⁻¹' B ∩ Set.Iio 0) = 0 := by
    rw [← show (Neg.neg : ℝ → ℝ) ⁻¹' (f ⁻¹' B ∩ Set.Ioi 0) = f ⁻¹' B ∩ Set.Iio 0 by
      ext t; simp [f], (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
        ((hf hB).inter measurableSet_Ioi).nullMeasurableSet]
    exact hpos_null
  have hcov : f ⁻¹' B ⊆ (f ⁻¹' B ∩ Set.Ioi 0) ∪ (f ⁻¹' B ∩ Set.Iio 0) ∪ {0} := fun t ht ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact Or.inl (Or.inr ⟨ht, hlt⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inl ⟨ht, hgt⟩)
  exact measure_mono_null hcov
    (measure_union_null (measure_union_null hpos_null hneg_null) Real.volume_singleton)

/-- Pushing forward `volume` on nontrivial `E` along `-⇑TauCeti.laplacianSymbol` (`ξ ↦ 4π²‖ξ‖²`) is
absolutely continuous with respect to Lebesgue measure on `ℝ`. -/
theorem map_volume_neg_laplacianSymbol_absolutelyContinuous [Nontrivial E] :
    (volume : Measure E).map (-⇑TauCeti.laplacianSymbol) ≪ volume := by
  have hd_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  set m : ℕ := Module.finrank ℝ E - 1
  have hdm : Module.finrank ℝ E = m + 1 := (Nat.succ_pred_eq_of_pos hd_pos).symm
  let b : OrthonormalBasis (Fin (m + 1)) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdm)
  let e : E ≃ᵐ ℝ × (Fin m → ℝ) := b.measurableEquiv.trans
    ((MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0))
  have he_mp : MeasurePreserving e (volume : Measure E)
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
    have hp := (b.measurePreserving_measurableEquiv.trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
    rwa [Measure.volume_eq_prod] at hp
  let ψ : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ 4 * Real.pi ^ 2 * (p.1 ^ 2 + ∑ j : Fin m, (p.2 j) ^ 2)
  have hψ_meas : Measurable ψ := by dsimp only [ψ]; fun_prop
  have hcomp : (-⇑TauCeti.laplacianSymbol : E → ℝ) = ψ ∘ e := by
    ext ξ; simp only [Pi.neg_apply, TauCeti.laplacianSymbol_apply, neg_neg, Function.comp_apply, ψ]
    congr 1; rw [← b.repr.norm_map ξ, EuclideanSpace.norm_sq_eq,
      show (∑ i : Fin (m + 1), ‖b.repr ξ i‖ ^ 2) = ∑ i : Fin (m + 1), (b.repr ξ i) ^ 2 from
        Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs], Fin.sum_univ_succ]
    rfl
  refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
  rw [Measure.map_apply TauCeti.laplacianSymbol.continuous.neg.measurable hB, hcomp,
    Set.preimage_comp, he_mp.measure_preimage (hψ_meas hB).nullMeasurableSet,
    Measure.prod_apply_symm (hψ_meas hB)]
  have hzero : ∀ y : Fin m → ℝ,
      (volume : Measure ℝ) ((Prod.mk · y) ⁻¹' (ψ ⁻¹' B)) = 0 := fun y ↦
    volume_preimage_quad_slice_eq_zero (∑ j : Fin m, (y j) ^ 2) hB hB0
  simp_rw [hzero]; simp

/-- Pushing forward `volume` on nontrivial `E` along `TauCeti.laplacianSymbol` (`ξ ↦ -4π²‖ξ‖²`) is
absolutely continuous with respect to Lebesgue measure on `ℝ`. -/
theorem map_volume_laplacianSymbol_absolutelyContinuous [Nontrivial E] :
    (volume : Measure E).map TauCeti.laplacianSymbol ≪ volume := by
  rw [show (TauCeti.laplacianSymbol : E → ℝ) = Neg.neg ∘ (-⇑TauCeti.laplacianSymbol) by ext ξ; simp,
    ← Measure.map_map measurable_neg TauCeti.laplacianSymbol.continuous.neg.measurable]
  refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
  rw [Measure.map_apply measurable_neg hB]
  exact map_volume_neg_laplacianSymbol_absolutelyContinuous (E := E)
    (by rwa [(Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
      hB.nullMeasurableSet])

/-- **Purely absolutely continuous spectrum of the Euclidean Laplacian** (`[Nontrivial E]`). -/
theorem absolutelyContinuousSubspace_euclideanLaplacian_eq_top [Nontrivial E] :
    ((euclideanLaplacian E).realSpectralPVM
      isSelfAdjoint_euclideanLaplacian).absolutelyContinuousSubspace = ⊤ := by
  rw [realSpectralPVM_euclideanLaplacian,
    TauCeti.ProjValMeasure.absolutelyContinuousSubspace_unitaryConj_eq_top_iff]
  exact absolutelyContinuousSubspace_mulRealLpPVM_eq_top (volume : Measure E)
    TauCeti.laplacianSymbol TauCeti.laplacianSymbol.continuous.measurable
    map_volume_laplacianSymbol_absolutelyContinuous

/-- **Purely absolutely continuous spectrum of `freeHamiltonian E`** (`[Nontrivial E]`). -/
theorem absolutelyContinuousSubspace_freeHamiltonian_eq_top [Nontrivial E] :
    ((freeHamiltonian E).realSpectralPVM
      isSelfAdjoint_freeHamiltonian).absolutelyContinuousSubspace = ⊤ := by
  rw [realSpectralPVM_freeHamiltonian,
    TauCeti.ProjValMeasure.absolutelyContinuousSubspace_unitaryConj_eq_top_iff]
  exact absolutelyContinuousSubspace_mulRealLpPVM_eq_top (volume : Measure E)
    (-⇑TauCeti.laplacianSymbol) TauCeti.laplacianSymbol.continuous.neg.measurable
    map_volume_neg_laplacianSymbol_absolutelyContinuous

/-- For nontrivial `E`, `euclideanLaplacian E` is purely absolutely continuous on every `U ⊆ ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_euclideanLaplacian [Nontrivial E] (U : Set ℝ) :
    ((euclideanLaplacian E).realSpectralPVM
      isSelfAdjoint_euclideanLaplacian).IsPurelyAbsolutelyContinuousOn U := by
  rw [realSpectralPVM_euclideanLaplacian,
    TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_unitaryConj_iff]
  exact isPurelyAbsolutelyContinuousOn_mulRealLpPVM (volume : Measure E)
    TauCeti.laplacianSymbol TauCeti.laplacianSymbol.continuous.measurable
    map_volume_laplacianSymbol_absolutelyContinuous U

/-- For nontrivial `E`, `freeHamiltonian E` is purely absolutely continuous on every `U ⊆ ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_freeHamiltonian [Nontrivial E] (U : Set ℝ) :
    ((freeHamiltonian E).realSpectralPVM
      isSelfAdjoint_freeHamiltonian).IsPurelyAbsolutelyContinuousOn U := by
  rw [realSpectralPVM_freeHamiltonian,
    TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_unitaryConj_iff]
  exact isPurelyAbsolutelyContinuousOn_mulRealLpPVM (volume : Measure E)
    (-⇑TauCeti.laplacianSymbol) TauCeti.laplacianSymbol.continuous.neg.measurable
    map_volume_neg_laplacianSymbol_absolutelyContinuous U

/-- For nontrivial `E`, `euclideanLaplacian E` has trivial pure-point subspace. -/
theorem purePointSubspace_euclideanLaplacian_eq_bot [Nontrivial E] :
    ((euclideanLaplacian E).realSpectralPVM
      isSelfAdjoint_euclideanLaplacian).purePointSubspace = ⊥ := by
  rw [realSpectralPVM_euclideanLaplacian,
    TauCeti.ProjValMeasure.purePointSubspace_unitaryConj_eq_bot_iff]
  exact purePointSubspace_mulRealLpPVM_eq_bot (volume : Measure E)
    TauCeti.laplacianSymbol TauCeti.laplacianSymbol.continuous.measurable
    map_volume_laplacianSymbol_absolutelyContinuous

/-- For nontrivial `E`, `freeHamiltonian E` has trivial pure-point subspace. -/
theorem purePointSubspace_freeHamiltonian_eq_bot [Nontrivial E] :
    ((freeHamiltonian E).realSpectralPVM
      isSelfAdjoint_freeHamiltonian).purePointSubspace = ⊥ := by
  rw [realSpectralPVM_freeHamiltonian,
    TauCeti.ProjValMeasure.purePointSubspace_unitaryConj_eq_bot_iff]
  exact purePointSubspace_mulRealLpPVM_eq_bot (volume : Measure E)
    (-⇑TauCeti.laplacianSymbol) TauCeti.laplacianSymbol.continuous.neg.measurable
    map_volume_neg_laplacianSymbol_absolutelyContinuous

/-! ### 6. High-dimensional Schwartz range (`5 ≤ Module.finrank ℝ E`) and 1D sharpness -/

/-- **High-dimensional Schwartz range theorem**: if `5 ≤ Module.finrank ℝ E`, then for every
Schwartz function `f : 𝓢(E, ℂ)`, `f.toLp 2 volume` lies in the range of `euclideanLaplacian E`. -/
theorem schwartz_toLp_mem_range_euclideanLaplacian (hd : 5 ≤ Module.finrank ℝ E) (f : 𝓢(E, ℂ)) :
    ∃ u : (euclideanLaplacian E).domain, euclideanLaplacian E u = f.toLp 2 volume := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let g : 𝓢(E, ℂ) := 𝓕 f
  let w_fn : E → ℂ := fun ξ ↦ (TauCeti.laplacianSymbol ξ : ℂ)⁻¹ * g ξ
  have hw_meas : AEStronglyMeasurable w_fn (volume : Measure E) :=
    ((Complex.continuous_ofReal.measurable.comp
      TauCeti.laplacianSymbol.continuous.measurable).inv.mul
      g.continuous.measurable).aestronglyMeasurable
  let M : ℝ := SchwartzMap.seminorm ℂ 0 0 g
  have hM (ξ : E) : ‖g ξ‖ ≤ M := SchwartzMap.norm_le_seminorm ℂ g ξ
  have hint_ball : IntegrableOn (fun ξ : E ↦ ‖w_fn ξ‖ ^ 2) (Metric.ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (by omega) (C := (M / (4 * Real.pi ^ 2)) ^ 2)
      (α := 4) (by exact_mod_cast (show 4 < Module.finrank ℝ E by omega)) ?_ (hw_meas.norm.pow 2)
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hξ : ξ = 0
    · subst hξ
      simp [w_fn, TauCeti.laplacianSymbol_apply, Real.zero_rpow (by norm_num : (-4 : ℝ) ≠ 0)]
    · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hsym_norm : ‖(TauCeti.laplacianSymbol ξ : ℂ)‖ = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
        rw [TauCeti.laplacianSymbol_apply, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity)]
      rw [show ‖w_fn ξ‖ ^ 2 = ‖g ξ‖ ^ 2 / (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 by
        dsimp only [w_fn]; rw [norm_mul, norm_inv, hsym_norm, inv_mul_eq_div, div_pow]]
      have hrpow : ‖ξ‖ ^ (-4 : ℝ) = (‖ξ‖ ^ 4)⁻¹ := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hξ_pos.le, Real.rpow_natCast]
      rw [hrpow, show (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 = (4 * Real.pi ^ 2) ^ 2 * ‖ξ‖ ^ 4 by ring,
        div_pow, mul_comm ((M ^ 2) / _), ← div_eq_inv_mul, div_div]
      gcongr
      exact hM ξ
  have hint_compl : IntegrableOn (fun ξ : E ↦ ‖w_fn ξ‖ ^ 2) (Metric.ball 0 1)ᶜ volume := by
    refine ((g.memLp 2 (by norm_num) volume).norm.integrable_sq.integrableOn.const_mul
      ((4 * Real.pi ^ 2)⁻¹ ^ 2)).mono' (hw_meas.norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with ξ hξ
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [w_fn]
    rw [norm_mul, mul_pow, norm_inv, TauCeti.laplacianSymbol_apply, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have h4le : 4 * Real.pi ^ 2 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hξ)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) h4le) 2) (sq_nonneg _)
  have hw_memLp : MemLp w_fn 2 (volume : Measure E) := by
    rw [memLp_two_iff_integrable_sq_norm hw_meas]
    have hunion := hint_ball.union hint_compl
    rwa [Set.union_compl_self, integrableOn_univ] at hunion
  let w : Lp ℂ 2 (volume : Measure E) := hw_memLp.toLp w_fn
  let u₀ : Lp ℂ 2 (volume : Measure E) := (Lp.fourierTransformₗᵢ E ℂ).symm w
  have hae_ne : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by
    rw [ae_iff]; simp
  have hprod_ae : (fun ξ : E ↦ (TauCeti.laplacianSymbol ξ : ℂ) * w ξ) =ᵐ[volume] g := by
    filter_upwards [hw_memLp.coeFn_toLp, hae_ne] with ξ hξ hne
    rw [hξ]; dsimp only [w_fn]
    have hsym_ne : (TauCeti.laplacianSymbol ξ : ℂ) ≠ 0 := by
      rw [TauCeti.laplacianSymbol_apply, Complex.ofReal_ne_zero, neg_ne_zero]
      have : 0 < ‖ξ‖ := norm_pos_iff.mpr hne; positivity
    rw [← mul_assoc, mul_inv_cancel₀ hsym_ne, one_mul]
  have hu_dom : u₀ ∈ (euclideanLaplacian E).domain := by
    rw [mem_euclideanLaplacian_domain_iff_fourier, LinearIsometryEquiv.apply_symm_apply,
      mem_mulRealLpDomain_iff]
    exact (g.memLp 2 (by norm_num) volume).ae_eq hprod_ae.symm
  refine ⟨⟨u₀, hu_dom⟩, (Lp.fourierTransformₗᵢ E ℂ).injective ?_⟩
  rw [fourierTransform_euclideanLaplacian_apply]
  change _ = 𝓕 (f.toLp 2 volume); rw [SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [coeFn_mulRealLp_apply (volume : Measure E) TauCeti.laplacianSymbol
      ⟨Lp.fourierTransformₗᵢ E ℂ u₀,
        (mem_euclideanLaplacian_domain_iff_mulRealLp_domain _).mp hu_dom⟩,
    (show ⇑(Lp.fourierTransformₗᵢ E ℂ u₀) =ᵐ[volume] ⇑w from
      (LinearIsometryEquiv.apply_symm_apply (Lp.fourierTransformₗᵢ E ℂ) w) ▸ EventuallyEq.rfl),
    hprod_ae, g.coeFn_toLp (p := 2) (by norm_num) volume] with ξ hm hu hp hg
  rw [hm, hu, hp, hg]

/-- **High-dimensional Schwartz range for `freeHamiltonian E`** (`5 ≤ Module.finrank ℝ E`). -/
theorem schwartz_toLp_mem_range_freeHamiltonian (hd : 5 ≤ Module.finrank ℝ E) (f : 𝓢(E, ℂ)) :
    ∃ u : (freeHamiltonian E).domain, freeHamiltonian E u = f.toLp 2 volume := by
  obtain ⟨u, hu⟩ := schwartz_toLp_mem_range_euclideanLaplacian hd (-f)
  refine ⟨⟨(u : Lp ℂ 2 (volume : Measure E)),
    (SetLike.ext_iff.mp (freeHamiltonian_domain_eq (E := E)) _).mpr u.property⟩, ?_⟩
  rw [freeHamiltonian_apply, hu]
  have hneg := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)).map_neg f
  exact (congrArg Neg.neg hneg).trans (neg_neg _)

/-- **1D range obstruction**: no `f : 𝓢(ℝ, ℂ)` with `𝓕 f 0 ≠ 0` lies in
`rng (euclideanLaplacian ℝ)`. -/
theorem not_mem_range_euclideanLaplacian_real_of_fourier_zero_ne_zero {f : 𝓢(ℝ, ℂ)}
    (hf0 : 𝓕 f 0 ≠ 0) :
    ¬ ∃ u : (euclideanLaplacian ℝ).domain, euclideanLaplacian ℝ u = f.toLp 2 volume := by
  rintro ⟨u, hu⟩
  have hF := congrArg (Lp.fourierTransformₗᵢ ℝ ℂ) hu
  rw [fourierTransform_euclideanLaplacian_apply] at hF
  change _ = 𝓕 (f.toLp 2 volume) at hF; rw [SchwartzMap.toLp_fourier_eq] at hF
  set v : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ (u : Lp ℂ 2 (volume : Measure ℝ))
  set g : 𝓢(ℝ, ℂ) := 𝓕 f
  have hae : (fun ξ : ℝ ↦ (TauCeti.laplacianSymbol ξ : ℂ) * v ξ) =ᵐ[volume] g := by
    filter_upwards [Lp.ext_iff.mp hF, coeFn_mulRealLp_apply (volume : Measure ℝ)
      TauCeti.laplacianSymbol
      ⟨v, (mem_euclideanLaplacian_domain_iff_mulRealLp_domain _).mp u.property⟩,
      g.coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2 h3; rw [← h2, h1, h3]
  let c : ℝ := ‖g 0‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hf0)
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := 0)) c hc
  let b : ℝ := δ / 2; have hb : 0 < b := half_pos hδ
  let K : ℝ := (c / (4 * Real.pi ^ 2)) ^ 2; have hK : 0 < K := by positivity
  have hv_int : Integrable (fun ξ : ℝ ↦ ‖(v : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp v).norm.integrable_sq
  let M : ℝ := ∫ ξ : ℝ, ‖(v : ℝ → ℂ) ξ‖ ^ 2
  obtain ⟨N, hN⟩ := exists_nat_gt ((max M 0 / K) * (3 * b ^ 3))
  let ε : ℝ := b / (N + 2 : ℝ); have hε_pos : 0 < ε := by positivity
  have hε_lt_b : ε < b := div_lt_self hb (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlower_ae : ∀ᵐ ξ : ℝ ∂(volume.restrict (Set.Ioc ε b)),
      K * (ξ ^ 4)⁻¹ ≤ ‖(v : ℝ → ℂ) ξ‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with ξ hξ hmul
    have hξ_pos : 0 < ξ := lt_trans hε_pos hξ.1
    have hlt := hnear (by rw [Real.dist_eq, sub_zero, abs_of_pos hξ_pos]
                          exact lt_of_le_of_lt hξ.2 (half_lt_self hδ))
    rw [dist_comm, dist_eq_norm] at hlt
    have hg_lb : c ≤ ‖g ξ‖ := by
      linarith [norm_sub_norm_le (g 0) (g ξ), show 2 * c = ‖g 0‖ by dsimp only [c]; ring]
    have hprod_norm : 4 * Real.pi ^ 2 * ξ ^ 2 * ‖(v : ℝ → ℂ) ξ‖ = ‖g ξ‖ := by
      rw [← hmul, norm_mul, TauCeti.laplacianSymbol_apply, Real.norm_eq_abs, sq_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hv_lb : (c / (4 * Real.pi ^ 2)) * (ξ ^ 2)⁻¹ ≤ ‖(v : ℝ → ℂ) ξ‖ := by
      rw [inv_eq_one_div, div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
      calc c ≤ ‖g ξ‖ := hg_lb
        _ = 4 * Real.pi ^ 2 * ξ ^ 2 * ‖(v : ℝ → ℂ) ξ‖ := hprod_norm.symm
        _ = ‖(v : ℝ → ℂ) ξ‖ * (4 * Real.pi ^ 2 * ξ ^ 2) := by ring
    calc K * (ξ ^ 4)⁻¹ = ((c / (4 * Real.pi ^ 2)) * (ξ ^ 2)⁻¹) ^ 2 := by dsimp only [K]; ring
      _ ≤ ‖(v : ℝ → ℂ) ξ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hv_lb 2
  have hderiv : ∀ ξ ∈ Set.uIcc ε b, HasDerivAt (fun t : ℝ ↦ -(3 * t ^ 3)⁻¹) ((ξ ^ 4)⁻¹) ξ := by
    intro ξ hξ; rw [Set.uIcc_of_le hε_lt_b.le] at hξ
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hε_pos hξ.1
    have hd1 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 3) (9 * ξ ^ 2) ξ := by
      simpa [(by ring : 3 * (3 * ξ ^ (3 - 1)) = 9 * ξ ^ 2)] using
        (hasDerivAt_pow 3 ξ).const_mul (3 : ℝ)
    exact (hd1.inv (mul_pos zero_lt_three (pow_pos hξ_pos 3)).ne').neg.congr_deriv
      (by field_simp [hξ_pos.ne']; ring)
  have hint_inv : IntervalIntegrable (fun ξ : ℝ ↦ (ξ ^ 4)⁻¹) volume ε b :=
    ContinuousOn.intervalIntegrable_of_Icc hε_lt_b.le
      ((continuousOn_id.pow 4).inv₀ fun t ht ↦
        (pow_pos (lt_of_lt_of_le hε_pos ht.1) 4).ne')
  have hftc : ∫ ξ in ε..b, (ξ ^ 4)⁻¹ = (3 * ε ^ 3)⁻¹ - (3 * b ^ 3)⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]; ring
  have hle_M : K * ((3 * ε ^ 3)⁻¹ - (3 * b ^ 3)⁻¹) ≤ M := by
    rw [← hftc, intervalIntegral.integral_of_le hε_lt_b.le, ← integral_const_mul]
    exact (integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε_lt_b.le).mp
      (hint_inv.const_mul K)) hv_int.integrableOn hlower_ae).trans
      (setIntegral_le_integral hv_int (Eventually.of_forall fun _ ↦ sq_nonneg _))
  have hcube : (N + 2 : ℝ) ≤ (N + 2 : ℝ) ^ 3 := by
    have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hsq : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg (N : ℝ)
    have hcb : 0 ≤ (N : ℝ) ^ 3 := pow_nonneg h0 3
    linarith [show (N + 2 : ℝ) ^ 3 = (N : ℝ) ^ 3 + 6 * (N : ℝ) ^ 2 + 12 * (N : ℝ) + 8 by ring]
  have hε_eval : (3 * ε ^ 3)⁻¹ = (N + 2 : ℝ) ^ 3 / (3 * b ^ 3) := by
    dsimp only [ε]; field_simp [hb.ne']
  have hgt_M : M < K * ((3 * ε ^ 3)⁻¹ - (3 * b ^ 3)⁻¹) := by
    rw [hε_eval, inv_eq_one_div, ← sub_div]
    have h1 : (N + 1 : ℝ) / (3 * b ^ 3) ≤ ((N + 2 : ℝ) ^ 3 - 1) / (3 * b ^ 3) := by
      gcongr; linarith
    have hlt : max M 0 / K < (N + 1 : ℝ) / (3 * b ^ 3) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * b ^ 3)]; linarith
    rw [div_lt_iff₀' hK] at hlt
    exact (le_max_left M 0).trans_lt (hlt.trans_le (mul_le_mul_of_nonneg_left h1 hK.le))
  linarith

/-- **Dimension sharpness witness on `ℝ`**: there exists a nonzero Schwartz function `f : 𝓢(ℝ, ℂ)`
such that `f.toLp 2 volume` does not belong to the range of `euclideanLaplacian ℝ`. -/
theorem exists_schwartz_not_mem_range_euclideanLaplacian_real :
    ∃ f : 𝓢(ℝ, ℂ), f ≠ 0 ∧
      ¬ ∃ u : (euclideanLaplacian ℝ).domain, euclideanLaplacian ℝ u = f.toLp 2 volume := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : 𝓢(ℝ, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hf_apply (x : ℝ) : f x = (b x : ℂ) := rfl
  have hf_ne : f ≠ 0 := fun h0 ↦ one_ne_zero (α := ℂ) <| by
    have h1 : f 0 = 0 := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g 0) h0
    rw [hf_apply, b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] at h1
    exact_mod_cast h1
  have hF0 : 𝓕 f 0 ≠ 0 := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq,
      show (fun x : ℝ ↦ Real.fourierChar (-⟪x, (0 : ℝ)⟫_ℝ) • f x) = fun x : ℝ ↦ (b x : ℂ) by
        ext x; simp [hf_apply], integral_complex_ofReal, Complex.ofReal_ne_zero]
    have hb_int : Integrable b (volume : Measure ℝ) :=
      b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hIcc : ∫ x in Set.Icc (0 : ℝ) 1, b x = 1 := by
      have heq : Set.EqOn b (fun _ ↦ (1 : ℝ)) (Set.Icc 0 1) := fun x hx ↦
        b.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2)
      rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le zero_le_one, sub_zero]
    linarith [setIntegral_le_integral hb_int (Eventually.of_forall b.nonneg') (s := Set.Icc 0 1)]
  exact ⟨f, hf_ne, not_mem_range_euclideanLaplacian_real_of_fourier_zero_ne_zero hF0⟩

end EuclideanLaplacian

/-! ### 7. 1D truncated free Hamiltonian `(-Δ) P^{-Δ}([0, 1])` -/

section TruncatedFreeHamiltonian1D

/-- The 1D free Schrödinger Hamiltonian `freeHamiltonian ℝ` spectrally truncated to `[0, 1]` on
`Lp ℂ 2 (volume : Measure ℝ)`, i.e. `H₀ P^{H₀}([0, 1])`. -/
def truncatedFreeHamiltonian1D :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (freeHamiltonian ℝ).spectralTruncate isSelfAdjoint_freeHamiltonian (Set.Icc 0 1)
    measurableSet_Icc (Metric.isBounded_Icc 0 1)

theorem truncatedFreeHamiltonian1D_def :
    truncatedFreeHamiltonian1D =
      (freeHamiltonian ℝ).spectralTruncate isSelfAdjoint_freeHamiltonian (Set.Icc 0 1)
        measurableSet_Icc (Metric.isBounded_Icc 0 1) := (rfl)

/-- `truncatedFreeHamiltonian1D` is a bounded self-adjoint operator on `L²(ℝ)`. -/
theorem isSelfAdjoint_truncatedFreeHamiltonian1D : IsSelfAdjoint truncatedFreeHamiltonian1D :=
  LinearPMap.isSelfAdjoint_spectralTruncate isSelfAdjoint_freeHamiltonian measurableSet_Icc
    (Metric.isBounded_Icc 0 1)

/-- **Eigenvalue `0` on the full space `L²(ℝ)`**: there exists `ψ ≠ 0` in `L²(ℝ)` with
`truncatedFreeHamiltonian1D ψ = 0`. -/
theorem exists_ne_zero_truncatedFreeHamiltonian1D_eq_zero :
    ∃ ψ : Lp ℂ 2 (volume : Measure ℝ), ψ ≠ 0 ∧ truncatedFreeHamiltonian1D ψ = 0 := by
  set P := (freeHamiltonian ℝ).realSpectralPVM isSelfAdjoint_freeHamiltonian
  have hne : P.proj (Set.Ioi 1) measurableSet_Ioi ≠ 0 :=
    LinearPMap.realSpectralPVM_proj_ne_zero_of_isOpen isSelfAdjoint_freeHamiltonian isOpen_Ioi
      ⟨2, by norm_num, by
        rw [Set.mem_preimage, spectrum_freeHamiltonian]; exact ⟨2, by norm_num, rfl⟩⟩
  have hex : ∃ φ : Lp ℂ 2 (volume : Measure ℝ), P.proj (Set.Ioi 1) measurableSet_Ioi φ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (ContinuousLinearMap.ext hall)
  obtain ⟨φ, hφ⟩ := hex
  refine ⟨P.proj (Set.Ioi 1) measurableSet_Ioi φ, hφ, ?_⟩
  rw [truncatedFreeHamiltonian1D_def]
  refine LinearPMap.spectralTruncate_apply_of_proj_eq_zero isSelfAdjoint_freeHamiltonian
    measurableSet_Icc (Metric.isBounded_Icc 0 1) ?_
  have hdisj : Set.Icc (0 : ℝ) 1 ∩ Set.Ioi 1 = ∅ := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_empty_iff_false,
      iff_false, not_and]; intro hr1 hr2; linarith [hr1.2]
  rw [← mul_apply_eq_comp, P.proj_inter (Set.Icc 0 1) (Set.Ioi 1) measurableSet_Icc
      measurableSet_Ioi,
    P.proj_congr hdisj (measurableSet_Icc.inter measurableSet_Ioi) MeasurableSet.empty,
    P.proj_empty, zero_apply]

/-- The closed invariant spectral subspace `ran P^{-Δ}([0, 1])` of `Lp ℂ 2 (volume : Measure ℝ)`. -/
abbrev freeHamiltonian1DIccSubspace : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (((freeHamiltonian ℝ).realSpectralPVM isSelfAdjoint_freeHamiltonian).proj
    (Set.Icc 0 1) measurableSet_Icc).range

theorem freeHamiltonian1DIccSubspace_def :
    freeHamiltonian1DIccSubspace =
      (((freeHamiltonian ℝ).realSpectralPVM isSelfAdjoint_freeHamiltonian).proj
        (Set.Icc 0 1) measurableSet_Icc).range := (rfl)

/-- `freeHamiltonian1DIccSubspace` is a separable Hilbert space. -/
instance instSeparableSpaceFreeHamiltonian1DIccSubspace :
    TopologicalSpace.SeparableSpace freeHamiltonian1DIccSubspace := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

/-- `freeHamiltonian1DIccSubspace` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_freeHamiltonian1DIccSubspace :
    ¬ FiniteDimensional ℂ freeHamiltonian1DIccSubspace :=
  LinearPMap.not_finiteDimensional_range_proj_of_Ioo_subset_spectrum
    isSelfAdjoint_freeHamiltonian measurableSet_Icc zero_lt_one Set.Ioo_subset_Icc_self
    (fun r hr ↦ by rw [Set.mem_preimage, spectrum_freeHamiltonian]; exact ⟨r, hr.1.le, rfl⟩)

/-- The compression of `(-Δ) P^{-Δ}([0, 1])` to `freeHamiltonian1DIccSubspace = ran P^{-Δ}([0, 1])`.
-/
def compressedFreeHamiltonian1D :
    freeHamiltonian1DIccSubspace →L[ℂ] freeHamiltonian1DIccSubspace :=
  (freeHamiltonian ℝ).spectralTruncateRestrict isSelfAdjoint_freeHamiltonian (Set.Icc 0 1)
    measurableSet_Icc (Metric.isBounded_Icc 0 1)

theorem compressedFreeHamiltonian1D_def :
    compressedFreeHamiltonian1D =
      (freeHamiltonian ℝ).spectralTruncateRestrict isSelfAdjoint_freeHamiltonian (Set.Icc 0 1)
        measurableSet_Icc (Metric.isBounded_Icc 0 1) := (rfl)

@[simp, grind =]
theorem coe_compressedFreeHamiltonian1D_apply (ψ : freeHamiltonian1DIccSubspace) :
    (compressedFreeHamiltonian1D ψ : Lp ℂ 2 (volume : Measure ℝ)) =
      truncatedFreeHamiltonian1D (ψ : Lp ℂ 2 (volume : Measure ℝ)) := (rfl)

/-- `compressedFreeHamiltonian1D` is a bounded self-adjoint operator on
`freeHamiltonian1DIccSubspace`. -/
theorem isSelfAdjoint_compressedFreeHamiltonian1D : IsSelfAdjoint compressedFreeHamiltonian1D :=
  LinearPMap.isSelfAdjoint_spectralTruncateRestrict isSelfAdjoint_freeHamiltonian
    measurableSet_Icc (Metric.isBounded_Icc 0 1)

/-- **Purely absolutely continuous spectrum of `compressedFreeHamiltonian1D`** on
`ran P^{-Δ}([0, 1])`. -/
theorem absolutelyContinuousSubspace_compressedFreeHamiltonian1D_eq_top :
    (compressedFreeHamiltonian1D.realSpectralPVM
      isSelfAdjoint_compressedFreeHamiltonian1D).absolutelyContinuousSubspace = ⊤ :=
  LinearPMap.absolutelyContinuousSubspace_spectralTruncateRestrict_eq_top
    isSelfAdjoint_freeHamiltonian measurableSet_Icc (Metric.isBounded_Icc 0 1)
    (isPurelyAbsolutelyContinuousOn_freeHamiltonian (Set.Icc 0 1))

/-- `compressedFreeHamiltonian1D` has trivial pure-point subspace (zero eigenvalues). -/
theorem purePointSubspace_compressedFreeHamiltonian1D_eq_bot :
    (compressedFreeHamiltonian1D.realSpectralPVM
      isSelfAdjoint_compressedFreeHamiltonian1D).purePointSubspace = ⊥ := by
  set P := compressedFreeHamiltonian1D.realSpectralPVM isSelfAdjoint_compressedFreeHamiltonian1D
  have hc : P.continuousSubspace = ⊤ :=
    eq_top_iff.mpr (absolutelyContinuousSubspace_compressedFreeHamiltonian1D_eq_top.symm.le.trans
      P.absolutelyContinuousSubspace_le_continuousSubspace)
  rw [P.purePointSubspace_eq_continuousSubspace_orthogonal, hc, Submodule.top_orthogonal_eq_bot]

end TruncatedFreeHamiltonian1D

end MeasureTheory

end

end
