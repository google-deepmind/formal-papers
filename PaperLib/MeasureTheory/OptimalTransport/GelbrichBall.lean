module

public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Gelbrich Covariance Balls, Convexity–Compactness, and Closed-Form Trace Maximization

Reusable theory for Gelbrich covariance and mean–covariance balls on `EuclideanSpace ℝ ι`
and `Matrix ι ι ℝ` (finite index type `ι`), built directly on
`PaperLib.MeasureTheory.OptimalTransport.GaussianBures`,
`PaperLib.Analysis.Matrix.OrthogonalProcrustes`, `Mathlib.Analysis.Matrix.Spectrum`, and
`CFC.continuousOn_sqrt`:

1. **Gelbrich covariance and mean–covariance balls**: `gelbrichCovBall`,
   `gelbrichCovBallLowerBound`, and `gelbrichMeanCovBall` with membership, square-radius,
   center-inclusion, radius-monotonicity, and minimum-eigenvalue lower-bound APIs.
2. **Wasserstein projection**: `W_2` balls around `multivariateGaussian mhat Shat` project onto
   `gelbrichMeanCovBall mhat Shat r` (and `gelbrichCovBall Shat r` when centered), with exact
   Gaussian realization.
3. **Block-PSD variational characterization, convexity, trace bounds, and compactness**:
   exact semidefinite block representation of `TauCeti.gaussianWassersteinSq 0 0 S Shat`,
   yielding convexity, `√(tr S) ≤ √(tr Shat) + r` and entrywise bounds, closedness via continuity
   of `CFC.sqrt`, and compactness of all three Gelbrich balls.
4. **Closed-form linear trace maximization**: for `Shat.PosDef`, `0 < r`, and `P.PosSemidef`,
   spectral analysis of `(Shat * P ^ 2 * (γ • 1 - P)⁻¹ ^ 2).trace`, existence and uniqueness of
   `γ* > λ_max(P)`, closed-form maximizer
   `(γ* ^ 2) • ((γ* • 1 - P)⁻¹ * Shat * (γ* • 1 - P)⁻¹)`, optimality and uniqueness via
   `Kᵀ M K ≥ 0` (`K = [-A; I]`), and existence in `gelbrichCovBallLowerBound Shat r μ`.
5. **Diagonal bounds, 1D specialization, and `Fin 2` witnesses**: coordinatewise diagonal lower
   bound against `1`, exact 1D scalar specialization `|σ - σhat|`, and concrete non-vacuity and
   sharpness witnesses on `Fin 2`.

## Main declarations

- `gelbrichCovBall`, `gelbrichCovBall_def`, `mem_gelbrichCovBall_iff`,
  `mem_gelbrichCovBall_iff_sq_le`, `gelbrichCovBallLowerBound`, `gelbrichCovBallLowerBound_def`,
  `mem_gelbrichCovBallLowerBound_iff`, `mem_gelbrichCovBallLowerBound_iff_sq_le`,
  `gelbrichMeanCovBall`, `gelbrichMeanCovBall_def`, `mem_gelbrichMeanCovBall_iff`,
  `mem_gelbrichMeanCovBall_iff_sq_le`, `mem_gelbrichMeanCovBall_iff_comm`,
  `self_mem_gelbrichCovBall`, `self_mem_gelbrichCovBallLowerBound`, `self_mem_gelbrichMeanCovBall`,
  `gelbrichCovBall_mono_radius`, `gelbrichCovBallLowerBound_mono_radius`,
  `gelbrichCovBallLowerBound_anti_lowerBound`, `gelbrichMeanCovBall_mono_radius`,
  `gelbrichCovBall_eq_empty_of_neg`, `gelbrichMeanCovBall_eq_empty_of_neg`, `minEigenvalue`,
  `minEigenvalue_def`, `minEigenvalue_pos_of_posDef`, `algebraMap_minEigenvalue_le`,
  `posDef_exists_pos_algebraMap_le`, `mem_gelbrichMeanCovBall_of_wassersteinEDist_le`,
  `covMatrix_mem_gelbrichCovBall_of_wassersteinEDist_le`,
  `wassersteinEDist_multivariateGaussian_le_of_mem_gelbrichMeanCovBall`,
  `wassersteinEDist_multivariateGaussian_le_of_mem_gelbrichCovBall`,
  `wassersteinEDist_multivariateGaussian_le_iff_mem_gelbrichMeanCovBall`,
  `wassersteinEDist_multivariateGaussian_le_iff_mem_gelbrichCovBall`,
  `exists_posSemidef_fromBlocks_trace_eq_gaussianWassersteinSq`,
  `gaussianWassersteinSq_le_trace_of_posSemidef_fromBlocks`,
  `mem_gelbrichCovBall_iff_exists_posSemidef_fromBlocks`,
  `mem_gelbrichMeanCovBall_iff_exists_posSemidef_fromBlocks`, `convex_gelbrichCovBall`,
  `convex_gelbrichCovBallLowerBound`, `convex_gelbrichMeanCovBall`,
  `sq_sqrt_trace_sub_sqrt_trace_le_gaussianWassersteinSq`, `sqrt_trace_le_of_mem_gelbrichCovBall`,
  `trace_le_of_mem_gelbrichCovBall`, `abs_apply_le_of_mem_gelbrichCovBall`,
  `continuousOn_gaussianWassersteinSq_zero`, `isClosed_gelbrichCovBall`,
  `isClosed_gelbrichCovBallLowerBound`, `isClosed_gelbrichMeanCovBall`, `isCompact_gelbrichCovBall`,
  `isCompact_gelbrichCovBallLowerBound`, `isCompact_gelbrichMeanCovBall`, `maxEigenvalue`,
  `maxEigenvalue_def`, `maxEigenvalue_pos_of_posSemidef_ne_zero`, `dualObjective`,
  `dualObjective_def`, `dualObjective_eq_sum_eigenvalues`, `continuousOn_dualObjective`,
  `strictAntiOn_dualObjective`, `tendsto_dualObjective_nhdsGT`, `tendsto_dualObjective_atTop`,
  `existsUnique_dualParam`, `gelbrichDualParam`, `gelbrichDualParam_spec`, `gelbrichDualParam_gt`,
  `dualObjective_gelbrichDualParam`, `gelbrichDualParam_eq`, `gelbrichCandidate`,
  `gelbrichCandidate_def`, `gelbrichCandidate_posDef`,
  `gaussianWassersteinSq_gelbrichCandidate_eq_dualObjective`, `algebraMap_le_gelbrichCandidate`,
  `gelbrichCandidate_mem_gelbrichCovBall`, `gelbrichCandidate_mem_gelbrichCovBallLowerBound`,
  `trace_mul_le_trace_mul_gelbrichCandidate`, `trace_mul_eq_trace_mul_gelbrichCandidate_iff`,
  `isGreatest_trace_mul_gelbrichCovBall_of_ne_zero`, `trace_mul_le_of_eq_zero`,
  `exists_isGreatest_trace_mul_gelbrichCovBallLowerBound`, `diag_cfcSqrt_le_sqrt_diag`,
  `sum_sqrt_diag_sub_one_sq_le_gaussianWassersteinSq`, `gaussianWassersteinSq_fin_one`,
  `mem_gelbrichCovBall_fin_one_iff`, `gelbrichCovBall_one_fin_two_witness`,
  `gelbrichCovBall_linearMax_fin_two_witness`, `gelbrichCovBall_zero_nonunique_fin_two_witness`.

## References

* Alain Schöbi, Nicolas Lanzetti, Florian Dörfler, Raffaello D'Andrea, Antonio Terpin,
  *Distributionally Robust Linear Quadratic Gaussian Regulator with Stationary Distributions*,
  arXiv:2410.22826 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Matrix ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MatrixOrder

namespace MeasureTheory

/-! ### 1. Gelbrich Covariance Balls and Eigenvalue Lower Bounds -/

section GelbrichBallDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gelbrich covariance ball of radius `r` centered at `Shat`. -/
def gelbrichCovBall (Shat : Matrix ι ι ℝ) (r : ℝ) : Set (Matrix ι ι ℝ) :=
  {S | S.PosSemidef ∧ Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 S Shat) ≤ r}
theorem gelbrichCovBall_def (Shat : Matrix ι ι ℝ) (r : ℝ) : gelbrichCovBall Shat r =
    {S | S.PosSemidef ∧ Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 S Shat) ≤ r} := rfl
@[simp, grind =] theorem mem_gelbrichCovBall_iff {Shat : Matrix ι ι ℝ} {r : ℝ} {S : Matrix ι ι ℝ} :
    S ∈ gelbrichCovBall Shat r ↔
      S.PosSemidef ∧ Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 S Shat) ≤ r := Iff.rfl

/-- Gelbrich covariance ball intersected with the Loewner lower bound `μ • 1 ≤ S`. -/
def gelbrichCovBallLowerBound (Shat : Matrix ι ι ℝ) (r μ : ℝ) : Set (Matrix ι ι ℝ) :=
  {S ∈ gelbrichCovBall Shat r | algebraMap ℝ (Matrix ι ι ℝ) μ ≤ S}
theorem gelbrichCovBallLowerBound_def (Shat : Matrix ι ι ℝ) (r μ : ℝ) :
    gelbrichCovBallLowerBound Shat r μ =
      {S ∈ gelbrichCovBall Shat r | algebraMap ℝ (Matrix ι ι ℝ) μ ≤ S} := rfl
@[simp, grind =] theorem mem_gelbrichCovBallLowerBound_iff {Shat : Matrix ι ι ℝ} {r μ : ℝ}
    {S : Matrix ι ι ℝ} : S ∈ gelbrichCovBallLowerBound Shat r μ ↔
      S ∈ gelbrichCovBall Shat r ∧ algebraMap ℝ (Matrix ι ι ℝ) μ ≤ S := Iff.rfl

/-- Joint mean–covariance Gelbrich ball of radius `r` centered at `(mhat, Shat)`. -/
def gelbrichMeanCovBall (mhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ) (r : ℝ) :
    Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {p | p.2.PosSemidef ∧ Real.sqrt (TauCeti.gaussianWassersteinSq p.1 mhat p.2 Shat) ≤ r}
theorem gelbrichMeanCovBall_def (mhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ) (r : ℝ) :
    gelbrichMeanCovBall mhat Shat r =
      {p | p.2.PosSemidef ∧ Real.sqrt (TauCeti.gaussianWassersteinSq p.1 mhat p.2 Shat) ≤ r} :=
  rfl
@[simp, grind =] theorem mem_gelbrichMeanCovBall_iff {mhat : EuclideanSpace ℝ ι}
    {Shat : Matrix ι ι ℝ} {r : ℝ} {p : EuclideanSpace ℝ ι × Matrix ι ι ℝ} :
    p ∈ gelbrichMeanCovBall mhat Shat r ↔
      p.2.PosSemidef ∧ Real.sqrt (TauCeti.gaussianWassersteinSq p.1 mhat p.2 Shat) ≤ r := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma sqrt_le_iff_sq_le {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    Real.sqrt x ≤ r ↔ x ≤ r ^ 2 :=
  ⟨fun h ↦ by simpa [Real.sq_sqrt hx] using pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2,
    fun h ↦ Real.sqrt_le_iff.mpr ⟨hr, h⟩⟩
/-- Squared-distance characterization of `gelbrichCovBall` when `Shat` is PSD and `0 ≤ r`. -/
theorem mem_gelbrichCovBall_iff_sq_le {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) {S : Matrix ι ι ℝ} :
    S ∈ gelbrichCovBall Shat r ↔
      S.PosSemidef ∧ TauCeti.gaussianWassersteinSq 0 0 S Shat ≤ r ^ 2 := by
  rw [mem_gelbrichCovBall_iff, and_congr_right_iff]
  exact fun hS ↦ sqrt_le_iff_sq_le (gaussianWassersteinSq_nonneg_of_posSemidef hS hShat 0 0) hr
/-- Squared-distance characterization of `gelbrichCovBallLowerBound`. -/
theorem mem_gelbrichCovBallLowerBound_iff_sq_le {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) {μ : ℝ} {S : Matrix ι ι ℝ} :
    S ∈ gelbrichCovBallLowerBound Shat r μ ↔
      (S.PosSemidef ∧ TauCeti.gaussianWassersteinSq 0 0 S Shat ≤ r ^ 2) ∧
        algebraMap ℝ (Matrix ι ι ℝ) μ ≤ S := by
  rw [mem_gelbrichCovBallLowerBound_iff, mem_gelbrichCovBall_iff_sq_le hShat hr]
/-- Squared-distance characterization of `gelbrichMeanCovBall` when `Shat` is PSD and `0 ≤ r`. -/
theorem mem_gelbrichMeanCovBall_iff_sq_le {mhat : EuclideanSpace ℝ ι} {Shat : Matrix ι ι ℝ}
    (hShat : Shat.PosSemidef) {r : ℝ} (hr : 0 ≤ r) {p : EuclideanSpace ℝ ι × Matrix ι ι ℝ} :
    p ∈ gelbrichMeanCovBall mhat Shat r ↔
      p.2.PosSemidef ∧ TauCeti.gaussianWassersteinSq p.1 mhat p.2 Shat ≤ r ^ 2 := by
  rw [mem_gelbrichMeanCovBall_iff, and_congr_right_iff]
  exact fun hS ↦ sqrt_le_iff_sq_le (gaussianWassersteinSq_nonneg_of_posSemidef hS hShat p.1 mhat) hr
/-- Commuted-argument membership equivalence for `gelbrichMeanCovBall`. -/
theorem mem_gelbrichMeanCovBall_iff_comm {mhat : EuclideanSpace ℝ ι} {Shat : Matrix ι ι ℝ}
    (hShat : Shat.PosSemidef) {r : ℝ} {p : EuclideanSpace ℝ ι × Matrix ι ι ℝ} :
    p ∈ gelbrichMeanCovBall mhat Shat r ↔
      p.2.PosSemidef ∧ Real.sqrt (TauCeti.gaussianWassersteinSq mhat p.1 Shat p.2) ≤ r := by
  rw [mem_gelbrichMeanCovBall_iff, and_congr_right_iff]
  exact fun hS ↦ by rw [gaussianWassersteinSq_comm hS hShat]
/-- The center `Shat` belongs to `gelbrichCovBall Shat r` whenever `Shat.PosSemidef` and `0 ≤ r`. -/
theorem self_mem_gelbrichCovBall {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) : Shat ∈ gelbrichCovBall Shat r :=
  ⟨hShat, by simpa [gaussianWassersteinSq_self hShat] using hr⟩
/-- The center `Shat` belongs to `gelbrichCovBallLowerBound Shat r μ` when `μ • 1 ≤ Shat`. -/
theorem self_mem_gelbrichCovBallLowerBound {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) {μ : ℝ} (hμ : algebraMap ℝ (Matrix ι ι ℝ) μ ≤ Shat) :
    Shat ∈ gelbrichCovBallLowerBound Shat r μ := ⟨self_mem_gelbrichCovBall hShat hr, hμ⟩
/-- The center `(mhat, Shat)` belongs to `gelbrichMeanCovBall mhat Shat r`. -/
theorem self_mem_gelbrichMeanCovBall (mhat : EuclideanSpace ℝ ι) {Shat : Matrix ι ι ℝ}
    (hShat : Shat.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    (mhat, Shat) ∈ gelbrichMeanCovBall mhat Shat r :=
  ⟨hShat, by simpa [gaussianWassersteinSq_self hShat] using hr⟩

/-- Radius monotonicity for `gelbrichCovBall`. -/
theorem gelbrichCovBall_mono_radius (Shat : Matrix ι ι ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    gelbrichCovBall Shat r₁ ⊆ gelbrichCovBall Shat r₂ := fun _ hS ↦ ⟨hS.1, hS.2.trans hr⟩
/-- Radius monotonicity for `gelbrichCovBallLowerBound`. -/
theorem gelbrichCovBallLowerBound_mono_radius (Shat : Matrix ι ι ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (μ : ℝ) : gelbrichCovBallLowerBound Shat r₁ μ ⊆ gelbrichCovBallLowerBound Shat r₂ μ :=
  fun _ hS ↦ ⟨gelbrichCovBall_mono_radius Shat hr hS.1, hS.2⟩
/-- Antitonicity in the Loewner lower bound `μ` for `gelbrichCovBallLowerBound`. -/
theorem gelbrichCovBallLowerBound_anti_lowerBound (Shat : Matrix ι ι ℝ) (r : ℝ) {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) : gelbrichCovBallLowerBound Shat r μ₂ ⊆ gelbrichCovBallLowerBound Shat r μ₁ :=
  fun _ hS ↦ ⟨hS.1, (algebraMap_mono (Matrix ι ι ℝ) hμ).trans hS.2⟩
/-- Radius monotonicity for `gelbrichMeanCovBall`. -/
theorem gelbrichMeanCovBall_mono_radius (mhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    gelbrichMeanCovBall mhat Shat r₁ ⊆ gelbrichMeanCovBall mhat Shat r₂ :=
  fun _ hp ↦ ⟨hp.1, hp.2.trans hr⟩
/-- For negative radius, `gelbrichCovBall Shat r` is empty. -/
theorem gelbrichCovBall_eq_empty_of_neg (Shat : Matrix ι ι ℝ) {r : ℝ} (hr : r < 0) :
    gelbrichCovBall Shat r = ∅ := by ext S; simp [not_le_of_gt (hr.trans_le (Real.sqrt_nonneg _))]
/-- For negative radius, `gelbrichMeanCovBall mhat Shat r` is empty. -/
theorem gelbrichMeanCovBall_eq_empty_of_neg (mhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ)
    {r : ℝ} (hr : r < 0) : gelbrichMeanCovBall mhat Shat r = ∅ := by
  ext p; simp [not_le_of_gt (hr.trans_le (Real.sqrt_nonneg _))]

/-- Minimum eigenvalue of a Hermitian matrix on a nonempty finite index type. -/
def minEigenvalue [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hS.eigenvalues
theorem minEigenvalue_def [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    minEigenvalue hS = Finset.univ.inf' Finset.univ_nonempty hS.eigenvalues := rfl
theorem minEigenvalue_le [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (i : ι) :
    minEigenvalue hS ≤ hS.eigenvalues i := Finset.inf'_le hS.eigenvalues (Finset.mem_univ i)
/-- The minimum eigenvalue of a positive definite matrix is strictly positive. -/
theorem minEigenvalue_pos_of_posDef [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    0 < minEigenvalue hS.isHermitian :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hS.eigenvalues_pos i
/-- Every Hermitian matrix dominates `algebraMap ℝ (Matrix ι ι ℝ) (minEigenvalue hS)`. -/
theorem algebraMap_minEigenvalue_le [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    algebraMap ℝ (Matrix ι ι ℝ) (minEigenvalue hS) ≤ S := by
  rw [algebraMap_le_iff_le_spectrum (ha := hS.isSelfAdjoint), hS.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩; exact minEigenvalue_le hS i
/-- Every positive definite matrix dominates `algebraMap ℝ (Matrix ι ι ℝ) μ` for some `μ > 0`. -/
theorem posDef_exists_pos_algebraMap_le {Shat : Matrix ι ι ℝ} (hShat : Shat.PosDef) :
    ∃ μ > 0, algebraMap ℝ (Matrix ι ι ℝ) μ ≤ Shat := by
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [Matrix.le_iff, Subsingleton.elim (Shat - algebraMap ℝ (Matrix ι ι ℝ) 1) 0]
    exact PosSemidef.zero
  · exact ⟨minEigenvalue hShat.isHermitian, minEigenvalue_pos_of_posDef hShat,
      algebraMap_minEigenvalue_le hShat.isHermitian⟩
end GelbrichBallDefs

/-! ### 2. $W_2$ Projection onto Covariance and Mean–Covariance Gelbrich Balls -/

section WassersteinProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Mean–covariance $W_2$ projection**: any finite-second-moment probability measure within
`W_2`-distance `r` of `N(mhat, Shat)` has `(E[X], Cov(X)) ∈ gelbrichMeanCovBall mhat Shat r`. -/
theorem mem_gelbrichMeanCovBall_of_wassersteinEDist_le {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) {mhat : EuclideanSpace ℝ ι}
    {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef) {r : ℝ} (hr : 0 ≤ r)
    (hW : TauCeti.wassersteinEDist 2 P (multivariateGaussian mhat Shat) ≤ ENNReal.ofReal r) :
    (∫ x, x ∂P, TauCeti.covMatrix P) ∈ gelbrichMeanCovBall mhat Shat r := by
  refine ⟨TauCeti.posSemidef_covMatrix P hP, ?_⟩
  have hgel := gelbrich_sqrt_le_wassersteinEDist (μ := P) (ν := multivariateGaussian mhat Shat)
    hP ProbabilityTheory.IsGaussian.memLp_two_id
  rw [integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian _ hShat]
    at hgel
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp (hgel.trans hW)

/-- **Centered covariance $W_2$ projection**: any centered finite-second-moment probability measure
within `W_2`-distance `r` of `N(0, Shat)` has `Cov(X) ∈ gelbrichCovBall Shat r`. -/
theorem covMatrix_mem_gelbrichCovBall_of_wassersteinEDist_le {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hm : ∫ x, x ∂P = 0)
    {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef) {r : ℝ} (hr : 0 ≤ r)
    (hW : TauCeti.wassersteinEDist 2 P (multivariateGaussian 0 Shat) ≤ ENNReal.ofReal r) :
    TauCeti.covMatrix P ∈ gelbrichCovBall Shat r := by
  have hmem := mem_gelbrichMeanCovBall_of_wassersteinEDist_le hP hShat hr hW
  rw [mem_gelbrichMeanCovBall_iff, hm] at hmem; exact ⟨hmem.1, hmem.2⟩

/-- **Gaussian realization in mean–covariance Gelbrich balls**. -/
theorem wassersteinEDist_multivariateGaussian_le_of_mem_gelbrichMeanCovBall
    {mhat : EuclideanSpace ℝ ι} {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef) {r : ℝ}
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hp : (m, S) ∈ gelbrichMeanCovBall mhat Shat r) :
    ∫ x, x ∂multivariateGaussian m S = m ∧ TauCeti.covMatrix (multivariateGaussian m S) = S ∧
      TauCeti.wassersteinEDist 2 (multivariateGaussian m S)
        (multivariateGaussian mhat Shat) ≤ ENNReal.ofReal r := by
  rw [mem_gelbrichMeanCovBall_iff] at hp
  refine ⟨integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian m hp.1, ?_⟩
  rw [wassersteinEDist_two_multivariateGaussian_of_posSemidef hp.1 hShat m mhat]
  exact ENNReal.ofReal_le_ofReal hp.2

/-- **Gaussian realization in covariance Gelbrich balls**. -/
theorem wassersteinEDist_multivariateGaussian_le_of_mem_gelbrichCovBall
    {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef) {r : ℝ} {S : Matrix ι ι ℝ}
    (hS : S ∈ gelbrichCovBall Shat r) :
    ∫ x, x ∂multivariateGaussian 0 S = 0 ∧ TauCeti.covMatrix (multivariateGaussian 0 S) = S ∧
      TauCeti.wassersteinEDist 2 (multivariateGaussian 0 S)
        (multivariateGaussian 0 Shat) ≤ ENNReal.ofReal r :=
  wassersteinEDist_multivariateGaussian_le_of_mem_gelbrichMeanCovBall hShat ⟨hS.1, hS.2⟩

/-- Exact `W_2` characterization of `gelbrichMeanCovBall` on Gaussian measures. -/
theorem wassersteinEDist_multivariateGaussian_le_iff_mem_gelbrichMeanCovBall
    {mhat : EuclideanSpace ℝ ι} {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian m S) (multivariateGaussian mhat Shat) ≤
        ENNReal.ofReal r ↔ (m, S) ∈ gelbrichMeanCovBall mhat Shat r := by
  rw [wassersteinEDist_two_multivariateGaussian_of_posSemidef hS hShat m mhat,
    ENNReal.ofReal_le_ofReal_iff hr, mem_gelbrichMeanCovBall_iff]
  exact ⟨fun h ↦ ⟨hS, h⟩, fun h ↦ h.2⟩

/-- Exact `W_2` characterization of `gelbrichCovBall` on centered Gaussian measures. -/
theorem wassersteinEDist_multivariateGaussian_le_iff_mem_gelbrichCovBall
    {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef) {r : ℝ} (hr : 0 ≤ r)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian 0 S) (multivariateGaussian 0 Shat) ≤
        ENNReal.ofReal r ↔ S ∈ gelbrichCovBall Shat r := by
  simpa using wassersteinEDist_multivariateGaussian_le_iff_mem_gelbrichMeanCovBall
    (mhat := 0) hShat hr 0 hS

end WassersteinProjection

/-! ### 3. Block-PSD Characterization, Convexity, Trace Bounds, and Compactness -/

section ConvexityAndCompactness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Block-PSD attainment**: for PSD `S` and `Shat`, there exists a cross-covariance `C` making
`fromBlocks S C Cᵀ Shat` PSD and attaining
`(S + Shat - C - Cᵀ).trace = TauCeti.gaussianWassersteinSq 0 0 S Shat`. -/
theorem exists_posSemidef_fromBlocks_trace_eq_gaussianWassersteinSq
    {S Shat : Matrix ι ι ℝ} (hS : S.PosSemidef) (hShat : Shat.PosSemidef) :
    ∃ C : Matrix ι ι ℝ, (Matrix.fromBlocks S C Cᵀ Shat).PosSemidef ∧
      (S + Shat - C - Cᵀ).trace = TauCeti.gaussianWassersteinSq 0 0 S Shat := by
  let L := CFC.sqrt S; let M := CFC.sqrt Shat
  have hL : L * Lᵀ = S := hS.sqrt_mul_transpose_sqrt
  have hM : M * Mᵀ = Shat := hShat.sqrt_mul_transpose_sqrt
  obtain ⟨Q, hQ, hQmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
  let π := gaussianOrthogonalCoupling (0 : EuclideanSpace ℝ ι) 0 L M Q
  have hπ : TauCeti.IsCoupling π (multivariateGaussian 0 S) (multivariateGaussian 0 Shat) := by
    simpa only [hL, hM] using isCoupling_gaussianOrthogonalCoupling 0 0 L M hQ
  let C := crossCovMatrix π Prod.fst Prod.snd
  have hblk := posSemidef_fromBlocks_covMatrix_of_isCoupling hπ
    ProbabilityTheory.IsGaussian.memLp_two_id ProbabilityTheory.IsGaussian.memLp_two_id
  rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hS,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hShat] at hblk
  refine ⟨C, hblk, ?_⟩
  have heq : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = TauCeti.gaussianWassersteinSq 0 0 S Shat := by
    open scoped Matrix.Norms.Frobenius in
    rw [integral_norm_sub_sq_gaussianOrthogonalCoupling 0 0 L M hQ, sub_self, norm_zero,
      zero_pow two_ne_zero, zero_add, Matrix.frobenius_sub_mul_sq_eq L M hQ,
      (Matrix.mem_traceMaximizerSet_iff.mp hQmax).2,
      ← Matrix.gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm, hL, hM]
  have hiff := gelbrich_eq_integral_norm_sub_sq_iff hπ
    ProbabilityTheory.IsGaussian.memLp_two_id ProbabilityTheory.IsGaussian.memLp_two_id
  rw [integral_id_multivariateGaussian, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hS,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hShat] at hiff
  have htr : C.trace = (CFC.sqrt (CFC.sqrt S * Shat * CFC.sqrt S)).trace := hiff.mp heq
  rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_transpose, htr]; ring

/-- **Block-PSD lower bound**: for any `C` with `fromBlocks S C Cᵀ Shat` PSD,
`gaussianWassersteinSq 0 0 S Shat ≤ (S + Shat - C - Cᵀ).trace`. -/
theorem gaussianWassersteinSq_le_trace_of_posSemidef_fromBlocks
    {S C Shat : Matrix ι ι ℝ} (hblk : (Matrix.fromBlocks S C Cᵀ Shat).PosSemidef) :
    TauCeti.gaussianWassersteinSq 0 0 S Shat ≤ (S + Shat - C - Cᵀ).trace := by
  have htr := (le_abs_self C.trace).trans (abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hblk)
  rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_transpose]; linarith

/-- Semidefinite variational characterization of `gelbrichCovBall`. -/
theorem mem_gelbrichCovBall_iff_exists_posSemidef_fromBlocks {Shat : Matrix ι ι ℝ}
    (hShat : Shat.PosSemidef) {r : ℝ} (hr : 0 ≤ r) {S : Matrix ι ι ℝ} :
    S ∈ gelbrichCovBall Shat r ↔ S.PosSemidef ∧ ∃ C : Matrix ι ι ℝ,
      (Matrix.fromBlocks S C Cᵀ Shat).PosSemidef ∧ (S + Shat - C - Cᵀ).trace ≤ r ^ 2 := by
  rw [mem_gelbrichCovBall_iff_sq_le hShat hr]
  refine ⟨fun ⟨hS, hle⟩ ↦ ?_, fun ⟨hS, C, hblk, hle⟩ ↦
    ⟨hS, (gaussianWassersteinSq_le_trace_of_posSemidef_fromBlocks hblk).trans hle⟩⟩
  obtain ⟨C, hblk, heq⟩ := exists_posSemidef_fromBlocks_trace_eq_gaussianWassersteinSq hS hShat
  exact ⟨hS, C, hblk, heq.trans_le hle⟩

private lemma gaussianWassersteinSq_mean_split (m mhat : EuclideanSpace ℝ ι)
    (S Shat : Matrix ι ι ℝ) : TauCeti.gaussianWassersteinSq m mhat S Shat =
      ‖m - mhat‖ ^ 2 + TauCeti.gaussianWassersteinSq 0 0 S Shat := by
  simp only [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  ring

/-- Semidefinite variational characterization of `gelbrichMeanCovBall`. -/
theorem mem_gelbrichMeanCovBall_iff_exists_posSemidef_fromBlocks {mhat : EuclideanSpace ℝ ι}
    {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef) {r : ℝ} (hr : 0 ≤ r)
    {p : EuclideanSpace ℝ ι × Matrix ι ι ℝ} :
    p ∈ gelbrichMeanCovBall mhat Shat r ↔ p.2.PosSemidef ∧ ∃ C : Matrix ι ι ℝ,
      (Matrix.fromBlocks p.2 C Cᵀ Shat).PosSemidef ∧
        ‖p.1 - mhat‖ ^ 2 + (p.2 + Shat - C - Cᵀ).trace ≤ r ^ 2 := by
  rw [mem_gelbrichMeanCovBall_iff_sq_le hShat hr, gaussianWassersteinSq_mean_split]
  refine ⟨fun ⟨hS, hle⟩ ↦ ?_, fun ⟨hS, C, hblk, hle⟩ ↦
    ⟨hS, by linarith [gaussianWassersteinSq_le_trace_of_posSemidef_fromBlocks hblk]⟩⟩
  obtain ⟨C, hblk, heq⟩ := exists_posSemidef_fromBlocks_trace_eq_gaussianWassersteinSq hS hShat
  exact ⟨hS, C, hblk, by linarith⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma fromBlocks_convex_comb {S₁ C₁ S₂ C₂ Shat : Matrix ι ι ℝ} {a b : ℝ}
    (hab : a + b = 1) :
    Matrix.fromBlocks (a • S₁ + b • S₂) (a • C₁ + b • C₂) (a • C₁ + b • C₂)ᵀ Shat =
      a • Matrix.fromBlocks S₁ C₁ C₁ᵀ Shat + b • Matrix.fromBlocks S₂ C₂ C₂ᵀ Shat := by
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
    ← add_smul, hab, one_smul, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul]

omit [DecidableEq ι] in
private lemma trace_convex_comb {S₁ C₁ S₂ C₂ Shat : Matrix ι ι ℝ} {a b : ℝ} (hab : a + b = 1) :
    ((a • S₁ + b • S₂) + Shat - (a • C₁ + b • C₂) - (a • C₁ + b • C₂)ᵀ).trace =
      a * (S₁ + Shat - C₁ - C₁ᵀ).trace + b * (S₂ + Shat - C₂ - C₂ᵀ).trace := by
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_transpose,
    smul_eq_mul]
  nth_rw 1 [← one_mul Shat.trace]; rw [← hab]; ring

/-- **Convexity of the Gelbrich covariance ball** `gelbrichCovBall Shat r`. -/
theorem convex_gelbrichCovBall {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef) (r : ℝ) :
    Convex ℝ (gelbrichCovBall Shat r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [gelbrichCovBall_eq_empty_of_neg Shat hr]; exact convex_empty
  · intro S₁ hS₁ S₂ hS₂ a b ha hb hab
    rw [mem_gelbrichCovBall_iff_exists_posSemidef_fromBlocks hShat hr] at hS₁ hS₂ ⊢
    obtain ⟨h1, C₁, hblk₁, htr₁⟩ := hS₁; obtain ⟨h2, C₂, hblk₂, htr₂⟩ := hS₂
    refine ⟨(h1.smul ha).add (h2.smul hb), a • C₁ + b • C₂, ?_, ?_⟩
    · rw [fromBlocks_convex_comb hab]; exact (hblk₁.smul ha).add (hblk₂.smul hb)
    · rw [trace_convex_comb hab]; nlinarith

/-- **Convexity of `gelbrichCovBallLowerBound Shat r μ`**. -/
theorem convex_gelbrichCovBallLowerBound {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    (r μ : ℝ) : Convex ℝ (gelbrichCovBallLowerBound Shat r μ) := by
  have hIci : Convex ℝ {S : Matrix ι ι ℝ | algebraMap ℝ (Matrix ι ι ℝ) μ ≤ S} := by
    intro S₁ hS₁ S₂ hS₂ a b ha hb hab
    rw [Set.mem_ofPred_eq, Matrix.le_iff] at hS₁ hS₂ ⊢
    have heq : (a • S₁ + b • S₂) - algebraMap ℝ (Matrix ι ι ℝ) μ =
        a • (S₁ - algebraMap ℝ (Matrix ι ι ℝ) μ) + b • (S₂ - algebraMap ℝ (Matrix ι ι ℝ) μ) := by
      calc (a • S₁ + b • S₂) - algebraMap ℝ (Matrix ι ι ℝ) μ
          = (a • S₁ + b • S₂) - (a + b) • algebraMap ℝ (Matrix ι ι ℝ) μ := by rw [hab, one_smul]
        _ = _ := by module
    rw [heq]; exact (hS₁.smul ha).add (hS₂.smul hb)
  exact (convex_gelbrichCovBall hShat r).inter hIci

/-- **Convexity of the joint mean–covariance Gelbrich ball** `gelbrichMeanCovBall mhat Shat r`. -/
theorem convex_gelbrichMeanCovBall (mhat : EuclideanSpace ℝ ι) {Shat : Matrix ι ι ℝ}
    (hShat : Shat.PosSemidef) (r : ℝ) : Convex ℝ (gelbrichMeanCovBall mhat Shat r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [gelbrichMeanCovBall_eq_empty_of_neg mhat Shat hr]; exact convex_empty
  · rintro ⟨m₁, S₁⟩ hp₁ ⟨m₂, S₂⟩ hp₂ a b ha hb hab
    rw [mem_gelbrichMeanCovBall_iff_exists_posSemidef_fromBlocks hShat hr] at hp₁ hp₂ ⊢
    simp only [Prod.smul_mk, Prod.mk_add_mk]; dsimp only at hp₁ hp₂ ⊢
    obtain ⟨h1, C₁, hblk₁, htr₁⟩ := hp₁; obtain ⟨h2, C₂, hblk₂, htr₂⟩ := hp₂
    refine ⟨(h1.smul ha).add (h2.smul hb), a • C₁ + b • C₂, ?_, ?_⟩
    · rw [fromBlocks_convex_comb hab]; exact (hblk₁.smul ha).add (hblk₂.smul hb)
    · have hm_sq : ‖(a • m₁ + b • m₂) - mhat‖ ^ 2 ≤
          a * ‖m₁ - mhat‖ ^ 2 + b * ‖m₂ - mhat‖ ^ 2 := by
        have hdiff : (a • m₁ + b • m₂) - mhat = a • (m₁ - mhat) + b • (m₂ - mhat) := by
          calc (a • m₁ + b • m₂) - mhat
              = (a • m₁ + b • m₂) - (a + b) • mhat := by rw [hab, one_smul]
            _ = _ := by module
        have htri : ‖a • (m₁ - mhat) + b • (m₂ - mhat)‖ ≤ a * ‖m₁ - mhat‖ + b * ‖m₂ - mhat‖ :=
          (norm_add_le _ _).trans_eq (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
        have hsq : ‖(a • m₁ + b • m₂) - mhat‖ ^ 2 ≤ (a * ‖m₁ - mhat‖ + b * ‖m₂ - mhat‖) ^ 2 := by
          rw [hdiff]; exact pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hgap : (a + b) * (a * ‖m₁ - mhat‖ ^ 2 + b * ‖m₂ - mhat‖ ^ 2) -
            (a * ‖m₁ - mhat‖ + b * ‖m₂ - mhat‖) ^ 2 =
            a * b * (‖m₁ - mhat‖ - ‖m₂ - mhat‖) ^ 2 := by ring
        rw [hab, one_mul] at hgap
        linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖m₁ - mhat‖ - ‖m₂ - mhat‖))]
      rw [trace_convex_comb hab]; nlinarith

/-- Trace lower bound on the squared Bures–Gelbrich distance:
`(√(tr S) - √(tr Shat)) ^ 2 ≤ gaussianWassersteinSq 0 0 S Shat`. -/
theorem sq_sqrt_trace_sub_sqrt_trace_le_gaussianWassersteinSq
    {S Shat : Matrix ι ι ℝ} (hS : S.PosSemidef) (hShat : Shat.PosSemidef) :
    (Real.sqrt S.trace - Real.sqrt Shat.trace) ^ 2 ≤
      TauCeti.gaussianWassersteinSq 0 0 S Shat := by
  let L := CFC.sqrt S; let M := CFC.sqrt Shat
  have hL : L * Lᵀ = S := hS.sqrt_mul_transpose_sqrt
  have hM : M * Mᵀ = Shat := hShat.sqrt_mul_transpose_sqrt
  have hLtL : Lᵀ * L = S := by
    rw [show Lᵀ = L from (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hMtM : Mᵀ * M = Shat := by
    rw [show Mᵀ = M from (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Shat)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Shat hShat.nonneg
  obtain ⟨Q, hQ, hQmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
  open scoped Matrix.Norms.Frobenius in
  have hLfrob : ‖L‖ ^ 2 = S.trace := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hLtL]
  open scoped Matrix.Norms.Frobenius in
  have hMfrob : ‖M‖ ^ 2 = Shat.trace := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hMtM]
  have hcs : (Lᵀ * M * Q).trace ≤ Real.sqrt S.trace * Real.sqrt Shat.trace := by
    open scoped Matrix.Norms.Frobenius in
    have hnormMQ : ‖M * Q‖ = Real.sqrt Shat.trace := by
      have hsq : ‖M * Q‖ ^ 2 = Shat.trace := by
        rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_mul,
          Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M, hMtM, ← Matrix.mul_assoc,
          Matrix.trace_mul_cycle, mul_eq_one_comm.mp hQ, Matrix.one_mul]
      rw [← hsq, Real.sqrt_sq (norm_nonneg (M * Q))]
    rw [Matrix.mul_assoc, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    calc ⟪L, M * Q⟫_ℝ ≤ |⟪L, M * Q⟫_ℝ| := le_abs_self _
      _ ≤ ‖L‖ * ‖M * Q‖ := abs_real_inner_le_norm L (M * Q)
      _ = Real.sqrt S.trace * Real.sqrt Shat.trace := by
          rw [← hLfrob, Real.sqrt_sq (norm_nonneg L), hnormMQ]
  have hbw : TauCeti.gaussianWassersteinSq 0 0 S Shat =
      S.trace + Shat.trace - 2 * (Lᵀ * M * Q).trace := by
    open scoped Matrix.Norms.Frobenius in
    rw [← hL, ← hM, Matrix.gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm,
      hL, hM, hLfrob, hMfrob, (Matrix.mem_traceMaximizerSet_iff.mp hQmax).2.symm]
  rw [hbw, sub_sq, Real.sq_sqrt hS.trace_nonneg, Real.sq_sqrt hShat.trace_nonneg]; linarith

/-- Trace square-root upper bound on `gelbrichCovBall`: `√(tr S) ≤ √(tr Shat) + r`. -/
theorem sqrt_trace_le_of_mem_gelbrichCovBall {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    {r : ℝ} {S : Matrix ι ι ℝ} (hS : S ∈ gelbrichCovBall Shat r) :
    Real.sqrt S.trace ≤ Real.sqrt Shat.trace + r := by
  have hr : 0 ≤ r := (Real.sqrt_nonneg _).trans hS.2
  have hsq : (Real.sqrt S.trace - Real.sqrt Shat.trace) ^ 2 ≤ r ^ 2 :=
    (sq_sqrt_trace_sub_sqrt_trace_le_gaussianWassersteinSq hS.1 hShat).trans
      ((mem_gelbrichCovBall_iff_sq_le hShat hr).mp hS).2
  have habs : |Real.sqrt S.trace - Real.sqrt Shat.trace| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_iff]; exact ⟨hr, hsq⟩
  linarith [(le_abs_self _).trans habs]

/-- Trace upper bound on `gelbrichCovBall`: `tr S ≤ (√(tr Shat) + r) ^ 2`. -/
theorem trace_le_of_mem_gelbrichCovBall {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    {r : ℝ} {S : Matrix ι ι ℝ} (hS : S ∈ gelbrichCovBall Shat r) :
    S.trace ≤ (Real.sqrt Shat.trace + r) ^ 2 := by
  have hsq :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_trace_le_of_mem_gelbrichCovBall hShat hS) 2
  rwa [Real.sq_sqrt hS.1.trace_nonneg] at hsq

/-- Uniform entrywise bound on `gelbrichCovBall`: `|S i j| ≤ (√(tr Shat) + r) ^ 2`. -/
theorem abs_apply_le_of_mem_gelbrichCovBall {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    {r : ℝ} {S : Matrix ι ι ℝ} (hS : S ∈ gelbrichCovBall Shat r) (i j : ι) :
    |S i j| ≤ (Real.sqrt Shat.trace + r) ^ 2 := by
  have htr := trace_le_of_mem_gelbrichCovBall hShat hS
  have hdiag (k : ι) : ‖S k k‖ ≤ (Real.sqrt Shat.trace + r) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hS.1.diag_nonneg]
    exact (Finset.single_le_sum (fun t _ ↦ hS.1.diag_nonneg (i := t)) (Finset.mem_univ k)).trans htr
  simpa only [Real.norm_eq_abs] using hS.1.norm_le_of_norm_apply_self_le hdiag i j

/-- Continuity of `S ↦ gaussianWassersteinSq 0 0 S Shat` on `{S | S.PosSemidef}`. -/
theorem continuousOn_gaussianWassersteinSq_zero {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef) :
    ContinuousOn (fun S : Matrix ι ι ℝ ↦ TauCeti.gaussianWassersteinSq 0 0 S Shat)
      {S | S.PosSemidef} := by
  have hsqrt : ContinuousOn (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {S | 0 ≤ S} := by
    open scoped Matrix.Norms.L2Operator in
    let _instAlg := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℝ)
    exact CFC.continuousOn_sqrt
  have hsqrt_psd : ContinuousOn (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {S | S.PosSemidef} := by
    simpa only [Matrix.nonneg_iff_posSemidef] using hsqrt
  have hsand : ContinuousOn
      (fun S : Matrix ι ι ℝ ↦ CFC.sqrt (CFC.sqrt S * Shat * CFC.sqrt S)) {S | S.PosSemidef} := by
    refine hsqrt.comp ((hsqrt_psd.mul continuousOn_const).mul hsqrt_psd) fun S _ ↦ ?_
    change 0 ≤ CFC.sqrt S * Shat * CFC.sqrt S; rw [Matrix.nonneg_iff_posSemidef]
    have hRh : (CFC.sqrt S)ᴴ = CFC.sqrt S :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    simpa only [hRh] using hShat.mul_mul_conjTranspose_same (CFC.sqrt S)
  have htrace : Continuous (Matrix.trace : Matrix ι ι ℝ → ℝ) := by
    unfold Matrix.trace Matrix.diag; fun_prop
  simp_rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  exact ((htrace.continuousOn.add continuousOn_const).sub
    (continuousOn_const.mul (htrace.comp_continuousOn hsand)))

omit [Fintype ι] [DecidableEq ι] in
private lemma isClosed_setOf_posSemidef : IsClosed {S : Matrix ι ι ℝ | S.PosSemidef} := by
  convert (isClosed_Ici : IsClosed (Set.Ici (0 : Matrix ι ι ℝ))) using 1
  ext S; exact Matrix.nonneg_iff_posSemidef.symm

/-- `gelbrichCovBall Shat r` is closed whenever `Shat.PosSemidef`. -/
theorem isClosed_gelbrichCovBall {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef) (r : ℝ) :
    IsClosed (gelbrichCovBall Shat r) := by
  have hcont :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_gaussianWassersteinSq_zero hShat)
  rw [show gelbrichCovBall Shat r = {S : Matrix ι ι ℝ | S.PosSemidef} ∩
      (fun S ↦ Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 S Shat)) ⁻¹' Set.Iic r by
    ext S; simp [gelbrichCovBall]]
  exact hcont.preimage_isClosed_of_isClosed isClosed_setOf_posSemidef isClosed_Iic

/-- `gelbrichCovBallLowerBound Shat r μ` is closed whenever `Shat.PosSemidef`. -/
theorem isClosed_gelbrichCovBallLowerBound {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    (r μ : ℝ) : IsClosed (gelbrichCovBallLowerBound Shat r μ) :=
  (isClosed_gelbrichCovBall hShat r).inter isClosed_Ici

/-- `gelbrichMeanCovBall mhat Shat r` is closed whenever `Shat.PosSemidef`. -/
theorem isClosed_gelbrichMeanCovBall (mhat : EuclideanSpace ℝ ι) {Shat : Matrix ι ι ℝ}
    (hShat : Shat.PosSemidef) (r : ℝ) : IsClosed (gelbrichMeanCovBall mhat Shat r) := by
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦
      Real.sqrt (TauCeti.gaussianWassersteinSq p.1 mhat p.2 Shat))
      (Set.univ ×ˢ {S : Matrix ι ι ℝ | S.PosSemidef}) := by
    rw [show (fun p : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦
        Real.sqrt (TauCeti.gaussianWassersteinSq p.1 mhat p.2 Shat)) =
        fun p ↦ Real.sqrt (‖p.1 - mhat‖ ^ 2 + TauCeti.gaussianWassersteinSq 0 0 p.2 Shat) by
      ext p; rw [gaussianWassersteinSq_mean_split]]
    exact Real.continuous_sqrt.comp_continuousOn (ContinuousOn.add
      ((continuous_fst.sub continuous_const).norm.pow 2).continuousOn
      ((continuousOn_gaussianWassersteinSq_zero hShat).comp continuousOn_snd fun _ h ↦ h.2))
  rw [show gelbrichMeanCovBall mhat Shat r = (Set.univ ×ˢ {S : Matrix ι ι ℝ | S.PosSemidef}) ∩
      (fun p : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦
        Real.sqrt (TauCeti.gaussianWassersteinSq p.1 mhat p.2 Shat)) ⁻¹' Set.Iic r by
    ext p; simp [gelbrichMeanCovBall]]
  exact hcont.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_setOf_posSemidef)
    isClosed_Iic

/-- **Compactness of the Gelbrich covariance ball** `gelbrichCovBall Shat r`. -/
theorem isCompact_gelbrichCovBall {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef) (r : ℝ) :
    IsCompact (gelbrichCovBall Shat r) := by
  let B : ℝ := (Real.sqrt Shat.trace + r) ^ 2
  have hbox : IsCompact (Set.univ.pi fun _ : ι ↦ Set.univ.pi fun _ : ι ↦ Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset (isClosed_gelbrichCovBall hShat r) fun S hS i _ j _ ↦
    abs_le.mp (abs_apply_le_of_mem_gelbrichCovBall hShat hS i j)

/-- **Compactness of `gelbrichCovBallLowerBound Shat r μ`**. -/
theorem isCompact_gelbrichCovBallLowerBound {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    (r μ : ℝ) : IsCompact (gelbrichCovBallLowerBound Shat r μ) :=
  (isCompact_gelbrichCovBall hShat r).inter_right isClosed_Ici

/-- **Compactness of the joint mean–covariance Gelbrich ball** `gelbrichMeanCovBall mhat Shat r`. -/
theorem isCompact_gelbrichMeanCovBall (mhat : EuclideanSpace ℝ ι) {Shat : Matrix ι ι ℝ}
    (hShat : Shat.PosSemidef) (r : ℝ) : IsCompact (gelbrichMeanCovBall mhat Shat r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [gelbrichMeanCovBall_eq_empty_of_neg mhat Shat hr]; exact isCompact_empty
  have hprod : IsCompact (Metric.closedBall mhat r ×ˢ gelbrichCovBall Shat r) :=
    (isCompact_closedBall mhat r).prod (isCompact_gelbrichCovBall hShat r)
  refine hprod.of_isClosed_subset (isClosed_gelbrichMeanCovBall mhat hShat r) fun p hp ↦ ?_
  have hsq := ((mem_gelbrichMeanCovBall_iff_sq_le hShat hr).mp hp).2
  rw [gaussianWassersteinSq_mean_split] at hsq
  have hnn := gaussianWassersteinSq_nonneg_of_posSemidef hp.1 hShat 0 0
  refine ⟨?_, (mem_gelbrichCovBall_iff_sq_le hShat hr).mpr
    ⟨hp.1, by linarith [sq_nonneg ‖p.1 - mhat‖]⟩⟩
  rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_sq_le_sq (by linarith) hr

end ConvexityAndCompactness

/-! ### 4. Closed-Form Linear Trace Maximization (Nguyen et al. Prop. A.4(ii)–(iii)) -/

section LinearTraceMaximization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Maximum eigenvalue of a Hermitian matrix on a nonempty finite index type. -/
def maxEigenvalue [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues
theorem maxEigenvalue_def [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    maxEigenvalue hA = Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues := rfl
theorem le_maxEigenvalue [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    hA.eigenvalues i ≤ maxEigenvalue hA := Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)
theorem exists_eigenvalues_eq_maxEigenvalue [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ i : ι, hA.eigenvalues i = maxEigenvalue hA := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  exact ⟨i, hi.symm⟩
/-- For a nonzero positive semidefinite matrix `P`, `maxEigenvalue hP.isHermitian > 0`. -/
theorem maxEigenvalue_pos_of_posSemidef_ne_zero [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hPne : P ≠ 0) : 0 < maxEigenvalue hP.isHermitian := by
  have hne : hP.isHermitian.eigenvalues ≠ 0 := by rwa [Ne, hP.isHermitian.eigenvalues_eq_zero_iff]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact (lt_of_le_of_ne (hP.eigenvalues_nonneg i) (Ne.symm hi)).trans_le
    (le_maxEigenvalue hP.isHermitian i)

/-- Scalar dual objective `γ ↦ (Shat * P ^ 2 * (γ • 1 - P)⁻¹ ^ 2).trace` for `γ > λ_max(P)`. -/
def dualObjective (Shat P : Matrix ι ι ℝ) (γ : ℝ) : ℝ := (Shat * P ^ 2 * (γ • 1 - P)⁻¹ ^ 2).trace
theorem dualObjective_def (Shat P : Matrix ι ι ℝ) (γ : ℝ) :
    dualObjective Shat P γ = (Shat * P ^ 2 * (γ • 1 - P)⁻¹ ^ 2).trace := rfl

private lemma eig_mul_transpose {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
    ← Unitary.coe_star]; exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
private lemma eig_transpose_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
    ← Unitary.coe_star]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
private lemma eig_conj_mul_conj {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (d₁ d₂ : ι → ℝ) :
    let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
    (U * diagonal d₁ * Uᵀ) * (U * diagonal d₂ * Uᵀ) = U * diagonal (fun i ↦ d₁ i * d₂ i) * Uᵀ := by
  intro U; calc (U * diagonal d₁ * Uᵀ) * (U * diagonal d₂ * Uᵀ)
      = U * (diagonal d₁ * (Uᵀ * U) * diagonal d₂) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i ↦ d₁ i * d₂ i) * Uᵀ := by
        rw [eig_transpose_mul hA, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
private lemma spectral_smul_one_sub {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (γ : ℝ) :
    let U : Matrix ι ι ℝ := hP.isHermitian.eigenvectorUnitary
    γ • (1 : Matrix ι ι ℝ) - P = U * diagonal (fun i ↦ γ - hP.isHermitian.eigenvalues i) * Uᵀ := by
  intro U; have hPsp := hP.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hPsp
  have hdiag : diagonal (fun i ↦ γ - hP.isHermitian.eigenvalues i) =
      γ • (1 : Matrix ι ι ℝ) - diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, eig_mul_transpose hP.isHermitian, ← hPsp]
private lemma posDef_smul_one_sub [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    {γ : ℝ} (hγ : maxEigenvalue hP.isHermitian < γ) : (γ • (1 : Matrix ι ι ℝ) - P).PosDef := by
  rw [spectral_smul_one_sub hP γ, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose, Unitary.isUnit_coe.posDef_star_right_conjugate_iff,
    posDef_diagonal_iff]
  exact fun i ↦ sub_pos.mpr ((le_maxEigenvalue hP.isHermitian i).trans_lt hγ)
private lemma smul_one_sub_inv_spectral [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    {γ : ℝ} (hγ : maxEigenvalue hP.isHermitian < γ) :
    let U : Matrix ι ι ℝ := hP.isHermitian.eigenvectorUnitary
    (γ • (1 : Matrix ι ι ℝ) - P)⁻¹ =
      U * diagonal (fun i ↦ (γ - hP.isHermitian.eigenvalues i)⁻¹) * Uᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [spectral_smul_one_sub hP γ, eig_conj_mul_conj hP.isHermitian]
  have h1 : diagonal (fun i ↦ (γ - hP.isHermitian.eigenvalues i) *
      (γ - hP.isHermitian.eigenvalues i)⁻¹) = 1 := by
    rw [← Matrix.diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (sub_pos.mpr ((le_maxEigenvalue hP.isHermitian i).trans_lt hγ)).ne'
  rw [h1, Matrix.mul_one, eig_mul_transpose hP.isHermitian]

/-- Eigenbasis expansion of `dualObjective Shat P γ` for `γ > maxEigenvalue hP.isHermitian`. -/
theorem dualObjective_eq_sum_eigenvalues [Nonempty ι] (Shat : Matrix ι ι ℝ) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) {γ : ℝ} (hγ : maxEigenvalue hP.isHermitian < γ) :
    let U : Matrix ι ι ℝ := hP.isHermitian.eigenvectorUnitary
    dualObjective Shat P γ =
      ∑ i : ι, (Uᵀ * Shat * U) i i *
        (hP.isHermitian.eigenvalues i / (γ - hP.isHermitian.eigenvalues i)) ^ 2 := by
  intro U
  have hPsp : P = U * diagonal hP.isHermitian.eigenvalues * Uᵀ := by
    have hsp := hP.isHermitian.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hsp
  have hprod : P ^ 2 * (γ • (1 : Matrix ι ι ℝ) - P)⁻¹ ^ 2 = U * diagonal (fun i ↦
      (hP.isHermitian.eigenvalues i / (γ - hP.isHermitian.eigenvalues i)) ^ 2) * Uᵀ := by
    have hP2 : P ^ 2 = U * diagonal (fun i ↦
        hP.isHermitian.eigenvalues i * hP.isHermitian.eigenvalues i) * Uᵀ := by
      rw [← eig_conj_mul_conj hP.isHermitian, ← hPsp, sq]
    have hQ2 : (γ • (1 : Matrix ι ι ℝ) - P)⁻¹ ^ 2 = U * diagonal (fun i ↦
        (γ - hP.isHermitian.eigenvalues i)⁻¹ * (γ - hP.isHermitian.eigenvalues i)⁻¹) * Uᵀ := by
      rw [sq, smul_one_sub_inv_spectral hP hγ, eig_conj_mul_conj hP.isHermitian]
    rw [hP2, hQ2, eig_conj_mul_conj hP.isHermitian]
    congr 2; congr 1; ext i; rw [div_eq_mul_inv, sq]; ring
  rw [dualObjective_def, Matrix.mul_assoc, hprod, ← Matrix.mul_assoc Shat,
    ← Matrix.mul_assoc Shat, Matrix.trace_mul_cycle, ← Matrix.mul_assoc Uᵀ Shat U]
  simp [Matrix.trace, Matrix.mul_diagonal]

private lemma posDef_conj_eigenvector {Shat P : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hP : P.PosSemidef) :
    ((hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * Shat *
      (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact Unitary.isUnit_coe.posDef_star_left_conjugate_iff.mpr hShat

/-- `dualObjective Shat P` is continuous on `(maxEigenvalue hP.isHermitian, ∞)`. -/
theorem continuousOn_dualObjective [Nonempty ι] (Shat : Matrix ι ι ℝ) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) :
    ContinuousOn (dualObjective Shat P) (Set.Ioi (maxEigenvalue hP.isHermitian)) := by
  refine ContinuousOn.congr ?_ fun γ hγ ↦ dualObjective_eq_sum_eigenvalues Shat hP hγ
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.mul continuousOn_const
    (ContinuousOn.pow (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      fun γ hγ ↦ (sub_pos.mpr ((le_maxEigenvalue hP.isHermitian i).trans_lt hγ)).ne') 2)

/-- `dualObjective Shat P` is strictly decreasing on `(maxEigenvalue hP.isHermitian, ∞)`. -/
theorem strictAntiOn_dualObjective [Nonempty ι] {Shat P : Matrix ι ι ℝ} (hShat : Shat.PosDef)
    (hP : P.PosSemidef) (hPne : P ≠ 0) :
    StrictAntiOn (dualObjective Shat P) (Set.Ioi (maxEigenvalue hP.isHermitian)) := by
  let U : Matrix ι ι ℝ := hP.isHermitian.eigenvectorUnitary
  have hc_pos (i : ι) : 0 < (Uᵀ * Shat * U) i i := (posDef_conj_eigenvector hShat hP).diag_pos
  obtain ⟨iMax, hiMax⟩ := exists_eigenvalues_eq_maxEigenvalue hP.isHermitian
  have hlam_max_pos : 0 < hP.isHermitian.eigenvalues iMax := by
    rw [hiMax]; exact maxEigenvalue_pos_of_posSemidef_ne_zero hP hPne
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  rw [dualObjective_eq_sum_eigenvalues Shat hP hγ₁, dualObjective_eq_sum_eigenvalues Shat hP hγ₂]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨iMax, Finset.mem_univ _, ?_⟩
  · have hlam := hP.eigenvalues_nonneg i
    have hd1 : 0 < γ₁ - hP.isHermitian.eigenvalues i :=
      sub_pos.mpr ((le_maxEigenvalue hP.isHermitian i).trans_lt hγ₁)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hlam (by linarith))
      (div_le_div_of_nonneg_left hlam hd1 (by linarith)) 2) (hc_pos i).le
  · have hd1 : 0 < γ₁ - hP.isHermitian.eigenvalues iMax :=
      sub_pos.mpr ((le_maxEigenvalue hP.isHermitian iMax).trans_lt hγ₁)
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀
      (div_lt_div_of_pos_left hlam_max_pos hd1 (by linarith))
      (div_nonneg hlam_max_pos.le (by linarith)) two_ne_zero) (hc_pos iMax)

/-- `dualObjective Shat P γ → +∞` as `γ → (maxEigenvalue hP.isHermitian)⁺`. -/
theorem tendsto_dualObjective_nhdsGT [Nonempty ι] {Shat P : Matrix ι ι ℝ} (hShat : Shat.PosDef)
    (hP : P.PosSemidef) (hPne : P ≠ 0) :
    Tendsto (dualObjective Shat P) (𝓝[>] (maxEigenvalue hP.isHermitian)) atTop := by
  have hc_pos (i : ι) : 0 < ((hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * Shat *
      (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)) i i :=
    (posDef_conj_eigenvector hShat hP).diag_pos
  obtain ⟨iMax, hiMax⟩ := exists_eigenvalues_eq_maxEigenvalue hP.isHermitian
  set lmax := maxEigenvalue hP.isHermitian
  have hlmax : 0 < lmax := maxEigenvalue_pos_of_posSemidef_ne_zero hP hPne
  rw [tendsto_atTop]; intro B; set M := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let U : Matrix ι ι ℝ := hP.isHermitian.eigenvectorUnitary
  set ε := lmax * Real.sqrt ((Uᵀ * Shat * U) iMax iMax / M)
  have hε : 0 < ε := mul_pos hlmax (Real.sqrt_pos.mpr (div_pos (hc_pos iMax) hM))
  filter_upwards [Ioo_mem_nhdsGT (show lmax < lmax + ε by linarith)] with γ hγ
  have hsingle : (Uᵀ * Shat * U) iMax iMax * (lmax / (γ - lmax)) ^ 2 ≤
      dualObjective Shat P γ := by
    rw [dualObjective_eq_sum_eigenvalues Shat hP hγ.1, ← hiMax]
    exact Finset.single_le_sum (f := fun i ↦ (Uᵀ * Shat * U) i i *
      (hP.isHermitian.eigenvalues i / (γ - hP.isHermitian.eigenvalues i)) ^ 2)
      (fun i _ ↦ mul_nonneg (hc_pos i).le (sq_nonneg _)) (Finset.mem_univ iMax)
  have hsq : (lmax / ε) ^ 2 < (lmax / (γ - lmax)) ^ 2 :=
    pow_lt_pow_left₀ (div_lt_div_of_pos_left hlmax (sub_pos.mpr hγ.1) (by linarith [hγ.2]))
      (div_nonneg hlmax.le hε.le) two_ne_zero
  have hval : (Uᵀ * Shat * U) iMax iMax * (lmax / ε) ^ 2 = M := by
    have hsq_r : Real.sqrt ((Uᵀ * Shat * U) iMax iMax / M) ^ 2 =
        (Uᵀ * Shat * U) iMax iMax / M := Real.sq_sqrt (div_nonneg (hc_pos iMax).le hM.le)
    have hc0 : (Uᵀ * Shat * U) iMax iMax ≠ 0 := (hc_pos iMax).ne'
    simp only [ε]; rw [div_pow, mul_pow, hsq_r]; field_simp
  calc B ≤ M := le_max_left B 1
    _ = (Uᵀ * Shat * U) iMax iMax * (lmax / ε) ^ 2 := hval.symm
    _ ≤ (Uᵀ * Shat * U) iMax iMax * (lmax / (γ - lmax)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq.le (hc_pos iMax).le
    _ ≤ dualObjective Shat P γ := hsingle

/-- `dualObjective Shat P γ → 0` as `γ → +∞`. -/
theorem tendsto_dualObjective_atTop [Nonempty ι] (Shat : Matrix ι ι ℝ) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : Tendsto (dualObjective Shat P) atTop (𝓝 0) := by
  let U : Matrix ι ι ℝ := hP.isHermitian.eigenvectorUnitary
  have hterm (i : ι) : Tendsto (fun γ : ℝ ↦ (Uᵀ * Shat * U) i i *
      (hP.isHermitian.eigenvalues i / (γ - hP.isHermitian.eigenvalues i)) ^ 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun γ : ℝ ↦ γ - hP.isHermitian.eigenvalues i) atTop atTop :=
      Filter.tendsto_atTop.2 fun b ↦
        Filter.eventually_atTop.2 ⟨b + hP.isHermitian.eigenvalues i, fun _ h ↦ by linarith⟩
    simpa using ((tendsto_const_nhds.div_atTop hsub).pow 2).const_mul _
  have hsum : Tendsto (fun γ : ℝ ↦ ∑ i : ι, (Uᵀ * Shat * U) i i *
      (hP.isHermitian.eigenvalues i / (γ - hP.isHermitian.eigenvalues i)) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (maxEigenvalue hP.isHermitian)] with γ hγ
  exact (dualObjective_eq_sum_eigenvalues Shat hP hγ).symm

/-- Existence and uniqueness of `γ* > maxEigenvalue hP.isHermitian` solving
`dualObjective Shat P γ* = r ^ 2` when `Shat.PosDef`, `P.PosSemidef`, `P ≠ 0`, and `0 < r`. -/
theorem existsUnique_dualParam [Nonempty ι] {Shat P : Matrix ι ι ℝ} (hShat : Shat.PosDef)
    (hP : P.PosSemidef) (hPne : P ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃! γ : ℝ, maxEigenvalue hP.isHermitian < γ ∧ dualObjective Shat P γ = r ^ 2 := by
  obtain ⟨a, ha_gt, ha_mem⟩ := (((tendsto_dualObjective_nhdsGT hShat hP hPne).eventually
    (eventually_gt_atTop (r ^ 2))).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_lt, hab⟩ := (((tendsto_dualObjective_atTop Shat hP).eventually
    (eventually_lt_nhds (sq_pos_of_pos hr))).and (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn (dualObjective Shat P) (Set.Icc a b) :=
    (continuousOn_dualObjective Shat hP).mono fun x hx ↦ lt_of_lt_of_le ha_mem hx.1
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Icc' hab.le hcont ⟨hb_lt.le, ha_gt.le⟩
  refine ⟨γ, ⟨lt_of_lt_of_le ha_mem hγ_mem.1, hγ_eq⟩, fun γ' hγ' ↦ ?_⟩
  exact (strictAntiOn_dualObjective hShat hP hPne).injOn hγ'.1 (lt_of_lt_of_le ha_mem hγ_mem.1)
    (hγ'.2.trans hγ_eq.symm)

/-- Canonical dual Lagrange multiplier `γ* > λ_max(P)` solving `dualObjective Shat P γ* = r ^ 2`. -/
def gelbrichDualParam [Nonempty ι] {Shat P : Matrix ι ι ℝ} (hShat : Shat.PosDef)
    (hP : P.PosSemidef) (hPne : P ≠ 0) {r : ℝ} (hr : 0 < r) : ℝ :=
  (existsUnique_dualParam hShat hP hPne hr).exists.choose
theorem gelbrichDualParam_spec [Nonempty ι] {Shat P : Matrix ι ι ℝ} (hShat : Shat.PosDef)
    (hP : P.PosSemidef) (hPne : P ≠ 0) {r : ℝ} (hr : 0 < r) :
    maxEigenvalue hP.isHermitian < gelbrichDualParam hShat hP hPne hr ∧
      dualObjective Shat P (gelbrichDualParam hShat hP hPne hr) = r ^ 2 :=
  (existsUnique_dualParam hShat hP hPne hr).exists.choose_spec
theorem gelbrichDualParam_gt [Nonempty ι] {Shat P : Matrix ι ι ℝ} (hShat : Shat.PosDef)
    (hP : P.PosSemidef) (hPne : P ≠ 0) {r : ℝ} (hr : 0 < r) :
    maxEigenvalue hP.isHermitian < gelbrichDualParam hShat hP hPne hr :=
  (gelbrichDualParam_spec hShat hP hPne hr).1
theorem dualObjective_gelbrichDualParam [Nonempty ι] {Shat P : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hP : P.PosSemidef) (hPne : P ≠ 0) {r : ℝ} (hr : 0 < r) :
    dualObjective Shat P (gelbrichDualParam hShat hP hPne hr) = r ^ 2 :=
  (gelbrichDualParam_spec hShat hP hPne hr).2
theorem gelbrichDualParam_eq [Nonempty ι] {Shat P : Matrix ι ι ℝ} (hShat : Shat.PosDef)
    (hP : P.PosSemidef) (hPne : P ≠ 0) {r : ℝ} (hr : 0 < r) {γ : ℝ}
    (hγ : maxEigenvalue hP.isHermitian < γ) (heq : dualObjective Shat P γ = r ^ 2) :
    γ = gelbrichDualParam hShat hP hPne hr :=
  (existsUnique_dualParam hShat hP hPne hr).unique ⟨hγ, heq⟩
    (gelbrichDualParam_spec hShat hP hPne hr)

/-- Candidate Gelbrich linear trace maximizer
`γ ^ 2 • ((γ • 1 - P)⁻¹ * Shat * (γ • 1 - P)⁻¹)`. -/
def gelbrichCandidate (Shat P : Matrix ι ι ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  (γ ^ 2) • ((γ • 1 - P)⁻¹ * Shat * (γ • 1 - P)⁻¹)
theorem gelbrichCandidate_def (Shat P : Matrix ι ι ℝ) (γ : ℝ) :
    gelbrichCandidate Shat P γ = (γ ^ 2) • ((γ • 1 - P)⁻¹ * Shat * (γ • 1 - P)⁻¹) := rfl

private lemma gelbrichCandidate_eq_conj (Shat P : Matrix ι ι ℝ) (γ : ℝ) :
    let B := γ • (γ • (1 : Matrix ι ι ℝ) - P)⁻¹
    gelbrichCandidate Shat P γ = B * Shat * B := by
  intro B; simp only [gelbrichCandidate_def, B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

private lemma posDef_mul_smul_one_sub_inv [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    {γ : ℝ} (hγ : maxEigenvalue hP.isHermitian < γ) :
    (γ • (γ • (1 : Matrix ι ι ℝ) - P)⁻¹).PosDef :=
  (posDef_smul_one_sub hP hγ).inv.smul
    ((hP.eigenvalues_nonneg (Classical.arbitrary ι)).trans_lt
      ((le_maxEigenvalue hP.isHermitian (Classical.arbitrary ι)).trans_lt hγ))

/-- `gelbrichCandidate Shat P γ` is positive definite whenever `Shat.PosDef`, `P.PosSemidef`,
and `γ > maxEigenvalue hP.isHermitian`. -/
theorem gelbrichCandidate_posDef [Nonempty ι] {Shat P : Matrix ι ι ℝ} (hShat : Shat.PosDef)
    (hP : P.PosSemidef) {γ : ℝ} (hγ : maxEigenvalue hP.isHermitian < γ) :
    (gelbrichCandidate Shat P γ).PosDef := by
  rw [gelbrichCandidate_eq_conj]
  have hB := posDef_mul_smul_one_sub_inv hP hγ
  have hBs : (γ • (γ • (1 : Matrix ι ι ℝ) - P)⁻¹)ᴴ = γ • (γ • (1 : Matrix ι ι ℝ) - P)⁻¹ :=
    hB.isHermitian.eq
  simpa only [hBs] using
    hShat.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hB.isUnit)

private lemma commute_smul_one_sub_inv {P : Matrix ι ι ℝ} {γ : ℝ}
    (hdet : (γ • (1 : Matrix ι ι ℝ) - P).det ≠ 0) :
    (γ • (1 : Matrix ι ι ℝ) - P)⁻¹ * P = P * (γ • (1 : Matrix ι ι ℝ) - P)⁻¹ := by
  set Q := γ • (1 : Matrix ι ι ℝ) - P
  have hQP : Q * P = P * Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  calc Q⁻¹ * P = Q⁻¹ * ((P * Q) * Q⁻¹) := by
        rw [Matrix.mul_assoc P Q Q⁻¹, Matrix.mul_nonsing_inv Q hdet.isUnit, Matrix.mul_one]
    _ = (Q⁻¹ * Q) * P * Q⁻¹ := by rw [← hQP]; simp only [Matrix.mul_assoc]
    _ = P * Q⁻¹ := by rw [Matrix.nonsing_inv_mul Q hdet.isUnit, Matrix.one_mul]

/-- Exact Bures–Gelbrich distance identity for `gelbrichCandidate Shat P γ`:
`gaussianWassersteinSq 0 0 (gelbrichCandidate Shat P γ) Shat = dualObjective Shat P γ`. -/
theorem gaussianWassersteinSq_gelbrichCandidate_eq_dualObjective [Nonempty ι]
    {Shat P : Matrix ι ι ℝ} (hShat : Shat.PosDef) (hP : P.PosSemidef) {γ : ℝ}
    (hγ : maxEigenvalue hP.isHermitian < γ) :
    TauCeti.gaussianWassersteinSq 0 0 (gelbrichCandidate Shat P γ) Shat =
      dualObjective Shat P γ := by
  set Q := γ • (1 : Matrix ι ι ℝ) - P; set B := γ • Q⁻¹
  have hQ_pd := posDef_smul_one_sub hP hγ; have hB_pd := posDef_mul_smul_one_sub_inv hP hγ
  rw [gaussianWassersteinSq_comm (gelbrichCandidate_posDef hShat hP hγ).posSemidef hShat.posSemidef,
    gelbrichCandidate_eq_conj, TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero,
    zero_pow two_ne_zero, zero_add]
  let R := CFC.sqrt Shat
  have hR_sq : R * R = Shat := CFC.sqrt_mul_sqrt_self Shat hShat.posSemidef.nonneg
  have hR_herm : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Shat)).isHermitian.eq
  have hsqrt : CFC.sqrt (R * (B * Shat * B) * R) = R * B * R := by
    refine CFC.sqrt_unique ?_ ?_
    · calc (R * B * R) * (R * B * R) = R * B * (R * R) * B * R := by simp only [Matrix.mul_assoc]
        _ = R * (B * Shat * B) * R := by rw [hR_sq]; simp only [Matrix.mul_assoc]
    · rw [Matrix.nonneg_iff_posSemidef]
      simpa only [hR_herm] using hB_pd.posSemidef.mul_mul_conjTranspose_same R
  have htr_sqrt : (CFC.sqrt (R * (B * Shat * B) * R)).trace = (B * Shat).trace := by
    rw [hsqrt, Matrix.trace_mul_cycle, hR_sq, Matrix.trace_mul_comm]
  have hcomm := commute_smul_one_sub_inv hQ_pd.det_pos.ne'; change Q⁻¹ * P = P * Q⁻¹ at hcomm
  have hB_sub : B - 1 = Q⁻¹ * P := by
    calc B - 1 = (Q⁻¹ * Q) * (B - 1) := by
          rw [Matrix.nonsing_inv_mul Q hQ_pd.det_pos.ne'.isUnit, Matrix.one_mul]
      _ = Q⁻¹ * (γ • (Q * Q⁻¹) - Q) := by
          simp only [B, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
      _ = Q⁻¹ * P := by
          rw [Matrix.mul_nonsing_inv Q hQ_pd.det_pos.ne'.isUnit]; simp only [Q, sub_sub_cancel]
  have hB2_sub : (B - 1) ^ 2 = P ^ 2 * Q⁻¹ ^ 2 := by
    rw [sq, hB_sub]
    calc (Q⁻¹ * P) * (Q⁻¹ * P) = (P * Q⁻¹) * (P * Q⁻¹) := by rw [hcomm]
      _ = P * (Q⁻¹ * P) * Q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P ^ 2 * Q⁻¹ ^ 2 := by rw [hcomm, sq, sq]; simp only [Matrix.mul_assoc]
  have htr_eq : Shat.trace + (B * Shat * B).trace - 2 * (B * Shat).trace =
      (Shat * (B - 1) ^ 2).trace := by
    have haux (X : Matrix ι ι ℝ) : Shat.trace + (X * Shat * X).trace - 2 * (X * Shat).trace =
        (Shat * (X - 1) ^ 2).trace := by
      have hX2 : (X - 1) ^ 2 = X ^ 2 - (2 : ℝ) • X + 1 := by
        simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        rw [two_smul]; abel
      rw [hX2, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      rw [show (X * Shat * X).trace = (Shat * X ^ 2).trace by
        rw [Matrix.trace_mul_cycle, sq, Matrix.trace_mul_comm], Matrix.trace_mul_comm X Shat]; ring
    exact haux B
  rw [htr_sqrt, htr_eq, hB2_sub, ← Matrix.mul_assoc, dualObjective_def]

/-- Loewner lower bound preservation: if `algebraMap ℝ _ μ ≤ Shat`, then
`algebraMap ℝ _ μ ≤ gelbrichCandidate Shat P γ`. -/
theorem algebraMap_le_gelbrichCandidate [Nonempty ι] {Shat P : Matrix ι ι ℝ}
    (hShat : Shat.PosSemidef) (hP : P.PosSemidef) {γ : ℝ}
    (hγ : maxEigenvalue hP.isHermitian < γ) {μ : ℝ}
    (hμ : algebraMap ℝ (Matrix ι ι ℝ) μ ≤ Shat) :
    algebraMap ℝ (Matrix ι ι ℝ) μ ≤ gelbrichCandidate Shat P γ := by
  have hB := posDef_mul_smul_one_sub_inv hP hγ
  have hBs : (γ • (γ • (1 : Matrix ι ι ℝ) - P)⁻¹)ᴴ = γ • (γ • (1 : Matrix ι ι ℝ) - P)⁻¹ :=
    hB.isHermitian.eq
  rcases le_or_gt μ 0 with hμ0 | hμ0
  · have h0 := hShat.mul_mul_conjTranspose_same (γ • (γ • (1 : Matrix ι ι ℝ) - P)⁻¹)
    rw [gelbrichCandidate_eq_conj, Matrix.le_iff, sub_eq_add_neg, Algebra.algebraMap_eq_smul_one,
      ← neg_smul]
    exact PosSemidef.add (by simpa only [hBs] using h0) (PosSemidef.one.smul (neg_nonneg.mpr hμ0))
  · set Q := γ • (1 : Matrix ι ι ℝ) - P; set B := γ • Q⁻¹
    let U : Matrix ι ι ℝ := hP.isHermitian.eigenvectorUnitary
    have hB_spec : B = U * diagonal (fun i ↦ γ / (γ - hP.isHermitian.eigenvalues i)) * Uᵀ := by
      have hQinv := smul_one_sub_inv_spectral hP hγ; dsimp only at hQinv
      have hsm : γ • (U * diagonal (fun i ↦ (γ - hP.isHermitian.eigenvalues i)⁻¹) * Uᵀ) =
          U * (γ • diagonal (fun i ↦ (γ - hP.isHermitian.eigenvalues i)⁻¹)) * Uᵀ := by
        simp only [Matrix.smul_mul, Matrix.mul_smul]
      rw [show B = γ • Q⁻¹ from rfl, hQinv, hsm]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, div_eq_mul_inv]
    have hB2_ge_one : (1 : Matrix ι ι ℝ) ≤ B ^ 2 := by
      have hspec2 : B ^ 2 - 1 =
          U * diagonal (fun i ↦ (γ / (γ - hP.isHermitian.eigenvalues i)) ^ 2 - 1) * Uᵀ := by
        rw [sq, hB_spec, eig_conj_mul_conj hP.isHermitian]
        have hdiag : diagonal (fun i ↦ (γ / (γ - hP.isHermitian.eigenvalues i)) ^ 2 - 1) =
            diagonal (fun i ↦ γ / (γ - hP.isHermitian.eigenvalues i) *
              (γ / (γ - hP.isHermitian.eigenvalues i))) - 1 := by
          ext i j; by_cases h : i = j <;> simp [h, sq]
        rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, eig_mul_transpose hP.isHermitian]
      rw [Matrix.le_iff, hspec2, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        ← Matrix.star_eq_conjTranspose, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff,
        posSemidef_diagonal_iff]
      exact fun i ↦ sub_nonneg.mpr (one_le_pow₀ ((one_le_div
        (sub_pos.mpr ((le_maxEigenvalue hP.isHermitian i).trans_lt hγ))).mpr
        (sub_le_self γ (hP.eigenvalues_nonneg i))))
    have hle1 : algebraMap ℝ (Matrix ι ι ℝ) μ ≤ μ • B ^ 2 := by
      rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, ← smul_sub]
      exact (Matrix.le_iff.mp hB2_ge_one).smul hμ0.le
    have hle2 : μ • B ^ 2 ≤ B * Shat * B := by
      have haux (X : Matrix ι ι ℝ) : X * algebraMap ℝ (Matrix ι ι ℝ) μ * X = μ • X ^ 2 := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, sq]
      rw [Matrix.le_iff, ← haux B, ← Matrix.sub_mul, ← Matrix.mul_sub]
      simpa only [hBs] using (Matrix.le_iff.mp hμ).mul_mul_conjTranspose_same B
    rw [gelbrichCandidate_eq_conj]; exact hle1.trans hle2

/-- The closed-form candidate at `γ* = gelbrichDualParam hShat hP hPne hr` lies on the boundary of
`gelbrichCovBall Shat r` with exact Gelbrich distance `r`. -/
theorem gelbrichCandidate_mem_gelbrichCovBall [Nonempty ι] {Shat P : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hP : P.PosSemidef) (hPne : P ≠ 0) {r : ℝ} (hr : 0 < r) :
    let γ := gelbrichDualParam hShat hP hPne hr
    gelbrichCandidate Shat P γ ∈ gelbrichCovBall Shat r ∧
      Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 (gelbrichCandidate Shat P γ) Shat) = r := by
  intro γ; have hγ := gelbrichDualParam_gt hShat hP hPne hr
  have hsqrt :
      Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 (gelbrichCandidate Shat P γ) Shat) = r := by
    rw [gaussianWassersteinSq_gelbrichCandidate_eq_dualObjective hShat hP hγ,
      dualObjective_gelbrichDualParam hShat hP hPne hr, Real.sqrt_sq hr.le]
  exact ⟨⟨(gelbrichCandidate_posDef hShat hP hγ).posSemidef, hsqrt.le⟩, hsqrt⟩

/-- When `algebraMap ℝ _ μ ≤ Shat`, the closed-form maximizer lies in
`gelbrichCovBallLowerBound Shat r μ`. -/
theorem gelbrichCandidate_mem_gelbrichCovBallLowerBound [Nonempty ι] {Shat P : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hP : P.PosSemidef) (hPne : P ≠ 0) {r : ℝ} (hr : 0 < r) {μ : ℝ}
    (hμ : algebraMap ℝ (Matrix ι ι ℝ) μ ≤ Shat) :
    gelbrichCandidate Shat P (gelbrichDualParam hShat hP hPne hr) ∈
      gelbrichCovBallLowerBound Shat r μ :=
  ⟨(gelbrichCandidate_mem_gelbrichCovBall hShat hP hPne hr).1,
    algebraMap_le_gelbrichCandidate hShat.posSemidef hP (gelbrichDualParam_gt hShat hP hPne hr) hμ⟩

omit [DecidableEq ι] in
private lemma posDef_trace_mul_posSemidef_nonneg_and_eq_zero_iff {W N : Matrix ι ι ℝ}
    (hW : W.PosDef) (hN : N.PosSemidef) :
    0 ≤ (W * N).trace ∧ ((W * N).trace = 0 ↔ N = 0) := by
  classical
  let R := CFC.sqrt W
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)
  have hR_sq : R * R = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hR_det : R.det ≠ 0 := fun h0 ↦ by
    have hpos := hW.det_pos
    rw [← hR_sq, Matrix.det_mul, h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hRNR_psd : (R * N * R).PosSemidef := by
    simpa only [hR_psd.isHermitian.eq] using hN.mul_mul_conjTranspose_same R
  have htr : (W * N).trace = (R * N * R).trace := by
    rw [← hR_sq, Matrix.mul_assoc, Matrix.trace_mul_comm]
  refine ⟨htr ▸ hRNR_psd.trace_nonneg, ?_⟩
  rw [htr, hRNR_psd.trace_eq_zero_iff]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  calc N = R⁻¹ * (R * N * R) * R⁻¹ := by
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul R hR_det.isUnit, Matrix.one_mul]
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_det.isUnit, Matrix.mul_one]
    _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

private def colPair (X Y : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) ι ℝ :=
  Matrix.of fun i j ↦ match i with | Sum.inl r => X r j | Sum.inr r => Y r j

private lemma fromBlocks_mul_colPair {S C Shat A : Matrix ι ι ℝ} :
    Matrix.fromBlocks S C Cᵀ Shat * colPair (-A) (1 : Matrix ι ι ℝ) =
      colPair (-S * A + C) (-Cᵀ * A + Shat) := by
  ext (i | i) j <;> simp [colPair, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma block_test_matrix_eq {S C Shat A : Matrix ι ι ℝ} (hA : Aᵀ = A) :
    (colPair (-A) (1 : Matrix ι ι ℝ))ᵀ * Matrix.fromBlocks S C Cᵀ Shat *
      colPair (-A) (1 : Matrix ι ι ℝ) = A * S * A - A * C - Cᵀ * A + Shat := by
  have hmul : ∀ X Y : Matrix ι ι ℝ,
      (colPair (-A) (1 : Matrix ι ι ℝ))ᵀ * colPair X Y = -A * X + Y := by
    intro X Y; ext i j
    have h1 : (∑ k : ι, -(A k i * X k j)) = -(∑ k : ι, A i k * X k j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← Matrix.transpose_apply A i k, hA]
    simp only [colPair, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Matrix.neg_apply, neg_mul, Matrix.one_apply, ite_mul, zero_mul,
      one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.add_apply]
    rw [h1]
  rw [Matrix.mul_assoc, fromBlocks_mul_colPair, hmul, Matrix.mul_add, Matrix.neg_mul S A,
    Matrix.mul_neg, Matrix.neg_mul A (S * A), neg_neg, Matrix.neg_mul A C, Matrix.neg_mul Cᵀ A,
    ← Matrix.mul_assoc]; abel

private lemma fromBlocks_mul_colPair_eq_zero_of_quad_eq_zero {S C Shat A : Matrix ι ι ℝ}
    (hblk : (Matrix.fromBlocks S C Cᵀ Shat).PosSemidef)
    (h0 : (colPair (-A) (1 : Matrix ι ι ℝ))ᵀ * Matrix.fromBlocks S C Cᵀ Shat *
      colPair (-A) (1 : Matrix ι ι ℝ) = 0) : S * A = C ∧ Cᵀ * A = Shat := by
  let M := Matrix.fromBlocks S C Cᵀ Shat; let K := colPair (-A) (1 : Matrix ι ι ℝ)
  have hMK : M * K = 0 := by
    ext a j
    have hv : M *ᵥ (K *ᵥ Pi.single j (1 : ℝ)) = 0 := by
      rw [← hblk.dotProduct_mulVec_zero_iff]
      calc star (K *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ M *ᵥ (K *ᵥ Pi.single j (1 : ℝ))
          = (K *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ M *ᵥ (K *ᵥ Pi.single j (1 : ℝ)) := by rw [star_trivial]
        _ = (Pi.single j (1 : ℝ) ᵥ* Kᵀ) ⬝ᵥ (M * K) *ᵥ Pi.single j (1 : ℝ) := by
            nth_rw 1 [← Matrix.vecMul_transpose]; rw [Matrix.mulVec_mulVec]
        _ = Pi.single j (1 : ℝ) ⬝ᵥ (Kᵀ * M * K) *ᵥ Pi.single j (1 : ℝ) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
              Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mulVec, dotProduct_zero]
    have heq : (M * K) *ᵥ Pi.single j (1 : ℝ) = 0 := by rwa [← Matrix.mulVec_mulVec]
    simpa [Matrix.mulVec_single_one] using congrFun heq a
  rw [fromBlocks_mul_colPair] at hMK
  refine ⟨?_, ?_⟩
  · ext i j; have h1 := congrFun (congrFun hMK (Sum.inl i)) j
    simp only [colPair, Matrix.of_apply, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply,
      Matrix.zero_apply] at h1; linarith
  · ext i j; have h2 := congrFun (congrFun hMK (Sum.inr i)) j
    simp only [colPair, Matrix.of_apply, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply,
      Matrix.zero_apply] at h2; linarith

private lemma trace_test_identity {Shat P S C : Matrix ι ι ℝ} {γ : ℝ} (hγ0 : γ ≠ 0)
    (hdet : (γ • (1 : Matrix ι ι ℝ) - P).det ≠ 0) :
    let Q := γ • (1 : Matrix ι ι ℝ) - P; let A := γ⁻¹ • Q; let W := γ ^ 2 • Q⁻¹
    (W * (A * S * A - A * C - Cᵀ * A + Shat)).trace +
        γ * (dualObjective Shat P γ - (S + Shat - C - Cᵀ).trace) =
      (P * gelbrichCandidate Shat P γ).trace - (P * S).trace := by
  intro Q A W
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet.isUnit
  have hQinvQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdet.isUnit
  have hcomm := commute_smul_one_sub_inv hdet; change Q⁻¹ * P = P * Q⁻¹ at hcomm
  have hWA : W * A = γ • (1 : Matrix ι ι ℝ) := by
    simp only [W, A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQinvQ]; congr 1; field_simp
  have hAW : A * W = γ • (1 : Matrix ι ι ℝ) := by
    simp only [W, A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQQinv]; congr 1; field_simp
  have hT1 : (W * (A * S * A)).trace = γ * S.trace - (P * S).trace := by
    have hAWA : A * W * A = Q := by
      rw [hAW, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hγ0, one_smul]
    rw [← Matrix.mul_assoc W (A * S) A, Matrix.trace_mul_comm (W * (A * S)) A,
      ← Matrix.mul_assoc A W (A * S), ← Matrix.mul_assoc, hAWA]
    simp only [Q, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
  have hWN : (W * (A * S * A - A * C - Cᵀ * A + Shat)).trace =
      γ * S.trace - (P * S).trace - 2 * γ * C.trace + γ ^ 2 * (Shat * Q⁻¹).trace := by
    have hT2 : (W * (A * C)).trace = γ * C.trace := by
      rw [← Matrix.mul_assoc, hWA, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hT3 : (W * (Cᵀ * A)).trace = γ * C.trace := by
      rw [Matrix.trace_mul_comm W (Cᵀ * A), Matrix.mul_assoc Cᵀ A W, hAW, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Matrix.trace_transpose]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, hT1, hT2, hT3]
    rw [show (W * Shat).trace = γ ^ 2 * (Shat * Q⁻¹).trace by
      simp only [W, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; rw [Matrix.trace_mul_comm]]
    ring
  have hcand_tr : (P * gelbrichCandidate Shat P γ).trace = γ ^ 2 * (Shat * P * Q⁻¹ ^ 2).trace := by
    rw [gelbrichCandidate_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; congr 1
    calc (P * (Q⁻¹ * Shat * Q⁻¹)).trace
        = ((P * Q⁻¹) * (Shat * Q⁻¹)).trace := by simp only [Matrix.mul_assoc]
      _ = (Shat * Q⁻¹ * (P * Q⁻¹)).trace := Matrix.trace_mul_comm _ _
      _ = (Shat * (Q⁻¹ * P) * Q⁻¹).trace := by simp only [Matrix.mul_assoc]
      _ = (Shat * P * Q⁻¹ ^ 2).trace := by rw [hcomm, sq]; simp only [Matrix.mul_assoc]
  have hdual_diff : γ * Shat.trace - γ * dualObjective Shat P γ =
      γ ^ 2 * (Shat * Q⁻¹).trace - γ ^ 2 * (Shat * P * Q⁻¹ ^ 2).trace := by
    have hQ2_Qinv2 : Q ^ 2 * Q⁻¹ ^ 2 = 1 := by
      calc Q ^ 2 * Q⁻¹ ^ 2 = Q * (Q * Q⁻¹) * Q⁻¹ := by simp only [sq, Matrix.mul_assoc]
        _ = 1 := by rw [hQQinv, Matrix.mul_one, hQQinv]
    have hQP2 : Q ^ 2 - P ^ 2 = γ • (Q - P) := by
      have hQ2 : Q ^ 2 = γ ^ 2 • (1 : Matrix ι ι ℝ) - (2 * γ) • P + P ^ 2 := by
        simp only [Q, sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]; rw [two_mul, add_smul]; abel
      have hQP : γ • (Q - P) = γ ^ 2 • (1 : Matrix ι ι ℝ) - (2 * γ) • P := by
        simp only [Q, smul_sub, smul_smul, sq]; rw [two_mul, add_smul]; abel
      rw [hQ2, hQP]; abel
    have hQQinv2 : (Q - P) * Q⁻¹ ^ 2 = Q⁻¹ - P * Q⁻¹ ^ 2 := by
      rw [Matrix.sub_mul, sq, ← Matrix.mul_assoc Q Q⁻¹ Q⁻¹, hQQinv, Matrix.one_mul, ← sq]
    calc γ * Shat.trace - γ * dualObjective Shat P γ
        = γ * (Shat * (Q ^ 2 * Q⁻¹ ^ 2)).trace - γ * (Shat * (P ^ 2 * Q⁻¹ ^ 2)).trace := by
          rw [hQ2_Qinv2, Matrix.mul_one, ← Matrix.mul_assoc Shat (P ^ 2) (Q⁻¹ ^ 2),
            ← dualObjective_def]
      _ = γ * (Shat * ((Q ^ 2 - P ^ 2) * Q⁻¹ ^ 2)).trace := by
          rw [← mul_sub, ← Matrix.trace_sub, ← Matrix.mul_sub, ← Matrix.sub_mul]
      _ = γ ^ 2 * (Shat * Q⁻¹).trace - γ ^ 2 * (Shat * P * Q⁻¹ ^ 2).trace := by
          rw [hQP2, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hQQinv2,
            Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc Shat P (Q⁻¹ ^ 2)]; ring
  have hShat_tr : (S + Shat - C - Cᵀ).trace = S.trace + Shat.trace - 2 * C.trace := by
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_transpose]; ring
  rw [hWN, hShat_tr, hcand_tr]; linarith

private lemma gelbrich_block_test_gap [Nonempty ι] {Shat P : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hP : P.PosSemidef) (hPne : P ≠ 0) {r : ℝ} (hr : 0 < r)
    {S : Matrix ι ι ℝ} (hS : S ∈ gelbrichCovBall Shat r) :
    let γ := gelbrichDualParam hShat hP hPne hr; let Q := γ • (1 : Matrix ι ι ℝ) - P
    let A := γ⁻¹ • Q; let K := colPair (-A) (1 : Matrix ι ι ℝ)
    0 < γ ∧ Q.PosDef ∧ Aᵀ = A ∧ ∃ C : Matrix ι ι ℝ, (Matrix.fromBlocks S C Cᵀ Shat).PosSemidef ∧
      0 ≤ ((γ ^ 2 • Q⁻¹) * (Kᵀ * Matrix.fromBlocks S C Cᵀ Shat * K)).trace ∧
      (((γ ^ 2 • Q⁻¹) * (Kᵀ * Matrix.fromBlocks S C Cᵀ Shat * K)).trace = 0 ↔
        Kᵀ * Matrix.fromBlocks S C Cᵀ Shat * K = 0) ∧
      0 ≤ γ * (r ^ 2 - (S + Shat - C - Cᵀ).trace) ∧
      ((γ ^ 2 • Q⁻¹) * (Kᵀ * Matrix.fromBlocks S C Cᵀ Shat * K)).trace +
          γ * (r ^ 2 - (S + Shat - C - Cᵀ).trace) =
        (P * gelbrichCandidate Shat P γ).trace - (P * S).trace := by
  intro γ Q A K; have hγ := gelbrichDualParam_gt hShat hP hPne hr
  have hγ_pos : 0 < γ := (maxEigenvalue_pos_of_posSemidef_ne_zero hP hPne).trans hγ
  have hQ_pd : Q.PosDef := posDef_smul_one_sub hP hγ
  have hA_symm : Aᵀ = A := by
    simp only [A, Q, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
      show Pᵀ = P from hP.isHermitian.eq]
  obtain ⟨_, C, hblk, htr⟩ :=
    (mem_gelbrichCovBall_iff_exists_posSemidef_fromBlocks hShat.posSemidef hr.le).mp hS
  have hN_psd : (Kᵀ * Matrix.fromBlocks S C Cᵀ Shat * K).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hblk.conjTranspose_mul_mul_same K
  obtain ⟨hWN_nn, hWN_zero⟩ := posDef_trace_mul_posSemidef_nonneg_and_eq_zero_iff
    (hQ_pd.inv.smul (sq_pos_of_pos hγ_pos)) hN_psd
  have hid := trace_test_identity (Shat := Shat) (P := P) (S := S) (C := C) hγ_pos.ne'
    hQ_pd.det_pos.ne'
  dsimp only at hid
  rw [← block_test_matrix_eq hA_symm, dualObjective_gelbrichDualParam hShat hP hPne hr] at hid
  exact ⟨hγ_pos, hQ_pd, hA_symm, C, hblk, hWN_nn, hWN_zero,
    mul_nonneg hγ_pos.le (sub_nonneg.mpr htr), hid⟩

/-- **Optimality of the closed-form Gelbrich linear trace maximizer**
(Nguyen et al. Prop. A.4(ii)). -/
theorem trace_mul_le_trace_mul_gelbrichCandidate [Nonempty ι] {Shat P : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hP : P.PosSemidef) (hPne : P ≠ 0) {r : ℝ} (hr : 0 < r)
    {S : Matrix ι ι ℝ} (hS : S ∈ gelbrichCovBall Shat r) :
    (P * S).trace ≤ (P * gelbrichCandidate Shat P (gelbrichDualParam hShat hP hPne hr)).trace := by
  obtain ⟨_, _, _, _, _, hWN_nn, _, hgap_nn, hid⟩ := gelbrich_block_test_gap hShat hP hPne hr hS
  linarith

/-- **Uniqueness of the closed-form Gelbrich linear trace maximizer**
(Nguyen et al. Prop. A.4(ii)). -/
theorem trace_mul_eq_trace_mul_gelbrichCandidate_iff [Nonempty ι] {Shat P : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hP : P.PosSemidef) (hPne : P ≠ 0) {r : ℝ} (hr : 0 < r)
    {S : Matrix ι ι ℝ} (hS : S ∈ gelbrichCovBall Shat r) :
    (P * S).trace = (P * gelbrichCandidate Shat P (gelbrichDualParam hShat hP hPne hr)).trace ↔
      S = gelbrichCandidate Shat P (gelbrichDualParam hShat hP hPne hr) := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  set γ := gelbrichDualParam hShat hP hPne hr
  set Q := γ • (1 : Matrix ι ι ℝ) - P; set A := γ⁻¹ • Q
  obtain ⟨hγ_pos, hQ_pd, hA_symm, C, hblk, hWN_nn, hWN_zero, hgap_nn, hid⟩ :=
    gelbrich_block_test_gap hShat hP hPne hr hS
  obtain ⟨hSA_eq_C, hCtA_eq_Shat⟩ :=
    fromBlocks_mul_colPair_eq_zero_of_quad_eq_zero hblk (hWN_zero.mp (by linarith))
  have hAC_eq_Shat : A * C = Shat := by
    have ht := congrArg Matrix.transpose hCtA_eq_Shat
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, hA_symm,
      show Shatᵀ = Shat from hShat.isHermitian.eq] at ht
  have hASA : A * S * A = Shat := by rw [Matrix.mul_assoc, hSA_eq_C, hAC_eq_Shat]
  have hγ0 : γ ≠ 0 := hγ_pos.ne'
  have hAB : (γ • Q⁻¹) * A = 1 := by
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.nonsing_inv_mul Q hQ_pd.det_pos.ne'.isUnit, inv_mul_cancel₀ hγ0, one_smul]
  have hBA : A * (γ • Q⁻¹) = 1 := by
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv Q hQ_pd.det_pos.ne'.isUnit, mul_inv_cancel₀ hγ0, one_smul]
  rw [gelbrichCandidate_eq_conj]
  calc S = ((γ • Q⁻¹) * A) * S * (A * (γ • Q⁻¹)) := by
        rw [hAB, hBA, Matrix.one_mul, Matrix.mul_one]
    _ = (γ • Q⁻¹) * (A * S * A) * (γ • Q⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (γ • Q⁻¹) * Shat * (γ • Q⁻¹) := by rw [hASA]

/-- Bundled `IsGreatest` + uniqueness statement for `gelbrichCovBall Shat r` when `P ≠ 0`. -/
theorem isGreatest_trace_mul_gelbrichCovBall_of_ne_zero [Nonempty ι] {Shat P : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hP : P.PosSemidef) (hPne : P ≠ 0) {r : ℝ} (hr : 0 < r) :
    let Sstar := gelbrichCandidate Shat P (gelbrichDualParam hShat hP hPne hr)
    Sstar ∈ gelbrichCovBall Shat r ∧
      IsGreatest ((fun S ↦ (P * S).trace) '' gelbrichCovBall Shat r) (P * Sstar).trace ∧
      ∀ S ∈ gelbrichCovBall Shat r, (P * S).trace = (P * Sstar).trace → S = Sstar := by
  intro Sstar; have hmem := (gelbrichCandidate_mem_gelbrichCovBall hShat hP hPne hr).1
  refine ⟨hmem, ⟨⟨Sstar, hmem, rfl⟩, ?_⟩, fun S hS heq ↦
    (trace_mul_eq_trace_mul_gelbrichCandidate_iff hShat hP hPne hr hS).mp heq⟩
  rintro _ ⟨S, hS, rfl⟩; exact trace_mul_le_trace_mul_gelbrichCandidate hShat hP hPne hr hS

/-- When `P = 0`, `Shat` maximizes `S ↦ (P * S).trace` on `gelbrichCovBallLowerBound Shat r μ`. -/
theorem trace_mul_le_of_eq_zero {Shat P : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) {μ : ℝ} (hμ : algebraMap ℝ (Matrix ι ι ℝ) μ ≤ Shat) (hP0 : P = 0) :
    Shat ∈ gelbrichCovBallLowerBound Shat r μ ∧
      ∀ S ∈ gelbrichCovBallLowerBound Shat r μ, (P * S).trace ≤ (P * Shat).trace :=
  ⟨self_mem_gelbrichCovBallLowerBound hShat hr hμ, fun _ _ ↦ by simp [hP0]⟩

/-- **Existence of linear trace maximizers in `gelbrichCovBallLowerBound Shat r μ`**
(Nguyen et al. Prop. A.4(iii)) for ANY `P.PosSemidef` (including `P = 0` and empty `ι`). -/
theorem exists_isGreatest_trace_mul_gelbrichCovBallLowerBound {Shat P : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hP : P.PosSemidef) {r : ℝ} (hr : 0 < r) {μ : ℝ}
    (hμ : algebraMap ℝ (Matrix ι ι ℝ) μ ≤ Shat) :
    ∃ Sstar ∈ gelbrichCovBallLowerBound Shat r μ,
      (∀ S ∈ gelbrichCovBall Shat r, (P * S).trace ≤ (P * Sstar).trace) ∧
      (∀ S ∈ gelbrichCovBallLowerBound Shat r μ, (P * S).trace ≤ (P * Sstar).trace) := by
  by_cases hP0 : P = 0
  · exact ⟨Shat, self_mem_gelbrichCovBallLowerBound hShat.posSemidef hr.le hμ,
      fun _ _ ↦ by simp [hP0], fun _ _ ↦ by simp [hP0]⟩
  · have hne : Nonempty ι := by
      by_contra hempty; rw [not_nonempty_iff] at hempty; exact hP0 (Subsingleton.elim P 0)
    exact ⟨_, gelbrichCandidate_mem_gelbrichCovBallLowerBound hShat hP hP0 hr hμ,
      fun _ hS ↦ trace_mul_le_trace_mul_gelbrichCandidate hShat hP hP0 hr hS,
      fun _ hS ↦ trace_mul_le_trace_mul_gelbrichCandidate hShat hP hP0 hr hS.1⟩
end LinearTraceMaximization

/-! ### 5. Diagonal Bounds, 1D Specialization, and `Fin 2` Witnesses -/

section DiagonalOneDAndWitnesses

private lemma cfc_sqrt_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) :=
  CFC.sqrt_unique
    (by rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hd i))
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (d i)))

section DiagSqrt
attribute [local instance] Classical.decEq
/-- For any positive semidefinite matrix `S`, `(CFC.sqrt S) i i ≤ √(S i i)`. -/
theorem diag_cfcSqrt_le_sqrt_diag {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i : ι) : (CFC.sqrt S) i i ≤ Real.sqrt (S i i) := by
  let R := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hdiag : (R i i) ^ 2 ≤ S i i := by
    have hsum : (R i i) ^ 2 ≤ ∑ j : ι, R i j * R j i := by
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ R i j * R j i := fun j _ ↦ by
        rw [show R j i = R i j from (congrFun (congrFun hR_psd.isHermitian.eq j) i).symm, ← sq]
        exact sq_nonneg _
      simpa [sq] using Finset.single_le_sum hnn (Finset.mem_univ i)
    rwa [← Matrix.mul_apply, hR_sq] at hsum
  exact Real.le_sqrt_of_sq_le hdiag
end DiagSqrt
/-- **Diagonal entry lower bound on Gelbrich squared distance**:
`∑ i, (√(S i i) - 1) ^ 2 ≤ gaussianWassersteinSq 0 0 S 1` for `S.PosSemidef`. -/
theorem sum_sqrt_diag_sub_one_sq_le_gaussianWassersteinSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∑ i : ι, (Real.sqrt (S i i) - 1) ^ 2 ≤
      TauCeti.gaussianWassersteinSq 0 0 S (1 : Matrix ι ι ℝ) := by
  have hsqrt_id : CFC.sqrt (CFC.sqrt S * (1 : Matrix ι ι ℝ) * CFC.sqrt S) = CFC.sqrt S := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  have htr_le : (CFC.sqrt S).trace ≤ ∑ i : ι, Real.sqrt (S i i) :=
    Finset.sum_le_sum fun i _ ↦ diag_cfcSqrt_le_sqrt_diag hS i
  have hsum : ∑ i : ι, (Real.sqrt (S i i) - 1) ^ 2 =
      S.trace + (1 : Matrix ι ι ℝ).trace - 2 * ∑ i : ι, Real.sqrt (S i i) := by
    have hterm (i : ι) : (Real.sqrt (S i i) - 1) ^ 2 = S i i + 1 - 2 * Real.sqrt (S i i) := by
      rw [sub_sq, Real.sq_sqrt hS.diag_nonneg]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Matrix.trace]
  rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    hsqrt_id, hsum]; linarith
private lemma fin_one_const_eq_diagonal (c : ℝ) :
    (fun _ _ : Fin 1 ↦ c : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
  ext i j; fin_cases i; fin_cases j; simp

/-- **1D scalar specialization** (`ι = Fin 1`). -/
theorem gaussianWassersteinSq_fin_one {σ σhat : ℝ} (hσ : 0 ≤ σ) (hσhat : 0 ≤ σhat) :
    let S : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ σ ^ 2
    let Shat : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ σhat ^ 2
    TauCeti.gaussianWassersteinSq 0 0 S Shat = (σ - σhat) ^ 2 ∧
      Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 S Shat) = |σ - σhat| := by
  intro S Shat
  have hS : S = Matrix.diagonal (fun _ : Fin 1 ↦ σ ^ 2) := fin_one_const_eq_diagonal (σ ^ 2)
  have hShat : Shat = Matrix.diagonal (fun _ : Fin 1 ↦ σhat ^ 2) :=
    fin_one_const_eq_diagonal (σhat ^ 2)
  have hsqrtS : CFC.sqrt S = Matrix.diagonal (fun _ : Fin 1 ↦ σ) := by
    rw [hS, cfc_sqrt_diagonal (fun _ ↦ sq_nonneg σ)]; simp [Real.sqrt_sq hσ]
  have hsqrtProd : CFC.sqrt (CFC.sqrt S * Shat * CFC.sqrt S) =
      Matrix.diagonal (fun _ : Fin 1 ↦ σ * σhat) := by
    have hprod : CFC.sqrt S * Shat * CFC.sqrt S =
        Matrix.diagonal (fun _ : Fin 1 ↦ (σ * σhat) ^ 2) := by
      rw [hsqrtS, hShat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext _; ring
    rw [hprod, cfc_sqrt_diagonal (fun _ ↦ sq_nonneg _)]; simp [Real.sqrt_sq (mul_nonneg hσ hσhat)]
  have hsq : TauCeti.gaussianWassersteinSq 0 0 S Shat = (σ - σhat) ^ 2 := by
    rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      hsqrtProd, hS, hShat]; simp only [Matrix.trace_diagonal, Fin.sum_univ_one]; ring
  exact ⟨hsq, by rw [hsq, Real.sqrt_sq_eq_abs]⟩

/-- 1D scalar Gelbrich-ball membership equivalence. -/
theorem mem_gelbrichCovBall_fin_one_iff {σ σhat r : ℝ} (hσ : 0 ≤ σ) (hσhat : 0 ≤ σhat) :
    let S : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ σ ^ 2
    let Shat : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ σhat ^ 2
    S ∈ gelbrichCovBall Shat r ↔ |σ - σhat| ≤ r := by
  intro S Shat; rw [mem_gelbrichCovBall_iff, (gaussianWassersteinSq_fin_one hσ hσhat).2]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [show S = Matrix.diagonal (fun _ : Fin 1 ↦ σ ^ 2) from fin_one_const_eq_diagonal (σ ^ 2)]
  exact posSemidef_diagonal_iff.mpr fun _ ↦ sq_nonneg σ

private lemma bw_diag_fin_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal ![a, b]) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (Real.sqrt a - 1) ^ 2 + (Real.sqrt b - 1) ^ 2 := by
  have hd : ∀ i : Fin 2, 0 ≤ ![a, b] i := fun i ↦ by fin_cases i <;> assumption
  rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    Matrix.mul_one, cfc_sqrt_diagonal hd, Matrix.diagonal_mul_diagonal,
    cfc_sqrt_diagonal fun i ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  simp only [Matrix.trace_diagonal, Matrix.trace_one, Fintype.card_fin, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sub_sq, sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, ← Real.sqrt_mul ha, Real.sqrt_mul_self ha,
    ← Real.sqrt_mul hb, Real.sqrt_mul_self hb]; ring

/-- **Non-vacuity and geometry witness on `Fin 2`**. -/
theorem gelbrichCovBall_one_fin_two_witness :
    Convex ℝ (gelbrichCovBall (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) ∧
      IsCompact (gelbrichCovBall (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) ∧
      Matrix.diagonal ![(4 : ℝ), 1] ∈ gelbrichCovBall (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ∧
      Real.sqrt (TauCeti.gaussianWassersteinSq 0 0
        (Matrix.diagonal ![(4 : ℝ), 1]) (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 ∧
      Matrix.diagonal ![(1 : ℝ), 0] ∈ gelbrichCovBall (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ∧
      Matrix.diagonal ![(1 : ℝ), 0] ∉
        gelbrichCovBallLowerBound (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 2) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉ gelbrichCovBall (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbw41 : TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal ![(4 : ℝ), 1])
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [bw_diag_fin_two 4 1 (by norm_num) (by norm_num), h4, Real.sqrt_one]; norm_num
  have hbw10 : TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal ![(1 : ℝ), 0])
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [bw_diag_fin_two 1 0 (by norm_num) (by norm_num), Real.sqrt_one, Real.sqrt_zero]; norm_num
  have hbw0 : TauCeti.gaussianWassersteinSq 0 0 (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
    rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    simp [Matrix.trace_one]
  refine ⟨convex_gelbrichCovBall PosSemidef.one 1, isCompact_gelbrichCovBall PosSemidef.one 1,
    ⟨posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
      by rw [hbw41, Real.sqrt_one]⟩, by rw [hbw41, Real.sqrt_one],
    ⟨posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
      by rw [hbw10, Real.sqrt_one]⟩,
    fun hmem ↦ by
      have hdiag := (Matrix.le_iff.mp hmem.2).diag_nonneg (i := 1)
      simp [Algebra.algebraMap_eq_smul_one] at hdiag; norm_num at hdiag,
    fun hmem ↦ by
      have hle := hmem.2; rw [hbw0] at hle
      have h2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith⟩
/-- **Closed-form linear trace maximization witness on `Fin 2`**. -/
theorem gelbrichCovBall_linearMax_fin_two_witness :
    let Shat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
    ∃ (hShat : Shat.PosDef) (hP : P.PosSemidef) (hPne : P ≠ 0),
      maxEigenvalue hP.isHermitian = 1 ∧ gelbrichDualParam hShat hP hPne (zero_lt_one' ℝ) = 2 ∧
      gelbrichCandidate Shat P 2 = Matrix.diagonal ![(4 : ℝ), 1] ∧
      (P * Matrix.diagonal ![(4 : ℝ), 1]).trace = 4 ∧
      ∀ S ∈ gelbrichCovBall Shat 1,
        (P * S).trace ≤ 4 ∧ ((P * S).trace = 4 ↔ S = Matrix.diagonal ![(4 : ℝ), 1]) := by
  intro Shat P
  have hShat : Shat.PosDef := PosDef.one
  have hP : P.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hPne : P ≠ 0 := fun h0 ↦ by have h := congrFun (congrFun h0 0) 0; simp [P] at h
  have hlam_eq : maxEigenvalue hP.isHermitian = 1 := by
    refine le_antisymm ?_ ?_
    · have hPle : P ≤ algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) 1 := by
        rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, one_smul,
          show (1 : Matrix (Fin 2) (Fin 2) ℝ) - P = Matrix.diagonal ![(0 : ℝ), 1] by
            ext i j; fin_cases i <;> fin_cases j <;> simp [P], posSemidef_diagonal_iff]
        intro i; fin_cases i <;> norm_num
      rw [le_algebraMap_iff_spectrum_le (ha := hP.isHermitian.isSelfAdjoint),
        hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hPle
      exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hPle _ ⟨i, rfl⟩
    · have hmem : (1 : ℝ) ∈ spectrum ℝ P := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul,
          Matrix.isUnit_iff_isUnit_det,
          show (1 : Matrix (Fin 2) (Fin 2) ℝ) - P = Matrix.diagonal ![(0 : ℝ), 1] by
            ext i j; fin_cases i <;> fin_cases j <;> simp [P],
          Matrix.det_diagonal, Fin.prod_univ_two]; simp
      rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
      obtain ⟨i, hi⟩ := hmem; exact hi ▸ le_maxEigenvalue hP.isHermitian i
  have hinv2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P)⁻¹ =
      Matrix.diagonal ![(1 : ℝ), (1 / 2 : ℝ)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply]; norm_num
  have hdual2 : dualObjective Shat P 2 = 1 ^ 2 := by
    rw [dualObjective_def, hinv2, show Shat = 1 from rfl, Matrix.one_mul,
      show P ^ 2 * Matrix.diagonal ![(1 : ℝ), (1 / 2 : ℝ)] ^ 2 = Matrix.diagonal ![(1 : ℝ), 0] by
        rw [sq, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply],
      Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hgamma : gelbrichDualParam hShat hP hPne (zero_lt_one' ℝ) = 2 :=
    (gelbrichDualParam_eq hShat hP hPne (zero_lt_one' ℝ) (by rw [hlam_eq]; norm_num) hdual2).symm
  have hcand : gelbrichCandidate Shat P 2 = Matrix.diagonal ![(4 : ℝ), 1] := by
    rw [gelbrichCandidate_def, hinv2, show Shat = 1 from rfl, Matrix.mul_one,
      Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have htr4 : (P * Matrix.diagonal ![(4 : ℝ), 1]).trace = 4 := by
    rw [show P * Matrix.diagonal ![(4 : ℝ), 1] = Matrix.diagonal ![(4 : ℝ), 0] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply],
      Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  refine ⟨hShat, hP, hPne, hlam_eq, hgamma, hcand, htr4, fun S hS ↦ ?_⟩
  have hle := trace_mul_le_trace_mul_gelbrichCandidate hShat hP hPne (zero_lt_one' ℝ) hS
  have heq_iff := trace_mul_eq_trace_mul_gelbrichCandidate_iff hShat hP hPne (zero_lt_one' ℝ) hS
  rw [hgamma, hcand, htr4] at hle heq_iff; exact ⟨hle, heq_iff⟩

/-- **Non-uniqueness sharpness witness when `P = 0` on `Fin 2`**. -/
theorem gelbrichCovBall_zero_nonunique_fin_two_witness :
    let Shat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(4 : ℝ), 1]
    Shat ∈ gelbrichCovBallLowerBound Shat 1 1 ∧ S₂ ∈ gelbrichCovBallLowerBound Shat 1 1 ∧
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) * Shat).trace = 0 ∧
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) * S₂).trace = 0 ∧ Shat ≠ S₂ := by
  intro Shat S₂
  have h2_lb : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) 1 ≤ S₂ := by
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, one_smul,
      show S₂ - (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![(3 : ℝ), 0] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S₂]; norm_num, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hne : Shat ≠ S₂ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [Shat, S₂] at h00
  exact ⟨self_mem_gelbrichCovBallLowerBound PosSemidef.one zero_le_one
      (by rw [Algebra.algebraMap_eq_smul_one, one_smul]),
    ⟨gelbrichCovBall_one_fin_two_witness.2.2.1, h2_lb⟩, by simp, by simp, hne⟩

end DiagonalOneDAndWitnesses
end MeasureTheory
end
