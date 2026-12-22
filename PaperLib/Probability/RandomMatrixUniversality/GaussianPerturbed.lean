module

public import PaperLib.Probability.RandomMatrixUniversality.GaussianConcentration
public import PaperLib.Probability.RandomMatrixUniversality.JohanssonPhase
public import TauCeti.Probability.Distributions.Semicircle.LocationScale

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Uniform-in-`D` Exterior Resolvent Concentration for Perturbed Generalized Gaussian Matrices

This file bridges the exterior Gaussian concentration machinery (`GaussianConcentration`,
`GaussianOpNorm`, `GaussianCutoffBounds`, `GaussianSemicircleMean`) with the Johansson
steepest-descent Cauchy transform API (`JohanssonPhase.empiricalCauchy`,
`JohanssonPhase.scaledSemicircleCauchy`) for perturbed generalized Gaussian profile matrices
`H_N(g) = gaussianProfileMatrix (a N) g + D`, where `a N` is an arbitrary symmetric nonnegative
variance profile satisfying `a N u v ≤ c₂ / N` and `|∑_j a N i j - (1 - t)| ≤ c₃ / N`,
and `D` is an arbitrary deterministic Hermitian perturbation with bounded operator norm
`‖D‖ ≤ M_D`, normalized diagonal `L¹` norm `(∑_i ‖D_{ii}‖) / N ≤ L`, and normalized Frobenius
norm squared `(∑_{i,j} ‖D_{ij}‖²) / N ≤ F`.

## Main Results

* `ProbabilityTheory.gueScaledProfile`: constant variance profile `(1 - t) / N`.
* `ProbabilityTheory.empiricalCauchy_eigenvalues_eq_neg_inv_mul_trace` and
  `ProbabilityTheory.scaledSemicircleCauchy_eq_neg_resolventTransform`: exact sign bridge between
  `JohanssonPhase` and `TauCeti`'s resolvent transforms.
* `ProbabilityTheory.trace_resolvent_add_sub_resolvent`: exact second-order resolvent trace
  expansion splitting `D = D_diag + D_off`.
* `ProbabilityTheory.exists_uniform_measure_perturbed_empiricalCauchy_deriv_gt_le`: non-asymptotic
  **uniform-in-`D`** probability bound `≤ ENNReal.ofReal (C₁ / N² + C₃ / (N * ε))` for the `m`-th
  derivative of `empiricalCauchy (eig (A_N + D)) - scaledSemicircleCauchy t` on any compact
  `K ⊆ ℂ \ [-(2√(1 - t) + M_D), 2√(1 - t) + M_D]`.
* `ProbabilityTheory.exists_uniform_measure_perturbed_eigenvalues_bad_le`: bundled uniform-in-`D`
  good-event bound combining eigenvalue support `|λ_i| ≤ 2√(1 - t) + M_D + δ_tail` with uniform
  bounds on `K` for derivatives `m = 0, 1, 2, 3`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Scaled GUE Variance Profile -/

/-- Constant GUE entry-variance profile `(1 - t) / N` corresponding to `√(1 - t) GUE(N)`. -/
def gueScaledProfile (t : ℝ) (N : ℕ) : Fin N → Fin N → ℝ :=
  fun _ _ ↦ (1 - t) / (N : ℝ)

/-- Definitional evaluation of `ProbabilityTheory.gueScaledProfile`. -/
@[simp] theorem gueScaledProfile_apply (t : ℝ) (N : ℕ) (i j : Fin N) :
    gueScaledProfile t N i j = (1 - t) / (N : ℝ) := (rfl)

/-- `gueScaledProfile t N` is symmetric in its matrix indices. -/
theorem gueScaledProfile_symm (t : ℝ) (N : ℕ) (u v : Fin N) :
    gueScaledProfile t N u v = gueScaledProfile t N v u := (rfl)

/-- `gueScaledProfile t N` is entrywise nonnegative whenever `t ≤ 1`. -/
theorem gueScaledProfile_nonneg {t : ℝ} (ht : t ≤ 1) (N : ℕ) (u v : Fin N) :
    0 ≤ gueScaledProfile t N u v :=
  div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg N)

/-- Each row of `gueScaledProfile t N` sums to `1 - t` for `N > 0`. -/
theorem sum_gueScaledProfile_eq (t : ℝ) {N : ℕ} (hN : 0 < N) (i : Fin N) :
    ∑ j : Fin N, gueScaledProfile t N i j = 1 - t := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [gueScaledProfile_apply, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hN0]

/-- Row-sum deviation of `gueScaledProfile t N` from `1 - t` is identically `0` for all `N`. -/
theorem abs_sum_gueScaledProfile_sub (t : ℝ) (N : ℕ) (i : Fin N) :
    |∑ j : Fin N, gueScaledProfile t N i j - (1 - t)| ≤ 0 / (N : ℝ) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [sum_gueScaledProfile_eq t (Nat.succ_pos n) i, sub_self, abs_zero, zero_div]

/-! ### Section 2: Sign Bridge with `JohanssonPhase` -/

/-- Off the spectrum (whenever `H - z • 1` is a unit), `empiricalCauchy hH.eigenvalues z` equals
`-N⁻¹ Tr((H - z • 1)⁻¹)`. -/
theorem empiricalCauchy_eigenvalues_eq_neg_inv_mul_trace {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) {z : ℂ} (hu : IsUnit (H - z • 1)) :
    empiricalCauchy hH.eigenvalues z = -((N : ℂ)⁻¹ * (H - z • 1)⁻¹.trace) := by
  have hz : z ∉ spectrum ℂ H := by
    rw [spectrum.mem_iff]
    intro hnotu
    have hneg : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - H) := by
      simpa [neg_sub] using hu.neg
    exact hnotu (by simpa [Algebra.algebraMap_eq_smul_one] using hneg)
  rw [empiricalCauchy_def, hH.trace_inv_sub_smul_one hz]
  have hsum : ∑ j : Fin N, (z - (hH.eigenvalues j : ℂ))⁻¹ =
      -(∑ j : Fin N, ((hH.eigenvalues j : ℂ) - z)⁻¹) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← inv_neg, neg_sub]
  rw [hsum, mul_neg]
  rfl

/-- For every `t < 1` and `z : ℂ`, `scaledSemicircleCauchy t z` equals the negative of TauCeti's
`resolventTransform (semicircleReal 0 ⟨1 - t, _⟩) z`. -/
theorem scaledSemicircleCauchy_eq_neg_resolventTransform {t : ℝ} (ht : t < 1) (z : ℂ) :
    scaledSemicircleCauchy t z =
      -resolventTransform (semicircleReal 0 ⟨1 - t, sub_nonneg.mpr ht.le⟩) z := by
  let v : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht.le⟩
  have hv : 0 < v := by
    change (0 : ℝ) < 1 - t
    linarith
  have hd_nn (x : ℝ) : 0 ≤ scaledSemicircleDensity t x := by
    rw [scaledSemicircleDensity_def]
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.sqrt_nonneg _)
  let d : ℝ → ℝ≥0 := fun x ↦ ⟨scaledSemicircleDensity t x, hd_nn x⟩
  have hd_meas : Measurable d := by
    refine Measurable.nnreal_mk ?_
    have hcont : Continuous (scaledSemicircleDensity t) := by
      have : scaledSemicircleDensity t =
          fun x ↦ (2 * Real.pi * (1 - t))⁻¹ * Real.sqrt (4 * (1 - t) - x ^ 2) := by
        ext x; exact scaledSemicircleDensity_def t x
      rw [this]; fun_prop
    exact hcont.measurable
  have hmeas_eq : semicircleReal 0 v = volume.withDensity (fun x ↦ (d x : ℝ≥0∞)) := by
    rw [semicircleReal_eq_withDensity 0 hv]
    congr 1; ext x
    rw [show (2 * Real.pi * (v : ℝ))⁻¹ * Real.sqrt (4 * (v : ℝ) - (x - 0) ^ 2) =
      scaledSemicircleDensity t x by simp [v, scaledSemicircleDensity_def]; rfl,
      ENNReal.ofReal_eq_coe_nnreal (hd_nn x)]
    rfl
  have hres : resolventTransform (semicircleReal 0 v) z =
      ∫ x, scaledSemicircleDensity t x • ((x : ℂ) - z)⁻¹ ∂volume := by
    rw [resolventTransform_apply, hmeas_eq, integral_withDensity_eq_integral_smul hd_meas]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hr : resolvent (R := ℝ) z x = ((x : ℂ) - z)⁻¹ := by
      simp [resolvent, Ring.inverse_eq_inv']
    rw [hr]
    rfl
  have hcompl : ∀ x ∉ Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
      scaledSemicircleDensity t x • ((x : ℂ) - z)⁻¹ = 0 := by
    intro x hx
    have hsq : 4 * (1 - t) - x ^ 2 ≤ 0 := by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.le
      have hr2 : (2 * Real.sqrt (1 - t)) ^ 2 = 4 * (1 - t) := by
        rw [mul_pow, Real.sq_sqrt h1t]; ring
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · nlinarith [Real.sqrt_nonneg (1 - t)]
      · nlinarith [Real.sqrt_nonneg (1 - t)]
    have h0 : scaledSemicircleDensity t x = 0 := by
      rw [scaledSemicircleDensity_def, Real.sqrt_eq_zero_of_nonpos hsq, mul_zero]
    rw [h0, zero_smul]
  rw [hres, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    scaledSemicircleCauchy_def, ← MeasureTheory.integral_neg]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  have hinv : (z - (x : ℂ))⁻¹ = -((x : ℂ) - z)⁻¹ := by rw [← inv_neg, neg_sub]
  rw [Complex.real_smul, hinv]
  ring

/-- Combined sign bridge for the difference `empiricalCauchy - scaledSemicircleCauchy`. -/
theorem empiricalCauchy_sub_scaledSemicircleCauchy_eq_neg {N : ℕ} {t : ℝ} (ht : t < 1)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) {z : ℂ} (hu : IsUnit (H - z • 1)) :
    empiricalCauchy hH.eigenvalues z - scaledSemicircleCauchy t z =
      -((N : ℂ)⁻¹ * (H - z • 1)⁻¹.trace -
        resolventTransform (semicircleReal 0 ⟨1 - t, sub_nonneg.mpr ht.le⟩) z) := by
  rw [empiricalCauchy_eigenvalues_eq_neg_inv_mul_trace hH hu,
    scaledSemicircleCauchy_eq_neg_resolventTransform ht z]
  ring

/-! ### Section 3: Deterministic Second-Order Resolvent Perturbation & Trace Bounds -/

/-- The diagonal part of a Hermitian matrix is Hermitian. -/
theorem isHermitian_diagonal_diag {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ} (hD : D.IsHermitian) :
    (Matrix.diagonal (Matrix.diag D)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diag_apply]
  by_cases hij : i = j
  · subst hij
    have h := congr_fun (congr_fun hD i) i
    simpa [Matrix.conjTranspose_apply] using h
  · simp [hij, Ne.symm hij]

/-- The off-diagonal part `D - diagonal (diag D)` of a Hermitian matrix is Hermitian. -/
theorem isHermitian_sub_diagonal_diag {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ} (hD : D.IsHermitian) :
    (D - Matrix.diagonal (Matrix.diag D)).IsHermitian :=
  hD.sub (isHermitian_diagonal_diag hD)

/-- Every matrix entry is bounded in norm by the Euclidean operator norm `‖D‖`. -/
private lemma norm_entry_le_l2_opNorm {N : ℕ} (D : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖D i j‖ ≤ ‖D‖ := by
  let e : EuclideanSpace ℂ (Fin N) := (EuclideanSpace.equiv (Fin N) ℂ).symm (Pi.single j (1 : ℂ))
  have he : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ k : Fin N, ‖e k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [e]
      · intro b _ hb; simp [e, hb]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hsum, Real.sqrt_one]
  have hval : (Matrix.toEuclideanLin D e) i = D i j := by
    simp [Matrix.mulVec, dotProduct, e]
  have h1 : ‖D i j‖ ≤ ‖Matrix.toEuclideanLin D e‖ := by
    rw [← hval, EuclideanSpace.norm_eq]
    have hsq : ‖(Matrix.toEuclideanLin D e) i‖ ^ 2 ≤
        ∑ k : Fin N, ‖(Matrix.toEuclideanLin D e) k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin N ↦ ‖(Matrix.toEuclideanLin D e) k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have h2 : ‖Matrix.toEuclideanLin D e‖ ≤ ‖D‖ * ‖e‖ := by
    rw [Matrix.l2_opNorm_def]
    simpa [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap'] using
      ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin N) (n := Fin N)).trans
        LinearMap.toContinuousLinearMap D).le_opNorm e
  rw [he, mul_one] at h2
  exact h1.trans h2

/-- The Euclidean operator norm of the diagonal part `diagonal (diag D)` is at most `‖D‖`. -/
theorem l2_opNorm_diagonal_diag_le {N : ℕ} (D : Matrix (Fin N) (Fin N) ℂ) :
    ‖Matrix.diagonal (Matrix.diag D)‖ ≤ ‖D‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun x ↦ ?_
  rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin N, ‖(Matrix.toEuclideanLin (Matrix.diagonal (Matrix.diag D)) x) i‖ ^ 2 ≤
      ‖D‖ ^ 2 * ∑ i : Fin N, ‖x i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hval : (Matrix.toEuclideanLin (Matrix.diagonal (Matrix.diag D)) x) i = D i i * x i := by
      simp [Matrix.mulVec_diagonal]
    rw [hval, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_l2_opNorm D i i) 2) (sq_nonneg _)
  calc Real.sqrt (∑ i : Fin N, ‖(Matrix.toEuclideanLin (Matrix.diagonal (Matrix.diag D)) x) i‖ ^ 2)
      ≤ Real.sqrt (‖D‖ ^ 2 * ∑ i : Fin N, ‖x i‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖D‖ * Real.sqrt (∑ i : Fin N, ‖x i‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The off-diagonal part `D - diagonal (diag D)` has operator norm at most `2 * ‖D‖`. -/
theorem l2_opNorm_sub_diagonal_diag_le {N : ℕ} (D : Matrix (Fin N) (Fin N) ℂ) :
    ‖D - Matrix.diagonal (Matrix.diag D)‖ ≤ 2 * ‖D‖ :=
  (norm_sub_le D _).trans (by linarith [l2_opNorm_diagonal_diag_le D])

/-- Second resolvent identity (left form):
`(A + D - z)⁻¹ - (A - z)⁻¹ = -(A - z)⁻¹ D (A + D - z)⁻¹`. -/
theorem resolvent_add_sub_resolvent_eq_left {N : ℕ} (A D : Matrix (Fin N) (Fin N) ℂ) {z : ℂ}
    (huA : IsUnit (A - z • 1)) (huAD : IsUnit (A + D - z • 1)) :
    (A + D - z • 1)⁻¹ - (A - z • 1)⁻¹ =
      -((A - z • 1)⁻¹ * D * (A + D - z • 1)⁻¹) := by
  have hLA : (A - z • 1)⁻¹ * (A - z • 1) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huA)
  have hRAD : (A + D - z • 1) * (A + D - z • 1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huAD)
  have hdiff : D = (A + D - z • 1) - (A - z • 1) := by abel
  have hprod : (A - z • 1)⁻¹ * D * (A + D - z • 1)⁻¹ = (A - z • 1)⁻¹ - (A + D - z • 1)⁻¹ := by
    calc (A - z • 1)⁻¹ * D * (A + D - z • 1)⁻¹
        = (A - z • 1)⁻¹ * ((A + D - z • 1) - (A - z • 1)) * (A + D - z • 1)⁻¹ := by rw [← hdiff]
      _ = (A - z • 1)⁻¹ * ((A + D - z • 1) * (A + D - z • 1)⁻¹) -
          ((A - z • 1)⁻¹ * (A - z • 1)) * (A + D - z • 1)⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (A - z • 1)⁻¹ (A + D - z • 1)]
      _ = (A - z • 1)⁻¹ - (A + D - z • 1)⁻¹ := by
          rw [hRAD, Matrix.mul_one, hLA, Matrix.one_mul]
  rw [hprod, neg_sub]

/-- Second resolvent identity (right form):
`(A + D - z)⁻¹ - (A - z)⁻¹ = -(A + D - z)⁻¹ D (A - z)⁻¹`. -/
theorem resolvent_add_sub_resolvent_eq_right {N : ℕ} (A D : Matrix (Fin N) (Fin N) ℂ) {z : ℂ}
    (huA : IsUnit (A - z • 1)) (huAD : IsUnit (A + D - z • 1)) :
    (A + D - z • 1)⁻¹ - (A - z • 1)⁻¹ =
      -((A + D - z • 1)⁻¹ * D * (A - z • 1)⁻¹) := by
  have hRA : (A - z • 1) * (A - z • 1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huA)
  have hLAD : (A + D - z • 1)⁻¹ * (A + D - z • 1) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huAD)
  have hdiff : D = (A + D - z • 1) - (A - z • 1) := by abel
  have hprod : (A + D - z • 1)⁻¹ * D * (A - z • 1)⁻¹ = (A - z • 1)⁻¹ - (A + D - z • 1)⁻¹ := by
    calc (A + D - z • 1)⁻¹ * D * (A - z • 1)⁻¹
        = (A + D - z • 1)⁻¹ * ((A + D - z • 1) - (A - z • 1)) * (A - z • 1)⁻¹ := by rw [← hdiff]
      _ = ((A + D - z • 1)⁻¹ * (A + D - z • 1)) * (A - z • 1)⁻¹ -
          (A + D - z • 1)⁻¹ * ((A - z • 1) * (A - z • 1)⁻¹) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (A + D - z • 1)⁻¹ (A - z • 1)]
      _ = (A - z • 1)⁻¹ - (A + D - z • 1)⁻¹ := by
          rw [hLAD, Matrix.one_mul, hRA, Matrix.mul_one]
  rw [hprod, neg_sub]

/-- Exact second-order trace perturbation identity splitting `D = D_off + D_diag`. -/
theorem trace_resolvent_add_sub_resolvent {N : ℕ} (A D : Matrix (Fin N) (Fin N) ℂ) {z : ℂ}
    (huA : IsUnit (A - z • 1)) (huAD : IsUnit (A + D - z • 1)) :
    let R_A := (A - z • 1)⁻¹
    let R := (A + D - z • 1)⁻¹
    let D_diag := Matrix.diagonal (Matrix.diag D)
    let D_off := D - D_diag
    R.trace - R_A.trace =
      -(R_A ^ 2 * D_off).trace - (R_A ^ 2 * D_diag).trace + (R_A ^ 2 * D * R * D).trace := by
  intro R_A R D_diag D_off
  have h1 : R - R_A = -(R_A * D * R) := resolvent_add_sub_resolvent_eq_left A D huA huAD
  have h2 : R = R_A - R * D * R_A := by
    have hr : R - R_A = -(R * D * R_A) := resolvent_add_sub_resolvent_eq_right A D huA huAD
    calc R = (R - R_A) + R_A := by abel
      _ = -(R * D * R_A) + R_A := by rw [hr]
      _ = R_A - R * D * R_A := by abel
  have hmat : R - R_A = -(R_A * D * R_A) + R_A * D * R * D * R_A := by
    calc R - R_A = -(R_A * D * (R_A - R * D * R_A)) := by rw [h1]; nth_rw 1 [h2]
      _ = -(R_A * D * R_A) + R_A * D * R * D * R_A := by
          simp only [Matrix.mul_sub, neg_sub, Matrix.mul_assoc]; abel
  have htr1 : (R_A * D * R_A).trace = (R_A ^ 2 * D).trace := by
    rw [Matrix.trace_mul_comm (R_A * D) R_A, ← Matrix.mul_assoc, sq]
  have htr2 : (R_A * D * R * D * R_A).trace = (R_A ^ 2 * D * R * D).trace := by
    rw [Matrix.trace_mul_comm (R_A * D * R * D) R_A]
    simp only [sq, Matrix.mul_assoc]
  have hsplit : R_A ^ 2 * D = R_A ^ 2 * D_off + R_A ^ 2 * D_diag := by
    rw [← Matrix.mul_add]; congr 1; simp [D_off]
  have htr_sub : R.trace - R_A.trace = (R - R_A).trace := by rw [Matrix.trace_sub]
  rw [htr_sub, hmat, Matrix.trace_add, Matrix.trace_neg, htr1, htr2, hsplit, Matrix.trace_add]
  ring

/-- Deterministic diagonal-perturbation trace bound:
`‖N⁻¹ Tr(M * diagonal (diag D))‖ ≤ B * ((∑_i ‖D i i‖) / N)` whenever `‖M‖ ≤ B`. -/
theorem norm_inv_mul_trace_mul_diagonal_diag_le {N : ℕ} (hN : 0 < N)
    {M D : Matrix (Fin N) (Fin N) ℂ} {B : ℝ} (hB : ‖M‖ ≤ B) :
    ‖(N : ℂ)⁻¹ * (M * Matrix.diagonal (Matrix.diag D)).trace‖ ≤
      B * ((∑ i : Fin N, ‖D i i‖) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have htr : (M * Matrix.diagonal (Matrix.diag D)).trace = ∑ i : Fin N, M i i * D i i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  rw [htr, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, M i i * D i i‖
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖M i i * D i i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, B * ‖D i i‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hNpos.le)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((norm_entry_le_l2_opNorm M i i).trans hB) (norm_nonneg _)
    _ = B * ((∑ i : Fin N, ‖D i i‖) / (N : ℝ)) := by
        rw [← Finset.mul_sum, div_eq_inv_mul]; ring

/-- Columnwise `ℓ²` operator-norm bound on Frobenius norm:
`‖M * D‖_F² ≤ ‖M‖² * ‖D‖_F²`. -/
theorem sum_sq_norm_mul_le {N : ℕ} (M D : Matrix (Fin N) (Fin N) ℂ) :
    ∑ i : Fin N, ∑ j : Fin N, ‖(M * D) i j‖ ^ 2 ≤
      ‖M‖ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun i j ↦ ‖D i j‖ ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let x : EuclideanSpace ℂ (Fin N) := (EuclideanSpace.equiv (Fin N) ℂ).symm (fun i ↦ D i j)
  have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin N, ‖D i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rfl
  have hMx_val (i : Fin N) : (Matrix.toEuclideanLin M x) i = (M * D) i j := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, x]
  have hMx_norm : ‖Matrix.toEuclideanLin M x‖ ^ 2 = ∑ i : Fin N, ‖(M * D) i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hMx_val i]
  have hop : ‖Matrix.toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖ := by
    rw [Matrix.l2_opNorm_def]
    simpa [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap'] using
      ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin N) (n := Fin N)).trans
        LinearMap.toContinuousLinearMap M).le_opNorm x
  rw [← hMx_norm, ← hx_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hop 2

/-- Second-order quadratic trace bound via Cauchy-Schwarz and operator norm:
`‖Tr(M * D * R * D)‖ ≤ ‖M‖ * ‖R‖ * ‖D‖_F²`. -/
theorem norm_trace_mul_mul_mul_le_frobenius_sq {N : ℕ} (M R D : Matrix (Fin N) (Fin N) ℂ) :
    ‖(M * D * R * D).trace‖ ≤ ‖M‖ * ‖R‖ * ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2 := by
  let X := M * D
  let Y := R * D
  have htr : (M * D * R * D).trace = ∑ i : Fin N, ∑ j : Fin N, X i j * Y j i := by
    have hmul : M * D * R * D = X * Y := by simp [X, Y, Matrix.mul_assoc]
    rw [hmul, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
  have hinner (i : Fin N) :
      ∑ j : Fin N, ‖X i j‖ * ‖Y j i‖ ≤
        Real.sqrt (∑ j : Fin N, ‖X i j‖ ^ 2) * Real.sqrt (∑ j : Fin N, ‖Y j i‖ ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖X i j‖) (fun j ↦ ‖Y j i‖)
    have hrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hrt
    exact hrt
  have houter :
      (∑ i : Fin N, Real.sqrt (∑ j : Fin N, ‖X i j‖ ^ 2) * Real.sqrt (∑ j : Fin N, ‖Y j i‖ ^ 2)) ^ 2
        ≤ (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2) * (∑ i : Fin N, ∑ j : Fin N, ‖Y j i‖ ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ Real.sqrt (∑ j : Fin N, ‖X i j‖ ^ 2))
      (fun i ↦ Real.sqrt (∑ j : Fin N, ‖Y j i‖ ^ 2))
    refine hcs.trans_eq ?_
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hX : ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2 ≤
      ‖M‖ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2 := sum_sq_norm_mul_le M D
  have hY : ∑ i : Fin N, ∑ j : Fin N, ‖Y j i‖ ^ 2 ≤
      ‖R‖ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2 := by
    rw [Finset.sum_comm]; exact sum_sq_norm_mul_le R D
  have htri : ‖(M * D * R * D).trace‖ ≤
      ∑ i : Fin N, Real.sqrt (∑ j : Fin N, ‖X i j‖ ^ 2) * Real.sqrt (∑ j : Fin N, ‖Y j i‖ ^ 2) := by
    rw [htr]
    calc ‖∑ i : Fin N, ∑ j : Fin N, X i j * Y j i‖
        ≤ ∑ i : Fin N, ‖∑ j : Fin N, X i j * Y j i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ * ‖Y j i‖ :=
          Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hinner i
  have hsq : ‖(M * D * R * D).trace‖ ^ 2 ≤
      (‖M‖ * ‖R‖ * ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) ^ 2 := by
    calc ‖(M * D * R * D).trace‖ ^ 2
        ≤ (∑ i : Fin N, Real.sqrt (∑ j : Fin N, ‖X i j‖ ^ 2) *
            Real.sqrt (∑ j : Fin N, ‖Y j i‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2) * (∑ i : Fin N, ∑ j : Fin N, ‖Y j i‖ ^ 2) :=
          houter
      _ ≤ (‖M‖ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) *
            (‖R‖ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) :=
          mul_le_mul hX hY (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (by positivity)
      _ = (‖M‖ * ‖R‖ * ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) ^ 2 := by ring
  have hF_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrhs_nn : 0 ≤ ‖M‖ * ‖R‖ * ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2 := by positivity
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at hrt

/-- Deterministic second-order remainder bound for `N⁻¹ Tr(R_A² D R D)`. -/
theorem norm_inv_mul_trace_resolvent_sq_mul_D_mul_R_mul_D_le {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr : 0 < r) {R_A R D : Matrix (Fin N) (Fin N) ℂ} (hRA : ‖R_A‖ ≤ r⁻¹) (hR : ‖R‖ ≤ r⁻¹) :
    ‖(N : ℂ)⁻¹ * (R_A ^ 2 * D * R * D).trace‖ ≤
      r⁻¹ ^ 3 * ((∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hRA2 : ‖R_A ^ 2‖ ≤ r⁻¹ ^ 2 := by
    calc ‖R_A ^ 2‖ = ‖R_A * R_A‖ := by rw [sq]
      _ ≤ ‖R_A‖ * ‖R_A‖ := norm_mul_le R_A R_A
      _ ≤ r⁻¹ * r⁻¹ := mul_le_mul hRA hRA (norm_nonneg _) (by positivity)
      _ = r⁻¹ ^ 2 := by ring
  have hF_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖(R_A ^ 2 * D * R * D).trace‖
      ≤ (N : ℝ)⁻¹ * (‖R_A ^ 2‖ * ‖R‖ * ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_trace_mul_mul_mul_le_frobenius_sq _ _ _)
          (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * (r⁻¹ ^ 2 * r⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul hRA2 hR (norm_nonneg _) (by positivity)) hF_nn) (inv_nonneg.mpr hNpos.le)
    _ = r⁻¹ ^ 3 * ((∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) / (N : ℝ)) := by
        rw [div_eq_inv_mul]; ring

/-- Deterministic Cauchy derivative bound on `ball c (r / 2)` for a function holomorphic on
`closedBall c r` and bounded there by `M`. -/
theorem norm_iteratedDeriv_le_of_differentiableOn_closedBall {φ : ℂ → ℂ} {c w : ℂ} {r M : ℝ}
    (hr : 0 < r) (hφ : DifferentiableOn ℂ φ (closedBall c r))
    (hbd : ∀ ζ ∈ closedBall c r, ‖φ ζ‖ ≤ M) (hw : w ∈ ball c (r / 2)) (m : ℕ) :
    ‖iteratedDeriv m φ w‖ ≤ ((m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m) * M := by
  have hcauchy := hφ.circleIntegral_one_div_sub_pow_smul m
    (Metric.ball_subset_ball (by linarith) hw)
  have hmap_mem (θ : ℝ) : circleMap c r θ ∈ closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
      abs_of_pos hr]
  have hnorm_lhs : ‖(2 * Real.pi * Complex.I / (m.factorial : ℂ)) • iteratedDeriv m φ w‖ =
      (2 * Real.pi / (m.factorial : ℝ)) * ‖iteratedDeriv m φ w‖ := by
    rw [smul_eq_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Complex.norm_natCast]
  have hnorm_int : ‖∮ ζ in C(c, r), (1 / (ζ - w) ^ (m + 1)) • φ ζ‖ ≤
      2 * Real.pi * (2 ^ (m + 1) / r ^ m) * M := by
    rw [circleIntegral]
    have hpt (θ : ℝ) : ‖deriv (circleMap c r) θ • ((1 / (circleMap c r θ - w) ^ (m + 1)) •
        φ (circleMap c r θ))‖ ≤ (2 ^ (m + 1) / r ^ m) * M := by
      have hdist : r / 2 ≤ ‖circleMap c r θ - w‖ := by
        have h1 : ‖circleMap c r θ - c‖ = r := by
          rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
        have h2 : ‖w - c‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have htri : ‖circleMap c r θ - c‖ ≤ ‖circleMap c r θ - w‖ + ‖w - c‖ := by
          simpa using norm_add_le (circleMap c r θ - w) (w - c)
        linarith
      have hd_norm : ‖deriv (circleMap c r) θ‖ = r := by
        rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hr]
      rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, hd_norm, norm_div, norm_one, norm_pow]
      have hinv : 1 / ‖circleMap c r θ - w‖ ^ (m + 1) ≤ 1 / (r / 2) ^ (m + 1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hdist _)
      have hcoeff : r * (1 / (r / 2) ^ (m + 1)) = 2 ^ (m + 1) / r ^ m := by
        rw [div_pow]; field_simp [hr.ne']; ring
      calc r * (1 / ‖circleMap c r θ - w‖ ^ (m + 1) * ‖φ (circleMap c r θ)‖)
          = (r * (1 / ‖circleMap c r θ - w‖ ^ (m + 1))) * ‖φ (circleMap c r θ)‖ := by ring
        _ ≤ (r * (1 / (r / 2) ^ (m + 1))) * M := mul_le_mul (mul_le_mul_of_nonneg_left hinv hr.le)
            (hbd _ (hmap_mem θ)) (norm_nonneg _) (by positivity)
        _ = (2 ^ (m + 1) / r ^ m) * M := by rw [hcoeff]
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := (2 ^ (m + 1) / r ^ m) * M) (fun θ _ ↦ hpt θ)
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hbd_int; linarith
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hcomb : (2 * Real.pi / (m.factorial : ℝ)) * ‖iteratedDeriv m φ w‖ ≤
      (2 * Real.pi / (m.factorial : ℝ)) * (((m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m) * M) := by
    rw [← hnorm_lhs, ← hcauchy]
    exact hnorm_int.trans_eq (by field_simp [hfac_pos.ne', Real.two_pi_pos.ne', hr.ne'])
  exact le_of_mul_le_mul_left hcomb (div_pos Real.two_pi_pos hfac_pos)

/-! ### Section 4: Exterior Cover and Uniform Stochastic Concentration Helpers -/

/-- `L¹` error bound for a bounded continuous complex random variable from its variance and bias. -/
private lemma integral_norm_sub_le_sqrt_var_add_bias {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℂ} {c : ℂ} {M V b : ℝ} (hX_cont : Continuous X) (hX_bd : ∀ g, ‖X g‖ ≤ M)
    (hV0 : 0 ≤ V) (hvar : ∫ g, ‖X g - ∫ h, X h ∂μ‖ ^ 2 ∂μ ≤ V)
    (hbias : ‖(∫ h, X h ∂μ) - c‖ ≤ b) :
    ∫ g, ‖X g - c‖ ∂μ ≤ Real.sqrt V + b := by
  have hX_int : Integrable X μ :=
    Integrable.of_bound hX_cont.aestronglyMeasurable M (Eventually.of_forall hX_bd)
  have hXc_bd : ∀ g, ‖X g - ∫ h, X h ∂μ‖ ≤ 2 * M := fun g ↦ by
    have hmi : ‖∫ h, X h ∂μ‖ ≤ M := (norm_integral_le_integral_norm X).trans
      ((integral_mono hX_int.norm (integrable_const _) hX_bd).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
    exact (norm_sub_le _ _).trans (by linarith [hX_bd g])
  have hXc_int : Integrable (fun g ↦ ‖X g - ∫ h, X h ∂μ‖) μ :=
    Integrable.of_bound (hX_cont.sub continuous_const).norm.aestronglyMeasurable (2 * M)
      (Eventually.of_forall fun g ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hXc_bd g)
  have hXc2_int : Integrable (fun g ↦ ‖X g - ∫ h, X h ∂μ‖ ^ 2) μ :=
    Integrable.of_bound
      ((hX_cont.sub continuous_const).norm.pow 2).aestronglyMeasurable ((2 * M) ^ 2)
      (Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hXc_bd g) 2)
  have hsub_int : Integrable (fun g ↦ ‖X g - c‖) μ :=
    Integrable.of_bound (hX_cont.sub continuous_const).norm.aestronglyMeasurable (M + ‖c‖)
      (Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith [hX_bd g]))
  have htri : ∀ g, ‖X g - c‖ ≤ ‖X g - ∫ h, X h ∂μ‖ + b := fun g ↦ by
    rw [show X g - c = (X g - ∫ h, X h ∂μ) + ((∫ h, X h ∂μ) - c) by ring]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hbias)
  calc ∫ g, ‖X g - c‖ ∂μ
      ≤ ∫ g, (‖X g - ∫ h, X h ∂μ‖ + b) ∂μ :=
        integral_mono hsub_int (hXc_int.add (integrable_const b)) htri
    _ = (∫ g, ‖X g - ∫ h, X h ∂μ‖ ∂μ) + b := by
        rw [integral_add hXc_int (integrable_const b), integral_const, probReal_univ, one_smul]
    _ ≤ Real.sqrt V + b :=
        add_le_add (integral_norm_le_sqrt_of_integral_norm_sq_le hXc_int hXc2_int hV0 hvar) le_rfl

/-- Elementary properties of `kN N = ⌈log(2N) / (2 log(R₂/R₀))⌉₊ + 1` for `N ≥ 1`. -/
private lemma kN_properties {R₀ R₂ : ℝ} (hR₀ : 0 < R₀) (hR₂ : R₀ < R₂) {N : ℕ} (hN1 : 1 ≤ N) :
    let k := Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) + 1
    (k : ℝ) ≤ (1 / Real.log (R₂ / R₀) + 2) * (N : ℝ) ∧
    (N : ℝ) * R₀ ^ (2 * k) ≤ R₂ ^ (2 * k) / 2 := by
  intro k
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hlog_pos : 0 < Real.log (R₂ / R₀) := Real.log_pos ((one_lt_div hR₀).mpr hR₂)
  set q := Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))
  have hkcast : (k : ℝ) = (Nat.ceil q : ℝ) + 1 := by simp [k, q]
  constructor
  · have hceil : (Nat.ceil q : ℝ) ≤ q + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))).le
    have hlogN : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hdiv : q ≤ (N : ℝ) / Real.log (R₂ / R₀) := by
      dsimp only [q]; rw [div_le_div_iff₀ (by positivity) hlog_pos]; nlinarith
    have h1 : (1 / Real.log (R₂ / R₀) + 2) * (N : ℝ) =
        (N : ℝ) / Real.log (R₂ / R₀) + 2 * (N : ℝ) := by ring
    linarith
  · have hlog_ge : Real.log (2 * (N : ℝ)) ≤ (2 * (k : ℝ)) * Real.log (R₂ / R₀) := by
      have h1 : q ≤ (k : ℝ) := by rw [hkcast]; linarith [Nat.le_ceil q]
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * Real.log (R₂ / R₀) by positivity)
      rw [div_mul_cancel₀ _ (mul_pos two_pos hlog_pos).ne'] at h2; linarith
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log (by positivity), show (2 * (k : ℝ)) * Real.log (R₂ / R₀) =
        ((2 * k : ℕ) : ℝ) * Real.log (R₂ / R₀) by push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log (div_pos (hR₀.trans hR₂) hR₀), div_pow] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (pow_nonneg hR₀.le (2 * k))
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hR₀.ne')] at hmul; linarith

/-- Combines a `1/N²` Poincaré variance term with a `k² * p_tail` cutoff term into `C / N²`. -/
private lemma add_k_sq_tail_le_div_sq {A B C_k k p N : ℝ} (hB : 0 ≤ B)
    (hk0 : 0 ≤ k) (hp0 : 0 ≤ p) (hN : 0 < N)
    (hk : k ≤ C_k * N) (hp : p ≤ N⁻¹ ^ 4) :
    A / N ^ 2 + B * k ^ 2 * p ≤ (A + B * C_k ^ 2) / N ^ 2 := by
  have hk2_p : k ^ 2 * p ≤ C_k ^ 2 / N ^ 2 :=
    (mul_le_mul (pow_le_pow_left₀ hk0 hk 2) hp hp0 (by positivity)).trans_eq
      (by field_simp [hN.ne'])
  rw [show B * k ^ 2 * p = B * (k ^ 2 * p) by ring, add_div]
  have h2 : B * (k ^ 2 * p) ≤ B * (C_k ^ 2 / N ^ 2) := mul_le_mul_of_nonneg_left hk2_p hB
  linarith [show B * (C_k ^ 2 / N ^ 2) = B * C_k ^ 2 / N ^ 2 by ring]

/-- Joint continuity of `(g, w) ↦ χ(g) • (A(g) - w • 1)⁻¹ ^ p` on `univ ×ˢ S` whenever `S` stays
at distance `≥ r` from `[-R₃, R₃]`. -/
private lemma continuousOn_specCutoff_mul_resolvent_pow {N : ℕ}
    (a : Fin N → Fin N → ℝ) {k : ℕ} (hk : 0 < k) {R₂ R₃ r : ℝ}
    (hR₂ : 0 < R₂) (hR₂₃ : R₂ < R₃) (hr : 0 < r) {S : Set ℂ}
    (hS : ∀ w ∈ S, ∀ x ∈ Icc (-R₃) R₃, r ≤ ‖(x : ℂ) - w‖) (p : ℕ) :
    ContinuousOn (fun q : (Fin N × Fin N → ℝ) × ℂ ↦
      (specCutoff a k (R₂ ^ (2 * k)) q.1 : ℂ) •
        (gaussianProfileMatrix a q.1 - q.2 • 1)⁻¹ ^ p) (Set.univ ×ˢ S) := by
  set χ := specCutoff a k (R₂ ^ (2 * k))
  set L : ℝ := R₂ ^ (2 * k)
  have hL : 0 < L := pow_pos hR₂ (2 * k)
  have hT_cont : Continuous (fun g ↦ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re) :=
    (contDiff_re_trace_pow a (2 * k)).continuous
  intro q hq
  by_cases hgt : L < ((gaussianProfileMatrix a q.1 ^ (2 * k)).trace).re
  · have hopen : IsOpen ({g | L < ((gaussianProfileMatrix a g ^ (2 * k)).trace).re} ×ˢ
        (Set.univ : Set ℂ)) := (isOpen_lt continuous_const hT_cont).prod isOpen_univ
    refine (continuousAt_const (y := (0 : Matrix (Fin N) (Fin N) ℂ)))
      |>.continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem
        (nhdsWithin_le_nhds (hopen.mem_nhds ⟨hgt, trivial⟩)) fun u hu ↦ ?_) ?_
    · have hz0 : χ u.1 = 0 := specCutoff_eq_zero_of_le a k hL hu.1.le
      simp [hz0]
    · have hz0 : χ q.1 = 0 := specCutoff_eq_zero_of_le a k hL hgt.le
      simp [hz0]
  · have hAlt : ‖gaussianProfileMatrix a q.1‖ < R₃ :=
      (le_of_pow_le_pow_left₀ (by omega) hR₂.le
        ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a q.1) hk).trans
          (not_lt.mp hgt))).trans_lt hR₂₃
    obtain ⟨u0, hux⟩ := isUnit_sub_smul_one_of_forall_Icc
      (isHermitian_gaussianProfileMatrix a q.1) hr hAlt.le (hS q.2 hq.2)
    have haff : ContinuousAt (fun u : (Fin N × Fin N → ℝ) × ℂ ↦
        gaussianProfileMatrix a u.1 - u.2 • (1 : Matrix (Fin N) (Fin N) ℂ)) q :=
      (((contDiff_gaussianProfileMatrix a).continuous.comp continuous_fst).sub
        (continuous_snd.smul continuous_const)).continuousAt
    have hinv_u : ContinuousAt (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
        (gaussianProfileMatrix a q.1 - q.2 • 1) := by
      rw [← hux]; exact (hasFDerivAt_ringInverse (𝕜 := ℂ) u0).continuousAt
    have hinv : ContinuousAt (fun u : (Fin N × Fin N → ℝ) × ℂ ↦
        (gaussianProfileMatrix a u.1 - u.2 • 1)⁻¹) q := by
      have hc := ContinuousAt.comp
        (g := (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ))
        (f := fun u : (Fin N × Fin N → ℝ) × ℂ ↦ gaussianProfileMatrix a u.1 - u.2 • 1)
        hinv_u haff
      simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse] using hc
    have hχc : ContinuousAt (fun u : (Fin N × Fin N → ℝ) × ℂ ↦ (χ u.1 : ℂ)) q :=
      (Complex.ofRealCLM.continuous.comp
        ((contDiff_specCutoff a k L).continuous.comp continuous_fst)).continuousAt
    exact (hχc.smul (hinv.pow p)).continuousWithinAt

/-- Bundles exterior radii `(R₀, R₂, R₃, r)` and a finite cover `s : Finset ℂ` of `K` by
`ball c (r / 2)` whose enlarged compact set `⋃ c ∈ s, closedBall c r` stays at distance `≥ r`
from `[-(R₃ + M_D), R₃ + M_D]`. -/
private lemma exists_exterior_cover_of_isCompact {ρ M_D : ℝ} (hρ : 0 < ρ) (hMD : 0 ≤ M_D)
    {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_out : K ⊆ (((↑) : ℝ → ℂ) ''
      Icc (-(2 * Real.sqrt ρ + M_D)) (2 * Real.sqrt ρ + M_D))ᶜ) :
    ∃ (R₀ R₂ R₃ r : ℝ) (s : Finset ℂ),
      2 * Real.sqrt ρ < R₀ ∧ R₀ < R₂ ∧ R₂ < R₃ ∧ 0 < r ∧
      K ⊆ ⋃ c ∈ s, ball c (r / 2) ∧
      IsCompact (⋃ c ∈ s, closedBall c r) ∧
      ∀ ζ ∈ (⋃ c ∈ s, closedBall c r),
        ∀ x ∈ Icc (-(R₃ + M_D)) (R₃ + M_D), r ≤ ‖(x : ℂ) - ζ‖ := by
  obtain ⟨R₀, R₂, R₃, r, hR₀, hR₂, hR₂₃, hr, hKr_dist⟩ :=
    exists_exterior_radii_of_isCompact hρ hMD hK_comp hK_out
  obtain ⟨s0, hs_sub, hs_fin, hK_cov0⟩ := hK_comp.elim_finite_subcover_image
    (c := fun c : ℂ ↦ ball c (r / 2)) (fun _ _ ↦ isOpen_ball)
    (fun z hz ↦ Set.mem_biUnion hz (mem_ball_self (half_pos hr)))
  let s : Finset ℂ := hs_fin.toFinset
  have hK_cov : K ⊆ ⋃ c ∈ s, ball c (r / 2) := by
    intro z hz
    have h1 := hK_cov0 hz
    simp only [Set.mem_iUnion] at h1 ⊢
    obtain ⟨c, hc, hzc⟩ := h1
    exact ⟨c, hs_fin.mem_toFinset.mpr hc, hzc⟩
  refine ⟨R₀, R₂, R₃, r, s, hR₀, hR₂, hR₂₃, hr, hK_cov,
    s.isCompact_biUnion fun c _ ↦ isCompact_closedBall c r, ?_⟩
  intro ζ hζ x hx
  simp only [Set.mem_iUnion] at hζ
  obtain ⟨c, hc, hζc⟩ := hζ
  exact hKr_dist c (hs_sub (hs_fin.mem_toFinset.mp hc)) ζ hζc x hx

/-- Quantitative non-asymptotic concentration bound for `iteratedDeriv m` of
`N⁻¹ Tr((A_N - w • 1)⁻¹) - resolventTransform (semicircleReal 0 ⟨1 - t, _⟩) w` on `K`. -/
private lemma measure_resolventTrace_sub_semicircle_deriv_gt_le
    {t c₂ R₀ R₂ R₃ r C_mean δ : ℝ} (ht1 : t < 1) (hc₂ : 0 ≤ c₂)
    (hR₀ : 2 * Real.sqrt (1 - t) < R₀) (hR₂ : R₀ < R₂) (hR₂₃ : R₂ < R₃) (hr : 0 < r)
    (hδ : 0 < δ) {s : Finset ℂ} {K : Set ℂ}
    (hK_cov : K ⊆ ⋃ c ∈ s, ball c (r / 2))
    (hKr_d : ∀ ζ ∈ (⋃ c ∈ s, closedBall c r), ∀ x ∈ Icc (-R₃) R₃, r ≤ ‖(x : ℂ) - ζ‖)
    {N : ℕ} (hN1 : 1 ≤ N)
    {a : Fin N → Fin N → ℝ} (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (hmax : ∀ u v, a u v ≤ c₂ / (N : ℝ))
    (hp_le : (gaussianMatrixMeasure N
      {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal ≤ (N : ℝ)⁻¹ ^ 4)
    (hmean : ∀ z ∈ (⋃ c ∈ s, closedBall c r), ∀ i : Fin N,
      let k := Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) + 1
      ‖(∫ g, (specCutoff a k (R₂ ^ (2 * k)) g : ℂ) *
          (gaussianProfileMatrix a g - z • 1)⁻¹ i i
          ∂gaussianMatrixMeasure N) -
        resolventTransform (semicircleReal 0 ⟨1 - t, sub_nonneg.mpr ht1.le⟩) z‖ ≤
        C_mean / (N : ℝ))
    (m : ℕ) :
    gaussianMatrixMeasure N {g | ∃ z ∈ K, δ < ‖iteratedDeriv m (fun w ↦
      (N : ℂ)⁻¹ * (gaussianProfileMatrix a g - w • 1)⁻¹.trace -
      resolventTransform (semicircleReal 0 ⟨1 - t, sub_nonneg.mpr ht1.le⟩) w) z‖} ≤
    gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖} +
      ENNReal.ofReal ((s.card : ℝ) * ((m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m) *
        (Real.sqrt (4 * c₂ / r ^ 4 +
          144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2 * (1 / Real.log (R₂ / R₀) + 2) ^ 2) + C_mean) /
        ((N : ℝ) * δ)) := by
  let ρ := 1 - t
  let C_k := 1 / Real.log (R₂ / R₀) + 2
  let C_V := 4 * c₂ / r ^ 4 + 144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2 * C_k ^ 2
  let C_m := (m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m
  have hρ : 0 < ρ := sub_pos.mpr ht1
  have hR₀_pos : 0 < R₀ := lt_trans (by positivity) hR₀
  have hR₂_pos : 0 < R₂ := hR₀_pos.trans hR₂
  have hNpos_nat : 0 < N := Nat.pos_of_ne_zero (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  obtain ⟨hkN_le, hNR₀⟩ := kN_properties hR₀_pos hR₂ hN1
  set k := Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) + 1
  set χ := specCutoff a k (R₂ ^ (2 * k))
  set L : ℝ := R₂ ^ (2 * k)
  have hL : 0 < L := pow_pos hR₂_pos (2 * k)
  let v : ℝ≥0 := ⟨ρ, hρ.le⟩
  let msc : ℂ → ℂ := fun w ↦ resolventTransform (semicircleReal 0 v) w
  let K_r : Set ℂ := ⋃ c ∈ s, closedBall c r
  have hmsc_cont : ContinuousOn msc K_r := by
    have hopen : IsOpen
        (((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)))ᶜ :=
      (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
    refine ((hopen.analyticOn_iff_analyticOnNhd.mp
      (analyticOn_resolventTransform_semicircleReal v)).continuousOn).mono ?_
    rintro _ hζ ⟨x, hx, rfl⟩
    have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
    have h1 := hKr_d (x : ℂ) hζ x ⟨by linarith, by linarith⟩
    rw [sub_self, norm_zero] at h1; linarith
  let f : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦
    (N : ℂ)⁻¹ * (gaussianProfileMatrix a g - w • 1)⁻¹.trace - msc w
  let F_cut : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦
    (χ g : ℂ) * ((N : ℂ)⁻¹ * (gaussianProfileMatrix a g - w • 1)⁻¹.trace) -
      msc w
  have hmaster := measure_exists_mem_compact_norm_iteratedDeriv_gt_le hr hK_cov m
    (G := {g | ‖gaussianProfileMatrix a g‖ ≤ R₀}) (f := f) (F_cut := F_cut)
    (B := 2 * r⁻¹) (η := (Real.sqrt C_V + C_mean) / (N : ℝ)) (ε := δ) hδ
    (fun g hg c hc w hw ↦ by
      have hw_Kr : w ∈ K_r := Set.mem_biUnion hc hw
      have hu := isUnit_sub_smul_one_of_forall_Icc
        (isHermitian_gaussianProfileMatrix a g) hr
        (hg.trans (hR₂.le.trans hR₂₃.le)) (hKr_d w hw_Kr)
      have htr :=
        ((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt w
          (hasDerivAt_resolvent_matrix (gaussianProfileMatrix a g)
            hu)).const_mul (N : ℂ)⁻¹
      have hmsc_d : DifferentiableAt ℂ msc w := by
        have hopen : IsOpen (((↑) : ℝ → ℂ) ''
            Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)))ᶜ :=
          (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
        have hw_out : w ∉ ((↑) : ℝ → ℂ) ''
            Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)) := by
          rintro ⟨x, hx, rfl⟩
          have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
          have h1 := hKr_d (x : ℂ) hw_Kr x ⟨by linarith, by linarith⟩
          rw [sub_self, norm_zero] at h1; linarith
        exact ((hopen.analyticOn_iff_analyticOnNhd.mp
          (analyticOn_resolventTransform_semicircleReal v)) w hw_out).differentiableAt
      exact (htr.differentiableAt.sub hmsc_d).differentiableWithinAt)
    (fun g hg _ _ _ _ ↦ by
      have h1 : χ g = 1 := specCutoff_eq_one (Nat.succ_pos _) hL
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg _)
          (Nat.cast_nonneg N)).trans hNR₀)
      simp only [f, F_cut, h1, Complex.ofReal_one, one_mul])
    (fun c hc ↦ by
      have h1 := continuousOn_specCutoff_mul_resolvent_pow (k := k) a
        (Nat.succ_pos _) hR₂_pos hR₂₃ hr (S := closedBall c r)
        (fun w hw ↦ hKr_d w (Set.mem_biUnion hc hw)) 1
      have htr0 := continuousOn_const (c := (N : ℂ)⁻¹) |>.mul
        ((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.continuous.comp_continuousOn h1)
      have htr : ContinuousOn (fun p : (Fin N × Fin N → ℝ) × ℂ ↦
          (N : ℂ)⁻¹ * ((χ p.1 : ℂ) •
            (gaussianProfileMatrix a p.1 - p.2 • 1)⁻¹).trace)
          (Set.univ ×ˢ closedBall c r) := by
        convert htr0 using 1; ext ⟨g, w⟩; simp [χ]
      have heq : Function.uncurry F_cut = fun p : (Fin N × Fin N → ℝ) × ℂ ↦
          (N : ℂ)⁻¹ * ((χ p.1 : ℂ) •
            (gaussianProfileMatrix a p.1 - p.2 • 1)⁻¹).trace - msc p.2 := by
        ext ⟨g, w⟩; simp [F_cut, Matrix.trace_smul]; ring
      rw [heq]
      exact htr.sub ((hmsc_cont.mono fun w hw ↦ Set.mem_biUnion hc hw).comp
        continuousOn_snd (fun _ hp ↦ hp.2)))
    (fun c hc g ζ hζ ↦ by
      have hζ_Kr : ζ ∈ K_r := Set.mem_biUnion hc hζ
      have hvar := variance_specCutoff_resolventTrace_add_le hNpos_nat
        hsym hnn hmax hc₂
        Matrix.isHermitian_zero (by simp : ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 0)
        (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀ (fun x hx ↦ hKr_d ζ hζ_Kr x (by simpa using hx))
      have h1 : ‖(χ g : ℂ) * ((N : ℂ)⁻¹ *
          (gaussianProfileMatrix a g - ζ • 1)⁻¹.trace)‖ ≤ r⁻¹ := by
        simpa only [add_zero] using hvar.2.1 g
      have h2 : ‖msc ζ‖ ≤ r⁻¹ := norm_resolventTransform_semicircleReal_le v hr fun x hx ↦ by
        have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
        exact hKr_d ζ hζ_Kr x ⟨by linarith, by linarith⟩
      exact (norm_sub_le _ _).trans (by linarith))
    (fun c hc ζ hζ ↦ by
      have hζ_Kr : ζ ∈ K_r := Set.mem_biUnion hc hζ
      let X : (Fin N × Fin N → ℝ) → ℂ := fun g ↦
        (χ g : ℂ) * ((N : ℂ)⁻¹ * (gaussianProfileMatrix a g - ζ • 1)⁻¹.trace)
      have hvar := variance_specCutoff_resolventTrace_add_le hNpos_nat
        hsym hnn hmax hc₂
        Matrix.isHermitian_zero (by simp : ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 0)
        (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀ (fun x hx ↦ hKr_d ζ hζ_Kr x (by simpa using hx))
      have hV_le : 4 * c₂ / ((N : ℝ) ^ 2 * r ^ 4) +
          (144 * (k : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) *
            (gaussianMatrixMeasure N
              {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal ≤
          C_V / (N : ℝ) ^ 2 := by
        have h1 := add_k_sq_tail_le_div_sq (A := 4 * c₂ / r ^ 4)
          (B := 144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) (by positivity)
          (Nat.cast_nonneg _) ENNReal.toReal_nonneg hNpos hkN_le hp_le
        refine (le_of_eq ?_).trans h1; ring
      have hmean_tr : ‖(∫ h, X h ∂gaussianMatrixMeasure N) - msc ζ‖ ≤ C_mean / (N : ℝ) := by
        have hrow_int (i : Fin N) : Integrable (fun g ↦ (χ g : ℂ) *
            (gaussianProfileMatrix a g - ζ • 1)⁻¹ i i)
            (gaussianMatrixMeasure N) :=
          let hp := variance_specCutoff_resolvent_apply_le hNpos_nat
            hsym hnn hmax hc₂
            (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀ (hKr_d ζ hζ_Kr) i i
          Integrable.of_bound hp.1.continuous.aestronglyMeasurable r⁻¹ (Eventually.of_forall hp.2.1)
        have hEX : ∫ h, X h ∂gaussianMatrixMeasure N =
            (N : ℂ)⁻¹ * ∑ i : Fin N, ∫ h, (χ h : ℂ) *
              (gaussianProfileMatrix a h - ζ • 1)⁻¹ i i
              ∂gaussianMatrixMeasure N := by
          have hrew : X = fun h ↦ (N : ℂ)⁻¹ * ∑ i : Fin N,
              (χ h : ℂ) * (gaussianProfileMatrix a h - ζ • 1)⁻¹ i i := by
            ext h; simp [X, Matrix.trace, Matrix.diag, Finset.mul_sum]; ring_nf
          rw [hrew, integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hrow_int i)]
        have hsub : (∫ h, X h ∂gaussianMatrixMeasure N) - msc ζ =
            (N : ℂ)⁻¹ * ∑ i : Fin N, ((∫ h, (χ h : ℂ) *
              (gaussianProfileMatrix a h - ζ • 1)⁻¹ i i
              ∂gaussianMatrixMeasure N) - msc ζ) := by
          rw [hEX, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hNpos_nat.ne'), one_mul]
        rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
        calc _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(∫ h, (χ h : ℂ) *
                (gaussianProfileMatrix a h - ζ • 1)⁻¹ i i
                ∂gaussianMatrixMeasure N) - msc ζ‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
          _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (C_mean / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hmean ζ hζ_Kr i)
                (inv_nonneg.mpr hNpos.le)
          _ = C_mean / (N : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hNpos.ne']
      have hvar_c : Continuous X := by simpa only [X, add_zero] using hvar.1.continuous
      have hvar_b : ∀ g, ‖X g‖ ≤ r⁻¹ := by simpa only [X, add_zero] using hvar.2.1
      have hvar_v : ∫ g, ‖X g - ∫ h, X h ∂gaussianMatrixMeasure N‖ ^ 2 ∂gaussianMatrixMeasure N ≤
          C_V / (N : ℝ) ^ 2 := by
        have hv0 := hvar.2.2
        simp only [add_zero] at hv0
        exact hv0.trans hV_le
      have hL1 := integral_norm_sub_le_sqrt_var_add_bias (c := msc ζ) hvar_c hvar_b
        (by dsimp only [C_V]; positivity) hvar_v hmean_tr
      rw [Real.sqrt_div (by dsimp only [C_V]; positivity), Real.sqrt_sq hNpos.le] at hL1
      exact hL1.trans_eq (by ring))
  have hcompl_eq : ({g | ‖gaussianProfileMatrix a g‖ ≤ R₀} :
      Set (Fin N × Fin N → ℝ))ᶜ =
      {g | R₀ < ‖gaussianProfileMatrix a g‖} := by
    ext g; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hcompl_eq] at hmaster
  refine hmaster.trans_eq ?_
  congr 2; ring

/-- Quantitative non-asymptotic uniform-in-`B` concentration bound for `iteratedDeriv m` of
`N⁻¹ Tr((A_N - w • 1)⁻¹ ^ 2 * B)` on `K` for ANY zero-diagonal matrix `B` with `‖B‖ ≤ M_B`. -/
private lemma measure_trace_resolvent_sq_mul_offDiag_deriv_gt_le
    {t c₂ M_B R₀ R₂ R₃ r δ : ℝ} (ht1 : t < 1) (hc₂ : 0 ≤ c₂) (hMB : 0 ≤ M_B)
    (hR₀ : 2 * Real.sqrt (1 - t) < R₀) (hR₂ : R₀ < R₂) (hR₂₃ : R₂ < R₃) (hr : 0 < r)
    (hδ : 0 < δ) {s : Finset ℂ} {K : Set ℂ}
    (hK_cov : K ⊆ ⋃ c ∈ s, ball c (r / 2))
    (hKr_d : ∀ ζ ∈ (⋃ c ∈ s, closedBall c r), ∀ x ∈ Icc (-R₃) R₃, r ≤ ‖(x : ℂ) - ζ‖)
    {N : ℕ} (hN1 : 1 ≤ N)
    {a : Fin N → Fin N → ℝ} (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (hmax : ∀ u v, a u v ≤ c₂ / (N : ℝ))
    (hp_le : (gaussianMatrixMeasure N
      {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal ≤ (N : ℝ)⁻¹ ^ 4)
    (B : Matrix (Fin N) (Fin N) ℂ) (hB_norm : ‖B‖ ≤ M_B) (hB_diag : ∀ u, B u u = 0)
    (m : ℕ) :
    gaussianMatrixMeasure N {g | ∃ z ∈ K, δ < ‖iteratedDeriv m (fun w ↦
      (N : ℂ)⁻¹ * (((gaussianProfileMatrix a g - w • 1)⁻¹ ^ 2) * B).trace)
      z‖} ≤
    gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖} +
      ENNReal.ofReal ((s.card : ℝ) * ((m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m) *
        Real.sqrt (16 * c₂ * M_B ^ 2 / r ^ 6 +
          144 * c₂ * (M_B * r⁻¹ ^ 2) ^ 2 / R₂ ^ 2 * (1 / Real.log (R₂ / R₀) + 2) ^ 2) /
        ((N : ℝ) * δ)) := by
  let C_k := 1 / Real.log (R₂ / R₀) + 2
  let C_V := 16 * c₂ * M_B ^ 2 / r ^ 6 + 144 * c₂ * (M_B * r⁻¹ ^ 2) ^ 2 / R₂ ^ 2 * C_k ^ 2
  let C_m := (m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m
  have hR₀_pos : 0 < R₀ := lt_trans (by positivity) hR₀
  have hR₂_pos : 0 < R₂ := hR₀_pos.trans hR₂
  have hNpos_nat : 0 < N := Nat.pos_of_ne_zero (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  obtain ⟨hkN_le, hNR₀⟩ := kN_properties hR₀_pos hR₂ hN1
  set k := Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) + 1
  set χ := specCutoff a k (R₂ ^ (2 * k))
  set L : ℝ := R₂ ^ (2 * k)
  have hL : 0 < L := pow_pos hR₂_pos (2 * k)
  let K_r : Set ℂ := ⋃ c ∈ s, closedBall c r
  let f : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦
    (N : ℂ)⁻¹ * (((gaussianProfileMatrix a g - w • 1)⁻¹ ^ 2) * B).trace
  let F_cut : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦ (χ g : ℂ) * f g w
  have hmaster := measure_exists_mem_compact_norm_iteratedDeriv_gt_le hr hK_cov m
    (G := {g | ‖gaussianProfileMatrix a g‖ ≤ R₀}) (f := f) (F_cut := F_cut)
    (B := M_B * r⁻¹ ^ 2) (η := Real.sqrt C_V / (N : ℝ)) (ε := δ) hδ
    (fun g hg c hc w hw ↦ by
      have hw_Kr : w ∈ K_r := Set.mem_biUnion hc hw
      have hu := isUnit_sub_smul_one_of_forall_Icc
        (isHermitian_gaussianProfileMatrix a g) hr
        (hg.trans (hR₂.le.trans hR₂₃.le)) (hKr_d w hw_Kr)
      have hsq : DifferentiableAt ℂ
          (fun ζ ↦ ((gaussianProfileMatrix a g - ζ • 1)⁻¹ ^ 2) * B) w :=
        ((hasDerivAt_resolvent_matrix (gaussianProfileMatrix a g)
          hu).differentiableAt.pow 2).mul (differentiableAt_const _)
      exact (((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.differentiableAt.comp w
        hsq).const_mul (N : ℂ)⁻¹).differentiableWithinAt)
    (fun g hg _ _ _ _ ↦ by
      have h1 : χ g = 1 := specCutoff_eq_one (Nat.succ_pos _) hL
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg _)
          (Nat.cast_nonneg N)).trans hNR₀)
      simp only [F_cut, h1, Complex.ofReal_one, one_mul])
    (fun c hc ↦ by
      have h1 := continuousOn_specCutoff_mul_resolvent_pow (k := k) a
        (Nat.succ_pos _) hR₂_pos hR₂₃ hr (S := closedBall c r)
        (fun w hw ↦ hKr_d w (Set.mem_biUnion hc hw)) 2
      have htr0 := continuousOn_const (c := (N : ℂ)⁻¹) |>.mul
        ((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.continuous.comp_continuousOn
          (h1.mul (continuousOn_const (c := B))))
      convert htr0 using 1
      ext ⟨g, w⟩
      simp [Function.uncurry, F_cut, f, χ]
      ring)
    (fun c hc g ζ hζ ↦
      (variance_specCutoff_trace_resolvent_sq_mul_le hNpos_nat
        hsym hnn hmax hc₂
        B hB_norm hMB (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀
        (hKr_d ζ (Set.mem_biUnion hc hζ))).2.1 g)
    (fun c hc ζ hζ ↦ by
      have hζ_Kr : ζ ∈ K_r := Set.mem_biUnion hc hζ
      have hvar := variance_specCutoff_trace_resolvent_sq_mul_le hNpos_nat
        hsym hnn hmax hc₂
        B hB_norm hMB (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀ (hKr_d ζ hζ_Kr)
      have hint_uv (u v : Fin N) : Integrable (fun g ↦ (χ g : ℂ) *
          ((gaussianProfileMatrix a g - ζ • 1)⁻¹ ^ 2) u v)
          (gaussianMatrixMeasure N) := by
        let E : Matrix (Fin N) (Fin N) ℂ := Matrix.single v u (1 : ℂ)
        have hE_norm : ‖E‖ ≤ 1 := by
          rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
          rw [one_mul, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
            EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          have hvec (i : Fin N) : (Matrix.toEuclideanLin E x) i = if i = v then x u else 0 := by
            simp [Matrix.mulVec, dotProduct, E, Matrix.single_apply, ite_and, Finset.sum_ite_eq,
              eq_comm]
          simp_rw [hvec]
          have hsum : ∑ i : Fin N, ‖if i = v then x u else 0‖ ^ 2 = ‖x u‖ ^ 2 := by
            rw [Finset.sum_eq_single v]
            · simp
            · intro b _ hb; simp [hb]
            · intro hv; exact (hv (Finset.mem_univ v)).elim
          rw [hsum]
          exact Finset.single_le_sum (f := fun i : Fin N ↦ ‖x i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u)
        have hvE := variance_specCutoff_trace_resolvent_sq_mul_le hNpos_nat
          hsym hnn hmax hc₂
          E hE_norm zero_le_one (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀ (hKr_d ζ hζ_Kr)
        have hrew : (fun g ↦ (χ g : ℂ) *
            ((gaussianProfileMatrix a g - ζ • 1)⁻¹ ^ 2) u v) =
            fun g ↦ (N : ℂ) * ((χ g : ℂ) * ((N : ℂ)⁻¹ *
              (((gaussianProfileMatrix a g - ζ • 1)⁻¹ ^ 2) * E).trace)) := by
          ext g
          have htr : (((gaussianProfileMatrix a g - ζ • 1)⁻¹ ^ 2) * E).trace =
              ((gaussianProfileMatrix a g - ζ • 1)⁻¹ ^ 2) u v := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, E, Matrix.single_apply,
              ite_and, Finset.sum_ite_eq]
          rw [htr]; field_simp [Nat.cast_ne_zero.mpr hNpos_nat.ne']
        rw [hrew]
        exact (Integrable.of_bound hvE.1.continuous.aestronglyMeasurable (1 * r⁻¹ ^ 2)
          (Eventually.of_forall hvE.2.1)).const_mul (N : ℂ)
      have hzero : ∫ h, F_cut h ζ ∂gaussianMatrixMeasure N = 0 :=
        integral_specCutoff_trace_resolvent_sq_mul_eq_zero_of_diag_zero a k L
          ζ B hB_diag hint_uv
      have hV_le : 16 * c₂ * M_B ^ 2 / ((N : ℝ) ^ 2 * r ^ 6) +
          (144 * (k : ℝ) ^ 2 * c₂ * (M_B * r⁻¹ ^ 2) ^ 2 / R₂ ^ 2) *
            (gaussianMatrixMeasure N
              {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal ≤
          C_V / (N : ℝ) ^ 2 := by
        have h1 := add_k_sq_tail_le_div_sq (A := 16 * c₂ * M_B ^ 2 / r ^ 6)
          (B := 144 * c₂ * (M_B * r⁻¹ ^ 2) ^ 2 / R₂ ^ 2) (by positivity)
          (Nat.cast_nonneg _) ENNReal.toReal_nonneg hNpos hkN_le hp_le
        refine (le_of_eq ?_).trans h1; ring
      have hL1 := integral_norm_sub_le_sqrt_var_add_bias (c := 0) hvar.1.continuous hvar.2.1
        (by dsimp only [C_V]; positivity) (hvar.2.2.trans hV_le)
        (by rw [hzero, sub_zero, norm_zero])
      rw [Real.sqrt_div (by dsimp only [C_V]; positivity), Real.sqrt_sq hNpos.le, add_zero] at hL1
      simpa only [sub_zero] using hL1)
  have hcompl_eq : ({g | ‖gaussianProfileMatrix a g‖ ≤ R₀} :
      Set (Fin N × Fin N → ℝ))ᶜ =
      {g | R₀ < ‖gaussianProfileMatrix a g‖} := by
    ext g; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hcompl_eq] at hmaster
  refine hmaster.trans_eq ?_
  congr 2; ring

/-! ### Section 5: Uniform-in-`D` Quantitative Exterior Derivative Concentration -/

/-- **Uniform-in-`D` Perturbed Exterior Stieltjes Derivative Concentration**:
for `t ∈ (0, 1/8]`, generalized profile family `a` satisfying `a N u v ≤ c₂ / N` and
`|∑_j a N i j - (1 - t)| ≤ c₃ / N`, operator-norm cap `M_D ≥ 0`, compact exterior domain
`K ⊆ ℂ \ [-(2√(1 - t) + M_D), 2√(1 - t) + M_D]`, and derivative order `m : ℕ`, there exist
universal constants `C₁, C₂, C₃ > 0` and `N₀ : ℕ` (independent of `D`, `L`, `F`, `ε`) such that
for every `N ≥ N₀` and every deterministic Hermitian perturbation `D` with `‖D‖ ≤ M_D`,
`(∑_i ‖D_{ii}‖)/N ≤ L`, `(∑_{i,j} ‖D_{ij}‖²)/N ≤ F`, and `C₂ * (L + F) ≤ ε / 2`:
`ℙ(∃ z ∈ K, ε < ‖iteratedDeriv m (empiricalCauchy (eig(A_N + D)) - scaledSemicircleCauchy t) z‖)
  ≤ C₁ / N² + C₃ / (N * ε)`. -/
theorem exists_uniform_measure_perturbed_empiricalCauchy_deriv_gt_le
    {t c₂ c₃ M_D : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hMD : 0 ≤ M_D)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, a N u v = a N v u) (hnn : ∀ N u v, 0 ≤ a N u v)
    (hmax : ∀ N u v, a N u v ≤ c₂ / (N : ℝ))
    (hrow : ∀ N i, |∑ j : Fin N, a N i j - (1 - t)| ≤ c₃ / (N : ℝ))
    {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_out : K ⊆ (((↑) : ℝ → ℂ) ''
      Icc (-(2 * Real.sqrt (1 - t) + M_D)) (2 * Real.sqrt (1 - t) + M_D))ᶜ)
    (m : ℕ) :
    ∃ (C₁ C₂ C₃ : ℝ) (N₀ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {N : ℕ}, N₀ ≤ N →
        ∀ (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian),
          ‖D‖ ≤ M_D →
          ∀ {L F ε : ℝ}, 0 ≤ L → 0 ≤ F → 0 < ε →
            (∑ i : Fin N, ‖D i i‖) / (N : ℝ) ≤ L →
            (∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) / (N : ℝ) ≤ F →
            C₂ * (L + F) ≤ ε / 2 →
            gaussianMatrixMeasure N
              {g | ∃ z ∈ K, ε < ‖iteratedDeriv m
                (fun w ↦ empiricalCauchy
                  (((isHermitian_gaussianProfileMatrix (a N) g).add
                    hD).eigenvalues) w -
                  scaledSemicircleCauchy t w) z‖} ≤
              ENNReal.ofReal (C₁ / (N : ℝ) ^ 2 + C₃ / ((N : ℝ) * ε)) := by
  let ρ : ℝ := 1 - t
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have ht_lt1 : t < 1 := by linarith
  obtain ⟨R₀, R₂, R₃, r, s, hR₀, hR₂, hR₂₃, hr, hK_cov, hKr_comp, hKr_d⟩ :=
    exists_exterior_cover_of_isCompact hρ hMD hK_comp hK_out
  have hR₀_pos : 0 < R₀ := lt_trans (by positivity) hR₀
  have hR₂_pos : 0 < R₂ := hR₀_pos.trans hR₂
  let K_r : Set ℂ := ⋃ c ∈ s, closedBall c r
  have hKr_d0 : ∀ ζ ∈ K_r, ∀ x ∈ Icc (-R₃) R₃, r ≤ ‖(x : ℂ) - ζ‖ := fun ζ hζ x hx ↦
    hKr_d ζ hζ x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨C_mean, hCmean_nn, hmean_ev⟩ :=
    exists_const_eventually_norm_integral_specCutoff_resolvent_diag_sub_semicircle_le
      hρ hc₂ hc₃ hR₀ hR₂ hR₂₃ hr a hsym hnn hmax hrow hKr_comp hKr_d0
  have htail_ev := measure_opNorm_gt_le_inv_pow_gaussianProfileMatrix hρ hc₂ (sub_pos.mpr hR₀)
    a hsym hnn (fun N i ↦ by linarith [(abs_le.mp (hrow N i)).2]) hmax 4
  rw [Filter.eventually_atTop] at hmean_ev htail_ev
  obtain ⟨N₁, hN₁⟩ := hmean_ev
  obtain ⟨N₂, hN₂⟩ := htail_ev
  let C_m : ℝ := (m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m
  have hCm_pos : 0 < C_m := by
    have := Nat.factorial_pos m; dsimp only [C_m]; positivity
  let C_k : ℝ := 1 / Real.log (R₂ / R₀) + 2
  have hCk_nn : 0 ≤ C_k := by
    have := Real.log_pos ((one_lt_div hR₀_pos).mpr hR₂); dsimp only [C_k]; positivity
  let C_V1 : ℝ := 4 * c₂ / r ^ 4 + 144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2 * C_k ^ 2
  let C_V2 : ℝ := 16 * c₂ * (2 * M_D) ^ 2 / r ^ 6 +
    144 * c₂ * ((2 * M_D) * r⁻¹ ^ 2) ^ 2 / R₂ ^ 2 * C_k ^ 2
  let C₁ : ℝ := 3
  let C₂ : ℝ := max 1 (C_m * (r⁻¹ ^ 2 + r⁻¹ ^ 3))
  let C₃ : ℝ := max 1 (4 * (s.card : ℝ) * C_m * (Real.sqrt C_V1 + C_mean + Real.sqrt C_V2))
  refine ⟨C₁, C₂, C₃, max 1 (max N₁ N₂), by norm_num, by positivity, by positivity, ?_⟩
  intro N hN D hD hD_norm L F ε hL hF hε hL_bd hF_bd hLF
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNpos_nat : 0 < N := Nat.pos_of_ne_zero (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  obtain ⟨_, hp_le, hmean⟩ := hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have htail0 := hN₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have htail : gaussianMatrixMeasure N
      {g | R₀ < ‖gaussianProfileMatrix (a N) g‖} ≤
      ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
    have heq : {g | 2 * Real.sqrt ρ + (R₀ - 2 * Real.sqrt ρ) <
        ‖gaussianProfileMatrix (a N) g‖} =
        {g | R₀ < ‖gaussianProfileMatrix (a N) g‖} := by
      ext g; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [heq] at htail0
    refine htail0.trans (ENNReal.ofReal_le_ofReal ?_)
    have hN2_le_4 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
      have : (N : ℝ) ^ 4 = (N : ℝ) ^ 2 * (N : ℝ) ^ 2 := by ring
      have hNsq : 1 ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc (N : ℝ)⁻¹ ^ 4 = 1 / (N : ℝ) ^ 4 := by field_simp [hNpos.ne']
      _ ≤ 1 / (N : ℝ) ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hNpos) hN2_le_4
  let D_diag : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (Matrix.diag D)
  let D_off : Matrix (Fin N) (Fin N) ℂ := D - D_diag
  have hDoff_norm : ‖D_off‖ ≤ 2 * M_D :=
    (l2_opNorm_sub_diagonal_diag_le D).trans (by linarith)
  have hDoff_diag : ∀ u : Fin N, D_off u u = 0 := fun u ↦ by simp [D_off, D_diag]
  let A : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    gaussianProfileMatrix (a N)
  let v : ℝ≥0 := ⟨ρ, hρ.le⟩
  let msc : ℂ → ℂ := fun w ↦ resolventTransform (semicircleReal 0 v) w
  have hE1 := measure_resolventTrace_sub_semicircle_deriv_gt_le ht_lt1 hc₂ hR₀ hR₂ hR₂₃ hr
    (by positivity : 0 < ε / 4) hK_cov hKr_d0 hN1 (hsym N) (hnn N) (hmax N) hp_le hmean m
  have hE2 := measure_trace_resolvent_sq_mul_offDiag_deriv_gt_le ht_lt1 hc₂
    (by positivity : 0 ≤ 2 * M_D) hR₀ hR₂ hR₂₃ hr (by positivity : 0 < ε / 4) hK_cov hKr_d0 hN1
    (hsym N) (hnn N) (hmax N) hp_le D_off hDoff_norm hDoff_diag m
  set E₀ : Set (Fin N × Fin N → ℝ) := {g | ∃ z ∈ K, ε < ‖iteratedDeriv m (fun w ↦
    empiricalCauchy (((isHermitian_gaussianProfileMatrix (a N) g).add
      hD).eigenvalues) w - scaledSemicircleCauchy t w) z‖}
  set E_tail : Set (Fin N × Fin N → ℝ) := {g | R₀ < ‖A g‖}
  set E₁ : Set (Fin N × Fin N → ℝ) := {g | ∃ z ∈ K, ε / 4 < ‖iteratedDeriv m (fun w ↦
    (N : ℂ)⁻¹ * (A g - w • 1)⁻¹.trace - msc w) z‖}
  set E₂ : Set (Fin N × Fin N → ℝ) := {g | ∃ z ∈ K, ε / 4 < ‖iteratedDeriv m (fun w ↦
    (N : ℂ)⁻¹ * (((A g - w • 1)⁻¹ ^ 2) * D_off).trace) z‖}
  have hsub : E₀ ⊆ E_tail ∪ (E₁ ∪ E₂) := by
    intro g ⟨z, hz, hlt⟩
    by_cases hgt : R₀ < ‖A g‖
    · exact Or.inl hgt
    · right
      have hAg_le : ‖A g‖ ≤ R₃ := (not_lt.mp hgt).trans (hR₂.le.trans hR₂₃.le)
      have hAD_le : ‖A g + D‖ ≤ R₃ + M_D := (norm_add_le _ _).trans (add_le_add hAg_le hD_norm)
      have hzc0 := hK_cov hz
      simp only [Set.mem_iUnion] at hzc0
      obtain ⟨c, hc, hzc⟩ := hzc0
      have hsub_Kr : closedBall c r ⊆ K_r := fun w hw ↦ Set.mem_biUnion hc hw
      have huA (w : ℂ) (hw : w ∈ closedBall c r) : IsUnit (A g - w • 1) :=
        isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix _ g) hr hAg_le
          (hKr_d0 w (hsub_Kr hw))
      have huAD (w : ℂ) (hw : w ∈ closedBall c r) : IsUnit (A g + D - w • 1) :=
        isUnit_sub_smul_one_of_forall_Icc ((isHermitian_gaussianProfileMatrix _ g).add hD) hr
          hAD_le (hKr_d w (hsub_Kr hw))
      have hRA_bd (w : ℂ) (hw : w ∈ closedBall c r) : ‖(A g - w • 1)⁻¹‖ ≤ r⁻¹ :=
        l2_opNorm_inv_sub_smul_one_le_of_forall_Icc (isHermitian_gaussianProfileMatrix _ g) hr
          hAg_le (hKr_d0 w (hsub_Kr hw))
      have hRAD_bd (w : ℂ) (hw : w ∈ closedBall c r) : ‖(A g + D - w • 1)⁻¹‖ ≤ r⁻¹ :=
        l2_opNorm_inv_sub_smul_one_le_of_forall_Icc
          ((isHermitian_gaussianProfileMatrix _ g).add hD) hr hAD_le (hKr_d w (hsub_Kr hw))
      let trCLM := (Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap
      let φ₁ : ℂ → ℂ := fun w ↦ (N : ℂ)⁻¹ * (A g - w • 1)⁻¹.trace - msc w
      let φ₂ : ℂ → ℂ := fun w ↦ (N : ℂ)⁻¹ * (((A g - w • 1)⁻¹ ^ 2) * D_off).trace
      let φ₃ : ℂ → ℂ := fun w ↦ (N : ℂ)⁻¹ * (((A g - w • 1)⁻¹ ^ 2) * D_diag).trace
      let φ₄ : ℂ → ℂ := fun w ↦
        (N : ℂ)⁻¹ * (((A g - w • 1)⁻¹ ^ 2) * D * (A g + D - w • 1)⁻¹ * D).trace
      have hdiff_R (H : Matrix (Fin N) (Fin N) ℂ)
          (hu : ∀ w ∈ closedBall c r, IsUnit (H - w • 1)) :
          DifferentiableOn ℂ (fun w ↦ (H - w • 1)⁻¹) (closedBall c r) := fun w hw ↦
        (hasDerivAt_resolvent_matrix H (hu w hw)).differentiableAt.differentiableWithinAt
      have hφ₁_d : DifferentiableOn ℂ φ₁ (closedBall c r) := by
        intro w hw
        have htr := (trCLM.differentiableAt.comp w
          (hasDerivAt_resolvent_matrix (A g) (huA w hw)).differentiableAt).const_mul (N : ℂ)⁻¹
        have hmsc_d : DifferentiableAt ℂ msc w := by
          have hopen : IsOpen (((↑) : ℝ → ℂ) ''
              Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)))ᶜ :=
            (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
          have hw_out : w ∉ ((↑) : ℝ → ℂ) ''
              Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)) := by
            rintro ⟨x, hx, rfl⟩
            have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
            have h1 := hKr_d0 (x : ℂ) (hsub_Kr hw) x ⟨by linarith, by linarith⟩
            rw [sub_self, norm_zero] at h1; linarith
          exact ((hopen.analyticOn_iff_analyticOnNhd.mp
            (analyticOn_resolventTransform_semicircleReal v)) w hw_out).differentiableAt
        exact (htr.sub hmsc_d).differentiableWithinAt
      have hφ₂_d : DifferentiableOn ℂ φ₂ (closedBall c r) :=
        (trCLM.differentiable.comp_differentiableOn
          (((hdiff_R (A g) huA).pow 2).mul (differentiableOn_const _))).const_mul (N : ℂ)⁻¹
      have hφ₃_d : DifferentiableOn ℂ φ₃ (closedBall c r) :=
        (trCLM.differentiable.comp_differentiableOn
          (((hdiff_R (A g) huA).pow 2).mul (differentiableOn_const _))).const_mul (N : ℂ)⁻¹
      have hφ₄_d : DifferentiableOn ℂ φ₄ (closedBall c r) :=
        (trCLM.differentiable.comp_differentiableOn
          (((((hdiff_R (A g) huA).pow 2).mul (differentiableOn_const _)).mul
            (hdiff_R (A g + D) huAD)).mul (differentiableOn_const _))).const_mul (N : ℂ)⁻¹
      have hzc_ball : z ∈ ball c r := Metric.ball_subset_ball (by linarith) hzc
      have hcd {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (closedBall c r)) : ContDiffAt ℂ m φ z :=
        ((hφ.mono Metric.ball_subset_closedBall).analyticOnNhd isOpen_ball z hzc_ball).contDiffAt
      have hev : (fun w ↦ empiricalCauchy
            (((isHermitian_gaussianProfileMatrix (a N) g).add hD).eigenvalues) w -
            scaledSemicircleCauchy t w) =ᶠ[𝓝 z]
          fun w ↦ -(((φ₁ w - φ₂ w) - φ₃ w) + φ₄ w) := by
        refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hzc_ball) fun w hw ↦ ?_
        dsimp only
        have hwc : w ∈ closedBall c r := Metric.ball_subset_closedBall hw
        rw [empiricalCauchy_sub_scaledSemicircleCauchy_eq_neg ht_lt1
          ((isHermitian_gaussianProfileMatrix _ g).add hD) (huAD w hwc)]
        have htr := trace_resolvent_add_sub_resolvent (A g) D (huA w hwc) (huAD w hwc)
        dsimp only at htr
        have htr' : (A g + D - w • 1)⁻¹.trace = (A g - w • 1)⁻¹.trace -
            ((A g - w • 1)⁻¹ ^ 2 * D_off).trace - ((A g - w • 1)⁻¹ ^ 2 * D_diag).trace +
            ((A g - w • 1)⁻¹ ^ 2 * D * (A g + D - w • 1)⁻¹ * D).trace := by
          linear_combination htr
        dsimp only [φ₁, φ₂, φ₃, φ₄, A]
        rw [htr']; ring
      have hderiv_eq : iteratedDeriv m (fun w ↦ empiricalCauchy
            (((isHermitian_gaussianProfileMatrix (a N) g).add hD).eigenvalues) w -
            scaledSemicircleCauchy t w) z =
          -(((iteratedDeriv m φ₁ z - iteratedDeriv m φ₂ z) - iteratedDeriv m φ₃ z) +
            iteratedDeriv m φ₄ z) := by
        rw [hev.iteratedDeriv_eq m, iteratedDeriv_fun_neg,
          iteratedDeriv_fun_add (((hcd hφ₁_d).sub (hcd hφ₂_d)).sub (hcd hφ₃_d)) (hcd hφ₄_d),
          iteratedDeriv_fun_sub ((hcd hφ₁_d).sub (hcd hφ₂_d)) (hcd hφ₃_d),
          iteratedDeriv_fun_sub (hcd hφ₁_d) (hcd hφ₂_d)]
      have hφ₃_bd : ‖iteratedDeriv m φ₃ z‖ ≤ C_m * (r⁻¹ ^ 2 * L) :=
        norm_iteratedDeriv_le_of_differentiableOn_closedBall hr hφ₃_d
          (fun w hw ↦ (norm_inv_mul_trace_mul_diagonal_diag_le hNpos_nat
            (by
              calc ‖(A g - w • 1)⁻¹ ^ 2‖ = ‖(A g - w • 1)⁻¹ * (A g - w • 1)⁻¹‖ := by rw [sq]
                _ ≤ ‖(A g - w • 1)⁻¹‖ * ‖(A g - w • 1)⁻¹‖ := norm_mul_le _ _
                _ ≤ r⁻¹ * r⁻¹ := mul_le_mul (hRA_bd w hw) (hRA_bd w hw) (norm_nonneg _)
                    (by positivity)
                _ = r⁻¹ ^ 2 := by ring)).trans
              (mul_le_mul_of_nonneg_left hL_bd (by positivity))) hzc m
      have hφ₄_bd : ‖iteratedDeriv m φ₄ z‖ ≤ C_m * (r⁻¹ ^ 3 * F) :=
        norm_iteratedDeriv_le_of_differentiableOn_closedBall hr hφ₄_d
          (fun w hw ↦ (norm_inv_mul_trace_resolvent_sq_mul_D_mul_R_mul_D_le hNpos_nat hr
            (hRA_bd w hw) (hRAD_bd w hw)).trans
              (mul_le_mul_of_nonneg_left hF_bd (by positivity))) hzc m
      have hdet_le : ‖iteratedDeriv m φ₃ z‖ + ‖iteratedDeriv m φ₄ z‖ ≤ ε / 2 := by
        have hC2_ge : C_m * (r⁻¹ ^ 2 + r⁻¹ ^ 3) ≤ C₂ := le_max_right _ _
        have h1 : C_m * (r⁻¹ ^ 2 * L) + C_m * (r⁻¹ ^ 3 * F) ≤
            (C_m * (r⁻¹ ^ 2 + r⁻¹ ^ 3)) * (L + F) := by
          have : (C_m * (r⁻¹ ^ 2 + r⁻¹ ^ 3)) * (L + F) -
              (C_m * (r⁻¹ ^ 2 * L) + C_m * (r⁻¹ ^ 3 * F)) =
              C_m * (r⁻¹ ^ 3 * L + r⁻¹ ^ 2 * F) := by ring
          have hnn : 0 ≤ C_m * (r⁻¹ ^ 3 * L + r⁻¹ ^ 2 * F) := by positivity
          linarith
        calc ‖iteratedDeriv m φ₃ z‖ + ‖iteratedDeriv m φ₄ z‖
            ≤ C_m * (r⁻¹ ^ 2 * L) + C_m * (r⁻¹ ^ 3 * F) := add_le_add hφ₃_bd hφ₄_bd
          _ ≤ (C_m * (r⁻¹ ^ 2 + r⁻¹ ^ 3)) * (L + F) := h1
          _ ≤ C₂ * (L + F) := mul_le_mul_of_nonneg_right hC2_ge (add_nonneg hL hF)
          _ ≤ ε / 2 := hLF
      have htri : ‖iteratedDeriv m (fun w ↦ empiricalCauchy
            (((isHermitian_gaussianProfileMatrix (a N) g).add hD).eigenvalues) w -
            scaledSemicircleCauchy t w) z‖ ≤
          ‖iteratedDeriv m φ₁ z‖ + ‖iteratedDeriv m φ₂ z‖ +
            (‖iteratedDeriv m φ₃ z‖ + ‖iteratedDeriv m φ₄ z‖) := by
        rw [hderiv_eq, norm_neg]
        have h1 := norm_add_le ((iteratedDeriv m φ₁ z - iteratedDeriv m φ₂ z) -
          iteratedDeriv m φ₃ z) (iteratedDeriv m φ₄ z)
        have h2 := norm_sub_le (iteratedDeriv m φ₁ z - iteratedDeriv m φ₂ z)
          (iteratedDeriv m φ₃ z)
        have h3 := norm_sub_le (iteratedDeriv m φ₁ z) (iteratedDeriv m φ₂ z)
        linarith
      by_contra hnot
      simp only [Set.mem_union, E₁, E₂, Set.mem_ofPred_eq, not_or, not_exists, not_and,
        not_lt] at hnot
      have h1 := hnot.1 z hz
      have h2 := hnot.2 z hz
      linarith
  have hE1' : gaussianMatrixMeasure N E₁ ≤ ENNReal.ofReal (1 / (N : ℝ) ^ 2) +
      ENNReal.ofReal ((s.card : ℝ) * C_m * (Real.sqrt C_V1 + C_mean) / ((N : ℝ) * (ε / 4))) :=
    hE1.trans (add_le_add htail le_rfl)
  have hE2' : gaussianMatrixMeasure N E₂ ≤ ENNReal.ofReal (1 / (N : ℝ) ^ 2) +
      ENNReal.ofReal ((s.card : ℝ) * C_m * Real.sqrt C_V2 / ((N : ℝ) * (ε / 4))) :=
    hE2.trans (add_le_add htail le_rfl)
  have hmeas_le : gaussianMatrixMeasure N E₀ ≤
      ENNReal.ofReal (1 / (N : ℝ) ^ 2) +
        ((ENNReal.ofReal (1 / (N : ℝ) ^ 2) +
          ENNReal.ofReal ((s.card : ℝ) * C_m * (Real.sqrt C_V1 + C_mean) /
            ((N : ℝ) * (ε / 4)))) +
         (ENNReal.ofReal (1 / (N : ℝ) ^ 2) +
          ENNReal.ofReal ((s.card : ℝ) * C_m * Real.sqrt C_V2 / ((N : ℝ) * (ε / 4))))) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add htail ((measure_union_le _ _).trans (add_le_add hE1' hE2'))))
  refine hmeas_le.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum_eq : 1 / (N : ℝ) ^ 2 +
      ((1 / (N : ℝ) ^ 2 + (s.card : ℝ) * C_m * (Real.sqrt C_V1 + C_mean) / ((N : ℝ) * (ε / 4))) +
       (1 / (N : ℝ) ^ 2 + (s.card : ℝ) * C_m * Real.sqrt C_V2 / ((N : ℝ) * (ε / 4)))) =
      C₁ / (N : ℝ) ^ 2 +
        (4 * (s.card : ℝ) * C_m * (Real.sqrt C_V1 + C_mean + Real.sqrt C_V2)) / ((N : ℝ) * ε) := by
    dsimp only [C₁]; field_simp [hNpos.ne', hε.ne']; ring
  rw [hsum_eq]
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### Section 6: Eigenvalue Support and Bundled Multi-Derivative Good-Event Bound -/

/-- Every eigenvalue of a sum of Hermitian matrices `A + D` satisfies `|λ_i(A + D)| ≤ ‖A‖ + ‖D‖`. -/
theorem abs_eigenvalues_add_le_opNorm_add {N : ℕ} {A D : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (i : Fin N) :
    |(hA.add hD).eigenvalues i| ≤ ‖A‖ + ‖D‖ := by
  have h1 : |(hA.add hD).eigenvalues i| ≤ ‖A + D‖ := by
    rw [(hA.add hD).l2_opNorm_eq_norm_eigenvalues]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (hA.add hD).eigenvalues i
  exact h1.trans (norm_add_le A D)

/-- **Bundled Uniform-in-`D` Good-Event Bound**: for `t ∈ (0, 1/8]`, generalized profile family `a`
with `a N u v ≤ c₂ / N` and `|∑_j a N i j - (1 - t)| ≤ c₃ / N`, operator-norm cap `M_D ≥ 0`,
eigenvalue margin `δ_tail > 0`, and compact exterior domain
`K ⊆ ℂ \ [-(2√(1 - t) + M_D), 2√(1 - t) + M_D]`, gives universal constants `C₁, C₂, C₃ > 0` and
`N₀ : ℕ` (independent of `D`, `L`, `F`, `η₀`, `ε₀`, `ε₁`, `ε₂`, `ε₃`) controlling the failure
probability of simultaneously having:
1. All eigenvalues of `A_N + D` in `[-(2√(1 - t) + M_D + δ_tail), 2√(1 - t) + M_D + δ_tail]`,
2. Uniform Stieltjes error `≤ η₀` on `K`, and
3. Uniform derivative errors `‖iteratedDeriv m Δ z‖ ≤ ε_m` on `K` for `m = 0, 1, 2, 3`. -/
theorem exists_uniform_measure_perturbed_eigenvalues_bad_le
    {t c₂ c₃ M_D δ_tail : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hMD : 0 ≤ M_D) (hδ : 0 < δ_tail)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, a N u v = a N v u) (hnn : ∀ N u v, 0 ≤ a N u v)
    (hmax : ∀ N u v, a N u v ≤ c₂ / (N : ℝ))
    (hrow : ∀ N i, |∑ j : Fin N, a N i j - (1 - t)| ≤ c₃ / (N : ℝ))
    {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_out : K ⊆ (((↑) : ℝ → ℂ) ''
      Icc (-(2 * Real.sqrt (1 - t) + M_D)) (2 * Real.sqrt (1 - t) + M_D))ᶜ) :
    ∃ (C₁ C₂ C₃ : ℝ) (N₀ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {N : ℕ}, N₀ ≤ N →
        ∀ (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian),
          ‖D‖ ≤ M_D →
          ∀ {L F η₀ ε₀ ε₁ ε₂ ε₃ : ℝ},
            0 ≤ L → 0 ≤ F → 0 < η₀ → 0 < ε₀ → 0 < ε₁ → 0 < ε₂ → 0 < ε₃ →
            (∑ i : Fin N, ‖D i i‖) / (N : ℝ) ≤ L →
            (∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) / (N : ℝ) ≤ F →
            C₂ * (L + F) ≤ min η₀ (min ε₀ (min ε₁ (min ε₂ ε₃))) / 2 →
            gaussianMatrixMeasure N
              {g | ¬((∀ i : Fin N,
                  |((isHermitian_gaussianProfileMatrix (a N) g).add
                    hD).eigenvalues i| ≤ 2 * Real.sqrt (1 - t) + M_D + δ_tail) ∧
                (∀ z ∈ K, ‖empiricalCauchy
                  (((isHermitian_gaussianProfileMatrix (a N) g).add
                    hD).eigenvalues) z - scaledSemicircleCauchy t z‖ ≤ η₀) ∧
                (∀ z ∈ K, ‖iteratedDeriv 0 (fun w ↦ empiricalCauchy
                  (((isHermitian_gaussianProfileMatrix (a N) g).add
                    hD).eigenvalues) w - scaledSemicircleCauchy t w) z‖ ≤ ε₀) ∧
                (∀ z ∈ K, ‖iteratedDeriv 1 (fun w ↦ empiricalCauchy
                  (((isHermitian_gaussianProfileMatrix (a N) g).add
                    hD).eigenvalues) w - scaledSemicircleCauchy t w) z‖ ≤ ε₁) ∧
                (∀ z ∈ K, ‖iteratedDeriv 2 (fun w ↦ empiricalCauchy
                  (((isHermitian_gaussianProfileMatrix (a N) g).add
                    hD).eigenvalues) w - scaledSemicircleCauchy t w) z‖ ≤ ε₂) ∧
                (∀ z ∈ K, ‖iteratedDeriv 3 (fun w ↦ empiricalCauchy
                  (((isHermitian_gaussianProfileMatrix (a N) g).add
                    hD).eigenvalues) w - scaledSemicircleCauchy t w) z‖ ≤ ε₃))} ≤
              ENNReal.ofReal (C₁ / (N : ℝ) ^ 2 +
                C₃ / (N : ℝ) * (η₀⁻¹ + ε₀⁻¹ + ε₁⁻¹ + ε₂⁻¹ + ε₃⁻¹)) := by
  let ρ : ℝ := 1 - t
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have htail_ev := measure_opNorm_gt_le_inv_pow_gaussianProfileMatrix hρ hc₂ hδ
    a hsym hnn (fun N i ↦ by linarith [(abs_le.mp (hrow N i)).2]) hmax 2
  rw [Filter.eventually_atTop] at htail_ev
  obtain ⟨Nt, hNt⟩ := htail_ev
  obtain ⟨C10, C20, C30, N0, hC10, hC20, hC30, hbd0⟩ :=
    exists_uniform_measure_perturbed_empiricalCauchy_deriv_gt_le ht0 ht1 hc₂ hc₃ hMD
      a hsym hnn hmax hrow hK_comp hK_out 0
  obtain ⟨C11, C21, C31, N1, hC11, hC21, hC31, hbd1⟩ :=
    exists_uniform_measure_perturbed_empiricalCauchy_deriv_gt_le ht0 ht1 hc₂ hc₃ hMD
      a hsym hnn hmax hrow hK_comp hK_out 1
  obtain ⟨C12, C22, C32, N2, hC12, hC22, hC32, hbd2⟩ :=
    exists_uniform_measure_perturbed_empiricalCauchy_deriv_gt_le ht0 ht1 hc₂ hc₃ hMD
      a hsym hnn hmax hrow hK_comp hK_out 2
  obtain ⟨C13, C23, C33, N3, hC13, hC23, hC33, hbd3⟩ :=
    exists_uniform_measure_perturbed_empiricalCauchy_deriv_gt_le ht0 ht1 hc₂ hc₃ hMD
      a hsym hnn hmax hrow hK_comp hK_out 3
  let C₁ : ℝ := 1 + 2 * C10 + C11 + C12 + C13
  let C₂ : ℝ := max C20 (max C21 (max C22 C23))
  let C₃ : ℝ := max C30 (max C31 (max C32 C33))
  let N₀ : ℕ := max 1 (max Nt (max N0 (max N1 (max N2 N3))))
  refine ⟨C₁, C₂, C₃, N₀, by positivity, by positivity, by positivity, ?_⟩
  intro N hN D hD hD_norm L F η₀ ε₀ ε₁ ε₂ ε₃ hL hF hη₀ hε₀ hε₁ hε₂ hε₃ hL_bd hF_bd hLF
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLF_nn : 0 ≤ L + F := add_nonneg hL hF
  have hmul {c x : ℝ} (hc : c ≤ C₂) (hx : min η₀ (min ε₀ (min ε₁ (min ε₂ ε₃))) ≤ x) :
      c * (L + F) ≤ x / 2 :=
    (mul_le_mul_of_nonneg_right hc hLF_nn).trans
      (hLF.trans (div_le_div_of_nonneg_right hx zero_le_two))
  have ht_bd := hNt N (by omega)
  have hpη := hbd0 (by omega) D hD hD_norm hL hF hη₀ hL_bd hF_bd
    (hmul (le_max_left _ _) (min_le_left _ _))
  have hp0 := hbd0 (by omega) D hD hD_norm hL hF hε₀ hL_bd hF_bd
    (hmul (le_max_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
  have hp1 := hbd1 (by omega) D hD hD_norm hL hF hε₁ hL_bd hF_bd
    (hmul ((le_max_left _ _).trans (le_max_right _ _))
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
  have hp2 := hbd2 (by omega) D hD hD_norm hL hF hε₂ hL_bd hF_bd
    (hmul (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_left _ _)))
  have hp3 := hbd3 (by omega) D hD hD_norm hL hF hε₃ hL_bd hF_bd
    (hmul (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)))
  let Δ : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦
    empiricalCauchy (((isHermitian_gaussianProfileMatrix (a N) g).add
      hD).eigenvalues) w - scaledSemicircleCauchy t w
  set Sbad : Set (Fin N × Fin N → ℝ) :=
    {g | ¬((∀ i : Fin N, |((isHermitian_gaussianProfileMatrix (a N) g).add
        hD).eigenvalues i| ≤ 2 * Real.sqrt (1 - t) + M_D + δ_tail) ∧
      (∀ z ∈ K, ‖Δ g z‖ ≤ η₀) ∧ (∀ z ∈ K, ‖iteratedDeriv 0 (Δ g) z‖ ≤ ε₀) ∧
      (∀ z ∈ K, ‖iteratedDeriv 1 (Δ g) z‖ ≤ ε₁) ∧ (∀ z ∈ K, ‖iteratedDeriv 2 (Δ g) z‖ ≤ ε₂) ∧
      (∀ z ∈ K, ‖iteratedDeriv 3 (Δ g) z‖ ≤ ε₃))}
  have hsub : Sbad ⊆
      {g | 2 * Real.sqrt ρ + δ_tail < ‖gaussianProfileMatrix (a N) g‖} ∪
      ({g | ∃ z ∈ K, η₀ < ‖iteratedDeriv 0 (Δ g) z‖} ∪
       ({g | ∃ z ∈ K, ε₀ < ‖iteratedDeriv 0 (Δ g) z‖} ∪
        ({g | ∃ z ∈ K, ε₁ < ‖iteratedDeriv 1 (Δ g) z‖} ∪
         ({g | ∃ z ∈ K, ε₂ < ‖iteratedDeriv 2 (Δ g) z‖} ∪
          {g | ∃ z ∈ K, ε₃ < ‖iteratedDeriv 3 (Δ g) z‖})))) := by
    intro g hg; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and,
      iteratedDeriv_zero] at hnot
    exact hg ⟨fun i ↦ by
      linarith [abs_eigenvalues_add_le_opNorm_add
        (isHermitian_gaussianProfileMatrix (a N) g) hD i, hnot.1],
      hnot.2.1, fun z hz ↦ by rw [iteratedDeriv_zero]; exact hnot.2.2.1 z hz,
      hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2⟩
  have hunion : gaussianMatrixMeasure N Sbad ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ ^ 2) +
        (ENNReal.ofReal (C10 / (N : ℝ) ^ 2 + C30 / ((N : ℝ) * η₀)) +
         (ENNReal.ofReal (C10 / (N : ℝ) ^ 2 + C30 / ((N : ℝ) * ε₀)) +
          (ENNReal.ofReal (C11 / (N : ℝ) ^ 2 + C31 / ((N : ℝ) * ε₁)) +
           (ENNReal.ofReal (C12 / (N : ℝ) ^ 2 + C32 / ((N : ℝ) * ε₂)) +
            ENNReal.ofReal (C13 / (N : ℝ) ^ 2 + C33 / ((N : ℝ) * ε₃)))))) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ht_bd ?_))
    refine (measure_union_le _ _).trans (add_le_add hpη ?_)
    refine (measure_union_le _ _).trans (add_le_add hp0 ?_)
    refine (measure_union_le _ _).trans (add_le_add hp1 ?_)
    exact (measure_union_le _ _).trans (add_le_add hp2 hp3)
  refine hunion.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiv {c x : ℝ} (hc : c ≤ C₃) (hx : 0 < x) : c / ((N : ℝ) * x) ≤ C₃ / (N : ℝ) * x⁻¹ := by
    calc c / ((N : ℝ) * x) = c / (N : ℝ) * x⁻¹ := by field_simp [hNpos.ne', hx.ne']
      _ ≤ C₃ / (N : ℝ) * x⁻¹ := by gcongr
  have hinv2 : (N : ℝ)⁻¹ ^ 2 = 1 / (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
  have hC1_eq : 1 / (N : ℝ) ^ 2 + C10 / (N : ℝ) ^ 2 + C10 / (N : ℝ) ^ 2 + C11 / (N : ℝ) ^ 2 +
      C12 / (N : ℝ) ^ 2 + C13 / (N : ℝ) ^ 2 = C₁ / (N : ℝ) ^ 2 := by dsimp only [C₁]; ring
  rw [hinv2]
  linarith [hC1_eq, hdiv (le_max_left _ _) hη₀, hdiv (le_max_left _ _) hε₀,
    hdiv ((le_max_left _ _).trans (le_max_right _ _)) hε₁,
    hdiv (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hε₂,
    hdiv (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hε₃]

end ProbabilityTheory
