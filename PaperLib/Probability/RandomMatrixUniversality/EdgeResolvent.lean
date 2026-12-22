module

public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Canonical Edge Resolvent Count, Smooth Cutoff Family, and Derivative Identities

Canonical deterministic spectral and analytic tools for soft-edge universality of Hermitian
matrices:
1. Canonical universe-polymorphic Poisson-smoothed spectral count
   `smoothedCount A E₁ E₂ η = π⁻¹ ∫_{E₁}^{E₂} Im Tr (A - (E + iη) I)⁻¹ dE` (together with its
   `Fin N` specialization `edgeResolventInt`), exact `arctan` spectral representations,
   monotonicity, continuity on Hermitian matrices, and deterministic upper/lower Poisson tail
   bounds.
2. Exact FTC derivative identities along linear Hermitian perturbations `t ↦ A + t • B`: `C^∞`
   regularity, boundary-collapsed `k`-th derivatives, and differentiation under the integral.
3. Canonical `C^∞` antitone cutoff family `smoothEdgeCutoff a b` (`1` on `(-∞, a]`, `0` on
   `[b, ∞)`) with compactly supported derivatives and uniform derivative bounds, `k`-variate product
   carrier `cutoffProduct`, generic cutoff Poisson sandwich lemmas, and the degree-11 `C^5` spline
   `twEdgeCut₁`.
-/

public section
noncomputable section

open Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ContDiff

namespace ProbabilityTheory

/-! ### 1. Canonical Poisson-smoothed spectral count `smoothedCount` -/

/-- Normalized Poisson-smoothed spectral count of a complex matrix `A` on `[E₁, E₂]` at `η`. -/
def smoothedCount {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (E₁ E₂ η : ℝ) : ℝ :=
  (Real.pi)⁻¹ * ∫ x in E₁..E₂, ((A - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹.trace).im

/-- Definitional expansion of `ProbabilityTheory.smoothedCount`. -/
theorem smoothedCount_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (E₁ E₂ η : ℝ) :
    smoothedCount A E₁ E₂ η =
      (Real.pi)⁻¹ * ∫ x in E₁..E₂, ((A - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹.trace).im :=
  (rfl)

/-- On a degenerate interval `[E, E]`, `smoothedCount` vanishes. -/
@[simp] theorem smoothedCount_self {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (E η : ℝ) : smoothedCount A E E η = 0 := by
  simp [smoothedCount_def]

section ResolventArctan

private lemma im_inv_real_sub_complex (lam x η : ℝ) :
    (((lam : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))⁻¹).im = η / ((x - lam) ^ 2 + η ^ 2) := by
  have h1 : (lam : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I) =
      ((lam - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.inv_im]
  have hre : (((lam - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * Complex.I).re = lam - x := by simp
  have him : (((lam - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * Complex.I).im = -η := by simp
  rw [Complex.normSq_apply, hre, him]
  ring

private lemma hasDerivAt_arctan_sub_div (lam η : ℝ) (hη : η ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan ((t - lam) / η)) (η / ((x - lam) ^ 2 + η ^ 2)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - lam) / η) (1 / η) x :=
    ((hasDerivAt_id x).sub_const lam).div_const η
  have hcomp := (Real.hasDerivAt_arctan ((x - lam) / η)).comp x hlin
  have hpos : (x - lam) ^ 2 + η ^ 2 ≠ 0 := by
    have : 0 < η ^ 2 := sq_pos_of_ne_zero hη
    nlinarith [sq_nonneg (x - lam)]
  have hval : 1 / (1 + ((x - lam) / η) ^ 2) * (1 / η) = η / ((x - lam) ^ 2 + η ^ 2) := by
    field_simp [hη, hpos]; ring
  simpa only [Function.comp_def, hval] using hcomp

private lemma integral_poisson_kernel (lam E₁ E₂ η : ℝ) (hη : η ≠ 0) :
    ∫ x in E₁..E₂, η / ((x - lam) ^ 2 + η ^ 2) =
      Real.arctan ((E₂ - lam) / η) - Real.arctan ((E₁ - lam) / η) := by
  have hcont : Continuous (fun x : ℝ ↦ η / ((x - lam) ^ 2 + η ^ 2)) := by
    refine continuous_const.div (by fun_prop) fun x ↦ ?_
    have : 0 < η ^ 2 := sq_pos_of_ne_zero hη
    nlinarith [sq_nonneg (x - lam)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_arctan_sub_div lam η hη x) (hcont.intervalIntegrable E₁ E₂)

private lemma im_trace_inv_sub_eq_sum_n {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {x η : ℝ} (hη : η ≠ 0) :
    ((A - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹.trace).im =
      ∑ k : n, η / ((x - hA.eigenvalues k) ^ 2 + η ^ 2) := by
  have hz : ((x : ℂ) + (η : ℂ) * Complex.I) ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (by simp [hη])
  rw [hA.trace_inv_sub_smul_one hz, Complex.im_sum]
  exact Finset.sum_congr rfl fun k _ ↦ im_inv_real_sub_complex (hA.eigenvalues k) x η

end ResolventArctan

/-- Spectral expansion of `Im Tr (A - (y + i η) • 1)⁻¹` as a sum of Poisson kernels over
`hA.eigenvalues₀`. -/
theorem im_trace_inv_sub_eq_sum_eigenvalues₀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {y η : ℝ} (hη : η ≠ 0) :
    ((A - ((y : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹.trace).im =
      ∑ j : Fin (Fintype.card (Fin N)), η / ((hA.eigenvalues₀ j - y) ^ 2 + η ^ 2) := by
  rw [im_trace_inv_sub_eq_sum_n hA hη]
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  have heig : hA.eigenvalues j = hA.eigenvalues₀ (e j) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [heig]
  ring_nf

/-- Exact spectral-sum formula for `smoothedCount` of a Hermitian matrix. -/
theorem smoothedCount_eq_sum_arctan {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    smoothedCount A E₁ E₂ η =
      (Real.pi)⁻¹ * ∑ k : n,
        (Real.arctan ((E₂ - hA.eigenvalues k) / η) -
          Real.arctan ((E₁ - hA.eigenvalues k) / η)) := by
  rw [smoothedCount_def]
  congr 1
  simp_rw [im_trace_inv_sub_eq_sum_n hA hη]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ ↦ integral_poisson_kernel (hA.eigenvalues k) E₁ E₂ η hη
  · intro k _
    refine (continuous_const.div (by fun_prop) fun x ↦ ?_).intervalIntegrable _ _
    have : 0 < η ^ 2 := sq_pos_of_ne_zero hη
    nlinarith [sq_nonneg (x - hA.eigenvalues k)]

/-- Exact `arctan` spectral representation for `smoothedCount` on `Fin N` in terms of
`hA.eigenvalues₀`. -/
theorem smoothedCount_eq_sum_arctan_eigenvalues₀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    smoothedCount A E₁ E₂ η =
      ∑ j : Fin (Fintype.card (Fin N)),
        Real.pi⁻¹ * (Real.arctan ((E₂ - hA.eigenvalues₀ j) / η) -
          Real.arctan ((E₁ - hA.eigenvalues₀ j) / η)) := by
  rw [smoothedCount_eq_sum_arctan hA E₁ E₂ hη, Finset.mul_sum]
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
  exact Fintype.sum_equiv e _ _ fun k ↦ by simp [Matrix.IsHermitian.eigenvalues, e]

/-- `smoothedCount` is nonnegative for any Hermitian matrix when `E₁ ≤ E₂` and `0 < η`. -/
theorem smoothedCount_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {E₁ E₂ η : ℝ} (hE : E₁ ≤ E₂) (hη : 0 < η) :
    0 ≤ smoothedCount A E₁ E₂ η := by
  rw [smoothedCount_eq_sum_arctan hA E₁ E₂ hη.ne']
  refine mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hη.le))

/-- `smoothedCount` is antitone in its lower endpoint `a` when `η > 0`. -/
theorem smoothedCount_antitone_left {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {a₁ a₂ b η : ℝ} (ha : a₁ ≤ a₂) (hη : 0 < η) :
    smoothedCount A a₂ b η ≤ smoothedCount A a₁ b η := by
  rw [smoothedCount_eq_sum_arctan hA a₂ b hη.ne', smoothedCount_eq_sum_arctan hA a₁ b hη.ne',
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
  have hmono : Real.arctan ((a₁ - hA.eigenvalues j) / η) ≤
      Real.arctan ((a₂ - hA.eigenvalues j) / η) :=
    Real.arctan_mono (div_le_div_of_nonneg_right (sub_le_sub_right ha _) hη.le)
  linarith

/-- Continuity of `A ↦ smoothedCount A.1 E₁ E₂ η` on the subtype of Hermitian `N × N`
matrices for `η > 0`. -/
theorem continuous_smoothedCount_hermitian {N : ℕ} (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    Continuous (fun A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian} ↦
      smoothedCount A.val E₁ E₂ η) := by
  have heq : (fun A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian} ↦
      smoothedCount A.val E₁ E₂ η) = fun A ↦ ∑ j : Fin (Fintype.card (Fin N)), Real.pi⁻¹ *
        (Real.arctan ((E₂ - A.property.eigenvalues₀ j) / η) -
          Real.arctan ((E₁ - A.property.eigenvalues₀ j) / η)) :=
    funext fun A ↦ smoothedCount_eq_sum_arctan_eigenvalues₀ A.property E₁ E₂ hη.ne'
  rw [heq]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  have hlam : Continuous (fun A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian} ↦
      A.property.eigenvalues₀ j) := (continuous_apply j).comp Matrix.continuous_eigenvalues₀
  exact continuous_const.mul <|
    (Real.continuous_arctan.comp ((continuous_const.sub hlam).div_const η)).sub
      (Real.continuous_arctan.comp ((continuous_const.sub hlam).div_const η))

private lemma arctan_ge_half_pi_sub_inv {t : ℝ} (ht : 0 < t) :
    Real.pi / 2 - t⁻¹ ≤ Real.arctan t := by
  have hinv := Real.arctan_inv_of_pos ht
  have hle := Real.arctan_le_self (inv_nonneg.mpr ht.le)
  linarith

/-- Lower bound: if some eigenvalue lies in `[E₁ + l, E₂ - l]`, then
`smoothedCount A E₁ E₂ η ≥ 1 - (2 / π) * (η / l)`. -/
theorem smoothedCount_ge_of_mem_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {E₁ E₂ η l : ℝ} (hη : 0 < η) (hl : 0 < l)
    (hmem : ∃ k : n, E₁ + l ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ E₂ - l) :
    1 - (2 / Real.pi) * (η / l) ≤ smoothedCount A E₁ E₂ η := by
  rcases hmem with ⟨k₀, hk₁, hk₂⟩
  have hE : E₁ ≤ E₂ := by linarith
  rw [smoothedCount_eq_sum_arctan hA E₁ E₂ hη.ne']
  have hterm_nonneg (k : n) :
      0 ≤ Real.arctan ((E₂ - hA.eigenvalues k) / η) - Real.arctan ((E₁ - hA.eigenvalues k) / η) :=
    sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hη.le))
  have hsingle : Real.arctan ((E₂ - hA.eigenvalues k₀) / η) -
      Real.arctan ((E₁ - hA.eigenvalues k₀) / η) ≤
      ∑ k : n, (Real.arctan ((E₂ - hA.eigenvalues k) / η) -
        Real.arctan ((E₁ - hA.eigenvalues k) / η)) :=
    Finset.single_le_sum (fun k _ ↦ hterm_nonneg k) (Finset.mem_univ k₀)
  have hpos : 0 < l / η := div_pos hl hη
  have h1 : Real.arctan (l / η) ≤ Real.arctan ((E₂ - hA.eigenvalues k₀) / η) :=
    Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hη.le)
  have h2 : Real.arctan ((E₁ - hA.eigenvalues k₀) / η) ≤ Real.arctan (-(l / η)) :=
    Real.arctan_mono (by rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hη.le)
  rw [Real.arctan_neg] at h2
  have h3 : Real.pi / 2 - η / l ≤ Real.arctan (l / η) := by
    simpa [inv_div] using arctan_ge_half_pi_sub_inv hpos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : (Real.pi)⁻¹ * (Real.pi - 2 * (η / l)) ≤
      (Real.pi)⁻¹ * ∑ k : n, (Real.arctan ((E₂ - hA.eigenvalues k) / η) -
        Real.arctan ((E₁ - hA.eigenvalues k) / η)) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpi.le)
    linarith
  have hsimp : (Real.pi)⁻¹ * (Real.pi - 2 * (η / l)) = 1 - (2 / Real.pi) * (η / l) := by
    field_simp [hpi.ne']
  linarith

/-- Upper bound: if every eigenvalue satisfies `λ_k ≤ E₁ - l` (`0 < l ≤ w`), then `smoothedCount`
is controlled by the single resolvent trace evaluation `Im Tr (A - (E₁ + i w) • 1)⁻¹`. -/
theorem smoothedCount_le_of_all_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {E₁ E₂ η l w : ℝ}
    (hE : E₁ ≤ E₂) (hη : 0 < η) (hl : 0 < l) (hlw : l ≤ w)
    (hall : ∀ k : n, hA.eigenvalues k ≤ E₁ - l) :
    smoothedCount A E₁ E₂ η ≤
      (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
        ((A - ((E₁ : ℂ) + (w : ℂ) * Complex.I) • 1)⁻¹.trace).im := by
  have hw : 0 < w := lt_of_lt_of_le hl hlw
  rw [smoothedCount_eq_sum_arctan hA E₁ E₂ hη.ne', im_trace_inv_sub_eq_sum_n hA hw.ne']
  have hpi : 0 < Real.pi := Real.pi_pos
  have hterm (k : n) :
      Real.arctan ((E₂ - hA.eigenvalues k) / η) - Real.arctan ((E₁ - hA.eigenvalues k) / η) ≤
        2 * (η * w / l + η * (E₂ - E₁) / w) * (w / ((E₁ - hA.eigenvalues k) ^ 2 + w ^ 2)) := by
    set d := E₁ - hA.eigenvalues k
    have hd_ge : l ≤ d := by linarith [hall k]
    have hd_pos : 0 < d := lt_of_lt_of_le hl hd_ge
    have hden_pos : 0 < d ^ 2 + w ^ 2 := by positivity
    by_cases hdw : d < w
    · have h1 : Real.arctan ((E₂ - hA.eigenvalues k) / η) < Real.pi / 2 :=
        Real.arctan_lt_pi_div_two _
      have h2 : Real.pi / 2 - η / d ≤ Real.arctan (d / η) := by
        simpa [inv_div] using arctan_ge_half_pi_sub_inv (div_pos hd_pos hη)
      have h3 : Real.arctan ((E₂ - hA.eigenvalues k) / η) - Real.arctan (d / η) ≤ η / l := by
        have : η / d ≤ η / l := div_le_div_of_nonneg_left hη.le hl hd_ge
        linarith
      have h4 : (2 * w)⁻¹ ≤ w / (d ^ 2 + w ^ 2) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith
      have h5 : η / l ≤ 2 * (η * w / l) * (w / (d ^ 2 + w ^ 2)) := by
        have hmul : 2 * (η * w / l) * (2 * w)⁻¹ = η / l := by field_simp [hw.ne', hl.ne']
        have hnonneg : 0 ≤ 2 * (η * w / l) := by positivity
        linarith [mul_le_mul_of_nonneg_left h4 hnonneg]
      have h6 : 0 ≤ 2 * (η * (E₂ - E₁) / w) * (w / (d ^ 2 + w ^ 2)) := by
        have : 0 ≤ E₂ - E₁ := sub_nonneg.mpr hE
        positivity
      linarith
    · push Not at hdw
      have hInt : Real.arctan ((E₂ - hA.eigenvalues k) / η) - Real.arctan (d / η) =
          ∫ x in E₁..E₂, η / ((x - hA.eigenvalues k) ^ 2 + η ^ 2) :=
        (integral_poisson_kernel (hA.eigenvalues k) E₁ E₂ η hη.ne').symm
      have hbound : ∫ x in E₁..E₂, η / ((x - hA.eigenvalues k) ^ 2 + η ^ 2) ≤
          ∫ _x in E₁..E₂, η / d ^ 2 := by
        refine intervalIntegral.integral_mono_on hE ?_ intervalIntegrable_const fun x hx ↦ ?_
        · refine (continuous_const.div (by fun_prop) fun y ↦ ?_).intervalIntegrable _ _
          have : 0 < η ^ 2 := sq_pos_of_ne_zero hη.ne'
          nlinarith [sq_nonneg (y - hA.eigenvalues k)]
        · refine div_le_div_of_nonneg_left hη.le (sq_pos_of_ne_zero hd_pos.ne') ?_
          have hxd : d ≤ x - hA.eigenvalues k := by linarith [hx.1]
          nlinarith [sq_nonneg η]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
      have hdw_sq : d ^ 2 + w ^ 2 ≤ 2 * d ^ 2 := by nlinarith
      have h4 : (2 * d ^ 2)⁻¹ ≤ (d ^ 2 + w ^ 2)⁻¹ := inv_anti₀ hden_pos hdw_sq
      have h5 : (E₂ - E₁) * (η / d ^ 2) ≤ 2 * (η * (E₂ - E₁) / w) * (w / (d ^ 2 + w ^ 2)) := by
        have heq1 : (E₂ - E₁) * (η / d ^ 2) = 2 * (η * (E₂ - E₁)) * (2 * d ^ 2)⁻¹ := by
          field_simp [hd_pos.ne']
        have heq2 : 2 * (η * (E₂ - E₁) / w) * (w / (d ^ 2 + w ^ 2)) =
            2 * (η * (E₂ - E₁)) * (d ^ 2 + w ^ 2)⁻¹ := by
          field_simp [hw.ne', hden_pos.ne']
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left h4 (by nlinarith [hE, hη])
      have h6 : 0 ≤ 2 * (η * w / l) * (w / (d ^ 2 + w ^ 2)) := by positivity
      linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  rw [← Finset.mul_sum] at hsum
  calc (Real.pi)⁻¹ * ∑ k : n,
        (Real.arctan ((E₂ - hA.eigenvalues k) / η) - Real.arctan ((E₁ - hA.eigenvalues k) / η))
      ≤ (Real.pi)⁻¹ * (2 * (η * w / l + η * (E₂ - E₁) / w) *
          ∑ k : n, w / ((E₁ - hA.eigenvalues k) ^ 2 + w ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpi.le)
    _ = (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
          ∑ k : n, w / ((E₁ - hA.eigenvalues k) ^ 2 + w ^ 2) := by ring

/-- Poisson tail bound for a single eigenvalue separated by at least `l` from endpoint `E₀`. -/
theorem poisson_tail_le_of_dist_ge {lam E₁ E₂ E₀ η l : ℝ} (hE : E₁ ≤ E₂) (hη : 0 < η)
    (hl : 0 < l) (hdist : l ≤ |lam - E₀|) (hmono : ∀ E ∈ Set.Icc E₁ E₂, |lam - E₀| ≤ |lam - E|) :
    Real.pi⁻¹ * (Real.arctan ((E₂ - lam) / η) - Real.arctan ((E₁ - lam) / η)) ≤
      (2 * η * (E₂ - E₁) / (Real.pi * l)) * (l / ((lam - E₀) ^ 2 + l ^ 2)) := by
  have hint_eq : Real.arctan ((E₂ - lam) / η) - Real.arctan ((E₁ - lam) / η) =
      ∫ E in E₁..E₂, η / ((lam - E) ^ 2 + η ^ 2) := by
    have heq := (integral_poisson_kernel lam E₁ E₂ η hη.ne').symm
    refine heq.trans (intervalIntegral.integral_congr fun E _ ↦ ?_)
    ring_nf
  rw [hint_eq]
  have hsq_pos : 0 < (lam - E₀) ^ 2 := by
    rw [← sq_abs]; exact sq_pos_of_pos (lt_of_lt_of_le hl hdist)
  have hint_le : ∫ E in E₁..E₂, η / ((lam - E) ^ 2 + η ^ 2) ≤ (E₂ - E₁) * (η / (lam - E₀) ^ 2) :=
    (intervalIntegral.integral_mono_on hE ((continuous_const.div (by fun_prop)
      fun _ ↦ by positivity).intervalIntegrable E₁ E₂) intervalIntegrable_const fun E hE' ↦
        div_le_div_of_nonneg_left hη.le hsq_pos <| by
          have : (lam - E₀) ^ 2 ≤ (lam - E) ^ 2 := by
            rw [← sq_abs (lam - E₀), ← sq_abs (lam - E)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hmono E hE') 2
          linarith [sq_nonneg η]).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
  have hdom : 1 / (lam - E₀) ^ 2 ≤ 2 / ((lam - E₀) ^ 2 + l ^ 2) := by
    rw [div_le_div_iff₀ hsq_pos (by positivity)]
    have : l ^ 2 ≤ (lam - E₀) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hl.le hdist 2
    linarith
  calc (Real.pi)⁻¹ * ∫ E in E₁..E₂, η / ((lam - E) ^ 2 + η ^ 2)
      ≤ (Real.pi)⁻¹ * ((E₂ - E₁) * (η / (lam - E₀) ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.pi_pos.le)
    _ = (Real.pi)⁻¹ * (E₂ - E₁) * η * (1 / (lam - E₀) ^ 2) := by ring
    _ ≤ (Real.pi)⁻¹ * (E₂ - E₁) * η * (2 / ((lam - E₀) ^ 2 + l ^ 2)) := by gcongr
    _ = (2 * η * (E₂ - E₁) / (Real.pi * l)) * (l / ((lam - E₀) ^ 2 + l ^ 2)) := by
        field_simp [Real.pi_pos.ne', hl.ne']

/-- Deterministic upper bound on `smoothedCount A a b η` in terms of the sharp eigenvalue count
above `a - ℓ` plus a Poisson tail controlled by `Im Tr (A - (a + i ℓ) • 1)⁻¹`. -/
theorem smoothedCount_le_card_add_im_trace {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {a b η ℓ : ℝ} (hab : a ≤ b) (hη : 0 < η) (hℓ : 0 < ℓ) :
    smoothedCount A a b η ≤
      ((Finset.univ.filter (fun j : Fin (Fintype.card (Fin N)) ↦
        a - ℓ < hA.eigenvalues₀ j)).card : ℝ) +
      (2 / Real.pi) * (b - a) * (η / ℓ) *
        ((A - ((a : ℂ) + (ℓ : ℂ) * Complex.I) • 1)⁻¹.trace).im := by
  rw [smoothedCount_eq_sum_arctan_eigenvalues₀ hA a b hη.ne',
    im_trace_inv_sub_eq_sum_eigenvalues₀ hA hℓ.ne']
  set S : Finset (Fin (Fintype.card (Fin N))) :=
    Finset.univ.filter (fun j ↦ a - ℓ < hA.eigenvalues₀ j)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ a - ℓ < hA.eigenvalues₀ j)]
  have h1 : ∑ j ∈ S, Real.pi⁻¹ * (Real.arctan ((b - hA.eigenvalues₀ j) / η) -
      Real.arctan ((a - hA.eigenvalues₀ j) / η)) ≤ (S.card : ℝ) := by
    calc ∑ j ∈ S, Real.pi⁻¹ * (Real.arctan ((b - hA.eigenvalues₀ j) / η) -
            Real.arctan ((a - hA.eigenvalues₀ j) / η))
        ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have hlt : Real.arctan ((b - hA.eigenvalues₀ j) / η) -
              Real.arctan ((a - hA.eigenvalues₀ j) / η) ≤ Real.pi := by
            linarith [Real.arctan_lt_pi_div_two ((b - hA.eigenvalues₀ j) / η),
              Real.neg_pi_div_two_lt_arctan ((a - hA.eigenvalues₀ j) / η)]
          exact (mul_le_mul_of_nonneg_left hlt (inv_nonneg.mpr Real.pi_pos.le)).trans_eq
            (inv_mul_cancel₀ Real.pi_pos.ne')
      _ = (S.card : ℝ) := by simp
  have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ a - ℓ < hA.eigenvalues₀ j),
        Real.pi⁻¹ * (Real.arctan ((b - hA.eigenvalues₀ j) / η) -
          Real.arctan ((a - hA.eigenvalues₀ j) / η)) ≤
      (2 / Real.pi) * (b - a) * (η / ℓ) *
        ∑ j : Fin (Fintype.card (Fin N)), ℓ / ((hA.eigenvalues₀ j - a) ^ 2 + ℓ ^ 2) := by
    calc ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ a - ℓ < hA.eigenvalues₀ j),
            Real.pi⁻¹ * (Real.arctan ((b - hA.eigenvalues₀ j) / η) -
              Real.arctan ((a - hA.eigenvalues₀ j) / η))
        ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ a - ℓ < hA.eigenvalues₀ j),
            (2 / Real.pi) * (b - a) * (η / ℓ) *
              (ℓ / ((hA.eigenvalues₀ j - a) ^ 2 + ℓ ^ 2)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hle : hA.eigenvalues₀ j ≤ a - ℓ := not_lt.mp (Finset.mem_filter.mp hj).2
          have htail := poisson_tail_le_of_dist_ge hab hη hℓ (E₀ := a)
            (by rw [abs_of_nonpos (by linarith)]; linarith) fun E hE' ↦ by
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hE'.1])]
              linarith [hE'.1]
          refine htail.trans_eq ?_
          field_simp [Real.pi_pos.ne', hℓ.ne']
      _ ≤ ∑ j : Fin (Fintype.card (Fin N)),
            (2 / Real.pi) * (b - a) * (η / ℓ) *
              (ℓ / ((hA.eigenvalues₀ j - a) ^ 2 + ℓ ^ 2)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ ?_
          have hpi : 0 < Real.pi := Real.pi_pos
          have hba : 0 ≤ b - a := sub_nonneg.mpr hab
          positivity
      _ = (2 / Real.pi) * (b - a) * (η / ℓ) *
            ∑ j : Fin (Fintype.card (Fin N)), ℓ / ((hA.eigenvalues₀ j - a) ^ 2 + ℓ ^ 2) := by
          rw [Finset.mul_sum]
  exact add_le_add h1 h2

/-! ### 2. Perturbation derivatives of `smoothedCount` -/

section SmoothedCountCalculus

private local instance matrixComplexNormedAlgebraReal {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

private lemma isHermitian_add_real_smul {m : Type*} {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) : (A + t • B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hA.eq]
  congr 1
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.star_def, map_mul, Complex.conj_ofReal]
  have := congrFun (congrFun hB.eq i) j
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrArg ((t : ℂ) * ·) this

private lemma resolvent_real_eq_perturbed {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ) (η x : ℝ) :
    (B - ((x : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix m m ℂ))⁻¹ =
      Matrix.perturbedResolvent B (-1) ((η : ℂ) * Complex.I) x := by
  rw [Matrix.perturbedResolvent_def]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.real_smul]; ring
  · simp [hij]

private lemma hasDerivAt_resolvent_real {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {η : ℝ} (hη : η ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (B - ((t : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹)
      ((B - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ *
        (B - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹) x := by
  have h0 : HasDerivAt (fun t : ℝ ↦ Matrix.perturbedResolvent B (-1) ((η : ℂ) * Complex.I) t)
      (-(Matrix.perturbedResolvent B (-1) ((η : ℂ) * Complex.I) x * (-1) *
        Matrix.perturbedResolvent B (-1) ((η : ℂ) * Complex.I) x)) x :=
    Matrix.hasDerivAt_perturbedResolvent hB Matrix.isHermitian_one.neg (by simp [hη]) x
  have heq : (fun t : ℝ ↦ (B - ((t : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹) =
      fun t : ℝ ↦ Matrix.perturbedResolvent B (-1) ((η : ℂ) * Complex.I) t :=
    funext fun t ↦ resolvent_real_eq_perturbed B η t
  rw [heq, resolvent_real_eq_perturbed B η x]
  simpa using h0

private lemma continuous_im_trace_resolvent_real {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun x : ℝ ↦ ((B - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹.trace).im) := by
  have h1 := (Matrix.contDiff_perturbedResolvent hB Matrix.isHermitian_one.neg
    (z := (η : ℂ) * Complex.I) (by simp [hη])).continuous
  have h2 : (fun x : ℝ ↦ ((B - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹.trace).im) =
      fun x : ℝ ↦ (Matrix.perturbedResolvent B (-1) ((η : ℂ) * Complex.I) x).trace.im :=
    funext fun x ↦ by rw [resolvent_real_eq_perturbed]
  rw [h2]
  exact Complex.continuous_im.comp
    ((Matrix.traceLinearMap m ℂ ℂ).toContinuousLinearMap.continuous.comp h1)

private lemma continuous_perturbedResolvent_2d {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {η : ℝ} (hη : η ≠ 0) :
    Continuous
      (fun p : ℝ × ℝ ↦ Matrix.perturbedResolvent A B ((p.2 : ℂ) + (η : ℂ) * Complex.I) p.1) := by
  let g : ℝ × ℝ → Matrix n n ℂ :=
    fun q ↦ A + q.1 • B - ((q.2 : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix n n ℂ)
  have hg : Continuous g := by fun_prop
  have heq :
      (fun q : ℝ × ℝ ↦ Matrix.perturbedResolvent A B ((q.2 : ℂ) + (η : ℂ) * Complex.I) q.1) =
        Ring.inverse ∘ g := by
    funext q
    rw [Function.comp_apply, Matrix.perturbedResolvent_def, Matrix.nonsing_inv_eq_ringInverse]
  rw [heq, continuous_iff_continuousAt]
  intro p
  have hAt : (A + p.1 • B).IsHermitian := isHermitian_add_real_smul hA hB p.1
  obtain ⟨u, hu⟩ := hAt.isUnit_sub_smul_one_of_im_ne_zero (z := (p.2 : ℂ) + (η : ℂ) * Complex.I)
    (by simp [hη])
  have hu' : (u : Matrix n n ℂ) = g p := hu
  have hinv : ContinuousAt (Ring.inverse : Matrix n n ℂ → Matrix n n ℂ) (g p) :=
    hu' ▸ (contDiffAt_ringInverse ℝ u (n := 0)).continuousAt
  exact hinv.comp hg.continuousAt

private lemma ftc_x_perturbedResolvent {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) (u : ℝ) :
    ∫ x in E₁..E₂,
      (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u * B *
        Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u).trace).im =
      -((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * Complex.I) u).trace.im -
        (B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * Complex.I) u).trace.im) := by
  have hAt : (A + u • B).IsHermitian := isHermitian_add_real_smul hA hB u
  let L : Matrix n n ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ (B * X).trace.im
      map_add' := fun X Y ↦ by simp [mul_add, Matrix.trace_add]
      map_smul' := fun r X ↦ by simp [Complex.real_smul] }
  have hderiv_x (x : ℝ) :
      HasDerivAt
        (fun y : ℝ ↦
          (B * Matrix.perturbedResolvent A B ((y : ℂ) + (η : ℂ) * Complex.I) u).trace.im)
        ((Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u * B *
          Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u).trace.im) x := by
    have hres := hasDerivAt_resolvent_real hAt hη x
    have hcomp := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hres
    have hfun : (L.toContinuousLinearMap ∘
        fun y : ℝ ↦ (A + u • B - ((y : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹) =
        fun y : ℝ ↦
          (B * Matrix.perturbedResolvent A B ((y : ℂ) + (η : ℂ) * Complex.I) u).trace.im := by
      funext y
      change (B * (A + u • B - ((y : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹).trace.im = _
      rw [Matrix.perturbedResolvent_def]
    have hval : L.toContinuousLinearMap ((A + u • B - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ *
        (A + u • B - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹) =
        (Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u * B *
          Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u).trace.im := by
      change (B * ((A + u • B - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ *
        (A + u • B - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹)).trace.im = _
      congr 1
      rw [Matrix.perturbedResolvent_def, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    rwa [hfun, hval] at hcomp
  have hcr : Continuous
      (fun x : ℝ ↦ Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u) :=
    (continuous_perturbedResolvent_2d hA hB hη).comp (continuous_const.prodMk continuous_id)
  have hcont_x : Continuous (fun x : ℝ ↦
      (Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u * B *
        Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u).trace.im) :=
    Complex.continuous_im.comp
      ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.continuous.comp
        ((hcr.mul continuous_const).mul hcr))
  simp_rw [Complex.neg_im]
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv_x x)
      (hcont_x.intervalIntegrable E₁ E₂)]

private lemma ftc_u_perturbedResolvent {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {η : ℝ} (hη : η ≠ 0)
    (x s : ℝ) :
    ((A + s • B - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹.trace).im -
      ((A - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹.trace).im =
    ∫ u in (0 : ℝ)..s,
      (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u * B *
        Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u).trace).im := by
  let L : Matrix n n ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ X.trace.im
      map_add' := fun X Y ↦ by simp [Matrix.trace_add]
      map_smul' := fun r X ↦ by simp [Complex.real_smul] }
  have hdu (u : ℝ) :
      HasDerivAt
        (fun r : ℝ ↦ (Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) r).trace.im)
        ((-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u * B *
          Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u).trace).im) u := by
    have hres := Matrix.hasDerivAt_perturbedResolvent hA hB (z := (x : ℂ) + (η : ℂ) * Complex.I)
      (by simp [hη]) u
    have hcomp := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u hres
    have hfun : (L.toContinuousLinearMap ∘
        Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I)) =
        fun r : ℝ ↦
          (Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) r).trace.im := rfl
    have hval : L.toContinuousLinearMap
        (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u * B *
          Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u)) =
        (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u * B *
          Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u).trace).im := by
      change (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u * B *
        Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u)).trace.im = _
      rw [Matrix.trace_neg]
    rwa [hfun, hval] at hcomp
  have hcr : Continuous
      (fun u : ℝ ↦ Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u) :=
    (continuous_perturbedResolvent_2d hA hB hη).comp (continuous_id.prodMk continuous_const)
  have hcu : Continuous (fun u : ℝ ↦
      (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u * B *
        Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u).trace).im) :=
    Complex.continuous_im.comp
      (((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.continuous.comp
        ((hcr.mul continuous_const).mul hcr)).neg)
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hdu u)
    (hcu.intervalIntegrable 0 s)
  rw [h0]
  simp [Matrix.perturbedResolvent_def]

/-- Exact first derivative of `t ↦ smoothedCount (A + t • B) E₁ E₂ η`:
the energy integral over `[E₁, E₂]` collapses via FTC to boundary resolvent evaluations. -/
theorem hasDerivAt_smoothedCount_perturbed {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η)
      (-(Real.pi)⁻¹ *
        ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * Complex.I) t).trace.im -
          (B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * Complex.I) t).trace.im)) t := by
  have hinv_cont := continuous_perturbedResolvent_2d hA hB hη
  have hcont_2d : Continuous (fun p : ℝ × ℝ ↦
      (-(Matrix.perturbedResolvent A B ((p.1 : ℂ) + (η : ℂ) * Complex.I) p.2 * B *
        Matrix.perturbedResolvent A B ((p.1 : ℂ) + (η : ℂ) * Complex.I) p.2).trace).im) := by
    have hinv_swap : Continuous (fun p : ℝ × ℝ ↦
        Matrix.perturbedResolvent A B ((p.1 : ℂ) + (η : ℂ) * Complex.I) p.2) :=
      hinv_cont.comp continuous_swap
    exact Complex.continuous_im.comp
      (((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.continuous.comp
        ((hinv_swap.mul continuous_const).mul hinv_swap)).neg)
  have hdiff_s (s : ℝ) :
      smoothedCount (A + s • B) E₁ E₂ η - smoothedCount A E₁ E₂ η =
        -(Real.pi)⁻¹ * ∫ u in (0 : ℝ)..s,
          ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * Complex.I) u).trace.im -
            (B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * Complex.I) u).trace.im) := by
    have hcontA := continuous_im_trace_resolvent_real hA hη
    have hcontAs := continuous_im_trace_resolvent_real (isHermitian_add_real_smul hA hB s) hη
    have hswap :
        ∫ x in E₁..E₂, ∫ u in (0 : ℝ)..s,
          (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u * B *
            Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u).trace).im =
        ∫ u in (0 : ℝ)..s, ∫ x in E₁..E₂,
          (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u * B *
            Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * Complex.I) u).trace).im := by
      refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
      exact (hcont_2d.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    rw [smoothedCount_def, smoothedCount_def, ← mul_sub,
      ← intervalIntegral.integral_sub (hcontAs.intervalIntegrable E₁ E₂)
        (hcontA.intervalIntegrable E₁ E₂)]
    simp_rw [ftc_u_perturbedResolvent hA hB hη _ s]
    rw [hswap]
    simp_rw [ftc_x_perturbedResolvent hA hB E₁ E₂ hη, intervalIntegral.integral_neg]
    ring
  have hcont_g : Continuous (fun u : ℝ ↦
      ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * Complex.I) u).trace.im -
        (B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * Complex.I) u).trace.im)) := by
    have h1 := (Matrix.contDiff_perturbedResolvent hA hB (z := (E₂ : ℂ) + (η : ℂ) * Complex.I)
      (by simp [hη])).continuous
    have h2 := (Matrix.contDiff_perturbedResolvent hA hB (z := (E₁ : ℂ) + (η : ℂ) * Complex.I)
      (by simp [hη])).continuous
    exact (Complex.continuous_im.comp
      ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.continuous.comp
        (continuous_const.mul h1))).sub
      (Complex.continuous_im.comp
        ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.continuous.comp
          (continuous_const.mul h2)))
  have hftc := intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 t)
    (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt
  have hfun : (fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η) =
      fun s : ℝ ↦ smoothedCount A E₁ E₂ η + -(Real.pi)⁻¹ *
        ∫ u in (0 : ℝ)..s,
          ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * Complex.I) u).trace.im -
            (B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * Complex.I) u).trace.im) := by
    funext s; linarith [hdiff_s s]
  rw [hfun]
  simpa using (hftc.const_mul (-(Real.pi)⁻¹)).const_add (smoothedCount A E₁ E₂ η)

private lemma hasDerivAt_trace_pow_mul_perturbed {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((B * Matrix.perturbedResolvent A B z s) ^ (k + 1)).trace)
      (-((k + 1 : ℂ) * ((B * Matrix.perturbedResolvent A B z t) ^ (k + 2)).trace)) t := by
  have hres := Matrix.hasDerivAt_perturbedResolvent hA hB hz t
  let L : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun X ↦ B * X
      map_add' := fun X Y ↦ mul_add B X Y
      map_smul' := fun r X ↦ by simp }
  have hmul : HasDerivAt (fun s : ℝ ↦ B * Matrix.perturbedResolvent A B z s)
      (-(B * Matrix.perturbedResolvent A B z t * B * Matrix.perturbedResolvent A B z t)) t := by
    have hcomp := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hres
    have hfun : (L.toContinuousLinearMap ∘ Matrix.perturbedResolvent A B z) =
        fun s : ℝ ↦ B * Matrix.perturbedResolvent A B z s := rfl
    have hval : L.toContinuousLinearMap
        (-(Matrix.perturbedResolvent A B z t * B * Matrix.perturbedResolvent A B z t)) =
        -(B * Matrix.perturbedResolvent A B z t * B * Matrix.perturbedResolvent A B z t) := by
      change B * -(Matrix.perturbedResolvent A B z t * B * Matrix.perturbedResolvent A B z t) = _
      simp [Matrix.mul_assoc]
    rwa [hfun, hval] at hcomp
  have hpow : ∀ m : ℕ, HasDerivAt (fun s : ℝ ↦ (B * Matrix.perturbedResolvent A B z s) ^ (m + 1))
      (-((m + 1 : ℂ) • ((B * Matrix.perturbedResolvent A B z t) ^ (m + 2)))) t := by
    intro m
    induction m with
    | zero =>
      simpa [pow_one, pow_two, Matrix.mul_assoc] using hmul
    | succ m ih =>
      have hprod := HasDerivAt.fun_mul ih hmul
      have hfun : (fun s : ℝ ↦ (B * Matrix.perturbedResolvent A B z s) ^ (m + 1 + 1)) =
          fun s ↦ (B * Matrix.perturbedResolvent A B z s) ^ (m + 1) *
            (B * Matrix.perturbedResolvent A B z s) :=
        funext fun s ↦ pow_succ _ _
      rw [hfun]
      set X := B * Matrix.perturbedResolvent A B z t
      have hval :
          -((m + 1 : ℂ) • X ^ (m + 2)) * X +
              X ^ (m + 1) * -(B * Matrix.perturbedResolvent A B z t * B *
                Matrix.perturbedResolvent A B z t) =
            -((m + 1 + 1 : ℂ) • X ^ (m + 3)) := by
        have hX2 : -(B * Matrix.perturbedResolvent A B z t * B *
            Matrix.perturbedResolvent A B z t) = -(X * X) := by
          simp [X, Matrix.mul_assoc]
        rw [hX2]
        have hpow_step : X ^ (m + 2) * X = X ^ (m + 3) := (pow_succ X (m + 2)).symm
        have hpow_step2 : X ^ (m + 1) * (X * X) = X ^ (m + 3) := by
          rw [← Matrix.mul_assoc, ← pow_succ, ← pow_succ]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, hpow_step, hpow_step2]
        module
      have heq : (m + 1 + 2 : ℕ) = m + 3 := rfl
      rw [heq]
      exact hprod.congr_deriv (by simpa only [X, Nat.cast_add, Nat.cast_one] using hval)
  let T : Matrix n n ℂ →ₗ[ℝ] ℂ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r X ↦ by simp [Complex.real_smul] }
  have htr := T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hpow k)
  have hfun : (T.toContinuousLinearMap ∘
      fun s : ℝ ↦ (B * Matrix.perturbedResolvent A B z s) ^ (k + 1)) =
      fun s : ℝ ↦ ((B * Matrix.perturbedResolvent A B z s) ^ (k + 1)).trace := rfl
  have hval : T.toContinuousLinearMap
      (-((k + 1 : ℂ) • ((B * Matrix.perturbedResolvent A B z t) ^ (k + 2)))) =
      -((k + 1 : ℂ) * ((B * Matrix.perturbedResolvent A B z t) ^ (k + 2)).trace) := by
    change (-((k + 1 : ℂ) • ((B * Matrix.perturbedResolvent A B z t) ^ (k + 2)))).trace = _
    rw [Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  rwa [hfun, hval] at htr

/-- Exact higher derivative formula for `t ↦ smoothedCount (A + t • B) E₁ E₂ η` (`k ≥ 1`). -/
theorem iteratedDeriv_smoothedCount_perturbed {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) (k : ℕ) (t : ℝ) :
    iteratedDeriv (k + 1) (fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η) t =
      ((-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / Real.pi) *
        (((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * Complex.I) t) ^
            (k + 1)).trace.im -
          ((B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * Complex.I) t) ^
            (k + 1)).trace.im) := by
  induction k generalizing t with
  | zero =>
    rw [iteratedDeriv_one]
    have h1 := (hasDerivAt_smoothedCount_perturbed hA hB E₁ E₂ hη t).deriv
    rw [h1]
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one]
    ring
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (k + 1) (fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η) =
        fun s ↦ ((-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / Real.pi) *
          (((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * Complex.I) s) ^
              (k + 1)).trace.im -
            ((B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * Complex.I) s) ^
              (k + 1)).trace.im) :=
      funext ih
    rw [hfun]
    have hd₂ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_trace_pow_mul_perturbed hA hB (z := (E₂ : ℂ) + (η : ℂ) * Complex.I)
        (by simp [hη]) k t)
    have hd₁ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_trace_pow_mul_perturbed hA hB (z := (E₁ : ℂ) + (η : ℂ) * Complex.I)
        (by simp [hη]) k t)
    have hd : HasDerivAt
        (fun s ↦ ((-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / Real.pi) *
          (((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * Complex.I) s) ^
              (k + 1)).trace.im -
            ((B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * Complex.I) s) ^
              (k + 1)).trace.im))
        (((-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / Real.pi) *
          ((-((k + 1 : ℂ) *
            ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * Complex.I) t) ^
              (k + 2)).trace)).im -
          (-((k + 1 : ℂ) *
            ((B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * Complex.I) t) ^
              (k + 2)).trace)).im))
        t :=
      (hd₂.sub hd₁).const_mul ((-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / Real.pi)
    rw [hd.deriv]
    simp only [Complex.neg_im,
      show ∀ (c : ℝ) (z : ℂ), ((c : ℂ) * z).im = c * z.im from fun c z ↦ by simp,
      show ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- Smoothness (`C^∞`) of `t ↦ smoothedCount (A + t • B) E₁ E₂ η`. -/
theorem contDiff_smoothedCount_perturbed {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η) := by
  rw [contDiff_infty]
  intro m
  cases m with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun t ↦
      (hasDerivAt_smoothedCount_perturbed hA hB E₁ E₂ hη t).differentiableAt
  | succ m =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_smoothedCount_perturbed hA hB E₁ E₂ hη t).differentiableAt,
      by simp, ?_⟩
    have hderiv : deriv (fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η) =
        fun t ↦ -(Real.pi)⁻¹ *
          ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * Complex.I) t).trace.im -
            (B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * Complex.I) t).trace.im) :=
      funext fun t ↦ (hasDerivAt_smoothedCount_perturbed hA hB E₁ E₂ hη t).deriv
    rw [hderiv]
    have hc₂ := Matrix.contDiff_perturbedResolvent hA hB (z := (E₂ : ℂ) + (η : ℂ) * Complex.I)
      (by simp [hη])
    have hc₁ := Matrix.contDiff_perturbedResolvent hA hB (z := (E₁ : ℂ) + (η : ℂ) * Complex.I)
      (by simp [hη])
    let L : Matrix n n ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun X ↦ (B * X).trace.im
        map_add' := fun X Y ↦ by simp [mul_add, Matrix.trace_add]
        map_smul' := fun r X ↦ by simp [Complex.real_smul] }
    exact contDiff_const.mul
      ((L.toContinuousLinearMap.contDiff.comp (hc₂.of_le (by simp))).sub
        (L.toContinuousLinearMap.contDiff.comp (hc₁.of_le (by simp))))

end SmoothedCountCalculus

/-! ### 3. Canonical `C^∞` smooth cutoff family `smoothEdgeCutoff` and `cutoffProduct` -/

/-- Canonical `C^∞` antitone cutoff equal to `1` on `(-∞, a]` and `0` on `[b, ∞)`
for `a < b`. -/
def smoothEdgeCutoff (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((b - x) / (b - a))

/-- Definitional expansion of `smoothEdgeCutoff`. -/
theorem smoothEdgeCutoff_def (a b x : ℝ) :
    smoothEdgeCutoff a b x = Real.smoothTransition ((b - x) / (b - a)) := (rfl)

/-- Reflection identity: for `a < b`,
`smoothEdgeCutoff a b x = 1 - Real.smoothTransition ((x - a) / (b - a))`. -/
theorem smoothEdgeCutoff_eq_one_sub {a b x : ℝ} (hab : a < b) :
    smoothEdgeCutoff a b x = 1 - Real.smoothTransition ((x - a) / (b - a)) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  set u : ℝ := (x - a) / (b - a)
  have h1u : (b - x) / (b - a) = 1 - u := by dsimp only [u]; field_simp [hba]; ring
  rw [smoothEdgeCutoff_def, h1u]
  have hden_pos : 0 < expNegInvGlue u + expNegInvGlue (1 - u) :=
    Real.smoothTransition.pos_denom u
  simp only [Real.smoothTransition]
  rw [one_sub_div hden_pos.ne', add_sub_cancel_left, add_comm (expNegInvGlue (1 - u)),
    sub_sub_cancel]

/-- `smoothEdgeCutoff a b` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothEdgeCutoff (a b : ℝ) : ContDiff ℝ ∞ (smoothEdgeCutoff a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const (b - a))

/-- `smoothEdgeCutoff a b x` lies in `[0, 1]`. -/
theorem smoothEdgeCutoff_mem_Icc (a b x : ℝ) : smoothEdgeCutoff a b x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- `smoothEdgeCutoff a b x` is nonnegative. -/
theorem smoothEdgeCutoff_nonneg (a b x : ℝ) : 0 ≤ smoothEdgeCutoff a b x :=
  (smoothEdgeCutoff_mem_Icc a b x).1

/-- `smoothEdgeCutoff a b x` is at most `1`. -/
theorem smoothEdgeCutoff_le_one (a b x : ℝ) : smoothEdgeCutoff a b x ≤ 1 :=
  (smoothEdgeCutoff_mem_Icc a b x).2

/-- `smoothEdgeCutoff a b x = 1` whenever `x ≤ a` (for `a < b`). -/
theorem smoothEdgeCutoff_eq_one {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    smoothEdgeCutoff a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))

/-- `smoothEdgeCutoff a b x = 0` whenever `b ≤ x` (for `a < b`). -/
theorem smoothEdgeCutoff_eq_zero {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    smoothEdgeCutoff a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (sub_pos.mpr hab).le)

/-- `smoothEdgeCutoff a b` is antitone on `ℝ` when `a < b`. -/
theorem antitone_smoothEdgeCutoff {a b : ℝ} (hab : a < b) : Antitone (smoothEdgeCutoff a b) :=
  fun _ _ hxy ↦ Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left hxy b) (sub_pos.mpr hab).le)

/-- For every order `k ≥ 1`, `iteratedDeriv k (smoothEdgeCutoff a b)` vanishes outside `[a, b]`. -/
theorem iteratedDeriv_smoothEdgeCutoff_eq_zero_of_notMem {a b : ℝ} (hab : a < b) {k : ℕ}
    (hk : 1 ≤ k) {x : ℝ} (hx : x ∉ Set.Icc a b) :
    iteratedDeriv k (smoothEdgeCutoff a b) x = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hlt | hgt
  · have hev : smoothEdgeCutoff a b =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      exact smoothEdgeCutoff_eq_one hab hy.le
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
    simp [Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hk)]
  · have hev : smoothEdgeCutoff a b =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      exact smoothEdgeCutoff_eq_zero hab hy.le
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
    simp [Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hk)]

/-- Every derivative of `smoothEdgeCutoff a b` (`a < b`) is uniformly bounded on `ℝ`. -/
theorem exists_bound_iteratedDeriv_smoothEdgeCutoff {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv k (smoothEdgeCutoff a b) x| ≤ C := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, zero_le_one, fun x ↦ ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (smoothEdgeCutoff_nonneg a b x)]
    exact smoothEdgeCutoff_le_one a b x
  · have hcont : Continuous (fun x ↦ |iteratedDeriv k (smoothEdgeCutoff a b) x|) :=
      ((contDiff_smoothEdgeCutoff a b).continuous_iteratedDeriv k (by simp)).abs
    obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hab.le) hcont.continuousOn
    refine ⟨|iteratedDeriv k (smoothEdgeCutoff a b) x₀|, abs_nonneg _, fun x ↦ ?_⟩
    by_cases hx : x ∈ Set.Icc a b
    · exact hx₀ hx
    · rw [iteratedDeriv_smoothEdgeCutoff_eq_zero_of_notMem hab (Nat.one_le_iff_ne_zero.mpr hk) hx,
        abs_zero]
      exact abs_nonneg _

/-- Generic `k`-variate shifted product `∏ r < k, φ (x r - r)` for a scalar cutoff `φ`. -/
def cutoffProduct (φ : ℝ → ℝ) (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∏ r : Fin k, φ (x r - (r.val : ℝ))

/-- Definitional expansion of `cutoffProduct`. -/
theorem cutoffProduct_def (φ : ℝ → ℝ) (k : ℕ) (x : Fin k → ℝ) :
    cutoffProduct φ k x = ∏ r : Fin k, φ (x r - (r.val : ℝ)) := (rfl)

/-- Nonnegativity of `cutoffProduct φ k` when `φ` is nonnegative. -/
theorem cutoffProduct_nonneg {φ : ℝ → ℝ} (hφ : ∀ t, 0 ≤ φ t) (k : ℕ) (x : Fin k → ℝ) :
    0 ≤ cutoffProduct φ k x :=
  Finset.prod_nonneg fun _ _ ↦ hφ _

/-- Upper bound `≤ 1` for `cutoffProduct φ k` when `0 ≤ φ ≤ 1`. -/
theorem cutoffProduct_le_one {φ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ φ t) (h1 : ∀ t, φ t ≤ 1)
    (k : ℕ) (x : Fin k → ℝ) : cutoffProduct φ k x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ h0 _) (fun _ _ ↦ h1 _)

/-- Coordinatewise antitonicity of `cutoffProduct φ k` when `φ` is antitone and nonnegative. -/
theorem cutoffProduct_antitone {φ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ φ t) (ha : Antitone φ) (k : ℕ)
    {v w : Fin k → ℝ} (hvw : ∀ r, v r ≤ w r) :
    cutoffProduct φ k w ≤ cutoffProduct φ k v := by
  refine Finset.prod_le_prod₀ (fun r _ ↦ h0 _) fun r _ ↦ ha (sub_le_sub_right (hvw r) _)

/-- Continuity of `cutoffProduct φ k` when `φ` is continuous. -/
theorem continuous_cutoffProduct {φ : ℝ → ℝ} (hφ : Continuous φ) (k : ℕ) :
    Continuous (cutoffProduct φ k) :=
  continuous_finsetProd _ fun r _ ↦ hφ.comp ((continuous_apply r).sub continuous_const)

/-- Generic Poisson sandwich lower bound for any `[0, 1]`-valued cutoff `χ` vanishing on
`[2/3, ∞)`. -/
theorem cutoff_smoothedCount_le_of_eig_le {χ : ℝ → ℝ}
    (h_zero : ∀ {x : ℝ}, 2 / 3 ≤ x → χ x = 0) (h_le : ∀ x : ℝ, χ x ≤ 1)
    {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {E₁ E₂ η l₁ : ℝ} (hη : 0 < η) (h4η : 4 * η ≤ l₁)
    (hmax : hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₂ - l₁) :
    χ (smoothedCount A E₁ E₂ η) ≤
      if hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ + l₁ then 1 else 0 := by
  let idx0 : Fin (Fintype.card (Fin N)) := ⟨0, by simp [hN]⟩
  by_cases hle : hA.eigenvalues₀ idx0 ≤ E₁ + l₁
  · rw [ite_eq_left hle]; exact h_le _
  · rw [ite_eq_right hle]
    push Not at hle
    have hE12 : E₁ ≤ E₂ := by linarith
    have hge_two_thirds : (2 : ℝ) / 3 ≤ smoothedCount A E₁ E₂ η := by
      rw [smoothedCount_eq_sum_arctan_eigenvalues₀ hA E₁ E₂ hη.ne']
      have hterm_nn (k : Fin (Fintype.card (Fin N))) : 0 ≤ Real.pi⁻¹ *
          (Real.arctan ((E₂ - hA.eigenvalues₀ k) / η) -
            Real.arctan ((E₁ - hA.eigenvalues₀ k) / η)) :=
        mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
          (sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hη.le)))
      have hsingle := Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ idx0)
      have hhi : (4 : ℝ) ≤ (E₂ - hA.eigenvalues₀ idx0) / η := by
        rw [le_div_iff₀ hη]; linarith
      have hlo : (E₁ - hA.eigenvalues₀ idx0) / η ≤ -4 := by
        rw [div_le_iff₀ hη]; linarith
      have hsqrt3 : Real.sqrt 3 ≤ 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by norm_num)
      have hpi3 : Real.arctan (Real.sqrt 3) = Real.pi / 3 := by
        rw [← Real.tan_pi_div_three, Real.arctan_tan (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])]
      have harctan_hi : Real.pi / 3 ≤ Real.arctan ((E₂ - hA.eigenvalues₀ idx0) / η) :=
        hpi3 ▸ Real.arctan_mono (hsqrt3.trans hhi)
      have harctan_lo : Real.arctan ((E₁ - hA.eigenvalues₀ idx0) / η) ≤ -(Real.pi / 3) := by
        have h1 : Real.arctan ((E₁ - hA.eigenvalues₀ idx0) / η) ≤ Real.arctan (-4) :=
          Real.arctan_mono hlo
        rw [Real.arctan_neg] at h1
        have h4 : Real.pi / 3 ≤ Real.arctan 4 := hpi3 ▸ Real.arctan_mono hsqrt3
        linarith
      have h23 : (2 : ℝ) / 3 ≤ Real.pi⁻¹ *
          (Real.arctan ((E₂ - hA.eigenvalues₀ idx0) / η) -
            Real.arctan ((E₁ - hA.eigenvalues₀ idx0) / η)) := by
        have hdiff : 2 * Real.pi / 3 ≤ Real.arctan ((E₂ - hA.eigenvalues₀ idx0) / η) -
            Real.arctan ((E₁ - hA.eigenvalues₀ idx0) / η) := by linarith
        calc (2 : ℝ) / 3 = Real.pi⁻¹ * (2 * Real.pi / 3) := by
              field_simp [Real.pi_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr Real.pi_pos.le)
      exact h23.trans hsingle
    rw [h_zero hge_two_thirds]

/-! ### 4. `edgeResolventInt`, `twEdgeCut₁`, and compatibility theorems -/

/-- Normalized Poisson-smoothed spectral count over `[E₁, E₂]` at resolution `η`:
`(1 / π) ∫_{E₁}^{E₂} Im Tr (A - (E + iη) I)⁻¹ dE`. Factored onto `smoothedCount`. -/
def edgeResolventInt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (E₁ E₂ η : ℝ) : ℝ :=
  smoothedCount A E₁ E₂ η

/-- Definitional expansion of `edgeResolventInt`. -/
theorem edgeResolventInt_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (E₁ E₂ η : ℝ) :
    edgeResolventInt A E₁ E₂ η =
      (1 / Real.pi) * ∫ E in E₁..E₂, (((A - (⟨E, η⟩ : ℂ) • 1)⁻¹).trace).im := by
  rw [edgeResolventInt, smoothedCount_def, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun E _ ↦ ?_
  have hz : (⟨E, η⟩ : ℂ) = (E : ℂ) + (η : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [hz]

/-- **Exact `arctan` formula** for `edgeResolventInt` of a Hermitian matrix. -/
theorem edgeResolventInt_eq_sum_arctan {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    edgeResolventInt A E₁ E₂ η =
      ∑ k : Fin (Fintype.card (Fin N)), (1 / Real.pi) *
        (Real.arctan ((E₂ - hA.eigenvalues₀ k) / η) -
          Real.arctan ((E₁ - hA.eigenvalues₀ k) / η)) := by
  simpa only [edgeResolventInt, one_div] using
    smoothedCount_eq_sum_arctan_eigenvalues₀ hA E₁ E₂ hη.ne'

/-- Nonnegativity of `edgeResolventInt A E₁ E₂ η` when `E₁ ≤ E₂` and `0 < η`. -/
theorem edgeResolventInt_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E₁ E₂ η : ℝ} (hE : E₁ ≤ E₂) (hη : 0 < η) :
    0 ≤ edgeResolventInt A E₁ E₂ η :=
  smoothedCount_nonneg hA hE hη

/-- Explicit `C^5` monotone cutoff equal to `1` on `(-∞, 1/3]` and `0` on `[2/3, ∞)`, constructed
via a degree-11 Hermite spline on `[1/3, 2/3]`. -/
def twEdgeCut₁ (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then 1
  else if x < 2 / 3 then
    let u := 3 * x - 1
    1 - 462 * u ^ 6 + 1980 * u ^ 7 - 3465 * u ^ 8 + 3080 * u ^ 9 - 1386 * u ^ 10 + 252 * u ^ 11
  else 0

/-- Definitional expansion of `twEdgeCut₁`. -/
theorem twEdgeCut_def₁ (x : ℝ) : twEdgeCut₁ x =
    if x ≤ 1 / 3 then 1
    else if x < 2 / 3 then
      let u := 3 * x - 1
      1 - 462 * u ^ 6 + 1980 * u ^ 7 - 3465 * u ^ 8 + 3080 * u ^ 9 - 1386 * u ^ 10 + 252 * u ^ 11
    else 0 := (rfl)

section CutoffSpline

private def edgeSpline (u : ℝ) : ℝ :=
  1 - 462 * u ^ 6 + 1980 * u ^ 7 - 3465 * u ^ 8 + 3080 * u ^ 9 - 1386 * u ^ 10 + 252 * u ^ 11

private def edgeSplineD : ℕ → ℝ → ℝ
  | 0, u => edgeSpline u
  | 1, u => -2772 * u ^ 5 * (1 - u) ^ 5
  | 2, u => -13860 * u ^ 4 * (1 - u) ^ 4 * (1 - 2 * u)
  | 3, u => -55440 * u ^ 3 * (1 - u) ^ 3 * (1 - 9 / 2 * u + 9 / 2 * u ^ 2)
  | 4, u => -166320 * u ^ 2 * (1 - u) ^ 2 * (1 - 8 * u + 18 * u ^ 2 - 12 * u ^ 3)
  | 5, u => -332640 * u * (1 - u) * (1 - 14 * u + 56 * u ^ 2 - 84 * u ^ 3 + 42 * u ^ 4)
  | _ + 6, _ => 0

private lemma edgeSplineD_zero_val :
    edgeSplineD 0 0 = 1 ∧ edgeSplineD 0 1 = 0 ∧
    (∀ k, 1 ≤ k → k ≤ 5 → edgeSplineD k 0 = 0 ∧ edgeSplineD k 1 = 0) := by
  refine ⟨by simp [edgeSplineD, edgeSpline], by norm_num [edgeSplineD, edgeSpline], ?_⟩
  intro k hk1 hk5
  interval_cases k <;> norm_num [edgeSplineD]

private lemma hasDerivAt_edgeSplineD {k : ℕ} (hk : k < 5) (u : ℝ) :
    HasDerivAt (edgeSplineD k) (edgeSplineD (k + 1) u) u := by
  interval_cases k
  · dsimp only [edgeSplineD, edgeSpline]
    have h := ((((((hasDerivAt_const u (1 : ℝ)).sub
        ((hasDerivAt_pow 6 u).const_mul 462)).add
        ((hasDerivAt_pow 7 u).const_mul 1980)).sub
        ((hasDerivAt_pow 8 u).const_mul 3465)).add
        ((hasDerivAt_pow 9 u).const_mul 3080)).sub
        ((hasDerivAt_pow 10 u).const_mul 1386)).add
        ((hasDerivAt_pow 11 u).const_mul 252)
    exact h.congr_deriv (by ring)
  · dsimp only [edgeSplineD]
    have h1 : HasDerivAt (fun x : ℝ ↦ -2772 * x ^ 5) (-2772 * (5 * u ^ 4)) u :=
      (hasDerivAt_pow 5 u).const_mul _
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 5) (5 * (1 - u) ^ 4 * (-1)) u :=
      ((hasDerivAt_pow 5 (1 - u)).comp u ((hasDerivAt_id u).const_sub (1 : ℝ))).congr_deriv
        (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  · dsimp only [edgeSplineD]
    have h1 : HasDerivAt (fun x : ℝ ↦ -13860 * x ^ 4) (-13860 * (4 * u ^ 3)) u :=
      (hasDerivAt_pow 4 u).const_mul _
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 4) (4 * (1 - u) ^ 3 * (-1)) u :=
      ((hasDerivAt_pow 4 (1 - u)).comp u ((hasDerivAt_id u).const_sub (1 : ℝ))).congr_deriv
        (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) u :=
      (((hasDerivAt_id u).const_mul 2).const_sub (1 : ℝ)).congr_deriv (by ring)
    have h12 : HasDerivAt (fun x : ℝ ↦ -13860 * x ^ 4 * (1 - x) ^ 4)
        ((-13860 * (4 * u ^ 3)) * (1 - u) ^ 4 + (-13860 * u ^ 4) * (4 * (1 - u) ^ 3 * (-1))) u :=
      h1.mul h2
    exact (h12.mul h3).congr_deriv (by ring)
  · dsimp only [edgeSplineD]
    have h1 : HasDerivAt (fun x : ℝ ↦ -55440 * x ^ 3) (-55440 * (3 * u ^ 2)) u :=
      (hasDerivAt_pow 3 u).const_mul _
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 3) (3 * (1 - u) ^ 2 * (-1)) u :=
      ((hasDerivAt_pow 3 (1 - u)).comp u ((hasDerivAt_id u).const_sub (1 : ℝ))).congr_deriv
        (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 - 9 / 2 * x + 9 / 2 * x ^ 2)
        (-9 / 2 + 9 * u) u := by
      have := (((hasDerivAt_id u).const_mul (9 / 2)).const_sub (1 : ℝ)).add
        ((hasDerivAt_pow 2 u).const_mul (9 / 2))
      exact this.congr_deriv (by ring)
    have h12 : HasDerivAt (fun x : ℝ ↦ -55440 * x ^ 3 * (1 - x) ^ 3)
        ((-55440 * (3 * u ^ 2)) * (1 - u) ^ 3 + (-55440 * u ^ 3) * (3 * (1 - u) ^ 2 * (-1))) u :=
      h1.mul h2
    exact (h12.mul h3).congr_deriv (by ring)
  · dsimp only [edgeSplineD]
    have h1 : HasDerivAt (fun x : ℝ ↦ -166320 * x ^ 2) (-166320 * (2 * u)) u :=
      (hasDerivAt_pow 2 u).const_mul (-166320 : ℝ) |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - u) * (-1)) u :=
      ((hasDerivAt_pow 2 (1 - u)).comp u ((hasDerivAt_id u).const_sub (1 : ℝ))).congr_deriv
        (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 - 8 * x + 18 * x ^ 2 - 12 * x ^ 3)
        (-8 + 36 * u - 36 * u ^ 2) u := by
      have := ((((hasDerivAt_id u).const_mul 8).const_sub (1 : ℝ)).add
        ((hasDerivAt_pow 2 u).const_mul 18)).sub ((hasDerivAt_pow 3 u).const_mul 12)
      exact this.congr_deriv (by ring)
    have h12 : HasDerivAt (fun x : ℝ ↦ -166320 * x ^ 2 * (1 - x) ^ 2)
        ((-166320 * (2 * u)) * (1 - u) ^ 2 + (-166320 * u ^ 2) * (2 * (1 - u) * (-1))) u :=
      h1.mul h2
    exact (h12.mul h3).congr_deriv (by ring)

private lemma continuous_edgeSplineD : ∀ k : ℕ, Continuous (edgeSplineD k)
  | 0 => by unfold edgeSplineD edgeSpline; fun_prop
  | 1 => by unfold edgeSplineD; fun_prop
  | 2 => by unfold edgeSplineD; fun_prop
  | 3 => by unfold edgeSplineD; fun_prop
  | 4 => by unfold edgeSplineD; fun_prop
  | 5 => by unfold edgeSplineD; fun_prop
  | _ + 6 => by unfold edgeSplineD; exact continuous_const

private def edgeCutoffD (k : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then (if k = 0 then 1 else 0)
  else if x < 2 / 3 then (3 : ℝ) ^ k * edgeSplineD k (3 * x - 1)
  else 0

private lemma edgeCutoff_eq_edgeCutoffD : twEdgeCut₁ = edgeCutoffD 0 := by
  funext x
  by_cases h1 : x ≤ 1 / 3
  · rw [twEdgeCut_def₁, edgeCutoffD, ite_eq_left h1, ite_eq_left h1, ite_eq_left rfl]
  · by_cases h2 : x < 2 / 3
    · rw [twEdgeCut_def₁, edgeCutoffD, ite_eq_right h1, ite_eq_right h1, ite_eq_left h2,
        ite_eq_left h2, pow_zero, one_mul]; rfl
    · rw [twEdgeCut_def₁, edgeCutoffD, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2,
        ite_eq_right h2]

private lemma edgeCutoffD_eq_left {k : ℕ} {x : ℝ} (hx : x ≤ 1 / 3) :
    edgeCutoffD k x = if k = 0 then 1 else 0 := by
  rw [edgeCutoffD, ite_eq_left hx]

private lemma edgeCutoffD_eq_mid {k : ℕ} (hk : k ≤ 5) {x : ℝ}
    (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    edgeCutoffD k x = (3 : ℝ) ^ k * edgeSplineD k (3 * x - 1) := by
  rcases eq_or_lt_of_le hx1 with rfl | hgt1
  · rw [edgeCutoffD, ite_eq_left le_rfl]
    rw [show 3 * ((1 : ℝ) / 3) - 1 = 0 by ring]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [edgeSplineD_zero_val.1]
    · simp [hpos.ne', (edgeSplineD_zero_val.2.2 k hpos hk).1]
  · rcases eq_or_lt_of_le hx2 with rfl | hlt2
    · rw [edgeCutoffD, ite_eq_right (by norm_num : ¬ ((2 : ℝ) / 3 ≤ 1 / 3)),
        ite_eq_right (lt_irrefl _)]
      rw [show 3 * ((2 : ℝ) / 3) - 1 = 1 by ring]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [edgeSplineD_zero_val.2.1]
      · simp [(edgeSplineD_zero_val.2.2 k hpos hk).2]
    · rw [edgeCutoffD, ite_eq_right (not_le.mpr hgt1), ite_eq_left hlt2]

private lemma edgeCutoffD_eq_right {k : ℕ} {x : ℝ} (hx : 2 / 3 ≤ x) :
    edgeCutoffD k x = 0 := by
  rw [edgeCutoffD, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hx)]

private lemma hasDerivAt_edgeCutoffD {k : ℕ} (hk : k < 5) (x : ℝ) :
    HasDerivAt (edgeCutoffD k) (edgeCutoffD (k + 1) x) x := by
  have hk5 : k ≤ 5 := hk.le
  have hmid_all (y : ℝ) : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) ^ k * edgeSplineD k (3 * t - 1))
      ((3 : ℝ) ^ (k + 1) * edgeSplineD (k + 1) (3 * y - 1)) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 3 * t - 1) 3 y := by
      simpa using ((hasDerivAt_id y).const_mul 3).sub_const 1
    exact (((hasDerivAt_edgeSplineD hk (3 * y - 1)).comp y hlin).const_mul
      ((3 : ℝ) ^ k)).congr_deriv (by rw [pow_succ]; ring)
  rcases lt_trichotomy x (1 / 3) with hlt1 | rfl | hgt1
  · have hev : edgeCutoffD k =ᶠ[𝓝 x] fun _ ↦ if k = 0 then (1 : ℝ) else 0 := by
      filter_upwards [Iic_mem_nhds hlt1] with t ht; exact edgeCutoffD_eq_left ht
    rw [edgeCutoffD_eq_left hlt1.le, ite_eq_right (Nat.succ_ne_zero k)]
    exact (hasDerivAt_const x _).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt (edgeCutoffD k) 0 (Iic (1 / 3 : ℝ)) (1 / 3) :=
      (hasDerivAt_const (1 / 3 : ℝ) _).hasDerivWithinAt.congr
        (fun t ht ↦ edgeCutoffD_eq_left ht) (edgeCutoffD_eq_left le_rfl)
    have hright : HasDerivWithinAt (edgeCutoffD k) 0 (Ici (1 / 3 : ℝ)) (1 / 3) := by
      have hIcc : HasDerivWithinAt (edgeCutoffD k) 0 (Icc (1 / 3 : ℝ) (2 / 3)) (1 / 3) := by
        have hval : (3 : ℝ) ^ (k + 1) * edgeSplineD (k + 1) (3 * (1 / 3 : ℝ) - 1) = 0 := by
          rw [show 3 * ((1 : ℝ) / 3) - 1 = 0 by ring,
            (edgeSplineD_zero_val.2.2 (k + 1) (Nat.succ_pos k) (by omega)).1, mul_zero]
        refine (hval ▸ (hmid_all (1 / 3)).hasDerivWithinAt).congr
          (fun t ht ↦ edgeCutoffD_eq_mid hk5 ht.1 ht.2)
          (edgeCutoffD_eq_mid hk5 le_rfl (by norm_num))
      exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num : (1 / 3 : ℝ) < 2 / 3))
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    rwa [edgeCutoffD_eq_left le_rfl, ite_eq_right (Nat.succ_ne_zero k)]
  · rcases lt_trichotomy x (2 / 3) with hlt2 | rfl | hgt2
    · have hev : edgeCutoffD k =ᶠ[𝓝 x] fun t ↦ (3 : ℝ) ^ k * edgeSplineD k (3 * t - 1) := by
        filter_upwards [Icc_mem_nhds hgt1 hlt2] with t ht; exact edgeCutoffD_eq_mid hk5 ht.1 ht.2
      rw [edgeCutoffD_eq_mid (by omega) hgt1.le hlt2.le]
      exact (hmid_all x).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt (edgeCutoffD k) 0 (Iic (2 / 3 : ℝ)) (2 / 3) := by
        have hIcc : HasDerivWithinAt (edgeCutoffD k) 0 (Icc (1 / 3 : ℝ) (2 / 3)) (2 / 3) := by
          have hval : (3 : ℝ) ^ (k + 1) * edgeSplineD (k + 1) (3 * (2 / 3 : ℝ) - 1) = 0 := by
            rw [show 3 * ((2 : ℝ) / 3) - 1 = 1 by ring,
              (edgeSplineD_zero_val.2.2 (k + 1) (Nat.succ_pos k) (by omega)).2, mul_zero]
          refine (hval ▸ (hmid_all (2 / 3)).hasDerivWithinAt).congr
            (fun t ht ↦ edgeCutoffD_eq_mid hk5 ht.1 ht.2)
            (edgeCutoffD_eq_mid hk5 (by norm_num) le_rfl)
        exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num : (1 / 3 : ℝ) < 2 / 3))
      have hright : HasDerivWithinAt (edgeCutoffD k) 0 (Ici (2 / 3 : ℝ)) (2 / 3) :=
        (hasDerivAt_const (2 / 3 : ℝ) 0).hasDerivWithinAt.congr
          (fun t ht ↦ edgeCutoffD_eq_right ht) (edgeCutoffD_eq_right le_rfl)
      have hunion := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      rwa [edgeCutoffD_eq_right le_rfl]
    · have hev : edgeCutoffD k =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ici_mem_nhds hgt2] with t ht; exact edgeCutoffD_eq_right ht
      rw [edgeCutoffD_eq_right hgt2.le]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq hev

private lemma continuous_edgeCutoffD {k : ℕ} (hk : k ≤ 5) : Continuous (edgeCutoffD k) := by
  by_cases hlt : k < 5
  · exact continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_edgeCutoffD hlt x).continuousAt
  · have hk5 : k = 5 := by omega
    subst hk5
    rw [continuous_iff_continuousAt]; intro x
    have hcont_mid : Continuous fun t : ℝ ↦ (3 : ℝ) ^ 5 * edgeSplineD 5 (3 * t - 1) :=
      continuous_const.mul ((continuous_edgeSplineD 5).comp (by fun_prop))
    rcases lt_trichotomy x (1 / 3) with hlt1 | rfl | hgt1
    · exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iic (1 / 3), Iic_mem_nhds hlt1, fun t ht ↦ (edgeCutoffD_eq_left ht).symm⟩)
    · have hl : ContinuousWithinAt (edgeCutoffD 5) (Iic (1 / 3 : ℝ)) (1 / 3) :=
        continuousWithinAt_const.congr (fun t ht ↦ edgeCutoffD_eq_left ht)
          (edgeCutoffD_eq_left le_rfl)
      have hr : ContinuousWithinAt (edgeCutoffD 5) (Ici (1 / 3 : ℝ)) (1 / 3) := by
        have hIcc : ContinuousWithinAt (edgeCutoffD 5) (Icc (1 / 3 : ℝ) (2 / 3)) (1 / 3) :=
          hcont_mid.continuousWithinAt.congr (fun t ht ↦ edgeCutoffD_eq_mid le_rfl ht.1 ht.2)
            (edgeCutoffD_eq_mid le_rfl le_rfl (by norm_num))
        exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num : (1 / 3 : ℝ) < 2 / 3))
      have hu := hl.union hr; rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
    · rcases lt_trichotomy x (2 / 3) with hlt2 | rfl | hgt2
      · exact hcont_mid.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Icc (1 / 3) (2 / 3), Icc_mem_nhds hgt1 hlt2,
            fun t ht ↦ (edgeCutoffD_eq_mid le_rfl ht.1 ht.2).symm⟩)
      · have hl : ContinuousWithinAt (edgeCutoffD 5) (Iic (2 / 3 : ℝ)) (2 / 3) := by
          have hIcc : ContinuousWithinAt (edgeCutoffD 5) (Icc (1 / 3 : ℝ) (2 / 3)) (2 / 3) :=
            hcont_mid.continuousWithinAt.congr (fun t ht ↦ edgeCutoffD_eq_mid le_rfl ht.1 ht.2)
              (edgeCutoffD_eq_mid le_rfl (by norm_num) le_rfl)
          exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num : (1 / 3 : ℝ) < 2 / 3))
        have hr : ContinuousWithinAt (edgeCutoffD 5) (Ici (2 / 3 : ℝ)) (2 / 3) :=
          continuousWithinAt_const.congr (fun t ht ↦ edgeCutoffD_eq_right ht)
            (edgeCutoffD_eq_right le_rfl)
        have hu := hl.union hr; rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
      · exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ici (2 / 3), Ici_mem_nhds hgt2, fun t ht ↦ (edgeCutoffD_eq_right ht).symm⟩)

private lemma iteratedDeriv_edgeCutoffD : ∀ {k : ℕ}, k ≤ 5 →
    iteratedDeriv k (edgeCutoffD 0) = edgeCutoffD k
  | 0, _ => by simp
  | k + 1, hk => by
    rw [iteratedDeriv_succ, iteratedDeriv_edgeCutoffD (by omega)]
    funext x; exact (hasDerivAt_edgeCutoffD (by omega) x).deriv

end CutoffSpline

private lemma edgeCutoff_of_le {x : ℝ} (hx : x ≤ 1 / 3) : twEdgeCut₁ x = 1 := by
  rw [edgeCutoff_eq_edgeCutoffD, edgeCutoffD_eq_left hx]; rfl

/-- `twEdgeCut₁ x = 0` for all `x ≥ 2 / 3`. -/
@[simp] theorem edgeCutoff_of_ge {x : ℝ} (hx : 2 / 3 ≤ x) : twEdgeCut₁ x = 0 := by
  rw [edgeCutoff_eq_edgeCutoffD, edgeCutoffD_eq_right hx]

/-- `twEdgeCut₁ 0 = 1`. -/
@[simp] theorem twEdgeCut_zero₁ : twEdgeCut₁ 0 = 1 := edgeCutoff_of_le (by norm_num)

/-- `twEdgeCut₁ 1 = 0`. -/
@[simp] theorem twEdgeCut_one₁ : twEdgeCut₁ 1 = 0 := edgeCutoff_of_ge (by norm_num)

/-- `twEdgeCut₁` is antitone on `ℝ`. -/
theorem tw_anti_edgeCut₁ : Antitone twEdgeCut₁ := by
  rw [edgeCutoff_eq_edgeCutoffD]
  refine antitone_of_deriv_nonpos
    (fun x ↦ (hasDerivAt_edgeCutoffD (k := 0) (by omega) x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_edgeCutoffD (k := 0) (by omega) x).deriv]
  by_cases h1 : x ≤ 1 / 3
  · rw [edgeCutoffD_eq_left h1]; norm_num
  · by_cases h2 : x ≤ 2 / 3
    · rw [edgeCutoffD_eq_mid (by omega) (le_of_not_ge h1) h2]
      dsimp only [edgeSplineD]
      have hu0 : 0 ≤ 3 * x - 1 := by linarith
      have hu1 : 0 ≤ 1 - (3 * x - 1) := by linarith
      have hprod : 0 ≤ (3 * x - 1) ^ 5 * (1 - (3 * x - 1)) ^ 5 := by positivity
      rw [pow_one]; nlinarith
    · rw [edgeCutoffD_eq_right (le_of_not_ge h2)]

/-- `0 ≤ twEdgeCut₁ x ≤ 1` for all `x : ℝ`. -/
theorem edgeCutoff_bounds (x : ℝ) : 0 ≤ twEdgeCut₁ x ∧ twEdgeCut₁ x ≤ 1 := by
  constructor
  · by_cases h : x ≤ 2 / 3
    · exact (edgeCutoff_of_ge le_rfl).symm.le.trans (tw_anti_edgeCut₁ h)
    · rw [edgeCutoff_of_ge (le_of_not_ge h)]
  · by_cases h : 1 / 3 ≤ x
    · exact (tw_anti_edgeCut₁ h).trans (edgeCutoff_of_le le_rfl).le
    · rw [edgeCutoff_of_le (le_of_not_ge h)]

/-- `twEdgeCut₁` is `C^5` on `ℝ`. -/
theorem tw_cd_edgeCut₁ : ContDiff ℝ 5 twEdgeCut₁ := by
  have hrec : ∀ m : ℕ, m ≤ 5 → ContDiff ℝ (5 - m : ℕ) (edgeCutoffD m) := by
    intro m hm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    induction d generalizing m with
    | zero =>
      have hm5 : m = 5 := by omega
      subst hm5; simpa [contDiff_zero] using continuous_edgeCutoffD le_rfl
    | succ d ih =>
      have hsub : 5 - m = (5 - (m + 1)) + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_edgeCutoffD (by omega) x).differentiableAt, ?_, ?_⟩
      · simp
      · have hder : deriv (edgeCutoffD m) = edgeCutoffD (m + 1) :=
          funext fun x ↦ (hasDerivAt_edgeCutoffD (by omega) x).deriv
        rw [hder]; exact ih (m + 1) (by omega) (by omega)
  rw [edgeCutoff_eq_edgeCutoffD]
  exact hrec 0 (Nat.zero_le 5)

/-- Uniform bound on `|iteratedDeriv k twEdgeCut₁ x|` for all `k ≤ 5` and all `x : ℝ`. -/
theorem tw_ex_bd_iterDeriv_edgeCut₁ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k twEdgeCut₁ x| ≤ C := by
  have hbd_each (k : ℕ) (hk : k ≤ 5) : ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ x : ℝ, |edgeCutoffD k x| ≤ Ck := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 3 : ℝ)) (b := 2 / 3)).exists_bound_of_continuousOn
      (continuous_edgeCutoffD hk).continuousOn
    refine ⟨max 1 M, le_trans zero_le_one (le_max_left _ _), fun x ↦ ?_⟩
    by_cases h1 : x ≤ 1 / 3
    · rw [edgeCutoffD_eq_left h1]; split_ifs <;> simp
    · by_cases h2 : x ≤ 2 / 3
      · have hmx : |edgeCutoffD k x| ≤ M := by
          simpa [Real.norm_eq_abs] using hM x ⟨le_of_not_ge h1, h2⟩
        exact hmx.trans (le_max_right _ _)
      · rw [edgeCutoffD_eq_right (le_of_not_ge h2), abs_zero]
        exact le_trans zero_le_one (le_max_left _ _)
  choose Ck hCk_nn hCk using fun k : Fin 6 ↦ hbd_each k.val (Nat.lt_succ_iff.mp k.isLt)
  let C : ℝ := ∑ k : Fin 6, Ck k
  refine ⟨C, Finset.sum_nonneg fun k _ ↦ hCk_nn k, fun k hk x ↦ ?_⟩
  rw [edgeCutoff_eq_edgeCutoffD, congr_fun (iteratedDeriv_edgeCutoffD hk) x]
  exact (hCk ⟨k, Nat.lt_succ_of_le hk⟩ x).trans
    (Finset.single_le_sum (f := Ck) (fun i _ ↦ hCk_nn i)
      (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin 6)))

/-- **Poisson sandwich lower bound**: for Hermitian `A` and `4 η ≤ l₁`,
if `λ_max(A) ≤ E₂ - l₁`, then `twEdgeCut₁ (edgeResolventInt A E₁ E₂ η) ≤ 1_{λ_max ≤ E₁ + l₁}`. -/
theorem edgeCutoff_edgeResolventInt_le_of_eig_le {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ E₂ η l₁ : ℝ}
    (hη : 0 < η) (h4η : 4 * η ≤ l₁)
    (hmax : hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₂ - l₁) :
    twEdgeCut₁ (edgeResolventInt A E₁ E₂ η) ≤
      if hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ + l₁ then 1 else 0 :=
  cutoff_smoothedCount_le_of_eig_le (fun hx ↦ edgeCutoff_of_ge hx)
    (fun x ↦ (edgeCutoff_bounds x).2) hN hA hη h4η hmax

/-- Unconditional Poisson sandwich lower bound:
`twEdgeCut₁ (edgeResolventInt A E₁ E₂ η) ≤ 1_{λ_max ≤ E₁ + l₁} + 1_{E₂ - l₁ < λ_max}`. -/
theorem edgeCutoff_edgeResolventInt_le_indicator_add {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ E₂ η l₁ : ℝ}
    (hη : 0 < η) (h4η : 4 * η ≤ l₁) :
    twEdgeCut₁ (edgeResolventInt A E₁ E₂ η) ≤
      (if hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ + l₁ then (1 : ℝ) else 0) +
      (if E₂ - l₁ < hA.eigenvalues₀ ⟨0, by simp [hN]⟩ then 1 else 0) := by
  by_cases hmax : hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₂ - l₁
  · rw [ite_eq_right (not_lt.mpr hmax), add_zero]
    exact edgeCutoff_edgeResolventInt_le_of_eig_le hN hA hη h4η hmax
  · have hgt : E₂ - l₁ < hA.eigenvalues₀ ⟨0, by simp [hN]⟩ := lt_of_not_ge hmax
    rw [ite_eq_left hgt]
    have hnn : (0 : ℝ) ≤ if hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ + l₁ then 1 else 0 := by
      split_ifs <;> norm_num
    linarith [(edgeCutoff_bounds (edgeResolventInt A E₁ E₂ η)).2]

/-- **Poisson sandwich upper bound**: if `λ_max(A) ≤ E₁ - l₁` and `E₁ ≤ E₂`, then
`edgeResolventInt A E₁ E₂ η ≤ (2 / π) ((E₂ - E₁) η / l₁) Im Tr (A - (E₁ + i l₁) I)⁻¹`. -/
theorem edgeResolventInt_le_of_eig_le {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ E₂ η l₁ : ℝ}
    (hη : 0 < η) (hl₁ : 0 < l₁) (hE : E₁ ≤ E₂)
    (hmax : hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ - l₁) :
    edgeResolventInt A E₁ E₂ η ≤
      (2 / Real.pi) * ((E₂ - E₁) * η / l₁) *
        (((A - (⟨E₁, l₁⟩ : ℂ) • 1)⁻¹).trace).im := by
  have hz : (⟨E₁, l₁⟩ : ℂ) = (E₁ : ℂ) + (l₁ : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [edgeResolventInt, smoothedCount_eq_sum_arctan_eigenvalues₀ hA E₁ E₂ hη.ne',
    hz, im_trace_inv_sub_eq_sum_eigenvalues₀ hA hl₁.ne', Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_le : hA.eigenvalues₀ k ≤ E₁ - l₁ :=
    (hA.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le k.val))).trans hmax
  have htail := poisson_tail_le_of_dist_ge hE hη hl₁ (E₀ := E₁)
    (by rw [abs_of_nonpos (by linarith)]; linarith) fun E hE' ↦ by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hE'.1])]; linarith [hE'.1]
  refine htail.trans_eq ?_
  field_simp [Real.pi_pos.ne', hl₁.ne']

/-- Cutoff consequence of the upper Poisson sandwich: if `λ_max(A) ≤ E₁ - l₁` and the resolvent
bound is `≤ 1 / 3`, then `twEdgeCut₁ (edgeResolventInt A E₁ E₂ η) = 1`. -/
theorem edgeCutoff_edgeResolventInt_eq_one_of_le {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ E₂ η l₁ : ℝ}
    (hη : 0 < η) (hl₁ : 0 < l₁) (hE : E₁ ≤ E₂)
    (hmax : hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ - l₁)
    (hle : (2 / Real.pi) * ((E₂ - E₁) * η / l₁) *
      (((A - (⟨E₁, l₁⟩ : ℂ) • 1)⁻¹).trace).im ≤ 1 / 3) :
    twEdgeCut₁ (edgeResolventInt A E₁ E₂ η) = 1 :=
  edgeCutoff_of_le ((edgeResolventInt_le_of_eig_le hN hA hη hl₁ hE hmax).trans hle)

/-- **First derivative (FTC) identity** for `edgeResolventInt` along a Hermitian line
`u ↦ A + u • B`:
`d/dt edgeResolventInt (A + t • B) E₁ E₂ η = (-1 / π) Im Tr (B G(E₂) - B G(E₁))`. -/
theorem hasDerivAt_edgeResolventInt {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ edgeResolventInt (A + u • B) E₁ E₂ η)
      ((-1 / Real.pi) *
        (((B * (A + t • B - (⟨E₂, η⟩ : ℂ) • 1)⁻¹) -
          (B * (A + t • B - (⟨E₁, η⟩ : ℂ) • 1)⁻¹)).trace).im) t := by
  have hd := hasDerivAt_smoothedCount_perturbed hA hB E₁ E₂ hη.ne' t
  refine hd.congr_deriv ?_
  have hz (E : ℝ) : (E : ℂ) + (η : ℂ) * Complex.I = (⟨E, η⟩ : ℂ) := by apply Complex.ext <;> simp
  rw [hz E₂, hz E₁, Matrix.perturbedResolvent_def, Matrix.perturbedResolvent_def,
    Matrix.trace_sub, Complex.sub_im]
  ring

/-- `t ↦ edgeResolventInt (A + t • B) E₁ E₂ η` is `C^∞` on `ℝ` for Hermitian `A, B` and `η > 0`. -/
theorem contDiff_edgeResolventInt {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ edgeResolventInt (A + t • B) E₁ E₂ η) :=
  contDiff_smoothedCount_perturbed hA hB E₁ E₂ hη.ne'

/-- **Exact `k`-th derivative formula (`k ≥ 1`)** for `edgeResolventInt (A + u • B) E₁ E₂ η`:
`iteratedDeriv k (fun u ↦ edgeResolventInt (A + u • B) E₁ E₂ η) t =
  ((-1)^k (k - 1)! / π) Im Tr ((B G(E₂))^k - (B G(E₁))^k)`. -/
theorem iteratedDeriv_edgeResolventInt {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ edgeResolventInt (A + u • B) E₁ E₂ η) t =
      ((-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) / Real.pi) *
        (((B * (A + t • B - (⟨E₂, η⟩ : ℂ) • 1)⁻¹) ^ k -
          (B * (A + t • B - (⟨E₁, η⟩ : ℂ) • 1)⁻¹) ^ k).trace).im := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hd := iteratedDeriv_smoothedCount_perturbed hA hB E₁ E₂ hη.ne' m t
  change iteratedDeriv (m + 1) (fun u : ℝ ↦ smoothedCount (A + u • B) E₁ E₂ η) t = _
  rw [hd]
  have hz (E : ℝ) : (E : ℂ) + (η : ℂ) * Complex.I = (⟨E, η⟩ : ℂ) := by apply Complex.ext <;> simp
  rw [hz E₂, hz E₁, Matrix.perturbedResolvent_def, Matrix.perturbedResolvent_def,
    Matrix.trace_sub, Complex.sub_im, Nat.succ_sub_one]

end ProbabilityTheory
