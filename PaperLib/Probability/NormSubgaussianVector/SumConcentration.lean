module

public import PaperLib.Probability.NormSubgaussianVector.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.Integration

/-!
# Dimension-Free Sum Concentration for Norm-Sub-Gaussian Random Vectors

This module develops the smooth exponential potential method and dimension-free concentration
inequalities for finite sums and empirical averages of mutually independent zero-mean
norm-sub-Gaussian random vectors in real Hilbert spaces:

1. **Smooth exponential potential and Taylor bound**: defines
   `ProbabilityTheory.normSubgaussianExpPot lam x = Real.exp (Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2))`
   and establishes its basic properties, its second-order Taylor inequality with integral
   remainder (`ProbabilityTheory.normSubgaussianExpPot_add_le`), and the single-step expectation
   bound `ProbabilityTheory.HasNormSubgaussian.integral_normSubgaussianExpPot_add_le` for
   `0 ≤ lam ≤ 1 / σ`.
2. **Independent-sum exponential moment bounds**: establishes the inductive potential bound
   `ProbabilityTheory.iIndepFun.integral_normSubgaussianExpPot_sum_le`, the small-tilt MGF bound
   `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sum_le_of_hasNormSubgaussian`
   (`0 ≤ lam ≤ 1 / σ`), and the unrestricted MGF bound
   `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sum_le_general` (`0 ≤ lam`).
3. **Hilbert and Euclidean concentration inequalities and Fubini pair bound**: establishes the
   dimension-free tail bound
   `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_of_hasNormSubgaussian`, empirical-average
   high-probability bounds
   `ProbabilityTheory.iIndepFun.measureReal_norm_avg_gt_le_of_hasNormSubgaussian` and
   `ProbabilityTheory.iIndepFun.measureReal_norm_avg_le_of_hasNormSubgaussian`, the
   finite-dimensional Euclidean corollary
   `ProbabilityTheory.iIndepFun.measureReal_norm_avg_le_euclidean_of_hasNormSubgaussian`, and the
   reusable product-measure slice bounds `ProbabilityTheory.IndepFun.measure_pair_mem_le` and
   `ProbabilityTheory.IndepFun.measureReal_pair_mem_le`.
4. **Positive and sharpness witnesses**: provides a positive `EuclideanSpace ℝ (Fin 2)` witness on
   a product of Rademacher laws (`ProbabilityTheory.exists_nontrivial_normSubgaussian_sum_witness`),
   together with sharpness counterexamples showing necessity of zero mean
   (`ProbabilityTheory.exists_nonzero_mean_violates_norm_avg_concentration`) and mutual
   independence (`ProbabilityTheory.exists_dependent_copies_violates_norm_avg_concentration`).

## Main declarations

- `ProbabilityTheory.normSubgaussianExpPot`, `ProbabilityTheory.normSubgaussianExpPot_def`,
  `ProbabilityTheory.normSubgaussianExpPot_zero`, `ProbabilityTheory.normSubgaussianExpPot_pos`,
  `ProbabilityTheory.exp_mul_norm_le_normSubgaussianExpPot`,
  `ProbabilityTheory.continuous_normSubgaussianExpPot`.
- `ProbabilityTheory.normSubgaussianExpPot_add_le`,
  `ProbabilityTheory.HasNormSubgaussian.integral_normSubgaussianExpPot_add_le`.
- `ProbabilityTheory.iIndepFun.integral_normSubgaussianExpPot_sum_le`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sum_le_of_hasNormSubgaussian`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sum_le_general`.
- `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_of_hasNormSubgaussian`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_avg_gt_le_of_hasNormSubgaussian`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_avg_le_of_hasNormSubgaussian`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_avg_le_euclidean_of_hasNormSubgaussian`.
- `ProbabilityTheory.IndepFun.measure_pair_mem_le`,
  `ProbabilityTheory.IndepFun.measureReal_pair_mem_le`.
- `ProbabilityTheory.exists_nontrivial_normSubgaussian_sum_witness`,
  `ProbabilityTheory.exists_nonzero_mean_violates_norm_avg_concentration`,
  `ProbabilityTheory.exists_dependent_copies_violates_norm_avg_concentration`.

## References

* Feng Zhu, Robert W. Heath Jr., Aritra Mitra, *High-Probability Convergence of SGD via Batched
  Updates*, arXiv:2609.12765 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### 1. Smooth exponential potential and Taylor bound -/

section PotentialBasic

variable {H : Type*} [NormedAddCommGroup H]

/-- Smooth exponential potential `Real.exp (Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2))` on a normed
additive commutative group. -/
noncomputable def normSubgaussianExpPot (lam : ℝ) (x : H) : ℝ :=
  Real.exp (Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2))

/-- Definitional equality unfolding `ProbabilityTheory.normSubgaussianExpPot`. -/
theorem normSubgaussianExpPot_def (lam : ℝ) (x : H) :
    normSubgaussianExpPot lam x = Real.exp (Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2)) :=
  rfl

/-- At the origin, `normSubgaussianExpPot lam 0 = Real.exp 1`. -/
@[simp, grind =]
theorem normSubgaussianExpPot_zero (lam : ℝ) :
    normSubgaussianExpPot lam (0 : H) = Real.exp 1 := by
  rw [normSubgaussianExpPot_def]
  simp

/-- `ProbabilityTheory.normSubgaussianExpPot` is strictly positive everywhere. -/
theorem normSubgaussianExpPot_pos (lam : ℝ) (x : H) : 0 < normSubgaussianExpPot lam x :=
  Real.exp_pos _

/-- For `0 ≤ lam`, `Real.exp (lam * ‖x‖)` is dominated by `normSubgaussianExpPot lam x`. -/
theorem exp_mul_norm_le_normSubgaussianExpPot {lam : ℝ} (hlam : 0 ≤ lam) (x : H) :
    Real.exp (lam * ‖x‖) ≤ normSubgaussianExpPot lam x := by
  rw [normSubgaussianExpPot_def, Real.exp_le_exp,
    ← Real.sqrt_sq (mul_nonneg hlam (norm_nonneg x)), mul_pow]
  exact Real.sqrt_le_sqrt (by linarith)

/-- `ProbabilityTheory.normSubgaussianExpPot lam` is continuous on `H`. -/
theorem continuous_normSubgaussianExpPot (lam : ℝ) :
    Continuous (normSubgaussianExpPot lam : H → ℝ) := by
  rw [show (normSubgaussianExpPot lam : H → ℝ) =
      fun x ↦ Real.exp (Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2)) from
    funext (normSubgaussianExpPot_def lam)]
  fun_prop

end PotentialBasic

section PotentialTaylor

private lemma sqrt_one_add_sq_add_le {a b : ℝ} (hb : 0 ≤ b) :
    Real.sqrt (1 + (a + b) ^ 2) ≤ Real.sqrt (1 + a ^ 2) + b := by
  refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
  · have h1 : -Real.sqrt (1 + a ^ 2) ≤ a := by
      have hsq : |a| ≤ Real.sqrt (1 + a ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith [neg_abs_le a]
    have h2 : a ≤ Real.sqrt (1 + a ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sqrt_nonneg (1 + a ^ 2)]
  · have ha_le : a ≤ Real.sqrt (1 + a ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have hsq : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith

private lemma one_le_sqrt_one_add_sq_mul_norm {H : Type*} [NormedAddCommGroup H]
    (lam : ℝ) (z : H) :
    1 ≤ Real.sqrt (1 + lam ^ 2 * ‖z‖ ^ 2) :=
  Real.le_sqrt_of_sq_le (by linarith [mul_nonneg (sq_nonneg lam) (sq_nonneg ‖z‖)])

private noncomputable def potR {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (x y : H) (t : ℝ) : ℝ :=
  Real.sqrt (1 + lam ^ 2 * ‖x + t • y‖ ^ 2)

private noncomputable def potRDeriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (x y : H) (t : ℝ) : ℝ :=
  lam ^ 2 * ⟪x + t • y, y⟫_ℝ / potR lam x y t

private noncomputable def potRSecondDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (lam : ℝ) (x y : H) (t : ℝ) : ℝ :=
  (lam ^ 2 * ‖y‖ ^ 2 * potR lam x y t ^ 2 - lam ^ 4 * ⟪x + t • y, y⟫_ℝ ^ 2) /
    potR lam x y t ^ 3

private noncomputable def potG {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (x y : H) (t : ℝ) : ℝ :=
  normSubgaussianExpPot lam (x + t • y)

private noncomputable def potGDeriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (x y : H) (t : ℝ) : ℝ :=
  potG lam x y t * potRDeriv lam x y t

private noncomputable def potGSecondDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (lam : ℝ) (x y : H) (t : ℝ) : ℝ :=
  potG lam x y t * (potRDeriv lam x y t ^ 2 + potRSecondDeriv lam x y t)

private lemma potR_ge_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (x y : H) (t : ℝ) : 1 ≤ potR lam x y t :=
  one_le_sqrt_one_add_sq_mul_norm lam (x + t • y)

private lemma continuous_potR {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (x y : H) : Continuous (potR lam x y) := by
  unfold potR
  fun_prop

private lemma continuous_potGSecondDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (lam : ℝ) (x y : H) :
    Continuous (potGSecondDeriv lam x y) := by
  have hr_cont : Continuous (potR lam x y) := continuous_potR lam x y
  have hr_ne : ∀ t : ℝ, potR lam x y t ≠ 0 :=
    fun t ↦ (zero_lt_one.trans_le (potR_ge_one lam x y t)).ne'
  have hγ_cont : Continuous (fun t : ℝ ↦ x + t • y) := by fun_prop
  have hinner_cont : Continuous (fun t : ℝ ↦ ⟪x + t • y, y⟫_ℝ) :=
    hγ_cont.inner continuous_const
  have hg_cont : Continuous (potG lam x y) :=
    (continuous_normSubgaussianExpPot lam).comp hγ_cont
  have hr'_cont : Continuous (potRDeriv lam x y) :=
    (continuous_const.mul hinner_cont).div hr_cont hr_ne
  have hr''_cont : Continuous (potRSecondDeriv lam x y) :=
    ((continuous_const.mul (hr_cont.pow 2)).sub (continuous_const.mul (hinner_cont.pow 2))).div
      (hr_cont.pow 3) (fun t ↦ pow_ne_zero 3 (hr_ne t))
  exact hg_cont.mul ((hr'_cont.pow 2).add hr''_cont)

private lemma hasDerivAt_pot_taylor_rem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (x y : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ potG lam x y s + (1 - s) * potGDeriv lam x y s)
      ((1 - t) * potGSecondDeriv lam x y t) t := by
  let γ : ℝ → H := fun s ↦ x + s • y
  have hγ : HasDerivAt γ y t :=
    (((hasDerivAt_id t).smul_const y).const_add x).congr_deriv (one_smul ℝ y)
  have hnorm_sq : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * ⟪γ t, y⟫_ℝ) t := by
    have h := hγ.inner ℝ hγ
    simp_rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_deriv ?_
    rw [real_inner_comm, two_mul]
  have hq : HasDerivAt (fun s ↦ 1 + lam ^ 2 * ‖γ s‖ ^ 2) (2 * lam ^ 2 * ⟪γ t, y⟫_ℝ) t := by
    refine ((hnorm_sq.const_mul (lam ^ 2)).const_add 1).congr_deriv ?_
    ring
  have hq_ne : 1 + lam ^ 2 * ‖γ t‖ ^ 2 ≠ 0 :=
    (by linarith [mul_nonneg (sq_nonneg lam) (sq_nonneg ‖γ t‖)] :
      0 < 1 + lam ^ 2 * ‖γ t‖ ^ 2).ne'
  have hr : HasDerivAt (potR lam x y) (potRDeriv lam x y t) t := by
    refine (hq.sqrt hq_ne).congr_deriv ?_
    simp only [potRDeriv, potR, γ]
    rw [show 2 * lam ^ 2 * ⟪x + t • y, y⟫_ℝ / (2 * Real.sqrt (1 + lam ^ 2 * ‖x + t • y‖ ^ 2)) =
      lam ^ 2 * ⟪x + t • y, y⟫_ℝ / Real.sqrt (1 + lam ^ 2 * ‖x + t • y‖ ^ 2) by
      rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]]
  have hinner : HasDerivAt (fun s ↦ ⟪γ s, y⟫_ℝ) (‖y‖ ^ 2) t := by
    have h := hγ.inner ℝ (hasDerivAt_const t y)
    simpa [inner_zero_right, real_inner_self_eq_norm_sq] using h
  have hr_ne : potR lam x y t ≠ 0 :=
    (zero_lt_one.trans_le (potR_ge_one lam x y t)).ne'
  have hr' : HasDerivAt (potRDeriv lam x y) (potRSecondDeriv lam x y t) t := by
    refine ((hinner.const_mul (lam ^ 2)).div hr hr_ne).congr_deriv ?_
    simp only [potRSecondDeriv, potRDeriv, γ]
    field_simp
  have hg : HasDerivAt (potG lam x y) (potGDeriv lam x y t) t := hr.exp
  have hg' : HasDerivAt (potGDeriv lam x y) (potGSecondDeriv lam x y t) t := by
    refine (hg.mul hr').congr_deriv ?_
    simp only [potGSecondDeriv, potGDeriv]
    ring
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  refine (hg.add (hlin.mul hg')).congr_deriv ?_
  ring

private lemma potGSecondDeriv_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam : ℝ} (hlam : 0 ≤ lam) (x y : H) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    potGSecondDeriv lam x y t ≤
      normSubgaussianExpPot lam x * lam ^ 2 * ‖y‖ ^ 2 * Real.exp (lam * ‖y‖) := by
  set r := potR lam x y t
  have hr_ge : 1 ≤ r := potR_ge_one lam x y t
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  have hr_sq : r ^ 2 = 1 + lam ^ 2 * ‖x + t • y‖ ^ 2 := by
    dsimp only [r, potR]
    exact Real.sq_sqrt (by positivity)
  have hcs : ⟪x + t • y, y⟫_ℝ ^ 2 ≤ ‖x + t • y‖ ^ 2 * ‖y‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm (x + t • y) y
    have h2 : |⟪x + t • y, y⟫_ℝ| ^ 2 ≤ (‖x + t • y‖ * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2
    exact h2
  have hinner_sq : lam ^ 2 * ⟪x + t • y, y⟫_ℝ ^ 2 ≤ (r ^ 2 - 1) * ‖y‖ ^ 2 := by
    calc lam ^ 2 * ⟪x + t • y, y⟫_ℝ ^ 2
        ≤ lam ^ 2 * (‖x + t • y‖ ^ 2 * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg lam)
      _ = (r ^ 2 - 1) * ‖y‖ ^ 2 := by rw [hr_sq]; ring
  have hpoly : ‖y‖ ^ 2 * r ^ 2 + (r - 1) * (lam ^ 2 * ⟪x + t • y, y⟫_ℝ ^ 2) ≤
      ‖y‖ ^ 2 * r ^ 3 := by
    have hstep1 : ‖y‖ ^ 2 * r ^ 2 + (r - 1) * (lam ^ 2 * ⟪x + t • y, y⟫_ℝ ^ 2) ≤
        ‖y‖ ^ 2 * r ^ 2 + (r - 1) * ((r ^ 2 - 1) * ‖y‖ ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hinner_sq (sub_nonneg.mpr hr_ge)) _
    have hid : ‖y‖ ^ 2 * r ^ 2 + (r - 1) * ((r ^ 2 - 1) * ‖y‖ ^ 2) =
        ‖y‖ ^ 2 * r ^ 3 - ‖y‖ ^ 2 * (r - 1) := by ring
    have hnonneg : 0 ≤ ‖y‖ ^ 2 * (r - 1) := mul_nonneg (sq_nonneg ‖y‖) (sub_nonneg.mpr hr_ge)
    linarith
  have hg_pos : 0 < potG lam x y t := normSubgaussianExpPot_pos _ _
  have hg''_eq : potGSecondDeriv lam x y t =
      (potG lam x y t * lam ^ 2 / r ^ 3) *
        (‖y‖ ^ 2 * r ^ 2 + (r - 1) * (lam ^ 2 * ⟪x + t • y, y⟫_ℝ ^ 2)) := by
    simp only [potGSecondDeriv, potRDeriv, potRSecondDeriv, r]
    field_simp
    ring
  have hg''_le_g : potGSecondDeriv lam x y t ≤ potG lam x y t * lam ^ 2 * ‖y‖ ^ 2 := by
    rw [hg''_eq]
    refine (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq ?_
    field_simp
  have hnorm_xy : ‖x + t • y‖ ≤ ‖x‖ + ‖y‖ := by
    calc ‖x + t • y‖ ≤ ‖x‖ + ‖t • y‖ := norm_add_le _ _
      _ = ‖x‖ + |t| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖x‖ + t * ‖y‖ := by rw [abs_of_nonneg ht.1]
      _ ≤ ‖x‖ + 1 * ‖y‖ := by gcongr; exact ht.2
      _ = ‖x‖ + ‖y‖ := by ring
  have hr_le : r ≤ Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2) + lam * ‖y‖ := by
    have hsq1 : 1 + lam ^ 2 * ‖x + t • y‖ ^ 2 ≤ 1 + (lam * ‖x‖ + lam * ‖y‖) ^ 2 := by
      have hmul : lam * ‖x + t • y‖ ≤ lam * ‖x‖ + lam * ‖y‖ := by
        calc lam * ‖x + t • y‖ ≤ lam * (‖x‖ + ‖y‖) := mul_le_mul_of_nonneg_left hnorm_xy hlam
          _ = lam * ‖x‖ + lam * ‖y‖ := by ring
      have hpow : (lam * ‖x + t • y‖) ^ 2 ≤ (lam * ‖x‖ + lam * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hlam (norm_nonneg _)) hmul 2
      rw [mul_pow] at hpow
      linarith
    calc r = Real.sqrt (1 + lam ^ 2 * ‖x + t • y‖ ^ 2) := rfl
      _ ≤ Real.sqrt (1 + (lam * ‖x‖ + lam * ‖y‖) ^ 2) := Real.sqrt_le_sqrt hsq1
      _ ≤ Real.sqrt (1 + (lam * ‖x‖) ^ 2) + lam * ‖y‖ :=
          sqrt_one_add_sq_add_le (mul_nonneg hlam (norm_nonneg y))
      _ = Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2) + lam * ‖y‖ := by rw [mul_pow]
  have hg_le : potG lam x y t ≤ normSubgaussianExpPot lam x * Real.exp (lam * ‖y‖) := by
    calc potG lam x y t = Real.exp r := by simp [potG, normSubgaussianExpPot_def, r, potR]
      _ ≤ Real.exp (Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2) + lam * ‖y‖) := Real.exp_le_exp.mpr hr_le
      _ = normSubgaussianExpPot lam x * Real.exp (lam * ‖y‖) := by
          rw [Real.exp_add, normSubgaussianExpPot_def]
  calc potGSecondDeriv lam x y t
      ≤ potG lam x y t * lam ^ 2 * ‖y‖ ^ 2 := hg''_le_g
    _ ≤ (normSubgaussianExpPot lam x * Real.exp (lam * ‖y‖)) * lam ^ 2 * ‖y‖ ^ 2 := by gcongr
    _ = normSubgaussianExpPot lam x * lam ^ 2 * ‖y‖ ^ 2 * Real.exp (lam * ‖y‖) := by ring

/-- Second-order Taylor inequality for `ProbabilityTheory.normSubgaussianExpPot`: for any
real inner product space `H`, `0 ≤ lam`, and `x, y : H`,
`normSubgaussianExpPot lam (x + y) ≤ normSubgaussianExpPot lam x * (1 + lam ^ 2 * ‖y‖ ^ 2 *`
`Real.exp (lam * ‖y‖)) + (normSubgaussianExpPot lam x * lam ^ 2 /`
`Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2)) * ⟪x, y⟫_ℝ`. -/
theorem normSubgaussianExpPot_add_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam : ℝ} (hlam : 0 ≤ lam) (x y : H) :
    normSubgaussianExpPot lam (x + y) ≤
      normSubgaussianExpPot lam x * (1 + lam ^ 2 * ‖y‖ ^ 2 * Real.exp (lam * ‖y‖)) +
        (normSubgaussianExpPot lam x * lam ^ 2 / Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2)) *
          ⟪x, y⟫_ℝ := by
  let C : ℝ := normSubgaussianExpPot lam x * lam ^ 2 * ‖y‖ ^ 2 * Real.exp (lam * ‖y‖)
  have hC_nn : 0 ≤ C := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (normSubgaussianExpPot_pos _ _).le (sq_nonneg _))
      (sq_nonneg _)) (Real.exp_pos _).le
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ potG lam x y s + (1 - s) * potGDeriv lam x y s)
        ((1 - t) * potGSecondDeriv lam x y t) t :=
    fun t _ ↦ hasDerivAt_pot_taylor_rem lam x y t
  have hcont_int : Continuous (fun t : ℝ ↦ (1 - t) * potGSecondDeriv lam x y t) :=
    (continuous_const.sub continuous_id).mul (continuous_potGSecondDeriv lam x y)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont_int.continuousOn.intervalIntegrable)
  have hmono : ∫ t in (0 : ℝ)..1, (1 - t) * potGSecondDeriv lam x y t ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * C := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_int.continuousOn.intervalIntegrable)
      (((continuous_const.sub continuous_id).mul continuous_const).continuousOn.intervalIntegrable)
      fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (potGSecondDeriv_le hlam x y ht) (sub_nonneg.mpr ht.2)
  have hlin : ∫ t in (0 : ℝ)..1, (1 - t) * C = C / 2 := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ -((1 - s) ^ 2 * C / 2)) (f' := fun s : ℝ ↦ (1 - s) * C)
      (a := 0) (b := 1) (fun s _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
        have h2 := ((h1.pow 2).mul_const C).div_const 2 |>.neg
        convert h2 using 1
        ring)
      (((continuous_const.sub continuous_id).mul continuous_const).continuousOn.intervalIntegrable)
    convert hsub using 1
    ring
  have hrem_le : potG lam x y 1 - (potG lam x y 0 + potGDeriv lam x y 0) ≤ C := by
    have h1 : potG lam x y 1 - (potG lam x y 0 + potGDeriv lam x y 0) =
        ∫ t in (0 : ℝ)..1, (1 - t) * potGSecondDeriv lam x y t := by
      simpa using hftc.symm
    linarith
  have hg1 : potG lam x y 1 = normSubgaussianExpPot lam (x + y) := by simp [potG]
  have hg0 : potG lam x y 0 = normSubgaussianExpPot lam x := by simp [potG]
  have hg'0 : potGDeriv lam x y 0 =
      (normSubgaussianExpPot lam x * lam ^ 2 / Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2)) *
        ⟪x, y⟫_ℝ := by
    simp only [potGDeriv, potG, potRDeriv, potR, zero_smul, add_zero]
    ring
  rw [hg1, hg0, hg'0] at hrem_le
  dsimp only [C] at hrem_le
  linarith

/-- Single-step expected potential bound for a zero-mean norm-sub-Gaussian random vector: if `X`
is `P`-a.e. strongly measurable with `∫ ω, X ω ∂P = 0` and `HasNormSubgaussian X σ P`, then for
every `x : H` and `0 ≤ lam ≤ 1 / σ`, `ω ↦ normSubgaussianExpPot lam (x + X ω)` is `P`-integrable
and has integral at most `normSubgaussianExpPot lam x * Real.exp (9 * lam ^ 2 * σ ^ 2)`. -/
theorem HasNormSubgaussian.integral_normSubgaussianExpPot_add_le
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → H} {σ : ℝ}
    (h : HasNormSubgaussian X σ P) (hXm : AEStronglyMeasurable X P)
    (hmean : ∫ ω, X ω ∂P = 0) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / σ) (x : H) :
    Integrable (fun ω ↦ normSubgaussianExpPot lam (x + X ω)) P ∧
      ∫ ω, normSubgaussianExpPot lam (x + X ω) ∂P ≤
        normSubgaussianExpPot lam x * Real.exp (9 * lam ^ 2 * σ ^ 2) := by
  let a : ℝ := normSubgaussianExpPot lam x
  let c : ℝ := normSubgaussianExpPot lam x * lam ^ 2 / Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2)
  let U : Ω → ℝ := fun ω ↦ a * (1 + lam ^ 2 * (‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖))) +
    c * ⟪x, X ω⟫_ℝ
  have hX_int : Integrable X P := h.integrable hXm
  have hinner_int : Integrable (fun ω ↦ ⟪x, X ω⟫_ℝ) P := (innerSL ℝ x).integrable_comp hX_int
  have hinner_eq : ∫ ω, ⟪x, X ω⟫_ℝ ∂P = 0 := by
    have hcomp := ContinuousLinearMap.integral_comp_comm (innerSL ℝ x) hX_int
    simpa [innerSL_apply_apply, hmean] using hcomp
  have hexp_sq_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖)) P :=
    h.integrable_norm_sq_mul_exp hlam1
  have hU_int : Integrable U P :=
    (((integrable_const (1 : ℝ)).add (hexp_sq_int.const_mul (lam ^ 2))).const_mul a).add
      (hinner_int.const_mul c)
  have hf_meas : AEStronglyMeasurable (fun ω ↦ normSubgaussianExpPot lam (x + X ω)) P :=
    ((continuous_normSubgaussianExpPot lam).comp
      (continuous_const.add continuous_id)).comp_aestronglyMeasurable hXm
  have hpt : ∀ ω, normSubgaussianExpPot lam (x + X ω) ≤ U ω := fun ω ↦ by
    simpa [U, a, c, mul_assoc] using normSubgaussianExpPot_add_le hlam0 x (X ω)
  have hf_int : Integrable (fun ω ↦ normSubgaussianExpPot lam (x + X ω)) P := by
    refine hU_int.mono' hf_meas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (normSubgaussianExpPot_pos _ _).le]
    exact hpt ω
  have hU_integral : ∫ ω, U ω ∂P =
      a * (1 + lam ^ 2 * ∫ ω, ‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖) ∂P) := by
    have h1 : Integrable (fun ω ↦ a * (1 + lam ^ 2 * (‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖)))) P :=
      ((integrable_const (1 : ℝ)).add (hexp_sq_int.const_mul (lam ^ 2))).const_mul a
    rw [integral_add h1 (hinner_int.const_mul c), integral_const_mul, integral_const_mul,
      hinner_eq, mul_zero, add_zero,
      integral_add (integrable_const 1) (hexp_sq_int.const_mul _),
      integral_const, smul_eq_mul, probReal_univ, mul_one, integral_const_mul]
  refine ⟨hf_int, ?_⟩
  calc ∫ ω, normSubgaussianExpPot lam (x + X ω) ∂P
      ≤ ∫ ω, U ω ∂P := integral_mono hf_int hU_int hpt
    _ = a * (1 + lam ^ 2 * ∫ ω, ‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖) ∂P) := hU_integral
    _ ≤ a * (1 + lam ^ 2 * (9 * σ ^ 2)) := by
        gcongr
        · exact (normSubgaussianExpPot_pos _ _).le
        · exact h.integral_norm_sq_mul_exp_le hlam1
    _ = a * (9 * lam ^ 2 * σ ^ 2 + 1) := by ring
    _ ≤ a * Real.exp (9 * lam ^ 2 * σ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (normSubgaussianExpPot_pos _ _).le

end PotentialTaylor

/-! ### 2. Independent-sum exponential moment bounds -/

section IndependentSums

private lemma indepFun_integral_normSubgaussianExpPot_add_le
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → H} {σ lam M : ℝ}
    (hUV : IndepFun U V P) (hU : AEStronglyMeasurable U P) (hV : AEStronglyMeasurable V P)
    (hV_mean : ∫ ω, V ω ∂P = 0) (hV_nsg : HasNormSubgaussian V σ P)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / σ)
    (hU_int : Integrable (fun ω ↦ normSubgaussianExpPot lam (U ω)) P)
    (hU_le : ∫ ω, normSubgaussianExpPot lam (U ω) ∂P ≤ M) :
    Integrable (fun ω ↦ normSubgaussianExpPot lam (U ω + V ω)) P ∧
      ∫ ω, normSubgaussianExpPot lam (U ω + V ω) ∂P ≤
        Real.exp (9 * lam ^ 2 * σ ^ 2) * M := by
  let g : H × H → ℝ := fun p ↦ normSubgaussianExpPot lam (p.1 + p.2)
  let ge : H × H → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (g p)
  have hg_cont : Continuous g := (continuous_normSubgaussianExpPot lam).comp continuous_add
  have hge_meas : Measurable ge := ENNReal.continuous_ofReal.measurable.comp hg_cont.measurable
  have hsum_meas : AEStronglyMeasurable (fun ω ↦ normSubgaussianExpPot lam (U ω + V ω)) P :=
    (continuous_normSubgaussianExpPot lam).comp_aestronglyMeasurable (hU.add hV)
  have hge_eq (ω : Ω) : ‖normSubgaussianExpPot lam (U ω + V ω)‖ₑ = ge (U ω, V ω) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (normSubgaussianExpPot_pos _ _).le]
  have hU_aem : AEMeasurable U P := hU.aemeasurable
  have hV_aem : AEMeasurable V P := hV.aemeasurable
  have hU_map_int : Integrable (fun u ↦ normSubgaussianExpPot lam u) (P.map U) :=
    (integrable_map_measure (continuous_normSubgaussianExpPot lam).aestronglyMeasurable
      hU_aem).mpr hU_int
  have h_inner (u : H) : ∫⁻ v, ge (u, v) ∂(P.map V) ≤
      ENNReal.ofReal (Real.exp (9 * lam ^ 2 * σ ^ 2)) *
        ENNReal.ofReal (normSubgaussianExpPot lam u) := by
    have hstep := hV_nsg.integral_normSubgaussianExpPot_add_le hV hV_mean hlam0 hlam1 u
    have hge_u_meas : Measurable (fun v : H ↦ ge (u, v)) :=
      hge_meas.comp (measurable_const.prodMk measurable_id)
    calc ∫⁻ v, ge (u, v) ∂(P.map V)
        = ∫⁻ ω, ENNReal.ofReal (normSubgaussianExpPot lam (u + V ω)) ∂P :=
          lintegral_map' hge_u_meas.aemeasurable hV_aem
      _ = ENNReal.ofReal (∫ ω, normSubgaussianExpPot lam (u + V ω) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hstep.1
            (ae_of_all _ fun _ ↦ (normSubgaussianExpPot_pos _ _).le)).symm
      _ ≤ ENNReal.ofReal (normSubgaussianExpPot lam u * Real.exp (9 * lam ^ 2 * σ ^ 2)) :=
          ENNReal.ofReal_le_ofReal hstep.2
      _ = ENNReal.ofReal (Real.exp (9 * lam ^ 2 * σ ^ 2)) *
            ENNReal.ofReal (normSubgaussianExpPot lam u) := by
          rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have h_lintegral_le :
      ∫⁻ ω, ‖normSubgaussianExpPot lam (U ω + V ω)‖ₑ ∂P ≤
        ENNReal.ofReal (Real.exp (9 * lam ^ 2 * σ ^ 2) * M) := by
    calc ∫⁻ ω, ‖normSubgaussianExpPot lam (U ω + V ω)‖ₑ ∂P
        = ∫⁻ ω, ge (U ω, V ω) ∂P := lintegral_congr hge_eq
      _ = ∫⁻ p, ge p ∂(P.map (fun ω ↦ (U ω, V ω))) :=
          (lintegral_map' hge_meas.aemeasurable (hU_aem.prodMk hV_aem)).symm
      _ = ∫⁻ p, ge p ∂((P.map U).prod (P.map V)) := by
          rw [hUV.map_prod_eq_prod_map_map hU_aem hV_aem]
      _ = ∫⁻ u, ∫⁻ v, ge (u, v) ∂(P.map V) ∂(P.map U) :=
          lintegral_prod _ hge_meas.aemeasurable
      _ ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (9 * lam ^ 2 * σ ^ 2)) *
            ENNReal.ofReal (normSubgaussianExpPot lam u) ∂(P.map U) :=
          lintegral_mono h_inner
      _ = ENNReal.ofReal (Real.exp (9 * lam ^ 2 * σ ^ 2)) *
            ∫⁻ u, ENNReal.ofReal (normSubgaussianExpPot lam u) ∂(P.map U) :=
          lintegral_const_mul _ ((ENNReal.continuous_ofReal.measurable.comp
            (continuous_normSubgaussianExpPot lam).measurable))
      _ = ENNReal.ofReal (Real.exp (9 * lam ^ 2 * σ ^ 2)) *
            ENNReal.ofReal (∫ u, normSubgaussianExpPot lam u ∂(P.map U)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hU_map_int
            (ae_of_all _ fun _ ↦ (normSubgaussianExpPot_pos _ _).le)]
      _ = ENNReal.ofReal (Real.exp (9 * lam ^ 2 * σ ^ 2)) *
            ENNReal.ofReal (∫ ω, normSubgaussianExpPot lam (U ω) ∂P) := by
          rw [integral_map hU_aem (continuous_normSubgaussianExpPot lam).aestronglyMeasurable]
      _ ≤ ENNReal.ofReal (Real.exp (9 * lam ^ 2 * σ ^ 2)) * ENNReal.ofReal M := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (9 * lam ^ 2 * σ ^ 2) * M) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hfin : HasFiniteIntegral (fun ω ↦ normSubgaussianExpPot lam (U ω + V ω)) P :=
    h_lintegral_le.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun ω ↦ normSubgaussianExpPot lam (U ω + V ω)) P := ⟨hsum_meas, hfin⟩
  have hM_nn : 0 ≤ M := (integral_nonneg fun _ ↦ (normSubgaussianExpPot_pos _ _).le).trans hU_le
  have hle_enn : ENNReal.ofReal (∫ ω, normSubgaussianExpPot lam (U ω + V ω) ∂P) ≤
      ENNReal.ofReal (Real.exp (9 * lam ^ 2 * σ ^ 2) * M) := by
    calc ENNReal.ofReal (∫ ω, normSubgaussianExpPot lam (U ω + V ω) ∂P)
        = ∫⁻ ω, ENNReal.ofReal (normSubgaussianExpPot lam (U ω + V ω)) ∂P :=
          ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun _ ↦ (normSubgaussianExpPot_pos _ _).le)
      _ = ∫⁻ ω, ‖normSubgaussianExpPot lam (U ω + V ω)‖ₑ ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (normSubgaussianExpPot_pos _ _).le]
      _ ≤ ENNReal.ofReal (Real.exp (9 * lam ^ 2 * σ ^ 2) * M) := h_lintegral_le
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le hM_nn)).mp hle_enn⟩

private lemma integral_normSubgaussianExpPot_sum_all_le
    {Ω κ H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {Y : κ → Ω → H} (t : Finset κ) {σ lam : ℝ}
    (h_indep : iIndepFun Y P) (h_meas : ∀ i, AEStronglyMeasurable (Y i) P)
    (h_mean : ∀ i, ∫ ω, Y i ω ∂P = 0) (h_nsg : ∀ i, HasNormSubgaussian (Y i) σ P)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / σ) :
    Integrable (fun ω ↦ normSubgaussianExpPot lam (∑ i ∈ t, Y i ω)) P ∧
      ∫ ω, normSubgaussianExpPot lam (∑ i ∈ t, Y i ω) ∂P ≤
        Real.exp (1 + 9 * (#t : ℝ) * lam ^ 2 * σ ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, normSubgaussianExpPot_zero, Finset.card_empty, Nat.cast_zero,
        mul_zero, zero_mul, add_zero]
      exact ⟨integrable_const _, by simp⟩
  | insert a u ha ih =>
      have hU_meas : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ u, Y i ω) P :=
        Finset.aestronglyMeasurable_fun_sum u fun i _ ↦ h_meas i
      have hUV : IndepFun (fun ω ↦ ∑ i ∈ u, Y i ω) (Y a) P := by
        have h := h_indep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (h_meas i).aemeasurable) ha
        convert h using 1
        ext ω
        exact (Finset.sum_apply ω u Y).symm
      have hstep := indepFun_integral_normSubgaussianExpPot_add_le hUV hU_meas (h_meas a)
        (h_mean a) (h_nsg a) hlam0 hlam1 ih.1 ih.2
      simp_rw [Finset.sum_insert ha, add_comm (Y a _)]
      refine ⟨hstep.1, hstep.2.trans_eq ?_⟩
      rw [← Real.exp_add, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      congr 1
      ring

/-- Inductive smooth-potential MGF bound for sums of mutually independent zero-mean
norm-sub-Gaussian random vectors in a separable real Hilbert space: for `0 ≤ lam ≤ 1 / σ`,
`normSubgaussianExpPot lam (∑ i ∈ s, X i)` is `P`-integrable with integral at most
`Real.exp (1 + 9 * (#s : ℝ) * lam ^ 2 * σ ^ 2)`. -/
theorem iIndepFun.integral_normSubgaussianExpPot_sum_le
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {σ lam : ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (h_nsg : ∀ i ∈ s, HasNormSubgaussian (X i) σ P)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / σ) :
    Integrable (fun ω ↦ normSubgaussianExpPot lam (∑ i ∈ s, X i ω)) P ∧
      ∫ ω, normSubgaussianExpPot lam (∑ i ∈ s, X i ω) ∂P ≤
        Real.exp (1 + 9 * (#s : ℝ) * lam ^ 2 * σ ^ 2) := by
  have h_indep_s : iIndepFun (fun i : ↥s ↦ X i.val) P :=
    h_indep.precomp Subtype.val_injective
  have hY := integral_normSubgaussianExpPot_sum_all_le (Finset.univ : Finset ↥s)
    h_indep_s (fun i ↦ h_meas i.val i.property) (fun i ↦ h_mean i.val i.property)
    (fun i ↦ h_nsg i.val i.property) hlam0 hlam1
  have hsum (ω : Ω) : ∑ i ∈ (Finset.univ : Finset ↥s), X i.val ω = ∑ i ∈ s, X i ω :=
    Finset.sum_attach s (fun i ↦ X i ω)
  have hfun : (fun ω ↦ normSubgaussianExpPot lam (∑ i ∈ (Finset.univ : Finset ↥s), X i.val ω)) =
      fun ω ↦ normSubgaussianExpPot lam (∑ i ∈ s, X i ω) :=
    funext fun ω ↦ congrArg (normSubgaussianExpPot lam) (hsum ω)
  have hcard : (#(Finset.univ : Finset ↥s) : ℝ) = (#s : ℝ) := by simp
  rw [hfun, hcard] at hY
  exact hY

/-- Small-tilt exponential-moment bound for the norm of an independent sum of zero-mean
norm-sub-Gaussian random vectors in a separable real Hilbert space (`0 ≤ lam ≤ 1 / σ`). -/
theorem iIndepFun.integral_exp_mul_norm_sum_le_of_hasNormSubgaussian
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {σ lam : ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (h_nsg : ∀ i ∈ s, HasNormSubgaussian (X i) σ P)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / σ) :
    Integrable (fun ω ↦ Real.exp (lam * ‖∑ i ∈ s, X i ω‖)) P ∧
      ∫ ω, Real.exp (lam * ‖∑ i ∈ s, X i ω‖) ∂P ≤
        Real.exp (1 + 9 * (#s : ℝ) * lam ^ 2 * σ ^ 2) := by
  have hpot := h_indep.integral_normSubgaussianExpPot_sum_le h_meas h_mean h_nsg hlam0 hlam1
  have hS_meas : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    Finset.aestronglyMeasurable_fun_sum s h_meas
  have hexp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * ‖∑ i ∈ s, X i ω‖)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
      hS_meas
  have hpt : ∀ ω, Real.exp (lam * ‖∑ i ∈ s, X i ω‖) ≤
      normSubgaussianExpPot lam (∑ i ∈ s, X i ω) :=
    fun ω ↦ exp_mul_norm_le_normSubgaussianExpPot hlam0 _
  have hint : Integrable (fun ω ↦ Real.exp (lam * ‖∑ i ∈ s, X i ω‖)) P := by
    refine hpot.1.mono' hexp_meas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt ω
  exact ⟨hint, (integral_mono hint hpot.1 hpt).trans hpot.2⟩

private lemma integrable_exp_mul_norm_and_integral_le_of_hasNormSubgaussian
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} {X : Ω → H} {σ lam : ℝ}
    (h_nsg : HasNormSubgaussian X σ P) (h_meas : AEStronglyMeasurable X P) :
    Integrable (fun ω ↦ Real.exp (lam * ‖X ω‖)) P ∧
      ∫ ω, Real.exp (lam * ‖X ω‖) ∂P ≤ Real.exp (1 + lam ^ 2 * σ ^ 2 / 4) := by
  have hσ : 0 < σ := h_nsg.pos
  have hexp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * ‖X ω‖)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
      h_meas
  have hpt : ∀ ω, Real.exp (lam * ‖X ω‖) ≤
      Real.exp (lam ^ 2 * σ ^ 2 / 4) * Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := fun ω ↦ by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hsq : 0 ≤ (lam * σ / 2 - ‖X ω‖ / σ) ^ 2 := sq_nonneg _
    have hid : (lam * σ / 2 - ‖X ω‖ / σ) ^ 2 =
        lam ^ 2 * σ ^ 2 / 4 + ‖X ω‖ ^ 2 / σ ^ 2 - lam * ‖X ω‖ := by
      have hσ_ne : σ ≠ 0 := hσ.ne'
      field_simp
      ring
    linarith
  have hdom_int : Integrable
      (fun ω ↦ Real.exp (lam ^ 2 * σ ^ 2 / 4) * Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P :=
    h_nsg.integrable_exp.const_mul _
  have hint : Integrable (fun ω ↦ Real.exp (lam * ‖X ω‖)) P := by
    refine hdom_int.mono' hexp_meas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt ω
  refine ⟨hint, ?_⟩
  calc ∫ ω, Real.exp (lam * ‖X ω‖) ∂P
      ≤ ∫ ω, Real.exp (lam ^ 2 * σ ^ 2 / 4) * Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P :=
        integral_mono hint hdom_int hpt
    _ = Real.exp (lam ^ 2 * σ ^ 2 / 4) * ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P :=
        integral_const_mul _ _
    _ ≤ Real.exp (lam ^ 2 * σ ^ 2 / 4) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left h_nsg.integral_exp_le (Real.exp_pos _).le
    _ = Real.exp (1 + lam ^ 2 * σ ^ 2 / 4) := by rw [← Real.exp_add, add_comm]

/-- Unrestricted exponential-moment bound for the norm of an independent sum of norm-sub-Gaussian
random vectors for every `0 ≤ lam`. -/
theorem iIndepFun.integral_exp_mul_norm_sum_le_general
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [MeasurableSpace H]
    [OpensMeasurableSpace H] {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {σ lam : ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_nsg : ∀ i ∈ s, HasNormSubgaussian (X i) σ P) (hlam : 0 ≤ lam) :
    Integrable (fun ω ↦ Real.exp (lam * ‖∑ i ∈ s, X i ω‖)) P ∧
      ∫ ω, Real.exp (lam * ‖∑ i ∈ s, X i ω‖) ∂P ≤
        Real.exp ((#s : ℝ) * (1 + lam ^ 2 * σ ^ 2 / 4)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let Y : ↥s → Ω → H := fun i ↦ X i.val
  let Z : ↥s → Ω → ℝ := fun i ω ↦ Real.exp (lam * ‖Y i ω‖)
  have hY_indep : iIndepFun Y P := h_indep.precomp Subtype.coe_injective
  have hZ_indep : iIndepFun Z P :=
    hY_indep.comp (fun _ x ↦ Real.exp (lam * ‖x‖)) (fun _ ↦ by fun_prop)
  have hZ_meas : ∀ i : ↥s, AEStronglyMeasurable (Z i) P := fun i ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
      (h_meas i.val i.property)
  have hZ_step (i : ↥s) :=
    integrable_exp_mul_norm_and_integral_le_of_hasNormSubgaussian (lam := lam)
      (h_nsg i.val i.property) (h_meas i.val i.property)
  have hZ_map_int (i : ↥s) : Integrable (id : ℝ → ℝ) (P.map (Z i)) :=
    (integrable_map_measure aestronglyMeasurable_id (hZ_meas i).aemeasurable).mpr (hZ_step i).1
  have hprod_int : Integrable (fun ω ↦ ∏ i : ↥s, Z i ω) P := by
    have hpi : Integrable (fun x : ↥s → ℝ ↦ ∏ i : ↥s, id (x i))
        (Measure.pi (fun i : ↥s ↦ P.map (Z i))) :=
      Integrable.fintype_prod hZ_map_int
    rw [← hZ_indep.map_fun_eq_pi_map (fun i ↦ (hZ_meas i).aemeasurable)] at hpi
    have hfun_aem : AEMeasurable (fun ω (i : ↥s) ↦ Z i ω) P :=
      aemeasurable_pi_iff.mpr fun i ↦ (hZ_meas i).aemeasurable
    exact (integrable_map_measure
      (by fun_prop : Continuous (fun x : ↥s → ℝ ↦ ∏ i : ↥s, x i)).aestronglyMeasurable
      hfun_aem).mp hpi
  have hprod_eq : ∫ ω, ∏ i : ↥s, Z i ω ∂P = ∏ i : ↥s, ∫ ω, Z i ω ∂P :=
    hZ_indep.integral_fun_prod_eq_prod_integral hZ_meas
  have hS_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * ‖∑ i ∈ s, X i ω‖)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum s h_meas)
  have hpt : ∀ ω, Real.exp (lam * ‖∑ i ∈ s, X i ω‖) ≤ ∏ i : ↥s, Z i ω := fun ω ↦ by
    have htri : lam * ‖∑ i ∈ s, X i ω‖ ≤ ∑ i : ↥s, lam * ‖Y i ω‖ := by
      rw [← Finset.mul_sum, show ∑ i : ↥s, ‖Y i ω‖ = ∑ i ∈ s, ‖X i ω‖ by
        simpa [Y] using Finset.sum_attach s (fun i ↦ ‖X i ω‖)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le s fun i ↦ X i ω) hlam
    calc Real.exp (lam * ‖∑ i ∈ s, X i ω‖)
        ≤ Real.exp (∑ i : ↥s, lam * ‖Y i ω‖) := Real.exp_le_exp.mpr htri
      _ = ∏ i : ↥s, Z i ω := Real.exp_sum Finset.univ (fun i ↦ lam * ‖Y i ω‖)
  have hint : Integrable (fun ω ↦ Real.exp (lam * ‖∑ i ∈ s, X i ω‖)) P := by
    refine hprod_int.mono' hS_meas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt ω
  refine ⟨hint, ?_⟩
  calc ∫ ω, Real.exp (lam * ‖∑ i ∈ s, X i ω‖) ∂P
      ≤ ∫ ω, ∏ i : ↥s, Z i ω ∂P := integral_mono hint hprod_int hpt
    _ = ∏ i : ↥s, ∫ ω, Z i ω ∂P := hprod_eq
    _ ≤ ∏ _i : ↥s, Real.exp (1 + lam ^ 2 * σ ^ 2 / 4) := by
        gcongr with i
        exact (hZ_step i).2
    _ = Real.exp ((#s : ℝ) * (1 + lam ^ 2 * σ ^ 2 / 4)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_natCast_mul]

end IndependentSums

/-! ### 3. Hilbert and Euclidean concentration inequalities and Fubini pair bound -/

section Concentration

private lemma measureReal_norm_sum_ge_le_of_exp_bound
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} [IsFiniteMeasure P] {S : Ω → H} {lam t M : ℝ}
    (hlam : 0 ≤ lam) (hint : Integrable (fun ω ↦ Real.exp (lam * ‖S ω‖)) P)
    (hint_le : ∫ ω, Real.exp (lam * ‖S ω‖) ∂P ≤ M) :
    P.real {ω | t ≤ ‖S ω‖} ≤ Real.exp (-lam * t) * M := by
  have hsub : {ω | t ≤ ‖S ω‖} ⊆ {ω | Real.exp (lam * t) ≤ Real.exp (lam * ‖S ω‖)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (lam * t))
  have h1 : Real.exp (lam * t) * P.real {ω | t ≤ ‖S ω‖} ≤ M :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans hint_le)
  have h2 := (le_div_iff₀' (Real.exp_pos (lam * t))).mpr h1
  simpa [div_eq_inv_mul, ← Real.exp_neg, neg_mul] using h2

/-- **Dimension-free independent-sum tail bound for norm-sub-Gaussian Hilbert vectors.** For a
nonempty finite family `(X i)_{i ∈ s}` of mutually independent, a.e. strongly measurable, zero-mean
`σ`-norm-sub-Gaussian random vectors in a separable real Hilbert space, every `t ≥ 0` satisfies
`P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ Real.exp (1 - t ^ 2 / (36 * (#s : ℝ) * σ ^ 2))`. -/
theorem iIndepFun.measureReal_norm_sum_ge_le_of_hasNormSubgaussian
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {σ t : ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (h_nsg : ∀ i ∈ s, HasNormSubgaussian (X i) σ P)
    (hs : 1 ≤ #s) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ Real.exp (1 - t ^ 2 / (36 * (#s : ℝ) * σ ^ 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  have hσ : 0 < σ := (h_nsg i₀ hi₀).pos
  have hn_ge : (1 : ℝ) ≤ (#s : ℝ) := by exact_mod_cast hs
  have hn : 0 < (#s : ℝ) := zero_lt_one.trans_le hn_ge
  rcases le_or_gt t (18 * (#s : ℝ) * σ) with ht_small | ht_large
  · let lam : ℝ := t / (18 * (#s : ℝ) * σ ^ 2)
    have hlam0 : 0 ≤ lam := div_nonneg ht (by positivity)
    have hlam1 : lam ≤ 1 / σ := by
      rw [div_le_div_iff₀ (by positivity) hσ]
      nlinarith
    have hmgf := h_indep.integral_exp_mul_norm_sum_le_of_hasNormSubgaussian
      h_meas h_mean h_nsg hlam0 hlam1
    have htail := measureReal_norm_sum_ge_le_of_exp_bound (t := t) hlam0 hmgf.1 hmgf.2
    refine htail.trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hn_ne : (#s : ℝ) ≠ 0 := hn.ne'
    dsimp only [lam]
    field_simp
    ring
  · let lam : ℝ := 2 * t / ((#s : ℝ) * σ ^ 2)
    have hlam0 : 0 ≤ lam := div_nonneg (by positivity) (by positivity)
    have hmgf := h_indep.integral_exp_mul_norm_sum_le_general h_meas h_nsg hlam0
    have htail := measureReal_norm_sum_ge_le_of_exp_bound (t := t) hlam0 hmgf.1 hmgf.2
    refine htail.trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hn_ne : (#s : ℝ) ≠ 0 := hn.ne'
    have h_eq : -lam * t + (#s : ℝ) * (1 + lam ^ 2 * σ ^ 2 / 4) =
        (#s : ℝ) - t ^ 2 / ((#s : ℝ) * σ ^ 2) := by
      dsimp only [lam]
      field_simp
      ring
    rw [h_eq]
    have ht_sq : 324 * (#s : ℝ) ^ 2 * σ ^ 2 < t ^ 2 := by
      have h1 : (18 * (#s : ℝ) * σ) ^ 2 < t ^ 2 :=
        pow_lt_pow_left₀ ht_large (by positivity) two_ne_zero
      linarith [show (18 * (#s : ℝ) * σ) ^ 2 = 324 * (#s : ℝ) ^ 2 * σ ^ 2 by ring]
    have hdiv_gt : 324 * (#s : ℝ) < t ^ 2 / ((#s : ℝ) * σ ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hsplit : (#s : ℝ) - t ^ 2 / ((#s : ℝ) * σ ^ 2) =
        (#s : ℝ) - (35 / 36 : ℝ) * (t ^ 2 / ((#s : ℝ) * σ ^ 2)) -
          t ^ 2 / (36 * (#s : ℝ) * σ ^ 2) := by
      field_simp
      ring
    rw [hsplit]
    linarith

/-- High-probability deviation upper bound (strict event) for the empirical average of mutually
independent zero-mean norm-sub-Gaussian random vectors in a separable real Hilbert space. -/
theorem iIndepFun.measureReal_norm_avg_gt_le_of_hasNormSubgaussian
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {σ δ : ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (h_nsg : ∀ i ∈ s, HasNormSubgaussian (X i) σ P)
    (hs : 1 ≤ #s) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | 12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 / δ)) <
        ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  have hσ : 0 < σ := (h_nsg i₀ hi₀).pos
  have hn : 0 < (#s : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  let t : ℝ := 12 * σ * Real.sqrt ((#s : ℝ) * Real.log (2 / δ))
  have ht_nn : 0 ≤ t := by positivity
  have ht_eq : (#s : ℝ) * (12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 / δ))) = t := by
    have hsq : ((#s : ℝ) * (12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 / δ)))) ^ 2 =
        t ^ 2 := by
      dsimp only [t]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hn_ne : (#s : ℝ) ≠ 0 := hn.ne'
      field_simp
    nlinarith [show 0 ≤ (#s : ℝ) * (12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 / δ)))
      by positivity]
  have hsub :
      {ω | 12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 / δ)) <
        ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖} ⊆ {ω | t ≤ ‖∑ i ∈ s, X i ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)] at hω ⊢
    have hlt := mul_lt_mul_of_pos_left hω hn
    rw [ht_eq, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at hlt
    exact hlt.le
  have htail := (measureReal_mono hsub).trans
    (h_indep.measureReal_norm_sum_ge_le_of_hasNormSubgaussian h_meas h_mean h_nsg hs ht_nn)
  have hexp_eq : 1 - t ^ 2 / (36 * (#s : ℝ) * σ ^ 2) = 1 + 4 * Real.log (δ / 2) := by
    have hlog_inv : -Real.log (2 / δ) = Real.log (δ / 2) := by
      rw [← Real.log_inv, inv_div]
    have ht_sq : t ^ 2 = 144 * σ ^ 2 * ((#s : ℝ) * Real.log (2 / δ)) := by
      dsimp only [t]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hn_ne : (#s : ℝ) ≠ 0 := hn.ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    rw [ht_sq, show 144 * σ ^ 2 * ((#s : ℝ) * Real.log (2 / δ)) / (36 * (#s : ℝ) * σ ^ 2) =
      4 * Real.log (2 / δ) by field_simp; ring, sub_eq_add_neg, ← mul_neg, hlog_inv]
  have hbound : Real.exp (1 + 4 * Real.log (δ / 2)) ≤ δ := by
    rw [Real.exp_add, show (4 : ℝ) * Real.log (δ / 2) = ↑(4 : ℕ) * Real.log (δ / 2) by norm_num,
      Real.exp_natCast_mul, Real.exp_log (by positivity)]
    have hexp1 : Real.exp 1 < 16 := Real.exp_one_lt_three.trans (by norm_num)
    have hδ4 : δ ^ 4 ≤ δ := by
      have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
      nlinarith
    calc Real.exp 1 * (δ / 2) ^ 4 = (Real.exp 1 / 16) * δ ^ 4 := by ring
      _ ≤ 1 * δ := mul_le_mul (div_le_one_of_le₀ hexp1.le (by norm_num)) hδ4 (by positivity)
          zero_le_one
      _ = δ := one_mul δ
  exact htail.trans (by rw [hexp_eq]; exact hbound)

/-- High-probability concentration inequality (closed event) for the empirical average of mutually
independent zero-mean norm-sub-Gaussian random vectors in a separable real Hilbert space. -/
theorem iIndepFun.measureReal_norm_avg_le_of_hasNormSubgaussian
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {σ δ : ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (h_nsg : ∀ i ∈ s, HasNormSubgaussian (X i) σ P)
    (hs : 1 ≤ #s) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖ ≤
        12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 / δ))} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let A : Set Ω :=
    {ω | ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖ ≤
      12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 / δ))}
  have hcompl : Aᶜ =
      {ω | 12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 / δ)) <
        ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖} := by
    ext ω
    simp [A]
  have huniv : (1 : ℝ) ≤ P.real A + P.real Aᶜ := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ = P.real (A ∪ Aᶜ) := by rw [Set.union_compl_self]
      _ ≤ P.real A + P.real Aᶜ := measureReal_union_le A Aᶜ
  have hgt := h_indep.measureReal_norm_avg_gt_le_of_hasNormSubgaussian h_meas h_mean h_nsg hs hδ0
    hδ1
  rw [← hcompl] at hgt
  linarith

/-- High-probability empirical-average concentration in finite-dimensional Euclidean space
`EuclideanSpace ℝ (Fin d)` with the explicit `Real.log (2 * (d : ℝ) / δ)` factor for `1 ≤ d`. -/
theorem iIndepFun.measureReal_norm_avg_le_euclidean_of_hasNormSubgaussian
    {Ω ι : Type*} {d : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → EuclideanSpace ℝ (Fin d)} {s : Finset ι} {σ δ : ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (h_nsg : ∀ i ∈ s, HasNormSubgaussian (X i) σ P)
    (hd : 1 ≤ d) (hs : 1 ≤ #s) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖ ≤
        12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 * (d : ℝ) / δ))} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog : Real.log (2 / δ) ≤ Real.log (2 * (d : ℝ) / δ) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hδ0 hδ0]
    nlinarith
  have hrad : 12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 / δ)) ≤
      12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 * (d : ℝ) / δ)) := by
    gcongr
  have hsub :
      {ω | ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖ ≤
        12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 / δ))} ⊆
      {ω | ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖ ≤
        12 * Real.sqrt ((σ ^ 2 / (#s : ℝ)) * Real.log (2 * (d : ℝ) / δ))} :=
    fun _ hω ↦ hω.trans hrad
  exact (h_indep.measureReal_norm_avg_le_of_hasNormSubgaussian h_meas h_mean h_nsg hs hδ0 hδ1).trans
    (measureReal_mono hsub)

/-- Fubini-on-product-measure bound for independent random elements (`ℝ≥0∞`-measure form): if `X`
and `Y` are independent and measurable and every `a`-slice `{ω | (a, Y ω) ∈ E}` has measure at most
`δ`, then `P {ω | (X ω, Y ω) ∈ E} ≤ δ`. -/
theorem IndepFun.measure_pair_mem_le {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    {E : Set (α × β)} (hE : MeasurableSet E) {δ : ℝ≥0∞}
    (h_slice : ∀ a : α, P {ω | (a, Y ω) ∈ E} ≤ δ) :
    P {ω | (X ω, Y ω) ∈ E} ≤ δ := by
  have hpre : {ω | (X ω, Y ω) ∈ E} = (fun ω ↦ (X ω, Y ω)) ⁻¹' E := rfl
  rw [hpre, ← Measure.map_apply (hX.prodMk hY) hE,
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, Measure.prod_apply hE]
  have hslice_map (a : α) : (P.map Y) (Prod.mk a ⁻¹' E) ≤ δ := by
    rw [Measure.map_apply hY (measurable_prodMk_left hE)]
    exact h_slice a
  calc ∫⁻ a, (P.map Y) (Prod.mk a ⁻¹' E) ∂(P.map X)
      ≤ ∫⁻ _ : α, δ ∂(P.map X) := lintegral_mono hslice_map
    _ = δ * (P.map X) Set.univ := lintegral_const δ
    _ = δ := by simp [Measure.map_apply hX MeasurableSet.univ]

/-- Fubini-on-product-measure bound for independent random elements (`ℝ`-measure form): if `X` and
`Y` are independent and measurable and every `a`-slice `{ω | (a, Y ω) ∈ E}` has real probability
at most `δ`, then `P.real {ω | (X ω, Y ω) ∈ E} ≤ δ`. -/
theorem IndepFun.measureReal_pair_mem_le {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    {E : Set (α × β)} (hE : MeasurableSet E) {δ : ℝ}
    (h_slice : ∀ a : α, P.real {ω | (a, Y ω) ∈ E} ≤ δ) :
    P.real {ω | (X ω, Y ω) ∈ E} ≤ δ := by
  have hΩ : Nonempty Ω := by
    by_contra hne
    have huniv : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun ω _ ↦ hne ⟨ω⟩
    have h0 : P Set.univ = 0 := by rw [huniv, measure_empty]
    simp at h0
  obtain ⟨ω₀⟩ := hΩ
  have hδ : 0 ≤ δ := measureReal_nonneg.trans (h_slice (X ω₀))
  have h_enn_slice (a : α) : P {ω | (a, Y ω) ∈ E} ≤ ENNReal.ofReal δ := by
    rw [← ofReal_measureReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (h_slice a)
  have h_enn := hXY.measure_pair_mem_le hX hY hE h_enn_slice
  calc P.real {ω | (X ω, Y ω) ∈ E}
      = (P {ω | (X ω, Y ω) ∈ E}).toReal := rfl
    _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
    _ = δ := ENNReal.toReal_ofReal hδ

end Concentration

/-! ### 4. Positive and sharpness witnesses -/

section Witnesses

private lemma mul_sqrt_inv_mul_log_lt_one {C δ : ℝ} {n : ℕ}
    (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hn : C ^ 2 * Real.log (2 / δ) < (n : ℝ)) :
    0 < n ∧ C * Real.sqrt (((1 : ℝ) ^ 2 / (n : ℝ)) * Real.log (2 / δ)) < 1 := by
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := (mul_pos (sq_pos_of_pos hC) hlog).trans hn
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_real
  have hsq : (C * Real.sqrt (((1 : ℝ) ^ 2 / (n : ℝ)) * Real.log (2 / δ))) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow,
      show C ^ 2 * (1 / (n : ℝ) * Real.log (2 / δ)) = C ^ 2 * Real.log (2 / δ) / (n : ℝ) by ring,
      div_lt_one hn_pos_real]
    exact hn
  have hnn : 0 ≤ C * Real.sqrt (((1 : ℝ) ^ 2 / (n : ℝ)) * Real.log (2 / δ)) := by positivity
  exact ⟨hn_pos, by nlinarith⟩

private lemma twelve_sq_mul_log_four_lt_289 :
    (12 : ℝ) ^ 2 * Real.log (2 / (1 / 2 : ℝ)) < (289 : ℕ) := by
  have hlog2 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log zero_lt_two Real.exp_one_gt_two
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
    rw [show (2 / (1 / 2 : ℝ)) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith
  norm_num
  linarith

/-- Positive Euclidean witness on `EuclideanSpace ℝ (Fin 2)` with the product of two independent
Rademacher laws: the Rademacher-scaled orthonormal basis vectors are mutually independent,
a.e. strongly measurable, zero-mean, and `1`-norm-sub-Gaussian, satisfying a strictly nontrivial
sum tail bound `< 1` and the Euclidean empirical-average confidence bound at level `1 / 2`. -/
theorem exists_nontrivial_normSubgaussian_sum_witness :
    ∃ (P : Measure (Fin 2 → ℝ))
      (X : Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure P ∧
        iIndepFun X P ∧ (∀ i, AEStronglyMeasurable (X i) P) ∧
        (∀ i, ∫ ω, X i ω ∂P = 0) ∧ (∀ i, HasNormSubgaussian (X i) 1 P) ∧
        P.real {ω | (12 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} ≤ Real.exp (-1) ∧
        Real.exp (-1 : ℝ) < 1 ∧
        (1 / 2 : ℝ) ≤ P.real {ω | ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, X i ω‖ ≤
          12 * Real.sqrt (((1 : ℝ) ^ 2 / 2) * Real.log (2 * 2 / (1 / 2)))} := by
  let P : Measure (Fin 2 → ℝ) :=
    Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let X : Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i • e i
  have hcoord_cont (i : Fin 2) : Continuous (fun r : ℝ ↦ r • e i) :=
    continuous_id.smul continuous_const
  have h_indep : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun i r ↦ r • e i) (fun i ↦ (hcoord_cont i).measurable.aemeasurable)
  have h_meas (i : Fin 2) : AEStronglyMeasurable (X i) P :=
    ((hcoord_cont i).comp (continuous_apply i)).aestronglyMeasurable
  have h_eval (i : Fin 2) :
      MeasurePreserving (fun ω : Fin 2 → ℝ ↦ ω i) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i
  have h_mean (i : Fin 2) : ∫ ω, X i ω ∂P = 0 := by
    have h_int : ∫ ω, ω i • e i ∂P = ∫ r, r • e i ∂TauCeti.Probability.rademacherMeasure := by
      rw [← (h_eval i).map_eq,
        integral_map (h_eval i).measurable.aemeasurable (hcoord_cont i).aestronglyMeasurable]
    rw [show ∫ ω, X i ω ∂P = ∫ ω, ω i • e i ∂P from rfl, h_int,
      TauCeti.Probability.integral_rademacherMeasure]
    simp
  have h_bound (i : Fin 2) : ∀ᵐ ω ∂P, ‖X i ω‖ ≤ (1 : ℝ) := by
    filter_upwards [(h_eval i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id)] with ω hω
    rcases hω with h | h <;> simp [X, e, show ω i = _ from h]
  have h_nsg (i : Fin 2) : HasNormSubgaussian (X i) 1 P :=
    HasNormSubgaussian.of_norm_le one_pos (h_meas i) (h_bound i)
  have h_tail : P.real {ω | (12 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} ≤ Real.exp (-1) := by
    have h := h_indep.measureReal_norm_sum_ge_le_of_hasNormSubgaussian
      (fun i _ ↦ h_meas i) (fun i _ ↦ h_mean i) (fun i _ ↦ h_nsg i) (s := Finset.univ)
      (σ := 1) (t := 12) (by decide) (by norm_num)
    refine h.trans_eq ?_
    congr 1
    norm_num
  have h_avg : (1 / 2 : ℝ) ≤ P.real {ω | ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, X i ω‖ ≤
      12 * Real.sqrt (((1 : ℝ) ^ 2 / 2) * Real.log (2 * 2 / (1 / 2)))} := by
    have h := h_indep.measureReal_norm_avg_le_euclidean_of_hasNormSubgaussian
      (fun i _ ↦ h_meas i) (fun i _ ↦ h_mean i) (fun i _ ↦ h_nsg i) (s := Finset.univ)
      (d := 2) (σ := 1) (δ := 1 / 2) (by decide) (by decide) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
    exact h
  exact ⟨P, X, inferInstance, inferInstance, h_indep, h_meas, h_mean, h_nsg, h_tail,
    by rw [Real.exp_lt_one_iff]; norm_num, h_avg⟩

/-- Sharpness witness for the zero-mean hypothesis: constant random variables `X i ω := 1` on
`TauCeti.Probability.rademacherMeasure` are mutually independent and `1`-norm-sub-Gaussian with
nonzero mean `1`, yet fail any `O (√(n⁻¹ log (2 / δ)))` empirical-average bound for all
`n > C ^ 2 * log (2 / δ)` (and in particular at `C = 12, δ = 1 / 2, n = 289`). -/
theorem exists_nonzero_mean_violates_norm_avg_concentration :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℕ → ℝ → ℝ),
      iIndepFun X P ∧ (∀ i, AEStronglyMeasurable (X i) P) ∧
      (∀ i, HasNormSubgaussian (X i) 1 P) ∧ (∀ i, ∫ ω, X i ω ∂P ≠ 0) ∧
      (∀ {C δ : ℝ} {n : ℕ}, 0 < C → 0 < δ → δ < 1 → C ^ 2 * Real.log (2 / δ) < (n : ℝ) →
        P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω‖ ≤
            C * Real.sqrt (((1 : ℝ) ^ 2 / (n : ℝ)) * Real.log (2 / δ))} = 0 ∧
          (0 : ℝ) < 1 - δ) ∧
      (P.real {ω | ‖(289 : ℝ)⁻¹ • ∑ i ∈ Finset.range 289, X i ω‖ ≤
          12 * Real.sqrt (((1 : ℝ) ^ 2 / (289 : ℝ)) * Real.log (2 / (1 / 2)))} = 0 ∧
        (0 : ℝ) < 1 - (1 / 2 : ℝ)) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let X : ℕ → ℝ → ℝ := fun _ _ ↦ (1 : ℝ)
  have h_indep : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    classical
    by_cases hmem : ∀ i ∈ S, (1 : ℝ) ∈ sets i
    · have hinter : (⋂ i ∈ S, X i ⁻¹' sets i) = Set.univ := by
        ext ω
        simpa [X] using hmem
      have hprod : ∏ i ∈ S, P (X i ⁻¹' sets i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          have : X i ⁻¹' sets i = Set.univ := Set.eq_univ_of_forall fun _ ↦ hmem i hi
          rw [this, measure_univ]
      rw [hinter, hprod, measure_univ]
    · push Not at hmem
      obtain ⟨i₀, hi₀, hi₀_nmem⟩ := hmem
      have hempty_i : X i₀ ⁻¹' sets i₀ = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ hi₀_nmem
      have hinter : (⋂ i ∈ S, X i ⁻¹' sets i) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀, hi₀_nmem⟩
      have hprod : ∏ i ∈ S, P (X i ⁻¹' sets i) = 0 :=
        Finset.prod_eq_zero hi₀ (by rw [hempty_i, measure_empty])
      rw [hinter, hprod, measure_empty]
  have h_meas (i : ℕ) : AEStronglyMeasurable (X i) P := aestronglyMeasurable_const
  have h_nsg (i : ℕ) : HasNormSubgaussian (X i) 1 P :=
    HasNormSubgaussian.of_norm_le one_pos (h_meas i) (ae_of_all _ fun _ ↦ by norm_num)
  have h_mean (i : ℕ) : ∫ ω, X i ω ∂P ≠ 0 := by simp [X]
  have h_fail : ∀ {C δ : ℝ} {n : ℕ}, 0 < C → 0 < δ → δ < 1 →
      C ^ 2 * Real.log (2 / δ) < (n : ℝ) →
      P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω‖ ≤
          C * Real.sqrt (((1 : ℝ) ^ 2 / (n : ℝ)) * Real.log (2 / δ))} = 0 ∧
        (0 : ℝ) < 1 - δ := by
    intro C δ n hC hδ0 hδ1 hn
    obtain ⟨hn_pos, hlt⟩ := mul_sqrt_inv_mul_log_lt_one hC hδ0 hδ1 hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hevent : {ω : ℝ | ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω‖ ≤
        C * Real.sqrt (((1 : ℝ) ^ 2 / (n : ℝ)) * Real.log (2 / δ))} = ∅ := by
      ext ω
      simp only [X, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul,
        inv_mul_cancel₀ hn_ne, norm_one, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_le]
      exact hlt
    exact ⟨by rw [hevent, measureReal_empty], sub_pos.mpr hδ1⟩
  have h_289 := h_fail (C := 12) (δ := 1 / 2) (n := 289) (by norm_num) (by norm_num) (by norm_num)
    twelve_sq_mul_log_four_lt_289
  exact ⟨P, inferInstance, X, h_indep, h_meas, h_nsg, h_mean, h_fail, h_289⟩

/-- Sharpness witness for the mutual independence hypothesis: identical copies `X i ω := ω` under
`TauCeti.Probability.rademacherMeasure` are a.e. strongly measurable, zero-mean, and
`1`-norm-sub-Gaussian, yet fail mutual independence and fail any `O (√(n⁻¹ log (2 / δ)))`
empirical-average bound for all `n > C ^ 2 * log (2 / δ)` (and in particular at
`C = 12, δ = 1 / 2, n = 289`). -/
theorem exists_dependent_copies_violates_norm_avg_concentration :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℕ → ℝ → ℝ),
      (∀ i, AEStronglyMeasurable (X i) P) ∧ (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∀ i, HasNormSubgaussian (X i) 1 P) ∧ ¬ iIndepFun X P ∧
      (∀ {C δ : ℝ} {n : ℕ}, 0 < C → 0 < δ → δ < 1 → C ^ 2 * Real.log (2 / δ) < (n : ℝ) →
        P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω‖ ≤
            C * Real.sqrt (((1 : ℝ) ^ 2 / (n : ℝ)) * Real.log (2 / δ))} = 0 ∧
          (0 : ℝ) < 1 - δ) ∧
      (P.real {ω | ‖(289 : ℝ)⁻¹ • ∑ i ∈ Finset.range 289, X i ω‖ ≤
          12 * Real.sqrt (((1 : ℝ) ^ 2 / (289 : ℝ)) * Real.log (2 / (1 / 2)))} = 0 ∧
        (0 : ℝ) < 1 - (1 / 2 : ℝ)) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let X : ℕ → ℝ → ℝ := fun _ ω ↦ ω
  have h_meas (i : ℕ) : AEStronglyMeasurable (X i) P := aestronglyMeasurable_id
  have h_mean (i : ℕ) : ∫ ω, X i ω ∂P = 0 := TauCeti.Probability.integral_id_rademacherMeasure
  have h_nsg (i : ℕ) : HasNormSubgaussian (X i) 1 P := hasNormSubgaussian_id_rademacherMeasure
  have h_not_indep : ¬ iIndepFun X P := by
    intro h
    have h01 : X 0 ⟂ᵢ[P] X 1 := h.indepFun (by decide : (0 : ℕ) ≠ 1)
    have hmul := h01.measure_inter_preimage_eq_mul {(1 : ℝ)} {(1 : ℝ)}
      (measurableSet_singleton _) (measurableSet_singleton _)
    change P ({1} ∩ {1}) = P {1} * P {1} at hmul
    rw [Set.inter_self] at hmul
    simp only [P, TauCeti.Probability.rademacherMeasure_singleton, or_true, ↓reduceIte] at hmul
    have hreal := congrArg ENNReal.toReal hmul
    norm_num at hreal
  have h_fail : ∀ {C δ : ℝ} {n : ℕ}, 0 < C → 0 < δ → δ < 1 →
      C ^ 2 * Real.log (2 / δ) < (n : ℝ) →
      P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω‖ ≤
          C * Real.sqrt (((1 : ℝ) ^ 2 / (n : ℝ)) * Real.log (2 / δ))} = 0 ∧
        (0 : ℝ) < 1 - δ := by
    intro C δ n hC hδ0 hδ1 hn
    obtain ⟨hn_pos, hlt⟩ := mul_sqrt_inv_mul_log_lt_one hC hδ0 hδ1 hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have h_ae_abs : ∀ᵐ ω ∂P, ‖ω‖ = (1 : ℝ) := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := P) (ε := id) Measure.map_id] with ω hω
      rcases hω with rfl | rfl <;> norm_num
    have h_ae_empty : ∀ᵐ ω ∂P, ω ∉ {ω : ℝ | ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω‖ ≤
        C * Real.sqrt (((1 : ℝ) ^ 2 / (n : ℝ)) * Real.log (2 / δ))} := by
      filter_upwards [h_ae_abs] with ω hω
      simp only [X, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul, hω, not_le]
      exact hlt
    have hzero_enn : P {ω | ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω‖ ≤
        C * Real.sqrt (((1 : ℝ) ^ 2 / (n : ℝ)) * Real.log (2 / δ))} = 0 := by
      simpa using ae_iff.mp h_ae_empty
    have hzero : P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω‖ ≤
        C * Real.sqrt (((1 : ℝ) ^ 2 / (n : ℝ)) * Real.log (2 / δ))} = 0 := by
      rw [measureReal_def, hzero_enn, ENNReal.toReal_zero]
    exact ⟨hzero, sub_pos.mpr hδ1⟩
  have h_289 := h_fail (C := 12) (δ := 1 / 2) (n := 289) (by norm_num) (by norm_num) (by norm_num)
    twelve_sq_mul_log_four_lt_289
  exact ⟨P, inferInstance, X, h_meas, h_mean, h_nsg, h_not_indep, h_fail, h_289⟩

end Witnesses

end ProbabilityTheory
