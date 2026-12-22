module

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Katz–Petrov Fractional-Moment Berry–Esseen Inequalities

Global `(2 + δ)` cosine and complex-exponential Taylor remainder bounds (`δ ∈ [0, 1]`), Lyapunov's
`(2 + δ)`-variance inequality (`δ ≥ 0`), fractional characteristic quadratic Taylor remainders,
Feller's symmetrized `(2 + δ)` characteristic modulus bound, and the quantitative non-i.i.d. and
standardized i.i.d. Katz–Petrov `(2 + δ)` Berry–Esseen inequalities (`δ ∈ (0, 1]`) with universal
constant `96`, together with fractional-moment Rademacher and heavy-tailed Pareto witnesses at
`δ = 1 / 2`.

## Main declarations

* `ProbabilityTheory.cos_le_one_sub_sq_div_two_add_half_abs_rpow`,
  `ProbabilityTheory.norm_exp_I_mul_sub_quadratic_le_abs_rpow`,
  `ProbabilityTheory.integrable_pow_of_integrable_abs_rpow`,
  `ProbabilityTheory.rpow_sqrt_integral_sq_le_integral_abs_rpow`,
  `ProbabilityTheory.norm_charFun_sub_charFunTaylorPoly_two_le_rpow`,
  `ProbabilityTheory.norm_charFun_le_exp_rpow_of_integral_eq_zero`.
* `ProbabilityTheory.abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow`,
  `ProbabilityTheory.sSup_abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow_div`,
  `ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le_rpow`,
  `ProbabilityTheory.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_rpow`,
  `ProbabilityTheory.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_rpow_div`,
  `ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_rpow`,
  `ProbabilityTheory.sSup_abs_measureReal_iid_fin_sum_sub_cdf_gaussianReal_le_rpow`,
  `ProbabilityTheory.exists_katzPetrov_rademacher_witness`,
  `ProbabilityTheory.exists_katzPetrov_pareto_witness`.

## References

* Youri Davydov, Arkady Tempelman, *Randomized limit theorems for stationary ergodic random
  processes and fields*, arXiv:2201.08981 (2022) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace ProbabilityTheory

/-! ### 1. Fractional Cosine, Complex-Exponential, Moment, and Symmetrized Characteristic Bounds -/

/-- **Global `(2 + δ)` cosine upper bound**: for every `δ ∈ [0, 1]` and `u : ℝ`,
`cos u ≤ 1 - u ^ 2 / 2 + (1 / 2) * |u| ^ (2 + δ)`. -/
theorem cos_le_one_sub_sq_div_two_add_half_abs_rpow {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + (1 / 2 : ℝ) * |u| ^ (2 + δ) := by
  rcases le_or_gt |u| 1 with hu | hu
  · rcases eq_or_lt_of_le (abs_nonneg u) with hu0 | hu_pos
    · rw [abs_eq_zero.mp hu0.symm, abs_zero, Real.zero_rpow (by linarith)]; norm_num
    · have hrpow := Real.rpow_le_rpow_of_exponent_ge hu_pos hu (by linarith : 2 + δ ≤ 3)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hrpow
      linarith [cos_le_one_sub_sq_div_two_add_abs_cube_div_six u, pow_nonneg (abs_nonneg u) 3]
  · have hrpow := Real.rpow_le_rpow_of_exponent_le hu.le (by linarith : (2 : ℝ) ≤ 2 + δ)
    rw [Real.rpow_two, sq_abs] at hrpow
    linarith [Real.cos_le_one u]

/-- **Global `(2 + δ)` complex-exponential quadratic remainder bound**: for every `δ ∈ [0, 1]` and
`u : ℝ`, `‖exp (u * I) - (1 + u * I - u ^ 2 / 2)‖ ≤ |u| ^ (2 + δ)`. -/
theorem norm_exp_I_mul_sub_quadratic_le_abs_rpow {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)‖ ≤
      |u| ^ (2 + δ) := by
  rcases le_or_gt |u| 1 with hu | hu
  · rcases eq_or_lt_of_le (abs_nonneg u) with hu0 | hu_pos
    · simp [abs_eq_zero.mp hu0.symm, Real.zero_rpow (by linarith : (2 : ℝ) + δ ≠ 0)]
    · have hrpow := Real.rpow_le_rpow_of_exponent_ge hu_pos hu (by linarith : 2 + δ ≤ 3)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hrpow
      linarith [norm_exp_mul_I_sub_quadratic_le_cube u, pow_nonneg (abs_nonneg u) 3]
  · have hlin := norm_exp_I_mul_sub_sum_range_le 1 u
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hlin
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      show (1 + 1 : ℕ) = 2 from rfl, Nat.factorial_two, Nat.cast_ofNat, sq_abs] at hlin
    have hsplit : Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2) =
        (Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ))) +
          ((u ^ 2 / 2 : ℝ) : ℂ) := by rw [mul_comm (u : ℂ) Complex.I]; push_cast; ring
    have hrpow := Real.rpow_le_rpow_of_exponent_le hu.le (by linarith : (2 : ℝ) ≤ 2 + δ)
    rw [Real.rpow_two, sq_abs] at hrpow
    rw [hsplit]; refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2)]; linarith

/-- On a finite measure space `(Ω, μ)`, integrability of `ω ↦ |Z ω| ^ p` for `p : ℝ` implies
integrability of every lower integer power `ω ↦ Z ω ^ k` with `(k : ℝ) ≤ p`. -/
theorem integrable_pow_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℝ} {p : ℝ} {k : ℕ} (hkp : (k : ℝ) ≤ p)
    (hZ : AEStronglyMeasurable Z μ) (hint : Integrable (fun ω ↦ |Z ω| ^ p) μ) :
    Integrable (fun ω ↦ Z ω ^ k) μ := by
  refine ((integrable_const (1 : ℝ)).add hint).mono' (hZ.pow k) (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
  rcases le_or_gt |Z ω| 1 with hle | hgt
  · linarith [pow_le_one₀ (abs_nonneg (Z ω)) hle (n := k), Real.rpow_nonneg (abs_nonneg (Z ω)) p]
  · have hrpow := Real.rpow_le_rpow_of_exponent_le hgt.le hkp
    rw [Real.rpow_natCast] at hrpow; linarith

private lemma abs_sub_rpow_le_four_mul_add {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x y : ℝ) :
    |x - y| ^ (2 + δ) ≤ 4 * (|x| ^ (2 + δ) + |y| ^ (2 + δ)) := by
  have h1 := Real.rpow_le_rpow (abs_nonneg _) (abs_sub x y) (by linarith : 0 ≤ 2 + δ)
  have hconv := (convexOn_rpow (by linarith : 1 ≤ 2 + δ)).2
    (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (abs_nonneg y))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hsum : (|x| + |y|) ^ (2 + δ) =
      (2 : ℝ) ^ (2 + δ) * (1 / 2 * |x| + 1 / 2 * |y|) ^ (2 + δ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  have h2pow : (2 : ℝ) ^ (2 + δ) ≤ 8 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 2 + δ ≤ 3)).trans_eq ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  calc |x - y| ^ (2 + δ)
      ≤ (2 : ℝ) ^ (2 + δ) * (1 / 2 * |x| + 1 / 2 * |y|) ^ (2 + δ) := h1.trans_eq hsum
    _ ≤ 8 * (1 / 2 * |x| ^ (2 + δ) + 1 / 2 * |y| ^ (2 + δ)) :=
        mul_le_mul h2pow hconv (by positivity) (by norm_num)
    _ = 4 * (|x| ^ (2 + δ) + |y| ^ (2 + δ)) := by ring

/-- **Lyapunov `(2 + δ)`-variance inequality**: for any probability measure `μ` on `ℝ` and `0 ≤ δ`
with `Integrable (fun x ↦ |x| ^ (2 + δ)) μ`,
`(√(∫ x, x ^ 2 ∂μ)) ^ (2 + δ) ≤ ∫ x, |x| ^ (2 + δ) ∂μ`. -/
theorem rpow_sqrt_integral_sq_le_integral_abs_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 ≤ δ) (hint : Integrable (fun x : ℝ ↦ |x| ^ (2 + δ)) μ) :
    (√(∫ x : ℝ, x ^ 2 ∂μ)) ^ (2 + δ) ≤ ∫ x : ℝ, |x| ^ (2 + δ) ∂μ := by
  let σ : ℝ := √(∫ x : ℝ, x ^ 2 ∂μ)
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_sq : σ ^ 2 = ∫ x : ℝ, x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg x)
  change σ ^ (2 + δ) ≤ _
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · simp only [add_zero, Real.rpow_two, sq_abs]; exact hσ_sq.le
  rcases hσ_nn.eq_or_lt with hσ0 | hσ_pos
  · rw [← hσ0, Real.zero_rpow (by linarith)]
    exact integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    simpa only [id_eq] using integrable_pow_of_integrable_abs_rpow
      (by push_cast; linarith) aestronglyMeasurable_id hint
  let w₁ : ℝ := 2 / (2 + δ)
  let w₂ : ℝ := δ / (2 + δ)
  have hw₁_pos : 0 < w₁ := by positivity
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [show (2 : ℝ) + δ ≠ 0 by linarith]
  have hpt (x : ℝ) : σ ^ δ * x ^ 2 ≤ w₁ * |x| ^ (2 + δ) + w₂ * σ ^ (2 + δ) := by
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁_pos.le (by positivity : 0 ≤ w₂)
      (Real.rpow_nonneg (abs_nonneg x) (2 + δ)) (Real.rpow_nonneg hσ_pos.le (2 + δ)) hw_sum
    have hlhs1 : (|x| ^ (2 + δ)) ^ w₁ = x ^ 2 := by
      rw [← Real.rpow_mul (abs_nonneg x), show (2 + δ) * w₁ = 2 by
        dsimp [w₁]; field_simp [show (2 : ℝ) + δ ≠ 0 by linarith], Real.rpow_two, sq_abs]
    have hlhs2 : (σ ^ (2 + δ)) ^ w₂ = σ ^ δ := by
      rw [← Real.rpow_mul hσ_pos.le, show (2 + δ) * w₂ = δ by
        dsimp [w₂]; field_simp [show (2 : ℝ) + δ ≠ 0 by linarith]]
    rwa [hlhs1, hlhs2, mul_comm (x ^ 2)] at hamgm
  have hmono : ∫ x : ℝ, σ ^ δ * x ^ 2 ∂μ ≤
      ∫ x : ℝ, (w₁ * |x| ^ (2 + δ) + w₂ * σ ^ (2 + δ)) ∂μ :=
    integral_mono (hsq_int.const_mul _) ((hint.const_mul w₁).add (integrable_const _)) hpt
  rw [integral_const_mul, ← hσ_sq, integral_add (hint.const_mul w₁) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    show σ ^ δ * σ ^ 2 = σ ^ (2 + δ) by rw [← Real.rpow_two, ← Real.rpow_add hσ_pos, add_comm]]
    at hmono
  have hw_mul : w₁ * σ ^ (2 + δ) + w₂ * σ ^ (2 + δ) = σ ^ (2 + δ) := by
    linear_combination σ ^ (2 + δ) * hw_sum
  exact le_of_mul_le_mul_left (a := w₁) (by linarith) hw₁_pos

/-- **Fractional `(2 + δ)` quadratic Taylor remainder for `charFun`**: for any finite Borel measure
`μ` on `ℝ`, `δ ∈ [0, 1]`, and `Integrable (fun x ↦ |x| ^ (2 + δ)) μ`, every `t : ℝ` satisfies
`‖charFun μ t - charFunTaylorPoly μ 2 t‖ ≤ |t| ^ (2 + δ) * ∫ x, |x| ^ (2 + δ) ∂μ`. -/
theorem norm_charFun_sub_charFunTaylorPoly_two_le_rpow {μ : Measure ℝ} [IsFiniteMeasure μ]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ (2 + δ)) μ) (t : ℝ) :
    ‖charFun μ t - charFunTaylorPoly μ 2 t‖ ≤
      |t| ^ (2 + δ) * ∫ x : ℝ, |x| ^ (2 + δ) ∂μ := by
  have hexp_int : Integrable (fun x : ℝ ↦ Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hterm_int : ∀ k ∈ Finset.range 3,
      Integrable (fun x : ℝ ↦ (Complex.I * ((t * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) μ :=
    fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ 2 + δ := (Nat.cast_le.mpr
        (show k ≤ 2 by have := Finset.mem_range.mp hk; omega)).trans (by push_cast; linarith)
      have hxk_real : Integrable (fun x : ℝ ↦ x ^ k) μ := by
        simpa only [id_eq] using
          integrable_pow_of_integrable_abs_rpow hk_le aestronglyMeasurable_id hint
      exact (hxk_real.ofReal.const_mul ((Complex.I * t) ^ k / (k.factorial : ℂ))).congr
        (ae_of_all _ fun x ↦ by
          change ((Complex.I * t) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) = _
          simp only [Complex.ofReal_pow, Complex.ofReal_mul]; ring)
  rw [show charFun μ t - charFunTaylorPoly μ 2 t =
      ∫ x : ℝ, (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range 3, (Complex.I * ((t * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) ∂μ by
    rw [integral_sub hexp_int (integrable_finsetSum _ hterm_int), integral_finsetSum _ hterm_int,
      charFun_apply_real, charFunTaylorPoly_def]
    congr 1
    · exact integral_congr_ae (ae_of_all _ fun _ ↦ congrArg Complex.exp (by push_cast; ring))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (fun x : ℝ ↦ (Complex.I * ((t * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) =
        fun x : ℝ ↦ ((Complex.I * t) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) by
          ext x; simp only [Complex.ofReal_pow, Complex.ofReal_mul]; ring,
        integral_const_mul, integral_complex_ofReal]]
  refine (norm_integral_le_of_norm_le (hint.const_mul _) (ae_of_all _ fun x ↦ ?_)).trans_eq
    (integral_const_mul _ _)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat]
  rw [show (Complex.I * ((t * x : ℝ) : ℂ)) ^ 2 = -(((t * x : ℝ) : ℂ) ^ 2) by
    rw [mul_pow, Complex.I_sq]; ring,
    show (1 : ℂ) + Complex.I * ((t * x : ℝ) : ℂ) + -(((t * x : ℝ) : ℂ) ^ 2) / 2 =
      1 + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2 by ring]
  exact (norm_exp_I_mul_sub_quadratic_le_abs_rpow hδ0 hδ1 (t * x)).trans_eq
    (by rw [abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg x)])

/-- **Feller's symmetrized `(2 + δ)` characteristic modulus bound**: for a centered probability
measure `μ` on `ℝ`, `δ ∈ [0, 1]`, and `Integrable (fun x ↦ |x| ^ (2 + δ)) μ`, every `t : ℝ`
satisfies
`‖charFun μ t‖ ≤ exp (-(t ^ 2 * (∫ x, x ^ 2 ∂μ) / 2) + 2 * |t| ^ (2 + δ) * ∫ x, |x| ^ (2 + δ) ∂μ)`.
-/
theorem norm_charFun_le_exp_rpow_of_integral_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ (2 + δ)) μ) (hmean : ∫ x : ℝ, x ∂μ = 0) (t : ℝ) :
    ‖charFun μ t‖ ≤ Real.exp (-(t ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ) / 2) +
      2 * |t| ^ (2 + δ) * ∫ x : ℝ, |x| ^ (2 + δ) ∂μ) := by
  have hx1 : Integrable (fun x : ℝ ↦ x) μ := by
    simpa only [pow_one, id_eq] using integrable_pow_of_integrable_abs_rpow (k := 1)
      (by push_cast; linarith) aestronglyMeasurable_id hint
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    simpa only [id_eq] using integrable_pow_of_integrable_abs_rpow (k := 2)
      (by push_cast; linarith) aestronglyMeasurable_id hint
  have hnorm_sq : ‖charFun μ t‖ ^ 2 = ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) := by
    have hcexp_int : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (((t * (p.1 - p.2) : ℝ) : ℂ) * Complex.I)) (μ.prod μ) :=
      Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    have hprod : ((‖charFun μ t‖ ^ 2 : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ, Complex.exp (((t * (p.1 - p.2) : ℝ) : ℂ) * Complex.I) ∂(μ.prod μ) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← charFun_neg, charFun_apply_real,
        charFun_apply_real, ← integral_prod_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring)
    have hre := congrArg RCLike.re hprod; rw [← integral_re hcexp_int] at hre
    change ‖charFun μ t‖ ^ 2 = _ at hre
    exact hre.trans <| integral_congr_ae <| ae_of_all _ fun p ↦ by
      change (Complex.exp (((t * (p.1 - p.2) : ℝ) : ℂ) * Complex.I)).re = _
      rw [Complex.exp_ofReal_mul_I_re]
  have hp_cos : Integrable (fun p : ℝ × ℝ ↦ Real.cos (t * (p.1 - p.2))) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hp_diff_sq : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μ.prod μ) :=
    (((hx2.comp_fst μ).add (hx2.comp_snd μ)).sub ((hx1.mul_prod hx1).const_mul 2)).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
  have hcos_int_le : ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) ≤
      1 - t ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ) + 4 * |t| ^ (2 + δ) * ∫ x : ℝ, |x| ^ (2 + δ) ∂μ := by
    let g1 (p : ℝ × ℝ) : ℝ := 1 - (t ^ 2 / 2) * (p.1 - p.2) ^ 2
    let g2 (p : ℝ × ℝ) : ℝ := (2 * |t| ^ (2 + δ)) * (|p.1| ^ (2 + δ) + |p.2| ^ (2 + δ))
    have hg1 : Integrable g1 (μ.prod μ) := (integrable_const 1).sub (hp_diff_sq.const_mul _)
    have hg2 : Integrable g2 (μ.prod μ) := ((hint.comp_fst μ).add (hint.comp_snd μ)).const_mul _
    have hmono : ∫ p, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) ≤ ∫ p, (g1 p + g2 p) ∂(μ.prod μ) :=
      integral_mono hp_cos (hg1.add hg2) fun p ↦ by
        dsimp only [Pi.add_apply, g1, g2]
        have hc := cos_le_one_sub_sq_div_two_add_half_abs_rpow hδ0 hδ1 (t * (p.1 - p.2))
        rw [mul_pow, abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg _)] at hc
        linarith [mul_le_mul_of_nonneg_left (abs_sub_rpow_le_four_mul_add hδ0 hδ1 p.1 p.2)
          (by positivity : 0 ≤ (1 / 2 : ℝ) * |t| ^ (2 + δ))]
    have hint_diff_sq : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(μ.prod μ) = 2 * ∫ x : ℝ, x ^ 2 ∂μ := by
      simp_rw [show ∀ p : ℝ × ℝ, (p.1 - p.2) ^ 2 = (p.1 ^ 2 + p.2 ^ 2) - 2 * (p.1 * p.2)
        from fun _ ↦ by ring]
      have hsub1 : ∫ p : ℝ × ℝ, ((p.1 ^ 2 + p.2 ^ 2) - 2 * (p.1 * p.2)) ∂(μ.prod μ) =
          (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ∂(μ.prod μ)) -
            ∫ p : ℝ × ℝ, 2 * (p.1 * p.2) ∂(μ.prod μ) :=
        integral_sub ((hx2.comp_fst μ).add (hx2.comp_snd μ)) ((hx1.mul_prod hx1).const_mul 2)
      rw [hsub1, integral_add (hx2.comp_fst μ) (hx2.comp_snd μ), integral_const_mul,
        show ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(μ.prod μ) = ∫ x : ℝ, x ^ 2 ∂μ by
          simpa using integral_prod_mul (μ := μ) (ν := μ) (f := fun x ↦ x ^ 2) (g := fun _ ↦ 1),
        show ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ.prod μ) = ∫ x : ℝ, x ^ 2 ∂μ by
          simpa using integral_prod_mul (μ := μ) (ν := μ) (f := fun _ ↦ 1) (g := fun x ↦ x ^ 2),
        integral_prod_mul (μ := μ) (ν := μ) (f := fun x ↦ x) (g := fun y ↦ y), hmean]; ring
    have hint_sum_rpow : ∫ p : ℝ × ℝ, (|p.1| ^ (2 + δ) + |p.2| ^ (2 + δ)) ∂(μ.prod μ) =
        2 * ∫ x : ℝ, |x| ^ (2 + δ) ∂μ := by
      rw [integral_add (hint.comp_fst μ) (hint.comp_snd μ),
        show ∫ p : ℝ × ℝ, |p.1| ^ (2 + δ) ∂(μ.prod μ) = ∫ x : ℝ, |x| ^ (2 + δ) ∂μ by
          simpa using integral_prod_mul (μ := μ) (ν := μ)
            (f := fun x ↦ |x| ^ (2 + δ)) (g := fun _ ↦ 1),
        show ∫ p : ℝ × ℝ, |p.2| ^ (2 + δ) ∂(μ.prod μ) = ∫ x : ℝ, |x| ^ (2 + δ) ∂μ by
          simpa using integral_prod_mul (μ := μ) (ν := μ)
            (f := fun _ ↦ 1) (g := fun x ↦ |x| ^ (2 + δ))]; ring
    rw [integral_add hg1 hg2] at hmono
    have hg1_val : ∫ p : ℝ × ℝ, g1 p ∂(μ.prod μ) = 1 - t ^ 2 * ∫ x : ℝ, x ^ 2 ∂μ := by
      dsimp only [g1]; rw [integral_sub (integrable_const 1) (hp_diff_sq.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, hint_diff_sq]; ring
    have hg2_val : ∫ p : ℝ × ℝ, g2 p ∂(μ.prod μ) =
        4 * |t| ^ (2 + δ) * ∫ x : ℝ, |x| ^ (2 + δ) ∂μ := by
      dsimp only [g2]; rw [integral_const_mul, hint_sum_rpow]; ring
    linarith
  refine le_of_sq_le_sq ?_ (Real.exp_nonneg _)
  rw [← exp_natCast_mul, Nat.cast_ofNat]
  refine (hnorm_sq.trans_le hcos_int_le).trans ?_
  let u := -(t ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ)) + 4 * |t| ^ (2 + δ) * ∫ x : ℝ, |x| ^ (2 + δ) ∂μ
  rw [show 1 - t ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ) + 4 * |t| ^ (2 + δ) * ∫ x : ℝ, |x| ^ (2 + δ) ∂μ =
    u + 1 by dsimp [u]; ring,
    ← show u = 2 * (-(t ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ) / 2) +
      2 * |t| ^ (2 + δ) * ∫ x : ℝ, |x| ^ (2 + δ) ∂μ) by dsimp [u]; ring]
  exact Real.add_one_le_exp u

/-! ### 2. Quantitative Non-i.i.d. and Standardized i.i.d. Katz–Petrov Berry–Esseen Theorems -/

private lemma intervalIntegral_mul_exp_neg_sq_div_eight_le_kp (T : ℝ) :
    (∫ t in (0 : ℝ)..T, t * Real.exp (-(t ^ 2 / 8))) ≤ 4 ∧
      (∫ t in (0 : ℝ)..T, t ^ 3 * Real.exp (-(t ^ 2 / 8))) ≤ 32 := by
  have hexp_d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 8)))
      (Real.exp (-(t ^ 2 / 8)) * (-(2 * t / 8))) t := by
    convert (((hasDerivAt_pow 2 t).div_const 8).neg).exp using 2; simp
  have hd1 (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ -4 * Real.exp (-(s ^ 2 / 8))) (t * Real.exp (-(t ^ 2 / 8))) t :=
    ((hexp_d t).const_mul (-4)).congr_deriv (by ring)
  have hd3 (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ -4 * (s ^ 2 + 8) * Real.exp (-(s ^ 2 / 8)))
        (t ^ 3 * Real.exp (-(t ^ 2 / 8))) t :=
    ((((hasDerivAt_pow 2 t).add_const 8).const_mul (-4)).mul (hexp_d t)).congr_deriv (by ring)
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd1 t)
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, mul_one]; linarith [Real.exp_pos (-(T ^ 2 / 8))]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd3 t)
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_div,
      neg_zero, Real.exp_zero, mul_one]
    linarith [show 0 ≤ (T ^ 2 + 8) * Real.exp (-(T ^ 2 / 8)) by positivity]

private lemma katz_petrov_constant_calc {L : ℝ} (hL : 0 < L) :
    2 / Real.pi * (40 * L) +
      24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * (1 / (16 * L))) ≤ 96 * L := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (Real.le_sqrt_of_sq_le (by linarith))
  have h1 : 2 / Real.pi * (40 * L) ≤ 80 / 3 * L := by
    rw [show 2 / Real.pi * (40 * L) = 80 * L / Real.pi by ring,
      show 80 / 3 * L = 80 * L / 3 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi3.le
  have hstep1 : 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * (1 / (16 * L))) ≤
      24 * (1 / 2) / (Real.pi * (1 / (16 * L))) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) (by positivity)
  rw [show 24 * (1 / 2) / (Real.pi * (1 / (16 * L))) = 192 * L / Real.pi by
    field_simp [Real.pi_pos.ne', hL.ne']; ring] at hstep1
  linarith [hstep1.trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 192 * L) (by norm_num)
    hpi3.le)]

private lemma rpow_neg_two_add_div_two_eq_inv_sqrt_rpow {B δ : ℝ} (hB : 0 ≤ B) :
    B ^ (-(2 + δ) / 2) = ((√B) ^ (2 + δ))⁻¹ := by
  rw [show -(2 + δ) / 2 = -((1 / 2 : ℝ) * (2 + δ)) by ring, Real.rpow_neg hB,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hB]

private lemma norm_prod_charFun_sub_exp_div_le_rpow
    {ι : Type*} (s : Finset ι) {μY : ι → Measure ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hprob : ∀ j ∈ s, IsProbabilityMeasure (μY j))
    (hint : ∀ j ∈ s, Integrable (fun u : ℝ ↦ |u| ^ (2 + δ)) (μY j))
    (hmean : ∀ j ∈ s, ∫ u : ℝ, u ∂(μY j) = 0)
    (hvar1 : ∑ j ∈ s, ∫ u : ℝ, u ^ 2 ∂(μY j) = 1)
    (hL_lt : ∑ j ∈ s, ∫ u : ℝ, |u| ^ (2 + δ) ∂(μY j) < 1 / 16)
    (hL_pos : 0 < ∑ j ∈ s, ∫ u : ℝ, |u| ^ (2 + δ) ∂(μY j)) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) (1 / (16 * ∑ j ∈ s, ∫ u : ℝ, |u| ^ (2 + δ) ∂(μY j)))) :
    ‖(∏ j ∈ s, charFun (μY j) t) - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
      (∑ j ∈ s, ∫ u : ℝ, |u| ^ (2 + δ) ∂(μY j)) *
        (t + (9 / 8 : ℝ) * t ^ 3) * Real.exp (-(t ^ 2 / 8)) := by
  classical
  let τ (j : ι) : ℝ := √(∫ u : ℝ, u ^ 2 ∂(μY j))
  let γ (j : ι) : ℝ := ∫ u : ℝ, |u| ^ (2 + δ) ∂(μY j)
  let L : ℝ := ∑ j ∈ s, γ j
  have hγ_nn (j : ι) : 0 ≤ γ j := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hτ_nn (j : ι) : 0 ≤ τ j := Real.sqrt_nonneg _
  have hτ_sq (j : ι) : τ j ^ 2 = ∫ u, u ^ 2 ∂(μY j) :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hτ_rpow_le (j : ι) (hj : j ∈ s) : τ j ^ (2 + δ) ≤ γ j := by
    have := hprob j hj; exact rpow_sqrt_integral_sq_le_integral_abs_rpow hδ0.le (hint j hj)
  have hτ_lt_half (k : ι) (hk : k ∈ s) : τ k < 1 / 2 := by
    have hhalf_ge := Real.rpow_le_rpow_of_exponent_ge (x := 1 / 2) (by norm_num) (by norm_num)
      (by linarith : 2 + δ ≤ 3)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hhalf_ge
    have hlt : τ k ^ (2 + δ) < (1 / 2 : ℝ) ^ (2 + δ) :=
      (hτ_rpow_le k hk).trans_lt ((Finset.single_le_sum (fun j _ ↦ hγ_nn j) hk).trans_lt
        (hL_lt.trans_le (by linarith [hhalf_ge])))
    by_contra hge
    exact not_le_of_gt hlt (Real.rpow_le_rpow (by norm_num) (not_lt.mp hge) (by linarith))
  have hτ4_le (k : ι) (hk : k ∈ s) : τ k ^ 4 ≤ γ k := by
    rcases (hτ_nn k).eq_or_lt with hτ0 | hτ_pos
    · rw [← hτ0, zero_pow (by omega)]; exact hγ_nn k
    · have hle1 := Real.rpow_le_one hτ_pos.le (by linarith [hτ_lt_half k hk])
        (by linarith : 0 ≤ 2 - δ)
      rw [show τ k ^ 4 = τ k ^ (2 - δ) * τ k ^ (2 + δ) by
        rw [← Real.rpow_add hτ_pos, show 2 - δ + (2 + δ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg hτ_pos.le _) hle1).trans (hτ_rpow_le k hk)
  have hsum_neg_sq : (∑ j ∈ s, -(t ^ 2 * τ j ^ 2 / 2)) = -(t ^ 2 / 2) := by
    rw [show (∑ j ∈ s, -(t ^ 2 * τ j ^ 2 / 2)) = -(t ^ 2 / 2) * ∑ j ∈ s, τ j ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp_rw [hτ_sq]; rw [hvar1, mul_one]
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ 1 / (16 * L) := ht.2
  let a (j : ι) : ℂ := charFun (μY j) t
  let b (j : ι) : ℂ := ((Real.exp (-(t ^ 2 * τ j ^ 2 / 2)) : ℝ) : ℂ)
  let M (j : ι) : ℝ := Real.exp (-(t ^ 2 * τ j ^ 2 / 2) + 2 * t ^ (2 + δ) * γ j)
  have ha_le (j : ι) (hj : j ∈ s) : ‖a j‖ ≤ M j := by
    have := hprob j hj
    have hfell := norm_charFun_le_exp_rpow_of_integral_eq_zero hδ0.le hδ1 (hint j hj) (hmean j hj) t
    rwa [← hτ_sq j, abs_of_pos ht_pos] at hfell
  have hb_le (j : ι) : ‖b j‖ ≤ M j := by
    dsimp only [b, M]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hnn : 0 ≤ 2 * t ^ (2 + δ) * γ j :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht_pos.le _)) (hγ_nn j)
    exact Real.exp_le_exp.mpr (by linarith)
  have htL : 2 * t ^ δ * L ≤ 1 / 8 := by
    rcases le_or_gt t 1 with ht1 | ht1
    · linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one ht_pos.le ht1 hδ0.le) (by norm_num : (0 : ℝ) ≤ 2)) hL_pos.le]
    · have htδ : t ^ δ ≤ t := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1.le hδ1
      calc 2 * t ^ δ * L
          ≤ 2 * t * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htδ (by norm_num)) hL_pos.le
        _ ≤ 2 * (1 / (16 * L)) * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le (by norm_num)) hL_pos.le
        _ = (1 / 8 : ℝ) * (L * L⁻¹) := by ring
        _ = 1 / 8 := by rw [mul_inv_cancel₀ hL_pos.ne', mul_one]
  have hM_erase (k : ι) (hk : k ∈ s) :
      ∏ j ∈ s.erase k, M j ≤ Real.exp (-(t ^ 2 / 8)) := by
    rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
    have herase_add : (∑ j ∈ s.erase k, (-(t ^ 2 * τ j ^ 2 / 2) + 2 * t ^ (2 + δ) * γ j)) +
        (-(t ^ 2 * τ k ^ 2 / 2) + 2 * t ^ (2 + δ) * γ k) = -(t ^ 2 / 2) + 2 * t ^ (2 + δ) * L := by
      rw [Finset.sum_erase_add _ _ hk, Finset.sum_add_distrib, hsum_neg_sq, ← Finset.mul_sum]
    have hτ_sq_le : τ k ^ 2 ≤ 1 / 4 := by nlinarith [hτ_lt_half k hk, hτ_nn k]
    have h1 : -(t ^ 2 * (1 - τ k ^ 2) / 2) ≤ -(t ^ 2 / 4) := by
      nlinarith [mul_le_mul_of_nonneg_left hτ_sq_le (sq_nonneg t)]
    have h2 : 2 * t ^ (2 + δ) * (L - γ k) ≤ t ^ 2 / 8 := by
      calc 2 * t ^ (2 + δ) * (L - γ k)
          ≤ 2 * t ^ (2 + δ) * L :=
            mul_le_mul_of_nonneg_left (by linarith [hγ_nn k])
              (mul_nonneg (by norm_num) (Real.rpow_nonneg ht_pos.le _))
        _ = t ^ 2 * (2 * t ^ δ * L) := by rw [Real.rpow_add ht_pos, Real.rpow_two]; ring
        _ ≤ t ^ 2 / 8 := by nlinarith [mul_le_mul_of_nonneg_left htL (sq_nonneg t)]
    linarith
  have hab_diff (k : ι) (hk : k ∈ s) : ‖a k - b k‖ ≤ (t ^ (2 + δ) + t ^ 4 / 8) * γ k := by
    have := hprob k hk
    have hpoly_eq : charFunTaylorPoly (μY k) 2 t = ((1 - t ^ 2 * τ k ^ 2 / 2 : ℝ) : ℂ) := by
      rw [charFunTaylorPoly_succ, charFunTaylorPoly_succ, charFunTaylorPoly_zero_left]
      simp only [zero_add, pow_one, hmean k hk, probReal_univ, Complex.ofReal_one,
        Complex.ofReal_zero, mul_zero, add_zero, show 1 + 1 = 2 from rfl, ← hτ_sq k,
        Nat.factorial_two, Nat.cast_ofNat]
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hrem1 : ‖a k - ((1 - t ^ 2 * τ k ^ 2 / 2 : ℝ) : ℂ)‖ ≤ t ^ (2 + δ) * γ k := by
      rw [← hpoly_eq]
      exact (norm_charFun_sub_charFunTaylorPoly_two_le_rpow hδ0.le hδ1 (hint k hk) t).trans_eq
        (by rw [abs_of_pos ht_pos])
    have hrem2 : ‖((1 - t ^ 2 * τ k ^ 2 / 2 : ℝ) : ℂ) - b k‖ ≤ t ^ 4 / 8 * γ k := by
      dsimp only [b]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_one_sub_sub_exp_neg_le (w := t ^ 2 * τ k ^ 2 / 2) (by positivity)).trans ?_
      simpa only [show (t ^ 2 * τ k ^ 2 / 2) ^ 2 / 2 = t ^ 4 / 8 * τ k ^ 4 by ring] using
        mul_le_mul_of_nonneg_left (hτ4_le k hk) (by positivity : 0 ≤ t ^ 4 / 8)
    rw [show a k - b k = (a k - ((1 - t ^ 2 * τ k ^ 2 / 2 : ℝ) : ℂ)) +
      (((1 - t ^ 2 * τ k ^ 2 / 2 : ℝ) : ℂ) - b k) by ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hexp_prod : Complex.exp (-(t ^ 2 / 2)) = ∏ j ∈ s, b j := by
    dsimp only [b]; rw [← Complex.ofReal_prod, ← Real.exp_sum, hsum_neg_sq, Complex.ofReal_exp]
    push_cast; rfl
  rw [div_le_iff₀ ht_pos, hexp_prod]
  have hsum_step : (∑ k ∈ s, (∏ j ∈ s.erase k, M j) * ‖a k - b k‖) ≤
      Real.exp (-(t ^ 2 / 8)) * (t ^ (2 + δ) + t ^ 4 / 8) * L := by
    refine (Finset.sum_le_sum fun k hk ↦ mul_le_mul (hM_erase k hk) (hab_diff k hk)
      (norm_nonneg _) (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [L]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have ht1δ : t ^ (1 + δ) ≤ t + t ^ 3 := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have hle := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by linarith : (1 : ℝ) ≤ 1 + δ)
      rw [Real.rpow_one] at hle; linarith [pow_pos ht_pos 3]
    · have hle := Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith : 1 + δ ≤ 3)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle; linarith
  have hpoly_le : t ^ (2 + δ) + t ^ 4 / 8 ≤ (t + (9 / 8 : ℝ) * t ^ 3) * t := by
    rw [show 2 + δ = 1 + (1 + δ) by ring, Real.rpow_add ht_pos, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left ht1δ ht_pos.le]
  calc ‖(∏ j ∈ s, charFun (μY j) t) - ∏ j ∈ s, b j‖
      ≤ ∑ k ∈ s, (∏ j ∈ s.erase k, M j) * ‖a k - b k‖ :=
        norm_prod_sub_prod_le_sum_erase s ha_le (fun j _ ↦ hb_le j)
    _ ≤ Real.exp (-(t ^ 2 / 8)) * (t ^ (2 + δ) + t ^ 4 / 8) * L := hsum_step
    _ ≤ Real.exp (-(t ^ 2 / 8)) * ((t + (9 / 8 : ℝ) * t ^ 3) * t) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly_le (Real.exp_nonneg _))
          hL_pos.le
    _ = L * (t + (9 / 8 : ℝ) * t ^ 3) * Real.exp (-(t ^ 2 / 8)) * t := by ring

private lemma abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_of_sum_sq_eq_one_rpow
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Finset ι) {Y : ι → Ω → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hind : iIndepFun (s.restrict Y) P)
    (haem : ∀ j ∈ s, AEMeasurable (Y j) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |Y j ω| ^ (2 + δ)) P)
    (hmean : ∀ j ∈ s, ∫ ω, Y j ω ∂P = 0)
    (hvar1 : ∑ j ∈ s, ∫ ω, Y j ω ^ 2 ∂P = 1) (x : ℝ) :
    |P.real {ω | ∑ j ∈ s, Y j ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
      96 * ∑ j ∈ s, ∫ ω, |Y j ω| ^ (2 + δ) ∂P := by
  let μY (j : ι) : Measure ℝ := P.map (Y j)
  let S (ω : Ω) : ℝ := ∑ j ∈ s, Y j ω
  have hS_aem : AEMeasurable S P := Finset.aemeasurable_fun_sum s haem
  let μS : Measure ℝ := P.map S
  have hμS_prob := (Measure.isProbabilityMeasure_map_iff hS_aem).mpr inferInstance
  have hcdf_S : P.real {ω | S ω ≤ x} = cdf μS x := (Measure.cdf_map P S hS_aem x).symm
  rw [hcdf_S]
  have hpow_meas : Measurable (fun u : ℝ ↦ |u| ^ (2 + δ)) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable
  have hμY_prob (j : ι) (hj : j ∈ s) :=
    (Measure.isProbabilityMeasure_map_iff (haem j hj)).mpr inferInstance
  have hμY_int (j : ι) (hj : j ∈ s) : Integrable (fun u : ℝ ↦ |u| ^ (2 + δ)) (μY j) :=
    (integrable_map_measure hpow_meas.aestronglyMeasurable (haem j hj)).mpr (hint j hj)
  have hμY_mean (j : ι) (hj : j ∈ s) : ∫ u : ℝ, u ∂(μY j) = 0 :=
    (integral_map (haem j hj) (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable).trans
      (hmean j hj)
  have hμY_var1 : ∑ j ∈ s, ∫ u : ℝ, u ^ 2 ∂(μY j) = 1 := by
    rw [Finset.sum_congr rfl fun j hj ↦
      integral_map (haem j hj) (f := fun u : ℝ ↦ u ^ 2)
        (measurable_id.pow_const 2).aestronglyMeasurable, hvar1]
  let L : ℝ := ∑ j ∈ s, ∫ u : ℝ, |u| ^ (2 + δ) ∂(μY j)
  have hL_eq : L = ∑ j ∈ s, ∫ ω, |Y j ω| ^ (2 + δ) ∂P := Finset.sum_congr rfl fun j hj ↦
    integral_map (haem j hj) hpow_meas.aestronglyMeasurable
  rw [← hL_eq]
  rcases le_or_gt (1 / 16 : ℝ) L with hL_ge | hL_lt
  · have habs_le : |cdf μS x - cdf (gaussianReal 0 1) x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [cdf_nonneg μS x, cdf_le_one (gaussianReal 0 1) x],
        by linarith [cdf_le_one μS x, cdf_nonneg (gaussianReal 0 1) x]⟩
    linarith
  have hL_pos : 0 < L := by
    by_contra hle
    have hγ_nn : ∀ j ∈ s, 0 ≤ ∫ u : ℝ, |u| ^ (2 + δ) ∂(μY j) :=
      fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hL0 : L = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg hγ_nn)
    have hsq0 : ∀ j ∈ s, ∫ u : ℝ, u ^ 2 ∂(μY j) = 0 := fun j hj ↦ by
      have := hμY_prob j hj
      have hr : (√(∫ u : ℝ, u ^ 2 ∂(μY j))) ^ (2 + δ) ≤ 0 :=
        (rpow_sqrt_integral_sq_le_integral_abs_rpow hδ0.le (hμY_int j hj)).trans
          ((Finset.single_le_sum hγ_nn hj).trans_eq hL0)
      have h0 : √(∫ u : ℝ, u ^ 2 ∂(μY j)) = 0 := le_antisymm (by
        by_contra hpos
        exact not_lt_of_ge hr (Real.rpow_pos_of_pos (lt_of_not_ge hpos) (2 + δ)))
        (Real.sqrt_nonneg _)
      rw [← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), h0, sq, zero_mul]
    linarith [Finset.sum_eq_zero hsq0]
  let T : ℝ := 1 / (16 * L)
  have hT_pos : 0 < T := by positivity
  have hquot_le : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
        L * (t + (9 / 8 : ℝ) * t ^ 3) * Real.exp (-(t ^ 2 / 8)) := fun t ht ↦ by
    have h := hind.charFun_map_fun_finsetSum_eq_prod haem
    rw [show charFun μS t = ∏ j ∈ s, charFun (μY j) t by
      simpa only [S, μS, μY, Finset.prod_apply] using congrFun h t]
    exact norm_prod_charFun_sub_exp_div_le_rpow s hδ0 hδ1 hμY_prob hμY_int hμY_mean hμY_var1
      hL_lt hL_pos ht
  let g_dom (t : ℝ) : ℝ := L * (t + (9 / 8 : ℝ) * t ^ 3) * Real.exp (-(t ^ 2 / 8))
  have hg_cont : Continuous g_dom := by fun_prop
  have hint_Ioc : IntegrableOn
      (fun t : ℝ ↦ ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) (Set.Ioc 0 T) := by
    refine hg_cont.integrableOn_Ioc.mono'
      ((((measurable_charFun.sub (by fun_prop)).norm).div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]
    exact hquot_le t ht
  have hesseen := abs_cdf_sub_cdf_gaussianReal_zero_one_le_interval μS hT_pos
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mpr hint_Ioc) x
  have hint_le_40L : (∫ t in (0 : ℝ)..T, ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) ≤
      40 * L := by
    have hmono : (∫ t in (0 : ℝ)..T, ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) ≤
        ∫ t in (0 : ℝ)..T, g_dom t := by
      rw [intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le]
      exact setIntegral_mono_on hint_Ioc hg_cont.integrableOn_Ioc measurableSet_Ioc hquot_le
    refine hmono.trans ?_
    rw [show g_dom = fun t : ℝ ↦ L * (t * Real.exp (-(t ^ 2 / 8))) +
        (9 * L / 8) * (t ^ 3 * Real.exp (-(t ^ 2 / 8))) by ext t; dsimp [g_dom]; ring,
      intervalIntegral.integral_add
        (((by fun_prop : Continuous _).intervalIntegrable 0 T).const_mul _)
        (((by fun_prop : Continuous _).intervalIntegrable 0 T).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    obtain ⟨hi1, hi3⟩ := intervalIntegral_mul_exp_neg_sq_div_eight_le_kp T
    linarith [mul_le_mul_of_nonneg_left hi1 hL_pos.le,
      mul_le_mul_of_nonneg_left hi3 (by positivity : 0 ≤ 9 * L / 8)]
  exact (hesseen.trans (add_le_add (mul_le_mul_of_nonneg_left hint_le_40L (by positivity))
    le_rfl)).trans (katz_petrov_constant_calc hL_pos)

/-- **Non-i.i.d. Katz–Petrov `(2 + δ)` Berry–Esseen inequality on a finite index set (pointwise
form)**: for `δ ∈ (0, 1]` and mutually independent centered `P`-a.e. measurable real random
variables `(X j)_{j ∈ s}` on `(Ω, P)` with `Integrable (fun ω ↦ |X j ω| ^ (2 + δ)) P` and positive
total variance `B = ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P > 0`, every `x : ℝ` satisfies
`|P.real {(√B)⁻¹ * ∑ j ∈ s, X j ω ≤ x} - Φ(x)| ≤
  96 * B ^ (-(2 + δ) / 2) * ∑ j ∈ s, ∫ |X j| ^ (2 + δ) ∂P`. -/
theorem abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Finset ι) {X : ι → Ω → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ (2 + δ)) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) (x : ℝ) :
    |P.real {ω | (√(∑ j ∈ s, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ * ∑ j ∈ s, X j ω ≤ x} -
        cdf (gaussianReal 0 1) x| ≤
      96 * (∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) ^ (-(2 + δ) / 2) *
        ∑ j ∈ s, ∫ ω, |X j ω| ^ (2 + δ) ∂P := by
  let B : ℝ := ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P
  have hsqrtB_pos : 0 < √B := Real.sqrt_pos.mpr hB
  let Y : ι → Ω → ℝ := fun j ω ↦ (√B)⁻¹ * X j ω
  have hY_rpow_eq (j : ι) :
      (fun ω ↦ |Y j ω| ^ (2 + δ)) = fun ω ↦ ((√B) ^ (2 + δ))⁻¹ * |X j ω| ^ (2 + δ) := by
    ext ω; dsimp [Y]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrtB_pos),
      Real.mul_rpow (inv_nonneg.mpr hsqrtB_pos.le) (abs_nonneg _), Real.inv_rpow hsqrtB_pos.le]
  have hY_var1 : ∑ j ∈ s, ∫ ω, Y j ω ^ 2 ∂P = 1 := by
    have hterm : ∀ j ∈ s, ∫ ω, Y j ω ^ 2 ∂P = B⁻¹ * ∫ ω, X j ω ^ 2 ∂P := fun j _ ↦ by
      rw [show (fun ω ↦ Y j ω ^ 2) = fun ω ↦ B⁻¹ * X j ω ^ 2 by
        ext ω; dsimp [Y]; rw [mul_pow, inv_pow, Real.sq_sqrt hB.le], integral_const_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; exact inv_mul_cancel₀ hB.ne'
  have hY_mean (j : ι) (hj : j ∈ s) : ∫ ω, Y j ω ∂P = 0 := by
    dsimp [Y]; rw [integral_const_mul, hmean j hj, mul_zero]
  have hindY : iIndepFun (s.restrict Y) P :=
    hind.comp (fun _ : s ↦ fun u : ℝ ↦ (√B)⁻¹ * u) (fun _ ↦ measurable_const_mul _)
  have hcore := abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_of_sum_sq_eq_one_rpow
    (Y := Y) s hδ0 hδ1 hindY (fun j hj ↦ (hX j hj).const_mul (√B)⁻¹)
    (fun j hj ↦ (hY_rpow_eq j).symm ▸ (hint j hj).const_mul _) hY_mean hY_var1 x
  have hset_eq : {ω | (√(∑ j ∈ s, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ * ∑ j ∈ s, X j ω ≤ x} =
      {ω | ∑ j ∈ s, Y j ω ≤ x} := by
    ext ω; simp only [Set.mem_ofPred_eq, B, Y, Finset.mul_sum]
  have hrhs_Y : (∑ j ∈ s, ∫ ω, |Y j ω| ^ (2 + δ) ∂P) =
      B ^ (-(2 + δ) / 2) * ∑ j ∈ s, ∫ ω, |X j ω| ^ (2 + δ) ∂P := by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hY_rpow_eq j, integral_const_mul],
      ← Finset.mul_sum, rpow_neg_two_add_div_two_eq_inv_sqrt_rpow hB.le]
  rw [hset_eq]; exact hcore.trans_eq (by rw [hrhs_Y]; dsimp [B]; ring)

/-- **Non-i.i.d. Katz–Petrov `(2 + δ)` Berry–Esseen inequality on a finite index set
(`(√B) ^ (2 + δ)` division form)**: Kolmogorov `sSup` quotient counterpart of
`ProbabilityTheory.abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow`. -/
theorem sSup_abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow_div
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Finset ι) {X : ι → Ω → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ (2 + δ)) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√(∑ j ∈ s, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ * ∑ j ∈ s, X j ω ≤ x} -
          cdf (gaussianReal 0 1) x|) ≤
      96 * (∑ j ∈ s, ∫ ω, |X j ω| ^ (2 + δ) ∂P) /
        (√(∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P)) ^ (2 + δ) :=
  (csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨x, rfl⟩
    exact abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow s hδ0 hδ1 hX hind hint hmean
      hB x)).trans_eq (by rw [rpow_neg_two_add_div_two_eq_inv_sqrt_rpow hB.le]; ring)

/-- **Non-i.i.d. Katz–Petrov `(2 + δ)` Berry–Esseen inequality (pointwise form)**: for `δ ∈ (0, 1]`
and mutually independent centered `P`-a.e. measurable real random variables `X 0, ..., X (n - 1)`
on `(Ω, P)` with `Integrable (fun ω ↦ |X j ω| ^ (2 + δ)) P` and positive total variance
`B = ∑ j < n, ∫ ω, X j ω ^ 2 ∂P > 0`, every `x : ℝ` satisfies
`|P.real {(√B)⁻¹ * ∑ j < n, X j ω ≤ x} - Φ(x)| ≤
  96 * B ^ (-(2 + δ) / 2) * ∑ j < n, ∫ |X j| ^ (2 + δ) ∂P`. -/
theorem abs_measureReal_sum_le_sub_cdf_gaussianReal_le_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ (2 + δ)) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) (x : ℝ) :
    |P.real {ω | (√(∑ j ∈ Finset.range n, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
        ∑ j ∈ Finset.range n, X j ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
      96 * (∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) ^ (-(2 + δ) / 2) *
        ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ (2 + δ) ∂P :=
  abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow (Finset.range n) hδ0 hδ1
    (fun j hj ↦ hX j (Finset.mem_range.mp hj)) hind
    (fun j hj ↦ hint j (Finset.mem_range.mp hj))
    (fun j hj ↦ hmean j (Finset.mem_range.mp hj)) hB x

/-- **Non-i.i.d. Katz–Petrov `(2 + δ)` Berry–Esseen inequality (Kolmogorov `sSup` form)**: supremum
counterpart of `ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le_rpow` over
`x : ℝ`. -/
theorem sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ (2 + δ)) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√(∑ j ∈ Finset.range n, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
          ∑ j ∈ Finset.range n, X j ω ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      96 * (∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) ^ (-(2 + δ) / 2) *
        ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ (2 + δ) ∂P :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩
    exact abs_measureReal_sum_le_sub_cdf_gaussianReal_le_rpow hδ0 hδ1 hX hind hint hmean hB x

/-- **Non-i.i.d. Katz–Petrov `(2 + δ)` Berry–Esseen inequality (`(√B) ^ (2 + δ)` division form)**:
equivalent division presentation of
`ProbabilityTheory.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_rpow`. -/
theorem sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_rpow_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ (2 + δ)) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√(∑ j ∈ Finset.range n, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
          ∑ j ∈ Finset.range n, X j ω ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      96 * (∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ (2 + δ) ∂P) /
        (√(∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P)) ^ (2 + δ) :=
  sSup_abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow_div (Finset.range n) hδ0 hδ1
    (fun j hj ↦ hX j (Finset.mem_range.mp hj)) hind
    (fun j hj ↦ hint j (Finset.mem_range.mp hj))
    (fun j hj ↦ hmean j (Finset.mem_range.mp hj)) hB

private lemma sSup_abs_measureReal_iid_finset_sum_sub_cdf_gaussianReal_le_rpow
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (s : Finset ι) (hs : s.Nonempty) {Y : ι → Ω → ℝ} {Y₀ : Ω₀ → ℝ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hind : iIndepFun (s.restrict Y) P)
    (hident : ∀ j ∈ s, IdentDistrib (Y j) Y₀ P P₀)
    (hint : Integrable (fun ω ↦ |Y₀ ω| ^ (2 + δ)) P₀)
    (hvar : 0 < Var[Y₀; P₀]) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[Y₀; P₀] * √(s.card : ℝ))⁻¹ *
          ∑ j ∈ s, (Y j ω - P₀[Y₀]) ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      96 * (∫ ω, |Y₀ ω - P₀[Y₀]| ^ (2 + δ) ∂P₀) /
        ((√Var[Y₀; P₀]) ^ (2 + δ) * (s.card : ℝ) ^ (δ / 2)) := by
  let μ0 : ℝ := P₀[Y₀]
  let ξ : ι → Ω → ℝ := fun j ω ↦ Y j ω - μ0
  let ξ₀ : Ω₀ → ℝ := fun ω ↦ Y₀ ω - μ0
  obtain ⟨j₀, hj₀⟩ := hs
  have hY₀_aem : AEMeasurable Y₀ P₀ := (hident j₀ hj₀).aemeasurable_snd
  have hY₀_int1 : Integrable Y₀ P₀ := by
    simpa only [pow_one] using integrable_pow_of_integrable_abs_rpow (k := 1)
      (by push_cast; linarith) hY₀_aem.aestronglyMeasurable hint
  have hpow_meas : Measurable (fun y : ℝ ↦ |y| ^ (2 + δ)) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable
  have hident_ξ (j : ι) (hj : j ∈ s) : IdentDistrib (ξ j) ξ₀ P P₀ :=
    (hident j hj).comp (measurable_sub_const μ0)
  have hξ₀_int : Integrable (fun ω ↦ |ξ₀ ω| ^ (2 + δ)) P₀ :=
    ((hint.add (integrable_const (|μ0| ^ (2 + δ)))).const_mul 4).mono'
      (hpow_meas.comp_aemeasurable (hY₀_aem.sub_const μ0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ξ₀]
        exact abs_sub_rpow_le_four_mul_add hδ0.le hδ1 (Y₀ ω) μ0)
  have hξ_int (j : ι) (hj : j ∈ s) : Integrable (fun ω ↦ |ξ j ω| ^ (2 + δ)) P :=
    ((hident_ξ j hj).comp hpow_meas).integrable_iff.mpr hξ₀_int
  have hξ_mean (j : ι) (hj : j ∈ s) : ∫ ω, ξ j ω ∂P = 0 := by
    rw [(hident_ξ j hj).integral_eq]; dsimp [ξ₀, μ0]
    rw [integral_sub hY₀_int1 (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hξ_sq (j : ι) (hj : j ∈ s) : ∫ ω, ξ j ω ^ 2 ∂P = Var[Y₀; P₀] :=
    (((hident_ξ j hj).comp (u := fun y : ℝ ↦ y ^ 2)
      (measurable_id.pow_const 2)).integral_eq).trans (variance_eq_integral hY₀_aem).symm
  have hsum_var : ∑ j ∈ s, ∫ ω, ξ j ω ^ 2 ∂P = (s.card : ℝ) * Var[Y₀; P₀] := by
    rw [Finset.sum_congr rfl hξ_sq, Finset.sum_const, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j₀, hj₀⟩)
  have hB_pos : 0 < ∑ j ∈ s, ∫ ω, ξ j ω ^ 2 ∂P := hsum_var.symm ▸ mul_pos hm_pos hvar
  have hsum_rpow : ∑ j ∈ s, ∫ ω, |ξ j ω| ^ (2 + δ) ∂P =
      (s.card : ℝ) * ∫ ω, |Y₀ ω - P₀[Y₀]| ^ (2 + δ) ∂P₀ := by
    rw [Finset.sum_congr rfl fun j hj ↦ (show ∫ ω, |ξ j ω| ^ (2 + δ) ∂P =
      ∫ ω, |Y₀ ω - P₀[Y₀]| ^ (2 + δ) ∂P₀ from ((hident_ξ j hj).comp hpow_meas).integral_eq),
      Finset.sum_const, nsmul_eq_mul]
  have hscale_eq : (√(∑ j ∈ s, ∫ ω', ξ j ω' ^ 2 ∂P))⁻¹ = (√Var[Y₀; P₀] * √(s.card : ℝ))⁻¹ := by
    rw [hsum_var, mul_comm (s.card : ℝ), Real.sqrt_mul hvar.le]
  have hind_ξ : iIndepFun (s.restrict ξ) P :=
    hind.comp (fun _ : s ↦ fun x : ℝ ↦ x - μ0) (fun _ ↦ measurable_sub_const μ0)
  have hbe := sSup_abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow_div (X := ξ) s hδ0
    hδ1 (fun j hj ↦ (hident j hj).aemeasurable_fst.sub_const μ0) hind_ξ hξ_int hξ_mean hB_pos
  have hrange_eq : (Set.range fun x : ℝ ↦
      |P.real {ω | (√Var[Y₀; P₀] * √(s.card : ℝ))⁻¹ *
        ∑ j ∈ s, (Y j ω - P₀[Y₀]) ≤ x} - cdf (gaussianReal 0 1) x|) =
      Set.range fun x : ℝ ↦
        |P.real {ω | (√(∑ j ∈ s, ∫ ω', ξ j ω' ^ 2 ∂P))⁻¹ *
          ∑ j ∈ s, ξ j ω ≤ x} - cdf (gaussianReal 0 1) x| := by congr 1; ext x; rw [hscale_eq]
  rw [hrange_eq]; refine hbe.trans_eq ?_
  have hsqrt_m_rpow : (√(s.card : ℝ)) ^ (2 + δ) = (s.card : ℝ) * (s.card : ℝ) ^ (δ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le,
      show (1 / 2 : ℝ) * (2 + δ) = 1 + δ / 2 by ring, Real.rpow_add hm_pos, Real.rpow_one]
  rw [hsum_rpow, hsum_var, Real.sqrt_mul hm_pos.le,
    Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsqrt_m_rpow]
  have hsqv_ne : (√Var[Y₀; P₀]) ^ (2 + δ) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hvar) _).ne'
  have hmδ_ne : (s.card : ℝ) ^ (δ / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  field_simp [hsqv_ne, hmδ_ne, hm_pos.ne']

/-- **Standardized i.i.d. Katz–Petrov `(2 + δ)` Berry–Esseen rate (sequence form)**: for
`δ ∈ (0, 1]`, mutually independent, identically distributed real random variables `X : ℕ → Ω → ℝ`
on `(Ω, P)` with `Integrable (fun ω ↦ |X 0 ω| ^ (2 + δ)) P`, positive variance `0 < Var[X 0; P]`,
and sample size `1 ≤ n`, the Kolmogorov distance from
`(√Var[X 0; P] * √n)⁻¹ * ∑ j < n, (X j - P[X 0])` to `gaussianReal 0 1` is at most
`96 * E[|X 0 - P[X 0]| ^ (2 + δ)] / ((√Var[X 0; P]) ^ (2 + δ) * n ^ (δ / 2))`. -/
theorem sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ (2 + δ)) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      96 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
        ((√Var[X 0; P]) ^ (2 + δ) * (n : ℝ) ^ (δ / 2)) := by
  simpa only [Finset.card_range] using
    sSup_abs_measureReal_iid_finset_sum_sub_cdf_gaussianReal_le_rpow (Finset.range n)
      (Finset.nonempty_range_iff.mpr (by omega)) hδ0 hδ1 (hind.restrict (Finset.range n))
      (fun j _ ↦ hident j) hint hvar

/-- **Standardized i.i.d. Katz–Petrov `(2 + δ)` Berry–Esseen rate (finite-row `Fin k` form)**: for
`δ ∈ (0, 1]`, row length `1 ≤ k`, mutually independent real random variables `Y : Fin k → Ω → ℝ`
on `(Ω, P)`, and a reference random variable `Y₀ : Ω₀ → ℝ` on `(Ω₀, P₀)` (in particular
`Y₀ = Y ⟨0, hk⟩` on `(Ω, P)`) such that every `Y j` has the same distribution under `P` as `Y₀`
under `P₀`, `Integrable (fun ω ↦ |Y₀ ω| ^ (2 + δ)) P₀`, and `0 < Var[Y₀; P₀]`, the Kolmogorov
distance from `(√Var[Y₀; P₀] * √k)⁻¹ * ∑ j : Fin k, (Y j - P₀[Y₀])` to `gaussianReal 0 1` is at
most `96 * E[|Y₀ - P₀[Y₀]| ^ (2 + δ)] / ((√Var[Y₀; P₀]) ^ (2 + δ) * k ^ (δ / 2))`. -/
theorem sSup_abs_measureReal_iid_fin_sum_sub_cdf_gaussianReal_le_rpow
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {k : ℕ} {Y : Fin k → Ω → ℝ} {Y₀ : Ω₀ → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hind : iIndepFun Y P) (hident : ∀ j : Fin k, IdentDistrib (Y j) Y₀ P P₀)
    (hint : Integrable (fun ω ↦ |Y₀ ω| ^ (2 + δ)) P₀) (hvar : 0 < Var[Y₀; P₀]) (hk : 1 ≤ k) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[Y₀; P₀] * √(k : ℝ))⁻¹ *
          ∑ j : Fin k, (Y j ω - P₀[Y₀]) ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      96 * (∫ ω, |Y₀ ω - P₀[Y₀]| ^ (2 + δ) ∂P₀) /
        ((√Var[Y₀; P₀]) ^ (2 + δ) * (k : ℝ) ^ (δ / 2)) := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    sSup_abs_measureReal_iid_finset_sum_sub_cdf_gaussianReal_le_rpow
      (Finset.univ : Finset (Fin k)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩ hδ0 hδ1
      (hind.restrict Finset.univ) (fun j _ ↦ hident j) hint hvar

/-! ### 3. Fractional-Moment Rademacher and Heavy-Tailed Pareto Witnesses at `δ = 1 / 2` -/

private lemma iid_eval_infinitePi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    (∀ j : ℕ, MeasurePreserving (X j) P ρ) ∧ iIndepFun X P ∧
      (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) := by
  dsimp only
  have hmp (j : ℕ) : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω j)
      (Measure.infinitePi fun _ : ℕ ↦ ρ) ρ := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  exact ⟨hmp, iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x)
    fun _ ↦ measurable_id, fun j ↦ ⟨(measurable_pi_apply j).aemeasurable,
      (measurable_pi_apply 0).aemeasurable, (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩⟩

/-- Active `[Nontrivial]` Rademacher witness at fractional exponent `δ = 1 / 2`: coordinate
projections on `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ rademacherMeasure))` satisfy all hypotheses of
`ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_rpow` with rate
`96 / n ^ (1 / 4)`. -/
theorem exists_katzPetrov_rademacher_witness :
    Nontrivial ℝ ∧
      ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        Integrable (fun ω ↦ |X 0 ω| ^ (2 + (1 / 2 : ℝ))) P ∧ 0 < Var[X 0; P] ∧
        ∀ n : ℕ, 1 ≤ n →
          sSup (Set.range fun x : ℝ ↦
            |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
              ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) ≤
            96 / (n : ℝ) ^ (1 / 4 : ℝ) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  obtain ⟨hmp, hind, hident⟩ := iid_eval_infinitePi ρ
  have hpow_meas : Measurable (fun u : ℝ ↦ |u| ^ (2 + (1 / 2 : ℝ))) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).measurable
  have hint : Integrable (fun ω ↦ |X 0 ω| ^ (2 + (1 / 2 : ℝ))) P :=
    (integrable_map_measure hpow_meas.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp
        ((hmp 0).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hvar_eq : Var[X 0; P] = 1 :=
    (IdentDistrib.variance_eq ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id,
      (hmp 0).map_eq.trans Measure.map_id.symm⟩).trans
      TauCeti.Probability.variance_id_rademacherMeasure
  have hmean_eq : P[X 0] = 0 := by
    have hm := integral_map (μ := P) (φ := X 0) (measurable_pi_apply 0).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hm; exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hrpow_eq : ∫ ω, |X 0 ω - P[X 0]| ^ (2 + (1 / 2 : ℝ)) ∂P = 1 := by
    rw [hmean_eq]; simp only [sub_zero]
    have hc := integral_map (μ := P) (φ := X 0) (measurable_pi_apply 0).aemeasurable
      (f := fun u : ℝ ↦ |u| ^ (2 + (1 / 2 : ℝ))) hpow_meas.aestronglyMeasurable
    rw [(hmp 0).map_eq, TauCeti.Probability.integral_rademacherMeasure] at hc
    exact hc.symm.trans (by norm_num)
  refine ⟨inferInstance, P, X, inferInstance, hind, hident, hint,
    by rw [hvar_eq]; exact zero_lt_one, fun n hn ↦ ?_⟩
  refine (sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_rpow
    (δ := 1 / 2) (by norm_num) (by norm_num) hind hident hint
    (by rw [hvar_eq]; exact zero_lt_one) hn).trans_eq ?_
  rw [hrpow_eq, hvar_eq, Real.sqrt_one, Real.one_rpow, one_mul, mul_one,
    show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]

/-- Active `[Nontrivial]` heavy-tailed Pareto witness at `δ = 1 / 2` proving strict generality
beyond the classical `δ = 1` Berry–Esseen theorem: coordinate projections under
`Measure.infinitePi (fun _ ↦ paretoMeasure 1 (11 / 4))` have finite `(5 / 2)`-th absolute moment
and positive variance (`176 / 147`), satisfy both the sequence and finite-row `Fin k` Katz–Petrov
`O(n ^ (-1 / 4))` bounds, yet have **infinite third absolute moment**
(`¬ Integrable (fun ω ↦ |X 0 ω| ^ 3) P`). -/
theorem exists_katzPetrov_pareto_witness :
    Nontrivial ℝ ∧
      ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        Integrable (fun ω ↦ |X 0 ω| ^ (2 + (1 / 2 : ℝ))) P ∧
        ¬ Integrable (fun ω ↦ |X 0 ω| ^ 3) P ∧
        0 < Var[X 0; P] ∧
        (∀ n : ℕ, 1 ≤ n →
          sSup (Set.range fun x : ℝ ↦
            |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
              ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) ≤
            96 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + (1 / 2 : ℝ)) ∂P) /
              ((√Var[X 0; P]) ^ (2 + (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ))) ∧
        (∀ k : ℕ, (hk : 1 ≤ k) →
          let Y : Fin k → (ℕ → ℝ) → ℝ := fun j ω ↦ X j.val ω
          sSup (Set.range fun x : ℝ ↦
            |P.real {ω | (√Var[Y ⟨0, hk⟩; P] * √(k : ℝ))⁻¹ *
              ∑ j : Fin k, (Y j ω - P[Y ⟨0, hk⟩]) ≤ x} - cdf (gaussianReal 0 1) x|) ≤
            96 * (∫ ω, |Y ⟨0, hk⟩ ω - P[Y ⟨0, hk⟩]| ^ (2 + (1 / 2 : ℝ)) ∂P) /
              ((√Var[Y ⟨0, hk⟩; P]) ^ (2 + (1 / 2 : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ))) := by
  let ρ : Measure ℝ := paretoMeasure 1 (11 / 4)
  have hρ_prob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  obtain ⟨hmp, hind, hident⟩ := iid_eval_infinitePi ρ
  have hae_pos : ∀ᵐ u : ℝ ∂ρ, 0 ≤ u :=
    (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 (11 / 4)).mono fun _ hu ↦ zero_le_one.trans hu
  have hpow_meas : Measurable (fun u : ℝ ↦ |u| ^ (2 + (1 / 2 : ℝ))) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).measurable
  have hint_ρ : Integrable (fun u : ℝ ↦ |u| ^ (2 + (1 / 2 : ℝ))) ρ := by
    have hrpow_ρ : Integrable (fun u : ℝ ↦ u ^ (2 + (1 / 2 : ℝ))) ρ :=
      (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one (by norm_num)
        (2 + (1 / 2 : ℝ))).mpr (by norm_num)
    exact hrpow_ρ.congr (hae_pos.mono fun u hu ↦ by dsimp only; rw [abs_of_nonneg hu])
  have hint : Integrable (fun ω ↦ |X 0 ω| ^ (2 + (1 / 2 : ℝ))) P :=
    (integrable_map_measure hpow_meas.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp ((hmp 0).map_eq ▸ hint_ρ)
  have hnot_int3 : ¬ Integrable (fun ω ↦ |X 0 ω| ^ 3) P := fun h3 ↦ by
    have h3_ρ : Integrable (fun u : ℝ ↦ |u| ^ 3) ρ :=
      (hmp 0).map_eq ▸ (integrable_map_measure
        (continuous_abs.pow 3).measurable.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).mpr h3
    have h3_rpow : Integrable (fun u : ℝ ↦ u ^ (3 : ℝ)) ρ :=
      h3_ρ.congr (hae_pos.mono fun u hu ↦ by
        dsimp only; rw [abs_of_nonneg hu, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast])
    have hlt := (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one (by norm_num)
      3).mp h3_rpow
    norm_num at hlt
  have hvar_pos : 0 < Var[X 0; P] := by
    have hvar_eq : Var[X 0; P] = 176 / 147 := by
      rw [IdentDistrib.variance_eq ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id,
        (hmp 0).map_eq.trans Measure.map_id.symm⟩,
        TauCeti.Probability.variance_id_paretoMeasure zero_lt_one (by norm_num)]
      norm_num
    linarith
  refine ⟨inferInstance, P, X, inferInstance, hind, hident, hint, hnot_int3, hvar_pos,
    fun n hn ↦ ?_, fun k hk ↦ ?_⟩
  · simpa only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_rpow
        (δ := 1 / 2) (by norm_num) (by norm_num) hind hident hint hvar_pos hn
  · dsimp only
    let Y : Fin k → (ℕ → ℝ) → ℝ := fun j ω ↦ X j.val ω
    have hindY : iIndepFun Y P := hind.precomp Fin.val_injective
    have hidentY : ∀ j : Fin k, IdentDistrib (Y j) (Y ⟨0, hk⟩) P P := fun j ↦ hident j.val
    simpa only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      sSup_abs_measureReal_iid_fin_sum_sub_cdf_gaussianReal_le_rpow
        (δ := 1 / 2) (by norm_num) (by norm_num) hindY hidentY hint hvar_pos hk

end ProbabilityTheory
