module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Feller's Symmetrized Characteristic Bound and the Quantitative Berry–Esseen Theorem

Lyapunov's cubic-variance inequality, the global cubic cosine upper bound, Feller's symmetrized
characteristic modulus bound, the weighted product telescoping inequality, and the quantitative
non-i.i.d. and standardized i.i.d. Berry–Esseen inequalities (with explicit constant `27`) together
with an active Rademacher witness.

## Main declarations

* `ProbabilityTheory.sqrt_integral_sq_pow_three_le`,
  `ProbabilityTheory.cos_le_one_sub_sq_div_two_add_abs_cube_div_six`,
  `ProbabilityTheory.norm_charFun_le_exp_of_integral_eq_zero`.
* `ProbabilityTheory.norm_prod_sub_prod_le_sum_erase`,
  `ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le`,
  `ProbabilityTheory.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le`,
  `ProbabilityTheory.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div`,
  `ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le`,
  `ProbabilityTheory.exists_berryEsseen_iid_witness`.

## References

* Jakub Onufry Wojtaszczyk, *The square negative correlation property for generalized Orlicz
  balls*, arXiv:0803.0433 (2008) (source licensed under CC BY 3.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace ProbabilityTheory

/-! ### 1. Lyapunov Cubic-Variance Inequality and Feller's Symmetrized Characteristic Bound -/

/-- **Lyapunov cubic-variance inequality**: for any probability measure `μ` on `ℝ` with integrable
third absolute moment `|x| ^ 3`, `(√(∫ x, x ^ 2 ∂μ)) ^ 3 ≤ ∫ x, |x| ^ 3 ∂μ`. -/
theorem sqrt_integral_sq_pow_three_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    (√(∫ x : ℝ, x ^ 2 ∂μ)) ^ 3 ≤ ∫ x : ℝ, |x| ^ 3 ∂μ := by
  let σ : ℝ := √(∫ x : ℝ, x ^ 2 ∂μ)
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_sq : σ ^ 2 = ∫ x : ℝ, x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg x)
  have hsq_int := integrable_pow_of_integrable_abs_pow (by omega : 2 ≤ 3) hint
  have hmono : ∫ x : ℝ, (3 * σ * x ^ 2 - σ ^ 3) ∂μ ≤ ∫ x : ℝ, 2 * |x| ^ 3 ∂μ :=
    integral_mono ((hsq_int.const_mul (3 * σ)).sub (integrable_const _)) (hint.const_mul 2)
      fun x ↦ by
        rw [← sq_abs x]; linarith [mul_nonneg (sq_nonneg (|x| - σ)) (by positivity : 0 ≤ 2*|x| + σ)]
  rw [integral_sub (hsq_int.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul, integral_const_mul, ← hσ_sq] at hmono
  change σ ^ 3 ≤ _; linarith

private lemma nonneg_of_deriv_nonneg_on_Ici {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hd : ∀ y : ℝ, HasDerivAt g (g' y) y) (hnn : ∀ y : ℝ, 0 ≤ y → 0 ≤ g' y) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ g x :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt) (by simp [hg0])
    (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hd y).hasDerivWithinAt) (fun y hy ↦ hnn y hy.1) ⟨hx, le_rfl⟩

/-- **Global cubic cosine bound**: for every `u : ℝ`, `cos u ≤ 1 - u ^ 2 / 2 + |u| ^ 3 / 6`. -/
theorem cos_le_one_sub_sq_div_two_add_abs_cube_div_six (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + |u| ^ 3 / 6 := by
  wlog hu : 0 ≤ u generalizing u
  · simpa only [Real.cos_neg, neg_sq, abs_neg] using this (-u) (by linarith)
  rw [abs_of_nonneg hu]
  have h2 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x + Real.cos x - 1 :=
    nonneg_of_deriv_nonneg_on_Ici (by simp)
      (fun y ↦ ((hasDerivAt_id y).add (Real.hasDerivAt_cos y)).sub_const 1)
      (fun y _ ↦ by linarith [Real.sin_le_one y]) hx
  have h1 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x ^ 2 / 2 - x + Real.sin x :=
    nonneg_of_deriv_nonneg_on_Ici (by simp)
      (fun y ↦ ((((hasDerivAt_pow 2 y).div_const 2).sub (hasDerivAt_id y)).add
        (Real.hasDerivAt_sin y)).congr_deriv (by ring)) h2 hx
  linarith [nonneg_of_deriv_nonneg_on_Ici (g := fun z ↦ 1 - z ^ 2 / 2 + z ^ 3 / 6 - Real.cos z)
    (by simp) (fun y ↦ ((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 3 y).div_const 6)).sub (Real.hasDerivAt_cos y)).congr_deriv (by ring))
    h1 hu]

private lemma abs_sub_pow_three_le (x y : ℝ) : |x - y| ^ 3 ≤ 4 * (|x| ^ 3 + |y| ^ 3) := by
  linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sub x y) 3,
    mul_nonneg (by positivity : 0 ≤ 3 * (|x| + |y|)) (sq_nonneg (|x| - |y|))]

/-- **Feller's symmetrized characteristic modulus bound**: for a centered probability measure `μ` on
`ℝ` with integrable third absolute moment `|x| ^ 3`, every `t : ℝ` satisfies
`‖charFun μ t‖ ≤ exp(-(t ^ 2 * ∫ x ^ 2 ∂μ / 2) + (2 / 3) * |t| ^ 3 * ∫ |x| ^ 3 ∂μ)`. -/
theorem norm_charFun_le_exp_of_integral_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (hmean : ∫ x : ℝ, x ∂μ = 0) (t : ℝ) :
    ‖charFun μ t‖ ≤ Real.exp (-(t ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ) / 2) +
      (2 / 3 : ℝ) * |t| ^ 3 * ∫ x : ℝ, |x| ^ 3 ∂μ) := by
  have hx1 : Integrable (fun x : ℝ ↦ x) μ := by
    simpa only [pow_one] using integrable_pow_of_integrable_abs_pow (by omega : 1 ≤ 3) hint
  have hx2 := integrable_pow_of_integrable_abs_pow (by omega : 2 ≤ 3) hint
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
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hp_sq1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ.prod μ) := hx2.comp_fst μ
  have hp_sq2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ.prod μ) := hx2.comp_snd μ
  have hp_mul : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (μ.prod μ) := hx1.mul_prod hx1
  have hp_diff_sq : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μ.prod μ) :=
    ((hp_sq1.add hp_sq2).sub (hp_mul.const_mul 2)).congr (ae_of_all _ fun _ ↦ by
      simp only [Pi.sub_apply, Pi.add_apply]; ring)
  have hp_abs1 : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ 3) (μ.prod μ) := hint.comp_fst μ
  have hp_abs2 : Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ 3) (μ.prod μ) := hint.comp_snd μ
  have hcos_int_le : ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) ≤
      1 - t ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ) + (4 / 3 : ℝ) * |t| ^ 3 * ∫ x : ℝ, |x| ^ 3 ∂μ := by
    let g1 (p : ℝ × ℝ) : ℝ := 1 - (t ^ 2 / 2) * (p.1 - p.2) ^ 2
    let g2 (p : ℝ × ℝ) : ℝ := (|t| ^ 3 / 6 * 4) * (|p.1| ^ 3 + |p.2| ^ 3)
    have hg1 : Integrable g1 (μ.prod μ) := (integrable_const 1).sub (hp_diff_sq.const_mul _)
    have hg2 : Integrable g2 (μ.prod μ) := (hp_abs1.add hp_abs2).const_mul _
    have hmono : ∫ p, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) ≤ ∫ p, (g1 p + g2 p) ∂(μ.prod μ) :=
      integral_mono hp_cos (hg1.add hg2) fun p ↦ by
        dsimp only [Pi.add_apply, g1, g2]
        have hc := cos_le_one_sub_sq_div_two_add_abs_cube_div_six (t * (p.1 - p.2))
        rw [mul_pow, abs_mul, mul_pow] at hc
        linarith [mul_le_mul_of_nonneg_left (abs_sub_pow_three_le p.1 p.2)
          (by positivity : 0 ≤ |t| ^ 3 / 6)]
    have hint_diff_sq : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(μ.prod μ) = 2 * ∫ x : ℝ, x ^ 2 ∂μ := by
      simp_rw [show ∀ p : ℝ × ℝ, (p.1 - p.2) ^ 2 = (p.1 ^ 2 + p.2 ^ 2) - 2 * (p.1 * p.2)
        from fun _ ↦ by ring]
      have hsub1 : ∫ p : ℝ × ℝ, ((p.1 ^ 2 + p.2 ^ 2) - 2 * (p.1 * p.2)) ∂(μ.prod μ) =
          (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ∂(μ.prod μ)) -
            ∫ p : ℝ × ℝ, 2 * (p.1 * p.2) ∂(μ.prod μ) :=
        integral_sub (hp_sq1.add hp_sq2) (hp_mul.const_mul 2)
      rw [hsub1, integral_add hp_sq1 hp_sq2, integral_const_mul,
        show ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(μ.prod μ) = ∫ x : ℝ, x ^ 2 ∂μ by
          simpa using integral_prod_mul (μ := μ) (ν := μ) (f := fun x ↦ x ^ 2) (g := fun _ ↦ 1),
        show ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ.prod μ) = ∫ x : ℝ, x ^ 2 ∂μ by
          simpa using integral_prod_mul (μ := μ) (ν := μ) (f := fun _ ↦ 1) (g := fun x ↦ x ^ 2),
        integral_prod_mul (μ := μ) (ν := μ) (f := fun x ↦ x) (g := fun y ↦ y), hmean]; ring
    have hint_sum_cube : ∫ p : ℝ × ℝ, (|p.1| ^ 3 + |p.2| ^ 3) ∂(μ.prod μ) =
        2 * ∫ x : ℝ, |x| ^ 3 ∂μ := by
      rw [integral_add hp_abs1 hp_abs2,
        show ∫ p : ℝ × ℝ, |p.1| ^ 3 ∂(μ.prod μ) = ∫ x : ℝ, |x| ^ 3 ∂μ by
          simpa using integral_prod_mul (μ := μ) (ν := μ) (f := fun x ↦ |x| ^ 3) (g := fun _ ↦ 1),
        show ∫ p : ℝ × ℝ, |p.2| ^ 3 ∂(μ.prod μ) = ∫ x : ℝ, |x| ^ 3 ∂μ by
          simpa using integral_prod_mul (μ := μ) (ν := μ) (f := fun _ ↦ 1) (g := fun x ↦ |x| ^ 3)]
      ring
    rw [integral_add hg1 hg2] at hmono
    have hg1_val : ∫ p : ℝ × ℝ, g1 p ∂(μ.prod μ) = 1 - t ^ 2 * ∫ x : ℝ, x ^ 2 ∂μ := by
      dsimp only [g1]
      rw [integral_sub (integrable_const 1) (hp_diff_sq.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul, hint_diff_sq]; ring
    have hg2_val : ∫ p : ℝ × ℝ, g2 p ∂(μ.prod μ) =
        (4 / 3 : ℝ) * |t| ^ 3 * ∫ x : ℝ, |x| ^ 3 ∂μ := by
      dsimp only [g2]; rw [integral_const_mul, hint_sum_cube]; ring
    linarith
  refine le_of_sq_le_sq ?_ (Real.exp_nonneg _)
  rw [← exp_natCast_mul, Nat.cast_ofNat]
  refine (hnorm_sq.trans_le hcos_int_le).trans ?_
  let u := -(t ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ)) + (4 / 3 : ℝ) * |t| ^ 3 * ∫ x : ℝ, |x| ^ 3 ∂μ
  rw [show 1 - t ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ) + (4 / 3 : ℝ) * |t| ^ 3 * ∫ x : ℝ, |x| ^ 3 ∂μ =
    u + 1 by dsimp [u]; ring,
    ← show u = 2 * (-(t ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ) / 2) +
      (2 / 3 : ℝ) * |t| ^ 3 * ∫ x : ℝ, |x| ^ 3 ∂μ) by dsimp [u]; ring]
  exact Real.add_one_le_exp u

/-! ### 2. Quantitative Non-i.i.d. and i.i.d. Berry–Esseen Theorems -/

/-- **Weighted product telescoping inequality**: for any finite index set `s`, complex families
`a, b : ι → ℂ`, and majorant `M : ι → ℝ` with `‖a j‖ ≤ M j` and `‖b j‖ ≤ M j` for all `j ∈ s`,
`‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ ≤ ∑ k ∈ s, (∏ j ∈ s.erase k, M j) * ‖a k - b k‖`. -/
theorem norm_prod_sub_prod_le_sum_erase {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ι → ℂ} {M : ι → ℝ} (ha : ∀ j ∈ s, ‖a j‖ ≤ M j) (hb : ∀ j ∈ s, ‖b j‖ ≤ M j) :
    ‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ ≤ ∑ k ∈ s, (∏ j ∈ s.erase k, M j) * ‖a k - b k‖ := by
  induction s using Finset.induction with
  | empty => simp
  | insert k s' hk ih =>
    have ha' : ∀ j ∈ s', ‖a j‖ ≤ M j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hb' : ∀ j ∈ s', ‖b j‖ ≤ M j := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    have hprod_a : ‖∏ j ∈ s', a j‖ ≤ ∏ j ∈ s', M j := by
      rw [norm_prod]; gcongr with j hj; exact ha' j hj
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk, Finset.erase_insert hk,
      show a k * ∏ j ∈ s', a j - b k * ∏ j ∈ s', b j =
        (a k - b k) * (∏ j ∈ s', a j) + b k * (∏ j ∈ s', a j - ∏ j ∈ s', b j) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hprod_a (norm_nonneg _)
    · rw [norm_mul]
      refine (mul_le_mul (hb k (Finset.mem_insert_self k s')) (ih ha' hb') (norm_nonneg _)
        ((norm_nonneg _).trans (ha k (Finset.mem_insert_self k s')))).trans_eq ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
      rw [Finset.erase_insert_of_ne hkj,
        Finset.prod_insert (fun h ↦ hk (Finset.mem_of_mem_erase h))]; ring

private lemma intervalIntegral_mul_exp_neg_sq_div_eight_le (T : ℝ) :
    (∫ t in (0 : ℝ)..T, t * Real.exp (-(t ^ 2 / 8))) ≤ 4 ∧
      (∫ t in (0 : ℝ)..T, t ^ 3 * Real.exp (-(t ^ 2 / 8))) ≤ 32 := by
  have hexp_d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 8)))
      (Real.exp (-(t ^ 2 / 8)) * (-(2 * t / 8))) t := by
    convert (((hasDerivAt_pow 2 t).div_const 8).neg).exp using 2; simp
  have hd1 (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) T) :
      HasDerivAt (fun s : ℝ ↦ -4 * Real.exp (-(s ^ 2 / 8))) (t * Real.exp (-(t ^ 2 / 8))) t :=
    ((hexp_d t).const_mul (-4)).congr_deriv (by ring)
  have hd3 (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) T) :
      HasDerivAt (fun s : ℝ ↦ -4 * (s ^ 2 + 8) * Real.exp (-(s ^ 2 / 8)))
        (t ^ 3 * Real.exp (-(t ^ 2 / 8))) t := by
    have hpoly : HasDerivAt (fun s : ℝ ↦ -4 * (s ^ 2 + 8)) (-4 * (2 * t + 0)) t :=
      (((hasDerivAt_pow 2 t).add (hasDerivAt_const t 8)).const_mul (-4)).congr_deriv (by ring)
    exact (hpoly.mul (hexp_d t)).congr_deriv (by ring)
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, mul_one]; linarith [Real.exp_pos (-(T ^ 2 / 8))]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd3
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_div,
      neg_zero, Real.exp_zero, mul_one]
    linarith [show 0 ≤ (T ^ 2 + 8) * Real.exp (-(T ^ 2 / 8)) by positivity]

private lemma berry_esseen_constant_calc {L : ℝ} (hL : 0 < L) :
    2 / Real.pi * (8 * L) +
      24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * (3 / (16 * L))) ≤ 27 * L := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (Real.le_sqrt_of_sq_le (by linarith))
  have h1 : 2 / Real.pi * (8 * L) ≤ 16 / 3 * L := by
    rw [show 2 / Real.pi * (8 * L) = 16 * L / Real.pi by ring,
      show 16 / 3 * L = 16 * L / 3 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi3.le
  have hstep1 : 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * (3 / (16 * L))) ≤
      24 * (1 / 2) / (Real.pi * (3 / (16 * L))) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) (by positivity)
  rw [show 24 * (1 / 2) / (Real.pi * (3 / (16 * L))) = 64 * L / Real.pi by
    field_simp [Real.pi_pos.ne', hL.ne']; ring] at hstep1
  linarith [hstep1.trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 64 * L) (by norm_num)
    hpi3.le)]

private lemma rpow_neg_three_halves_eq_inv_sqrt_pow_three {B : ℝ} (hB : 0 ≤ B) :
    B ^ (-(3 / 2 : ℝ)) = ((√B) ^ 3)⁻¹ := by
  rw [Real.rpow_neg hB, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hB]; norm_num

private lemma norm_prod_charFun_sub_exp_div_le
    {n : ℕ} {μY : ℕ → Measure ℝ} (hprob : ∀ j < n, IsProbabilityMeasure (μY j))
    (hint3 : ∀ j < n, Integrable (fun u : ℝ ↦ |u| ^ 3) (μY j))
    (hmean : ∀ j < n, ∫ u : ℝ, u ∂(μY j) = 0)
    (hvar1 : ∑ j ∈ Finset.range n, ∫ u : ℝ, u ^ 2 ∂(μY j) = 1)
    (hL_lt : ∑ j ∈ Finset.range n, ∫ u : ℝ, |u| ^ 3 ∂(μY j) < 1 / 8)
    (hL_pos : 0 < ∑ j ∈ Finset.range n, ∫ u : ℝ, |u| ^ 3 ∂(μY j)) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) (3 / (16 * ∑ j ∈ Finset.range n, ∫ u : ℝ, |u| ^ 3 ∂(μY j)))) :
    ‖(∏ j ∈ Finset.range n, charFun (μY j) t) - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
      (∑ j ∈ Finset.range n, ∫ u : ℝ, |u| ^ 3 ∂(μY j)) *
        (t / 3 + 5 * t ^ 3 / 24) * Real.exp (-(t ^ 2 / 8)) := by
  let τ (j : ℕ) : ℝ := √(∫ u : ℝ, u ^ 2 ∂(μY j))
  let γ (j : ℕ) : ℝ := ∫ u : ℝ, |u| ^ 3 ∂(μY j)
  let L : ℝ := ∑ j ∈ Finset.range n, γ j
  have hγ_nn (j) (_ : j < n) : 0 ≤ γ j := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  have hτ_nn (j) : 0 ≤ τ j := Real.sqrt_nonneg _
  have hτ_sq (j) : τ j ^ 2 = ∫ u, u ^ 2 ∂(μY j) :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hτ3_le (j) (hj : j < n) : τ j ^ 3 ≤ γ j := by
    have := hprob j hj; exact sqrt_integral_sq_pow_three_le (hint3 j hj)
  have hτ_lt_half (k) (hk : k < n) : τ k < 1 / 2 := by
    have h3 : τ k ^ 3 < (1 / 2 : ℝ) ^ 3 :=
      (hτ3_le k hk).trans_lt ((Finset.single_le_sum (fun j hj ↦ hγ_nn j (Finset.mem_range.mp hj))
        (Finset.mem_range.mpr hk)).trans_lt (hL_lt.trans_eq (by norm_num)))
    by_contra hge; exact not_le_of_gt h3 (pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 3)
  have hτ4_le (k) (hk : k < n) : τ k ^ 4 ≤ γ k := by
    simpa only [show τ k ^ 4 = τ k * τ k ^ 3 by ring, one_mul] using
      mul_le_mul (by linarith [hτ_lt_half k hk] : τ k ≤ 1) (hτ3_le k hk)
        (pow_nonneg (hτ_nn k) 3) zero_le_one
  have hsum_neg_sq : (∑ j ∈ Finset.range n, -(t ^ 2 * τ j ^ 2 / 2)) = -(t ^ 2 / 2) := by
    rw [show (∑ j ∈ Finset.range n, -(t ^ 2 * τ j ^ 2 / 2)) =
      -(t ^ 2 / 2) * ∑ j ∈ Finset.range n, τ j ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp_rw [hτ_sq]; rw [hvar1, mul_one]
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ 3 / (16 * L) := ht.2
  let a (j : ℕ) : ℂ := charFun (μY j) t
  let b (j : ℕ) : ℂ := ((Real.exp (-(t ^ 2 * τ j ^ 2 / 2)) : ℝ) : ℂ)
  let M (j : ℕ) : ℝ := Real.exp (-(t ^ 2 * τ j ^ 2 / 2) + (2 / 3 : ℝ) * t ^ 3 * γ j)
  have ha_le (j) (hj : j ∈ Finset.range n) : ‖a j‖ ≤ M j := by
    have hj_lt := Finset.mem_range.mp hj; have := hprob j hj_lt
    have hfell := norm_charFun_le_exp_of_integral_eq_zero (hint3 j hj_lt) (hmean j hj_lt) t
    rwa [← hτ_sq j, abs_of_pos ht_pos] at hfell
  have hb_le (j) (hj : j ∈ Finset.range n) : ‖b j‖ ≤ M j := by
    dsimp only [b, M]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hnn := mul_nonneg (by positivity : 0 ≤ (2 / 3 : ℝ) * t ^ 3)
      (hγ_nn j (Finset.mem_range.mp hj))
    exact Real.exp_le_exp.mpr (by linarith)
  have hM_erase (k) (hk : k ∈ Finset.range n) :
      ∏ j ∈ (Finset.range n).erase k, M j ≤ Real.exp (-(t ^ 2 / 8)) := by
    have hk_lt := Finset.mem_range.mp hk
    rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
    have herase_add : (∑ j ∈ (Finset.range n).erase k,
        (-(t ^ 2 * τ j ^ 2 / 2) + (2 / 3 : ℝ) * t ^ 3 * γ j)) +
        (-(t ^ 2 * τ k ^ 2 / 2) + (2 / 3 : ℝ) * t ^ 3 * γ k) =
        -(t ^ 2 / 2) + (2 / 3 : ℝ) * t ^ 3 * L := by
      rw [Finset.sum_erase_add _ _ hk, Finset.sum_add_distrib, hsum_neg_sq, ← Finset.mul_sum]
    have htL : (2 / 3 : ℝ) * t * L ≤ 1 / 8 :=
      (by gcongr : (2 / 3 : ℝ) * t * L ≤ (2 / 3 : ℝ) * (3 / (16 * L)) * L).trans_eq
        (by have hne : L ≠ 0 := hL_pos.ne'; field_simp [hne]; ring)
    have hτ_sq_le : τ k ^ 2 ≤ 1 / 4 := by
      nlinarith [hτ_lt_half k hk_lt, hτ_nn k]
    have h1 : -(t ^ 2 * (1 - τ k ^ 2) / 2) ≤ -(t ^ 2 / 4) := by
      nlinarith [mul_le_mul_of_nonneg_left hτ_sq_le (sq_nonneg t)]
    have h2 : (2 / 3 : ℝ) * t ^ 3 * (L - γ k) ≤ t ^ 2 / 8 := by
      calc (2 / 3 : ℝ) * t ^ 3 * (L - γ k)
          ≤ t ^ 2 * ((2 / 3 : ℝ) * t * L) := by
            nlinarith [mul_le_mul_of_nonneg_left (by linarith [hγ_nn k hk_lt] : L - γ k ≤ L)
              (by positivity : 0 ≤ (2 / 3 : ℝ) * t ^ 3)]
        _ ≤ t ^ 2 / 8 := by nlinarith [mul_le_mul_of_nonneg_left htL (sq_nonneg t)]
    linarith
  have hab_diff (k) (hk : k ∈ Finset.range n) : ‖a k - b k‖ ≤ (t ^ 3 / 6 + t ^ 4 / 8) * γ k := by
    have hk_lt := Finset.mem_range.mp hk; have := hprob k hk_lt
    have hpoly_eq : charFunTaylorPoly (μY k) 2 t = ((1 - t ^ 2 * τ k ^ 2 / 2 : ℝ) : ℂ) := by
      rw [charFunTaylorPoly_succ, charFunTaylorPoly_succ, charFunTaylorPoly_zero_left]
      simp only [zero_add, pow_one, hmean k hk_lt, probReal_univ, Complex.ofReal_one,
        Complex.ofReal_zero, mul_zero, add_zero, show 1 + 1 = 2 from rfl, ← hτ_sq k,
        Nat.factorial_two, Nat.cast_ofNat]
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hrem1 : ‖a k - ((1 - t ^ 2 * τ k ^ 2 / 2 : ℝ) : ℂ)‖ ≤ t ^ 3 / 6 * γ k := by
      rw [← hpoly_eq]
      refine (norm_charFun_sub_charFunTaylorPoly_le (n := 2) (hint3 k hk_lt) t).trans_eq ?_
      rw [abs_of_pos ht_pos, show (3 : ℕ).factorial = 6 by decide]; push_cast; ring
    have hrem2 : ‖((1 - t ^ 2 * τ k ^ 2 / 2 : ℝ) : ℂ) - b k‖ ≤ t ^ 4 / 8 * γ k := by
      dsimp only [b]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_one_sub_sub_exp_neg_le (w := t ^ 2 * τ k ^ 2 / 2) (by positivity)).trans ?_
      simpa only [show (t ^ 2 * τ k ^ 2 / 2) ^ 2 / 2 = t ^ 4 / 8 * τ k ^ 4 by ring] using
        mul_le_mul_of_nonneg_left (hτ4_le k hk_lt) (by positivity : 0 ≤ t ^ 4 / 8)
    rw [show a k - b k = (a k - ((1 - t ^ 2 * τ k ^ 2 / 2 : ℝ) : ℂ)) +
      (((1 - t ^ 2 * τ k ^ 2 / 2 : ℝ) : ℂ) - b k) by ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hexp_prod : Complex.exp (-(t ^ 2 / 2)) = ∏ j ∈ Finset.range n, b j := by
    dsimp only [b]; rw [← Complex.ofReal_prod, ← Real.exp_sum, hsum_neg_sq, Complex.ofReal_exp]
    push_cast; rfl
  rw [div_le_iff₀ ht_pos, hexp_prod]
  have hsum_step : (∑ k ∈ Finset.range n, (∏ j ∈ (Finset.range n).erase k, M j) * ‖a k - b k‖) ≤
      Real.exp (-(t ^ 2 / 8)) * (t ^ 3 / 6 + t ^ 4 / 8) * L := by
    refine (Finset.sum_le_sum fun k hk ↦ mul_le_mul (hM_erase k hk) (hab_diff k hk)
      (norm_nonneg _) (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [L]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad : t ^ 3 / 6 + t ^ 4 / 8 ≤ (t / 3 + 5 * t ^ 3 / 24) * t := by
    have hpos : 0 ≤ t ^ 2 * ((t - 1) ^ 2 + 3) := by positivity
    linarith
  calc ‖(∏ j ∈ Finset.range n, charFun (μY j) t) - ∏ j ∈ Finset.range n, b j‖
      ≤ ∑ k ∈ Finset.range n, (∏ j ∈ (Finset.range n).erase k, M j) * ‖a k - b k‖ :=
        norm_prod_sub_prod_le_sum_erase (Finset.range n) ha_le hb_le
    _ ≤ Real.exp (-(t ^ 2 / 8)) * (t ^ 3 / 6 + t ^ 4 / 8) * L := hsum_step
    _ ≤ Real.exp (-(t ^ 2 / 8)) * ((t / 3 + 5 * t ^ 3 / 24) * t) * L := by
        have hnn : 0 ≤ Real.exp (-(t ^ 2 / 8)) * L :=
          mul_nonneg (Real.exp_nonneg _) hL_pos.le
        have := mul_le_mul_of_nonneg_left hquad hnn
        linarith
    _ = L * (t / 3 + 5 * t ^ 3 / 24) * Real.exp (-(t ^ 2 / 8)) * t := by ring

private lemma abs_measureReal_sum_le_sub_cdf_gaussianReal_le_of_sum_sq_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Y : ℕ → Ω → ℝ} (hind : iIndepFun ((Finset.range n).restrict Y) P)
    (haem : ∀ j < n, AEMeasurable (Y j) P) (hint3 : ∀ j < n, Integrable (fun ω ↦ |Y j ω| ^ 3) P)
    (hmean : ∀ j < n, ∫ ω, Y j ω ∂P = 0) (hvar1 : ∑ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P = 1)
    (x : ℝ) : |P.real {ω | ∑ j ∈ Finset.range n, Y j ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
      27 * ∑ j ∈ Finset.range n, ∫ ω, |Y j ω| ^ 3 ∂P := by
  let μY (j : ℕ) : Measure ℝ := P.map (Y j)
  let S (ω : Ω) : ℝ := ∑ j ∈ Finset.range n, Y j ω
  have hS_aem : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum (Finset.range n) fun j hj ↦ haem j (Finset.mem_range.mp hj)
  let μS : Measure ℝ := P.map S
  have hμS_prob := (Measure.isProbabilityMeasure_map_iff hS_aem).mpr inferInstance
  have hcdf_S : P.real {ω | S ω ≤ x} = cdf μS x := (Measure.cdf_map P S hS_aem x).symm
  rw [hcdf_S]
  have hμY_prob (j) (hj : j < n) :=
    (Measure.isProbabilityMeasure_map_iff (haem j hj)).mpr inferInstance
  have hμY_int3 (j) (hj : j < n) : Integrable (fun u : ℝ ↦ |u| ^ 3) (μY j) :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (haem j hj)).mpr (hint3 j hj)
  have hμY_mean (j) (hj : j < n) : ∫ u : ℝ, u ∂(μY j) = 0 :=
    (integral_map (haem j hj) (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable).trans
      (hmean j hj)
  have hμY_var1 : ∑ j ∈ Finset.range n, ∫ u : ℝ, u ^ 2 ∂(μY j) = 1 := by
    rw [Finset.sum_congr rfl fun j hj ↦
      integral_map (haem j (Finset.mem_range.mp hj)) (f := fun u : ℝ ↦ u ^ 2)
        (measurable_id.pow_const 2).aestronglyMeasurable, hvar1]
  let L : ℝ := ∑ j ∈ Finset.range n, ∫ u : ℝ, |u| ^ 3 ∂(μY j)
  have hL_eq : L = ∑ j ∈ Finset.range n, ∫ ω, |Y j ω| ^ 3 ∂P := Finset.sum_congr rfl fun j hj ↦
    integral_map (haem j (Finset.mem_range.mp hj))
      (continuous_abs.pow 3).measurable.aestronglyMeasurable
  rw [← hL_eq]
  rcases le_or_gt (1 / 8 : ℝ) L with hL_ge | hL_lt
  · have habs_le : |cdf μS x - cdf (gaussianReal 0 1) x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [cdf_nonneg μS x, cdf_le_one (gaussianReal 0 1) x],
        by linarith [cdf_le_one μS x, cdf_nonneg (gaussianReal 0 1) x]⟩
    linarith
  have hL_pos : 0 < L := by
    by_contra hle
    have hγ_nn : ∀ j ∈ Finset.range n, 0 ≤ ∫ u : ℝ, |u| ^ 3 ∂(μY j) :=
      fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
    have hL0 : L = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg hγ_nn)
    have hsq0 : ∀ j ∈ Finset.range n, ∫ u : ℝ, u ^ 2 ∂(μY j) = 0 := fun j hj ↦ by
      have hj_lt := Finset.mem_range.mp hj; have := hμY_prob j hj_lt
      have h3 : (√(∫ u : ℝ, u ^ 2 ∂(μY j))) ^ 3 ≤ 0 :=
        (sqrt_integral_sq_pow_three_le (hμY_int3 j hj_lt)).trans
          ((Finset.single_le_sum hγ_nn hj).trans_eq hL0)
      have h0 : √(∫ u : ℝ, u ^ 2 ∂(μY j)) = 0 := le_antisymm (by
        by_contra hpos; exact not_lt_of_ge h3 (pow_pos (lt_of_not_ge hpos) 3)) (Real.sqrt_nonneg _)
      rw [← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), h0, sq, zero_mul]
    linarith [Finset.sum_eq_zero hsq0]
  let T : ℝ := 3 / (16 * L)
  have hT_pos : 0 < T := by positivity
  have hquot_le : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
        L * (t / 3 + 5 * t ^ 3 / 24) * Real.exp (-(t ^ 2 / 8)) := fun t ht ↦ by
    have h := hind.charFun_map_fun_finsetSum_eq_prod (fun j hj ↦ haem j (Finset.mem_range.mp hj))
    rw [show charFun μS t = ∏ j ∈ Finset.range n, charFun (μY j) t by
      simpa only [S, μS, μY, Finset.prod_apply] using congrFun h t]
    exact norm_prod_charFun_sub_exp_div_le hμY_prob hμY_int3 hμY_mean hμY_var1 hL_lt hL_pos ht
  let g_dom (t : ℝ) : ℝ := L * (t / 3 + 5 * t ^ 3 / 24) * Real.exp (-(t ^ 2 / 8))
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
  have hint_le_8L : (∫ t in (0 : ℝ)..T, ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) ≤
      8 * L := by
    have hmono : (∫ t in (0 : ℝ)..T, ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) ≤
        ∫ t in (0 : ℝ)..T, g_dom t := by
      rw [intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le]
      exact setIntegral_mono_on hint_Ioc hg_cont.integrableOn_Ioc measurableSet_Ioc hquot_le
    refine hmono.trans ?_
    rw [show g_dom = fun t : ℝ ↦ (L / 3) * (t * Real.exp (-(t ^ 2 / 8))) +
        (5 * L / 24) * (t ^ 3 * Real.exp (-(t ^ 2 / 8))) by ext t; dsimp [g_dom]; ring,
      intervalIntegral.integral_add
        (((by fun_prop : Continuous _).intervalIntegrable 0 T).const_mul _)
        (((by fun_prop : Continuous _).intervalIntegrable 0 T).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    obtain ⟨hi1, hi3⟩ := intervalIntegral_mul_exp_neg_sq_div_eight_le T
    linarith [mul_le_mul_of_nonneg_left hi1 (by positivity : 0 ≤ L / 3),
      mul_le_mul_of_nonneg_left hi3 (by positivity : 0 ≤ 5 * L / 24)]
  exact (hesseen.trans (add_le_add (mul_le_mul_of_nonneg_left hint_le_8L (by positivity))
    le_rfl)).trans (berry_esseen_constant_calc hL_pos)

/-- **Non-i.i.d. Berry–Esseen inequality (pointwise form)**: for mutually independent centered
`P`-a.e. measurable real random variables `X 0, ..., X (n - 1)` on `(Ω, P)` with integrable third
absolute moments and positive total variance `B = ∑ j < n, ∫ ω, X j ω ^ 2 ∂P > 0`, every `x : ℝ`
satisfies
`|P.real {(√B)⁻¹ * ∑ j < n, X j ω ≤ x} - Φ(x)| ≤ 27 * B ^ (-3 / 2) * ∑ j < n, ∫ |X j| ^ 3 ∂P`. -/
theorem abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint3 : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) (x : ℝ) :
    |P.real {ω | (√(∑ j ∈ Finset.range n, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
        ∑ j ∈ Finset.range n, X j ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
      27 * (∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) ^ (-(3 / 2 : ℝ)) *
        ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P := by
  let B : ℝ := ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P
  have hsqrtB_pos : 0 < √B := Real.sqrt_pos.mpr hB
  let Y : ℕ → Ω → ℝ := fun j ω ↦ (√B)⁻¹ * X j ω
  have hY_cube_eq (j : ℕ) : (fun ω ↦ |Y j ω| ^ 3) = fun ω ↦ ((√B) ^ 3)⁻¹ * |X j ω| ^ 3 := by
    ext ω; dsimp [Y]; rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrtB_pos), mul_pow, inv_pow]
  have hY_var1 : ∑ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P = 1 := by
    have hterm : ∀ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P = B⁻¹ * ∫ ω, X j ω ^ 2 ∂P := fun j _ ↦ by
      rw [show (fun ω ↦ Y j ω ^ 2) = fun ω ↦ B⁻¹ * X j ω ^ 2 by
        ext ω; dsimp [Y]; rw [mul_pow, inv_pow, Real.sq_sqrt hB.le], integral_const_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; exact inv_mul_cancel₀ hB.ne'
  have hY_mean (j) (hj : j < n) : ∫ ω, Y j ω ∂P = 0 := by
    dsimp [Y]; rw [integral_const_mul, hmean j hj, mul_zero]
  have hcore := abs_measureReal_sum_le_sub_cdf_gaussianReal_le_of_sum_sq_eq_one
    (hind.comp (fun _ : Finset.range n ↦ fun u : ℝ ↦ (√B)⁻¹ * u) (fun _ ↦ measurable_const_mul _))
    (fun j hj ↦ (hX j hj).const_mul (√B)⁻¹)
    (fun j hj ↦ (hY_cube_eq j).symm ▸ (hint3 j hj).const_mul _) hY_mean hY_var1 x
  have hset_eq : {ω | (√(∑ j ∈ Finset.range n, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
      ∑ j ∈ Finset.range n, X j ω ≤ x} = {ω | ∑ j ∈ Finset.range n, Y j ω ≤ x} := by
    ext ω; simp only [Set.mem_ofPred_eq, B, Y, Finset.mul_sum]
  have hrhs_Y : (∑ j ∈ Finset.range n, ∫ ω, |Y j ω| ^ 3 ∂P) =
      B ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P := by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hY_cube_eq j, integral_const_mul],
      ← Finset.mul_sum, rpow_neg_three_halves_eq_inv_sqrt_pow_three hB.le]
  rw [hset_eq]; exact hcore.trans_eq (by rw [hrhs_Y]; dsimp [B]; ring)

/-- **Non-i.i.d. Berry–Esseen inequality (Kolmogorov `sSup` form with `B ^ (-3 / 2)`)**: supremum
counterpart of `ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le` over `x : ℝ`. -/
theorem sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint3 : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√(∑ j ∈ Finset.range n, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
          ∑ j ∈ Finset.range n, X j ω ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      27 * (∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) ^ (-(3 / 2 : ℝ)) *
        ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩; exact abs_measureReal_sum_le_sub_cdf_gaussianReal_le hX hind hint3 hmean hB x

/-- **Non-i.i.d. Berry–Esseen inequality (`(√B) ^ 3` division form)**: equivalent division
presentation of `ProbabilityTheory.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le`. -/
theorem sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint3 : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√(∑ j ∈ Finset.range n, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
          ∑ j ∈ Finset.range n, X j ω ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      27 * (∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P) /
        (√(∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P)) ^ 3 :=
  (sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le hX hind hint3 hmean hB).trans_eq <| by
    rw [rpow_neg_three_halves_eq_inv_sqrt_pow_three hB.le]; ring

/-- **Standardized i.i.d. Berry–Esseen rate**: for mutually independent, identically distributed
real random variables `X : ℕ → Ω → ℝ` on `(Ω, P)` with `Integrable (fun ω ↦ |X 0 ω| ^ 3) P`,
positive variance `0 < Var[X 0; P]`, and sample size `1 ≤ n`, the Kolmogorov distance from the
standardized sum `(√Var[X 0; P] * √n)⁻¹ * ∑ j < n, (X j - P[X 0])` to `gaussianReal 0 1` is at
most `27 * E[|X 0 - P[X 0]| ^ 3] / ((√Var[X 0; P]) ^ 3 * √n)`. -/
theorem sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      27 * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) := by
  let μ0 : ℝ := P[X 0]
  let ξ : ℕ → Ω → ℝ := fun j ω ↦ X j ω - μ0
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hX0_int1 : Integrable (X 0) P := by
    refine ((integrable_const (1 : ℝ)).add hint3).mono' hX0_aem.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_or_gt |X 0 ω| 1 with hle | hgt
    · linarith [pow_nonneg (abs_nonneg (X 0 ω)) 3]
    · linarith [pow_le_pow_right₀ hgt.le (by omega : 1 ≤ 3)]
  have hident_ξ (j : ℕ) : IdentDistrib (ξ j) (ξ 0) P P := (hident j).comp (measurable_sub_const μ0)
  have hξ0_int3 : Integrable (fun ω ↦ |ξ 0 ω| ^ 3) P :=
    ((hint3.add (integrable_const (|μ0| ^ 3))).const_mul 4).mono'
      ((continuous_abs.pow 3).measurable.comp_aemeasurable
        (hX0_aem.sub_const μ0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs, ξ]
        exact abs_sub_pow_three_le (X 0 ω) μ0)
  have hξ_int3 (j) (_ : j < n) : Integrable (fun ω ↦ |ξ j ω| ^ 3) P :=
    ((hident_ξ j).comp (u := fun y : ℝ ↦ |y| ^ 3)
      (continuous_abs.pow 3).measurable).integrable_iff.mpr hξ0_int3
  have hξ_mean (j) (_ : j < n) : ∫ ω, ξ j ω ∂P = 0 := by
    rw [(hident_ξ j).integral_eq]; dsimp [ξ, μ0]
    rw [integral_sub hX0_int1 (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hξ_sq (j : ℕ) : ∫ ω, ξ j ω ^ 2 ∂P = Var[X 0; P] := by
    have hid2 : ∫ ω, ξ j ω ^ 2 ∂P = ∫ ω, ξ 0 ω ^ 2 ∂P := by
      simpa only [Function.comp_apply] using
        ((hident_ξ j).comp (u := fun y : ℝ ↦ y ^ 2) (measurable_id.pow_const 2)).integral_eq
    exact hid2.trans (variance_eq_integral hX0_aem).symm
  have hsum_var : ∑ j ∈ Finset.range n, ∫ ω, ξ j ω ^ 2 ∂P = (n : ℝ) * Var[X 0; P] := by
    simp_rw [hξ_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos : 0 < ∑ j ∈ Finset.range n, ∫ ω, ξ j ω ^ 2 ∂P := hsum_var.symm ▸ mul_pos hn_pos hvar
  have hsum_cube : ∑ j ∈ Finset.range n, ∫ ω, |ξ j ω| ^ 3 ∂P =
      (n : ℝ) * ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P := by
    have hterm : ∀ j ∈ Finset.range n, ∫ ω, |ξ j ω| ^ 3 ∂P = ∫ ω, |ξ 0 ω| ^ 3 ∂P := fun j _ ↦ by
      simpa only [Function.comp_apply] using
        ((hident_ξ j).comp (u := fun y : ℝ ↦ |y| ^ 3) (continuous_abs.pow 3).measurable).integral_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hscale_eq : (√(∑ j ∈ Finset.range n, ∫ ω', ξ j ω' ^ 2 ∂P))⁻¹ =
      (√Var[X 0; P] * √(n : ℝ))⁻¹ := by rw [hsum_var, mul_comm (n : ℝ), Real.sqrt_mul hvar.le]
  have hbe := sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div
    (fun j _ ↦ (hident j).aemeasurable_fst.sub_const μ0)
    ((hind.comp (fun _ x ↦ x - μ0) (fun _ ↦ measurable_sub_const μ0)).restrict (Finset.range n))
    hξ_int3 hξ_mean hB_pos
  have hrange_eq : (Set.range fun x : ℝ ↦
      |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) =
      Set.range fun x : ℝ ↦
        |P.real {ω | (√(∑ j ∈ Finset.range n, ∫ ω', ξ j ω' ^ 2 ∂P))⁻¹ *
          ∑ j ∈ Finset.range n, ξ j ω ≤ x} - cdf (gaussianReal 0 1) x| := by
    congr 1; ext x; rw [hscale_eq]
  rw [hrange_eq]; refine hbe.trans_eq ?_
  rw [hsum_cube, hsum_var, Real.sqrt_mul hn_pos.le, mul_pow,
    show (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) by
      calc (√(n : ℝ)) ^ 3 = (√(n : ℝ)) ^ 2 * √(n : ℝ) := by ring
        _ = (n : ℝ) * √(n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]]
  have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsqv_ne : √Var[X 0; P] ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
  field_simp [hsqn_ne, hsqv_ne, hn_pos.ne']

/-- Active `[Nontrivial]` non-vacuity witness for the standardized i.i.d. Berry–Esseen theorem on
`ℝ`: coordinate projections on `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ rademacherMeasure))` satisfy
every hypothesis of `ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le`. -/
theorem exists_berryEsseen_iid_witness :
    Nontrivial ℝ ∧
      ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        Integrable (fun ω ↦ |X 0 ω| ^ 3) P ∧ 0 < Var[X 0; P] ∧
        ∀ n : ℕ, 1 ≤ n →
          sSup (Set.range fun x : ℝ ↦
            |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
              ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) ≤
            27 / √(n : ℝ) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp (j : ℕ) : MeasurePreserving (X j) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp
        ((hmp 0).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hvar_eq : Var[X 0; P] = 1 :=
    (IdentDistrib.variance_eq
      ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id,
        (hmp 0).map_eq.trans Measure.map_id.symm⟩).trans
      TauCeti.Probability.variance_id_rademacherMeasure
  have hmean_eq : P[X 0] = 0 := by
    have hm := integral_map (μ := P) (φ := X 0) (measurable_pi_apply 0).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hm; exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hcube_eq : ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P = 1 := by
    rw [hmean_eq]; simp only [sub_zero]
    have hc := integral_map (μ := P) (φ := X 0) (measurable_pi_apply 0).aemeasurable
      (f := fun u : ℝ ↦ |u| ^ 3) (continuous_abs.pow 3).measurable.aestronglyMeasurable
    rw [(hmp 0).map_eq, TauCeti.Probability.integral_rademacherMeasure] at hc
    exact hc.symm.trans (by norm_num)
  refine ⟨inferInstance, P, X, inferInstance, hind, hident, hint3,
    by rw [hvar_eq]; exact zero_lt_one, fun n hn ↦ ?_⟩
  refine (sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind hident hint3
    (by rw [hvar_eq]; exact zero_lt_one) hn).trans_eq ?_
  rw [hcube_eq, hvar_eq, Real.sqrt_one, one_pow, one_mul, mul_one]

end ProbabilityTheory
