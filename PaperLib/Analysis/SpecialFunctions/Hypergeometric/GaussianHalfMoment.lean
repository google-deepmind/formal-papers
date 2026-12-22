module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Gaussian Half-Line Power Moments and Exponentially Tilted Integrals

This module develops closed-form half-line Gaussian moment formulas and exponentially tilted
negative half-line Gaussian tail integrals:

1. **Gradshteyn–Ryzhik half-line power-moment integrals** (`3.462.1` & `9.240`): integrability and
   exact confluent hypergeometric evaluation of
   `∫ y in Set.Ioi 0, y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y)` for `0 < β` and `0 < ν` in
   terms of `Real.kummerM`, together with specializations to `ProbabilityTheory.gaussianPDFReal`
   for both real exponents `r > 0` (`y ^ r`) and even integer powers `2 * m` (`y ^ (2 * m)`).
2. **Negative half-line exponentially tilted Gaussian integral**: integrability and exact
   evaluation of `∫ y in Set.Iic 0, gaussianPDFReal μ ⟨σ ^ 2, _⟩ y * exp (c * y)` via
   `TauCeti.Real.erfc`.
3. **Standard normal special cases**: exact closed-form evaluations at `(μ, σ, r) = (0, 1, 1)` on
   `(0, ∞)` and `(μ, σ, c) = (0, 1, 0)` on `(-∞, 0]`.

## Main declarations

* `Real.integrableOn_Ioi_rpow_mul_exp_neg_mul_sq_sub`,
  `Real.integral_rpow_mul_exp_neg_mul_sq_sub`,
  `Real.integrableOn_Ioi_gaussianPDFReal_rpow`, `Real.integral_Ioi_gaussianPDFReal_rpow`,
  `Real.integral_Ioi_gaussianPDFReal_pow_two_mul`.
* `Real.integrableOn_Iic_gaussianPDFReal_exp_mul`, `Real.integral_Iic_gaussianPDFReal`,
  `Real.integral_Iic_gaussianPDFReal_exp_mul`.
* `Real.integral_Ioi_gaussianPDFReal_rpow_zero_mean_one`,
  `Real.integral_Iic_gaussianPDFReal_exp_zero_mean_zero`.

## References

* Dionissios T. Hristopulos, Anastassia Baxevani, Giorgio Kaniadakis, *Stochastic Processes with
  Modified Lognormal Distribution Featuring Flexible Upper Tail*, arXiv:2505.14713 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped Nat NNReal Topology

namespace Real

/-! ### 1. Gradshteyn–Ryzhik Half-Line Power-Moment Integrals -/

private lemma integrableOn_Ioi_rpow_mul_exp_neg_mul_sq_add {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (c : ℝ) :
    IntegrableOn (fun y : ℝ ↦ y ^ (ν - 1) * Real.exp (-β * y ^ 2 + c * y)) (Set.Ioi 0) := by
  have hdom :
      IntegrableOn
        (fun y : ℝ ↦ Real.exp (c ^ 2 / (2 * β)) * (y ^ (ν - 1) * Real.exp (-(β / 2) * y ^ 2)))
        (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by positivity : 0 < β / 2)
      (by linarith : (-1 : ℝ) < ν - 1)).const_mul _
  refine hdom.mono' ?_ ?_
  · refine (ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable
      measurableSet_Ioi
    exact continuousOn_id.rpow_const fun y hy ↦ Or.inl (ne_of_gt hy)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_pos _).le)]
    have hexp : -β * y ^ 2 + c * y ≤ -(β / 2) * y ^ 2 + c ^ 2 / (2 * β) := by
      have hsq : 0 ≤ (β / 2) * (y - c / β) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      have hid : (β / 2) * (y - c / β) ^ 2 =
          -(β / 2) * y ^ 2 + c ^ 2 / (2 * β) - (-β * y ^ 2 + c * y) := by
        field_simp [hβ.ne']
        ring
      linarith
    have hle := Real.exp_le_exp.mpr hexp
    calc
      y ^ (ν - 1) * Real.exp (-β * y ^ 2 + c * y)
          ≤ y ^ (ν - 1) * Real.exp (-(β / 2) * y ^ 2 + c ^ 2 / (2 * β)) :=
        mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hy.le _)
      _ = Real.exp (c ^ 2 / (2 * β)) * (y ^ (ν - 1) * Real.exp (-(β / 2) * y ^ 2)) := by
        rw [Real.exp_add]
        ring

/-- Integrability of `y ^ (ν - 1) * exp (-β * y ^ 2 - γ * y)` on `(0, ∞)` for `0 < β` and
`0 < ν`. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_mul_sq_sub {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (γ : ℝ) :
    IntegrableOn (fun y : ℝ ↦ y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y)) (Set.Ioi 0) := by
  simpa only [sub_eq_add_neg, neg_mul] using
    integrableOn_Ioi_rpow_mul_exp_neg_mul_sq_add hβ hν (-γ)

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma hasSum_kummerM_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n)
      (kummerM a b x) := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n h ↦ by
    have hR : b + n = 0 := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc := Complex.hasSum_re (Complex.hasSum_kummerM (a : ℂ) hbC (x : ℂ))
  rw [complex_kummerM_ofReal, Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  have hcast :
      (ascPochhammer ℂ n).eval (a : ℂ) / ((ascPochhammer ℂ n).eval (b : ℂ) * (n ! : ℂ)) *
          (x : ℂ) ^ n =
        ((((ascPochhammer ℝ n).eval a /
          ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n : ℝ)) : ℂ) := by
    push_cast [ofReal_ascPochhammer_eval]
    rfl
  rw [hcast, Complex.ofReal_re]

private lemma Gamma_add_natCast {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Real.Gamma (a + m) = (ascPochhammer ℝ m).eval a * Real.Gamma a := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hpos : a + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hpos, ih,
      ascPochhammer_succ_eval]
    ring

private lemma two_mul_factorial_eq_ascPochhammer (m : ℕ) :
    ((2 * m)! : ℝ) = 4 ^ m * (m ! : ℝ) * (ascPochhammer ℝ m).eval (1 / 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ (n := 2 * k), Nat.factorial_succ (n := k),
      ascPochhammer_succ_eval, pow_succ]
    push_cast
    rw [ih]
    ring

private lemma two_mul_add_one_factorial_eq_ascPochhammer (m : ℕ) :
    ((2 * m + 1)! : ℝ) = 4 ^ m * (m ! : ℝ) * (ascPochhammer ℝ m).eval (3 / 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Nat.factorial_succ,
      show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.factorial_succ (n := 2 * k + 1),
      Nat.factorial_succ (n := k), ascPochhammer_succ_eval, pow_succ]
    push_cast
    rw [ih]
    ring

private lemma integral_Ioi_rpow_add_natCast_mul_exp_neg_mul_sq {β ν : ℝ} (hβ : 0 < β)
    (hν : 0 < ν) (k : ℕ) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (ν - 1 + (k : ℝ)) * Real.exp (-β * y ^ 2) =
      (1 / 2) * β ^ (-(ν + (k : ℝ)) / 2) * Real.Gamma ((ν + (k : ℝ)) / 2) := by
  have hq : -1 < ν - 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ν - 1 + (k : ℝ)) (b := β)
    two_pos hq hβ
  have hcongr :
      ∫ y in Set.Ioi (0 : ℝ), y ^ (ν - 1 + (k : ℝ)) * Real.exp (-β * y ^ 2) =
        ∫ y in Set.Ioi (0 : ℝ), y ^ (ν - 1 + (k : ℝ)) * Real.exp (-β * y ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [Real.rpow_two]
  rw [hcongr, h]
  have hsum : ν - 1 + (k : ℝ) + 1 = ν + (k : ℝ) := by ring
  rw [hsum]
  ring

private lemma hasSum_exp_mul_rpow {ν : ℝ} (c : ℝ) {y : ℝ} (hy : 0 < y) (β : ℝ) :
    HasSum
      (fun k : ℕ ↦ (c ^ k / (k ! : ℝ)) * (y ^ (ν - 1 + (k : ℝ)) * Real.exp (-β * y ^ 2)))
      (y ^ (ν - 1) * Real.exp (-β * y ^ 2 + c * y)) := by
  have hexp : HasSum (fun k : ℕ ↦ (c * y) ^ k / (k ! : ℝ)) (Real.exp (c * y)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (c * y)
  have hmul := hexp.mul_left (y ^ (ν - 1) * Real.exp (-β * y ^ 2))
  rw [mul_assoc, ← Real.exp_add] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [mul_pow, Real.rpow_add hy, Real.rpow_natCast]
  ring

/-- **Gradshteyn–Ryzhik 3.462.1 & 9.240**: half-line Gaussian power-moment integral evaluated in
terms of Kummer's confluent hypergeometric function `Real.kummerM`. For all `0 < β`, `0 < ν`, and
`γ : ℝ`,
`∫ y in Set.Ioi 0, y ^ (ν - 1) * exp (-β * y ^ 2 - γ * y)` equals
`(1 / 2) * β ^ (-ν / 2) * Gamma (ν / 2) * kummerM (ν / 2) (1 / 2) (γ ^ 2 / (4 * β)) -
(γ / 2) * β ^ (-(ν + 1) / 2) * Gamma ((ν + 1) / 2) * kummerM ((ν + 1) / 2) (3 / 2)
(γ ^ 2 / (4 * β))`. -/
theorem integral_rpow_mul_exp_neg_mul_sq_sub {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) (γ : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y) =
      (1 / 2) * β ^ (-ν / 2) * Real.Gamma (ν / 2) *
          Real.kummerM (ν / 2) (1 / 2) (γ ^ 2 / (4 * β)) -
        (γ / 2) * β ^ (-(ν + 1) / 2) * Real.Gamma ((ν + 1) / 2) *
          Real.kummerM ((ν + 1) / 2) (3 / 2) (γ ^ 2 / (4 * β)) := by
  let F : ℕ → ℝ → ℝ := fun k y ↦
    ((-γ) ^ k / (k ! : ℝ)) * (y ^ (ν - 1 + (k : ℝ)) * Real.exp (-β * y ^ 2))
  let bound : ℕ → ℝ → ℝ := fun k y ↦
    (|γ| ^ k / (k ! : ℝ)) * (y ^ (ν - 1 + (k : ℝ)) * Real.exp (-β * y ^ 2))
  have hF_meas : ∀ k : ℕ,
      AEStronglyMeasurable (F k) (volume.restrict (Set.Ioi 0)) := by
    intro k
    refine (ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_
      (Continuous.continuousOn (by fun_prop)))).aestronglyMeasurable measurableSet_Ioi
    exact continuousOn_id.rpow_const fun y hy ↦ Or.inl (ne_of_gt hy)
  have h_bound : ∀ k : ℕ, ∀ᵐ y ∂(volume.restrict (Set.Ioi 0)), ‖F k y‖ ≤ bound k y := by
    intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    dsimp [F, bound]
    rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hy _), abs_of_pos (Real.exp_pos _),
      abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos k))]
  have h_bound_sum : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasSum (fun k ↦ bound k y) (y ^ (ν - 1) * Real.exp (-β * y ^ 2 + |γ| * y)) :=
    fun y hy ↦ hasSum_exp_mul_rpow (ν := ν) |γ| hy β
  have h_bound_summable : ∀ᵐ y ∂(volume.restrict (Set.Ioi 0)),
      Summable (fun k ↦ bound k y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (h_bound_sum y hy).summable
  have h_bound_int :
      Integrable (fun y ↦ ∑' k, bound k y) (volume.restrict (Set.Ioi 0)) := by
    refine (integrableOn_Ioi_rpow_mul_exp_neg_mul_sq_add hβ hν |γ|).congr_fun
      (fun y hy ↦ (h_bound_sum y hy).tsum_eq.symm) measurableSet_Ioi
  have h_lim : ∀ᵐ y ∂(volume.restrict (Set.Ioi 0)),
      HasSum (fun k ↦ F k y) (y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    dsimp [F]
    simpa only [sub_eq_add_neg, neg_mul] using hasSum_exp_mul_rpow (ν := ν) (-γ) hy β
  have h_dom : HasSum (fun k : ℕ ↦ ∫ y in Set.Ioi (0 : ℝ), F k y)
      (∫ y in Set.Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y)) :=
    MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
      h_bound_summable h_bound_int h_lim
  have h_term : ∀ k : ℕ, ∫ y in Set.Ioi (0 : ℝ), F k y =
      ((-γ) ^ k / (k ! : ℝ)) *
        ((1 / 2) * β ^ (-(ν + (k : ℝ)) / 2) * Real.Gamma ((ν + (k : ℝ)) / 2)) := by
    intro k
    dsimp [F]
    rw [integral_const_mul, integral_Ioi_rpow_add_natCast_mul_exp_neg_mul_sq hβ hν k]
  have h_even_coeff : ∀ m : ℕ, ∫ y in Set.Ioi (0 : ℝ), F (2 * m) y =
      ((1 / 2) * β ^ (-ν / 2) * Real.Gamma (ν / 2)) *
        ((ascPochhammer ℝ m).eval (ν / 2) / ((ascPochhammer ℝ m).eval (1 / 2) * (m ! : ℝ)) *
          (γ ^ 2 / (4 * β)) ^ m) := by
    intro m
    rw [h_term (2 * m)]
    have hpoch : (ascPochhammer ℝ m).eval (1 / 2) ≠ 0 :=
      (ascPochhammer_pos m (1 / 2) (by norm_num)).ne'
    have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrpow : β ^ (-(ν + ((2 * m : ℕ) : ℝ)) / 2) = β ^ (-ν / 2) * (β ^ m)⁻¹ := by
      have hexp : -(ν + ((2 * m : ℕ) : ℝ)) / 2 = -ν / 2 + (-(m : ℝ)) := by
        push_cast
        ring
      rw [hexp, Real.rpow_add hβ, Real.rpow_neg hβ.le, Real.rpow_natCast]
    have hgam : Real.Gamma ((ν + ((2 * m : ℕ) : ℝ)) / 2) =
        (ascPochhammer ℝ m).eval (ν / 2) * Real.Gamma (ν / 2) := by
      have harg : (ν + ((2 * m : ℕ) : ℝ)) / 2 = ν / 2 + (m : ℝ) := by
        push_cast
        ring
      rw [harg, Gamma_add_natCast (by positivity : 0 < ν / 2) m]
    have hpow : (-γ) ^ (2 * m) = (γ ^ 2) ^ m := by rw [pow_mul, neg_sq]
    rw [hrpow, hgam, hpow, two_mul_factorial_eq_ascPochhammer m, div_pow, mul_pow]
    field_simp [hβ.ne', hpoch, hmfac]
  have h_odd_coeff : ∀ m : ℕ, ∫ y in Set.Ioi (0 : ℝ), F (2 * m + 1) y =
      (-(γ / 2) * β ^ (-(ν + 1) / 2) * Real.Gamma ((ν + 1) / 2)) *
        ((ascPochhammer ℝ m).eval ((ν + 1) / 2) /
          ((ascPochhammer ℝ m).eval (3 / 2) * (m ! : ℝ)) * (γ ^ 2 / (4 * β)) ^ m) := by
    intro m
    rw [h_term (2 * m + 1)]
    have hpoch : (ascPochhammer ℝ m).eval (3 / 2) ≠ 0 :=
      (ascPochhammer_pos m (3 / 2) (by norm_num)).ne'
    have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrpow : β ^ (-(ν + ((2 * m + 1 : ℕ) : ℝ)) / 2) =
        β ^ (-(ν + 1) / 2) * (β ^ m)⁻¹ := by
      have hexp : -(ν + ((2 * m + 1 : ℕ) : ℝ)) / 2 = -(ν + 1) / 2 + (-(m : ℝ)) := by
        push_cast
        ring
      rw [hexp, Real.rpow_add hβ, Real.rpow_neg hβ.le, Real.rpow_natCast]
    have hgam : Real.Gamma ((ν + ((2 * m + 1 : ℕ) : ℝ)) / 2) =
        (ascPochhammer ℝ m).eval ((ν + 1) / 2) * Real.Gamma ((ν + 1) / 2) := by
      have harg : (ν + ((2 * m + 1 : ℕ) : ℝ)) / 2 = (ν + 1) / 2 + (m : ℝ) := by
        push_cast
        ring
      rw [harg, Gamma_add_natCast (by positivity : 0 < (ν + 1) / 2) m]
    have hpow : (-γ) ^ (2 * m + 1) = -γ * (γ ^ 2) ^ m := by
      rw [pow_succ, pow_mul, neg_sq]
      ring
    rw [hrpow, hgam, hpow, two_mul_add_one_factorial_eq_ascPochhammer m, div_pow, mul_pow]
    field_simp [hβ.ne', hpoch, hmfac]
  have h_even : HasSum (fun m : ℕ ↦ ∫ y in Set.Ioi (0 : ℝ), F (2 * m) y)
      ((1 / 2) * β ^ (-ν / 2) * Real.Gamma (ν / 2) *
        Real.kummerM (ν / 2) (1 / 2) (γ ^ 2 / (4 * β))) :=
    ((hasSum_kummerM_of_pos (ν / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (γ ^ 2 / (4 * β))).mul_left _).congr_fun h_even_coeff
  have h_odd : HasSum (fun m : ℕ ↦ ∫ y in Set.Ioi (0 : ℝ), F (2 * m + 1) y)
      (-(γ / 2) * β ^ (-(ν + 1) / 2) * Real.Gamma ((ν + 1) / 2) *
        Real.kummerM ((ν + 1) / 2) (3 / 2) (γ ^ 2 / (4 * β))) :=
    ((hasSum_kummerM_of_pos ((ν + 1) / 2) (by norm_num : (0 : ℝ) < 3 / 2)
      (γ ^ 2 / (4 * β))).mul_left _).congr_fun h_odd_coeff
  have h_total := HasSum.even_add_odd (f := fun k : ℕ ↦ ∫ y in Set.Ioi (0 : ℝ), F k y)
    h_even h_odd
  rw [h_dom.unique h_total]
  ring

private lemma gaussianPDFReal_sq_apply (μ σ y : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y =
      (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change ProbabilityTheory.gaussianPDFReal μ v y = _
  rw [ProbabilityTheory.gaussianPDFReal_def]
  rfl

private lemma gaussianPDFReal_mul_rpow_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * y ^ r =
      ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-μ ^ 2 / (2 * σ ^ 2))) *
        (y ^ ((r + 1) - 1) *
          Real.exp (-(2 * σ ^ 2)⁻¹ * y ^ 2 - (-μ / σ ^ 2) * y)) := by
  rw [gaussianPDFReal_sq_apply]
  have hsqrt : √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hexp : -(y - μ) ^ 2 / (2 * σ ^ 2) =
      -μ ^ 2 / (2 * σ ^ 2) + (-(2 * σ ^ 2)⁻¹ * y ^ 2 - (-μ / σ ^ 2) * y) := by
    field_simp [hσ.ne']
    ring
  rw [hsqrt, hexp, Real.exp_add, show (r + 1) - 1 = r by ring]
  ring

/-- Integrability of `gaussianPDFReal μ ⟨σ ^ 2, _⟩ y * y ^ r` on `(0, ∞)` for `0 < σ` and
`0 ≤ r`. -/
theorem integrableOn_Ioi_gaussianPDFReal_rpow (μ : ℝ) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    IntegrableOn
      (fun y : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * y ^ r)
      (Set.Ioi 0) := by
  have hbase := integrableOn_Ioi_rpow_mul_exp_neg_mul_sq_sub
    (by positivity : (0 : ℝ) < (2 * σ ^ 2)⁻¹) (by linarith : (0 : ℝ) < r + 1) (-μ / σ ^ 2)
  have hmul : IntegrableOn
      (fun y : ℝ ↦
        ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-μ ^ 2 / (2 * σ ^ 2))) *
          (y ^ ((r + 1) - 1) * Real.exp (-(2 * σ ^ 2)⁻¹ * y ^ 2 - (-μ / σ ^ 2) * y)))
      (Set.Ioi 0) :=
    hbase.const_mul ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-μ ^ 2 / (2 * σ ^ 2)))
  exact hmul.congr_fun (fun y _ ↦ (gaussianPDFReal_mul_rpow_eq μ hσ r y).symm) measurableSet_Ioi

private lemma integral_Ioi_gaussianPDFReal_rpow_of_nonneg (μ : ℝ) {σ r : ℝ} (hσ : 0 < σ)
    (hr : 0 ≤ r) :
    ∫ y in Set.Ioi (0 : ℝ),
        ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * y ^ r =
      (2 ^ ((r - 1) / 2) * σ ^ r / √(2 * Real.pi)) * Real.exp (-μ ^ 2 / (2 * σ ^ 2)) *
        (Real.Gamma ((r + 1) / 2) * Real.kummerM ((r + 1) / 2) (1 / 2) (μ ^ 2 / (2 * σ ^ 2)) +
          Real.Gamma ((r + 2) / 2) * (μ * √2 / σ) *
            Real.kummerM ((r + 2) / 2) (3 / 2) (μ ^ 2 / (2 * σ ^ 2))) := by
  have hcongr :
      ∫ y in Set.Ioi (0 : ℝ),
          ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * y ^ r =
        ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-μ ^ 2 / (2 * σ ^ 2))) *
          ∫ y in Set.Ioi (0 : ℝ),
            y ^ ((r + 1) - 1) * Real.exp (-(2 * σ ^ 2)⁻¹ * y ^ 2 - (-μ / σ ^ 2) * y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    exact gaussianPDFReal_mul_rpow_eq μ hσ r y
  rw [hcongr, integral_rpow_mul_exp_neg_mul_sq_sub (by positivity : (0 : ℝ) < (2 * σ ^ 2)⁻¹)
    (by linarith : (0 : ℝ) < r + 1) (-μ / σ ^ 2)]
  have harg : (-μ / σ ^ 2) ^ 2 / (4 * (2 * σ ^ 2)⁻¹) = μ ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']
    ring
  have h1 : ((2 * σ ^ 2)⁻¹) ^ (-(r + 1) / 2) = 2 ^ ((r - 1) / 2) * 2 * (σ ^ r * σ) := by
    have hpos : 0 < 2 * σ ^ 2 := by positivity
    rw [show -(r + 1) / 2 = -((r + 1) / 2) by ring, Real.inv_rpow hpos.le,
      Real.rpow_neg hpos.le, inv_inv, Real.mul_rpow (by norm_num) (sq_nonneg σ),
      ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, Nat.cast_ofNat,
      show (2 : ℝ) * ((r + 1) / 2) = r + 1 by ring, Real.rpow_add hσ, Real.rpow_one,
      show (r + 1) / 2 = (r - 1) / 2 + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
  have h2 : ((2 * σ ^ 2)⁻¹) ^ (-(r + 1 + 1) / 2) =
      2 ^ ((r - 1) / 2) * 2 * √2 * (σ ^ r * σ ^ 2) := by
    have hpos : 0 < 2 * σ ^ 2 := by positivity
    rw [show -(r + 1 + 1) / 2 = -((r + 2) / 2) by ring, Real.inv_rpow hpos.le,
      Real.rpow_neg hpos.le, inv_inv, Real.mul_rpow (by norm_num) (sq_nonneg σ),
      ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, Nat.cast_ofNat,
      show (2 : ℝ) * ((r + 2) / 2) = r + 2 by ring, Real.rpow_add hσ, Real.rpow_two,
      show (r + 2) / 2 = (r - 1) / 2 + 1 + 1 / 2 by ring, Real.rpow_add two_pos,
      Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [harg, h1, h2, show r + 1 + 1 = r + 2 by ring]
  have hsqrt : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hσ.ne', hsqrt]
  ring

/-- Half-line `r`-th power moment of a Gaussian density `gaussianPDFReal μ ⟨σ ^ 2, _⟩` for `0 < σ`
and `0 < r`. -/
theorem integral_Ioi_gaussianPDFReal_rpow (μ : ℝ) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ∫ y in Set.Ioi (0 : ℝ),
        ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * y ^ r =
      (2 ^ ((r - 1) / 2) * σ ^ r / √(2 * Real.pi)) * Real.exp (-μ ^ 2 / (2 * σ ^ 2)) *
        (Real.Gamma ((r + 1) / 2) * Real.kummerM ((r + 1) / 2) (1 / 2) (μ ^ 2 / (2 * σ ^ 2)) +
          Real.Gamma ((r + 2) / 2) * (μ * √2 / σ) *
            Real.kummerM ((r + 2) / 2) (3 / 2) (μ ^ 2 / (2 * σ ^ 2))) :=
  integral_Ioi_gaussianPDFReal_rpow_of_nonneg μ hσ hr.le

/-- Half-line `2 * m`-th integer power moment of a Gaussian density `gaussianPDFReal μ ⟨σ ^ 2, _⟩`
for `0 < σ` and `m : ℕ`. -/
theorem integral_Ioi_gaussianPDFReal_pow_two_mul (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (m : ℕ) :
    ∫ y in Set.Ioi (0 : ℝ),
        ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * y ^ (2 * m) =
      (2 ^ ((m : ℝ) - 1) * σ ^ (2 * m) / √Real.pi) * Real.exp (-μ ^ 2 / (2 * σ ^ 2)) *
        (Real.Gamma ((m : ℝ) + 1 / 2) *
            Real.kummerM ((m : ℝ) + 1 / 2) (1 / 2) (μ ^ 2 / (2 * σ ^ 2)) +
          Real.Gamma ((m : ℝ) + 1) * (μ * √2 / σ) *
            Real.kummerM ((m : ℝ) + 1) (3 / 2) (μ ^ 2 / (2 * σ ^ 2))) := by
  have hcongr :
      ∫ y in Set.Ioi (0 : ℝ),
          ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * y ^ (2 * m) =
        ∫ y in Set.Ioi (0 : ℝ),
          ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * y ^ ((2 * m : ℕ) : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [Real.rpow_natCast]
  rw [hcongr, integral_Ioi_gaussianPDFReal_rpow_of_nonneg μ hσ (Nat.cast_nonneg (2 * m))]
  have ha1 : (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by
    push_cast
    ring
  have ha2 : (((2 * m : ℕ) : ℝ) + 2) / 2 = (m : ℝ) + 1 := by
    push_cast
    ring
  have hpow2 : (2 : ℝ) ^ ((((2 * m : ℕ) : ℝ) - 1) / 2) = 2 ^ ((m : ℝ) - 1) * √2 := by
    have hexp : (((2 * m : ℕ) : ℝ) - 1) / 2 = ((m : ℝ) - 1) + 1 / 2 := by
      push_cast
      ring
    rw [hexp, Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]
  have hsqrt : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) Real.pi
  rw [ha1, ha2, hpow2, hsqrt, Real.rpow_natCast σ (2 * m)]
  have hsqrt2 : (√2 : ℝ) ≠ 0 := by positivity
  have hsqrtpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsqrt2, hsqrtpi]

/-! ### 2. Negative Half-Line Exponentially Tilted Gaussian Integral -/

private lemma gaussianPDFReal_mul_exp_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (c y : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * Real.exp (c * y) =
      Real.exp (c * μ + c ^ 2 * σ ^ 2 / 2) *
        ProbabilityTheory.gaussianPDFReal (μ + c * σ ^ 2) ⟨σ ^ 2, sq_nonneg σ⟩ y := by
  rw [gaussianPDFReal_sq_apply, gaussianPDFReal_sq_apply]
  have hexp : -(y - μ) ^ 2 / (2 * σ ^ 2) + c * y =
      (c * μ + c ^ 2 * σ ^ 2 / 2) + -(y - (μ + c * σ ^ 2)) ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']
    ring
  rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add]
  ring

/-- Integrability of `gaussianPDFReal μ ⟨σ ^ 2, _⟩ y * exp (c * y)` on `(-∞, 0]` for `0 < σ` and
`c : ℝ`. -/
theorem integrableOn_Iic_gaussianPDFReal_exp_mul (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    IntegrableOn
      (fun y : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * Real.exp (c * y))
      (Set.Iic 0) := by
  have hint :
      Integrable
        (fun y : ℝ ↦
          Real.exp (c * μ + c ^ 2 * σ ^ 2 / 2) *
            ProbabilityTheory.gaussianPDFReal (μ + c * σ ^ 2) ⟨σ ^ 2, sq_nonneg σ⟩ y) :=
    (ProbabilityTheory.integrable_gaussianPDFReal (μ + c * σ ^ 2) ⟨σ ^ 2, sq_nonneg σ⟩).const_mul
      (Real.exp (c * μ + c ^ 2 * σ ^ 2 / 2))
  exact hint.integrableOn.congr_fun (fun y _ ↦ (gaussianPDFReal_mul_exp_eq μ hσ c y).symm)
    measurableSet_Iic

/-- Negative half-line integral of a Gaussian density `gaussianPDFReal m ⟨σ ^ 2, _⟩` evaluated in
closed form via `TauCeti.Real.erfc`. -/
theorem integral_Iic_gaussianPDFReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ y in Set.Iic (0 : ℝ),
        ProbabilityTheory.gaussianPDFReal m ⟨σ ^ 2, sq_nonneg σ⟩ y =
      (1 / 2) * TauCeti.Real.erfc (m / (√2 * σ)) := by
  let F : ℝ → ℝ := fun y ↦ (1 / 2) * TauCeti.Real.erfc ((m - y) / (√2 * σ))
  have hden : √2 * σ ≠ 0 := by positivity
  have hderiv : ∀ y ∈ Set.Iic (0 : ℝ),
      HasDerivAt F (ProbabilityTheory.gaussianPDFReal m ⟨σ ^ 2, sq_nonneg σ⟩ y) y := by
    intro y _
    have hinner : HasDerivAt (fun u : ℝ ↦ (m - u) / (√2 * σ)) (-(1 / (√2 * σ))) y :=
      (((hasDerivAt_id y).const_sub m).div_const (√2 * σ)).congr_deriv (by ring)
    have hF : HasDerivAt F
        ((1 / 2) * (-(2 / √Real.pi * Real.exp (-((m - y) / (√2 * σ)) ^ 2)) *
          (-(1 / (√2 * σ))))) y :=
      ((TauCeti.Real.hasDerivAt_erfc ((m - y) / (√2 * σ))).comp y hinner).const_mul (1 / 2)
    refine hF.congr_deriv ?_
    rw [gaussianPDFReal_sq_apply]
    have hsqrt : √(2 * Real.pi * σ ^ 2) = √2 * σ * √Real.pi := by
      rw [show 2 * Real.pi * σ ^ 2 = (2 * σ ^ 2) * Real.pi by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]
    have hexp : -((m - y) / (√2 * σ)) ^ 2 = -(y - m) ^ 2 / (2 * σ ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [hsqrt, hexp]
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hden, hpi]
  have hint :
      IntegrableOn (ProbabilityTheory.gaussianPDFReal m ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Iic 0) :=
    (ProbabilityTheory.integrable_gaussianPDFReal m ⟨σ ^ 2, sq_nonneg σ⟩).integrableOn
  have hbot : Tendsto F atBot (𝓝 0) := by
    have harg : Tendsto (fun y : ℝ ↦ (m - y) / (√2 * σ)) atBot atTop := by
      have hsub : Tendsto (fun y : ℝ ↦ m - y) atBot atTop := by
        simpa only [sub_eq_add_neg] using tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop
      exact hsub.atTop_div_const (by positivity : 0 < √2 * σ)
    have h0 : Tendsto (fun y : ℝ ↦ (1 / 2) * TauCeti.Real.erfc ((m - y) / (√2 * σ))) atBot
        (𝓝 ((1 / 2) * 0)) :=
      (TauCeti.Real.tendsto_erfc_atTop.comp harg).const_mul (1 / 2)
    simpa only [mul_zero] using h0
  have heq := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint hbot
  simpa only [F, sub_zero] using heq

/-- Negative half-line exponentially tilted Gaussian integral evaluated in closed form via
`TauCeti.Real.erfc`. -/
theorem integral_Iic_gaussianPDFReal_exp_mul (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    ∫ y in Set.Iic (0 : ℝ),
        ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * Real.exp (c * y) =
      (1 / 2) * Real.exp (c * μ + c ^ 2 * σ ^ 2 / 2) *
        TauCeti.Real.erfc ((μ + c * σ ^ 2) / (√2 * σ)) := by
  have hcongr :
      ∫ y in Set.Iic (0 : ℝ),
          ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * Real.exp (c * y) =
        Real.exp (c * μ + c ^ 2 * σ ^ 2 / 2) *
          ∫ y in Set.Iic (0 : ℝ),
            ProbabilityTheory.gaussianPDFReal (μ + c * σ ^ 2) ⟨σ ^ 2, sq_nonneg σ⟩ y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
    exact gaussianPDFReal_mul_exp_eq μ hσ c y
  rw [hcongr, integral_Iic_gaussianPDFReal (μ + c * σ ^ 2) hσ]
  ring

/-! ### 3. Standard Normal Special Cases -/

/-- The half-line first moment of a standard Gaussian equals `1 / √(2 * π)`. -/
theorem integral_Ioi_gaussianPDFReal_rpow_zero_mean_one :
    ∫ y in Set.Ioi (0 : ℝ),
        ProbabilityTheory.gaussianPDFReal 0 ⟨1 ^ 2, sq_nonneg 1⟩ y * y ^ (1 : ℝ) =
      1 / √(2 * Real.pi) := by
  rw [integral_Ioi_gaussianPDFReal_rpow 0 (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1)]
  norm_num [Real.Gamma_one, Real.kummerM_zero_right]

/-- The negative half-line integral of a standard Gaussian equals `1 / 2`. -/
theorem integral_Iic_gaussianPDFReal_exp_zero_mean_zero :
    ∫ y in Set.Iic (0 : ℝ),
        ProbabilityTheory.gaussianPDFReal 0 ⟨1 ^ 2, sq_nonneg 1⟩ y * Real.exp (0 * y) =
      1 / 2 := by
  rw [integral_Iic_gaussianPDFReal_exp_mul 0 (by norm_num : (0 : ℝ) < 1) 0]
  norm_num [TauCeti.Real.erfc_zero]

end Real
