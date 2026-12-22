module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cosine Moment Estimates and Explicit Error-Factor Bounds

This module proves Gaussian upper bounds for the weighted cosine-power integrals
`∫ t in 0..(π / 2), t ^ k * cos t ^ ℓ` (`k = 0, 1, 2`, `ℓ ≥ 1`) together with explicit
numerical comparison inequalities for the error factor arising in Fourier-analytic
estimates of additive linear equation counts over cyclic groups.

All results are proved under the standard Lean axioms.

## References

* Simone Costa, *Anticoncentration of Random Sums in $\mathbb{Z}_p$*, arXiv:2602.16595 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Real

/-- On `[0, π / 2]`, the cosine function is bounded above by the Gaussian `exp (-t ^ 2 / 2)`. -/
theorem cos_le_exp_neg_sq_div_two {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.pi / 2) :
    Real.cos t ≤ Real.exp (-(t ^ 2 / 2)) := by
  have haux : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), x * Real.cos x ≤ Real.sin x := by
    let g : ℝ → ℝ := fun x ↦ Real.sin x - x * Real.cos x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (x * Real.sin x) x := by
      intro x
      have h1 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
      have h2 : HasDerivAt (fun y : ℝ ↦ y * Real.cos y)
          (1 * Real.cos x + x * (-Real.sin x)) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
      convert h1.sub h2 using 1
      ring
    have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      · exact (continuous_iff_continuousAt.mpr fun x ↦
          (hg_deriv x).differentiableAt.continuousAt).continuousOn
      · exact fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hg_deriv x).deriv]
        exact mul_nonneg hx.1.le
          (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, Real.pi_pos]))
    intro x hx
    have h0 : g 0 ≤ g x := hg_mono ⟨le_rfl, by positivity⟩ hx hx.1
    simp only [g, Real.sin_zero, zero_mul, sub_self, sub_nonneg] at h0
    exact h0
  let f : ℝ → ℝ := fun x ↦ Real.cos x * Real.exp (x ^ 2 / 2)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f ((x * Real.cos x -
    Real.sin x) * Real.exp (x ^ 2 / 2)) x := by
    intro x
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      convert hsq.div_const 2 using 1
      ring
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ 2 / 2)) (Real.exp (x ^ 2 / 2) * x) x :=
      hpow.exp
    convert (Real.hasDerivAt_cos x).mul hexp using 1
    ring
  have hf_anti : AntitoneOn f (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
    · exact (continuous_iff_continuousAt.mpr fun x ↦
        (hf_deriv x).differentiableAt.continuousAt).continuousOn
    · exact fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hf_deriv x).deriv]
      have hx' : x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hx.1.le, hx.2.le⟩
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (haux x hx')) (Real.exp_pos _).le
  have hft : f t ≤ f 0 := hf_anti ⟨le_rfl, by positivity⟩ ⟨ht0, ht⟩ ht0
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hft
  have hmul : Real.cos t * Real.exp (t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)) ≤
      1 * Real.exp (-(t ^ 2 / 2)) :=
    mul_le_mul_of_nonneg_right hft (Real.exp_pos _).le
  simpa [mul_assoc, ← Real.exp_add] using hmul

private lemma cos_pow_le_exp {ℓ : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.pi / 2) :
    Real.cos t ^ ℓ ≤ Real.exp (-((ℓ : ℝ) / 2) * t ^ 2) := by
  have hcos_nn : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht⟩
  have h1 : Real.cos t ^ ℓ ≤ (Real.exp (-(t ^ 2 / 2))) ^ ℓ :=
    pow_le_pow_left₀ hcos_nn (cos_le_exp_neg_sq_div_two ht0 ht) ℓ
  rw [← Real.exp_natCast_mul] at h1
  convert h1 using 2
  ring

private lemma integral_exp_neg_le_sqrt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ t in (0 : ℝ)..(Real.pi / 2), Real.exp (-((ℓ : ℝ) / 2) * t ^ 2) ≤
      Real.sqrt (Real.pi / (2 * (ℓ : ℝ))) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (ℓ : ℝ) / 2 := by positivity
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.exp (-((ℓ : ℝ) / 2) * t ^ 2)) (Set.Ioi (0 : ℝ)) :=
    (integrable_exp_neg_mul_sq hb_pos).integrableOn
  have hmono :
      ∫ t in Set.Ioc (0 : ℝ) (Real.pi / 2), Real.exp (-((ℓ : ℝ) / 2) * t ^ 2) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((ℓ : ℝ) / 2) * t ^ 2) := by
    apply MeasureTheory.setIntegral_mono_set hint
    · exact Filter.Eventually.of_forall fun t ↦ (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall fun t ht ↦ ht.1
  refine hmono.trans_eq ?_
  rw [integral_gaussian_Ioi ((ℓ : ℝ) / 2)]
  have h4 : Real.pi / ((ℓ : ℝ) / 2) = 4 * (Real.pi / (2 * (ℓ : ℝ))) := by
    field_simp
    ring
  rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt4]
  ring

/-- Gaussian upper bound on the `ℓ`-th power cosine integral over `[0, π / 2]`. -/
theorem integral_cos_pow_le_sqrt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t ^ ℓ ≤ Real.sqrt (Real.pi / (2 * (ℓ : ℝ))) := by
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hmono :
      ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t ^ ℓ ≤
        ∫ t in (0 : ℝ)..(Real.pi / 2), Real.exp (-((ℓ : ℝ) / 2) * t ^ 2) := by
    apply intervalIntegral.integral_mono_on hle
    · exact (Real.continuous_cos.pow ℓ).intervalIntegrable _ _
    · exact (by fun_prop :
        Continuous fun t : ℝ ↦ Real.exp (-((ℓ : ℝ) / 2) * t ^ 2)).intervalIntegrable _ _
    · intro t ht
      exact cos_pow_le_exp ht.1 ht.2
  exact hmono.trans (integral_exp_neg_le_sqrt hℓ)

/-- Gaussian upper bound on the first moment `∫ t in 0..(π / 2), t * cos t ^ ℓ`. -/
theorem integral_mul_cos_pow_le_inv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ t in (0 : ℝ)..(Real.pi / 2), t * Real.cos t ^ ℓ ≤ 1 / (ℓ : ℝ) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hmono :
      ∫ t in (0 : ℝ)..(Real.pi / 2), t * Real.cos t ^ ℓ ≤
        ∫ t in (0 : ℝ)..(Real.pi / 2), t * Real.exp (-((ℓ : ℝ) / 2) * t ^ 2) := by
    apply intervalIntegral.integral_mono_on hle
    · exact (by fun_prop : Continuous fun t : ℝ ↦ t * Real.cos t ^ ℓ).intervalIntegrable _ _
    · exact (by fun_prop :
        Continuous fun t : ℝ ↦ t * Real.exp (-((ℓ : ℝ) / 2) * t ^ 2)).intervalIntegrable _ _
    · intro t ht
      exact mul_le_mul_of_nonneg_left (cos_pow_le_exp ht.1 ht.2) ht.1
  let F : ℝ → ℝ := fun t ↦ -(1 / (ℓ : ℝ)) * Real.exp (-((ℓ : ℝ) / 2) * t ^ 2)
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (t * Real.exp (-((ℓ : ℝ) / 2) * t ^ 2)) t := by
    intro t _
    have hinner : HasDerivAt (fun y : ℝ ↦ -((ℓ : ℝ) / 2) * y ^ 2) (-((ℓ : ℝ) * t)) t := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      convert hsq.const_mul (-((ℓ : ℝ) / 2)) using 1
      ring
    have hexp := hinner.exp.const_mul (-(1 / (ℓ : ℝ)))
    convert hexp using 1
    field_simp [hℓ_pos.ne']
  have hftc :
      ∫ t in (0 : ℝ)..(Real.pi / 2), t * Real.exp (-((ℓ : ℝ) / 2) * t ^ 2) =
        F (Real.pi / 2) - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((by fun_prop :
        Continuous fun t : ℝ ↦ t * Real.exp (-((ℓ : ℝ) / 2) * t ^ 2)).intervalIntegrable _ _)
  refine hmono.trans ?_
  rw [hftc]
  have hF0 : F 0 = -(1 / (ℓ : ℝ)) := by simp [F]
  have hFpi : F (Real.pi / 2) ≤ 0 := by
    dsimp [F]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  linarith

/-- Gaussian upper bound on the second moment `∫ t in 0..(π / 2), t ^ 2 * cos t ^ ℓ`. -/
theorem integral_sq_mul_cos_pow_le_inv_sqrt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ 2 * Real.cos t ^ ℓ ≤
      (1 / (ℓ : ℝ)) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ))) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hmono :
      ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ 2 * Real.cos t ^ ℓ ≤
        ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ 2 * Real.exp (-((ℓ : ℝ) / 2) * t ^ 2) := by
    apply intervalIntegral.integral_mono_on hle
    · exact (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.cos t ^ ℓ).intervalIntegrable _ _
    · exact (by fun_prop :
        Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-((ℓ : ℝ) / 2) * t ^ 2)).intervalIntegrable _ _
    · intro t ht
      exact mul_le_mul_of_nonneg_left (cos_pow_le_exp ht.1 ht.2) (sq_nonneg t)
  let G : ℝ → ℝ := fun t ↦ -(t / (ℓ : ℝ)) * Real.exp (-((ℓ : ℝ) / 2) * t ^ 2)
  let f1 : ℝ → ℝ := fun t ↦ t ^ 2 * Real.exp (-((ℓ : ℝ) / 2) * t ^ 2)
  let f2 : ℝ → ℝ := fun t ↦ (1 / (ℓ : ℝ)) * Real.exp (-((ℓ : ℝ) / 2) * t ^ 2)
  have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt G (f1 t - f2 t) t := by
    intro t _
    have hlin : HasDerivAt (fun y : ℝ ↦ -(y / (ℓ : ℝ))) (-(1 / (ℓ : ℝ))) t := by
      have hdiv : HasDerivAt (fun y : ℝ ↦ y / (ℓ : ℝ)) (1 / (ℓ : ℝ)) t :=
        (hasDerivAt_id t).div_const (ℓ : ℝ)
      exact hdiv.neg
    have hinner : HasDerivAt (fun y : ℝ ↦ -((ℓ : ℝ) / 2) * y ^ 2) (-((ℓ : ℝ) * t)) t := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      convert hsq.const_mul (-((ℓ : ℝ) / 2)) using 1
      ring
    convert hlin.mul hinner.exp using 1
    dsimp [f1, f2]
    field_simp [hℓ_pos.ne']
    ring
  have hf1_int : IntervalIntegrable f1 MeasureTheory.volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous f1).intervalIntegrable _ _
  have hf2_int : IntervalIntegrable f2 MeasureTheory.volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous f2).intervalIntegrable _ _
  have hftc : ∫ t in (0 : ℝ)..(Real.pi / 2), (f1 t - f2 t) = G (Real.pi / 2) - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hf1_int.sub hf2_int)
  rw [intervalIntegral.integral_sub hf1_int hf2_int] at hftc
  have hG0 : G 0 = 0 := by simp [G]
  have hGpi : G (Real.pi / 2) ≤ 0 := by
    dsimp [G]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  have hparts : ∫ t in (0 : ℝ)..(Real.pi / 2), f1 t ≤ ∫ t in (0 : ℝ)..(Real.pi / 2), f2 t := by
    linarith
  have hscale : ∫ t in (0 : ℝ)..(Real.pi / 2), f2 t =
      (1 / (ℓ : ℝ)) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.exp (-((ℓ : ℝ) / 2) * t ^ 2) := by
    simp [f2]
  refine hmono.trans (hparts.trans ?_)
  rw [hscale]
  exact mul_le_mul_of_nonneg_left (integral_exp_neg_le_sqrt hℓ) (by positivity)

end PaperLib.Real

namespace PaperLib.ZMod

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  have h32 : ((3 : ℝ) / 2) = 1 + 1 / 2 := by norm_num
  rw [h32, Real.rpow_add' hx (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]

private lemma levTerm3_rewrite {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
        ((3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) =
      Real.sqrt (8 / Real.pi) * (3 / 4 : ℝ) ^ (3 : ℕ) *
        ((ℓ : ℝ) * (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) = Real.sqrt (8 / Real.pi) / Real.sqrt (ℓ : ℝ) := by
    rw [div_mul_eq_div_div, Real.sqrt_div (by positivity)]
  rw [hsq, rpow_three_halves_eq_mul_sqrt hℓ_pos.le,
    Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsq_ne : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓ_pos).ne'
  field_simp [hsq_ne]

private lemma nat_mul_three_quarters_antitone {n m : ℕ} (h7 : 7 ≤ n) (hnm : n ≤ m) :
    (m : ℝ) * (3 / 4 : ℝ) ^ ((m : ℝ) / 2) ≤ (n : ℝ) * (3 / 4 : ℝ) ^ ((n : ℝ) / 2) := by
  have hstep : ∀ k : ℕ, 7 ≤ k →
      ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) ≤
        (k : ℝ) * (3 / 4 : ℝ) ^ ((k : ℝ) / 2) := by
    intro k hk
    have hk_r : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsplit : (((k + 1 : ℕ) : ℝ) / 2) = (k : ℝ) / 2 + 1 / 2 := by push_cast; ring
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4), ← Real.sqrt_eq_rpow]
    have hbase : 0 ≤ (3 / 4 : ℝ) ^ ((k : ℝ) / 2) := by positivity
    have hcoeff : ((k + 1 : ℕ) : ℝ) * Real.sqrt (3 / 4) ≤ (k : ℝ) := by
      have hsq : (((k + 1 : ℕ) : ℝ) * Real.sqrt (3 / 4)) ^ 2 ≤ (k : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
        push_cast
        nlinarith
      nlinarith [Real.sqrt_nonneg (3 / 4 : ℝ)]
    calc ((k + 1 : ℕ) : ℝ) * ((3 / 4 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (3 / 4))
        = ((k + 1 : ℕ) : ℝ) * Real.sqrt (3 / 4) * (3 / 4 : ℝ) ^ ((k : ℝ) / 2) := by ring
      _ ≤ (k : ℝ) * (3 / 4 : ℝ) ^ ((k : ℝ) / 2) := mul_le_mul_of_nonneg_right hcoeff hbase
  induction hnm with
  | refl => exact le_rfl
  | @step m hnm ih => exact (hstep m (h7.trans hnm)).trans ih

/-- For `1 ≤ ℓ ≤ 20`, Lev's error expression is at least `1`. -/
theorem one_le_levErrorExpr_of_le_twenty {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h20 : ℓ ≤ 20) :
    1 ≤ Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
      (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
        (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  by_cases h7 : ℓ ≤ 7
  · have hℓ_le7 : (ℓ : ℝ) ≤ 7 := by exact_mod_cast h7
    have hterm3 : 0 ≤ (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have hsq1 : (3 / 5 : ℝ) ≤ Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hdenom : Real.pi * (ℓ : ℝ) ≤ 3.1416 * 7 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hsq2 : (5 / 3 : ℝ) ≤ 1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [rpow_neg_half_eq_inv_sqrt hℓ_pos.le]
      have hsqrt_le : Real.sqrt (ℓ : ℝ) ≤ 3 := by
        rw [Real.sqrt_le_left (by norm_num)]
        nlinarith
      have hinv : (1 / 3 : ℝ) ≤ (Real.sqrt (ℓ : ℝ))⁻¹ := by
        rw [one_div, inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr hℓ_pos)]
        exact hsqrt_le
      linarith
    calc (1 : ℝ) = (3 / 5) * (5 / 3) := by norm_num
      _ ≤ Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) * (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hsq1 hsq2 (by norm_num) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
            (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
              (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  · have h7' : 7 ≤ ℓ := by omega
    have hℓ_le20 : (ℓ : ℝ) ≤ 20 := by exact_mod_cast h20
    have hhead :
        Real.sqrt (8 / (Real.pi * (20 : ℝ))) * (1 + 2 * (Real.sqrt 20)⁻¹) ≤
          Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) * (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [rpow_neg_half_eq_inv_sqrt hℓ_pos.le]
      apply mul_le_mul
      · apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hℓ_le20 hpi_pos.le)
      · have hsqrt_mono : Real.sqrt (ℓ : ℝ) ≤ Real.sqrt 20 := Real.sqrt_le_sqrt hℓ_le20
        have hinv : (Real.sqrt 20)⁻¹ ≤ (Real.sqrt (ℓ : ℝ))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr hℓ_pos) hsqrt_mono
        linarith
      · positivity
      · exact Real.sqrt_nonneg _
    have htail :
        Real.sqrt (8 / Real.pi) * (3 / 4 : ℝ) ^ (3 : ℕ) *
            ((20 : ℝ) * (3 / 4 : ℝ) ^ ((20 : ℝ) / 2)) ≤
          Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
            ((3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
      rw [levTerm3_rewrite h1]
      exact mul_le_mul_of_nonneg_left
        (nat_mul_three_quarters_antitone h7' h20) (by positivity)
    have hval20 :
        1 ≤ Real.sqrt (8 / (Real.pi * (20 : ℝ))) * (1 + 2 * (Real.sqrt 20)⁻¹) +
          Real.sqrt (8 / Real.pi) * (3 / 4 : ℝ) ^ (3 : ℕ) *
            ((20 : ℝ) * (3 / 4 : ℝ) ^ ((20 : ℝ) / 2)) := by
      have hsq20_lb : (7 / 20 : ℝ) ≤ Real.sqrt (8 / (Real.pi * (20 : ℝ))) := by
        rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
        nlinarith
      have hsqpi_lb : (159 / 100 : ℝ) ≤ Real.sqrt (8 / Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hpi_pos]
        nlinarith
      have hsqrt20_ub : Real.sqrt 20 ≤ 9 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have hinv20_lb : (2 / 9 : ℝ) ≤ (Real.sqrt 20)⁻¹ := by
        rw [show (2 / 9 : ℝ) = (9 / 2 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hsqrt20_ub
      have hpow10 : (3 / 4 : ℝ) ^ ((20 : ℝ) / 2) = (3 / 4 : ℝ) ^ (10 : ℕ) := by
        rw [show ((20 : ℝ) / 2) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow10]
      have h1_part : (7 / 20 : ℝ) * (1 + 2 * (2 / 9)) ≤
          Real.sqrt (8 / (Real.pi * (20 : ℝ))) * (1 + 2 * (Real.sqrt 20)⁻¹) :=
        mul_le_mul hsq20_lb (by linarith) (by norm_num) (Real.sqrt_nonneg _)
      have h2_part : (159 / 100 : ℝ) * (3 / 4 : ℝ) ^ (3 : ℕ) * (20 * (3 / 4 : ℝ) ^ (10 : ℕ)) ≤
          Real.sqrt (8 / Real.pi) * (3 / 4 : ℝ) ^ (3 : ℕ) * (20 * (3 / 4 : ℝ) ^ (10 : ℕ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsqpi_lb (by positivity)) (by positivity)
      have hnum : (1 : ℝ) ≤ (7 / 20 : ℝ) * (1 + 2 * (2 / 9)) +
          (159 / 100 : ℝ) * (3 / 4 : ℝ) ^ (3 : ℕ) * (20 * (3 / 4 : ℝ) ^ (10 : ℕ)) := by
        norm_num
      linarith
    have hdist :
        Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
            (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
              (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) =
          Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) * (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ))) +
            Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
              ((3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
      ring
    linarith

private lemma tail_poly_antitone {n m : ℕ} (h20 : 20 ≤ n) (hnm : n ≤ m) :
    ((m : ℝ) / 2 - 1) * (m : ℝ) * (3 / 4 : ℝ) ^ ((m : ℝ) / 2 - 1) ≤
      ((n : ℝ) / 2 - 1) * (n : ℝ) * (3 / 4 : ℝ) ^ ((n : ℝ) / 2 - 1) := by
  have hstep : ∀ k : ℕ, 20 ≤ k →
      (((k + 1 : ℕ) : ℝ) / 2 - 1) * ((k + 1 : ℕ) : ℝ) *
          (3 / 4 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2 - 1) ≤
        ((k : ℝ) / 2 - 1) * (k : ℝ) * (3 / 4 : ℝ) ^ ((k : ℝ) / 2 - 1) := by
    intro k hk
    have hk_r : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow : (3 / 4 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2 - 1) =
        (3 / 4 : ℝ) ^ ((k : ℝ) / 2 - 1) * Real.sqrt (3 / 4) := by
      have hsplit : (((k + 1 : ℕ) : ℝ) / 2 - 1) = ((k : ℝ) / 2 - 1) + 1 / 2 := by
        push_cast; ring
      rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4), ← Real.sqrt_eq_rpow]
    rw [hpow]
    have hbase : 0 ≤ (3 / 4 : ℝ) ^ ((k : ℝ) / 2 - 1) := by positivity
    have hcoeff :
        (((k + 1 : ℕ) : ℝ) / 2 - 1) * ((k + 1 : ℕ) : ℝ) * Real.sqrt (3 / 4) ≤
          ((k : ℝ) / 2 - 1) * (k : ℝ) := by
      have hsq :
          ((((k + 1 : ℕ) : ℝ) / 2 - 1) * ((k + 1 : ℕ) : ℝ) * Real.sqrt (3 / 4)) ^ 2 ≤
            (((k : ℝ) / 2 - 1) * (k : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
        push_cast
        have hfact :
            4 * (((k : ℝ) / 2 - 1) * (k : ℝ)) ^ 2 -
              3 * ((((k : ℝ) + 1) / 2 - 1) * ((k : ℝ) + 1)) ^ 2 =
              ((k : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 16) + 22) - 3) / 4 := by
          ring
        have hpos : 0 ≤ (k : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 16) + 22) - 3 := by
          have h1 : 4 ≤ (k : ℝ) - 16 := by linarith
          have h2 : 80 ≤ (k : ℝ) * ((k : ℝ) - 16) := by nlinarith
          have h3 : 400 ≤ (k : ℝ) ^ 2 := by nlinarith
          nlinarith
        linarith
      have hnn1 : 0 ≤ (((k + 1 : ℕ) : ℝ) / 2 - 1) * ((k + 1 : ℕ) : ℝ) * Real.sqrt (3 / 4) := by
        have : 0 ≤ ((k + 1 : ℕ) : ℝ) / 2 - 1 := by push_cast; linarith
        positivity
      have hnn2 : 0 ≤ ((k : ℝ) / 2 - 1) * (k : ℝ) := by nlinarith
      nlinarith
    calc (((k + 1 : ℕ) : ℝ) / 2 - 1) * ((k + 1 : ℕ) : ℝ) *
          ((3 / 4 : ℝ) ^ ((k : ℝ) / 2 - 1) * Real.sqrt (3 / 4))
        = ((((k + 1 : ℕ) : ℝ) / 2 - 1) * ((k + 1 : ℕ) : ℝ) * Real.sqrt (3 / 4)) *
            (3 / 4 : ℝ) ^ ((k : ℝ) / 2 - 1) := by ring
      _ ≤ ((k : ℝ) / 2 - 1) * (k : ℝ) * (3 / 4 : ℝ) ^ ((k : ℝ) / 2 - 1) :=
          mul_le_mul_of_nonneg_right hcoeff hbase
  induction hnm with
  | refl => exact le_rfl
  | @step m hnm ih => exact (hstep m (h20.trans hnm)).trans ih

private lemma interval_check {ℓ a k : ℕ} (ha : a ≤ ℓ) (hb : ℓ ≤ 2 * (k + 1))
    (h20 : 20 ≤ ℓ) (ha_pos : 0 < a)
    (hnum : ((1316 / 100 : ℝ)) ^ 2 ≤
      (157 / 100 + ((k : ℝ) * (2 * (k + 1) : ℝ) * (3 / 4 : ℝ) ^ k)) ^ 2 * (a : ℝ)) :
    (1316 / 100 : ℝ) / Real.sqrt (ℓ : ℝ) ≤
      157 / 100 + ((ℓ : ℝ) / 2 - 1) * (ℓ : ℝ) * (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) := by
  have ha_r : (a : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast ha
  have ha_pos_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le ha_pos_r ha_r
  have htail_ge :
      (k : ℝ) * (2 * (k + 1) : ℝ) * (3 / 4 : ℝ) ^ k ≤
        ((ℓ : ℝ) / 2 - 1) * (ℓ : ℝ) * (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) := by
    have h := tail_poly_antitone h20 hb
    have hexp : (((2 * (k + 1) : ℕ) : ℝ) / 2 - 1) = (k : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast] at h
    convert h using 2
    push_cast
    ring
  have hstep1 :
      (1316 / 100 : ℝ) / Real.sqrt (ℓ : ℝ) ≤ (1316 / 100 : ℝ) / Real.sqrt (a : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr ha_pos_r) (Real.sqrt_le_sqrt ha_r)
  have hstep2 :
      (1316 / 100 : ℝ) / Real.sqrt (a : ℝ) ≤
        157 / 100 + (k : ℝ) * (2 * (k + 1) : ℝ) * (3 / 4 : ℝ) ^ k := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr ha_pos_r)]
    have hrhs_nn : 0 ≤ (157 / 100 + (k : ℝ) * (2 * (k + 1) : ℝ) * (3 / 4 : ℝ) ^ k) *
        Real.sqrt (a : ℝ) := by positivity
    have hsq : ((1316 / 100 : ℝ)) ^ 2 ≤
        ((157 / 100 + (k : ℝ) * (2 * (k + 1) : ℝ) * (3 / 4 : ℝ) ^ k) * Real.sqrt (a : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha_pos_r.le]
      exact hnum
    nlinarith
  linarith

/-- For `20 ≤ ℓ`, the cosine-moment sum is bounded above by Lev's error expression. -/
theorem levMomentSum_le_levErrorExpr {ℓ : ℕ} (h20 : 20 ≤ ℓ) :
    (4 / Real.pi) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ))) +
      (16 / Real.pi ^ 2) * (1 / (ℓ : ℝ)) +
      (21 / 2) * ((1 / (ℓ : ℝ)) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ)))) +
      (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) ≤
    Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
      (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
        (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hlead :
      (4 / Real.pi) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ))) =
        Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) := by
    have hsq :
        ((4 / Real.pi) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ)))) ^ 2 =
          (Real.sqrt (8 / (Real.pi * (ℓ : ℝ)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hpi_pos.ne', hℓ_pos.ne']
      ring
    have hnn1 : 0 ≤ (4 / Real.pi) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ))) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) := Real.sqrt_nonneg _
    nlinarith
  have hrhs2 :
      Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) * (2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ))) =
        4 * Real.sqrt (2 / Real.pi) / (ℓ : ℝ) := by
    rw [rpow_neg_half_eq_inv_sqrt hℓ_pos.le]
    have h8 : 8 / (Real.pi * (ℓ : ℝ)) = 4 * (2 / Real.pi) / (ℓ : ℝ) := by
      field_simp [hpi_pos.ne', hℓ_pos.ne']; ring
    rw [h8, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    have hsq_ne : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓ_pos).ne'
    have hsq_sq : Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) := Real.mul_self_sqrt hℓ_pos.le
    field_simp [hsq_ne]
    nlinarith
  have hrhs3 :
      Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
          ((3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) =
        (Real.sqrt (8 / Real.pi) * (3 / 4 : ℝ) ^ (4 : ℕ)) *
          (ℓ : ℝ) * (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) := by
    rw [levTerm3_rewrite (by omega)]
    have hpow : (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2) = (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * (3 / 4 : ℝ) := by
      have hsplit : (ℓ : ℝ) / 2 = ((ℓ : ℝ) / 2 - 1) + 1 := by ring
      conv_lhs => rw [hsplit]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4), Real.rpow_one]
    rw [hpow]
    ring
  have hlhs3 :
      (21 / 2 : ℝ) * ((1 / (ℓ : ℝ)) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ)))) =
        ((21 / 2 : ℝ) * Real.sqrt (Real.pi / 2)) / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := by
    have hsplit : Real.pi / (2 * (ℓ : ℝ)) = (Real.pi / 2) / (ℓ : ℝ) := by ring
    rw [hsplit, Real.sqrt_div (by positivity)]
    field_simp [hℓ_pos.ne', (Real.sqrt_pos.mpr hℓ_pos).ne']
  have hsqrt_2pi : (79788 / 100000 : ℝ) < Real.sqrt (2 / Real.pi) := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hpi_pos]
    nlinarith
  have hc0 : (157 / 100 : ℝ) ≤ 4 * Real.sqrt (2 / Real.pi) - 16 / Real.pi ^ 2 := by
    have h16 : 16 / Real.pi ^ 2 < 162124 / 100000 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hc1 : (21 / 2 : ℝ) * Real.sqrt (Real.pi / 2) ≤ 1316 / 100 := by
    have hsq : Real.sqrt (Real.pi / 2) ≤ 125332 / 100000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    linarith
  have hc2 : (1 / 2 : ℝ) ≤ Real.sqrt (8 / Real.pi) * (3 / 4 : ℝ) ^ (4 : ℕ) := by
    have h8 : Real.sqrt (8 / Real.pi) = 2 * Real.sqrt (2 / Real.pi) := by
      rw [show (8 / Real.pi : ℝ) = 4 * (2 / Real.pi) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    rw [h8]
    linarith
  have hcore :
      (1316 / 100 : ℝ) / Real.sqrt (ℓ : ℝ) ≤
        157 / 100 + ((ℓ : ℝ) / 2 - 1) * (ℓ : ℝ) * (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) := by
    by_cases h72 : 72 ≤ ℓ
    · have h72_r : (72 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h72
      have htail_nn : 0 ≤ ((ℓ : ℝ) / 2 - 1) * (ℓ : ℝ) * (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) := by
        have : 0 ≤ (ℓ : ℝ) / 2 - 1 := by linarith
        positivity
      have h1 : (1316 / 100 : ℝ) / Real.sqrt (ℓ : ℝ) ≤ 157 / 100 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hℓ_pos)]
        have hsq : ((1316 / 100 : ℝ)) ^ 2 ≤ ((157 / 100 : ℝ) * Real.sqrt (ℓ : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hℓ_pos.le]
          nlinarith
        nlinarith [Real.sqrt_nonneg (ℓ : ℝ)]
      linarith
    · by_cases h32 : ℓ ≤ 32
      · exact interval_check (a := 20) (k := 15) (by omega) (by omega) h20 (by omega) (by norm_num)
      · by_cases h46 : ℓ ≤ 46
        · exact interval_check (a := 32) (k := 22) (by omega) (by omega) h20 (by omega)
            (by norm_num)
        · by_cases h58 : ℓ ≤ 58
          · exact interval_check (a := 46) (k := 28) (by omega) (by omega) h20 (by omega)
              (by norm_num)
          · by_cases h64 : ℓ ≤ 64
            · exact interval_check (a := 58) (k := 31) (by omega) (by omega) h20 (by omega)
                (by norm_num)
            · exact interval_check (a := 64) (k := 35) (by omega) (by omega) h20 (by omega)
                (by norm_num)
  have hscaled :
      ((21 / 2 : ℝ) * Real.sqrt (Real.pi / 2)) / Real.sqrt (ℓ : ℝ) ≤
        (4 * Real.sqrt (2 / Real.pi) - 16 / Real.pi ^ 2) +
          ((Real.sqrt (8 / Real.pi) * (3 / 4 : ℝ) ^ (4 : ℕ)) * (ℓ : ℝ) - 1) *
            (ℓ : ℝ) * (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) := by
    have h1 : ((21 / 2 : ℝ) * Real.sqrt (Real.pi / 2)) / Real.sqrt (ℓ : ℝ) ≤
        (1316 / 100 : ℝ) / Real.sqrt (ℓ : ℝ) :=
      div_le_div_of_nonneg_right hc1 (Real.sqrt_nonneg _)
    have h2 : ((ℓ : ℝ) / 2 - 1) * (ℓ : ℝ) * (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) ≤
        ((Real.sqrt (8 / Real.pi) * (3 / 4 : ℝ) ^ (4 : ℕ)) * (ℓ : ℝ) - 1) *
          (ℓ : ℝ) * (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hℓ_pos.le
      nlinarith
    linarith
  have hdiv :
      ((21 / 2 : ℝ) * Real.sqrt (Real.pi / 2)) / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) ≤
        (4 * Real.sqrt (2 / Real.pi) - 16 / Real.pi ^ 2) / (ℓ : ℝ) +
          ((Real.sqrt (8 / Real.pi) * (3 / 4 : ℝ) ^ (4 : ℕ)) * (ℓ : ℝ) - 1) *
            (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) := by
    have := div_le_div_of_nonneg_right hscaled hℓ_pos.le
    convert this using 1
    · rw [div_div, mul_comm (Real.sqrt (ℓ : ℝ)) (ℓ : ℝ)]
    · rw [add_div]
      congr 1
      field_simp [hℓ_pos.ne']
  have hrhs_expand :
      Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
          (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
            (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) =
        Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) +
          Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) * (2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ))) +
          Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
            ((3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
    ring
  rw [hrhs_expand, hlead, hrhs2, hrhs3, hlhs3]
  have hsub : (4 * Real.sqrt (2 / Real.pi) - 16 / Real.pi ^ 2) / (ℓ : ℝ) =
      4 * Real.sqrt (2 / Real.pi) / (ℓ : ℝ) - (16 / Real.pi ^ 2) * (1 / (ℓ : ℝ)) := by
    ring
  rw [hsub] at hdiv
  linarith

end PaperLib.ZMod

end
