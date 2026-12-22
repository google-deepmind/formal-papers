/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Henry's Weakly Singular Volterra–Gronwall Inequality

Formalizes Henry's weakly singular Volterra–Gronwall inequality (D. Henry, *Geometric Theory of
Semilinear Parabolic Equations*, Lecture Notes in Mathematics, vol. 840, Springer, 1981,
Lemma 7.1.1) and its exact Mittag-Leffler resolvent characterization under standard Lean axioms,
covering Euler Beta power-convolution integrability and Gamma evaluation, constant-forcing Neumann
iteration bounds in two-sided bounded and nonnegative forms, nondecreasing-forcing and
exponentially damped variants, homogeneous uniqueness, and exactness of the Mittag-Leffler
resolvent solution.

## Main declarations

* `ODE.integrableOn_Ioo_rpow_sub_mul_rpow`, `ODE.integral_Ioo_rpow_sub_mul_rpow`,
  `ODE.integral_Ioo_rpow_sub_mul_rpow_of_nonneg`, `ODE.integrableOn_Ioo_rpow_sub_of_bdd`.
* `ODE.le_mul_mittagLefflerOne_of_le_add_singularIntegral_of_abs_le`,
  `ODE.le_mul_mittagLefflerOne_of_le_add_singularIntegral`,
  `ODE.le_mul_mittagLefflerOne_of_monotoneOn_add_singularIntegral`,
  `ODE.le_mul_mittagLefflerOne_of_le_add_exp_singularIntegral`.
* `ODE.eq_zero_of_le_singularIntegral`, `ODE.mittagLefflerOne_eq_one_add_singularIntegral`,
  `ODE.continuousOn_mittagLefflerOne_rpow`.

## References

* Longyu Wu, Ji Shu, *Limiting behavior of inertial manifolds for stochastic differential
  equations driven by non-Gaussian Levy noise*, arXiv:2511.18461 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Euler Beta Power-Convolution Kernel -/

private lemma rpow_sub_mul_rpow_comp_mul {σ γ t u : ℝ} (ht : 0 < t) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (t - t * u) ^ (-σ) * (t * u) ^ γ =
      t ^ (-σ + γ) * (u ^ (γ + 1 - 1) * (1 - u) ^ (1 - σ - 1)) := by
  rw [show t - t * u = t * (1 - u) by ring, Real.mul_rpow ht.le (sub_pos.mpr hu.2).le,
    Real.mul_rpow ht.le hu.1.le, Real.rpow_add ht,
    show γ + 1 - 1 = γ by ring, show 1 - σ - 1 = -σ by ring]; ring

/-- For `σ < 1` and `-1 < γ`, `s ↦ (t - s) ^ (-σ) * s ^ γ` is Lebesgue integrable on `Set.Ioo 0 t`
for every `t : ℝ`. -/
theorem integrableOn_Ioo_rpow_sub_mul_rpow {σ γ : ℝ} (hσ : σ < 1) (hγ : -1 < γ) (t : ℝ) :
    IntegrableOn (fun s ↦ (t - s) ^ (-σ) * s ^ γ) (Set.Ioo 0 t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Set.Ioo_eq_empty (not_lt.mpr ht)]; exact integrableOn_empty
  · have hunit : IntegrableOn
        (fun u : ℝ ↦ t ^ (-σ + γ) * (u ^ (γ + 1 - 1) * (1 - u) ^ (1 - σ - 1))) (Set.Ioo 0 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩).const_mul _
    have hcomp_Ioo : IntegrableOn (fun u ↦ (t - t * u) ^ (-σ) * (t * u) ^ γ) (Set.Ioo 0 1) :=
      hunit.congr_fun (fun u hu ↦ (rpow_sub_mul_rpow_comp_mul ht hu).symm) measurableSet_Ioo
    have hcomp_int : IntervalIntegrable
        (fun u ↦ (t - t * u) ^ (-σ) * (t * u) ^ γ) volume (0 / t) (t / t) := by
      rw [zero_div, div_self ht.ne', intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hcomp_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hscaled := (IntervalIntegrable.comp_mul_left_iff
      (f := fun s ↦ (t - s) ^ (-σ) * s ^ γ) (a := 0) (b := t) ht.ne').mp hcomp_int
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le] at hscaled
    exact hscaled.congr_set_ae Ioo_ae_eq_Ioc

/-- **Euler Beta convolution identity** on `(0, t)` for `σ < 1`, `-1 < γ`, and `0 < t`. -/
theorem integral_Ioo_rpow_sub_mul_rpow {σ γ t : ℝ} (hσ : σ < 1) (hγ : -1 < γ) (ht : 0 < t) :
    (∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * s ^ γ) =
      Real.Gamma (1 - σ) * Real.Gamma (γ + 1) / Real.Gamma (γ + 2 - σ) * t ^ (1 - σ + γ) := by
  have hsc := intervalIntegral.smul_integral_comp_mul_left
    (f := fun s ↦ (t - s) ^ (-σ) * s ^ γ) (a := 0) (b := 1) t
  rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at hsc
  have hbeta : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (γ + 1 - 1) * (1 - u) ^ (1 - σ - 1) =
      Real.Gamma (γ + 1) * Real.Gamma (1 - σ) / Real.Gamma ((γ + 1) + (1 - σ)) := by
    have h := TauCeti.integral_rpow_mul_one_sub_rpow (a := γ + 1) (b := 1 - σ)
      (by linarith) (by linarith)
    rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  rw [← hsc, setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ rpow_sub_mul_rpow_comp_mul ht hu),
    integral_const_mul, hbeta, show (γ + 1) + (1 - σ) = γ + 2 - σ by ring,
    show 1 - σ + γ = 1 + (-σ + γ) by ring, Real.rpow_add ht 1 (-σ + γ), Real.rpow_one]
  ring

/-- **Euler Beta convolution identity** on `(0, t)` for `0 ≤ γ` and `0 ≤ t`, including `t = 0`. -/
theorem integral_Ioo_rpow_sub_mul_rpow_of_nonneg {σ γ t : ℝ} (hσ : σ < 1) (hγ : 0 ≤ γ)
    (ht : 0 ≤ t) : (∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * s ^ γ) =
      Real.Gamma (1 - σ) * Real.Gamma (γ + 1) / Real.Gamma (γ + 2 - σ) * t ^ (1 - σ + γ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Set.Ioo_self, Measure.restrict_empty, integral_zero_measure,
      Real.zero_rpow (by linarith : 1 - σ + γ ≠ 0), mul_zero]
  · exact integral_Ioo_rpow_sub_mul_rpow hσ (by linarith) ht_pos

/-- Weakly singular kernel integrability: if `σ < 1` and `u` is a.e. strongly measurable with
`|u s| ≤ M` on `Set.Icc 0 T`, then `s ↦ (t - s) ^ (-σ) * u s` is integrable on `Set.Ioo 0 t` for
every `t ∈ Set.Icc 0 T`. -/
theorem integrableOn_Ioo_rpow_sub_of_bdd {σ T M t : ℝ} {u : ℝ → ℝ} (hσ : σ < 1)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)))
    (hu_bdd : ∀ s ∈ Set.Icc 0 T, |u s| ≤ M) (ht : t ∈ Set.Icc 0 T) :
    IntegrableOn (fun s ↦ (t - s) ^ (-σ) * u s) (Set.Ioo 0 t) := by
  have hsub : Set.Ioo 0 t ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hker : IntegrableOn (fun s ↦ (t - s) ^ (-σ)) (Set.Ioo 0 t) := by
    simpa using integrableOn_Ioo_rpow_sub_mul_rpow hσ neg_one_lt_zero t
  refine Integrable.mono' (hker.const_mul M)
    (hker.aestronglyMeasurable.mul (hu_meas.mono_measure (Measure.restrict_mono hsub le_rfl))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 ≤ (t - s) ^ (-σ) := Real.rpow_nonneg (sub_pos.mpr hs.2).le (-σ)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hts, mul_comm]
  exact mul_le_mul_of_nonneg_right (hu_bdd s (hsub hs)) hts

/-! ### 2. Neumann–Mittag-Leffler Iteration and Henry's Inequality -/

private noncomputable def picardTerm (σ b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (b * Real.Gamma (1 - σ) * t ^ (1 - σ)) ^ n / Real.Gamma ((1 - σ) * n + 1)

private lemma picardTerm_zero (σ b t : ℝ) : picardTerm σ b 0 t = 1 := by simp [picardTerm]

private lemma picardTerm_eq_const_mul_rpow (σ b : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    picardTerm σ b n t =
      ((b * Real.Gamma (1 - σ)) ^ n / Real.Gamma ((1 - σ) * n + 1)) * t ^ ((1 - σ) * n) := by
  rw [picardTerm, mul_pow, ← Real.rpow_natCast (t ^ (1 - σ)) n, ← Real.rpow_mul ht,
    mul_div_right_comm]

private lemma integrableOn_rpow_sub_mul_picardTerm {σ : ℝ} (hσ : σ < 1) (b : ℝ) (n : ℕ)
    (t : ℝ) : IntegrableOn (fun s ↦ (t - s) ^ (-σ) * picardTerm σ b n s) (Set.Ioo 0 t) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ
  have hbase : IntegrableOn
      (fun s ↦ ((b * Real.Gamma (1 - σ)) ^ n / Real.Gamma ((1 - σ) * n + 1)) *
        ((t - s) ^ (-σ) * s ^ ((1 - σ) * n))) (Set.Ioo 0 t) :=
    (integrableOn_Ioo_rpow_sub_mul_rpow (γ := (1 - σ) * n) hσ
      (by linarith [mul_nonneg h1σ.le (Nat.cast_nonneg n)]) t).const_mul _
  exact hbase.congr_fun (fun s hs ↦ by rw [picardTerm_eq_const_mul_rpow σ b n hs.1.le]; ring)
    measurableSet_Ioo

private lemma mul_integral_rpow_sub_mul_picardTerm {σ : ℝ} (hσ : σ < 1) (b : ℝ) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : b * (∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * picardTerm σ b n s) =
      picardTerm σ b (n + 1) t := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ
  have hGn : Real.Gamma ((1 - σ) * n + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hcongr : (∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * picardTerm σ b n s) =
      ((b * Real.Gamma (1 - σ)) ^ n / Real.Gamma ((1 - σ) * n + 1)) *
        ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * s ^ ((1 - σ) * n) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [picardTerm_eq_const_mul_rpow σ b n hs.1.le]; ring
  rw [hcongr, integral_Ioo_rpow_sub_mul_rpow_of_nonneg hσ (by positivity) ht,
    picardTerm_eq_const_mul_rpow σ b (n + 1) ht,
    show (1 - σ) * (n : ℝ) + 2 - σ = (1 - σ) * ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    show 1 - σ + (1 - σ) * (n : ℝ) = (1 - σ) * ((n + 1 : ℕ) : ℝ) by push_cast; ring, pow_succ]
  field_simp [hGn]

private lemma integrableOn_and_integral_sum_picardTerm {σ : ℝ} (hσ : σ < 1) (b : ℝ) (K : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ (t - s) ^ (-σ) * ∑ n ∈ Finset.range K, picardTerm σ b n s)
      (Set.Ioo 0 t) ∧
      b * (∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * ∑ n ∈ Finset.range K, picardTerm σ b n s) =
        ∑ n ∈ Finset.range K, picardTerm σ b (n + 1) t := by
  induction K with
  | zero => simp
  | succ K ih =>
    have heq : (fun s ↦ (t - s) ^ (-σ) * ∑ n ∈ Finset.range (K + 1), picardTerm σ b n s) =
        fun s ↦ (t - s) ^ (-σ) * (∑ n ∈ Finset.range K, picardTerm σ b n s) +
          (t - s) ^ (-σ) * picardTerm σ b K s := by ext s; rw [Finset.sum_range_succ, mul_add]
    have hk := integrableOn_rpow_sub_mul_picardTerm hσ b K t
    exact ⟨heq ▸ ih.1.add hk, by rw [heq, integral_add ih.1 hk, mul_add, ih.2,
      mul_integral_rpow_sub_mul_picardTerm hσ b K ht, Finset.sum_range_succ]⟩

private lemma hasSum_picardTerm {σ : ℝ} (hσ : σ < 1) (b t : ℝ) : HasSum (fun n ↦ picardTerm σ b n t)
    (Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * t ^ (1 - σ))) :=
  Real.mittagLefflerOne_def _ _ ▸
    Real.hasSum_mittagLeffler (sub_pos.mpr hσ) 1 (b * Real.Gamma (1 - σ) * t ^ (1 - σ))

/-- **Henry's constant-forcing weakly singular Volterra–Gronwall inequality** (two-sided bounded
form): if `σ < 1`, `0 ≤ b`, and `u` is a.e. strongly measurable with `|u t| ≤ M` and
`u t ≤ a + b * ∫ s in Ioo 0 t, (t - s) ^ (-σ) * u s` on `Set.Icc 0 T`, then
`u t ≤ a * Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * t ^ (1 - σ))` on
`Set.Icc 0 T`. -/
theorem le_mul_mittagLefflerOne_of_le_add_singularIntegral_of_abs_le {σ a b T M : ℝ} {u : ℝ → ℝ}
    (hσ : σ < 1) (hb : 0 ≤ b) (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)))
    (hu_bdd : ∀ t ∈ Set.Icc 0 T, |u t| ≤ M)
    (hu_ineq : ∀ t ∈ Set.Icc 0 T, u t ≤ a + b * ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * u s) :
    ∀ t ∈ Set.Icc 0 T,
      u t ≤ a * Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * t ^ (1 - σ)) := by
  have hiter : ∀ (K : ℕ), ∀ t ∈ Set.Icc 0 T,
      u t ≤ a * (∑ n ∈ Finset.range K, picardTerm σ b n t) + max M 0 * picardTerm σ b K t := by
    intro K; induction K with
    | zero =>
      intro t ht; rw [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, picardTerm_zero]
      simpa using (le_abs_self (u t)).trans ((hu_bdd t ht).trans (le_max_left M 0))
    | succ K ih =>
      intro t ht
      obtain ⟨hsum_int, hsum_eval⟩ := integrableOn_and_integral_sum_picardTerm hσ b K ht.1
      have hk_int := integrableOn_rpow_sub_mul_picardTerm hσ b K t
      let R : ℝ → ℝ := fun s ↦ a * ((t - s) ^ (-σ) * ∑ n ∈ Finset.range K, picardTerm σ b n s) +
        max M 0 * ((t - s) ^ (-σ) * picardTerm σ b K s)
      have hint_le : (∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * u s) ≤ ∫ s in Set.Ioo 0 t, R s :=
        setIntegral_mono_on (integrableOn_Ioo_rpow_sub_of_bdd hσ hu_meas hu_bdd ht)
          ((hsum_int.const_mul a).add (hk_int.const_mul _)) measurableSet_Ioo fun s hs ↦ by
            have hle := mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
              (Real.rpow_nonneg (sub_pos.mpr hs.2).le (-σ))
            dsimp only [R]; linarith
      have hR_eval : a + b * (∫ s in Set.Ioo 0 t, R s) =
          a * (∑ n ∈ Finset.range (K + 1), picardTerm σ b n t) +
            max M 0 * picardTerm σ b (K + 1) t := by
        dsimp only [R]
        rw [integral_add (hsum_int.const_mul a) (hk_int.const_mul _), integral_const_mul,
          integral_const_mul, Finset.sum_range_succ', picardTerm_zero]
        linear_combination
          a * hsum_eval + max M 0 * mul_integral_rpow_sub_mul_picardTerm hσ b K ht.1
      linarith [hu_ineq t ht, mul_le_mul_of_nonneg_left hint_le hb]
  intro t ht
  have hhs := hasSum_picardTerm hσ b t
  have htend := (hhs.tendsto_sum_nat.const_mul a).add
    (hhs.summable.tendsto_atTop_zero.const_mul (max M 0))
  rw [mul_zero, add_zero] at htend
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun K ↦ hiter K t ht

/-- **Henry's constant-forcing weakly singular Volterra–Gronwall inequality** for nonnegative
bounded `u` on `Set.Icc 0 T`. -/
theorem le_mul_mittagLefflerOne_of_le_add_singularIntegral {σ a b T M : ℝ} {u : ℝ → ℝ}
    (hσ : σ < 1) (hb : 0 ≤ b) (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t) (hu_bdd : ∀ t ∈ Set.Icc 0 T, u t ≤ M)
    (hu_ineq : ∀ t ∈ Set.Icc 0 T, u t ≤ a + b * ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * u s) :
    ∀ t ∈ Set.Icc 0 T,
      u t ≤ a * Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * t ^ (1 - σ)) :=
  le_mul_mittagLefflerOne_of_le_add_singularIntegral_of_abs_le hσ hb hu_meas
    (fun t ht ↦ by rw [abs_of_nonneg (hu_nonneg t ht)]; exact hu_bdd t ht) hu_ineq

/-! ### 3. Nondecreasing-Forcing and Exponentially Shifted Variants -/

/-- **Nondecreasing-forcing Henry singular Volterra–Gronwall inequality** for `MonotoneOn a` on
`Set.Icc 0 T`. -/
theorem le_mul_mittagLefflerOne_of_monotoneOn_add_singularIntegral {σ b T M : ℝ} {a u : ℝ → ℝ}
    (hσ : σ < 1) (hb : 0 ≤ b) (ha_mono : MonotoneOn a (Set.Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t) (hu_bdd : ∀ t ∈ Set.Icc 0 T, u t ≤ M)
    (hu_ineq : ∀ t ∈ Set.Icc 0 T, u t ≤ a t + b * ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * u s) :
    ∀ t ∈ Set.Icc 0 T,
      u t ≤ a t * Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * t ^ (1 - σ)) := by
  intro t ht
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  exact le_mul_mittagLefflerOne_of_le_add_singularIntegral hσ hb
    (hu_meas.mono_measure (Measure.restrict_mono hsub le_rfl))
    (fun s hs ↦ hu_nonneg s (hsub hs)) (fun s hs ↦ hu_bdd s (hsub hs))
    (fun s hs ↦ by linarith [hu_ineq s (hsub hs), ha_mono (hsub hs) ht hs.2]) t ⟨ht.1, le_rfl⟩

/-- **Exponentially damped Henry singular Volterra–Gronwall inequality** on `Set.Icc 0 T` for any
real damping rate `κ : ℝ`. -/
theorem le_mul_mittagLefflerOne_of_le_add_exp_singularIntegral {σ κ a b T M : ℝ} {u : ℝ → ℝ}
    (hσ : σ < 1) (hb : 0 ≤ b) (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t) (hu_bdd : ∀ t ∈ Set.Icc 0 T, u t ≤ M)
    (hu_ineq : ∀ t ∈ Set.Icc 0 T, u t ≤ a * Real.exp (-κ * t) +
      b * ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * Real.exp (-κ * (t - s)) * u s) :
    ∀ t ∈ Set.Icc 0 T, u t ≤ a * Real.exp (-κ * t) *
      Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * t ^ (1 - σ)) := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (κ * t) * u t
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Icc 0 T)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
      hu_meas
  have hw_bdd : ∀ t ∈ Set.Icc 0 T, w t ≤ max M 0 * Real.exp (|κ| * max T 0) := fun t ht ↦ by
    have hkt : κ * t ≤ |κ| * max T 0 := (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left T 0)) (abs_nonneg κ)
    exact (mul_le_mul_of_nonneg_left ((hu_bdd t ht).trans (le_max_left M 0))
      (Real.exp_nonneg _)).trans (mul_comm (Real.exp (|κ| * max T 0)) (max M 0) ▸
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hkt) (le_max_right M 0))
  have hw_ineq : ∀ t ∈ Set.Icc 0 T, w t ≤ a + b * ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * w s := by
    intro t ht
    have hmul := mul_le_mul_of_nonneg_left (hu_ineq t ht) (Real.exp_nonneg (κ * t))
    have h1 : Real.exp (κ * t) * (a * Real.exp (-κ * t)) = a := by
      rw [mul_left_comm, ← Real.exp_add]; simp
    have h2 : Real.exp (κ * t) *
        (b * ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * Real.exp (-κ * (t - s)) * u s) =
        b * ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * w s := by
      rw [mul_left_comm, ← integral_const_mul]; congr 1; congr 1; ext s; dsimp [w]
      rw [show Real.exp (κ * t) * ((t - s) ^ (-σ) * Real.exp (-κ * (t - s)) * u s) =
        (t - s) ^ (-σ) * ((Real.exp (κ * t) * Real.exp (-κ * (t - s))) * u s) by ring,
        ← Real.exp_add, show κ * t + -κ * (t - s) = κ * s by ring]
    linarith
  have hw_bound := le_mul_mittagLefflerOne_of_le_add_singularIntegral hσ hb hw_meas
    (fun t ht ↦ mul_nonneg (Real.exp_nonneg _) (hu_nonneg t ht)) hw_bdd hw_ineq
  intro t ht
  have hbt := mul_le_mul_of_nonneg_left (hw_bound t ht) (Real.exp_nonneg (-κ * t))
  have hcancel : Real.exp (-κ * t) * w t = u t := by
    dsimp [w]; rw [← mul_assoc, ← Real.exp_add]; simp
  linarith

/-! ### 4. Homogeneous Uniqueness and Mittag-Leffler Exactness -/

/-- **Homogeneous weakly singular Volterra–Gronwall uniqueness**: if `σ < 1`, `0 ≤ b`, and a
nonnegative bounded a.e. strongly measurable function `u` satisfies
`u t ≤ b * ∫ s in Ioo 0 t, (t - s) ^ (-σ) * u s` on `Set.Icc 0 T`, then `u = 0` on `Set.Icc 0 T`. -/
theorem eq_zero_of_le_singularIntegral {σ b T M : ℝ} {u : ℝ → ℝ} (hσ : σ < 1) (hb : 0 ≤ b)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t) (hu_bdd : ∀ t ∈ Set.Icc 0 T, u t ≤ M)
    (hu_ineq : ∀ t ∈ Set.Icc 0 T, u t ≤ b * ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * u s) :
    ∀ t ∈ Set.Icc 0 T, u t = 0 := by
  have hle := le_mul_mittagLefflerOne_of_le_add_singularIntegral (a := 0) hσ hb hu_meas hu_nonneg
    hu_bdd fun t ht ↦ by simpa using hu_ineq t ht
  exact fun t ht ↦ le_antisymm (by simpa using hle t ht) (hu_nonneg t ht)

/-- **Exact weakly singular Volterra integral equation for `Real.mittagLefflerOne`**: for `σ < 1`,
`b : ℝ`, and `0 ≤ t`, `v s := Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * s ^ (1 - σ))`
satisfies `v t = 1 + b * ∫ s in Ioo 0 t, (t - s) ^ (-σ) * v s`. -/
theorem mittagLefflerOne_eq_one_add_singularIntegral {σ b t : ℝ} (hσ : σ < 1) (ht : 0 ≤ t) :
    Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * t ^ (1 - σ)) =
      1 + b * ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) *
        Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * s ^ (1 - σ)) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow h1σ.ne', mul_zero, Real.mittagLefflerOne_zero, Set.Ioo_self,
      Measure.restrict_empty, integral_zero_measure, mul_zero, add_zero]
  · let μ := volume.restrict (Set.Ioo 0 t)
    let f : ℝ → ℝ := fun s ↦ (t - s) ^ (-σ) *
      Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * s ^ (1 - σ))
    let bound : ℕ → ℝ → ℝ := fun n s ↦ (t - s) ^ (-σ) * picardTerm σ |b| n t
    have hdom : HasSum (fun n ↦ ∫ s, (t - s) ^ (-σ) * picardTerm σ b n s ∂μ) (∫ s, f s ∂μ) := by
      refine hasSum_integral_of_dominated_convergence bound
        (fun n ↦ (integrableOn_rpow_sub_mul_picardTerm hσ b n t).aestronglyMeasurable) (fun n ↦ ?_)
        (Eventually.of_forall fun _ ↦ (hasSum_picardTerm hσ |b| t).summable.mul_left _) ?_
        (Eventually.of_forall fun s ↦ (hasSum_picardTerm hσ b s).mul_left _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 ≤ (t - s) ^ (-σ) := Real.rpow_nonneg (sub_pos.mpr hs.2).le (-σ)
        have hG1 : 0 < Real.Gamma (1 - σ) := Real.Gamma_pos_of_pos h1σ
        have hGn : 0 < Real.Gamma ((1 - σ) * n + 1) := Real.Gamma_pos_of_pos (by positivity)
        have hsr : 0 ≤ s ^ (1 - σ) := Real.rpow_nonneg hs.1.le (1 - σ)
        have hst : s ^ (1 - σ) ≤ t ^ (1 - σ) := Real.rpow_le_rpow hs.1.le hs.2.le h1σ.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hts]; refine mul_le_mul_of_nonneg_left ?_ hts
        rw [picardTerm, picardTerm, abs_div, abs_of_pos hGn, abs_pow, abs_mul, abs_mul,
          abs_of_pos hG1, abs_of_nonneg hsr]; gcongr
      · have hker : Integrable (fun s ↦ (t - s) ^ (-σ)) μ := by
          simpa [IntegrableOn] using integrableOn_Ioo_rpow_sub_mul_rpow hσ neg_one_lt_zero t
        simpa only [bound, tsum_mul_left] using hker.mul_const (∑' n, picardTerm σ |b| n t)
    have hmul : HasSum (fun n ↦ picardTerm σ b (n + 1) t) (b * ∫ s, f s ∂μ) :=
      (hdom.mul_left b).congr_fun fun n ↦
        (mul_integral_rpow_sub_mul_picardTerm hσ b n ht_pos.le).symm
    have hshift : HasSum (fun n ↦ picardTerm σ b (n + 1) t)
        (Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * t ^ (1 - σ)) - 1) := by
      simpa [Finset.sum_range_one, picardTerm_zero] using
        (hasSum_nat_add_iff' 1).mpr (hasSum_picardTerm hσ b t)
    linarith [hshift.unique hmul]

/-- For `σ < 1` and `b : ℝ`, the Mittag-Leffler resolvent profile
`t ↦ Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * t ^ (1 - σ))` is continuous on
`Set.Ici 0`. -/
theorem continuousOn_mittagLefflerOne_rpow {σ : ℝ} (hσ : σ < 1) (b : ℝ) :
    ContinuousOn
      (fun t : ℝ ↦ Real.mittagLefflerOne (1 - σ) (b * Real.Gamma (1 - σ) * t ^ (1 - σ)))
      (Set.Ici 0) :=
  (Real.contDiff_mittagLefflerOne (sub_pos.mpr hσ)).continuous.comp_continuousOn
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_pos.mpr hσ).le))

end ODE
