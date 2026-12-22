/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Komornik's Integral Energy Decay Theorem and Sharpness

Continuity-free exponential energy decay for nonincreasing nonnegative functions satisfying a
linear tail-integral observability bound (V. Komornik, *Exact Controllability and Stabilization:
The Multiplier Method*, Masson / John Wiley & Sons, Paris, 1994):

1. **Finite-horizon and half-line integral energy decay**:
   - using only `AntitoneOn` interval integrability and uniform discrete multiplier partitions
     `(1 + (v - u) / M) * f v ≤ f u` for `f u = ∫ r in u..T, E r`, establishes the exponential
     tail-integral bound `∫ r in s..T, E r ≤ M * E t₀ * Real.exp (-(s - t₀) / M)` and the global
     pointwise decay bound `E t ≤ E t₀ * Real.exp (1 - (t - t₀) / M)` both on finite horizons
     `[t₀, T]` (`ODE.integral_le_mul_exp_of_antitoneOn_Icc`, `ODE.komornik_exp_decay_on_Icc`) and
     on half-lines `[t₀, ∞)` (`ODE.integral_le_mul_exp_of_antitoneOn_integral_le`,
     `ODE.komornik_exp_decay_of_integral_le`).
2. **Automatic boundary regularization from strict open-interval bounds**:
   - upgrades the strict open-interval estimate `∀ r T, t₀ < r → r < T → ∫ t in r..T, E t ≤ M * E r`
     to all `t₀ ≤ s ≤ T` without right-continuity at `t₀` (`ODE.integral_le_of_strict_integral_le`),
     yielding exponential integral and pointwise decay under strict interior observability bounds
     (`ODE.integral_le_mul_exp_of_antitoneOn_strict_integral_le`,
     `ODE.komornik_exp_decay_of_strict_integral_le`).
3. **Zero-origin specializations, asymptotic vanishing, and improper tail integrals**:
   - specializes to `[0, ∞)` (`ODE.komornik_exp_decay_zero_of_integral_le`,
     `ODE.komornik_exp_decay_zero_of_strict_integral_le`), establishes `E t → 0` as `t → +∞`
     (`ODE.tendsto_atTop_zero_of_komornik`), global `L¹([t₀, ∞))` integrability and improper
     tail-integral decay (`ODE.integrableOn_Ici_of_komornik`,
     `ODE.setIntegral_Ici_le_mul_exp_of_komornik`), and proves the exact equivalence between the
     compact-window and improper tail-integral formulations
     (`ODE.komornik_integral_le_iff_integrableOn_setIntegral_Ici_le`,
     `ODE.komornik_exp_decay_of_setIntegral_Ici_le`).
4. **Non-vacuity and sharpness witnesses**:
   - smooth exponential witness `ODE.komornikExpWitness` certifying joint non-vacuity and exact
     optimality of the decay rate `1 / M` (`ODE.komornikExpWitness_sharp_rate`,
     `ODE.komornikExpWitness_nonvacuity`);
   - discontinuous step witness `ODE.komornikStepWitness` certifying global optimality of the
     universal prefactor `Real.exp 1` (`ODE.komornikStepWitness_sharp_prefactor`,
     `ODE.komornik_exp_one_prefactor_optimal`);
   - positive strictly decreasing `L¹([0, ∞))` power-law witness `ODE.komornikInvSqWitness`
     refuting both the linear Komornik bound and exponential decay
     (`ODE.not_exists_komornik_bound_komornikInvSqWitness`,
     `ODE.not_exists_exp_decay_komornikInvSqWitness`).

## Main declarations

* `ODE.integral_le_mul_exp_of_antitoneOn_Icc`, `ODE.komornik_exp_decay_on_Icc`.
* `ODE.integral_le_mul_exp_of_antitoneOn_integral_le`, `ODE.komornik_exp_decay_of_integral_le`.
* `ODE.integral_le_of_strict_integral_le`,
  `ODE.integral_le_mul_exp_of_antitoneOn_strict_integral_le`,
  `ODE.komornik_exp_decay_of_strict_integral_le`.
* `ODE.komornik_exp_decay_zero_of_integral_le`,
  `ODE.komornik_exp_decay_zero_of_strict_integral_le`,
  `ODE.tendsto_atTop_zero_of_komornik`, `ODE.integrableOn_Ici_of_komornik`,
  `ODE.setIntegral_Ici_le_mul_exp_of_komornik`,
  `ODE.komornik_integral_le_iff_integrableOn_setIntegral_Ici_le`,
  `ODE.komornik_exp_decay_of_setIntegral_Ici_le`.
* `ODE.komornikExpWitness`, `ODE.komornikExpWitness_sharp_rate`,
  `ODE.komornikExpWitness_nonvacuity`.
* `ODE.komornikStepWitness`, `ODE.komornikStepWitness_sharp_prefactor`,
  `ODE.komornik_exp_one_prefactor_optimal`.
* `ODE.komornikInvSqWitness`, `ODE.not_exists_komornik_bound_komornikInvSqWitness`,
  `ODE.not_exists_exp_decay_komornikInvSqWitness`.

## References

* Ben Bakary Junior Siriki, Adama Coulibaly, *Boundary Stabilization of a Degenerate
  Euler-Bernoulli Beam under Axial Force and Time Delay*, arXiv:2512.18179 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Discrete Multiplier Partitions and Exponential Integral Decay -/

section IntegralDecay

private lemma intervalIntegrable_of_antitoneOn_Icc {E : ℝ → ℝ} {t₀ T u v : ℝ}
    (hE_anti : AntitoneOn E (Icc t₀ T)) (hu : t₀ ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
    IntervalIntegrable E volume u v := by
  refine (hE_anti.mono ?_).intervalIntegrable
  rw [uIcc_of_le huv]
  exact fun x hx ↦ ⟨hu.trans hx.1, hx.2.trans hv⟩

private lemma mul_right_endpoint_le_integral_of_antitoneOn_Icc {E : ℝ → ℝ} {t₀ T u v : ℝ}
    (hE_anti : AntitoneOn E (Icc t₀ T)) (hu : t₀ ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
    (v - u) * E v ≤ ∫ r in u..v, E r := by
  have hInt : IntervalIntegrable E volume u v :=
    intervalIntegrable_of_antitoneOn_Icc hE_anti hu huv hv
  have hmono : ∫ r in u..v, E v ≤ ∫ r in u..v, E r :=
    intervalIntegral.integral_mono_on huv intervalIntegrable_const hInt fun r hr ↦
      hE_anti ⟨hu.trans hr.1, hr.2.trans hv⟩ ⟨hu.trans huv, hv⟩ hr.2
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono

private lemma integral_le_mul_left_endpoint_of_antitoneOn_Icc {E : ℝ → ℝ} {t₀ T u v : ℝ}
    (hE_anti : AntitoneOn E (Icc t₀ T)) (hu : t₀ ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
    ∫ r in u..v, E r ≤ (v - u) * E u := by
  have hInt : IntervalIntegrable E volume u v :=
    intervalIntegrable_of_antitoneOn_Icc hE_anti hu huv hv
  have hmono : ∫ r in u..v, E r ≤ ∫ r in u..v, E u :=
    intervalIntegral.integral_mono_on huv hInt intervalIntegrable_const fun r hr ↦
      hE_anti ⟨hu, huv.trans hv⟩ ⟨hu.trans hr.1, hr.2.trans hv⟩ hr.1
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono

private lemma one_add_div_mul_tail_integral_le {E : ℝ → ℝ} {t₀ T M u v : ℝ}
    (hE_anti : AntitoneOn E (Icc t₀ T)) (hM : 0 < M)
    (hu : t₀ ≤ u) (huv : u ≤ v) (hv : v ≤ T)
    (hv_int : ∫ r in v..T, E r ≤ M * E v) :
    (1 + (v - u) / M) * (∫ r in v..T, E r) ≤ ∫ r in u..T, E r := by
  have hInt_uv : IntervalIntegrable E volume u v :=
    intervalIntegrable_of_antitoneOn_Icc hE_anti hu huv hv
  have hInt_vT : IntervalIntegrable E volume v T :=
    intervalIntegrable_of_antitoneOn_Icc hE_anti (hu.trans huv) hv le_rfl
  have hsplit : (∫ r in u..v, E r) + (∫ r in v..T, E r) = ∫ r in u..T, E r :=
    intervalIntegral.integral_add_adjacent_intervals hInt_uv hInt_vT
  have hlow : (v - u) * E v ≤ (∫ r in u..T, E r) - (∫ r in v..T, E r) := by
    linarith [mul_right_endpoint_le_integral_of_antitoneOn_Icc hE_anti hu huv hv, hsplit]
  have hstep : (M + (v - u)) * (∫ r in v..T, E r) ≤ M * (∫ r in u..T, E r) := by
    have h1 : (v - u) * (∫ r in v..T, E r) ≤ (v - u) * (M * E v) :=
      mul_le_mul_of_nonneg_left hv_int (sub_nonneg.mpr huv)
    have h2 : M * ((v - u) * E v) ≤ M * ((∫ r in u..T, E r) - (∫ r in v..T, E r)) :=
      mul_le_mul_of_nonneg_left hlow hM.le
    linarith
  rw [show 1 + (v - u) / M = (M + (v - u)) / M by field_simp, div_mul_eq_mul_div,
    div_le_iff₀ hM]
  linarith

private lemma pow_one_add_div_mul_tail_integral_le {E : ℝ → ℝ} {t₀ M s T : ℝ}
    (hE_anti : AntitoneOn E (Icc t₀ T)) (hM : 0 < M)
    (hE_int : ∀ u ∈ Icc t₀ T, ∫ t in u..T, E t ≤ M * E u)
    (hs : t₀ ≤ s) (hT : s ≤ T) (m : ℕ) (hm : 0 < m) :
    (1 + ((s - t₀) / M) / (m : ℝ)) ^ m * (∫ r in s..T, E r) ≤ M * E t₀ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let grid : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) / (m : ℝ) * (s - t₀)
  let q : ℝ := 1 + ((s - t₀) / M) / (m : ℝ)
  have hq_nonneg : 0 ≤ q := by
    have hsub : 0 ≤ s - t₀ := sub_nonneg.mpr hs
    positivity
  have hgrid_bounds : ∀ k ≤ m, t₀ ≤ grid k ∧ grid k ≤ s := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
    have hdiv_nonneg : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
    have hdiv_le_one : (k : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hk_le
    constructor
    · dsimp [grid]
      nlinarith [sub_nonneg.mpr hs]
    · dsimp [grid]
      nlinarith [sub_nonneg.mpr hs]
  have hind : ∀ k ≤ m, q ^ k * (∫ r in grid k..T, E r) ≤ ∫ r in grid 0..T, E r := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      obtain ⟨huk0, huks⟩ := hgrid_bounds k hk_le
      obtain ⟨huk1_0, huk1_s⟩ := hgrid_bounds (k + 1) hk
      have hmono_k : grid k ≤ grid (k + 1) := by
        dsimp [grid]
        have hstep_pos : 0 ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) - (k : ℝ) / (m : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]; positivity
        nlinarith [sub_nonneg.mpr hs]
      have hdiff : (grid (k + 1) - grid k) / M = ((s - t₀) / M) / (m : ℝ) := by
        dsimp [grid]; push_cast; field_simp; ring
      have hstep : q * (∫ r in grid (k + 1)..T, E r) ≤ ∫ r in grid k..T, E r := by
        dsimp [q]; rw [← hdiff]
        exact one_add_div_mul_tail_integral_le hE_anti hM huk0 hmono_k (huk1_s.trans hT)
          (hE_int (grid (k + 1)) ⟨huk1_0, huk1_s.trans hT⟩)
      calc
        q ^ (k + 1) * (∫ r in grid (k + 1)..T, E r)
            = q ^ k * (q * (∫ r in grid (k + 1)..T, E r)) := by ring
        _ ≤ q ^ k * (∫ r in grid k..T, E r) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg hq_nonneg k)
        _ ≤ ∫ r in grid 0..T, E r := ih hk_le
  have hgrid0 : grid 0 = t₀ := by simp [grid]
  have hgridm : grid m = s := by dsimp [grid]; rw [div_self hm_pos.ne', one_mul, add_sub_cancel]
  have hmain := hind m le_rfl
  rw [hgridm, hgrid0] at hmain
  exact hmain.trans (hE_int t₀ ⟨le_rfl, hs.trans hT⟩)

/-- **Finite-horizon Komornik integral decay**: if `E : ℝ → ℝ` is nonincreasing on `[t₀, T]` and
satisfies `∫ t in u..T, E t ≤ M * E u` for all `u ∈ [t₀, T]` with `0 < M`, then
`∫ r in s..T, E r ≤ M * E t₀ * Real.exp (-(s - t₀) / M)` for all `s ∈ [t₀, T]`. -/
theorem integral_le_mul_exp_of_antitoneOn_Icc {E : ℝ → ℝ} {t₀ M s T : ℝ}
    (hE_anti : AntitoneOn E (Icc t₀ T))
    (hM : 0 < M)
    (hE_int : ∀ u ∈ Icc t₀ T, ∫ t in u..T, E t ≤ M * E u)
    (hs : t₀ ≤ s) (hT : s ≤ T) :
    ∫ r in s..T, E r ≤ M * E t₀ * Real.exp (-(s - t₀) / M) := by
  let x : ℝ := (s - t₀) / M
  have htend :
      Tendsto (fun n : ℕ ↦ (1 + x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) * (∫ r in s..T, E r))
        atTop (𝓝 (Real.exp x * (∫ r in s..T, E r))) := by
    have hexp : Tendsto (fun n : ℕ ↦ (1 + x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1))
        atTop (𝓝 (Real.exp x)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (Real.tendsto_one_add_div_pow_exp x)
    exact hexp.mul_const (∫ r in s..T, E r)
  have hbound : ∀ n : ℕ,
      (1 + x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) * (∫ r in s..T, E r) ≤ M * E t₀ :=
    fun n ↦ pow_one_add_div_mul_tail_integral_le hE_anti hM hE_int hs hT (n + 1) (Nat.succ_pos n)
  have hexp_mul_le : Real.exp x * (∫ r in s..T, E r) ≤ M * E t₀ :=
    le_of_tendsto htend (Eventually.of_forall hbound)
  have hmul := mul_le_mul_of_nonneg_right hexp_mul_le (Real.exp_nonneg (-x))
  have hcancel : Real.exp x * (∫ r in s..T, E r) * Real.exp (-x) = ∫ r in s..T, E r := by
    calc
      Real.exp x * (∫ r in s..T, E r) * Real.exp (-x)
          = (Real.exp x * Real.exp (-x)) * (∫ r in s..T, E r) := by ring
      _ = Real.exp (x + -x) * (∫ r in s..T, E r) := by rw [← Real.exp_add]
      _ = ∫ r in s..T, E r := by simp
  rw [hcancel] at hmul
  have hx : -x = -(s - t₀) / M := by dsimp [x]; ring
  rwa [hx] at hmul

/-- **Finite-horizon Komornik pointwise exponential decay**: if `E : ℝ → ℝ` is nonnegative and
nonincreasing on `[t₀, T]` and satisfies `∫ τ in u..T, E τ ≤ M * E u` for all `u ∈ [t₀, T]` with
`0 < M`, then `E t ≤ E t₀ * Real.exp (1 - (t - t₀) / M)` for every `t ∈ [t₀, T]`. -/
theorem komornik_exp_decay_on_Icc {E : ℝ → ℝ} {t₀ M T t : ℝ}
    (hE_nonneg : ∀ τ ∈ Icc t₀ T, 0 ≤ E τ)
    (hE_anti : AntitoneOn E (Icc t₀ T))
    (hM : 0 < M)
    (hE_int : ∀ u ∈ Icc t₀ T, ∫ τ in u..T, E τ ≤ M * E u)
    (ht₀ : t₀ ≤ t) (htT : t ≤ T) :
    E t ≤ E t₀ * Real.exp (1 - (t - t₀) / M) := by
  by_cases hshort : t ≤ t₀ + M
  · have hexp_ge_one : 1 ≤ Real.exp (1 - (t - t₀) / M) := by
      have harg_nonneg : 0 ≤ 1 - (t - t₀) / M := by
        rw [sub_nonneg, div_le_one hM]
        linarith
      exact Real.one_le_exp harg_nonneg
    have hEt_le : E t ≤ E t₀ := hE_anti ⟨le_rfl, ht₀.trans htT⟩ ⟨ht₀, htT⟩ ht₀
    have hE0_nonneg : 0 ≤ E t₀ := hE_nonneg t₀ ⟨le_rfl, ht₀.trans htT⟩
    calc
      E t ≤ E t₀ := hEt_le
      _ = E t₀ * 1 := (mul_one _).symm
      _ ≤ E t₀ * Real.exp (1 - (t - t₀) / M) :=
          mul_le_mul_of_nonneg_left hexp_ge_one hE0_nonneg
  · push Not at hshort
    have hE_anti_t : AntitoneOn E (Icc t₀ t) :=
      hE_anti.mono fun τ hτ ↦ ⟨hτ.1, hτ.2.trans htT⟩
    have hE_int_t : ∀ u ∈ Icc t₀ t, ∫ τ in u..t, E τ ≤ M * E u := by
      intro u hu
      have hInt_ut : IntervalIntegrable E volume u t :=
        intervalIntegrable_of_antitoneOn_Icc hE_anti hu.1 hu.2 htT
      have hInt_tT : IntervalIntegrable E volume t T :=
        intervalIntegrable_of_antitoneOn_Icc hE_anti ht₀ htT le_rfl
      have hsplit : (∫ τ in u..t, E τ) + (∫ τ in t..T, E τ) = ∫ τ in u..T, E τ :=
        intervalIntegral.integral_add_adjacent_intervals hInt_ut hInt_tT
      have htail_nonneg : 0 ≤ ∫ τ in t..T, E τ :=
        intervalIntegral.integral_nonneg htT fun τ hτ ↦ hE_nonneg τ ⟨ht₀.trans hτ.1, hτ.2⟩
      linarith [hE_int u ⟨hu.1, hu.2.trans htT⟩]
    have hs₀ : t₀ ≤ t - M := by linarith
    have hst : t - M ≤ t := by linarith
    have hlow : M * E t ≤ ∫ r in (t - M)..t, E r := by
      have h := mul_right_endpoint_le_integral_of_antitoneOn_Icc hE_anti_t hs₀ hst le_rfl
      simpa [sub_sub_cancel] using h
    have hupp : ∫ r in (t - M)..t, E r ≤ M * E t₀ * Real.exp (-((t - M) - t₀) / M) :=
      integral_le_mul_exp_of_antitoneOn_Icc hE_anti_t hM hE_int_t hs₀ hst
    have hexp_eq : -((t - M) - t₀) / M = 1 - (t - t₀) / M := by
      field_simp
      ring
    rw [hexp_eq] at hupp
    have hM_mul : M * E t ≤ M * (E t₀ * Real.exp (1 - (t - t₀) / M)) := by
      linarith
    exact le_of_mul_le_mul_left hM_mul hM

/-- **Komornik's exponential tail-integral decay on half-lines**: if `E : ℝ → ℝ` is nonincreasing
on `[t₀, ∞)` and satisfies `∫ t in u..T', E t ≤ M * E u` for all `t₀ ≤ u ≤ T'` with `0 < M`, then
`∫ r in s..T, E r ≤ M * E t₀ * Real.exp (-(s - t₀) / M)` for all `t₀ ≤ s ≤ T`. -/
theorem integral_le_mul_exp_of_antitoneOn_integral_le {E : ℝ → ℝ} {t₀ M s T : ℝ}
    (hE_anti : AntitoneOn E (Ici t₀)) (hM : 0 < M)
    (hE_int : ∀ u T', t₀ ≤ u → u ≤ T' → ∫ t in u..T', E t ≤ M * E u)
    (hs : t₀ ≤ s) (hT : s ≤ T) :
    ∫ r in s..T, E r ≤ M * E t₀ * Real.exp (-(s - t₀) / M) :=
  integral_le_mul_exp_of_antitoneOn_Icc
    (hE_anti.mono Icc_subset_Ici_self) hM (fun u hu ↦ hE_int u T hu.1 hu.2) hs hT

/-- **Komornik's integral energy decay theorem**: if `E : ℝ → ℝ` is nonnegative and nonincreasing
on `[t₀, ∞)` and satisfies `∫ τ in s..T, E τ ≤ M * E s` for all `t₀ ≤ s ≤ T` with `0 < M`, then
`E t ≤ E t₀ * Real.exp (1 - (t - t₀) / M)` for all `t ≥ t₀`. -/
theorem komornik_exp_decay_of_integral_le {E : ℝ → ℝ} {t₀ M t : ℝ}
    (hE_nonneg : ∀ τ, t₀ ≤ τ → 0 ≤ E τ) (hE_anti : AntitoneOn E (Ici t₀)) (hM : 0 < M)
    (hE_int : ∀ s T, t₀ ≤ s → s ≤ T → ∫ τ in s..T, E τ ≤ M * E s) (ht : t₀ ≤ t) :
    E t ≤ E t₀ * Real.exp (1 - (t - t₀) / M) :=
  komornik_exp_decay_on_Icc (fun τ hτ ↦ hE_nonneg τ hτ.1) (hE_anti.mono Icc_subset_Ici_self) hM
    (fun u hu ↦ hE_int u t hu.1 hu.2) ht le_rfl

end IntegralDecay

/-! ### 2. Boundary Regularization from Strict Open-Interval Estimates -/

section StrictUpgrade

/-- **Boundary regularization for Komornik's integral bound**: if `E : ℝ → ℝ` is nonnegative and
nonincreasing on `[t₀, ∞)` and satisfies the strict open-interval estimate
`∫ t in r..T', E t ≤ M * E r` for all `t₀ < r < T'` with `0 ≤ M`, then the closed-endpoint bound
`∫ t in s..T, E t ≤ M * E s` holds for all `t₀ ≤ s ≤ T` without assuming right-continuity at `t₀`.
-/
theorem integral_le_of_strict_integral_le {E : ℝ → ℝ} {t₀ M s T : ℝ}
    (hE_nonneg : ∀ t, t₀ ≤ t → 0 ≤ E t)
    (hE_anti : AntitoneOn E (Ici t₀))
    (hM : 0 ≤ M)
    (hE_strict : ∀ r T', t₀ < r → r < T' → ∫ t in r..T', E t ≤ M * E r)
    (hs : t₀ ≤ s) (hT : s ≤ T) :
    ∫ t in s..T, E t ≤ M * E s := by
  rcases eq_or_lt_of_le hT with rfl | hsT
  · simp only [intervalIntegral.integral_same]
    exact mul_nonneg hM (hE_nonneg s hs)
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hEs_nonneg : 0 ≤ E s := hE_nonneg s hs
    have hdenom_pos : 0 < E s + 1 := by linarith
    let ε : ℝ := min ((T - s) / 2) (δ / (E s + 1))
    have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hδ hdenom_pos)
    have hε_lt : ε < T - s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let r : ℝ := s + ε
    have hsr : s ≤ r := by dsimp [r]; linarith
    have hrT_lt : r < T := by dsimp [r]; linarith
    have ht₀r_lt : t₀ < r := by dsimp [r]; linarith
    have hE_anti_Icc : AntitoneOn E (Icc t₀ T) := hE_anti.mono Icc_subset_Ici_self
    have hInt_sr : IntervalIntegrable E volume s r :=
      intervalIntegrable_of_antitoneOn_Icc hE_anti_Icc hs hsr hrT_lt.le
    have hInt_rT : IntervalIntegrable E volume r T :=
      intervalIntegrable_of_antitoneOn_Icc hE_anti_Icc (hs.trans hsr) hrT_lt.le le_rfl
    have hsplit : (∫ t in s..r, E t) + (∫ t in r..T, E t) = ∫ t in s..T, E t :=
      intervalIntegral.integral_add_adjacent_intervals hInt_sr hInt_rT
    have hhead : ∫ t in s..r, E t ≤ ε * E s := by
      have h := integral_le_mul_left_endpoint_of_antitoneOn_Icc hE_anti_Icc hs hsr hrT_lt.le
      simpa [r] using h
    have htail : ∫ t in r..T, E t ≤ M * E s := by
      have hr_le : E r ≤ E s := hE_anti hs (hs.trans hsr) hsr
      exact (hE_strict r T ht₀r_lt hrT_lt).trans (mul_le_mul_of_nonneg_left hr_le hM)
    have hεEs_le : ε * E s ≤ δ := by
      have hε_le : ε ≤ δ / (E s + 1) := min_le_right _ _
      calc
        ε * E s ≤ (δ / (E s + 1)) * E s := mul_le_mul_of_nonneg_right hε_le hEs_nonneg
        _ ≤ (δ / (E s + 1)) * (E s + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hδ.le hdenom_pos.le)
        _ = δ := div_mul_cancel₀ δ hdenom_pos.ne'
    linarith

/-- **Komornik's exponential tail-integral decay from strict open-interval bounds**: if `E : ℝ → ℝ`
is nonnegative and nonincreasing on `[t₀, ∞)` and satisfies `∫ t in r..T', E t ≤ M * E r` for all
`t₀ < r < T'` with `0 < M`, then `∫ r in s..T, E r ≤ M * E t₀ * Real.exp (-(s - t₀) / M)` for all
`t₀ ≤ s ≤ T`. -/
theorem integral_le_mul_exp_of_antitoneOn_strict_integral_le {E : ℝ → ℝ} {t₀ M s T : ℝ}
    (hE_nonneg : ∀ t, t₀ ≤ t → 0 ≤ E t) (hE_anti : AntitoneOn E (Ici t₀)) (hM : 0 < M)
    (hE_strict : ∀ r T', t₀ < r → r < T' → ∫ t in r..T', E t ≤ M * E r)
    (hs : t₀ ≤ s) (hT : s ≤ T) :
    ∫ r in s..T, E r ≤ M * E t₀ * Real.exp (-(s - t₀) / M) :=
  integral_le_mul_exp_of_antitoneOn_integral_le hE_anti hM
    (fun u T' hu hT' ↦ integral_le_of_strict_integral_le (s := u) (T := T')
      hE_nonneg hE_anti hM.le hE_strict hu hT') hs hT

/-- **Komornik's integral energy decay theorem under strict open-interval bounds**: if `E : ℝ → ℝ`
is nonnegative and nonincreasing on `[t₀, ∞)` and satisfies `∫ τ in r..T, E τ ≤ M * E r` for all
`t₀ < r < T` with `0 < M`, then `E t ≤ E t₀ * Real.exp (1 - (t - t₀) / M)` for all `t ≥ t₀`. -/
theorem komornik_exp_decay_of_strict_integral_le {E : ℝ → ℝ} {t₀ M t : ℝ}
    (hE_nonneg : ∀ τ, t₀ ≤ τ → 0 ≤ E τ) (hE_anti : AntitoneOn E (Ici t₀)) (hM : 0 < M)
    (hE_strict : ∀ r T, t₀ < r → r < T → ∫ τ in r..T, E τ ≤ M * E r) (ht : t₀ ≤ t) :
    E t ≤ E t₀ * Real.exp (1 - (t - t₀) / M) :=
  komornik_exp_decay_of_integral_le hE_nonneg hE_anti hM
    (fun s T hs hT ↦ integral_le_of_strict_integral_le (s := s) (T := T)
      hE_nonneg hE_anti hM.le hE_strict hs hT) ht

end StrictUpgrade

/-! ### 3. Zero-Origin Specializations, Asymptotic Vanishing, and Tail Integrals -/

section HalfLineCorollaries

/-- **Zero-origin Komornik exponential decay**: if `E : ℝ → ℝ` is nonnegative and nonincreasing on
`[0, ∞)` and satisfies `∫ τ in s..T, E τ ≤ M * E s` for all `0 ≤ s ≤ T` with `0 < M`, then
`E t ≤ E 0 * Real.exp (1 - t / M)` for all `t ≥ 0`. -/
theorem komornik_exp_decay_zero_of_integral_le {E : ℝ → ℝ} {M t : ℝ}
    (hE_nonneg : ∀ τ, 0 ≤ τ → 0 ≤ E τ)
    (hE_anti : AntitoneOn E (Ici 0))
    (hM : 0 < M)
    (hE_int : ∀ s T, 0 ≤ s → s ≤ T → ∫ τ in s..T, E τ ≤ M * E s)
    (ht : 0 ≤ t) :
    E t ≤ E 0 * Real.exp (1 - t / M) := by
  simpa using komornik_exp_decay_of_integral_le hE_nonneg hE_anti hM hE_int ht

/-- **Zero-origin Komornik exponential decay under strict open-interval bounds**: if `E : ℝ → ℝ` is
nonnegative and nonincreasing on `[0, ∞)` and satisfies `∫ τ in r..T, E τ ≤ M * E r` for all
`0 < r < T` with `0 < M`, then `E t ≤ E 0 * Real.exp (1 - t / M)` for all `t ≥ 0`. -/
theorem komornik_exp_decay_zero_of_strict_integral_le {E : ℝ → ℝ} {M t : ℝ}
    (hE_nonneg : ∀ τ, 0 ≤ τ → 0 ≤ E τ)
    (hE_anti : AntitoneOn E (Ici 0))
    (hM : 0 < M)
    (hE_strict : ∀ r T, 0 < r → r < T → ∫ τ in r..T, E τ ≤ M * E r)
    (ht : 0 ≤ t) :
    E t ≤ E 0 * Real.exp (1 - t / M) := by
  simpa using komornik_exp_decay_of_strict_integral_le hE_nonneg hE_anti hM hE_strict ht

/-- **Asymptotic vanishing from Komornik's integral inequality**: if `E : ℝ → ℝ` is nonnegative and
nonincreasing on `[t₀, ∞)` and satisfies `∫ t in s..T, E t ≤ M * E s` for all `t₀ ≤ s ≤ T` with
`0 < M`, then `E t → 0` as `t → +∞`. -/
theorem tendsto_atTop_zero_of_komornik {E : ℝ → ℝ} {t₀ M : ℝ}
    (hE_nonneg : ∀ t, t₀ ≤ t → 0 ≤ E t)
    (hE_anti : AntitoneOn E (Ici t₀))
    (hM : 0 < M)
    (hE_int : ∀ s T, t₀ ≤ s → s ≤ T → ∫ t in s..T, E t ≤ M * E s) :
    Tendsto E atTop (𝓝 0) := by
  have hupper_tendsto :
      Tendsto (fun t : ℝ ↦ E t₀ * Real.exp (1 - (t - t₀) / M)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ 1 - (t - t₀) / M) atTop atBot := by
      have hdiv : Tendsto (fun t : ℝ ↦ (t - t₀) / M) atTop atTop :=
        (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).atTop_div_const hM
      have hneg : Tendsto (fun t : ℝ ↦ -((t - t₀) / M)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hdiv
      simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop 1 hneg
    simpa [mul_zero] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact hE_nonneg t ht
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact komornik_exp_decay_of_integral_le hE_nonneg hE_anti hM hE_int ht

private lemma integrableOn_Ici_of_antitoneOn_top_integral_le {E : ℝ → ℝ} {t₀ B : ℝ}
    (hE_nonneg : ∀ t, t₀ ≤ t → 0 ≤ E t) (hE_anti : AntitoneOn E (Ici t₀))
    (hB : ∀ T, t₀ ≤ T → ∫ t in t₀..T, E t ≤ B) :
    IntegrableOn E (Ici t₀) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B t₀
    (b := fun n : ℕ ↦ t₀ + (n : ℝ)) (l := atTop) ?_ ?_ ?_
  · intro n
    have hn : t₀ ≤ t₀ + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hInt : IntervalIntegrable E volume t₀ (t₀ + (n : ℝ)) :=
      intervalIntegrable_of_antitoneOn_Icc (hE_anti.mono Icc_subset_Ici_self) le_rfl hn le_rfl
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).mp hInt
  · exact tendsto_atTop_add_const_left atTop t₀ tendsto_natCast_atTop_atTop
  · refine Eventually.of_forall fun n ↦ ?_
    have hn : t₀ ≤ t₀ + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hnorm_eq :
        ∫ x in t₀..(t₀ + (n : ℝ)), ‖E x‖ = ∫ x in t₀..(t₀ + (n : ℝ)), E x := by
      refine intervalIntegral.integral_congr_ae ?_
      refine ae_of_all _ fun x hx ↦ ?_
      rw [uIoc_of_le hn] at hx
      exact Real.norm_of_nonneg (hE_nonneg x (le_of_lt hx.1))
    rw [hnorm_eq]
    exact hB (t₀ + (n : ℝ)) hn

/-- **Global half-line integrability from Komornik's integral inequality**: if `E : ℝ → ℝ` is
nonnegative and nonincreasing on `[t₀, ∞)` and satisfies `∫ t in s..T, E t ≤ M * E s` for all
`t₀ ≤ s ≤ T`, then `E` is Lebesgue integrable on `[t₀, ∞)`. -/
theorem integrableOn_Ici_of_komornik {E : ℝ → ℝ} {t₀ M : ℝ}
    (hE_nonneg : ∀ t, t₀ ≤ t → 0 ≤ E t)
    (hE_anti : AntitoneOn E (Ici t₀))
    (hE_int : ∀ s T, t₀ ≤ s → s ≤ T → ∫ t in s..T, E t ≤ M * E s) :
    IntegrableOn E (Ici t₀) volume :=
  integrableOn_Ici_of_antitoneOn_top_integral_le hE_nonneg hE_anti
    (fun T hT ↦ hE_int t₀ T le_rfl hT)

private lemma setIntegral_Ici_le_of_intervalIntegral_le {E : ℝ → ℝ} {s B : ℝ}
    (hInt : IntegrableOn E (Ici s) volume)
    (hB : ∀ n : ℕ, ∫ t in s..(s + (n : ℝ)), E t ≤ B) :
    ∫ t in Ici s, E t ≤ B := by
  have hInt_Ioi : IntegrableOn E (Ioi s) volume := by rwa [← integrableOn_Ici_iff_integrableOn_Ioi]
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have htend :
      Tendsto (fun n : ℕ ↦ ∫ t in s..(s + (n : ℝ)), E t) atTop (𝓝 (∫ t in Ioi s, E t)) :=
    intervalIntegral_tendsto_integral_Ioi s hInt_Ioi
      (tendsto_atTop_add_const_left atTop s tendsto_natCast_atTop_atTop)
  exact le_of_tendsto htend (Eventually.of_forall hB)

/-- **Exponential decay of improper tail integrals**: if `E : ℝ → ℝ` is nonnegative and
nonincreasing on `[t₀, ∞)` and satisfies `∫ t in u..T, E t ≤ M * E u` for all `t₀ ≤ u ≤ T` with
`0 < M`, then `∫ t in Ici s, E t ≤ M * E t₀ * Real.exp (-(s - t₀) / M)` for all `s ≥ t₀`. -/
theorem setIntegral_Ici_le_mul_exp_of_komornik {E : ℝ → ℝ} {t₀ M s : ℝ}
    (hE_nonneg : ∀ t, t₀ ≤ t → 0 ≤ E t) (hE_anti : AntitoneOn E (Ici t₀)) (hM : 0 < M)
    (hE_int : ∀ u T, t₀ ≤ u → u ≤ T → ∫ t in u..T, E t ≤ M * E u) (hs : t₀ ≤ s) :
    ∫ t in Ici s, E t ≤ M * E t₀ * Real.exp (-(s - t₀) / M) :=
  setIntegral_Ici_le_of_intervalIntegral_le
    ((integrableOn_Ici_of_komornik hE_nonneg hE_anti hE_int).mono_set (Ici_subset_Ici.mpr hs))
    fun n ↦ integral_le_mul_exp_of_antitoneOn_integral_le hE_anti hM hE_int hs
      (le_add_of_nonneg_right (Nat.cast_nonneg n))

/-- **Equivalence between compact-window and improper tail-integral Komornik bounds**: for a
nonnegative nonincreasing function `E : ℝ → ℝ` on `[t₀, ∞)`, the compact-window estimate
`∀ s T, t₀ ≤ s → s ≤ T → ∫ t in s..T, E t ≤ M * E s` holds if and only if `E` is Lebesgue
integrable on `[t₀, ∞)` and `∀ s, t₀ ≤ s → ∫ t in Ici s, E t ≤ M * E s`. -/
theorem komornik_integral_le_iff_integrableOn_setIntegral_Ici_le {E : ℝ → ℝ} {t₀ M : ℝ}
    (hE_nonneg : ∀ t, t₀ ≤ t → 0 ≤ E t) (hE_anti : AntitoneOn E (Ici t₀)) :
    (∀ s T, t₀ ≤ s → s ≤ T → ∫ t in s..T, E t ≤ M * E s) ↔
      IntegrableOn E (Ici t₀) volume ∧ ∀ s, t₀ ≤ s → ∫ t in Ici s, E t ≤ M * E s := by
  constructor
  · intro hE_int
    have hInt₀ : IntegrableOn E (Ici t₀) volume :=
      integrableOn_Ici_of_komornik hE_nonneg hE_anti hE_int
    exact ⟨hInt₀, fun s hs ↦ setIntegral_Ici_le_of_intervalIntegral_le
      (hInt₀.mono_set (Ici_subset_Ici.mpr hs))
      fun n ↦ hE_int s (s + (n : ℝ)) hs (le_add_of_nonneg_right (Nat.cast_nonneg n))⟩
  · rintro ⟨hInt₀, htail⟩ s T hs hT
    have hInt_s : IntegrableOn E (Ici s) volume := hInt₀.mono_set (Ici_subset_Ici.mpr hs)
    rw [intervalIntegral.integral_of_le hT]
    have hmono : ∫ t in Ioc s T, E t ≤ ∫ t in Ici s, E t := by
      refine setIntegral_mono_set hInt_s ?_ (Eventually.of_forall fun t ht ↦ le_of_lt ht.1)
      exact (ae_restrict_iff' measurableSet_Ici).mpr
        (ae_of_all _ fun t ht ↦ hE_nonneg t (hs.trans ht))
    exact hmono.trans (htail s hs)

/-- **Komornik's exponential decay from improper tail-integral bounds**: if `E : ℝ → ℝ` is
nonnegative, nonincreasing, and Lebesgue integrable on `[t₀, ∞)`, and satisfies
`∫ τ in Ici s, E τ ≤ M * E s` for all `s ≥ t₀` with `0 < M`, then
`E t ≤ E t₀ * Real.exp (1 - (t - t₀) / M)` for all `t ≥ t₀`. -/
theorem komornik_exp_decay_of_setIntegral_Ici_le {E : ℝ → ℝ} {t₀ M t : ℝ}
    (hE_nonneg : ∀ τ, t₀ ≤ τ → 0 ≤ E τ) (hE_anti : AntitoneOn E (Ici t₀))
    (hE_int_Ici : IntegrableOn E (Ici t₀) volume) (hM : 0 < M)
    (hE_tail : ∀ s, t₀ ≤ s → ∫ τ in Ici s, E τ ≤ M * E s) (ht : t₀ ≤ t) :
    E t ≤ E t₀ * Real.exp (1 - (t - t₀) / M) :=
  komornik_exp_decay_of_integral_le hE_nonneg hE_anti hM
    ((komornik_integral_le_iff_integrableOn_setIntegral_Ici_le hE_nonneg hE_anti).mpr
      ⟨hE_int_Ici, hE_tail⟩) ht

end HalfLineCorollaries

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-! #### 4.1 Smooth exponential witness and optimality of the decay rate `1 / M` -/

/-- Canonical smooth exponential trajectory `t ↦ E₀ * Real.exp (-t / M)` attaining Komornik's
decay rate `1 / M`. -/
@[expose]
def komornikExpWitness (E₀ M t : ℝ) : ℝ :=
  E₀ * Real.exp (-t / M)

/-- Explicit defining formula for `ODE.komornikExpWitness`. -/
@[simp, grind =]
theorem komornikExpWitness_apply (E₀ M t : ℝ) :
    komornikExpWitness E₀ M t = E₀ * Real.exp (-t / M) :=
  rfl

@[grind =]
theorem komornikExpWitness_zero (E₀ M : ℝ) :
    komornikExpWitness E₀ M 0 = E₀ := by
  simp [komornikExpWitness]

/-- `ODE.komornikExpWitness E₀ M` is strictly positive everywhere when `0 < E₀`. -/
theorem komornikExpWitness_pos {E₀ M : ℝ} (hE₀ : 0 < E₀) (t : ℝ) :
    0 < komornikExpWitness E₀ M t :=
  mul_pos hE₀ (Real.exp_pos _)

/-- `ODE.komornikExpWitness E₀ M` is strictly decreasing on `ℝ` when `0 < E₀` and `0 < M`. -/
theorem strictAnti_komornikExpWitness {E₀ M : ℝ} (hE₀ : 0 < E₀) (hM : 0 < M) :
    StrictAnti (komornikExpWitness E₀ M) := by
  intro a b hab
  simp only [komornikExpWitness_apply]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hE₀
  exact div_lt_div_of_pos_right (neg_lt_neg hab) hM

/-- `ODE.komornikExpWitness E₀ M` is nonincreasing on `[0, ∞)` when `0 ≤ E₀` and `0 < M`. -/
theorem antitoneOn_komornikExpWitness {E₀ M : ℝ} (hE₀ : 0 ≤ E₀) (hM : 0 < M) :
    AntitoneOn (komornikExpWitness E₀ M) (Ici 0) := by
  intro a _ b _ hab
  simp only [komornikExpWitness_apply]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hE₀
  exact div_le_div_of_nonneg_right (neg_le_neg hab) hM.le

/-- Exact interval integral identity for `ODE.komornikExpWitness E₀ M` when `0 < M`. -/
theorem integral_komornikExpWitness {E₀ M : ℝ} (hM : 0 < M) (s T : ℝ) :
    ∫ t in s..T, komornikExpWitness E₀ M t =
      M * (komornikExpWitness E₀ M s - komornikExpWitness E₀ M T) := by
  have hderiv : ∀ t ∈ uIcc s T,
      HasDerivAt (fun τ ↦ -M * komornikExpWitness E₀ M τ) (komornikExpWitness E₀ M t) t := by
    intro t _
    have hlin : HasDerivAt (fun τ : ℝ ↦ -τ / M) (-1 / M) t := by
      simpa [neg_div] using ((hasDerivAt_id t).neg.div_const M)
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ / M)) (Real.exp (-t / M) * (-1 / M)) t :=
      hlin.exp
    have hmul : HasDerivAt (fun τ : ℝ ↦ -M * (E₀ * Real.exp (-τ / M)))
        (-M * (E₀ * (Real.exp (-t / M) * (-1 / M)))) t :=
      (hexp.const_mul E₀).const_mul (-M)
    have hd_eq :
        -M * (E₀ * (Real.exp (-t / M) * (-1 / M))) = komornikExpWitness E₀ M t := by
      simp only [komornikExpWitness_apply]
      field_simp [hM.ne']
    rwa [hd_eq] at hmul
  have hcont : IntervalIntegrable (komornikExpWitness E₀ M) volume s T := by
    refine Continuous.intervalIntegrable ?_ s T
    unfold komornikExpWitness
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  ring

/-- `ODE.komornikExpWitness E₀ M` satisfies Komornik's integral inequality with constant `M` on
every compact interval `[s, T]` when `0 ≤ E₀` and `0 < M`. -/
theorem integral_komornikExpWitness_le {E₀ M s T : ℝ} (hE₀ : 0 ≤ E₀) (hM : 0 < M) :
    ∫ t in s..T, komornikExpWitness E₀ M t ≤ M * komornikExpWitness E₀ M s := by
  rw [integral_komornikExpWitness hM s T]
  have hT_nonneg : 0 ≤ komornikExpWitness E₀ M T :=
    mul_nonneg hE₀ (Real.exp_nonneg _)
  nlinarith

/-- **Optimality of the exponential decay rate `1 / M`**: for `0 < E₀`, `0 < M`, and any faster
rate `ω > 1 / M`, no constant `C : ℝ` can satisfy `komornikExpWitness E₀ M t ≤ C * exp (-ω * t)`
for all `t ≥ 0`. -/
theorem komornikExpWitness_sharp_rate {E₀ M ω : ℝ} (hE₀ : 0 < E₀) (hM : 0 < M)
    (hω : 1 / M < ω) :
    ¬ ∃ C : ℝ, ∀ t, 0 ≤ t → komornikExpWitness E₀ M t ≤ C * Real.exp (-ω * t) := by
  rintro ⟨C, hC⟩
  have hMω : 1 < ω * M := (div_lt_iff₀ hM).mp hω
  let δ : ℝ := (ω * M - 1) / M
  have hδ : 0 < δ := div_pos (sub_pos.mpr hMω) hM
  let t : ℝ := (max C 0 / E₀ + 1) / δ
  have ht_pos : 0 < t := div_pos (by positivity) hδ
  have ht_bound := mul_le_mul_of_nonneg_right (hC t ht_pos.le) (Real.exp_nonneg (ω * t))
  have hleft : komornikExpWitness E₀ M t * Real.exp (ω * t) = E₀ * Real.exp (δ * t) := by
    simp only [komornikExpWitness_apply, δ]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp [hM.ne']
    ring
  have hright : C * Real.exp (-ω * t) * Real.exp (ω * t) = C := by
    rw [mul_assoc, ← Real.exp_add]
    simp
  rw [hleft, hright] at ht_bound
  have hlin_le_exp : E₀ * (1 + δ * t) ≤ E₀ * Real.exp (δ * t) := by
    refine mul_le_mul_of_nonneg_left ?_ hE₀.le
    linarith [Real.add_one_le_exp (δ * t)]
  have hδt : δ * t = max C 0 / E₀ + 1 := mul_div_cancel₀ _ hδ.ne'
  have hcalc : E₀ * (1 + δ * t) = 2 * E₀ + max C 0 := by
    rw [hδt]
    field_simp [hE₀.ne']
    ring
  linarith [le_max_left C 0]

/-- **Joint non-vacuity and rate-sharpness of Komornik's theorem**: for every `0 < E₀` and `0 < M`,
`ODE.komornikExpWitness E₀ M` simultaneously inhabits every hypothesis of Komornik's integral
decay theorem with constant `M`, satisfies `E t ≤ E 0 * Real.exp (1 - t / M)` on `[0, ∞)`, and
refutes every exponential decay rate `ω > 1 / M`. -/
theorem komornikExpWitness_nonvacuity {E₀ M : ℝ} (hE₀ : 0 < E₀) (hM : 0 < M) :
    komornikExpWitness E₀ M 0 = E₀ ∧
      StrictAnti (komornikExpWitness E₀ M) ∧
      (∀ t, 0 ≤ t → 0 ≤ komornikExpWitness E₀ M t) ∧
      AntitoneOn (komornikExpWitness E₀ M) (Ici 0) ∧
      (∀ s T, 0 ≤ s → s ≤ T →
        ∫ t in s..T, komornikExpWitness E₀ M t ≤ M * komornikExpWitness E₀ M s) ∧
      (∀ t, 0 ≤ t →
        komornikExpWitness E₀ M t ≤ komornikExpWitness E₀ M 0 * Real.exp (1 - t / M)) ∧
      (∀ ω, 1 / M < ω →
        ¬ ∃ C : ℝ, ∀ t, 0 ≤ t → komornikExpWitness E₀ M t ≤ C * Real.exp (-ω * t)) := by
  refine ⟨komornikExpWitness_zero E₀ M,
    strictAnti_komornikExpWitness hE₀ hM,
    fun t _ ↦ (komornikExpWitness_pos hE₀ t).le,
    antitoneOn_komornikExpWitness hE₀.le hM,
    fun _ _ _ _ ↦ integral_komornikExpWitness_le hE₀.le hM,
    fun t ht ↦ komornik_exp_decay_zero_of_integral_le
      (fun τ _ ↦ (komornikExpWitness_pos hE₀ τ).le)
      (antitoneOn_komornikExpWitness hE₀.le hM) hM
      (fun _ _ _ _ ↦ integral_komornikExpWitness_le hE₀.le hM) ht,
    fun ω hω ↦ komornikExpWitness_sharp_rate hE₀ hM hω⟩

/-! #### 4.2 Discontinuous step witness and global optimality of `Real.exp 1` -/

/-- Canonical antitone indicator `t ↦ if t < M then 1 else 0` witnessing global optimality of the
prefactor `Real.exp 1` in Komornik's estimate `E t ≤ E 0 * Real.exp (1 - t / M)`. -/
@[expose]
def komornikStepWitness (M t : ℝ) : ℝ :=
  if t < M then 1 else 0

/-- Explicit defining formula for `ODE.komornikStepWitness`. -/
theorem komornikStepWitness_def (M t : ℝ) :
    komornikStepWitness M t = if t < M then 1 else 0 :=
  rfl

@[simp, grind =]
theorem komornikStepWitness_of_lt {M t : ℝ} (h : t < M) :
    komornikStepWitness M t = 1 := by
  simp [komornikStepWitness, h]

@[simp, grind =]
theorem komornikStepWitness_of_ge {M t : ℝ} (h : M ≤ t) :
    komornikStepWitness M t = 0 := by
  simp [komornikStepWitness, not_lt.mpr h]

/-- `ODE.komornikStepWitness M` is nonnegative everywhere. -/
theorem komornikStepWitness_nonneg (M t : ℝ) :
    0 ≤ komornikStepWitness M t := by
  unfold komornikStepWitness
  split_ifs <;> norm_num

/-- `ODE.komornikStepWitness M` is nonincreasing on `ℝ`. -/
theorem antitone_komornikStepWitness (M : ℝ) :
    Antitone (komornikStepWitness M) := by
  intro a b hab
  by_cases hb : b < M
  · rw [komornikStepWitness_of_lt (lt_of_le_of_lt hab hb), komornikStepWitness_of_lt hb]
  · rw [komornikStepWitness_of_ge (not_lt.mp hb)]
    exact komornikStepWitness_nonneg M a

/-- `ODE.komornikStepWitness M` satisfies Komornik's integral inequality with constant `M` for all
`0 ≤ s ≤ T`. -/
theorem integral_komornikStepWitness_le {M s T : ℝ} (hs : 0 ≤ s) (hT : s ≤ T) :
    ∫ t in s..T, komornikStepWitness M t ≤ M * komornikStepWitness M s := by
  by_cases hsM : s < M
  · rw [komornikStepWitness_of_lt hsM, mul_one]
    have hle_one : ∀ t, komornikStepWitness M t ≤ 1 := fun t ↦ by
      unfold komornikStepWitness; split_ifs <;> norm_num
    by_cases hTM : T ≤ M
    · have hInt : IntervalIntegrable (komornikStepWitness M) volume s T :=
        (antitone_komornikStepWitness M).intervalIntegrable
      have hbound : ∫ t in s..T, komornikStepWitness M t ≤ ∫ t in s..T, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hT hInt intervalIntegrable_const fun t _ ↦ hle_one t
      have hone : (∫ t in s..T, (1 : ℝ)) = T - s := by simp
      linarith
    · push Not at hTM
      have hInt_sM : IntervalIntegrable (komornikStepWitness M) volume s M :=
        (antitone_komornikStepWitness M).intervalIntegrable
      have hInt_MT : IntervalIntegrable (komornikStepWitness M) volume M T :=
        (antitone_komornikStepWitness M).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hInt_sM hInt_MT]
      have hhead : ∫ t in s..M, komornikStepWitness M t ≤ M - s := by
        have h := intervalIntegral.integral_mono_on hsM.le hInt_sM intervalIntegrable_const
          fun t _ ↦ hle_one t
        simpa using h
      have htail : ∫ t in M..T, komornikStepWitness M t = 0 := by
        have hzero : ∫ t in M..T, komornikStepWitness M t = ∫ t in M..T, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
          rw [uIoc_of_le hTM.le] at ht; exact komornikStepWitness_of_ge ht.1.le
        simpa using hzero
      linarith
  · have hMs : M ≤ s := not_lt.mp hsM
    rw [komornikStepWitness_of_ge hMs, mul_zero]
    have hzero : ∫ t in s..T, komornikStepWitness M t = ∫ t in s..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [uIoc_of_le hT] at ht; exact komornikStepWitness_of_ge (hMs.trans ht.1.le)
    simpa using le_of_eq hzero

/-- **Global optimality of the prefactor `Real.exp 1` on `ODE.komornikStepWitness`**: for every
`0 < M` and every constant `C < Real.exp 1`, there exists `t ≥ 0` such that
`C * komornikStepWitness M 0 * Real.exp (-t / M) < komornikStepWitness M t`. -/
theorem komornikStepWitness_sharp_prefactor {M C : ℝ} (hM : 0 < M) (hC : C < Real.exp 1) :
    ∃ t, 0 ≤ t ∧ C * komornikStepWitness M 0 * Real.exp (-t / M) < komornikStepWitness M t := by
  by_cases hC1 : C < 1
  · exact ⟨0, le_rfl, by simpa [komornikStepWitness_of_lt hM] using hC1⟩
  · have h1C : 1 ≤ C := not_lt.mp hC1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one h1C
    have hlog_nonneg : 0 ≤ Real.log C := Real.log_nonneg h1C
    have hlog_lt_one : Real.log C < 1 := (Real.log_lt_iff_lt_exp hC_pos).mpr hC
    let θ : ℝ := (Real.log C + 1) / 2
    have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; linarith
    have hθ_lt_one : θ < 1 := by dsimp [θ]; linarith
    have hlog_lt_θ : Real.log C < θ := by dsimp [θ]; linarith
    let t : ℝ := M * θ
    have ht_nonneg : 0 ≤ t := mul_nonneg hM.le hθ_nonneg
    have ht_lt_M : t < M := by dsimp [t]; nlinarith
    refine ⟨t, ht_nonneg, ?_⟩
    rw [komornikStepWitness_of_lt hM, komornikStepWitness_of_lt ht_lt_M, mul_one]
    have ht_div : -t / M = -θ := by dsimp [t]; field_simp [hM.ne']
    rw [ht_div]
    have hC_lt_exp : C < Real.exp θ := by
      rw [← Real.exp_log hC_pos]
      exact Real.exp_lt_exp.mpr hlog_lt_θ
    have hmul := mul_lt_mul_of_pos_right hC_lt_exp (Real.exp_pos (-θ))
    have hcancel : Real.exp θ * Real.exp (-θ) = 1 := by
      rw [← Real.exp_add]
      simp
    rwa [hcancel] at hmul

/-- **Existential optimality of Komornik's `Real.exp 1` prefactor**: for every `0 < M` and
`C < Real.exp 1`, there exists a nonnegative nonincreasing function `E : ℝ → ℝ` on `[0, ∞)` with
`E 0 = 1` satisfying `∀ s T, 0 ≤ s → s ≤ T → ∫ t in s..T, E t ≤ M * E s`, yet violating
`E t ≤ C * E 0 * Real.exp (-t / M)` at some `t ≥ 0`. -/
theorem komornik_exp_one_prefactor_optimal {M C : ℝ} (hM : 0 < M) (hC : C < Real.exp 1) :
    ∃ E : ℝ → ℝ, E 0 = 1 ∧ (∀ t, 0 ≤ t → 0 ≤ E t) ∧ AntitoneOn E (Ici 0) ∧
      (∀ s T, 0 ≤ s → s ≤ T → ∫ t in s..T, E t ≤ M * E s) ∧
      ∃ t, 0 ≤ t ∧ C * E 0 * Real.exp (-t / M) < E t :=
  ⟨komornikStepWitness M,
    komornikStepWitness_of_lt hM,
    fun t _ ↦ komornikStepWitness_nonneg M t,
    (antitone_komornikStepWitness M).antitoneOn _,
    fun _ _ hs hT ↦ integral_komornikStepWitness_le hs hT,
    komornikStepWitness_sharp_prefactor hM hC⟩

/-! #### 4.3 Integrable power-law counterexample `1 / (1 + t) ^ 2` -/

/-- Canonical algebraic power-law energy `t ↦ 1 / (1 + t) ^ 2` on `[0, ∞)` showing that positivity,
strict decrease, and global `L¹([0, ∞))` integrability do not suffice for Komornik's linear tail
bound or exponential decay. -/
@[expose]
def komornikInvSqWitness (t : ℝ) : ℝ :=
  1 / (1 + t) ^ 2

/-- Explicit defining formula for `ODE.komornikInvSqWitness`. -/
@[simp, grind =]
theorem komornikInvSqWitness_apply (t : ℝ) :
    komornikInvSqWitness t = 1 / (1 + t) ^ 2 :=
  rfl

@[grind =]
theorem komornikInvSqWitness_zero :
    komornikInvSqWitness 0 = 1 := by
  norm_num [komornikInvSqWitness]

/-- `ODE.komornikInvSqWitness` is strictly positive on `[0, ∞)`. -/
theorem komornikInvSqWitness_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < komornikInvSqWitness t := by
  rw [komornikInvSqWitness_apply]
  positivity

/-- `ODE.komornikInvSqWitness` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_komornikInvSqWitness :
    StrictAntiOn komornikInvSqWitness (Ici 0) := by
  intro a ha b _ hab
  rw [komornikInvSqWitness_apply, komornikInvSqWitness_apply]
  have ha1 : 0 < 1 + a := by linarith [mem_Ici.mp ha]
  have hsq : (1 + a) ^ 2 < (1 + b) ^ 2 := by
    nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) hsq

/-- Exact interval integral formula for `ODE.komornikInvSqWitness` on `[s, T] ⊆ [0, ∞)`. -/
theorem integral_komornikInvSqWitness {s T : ℝ} (hs : 0 ≤ s) (hT : s ≤ T) :
    ∫ t in s..T, komornikInvSqWitness t = 1 / (1 + s) - 1 / (1 + T) := by
  have hderiv : ∀ t ∈ uIcc s T,
      HasDerivAt (fun τ : ℝ ↦ -(1 + τ)⁻¹) (komornikInvSqWitness t) t := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have ht1 : 1 + t ≠ 0 := by linarith [hs.trans ht.1]
    have hlin : HasDerivAt (fun τ : ℝ ↦ 1 + τ) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hinv : HasDerivAt (fun τ : ℝ ↦ -(1 + τ)⁻¹) (-(-1 / (1 + t) ^ 2)) t :=
      (hlin.inv ht1).neg
    convert hinv using 1
    rw [komornikInvSqWitness_apply]
    ring
  have hInt : IntervalIntegrable komornikInvSqWitness volume s T := by
    refine (strictAntiOn_komornikInvSqWitness.antitoneOn.mono ?_).intervalIntegrable
    rw [uIcc_of_le hT]
    exact fun t ht ↦ hs.trans ht.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
  ring

/-- `ODE.komornikInvSqWitness` is Lebesgue integrable on `[0, ∞)`. -/
theorem integrableOn_komornikInvSqWitness :
    IntegrableOn komornikInvSqWitness (Ici 0) volume := by
  refine integrableOn_Ici_of_antitoneOn_top_integral_le
    (fun t ht ↦ (komornikInvSqWitness_pos ht).le)
    strictAntiOn_komornikInvSqWitness.antitoneOn
    (B := 1) fun T hT ↦ ?_
  rw [integral_komornikInvSqWitness le_rfl hT]
  have hpos : 0 ≤ 1 / (1 + T) := by positivity
  linarith

/-- Exact improper half-line integral `∫ t in Ici 0, komornikInvSqWitness t = 1`. -/
theorem setIntegral_Ici_komornikInvSqWitness :
    ∫ t in Ici (0 : ℝ), komornikInvSqWitness t = 1 := by
  have hInt_Ioi : IntegrableOn komornikInvSqWitness (Ioi 0) volume := by
    have h := integrableOn_komornikInvSqWitness
    rwa [← integrableOn_Ici_iff_integrableOn_Ioi]
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have htend_int :
      Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..(n : ℝ), komornikInvSqWitness t)
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), komornikInvSqWitness t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hInt_Ioi tendsto_natCast_atTop_atTop
  have htend_val :
      Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..(n : ℝ), komornikInvSqWitness t)
        atTop (𝓝 1) := by
    have hform : (fun n : ℕ ↦ ∫ t in (0 : ℝ)..(n : ℝ), komornikInvSqWitness t) =
        fun n : ℕ ↦ 1 - 1 / (1 + (n : ℝ)) := by
      ext n
      rw [integral_komornikInvSqWitness le_rfl (Nat.cast_nonneg n)]
      norm_num
    rw [hform]
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (1 + (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub hinv
  exact tendsto_nhds_unique htend_int htend_val

/-- **Failure of Komornik's linear tail-integral bound for `1 / (1 + t) ^ 2`**: despite positivity,
strict decrease, and `L¹([0, ∞))` integrability, no constant `M > 0` satisfies
`∫ t in s..T, komornikInvSqWitness t ≤ M * komornikInvSqWitness s` for all `0 ≤ s ≤ T`. -/
theorem not_exists_komornik_bound_komornikInvSqWitness :
    ¬ ∃ M > 0, ∀ s T, 0 ≤ s → s ≤ T →
      ∫ t in s..T, komornikInvSqWitness t ≤ M * komornikInvSqWitness s := by
  rintro ⟨M, hM, hbound⟩
  let s : ℝ := 2 * M
  let T : ℝ := 1 + 2 * s
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hT : s ≤ T := by dsimp [T]; linarith
  have h := hbound s T hs hT
  rw [integral_komornikInvSqWitness hs hT, komornikInvSqWitness_apply] at h
  have h1s_pos : 0 < 1 + s := by linarith
  have hT_eq : 1 + T = 2 * (1 + s) := by dsimp [T]; ring
  have hleft : 1 / (1 + s) - 1 / (2 * (1 + s)) = 1 / (2 * (1 + s)) := by
    field_simp [h1s_pos.ne']; ring
  rw [hT_eq, hleft] at h
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * (1 + s) ^ 2 by positivity)
  have hL : 2 * (1 + s) ^ 2 * (1 / (2 * (1 + s))) = 1 + s := by field_simp [h1s_pos.ne']
  have hR : 2 * (1 + s) ^ 2 * (M * (1 / (1 + s) ^ 2)) = 2 * M := by field_simp [h1s_pos.ne']
  rw [hL, hR] at hmul
  dsimp [s] at hmul
  linarith

/-- **Failure of exponential decay for `1 / (1 + t) ^ 2`**: no constants `C : ℝ` and `ω > 0`
satisfy `komornikInvSqWitness t ≤ C * Real.exp (-ω * t)` for all `t ≥ 0`. -/
theorem not_exists_exp_decay_komornikInvSqWitness :
    ¬ ∃ C : ℝ, ∃ ω > 0, ∀ t, 0 ≤ t → komornikInvSqWitness t ≤ C * Real.exp (-ω * t) := by
  rintro ⟨C, ω, hω, hbound⟩
  have hC_ge_one : 1 ≤ C := by simpa using hbound 0 le_rfl
  let t : ℝ := max 1 (108 * C / ω ^ 3 + 1)
  have ht_ge_one : 1 ≤ t := le_max_left _ _
  have ht_nonneg : 0 ≤ t := zero_le_one.trans ht_ge_one
  have ht_gt : 108 * C / ω ^ 3 < t := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have h1t_pos : 0 < 1 + t := by linarith
  have hmul := mul_le_mul_of_nonneg_right (hbound t ht_nonneg)
    (show 0 ≤ (1 + t) ^ 2 * Real.exp (ω * t) by positivity)
  have hL : komornikInvSqWitness t * ((1 + t) ^ 2 * Real.exp (ω * t)) = Real.exp (ω * t) := by
    rw [komornikInvSqWitness_apply]; field_simp [h1t_pos.ne']
  have hR : C * Real.exp (-ω * t) * ((1 + t) ^ 2 * Real.exp (ω * t)) = C * (1 + t) ^ 2 := by
    calc
      C * Real.exp (-ω * t) * ((1 + t) ^ 2 * Real.exp (ω * t))
          = C * (1 + t) ^ 2 * (Real.exp (-ω * t) * Real.exp (ω * t)) := by ring
      _ = C * (1 + t) ^ 2 * Real.exp (-ω * t + ω * t) := by rw [← Real.exp_add]
      _ = C * (1 + t) ^ 2 := by simp
  rw [hL, hR] at hmul
  have hcubic_le_exp : (ω * t / 3) ^ 3 ≤ Real.exp (ω * t) := by
    have hle : ω * t / 3 ≤ Real.exp (ω * t / 3) := by linarith [Real.add_one_le_exp (ω * t / 3)]
    have hpow : (ω * t / 3) ^ 3 ≤ (Real.exp (ω * t / 3)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hle 3
    have hexp3 : (Real.exp (ω * t / 3)) ^ 3 = Real.exp (ω * t) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rwa [hexp3] at hpow
  have hquad_le : C * (1 + t) ^ 2 ≤ 4 * C * t ^ 2 := by
    have hsq : (1 + t) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    nlinarith
  have hcomb : ω ^ 3 / 27 * t ^ 3 ≤ 4 * C * t ^ 2 := by
    calc
      ω ^ 3 / 27 * t ^ 3 = (ω * t / 3) ^ 3 := by ring
      _ ≤ Real.exp (ω * t) := hcubic_le_exp
      _ ≤ C * (1 + t) ^ 2 := hmul
      _ ≤ 4 * C * t ^ 2 := hquad_le
  have hlin : ω ^ 3 / 27 * t ≤ 4 * C := by
    refine le_of_mul_le_mul_right ?_ (show 0 < t ^ 2 by positivity)
    simpa [mul_assoc, pow_succ] using hcomb
  have ht_le : t ≤ 108 * C / ω ^ 3 := by
    rw [le_div_iff₀ (show 0 < ω ^ 3 by positivity)]; linarith
  linarith

end Witnesses

end ODE
