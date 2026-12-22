/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# One-Dimensional Cauchy--Peano Existence and Bounded Forward Continuation

Local existence of continuously differentiable solutions to scalar initial-value problems with
merely continuous right-hand sides via Euler polygonal approximations and the Arzelà--Ascoli
theorem, together with global forward continuation on $[t_0, \infty)$ under a priori compact
state bounds.

## Main declarations

* `ODE.exists_hasDerivWithinAt_Icc_of_continuousOn`:
  one-dimensional Cauchy--Peano local existence theorem on $[t_0, t_0 + T]$.
* `ODE.exists_forall_ge_hasDerivWithinAt_Ici_of_bounds`:
  global forward existence on $[t_0, \infty)$ for positive autonomous scalar ODEs under a priori
  compact bounds on every finite horizon.

## References

* Yuhki Hosoya, *On the Fragility of the Basis on the Hamilton-Jacobi-Bellman Equation in
  Economic Dynamics*, arXiv:2203.10595 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

namespace ODE

section Helpers

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) : clampIcc a b x = x := by
  simp [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private noncomputable def eulerStep (Ftilde : ℝ → ℝ → ℝ) (t₀ x₀ h : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ x₀
  | j + 1 =>
    let prev := eulerStep Ftilde t₀ x₀ h j
    let tj := t₀ + (j : ℝ) * h
    fun t ↦ if t ≤ tj then prev t else prev tj + (t - tj) * Ftilde tj (prev tj)

private noncomputable def eulerStepRHS (Ftilde : ℝ → ℝ → ℝ) (t₀ x₀ h : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ Ftilde t₀ x₀
  | j + 1 =>
    let prev := eulerStep Ftilde t₀ x₀ h j
    let tj := t₀ + (j : ℝ) * h
    fun t ↦ if t ≤ tj then eulerStepRHS Ftilde t₀ x₀ h j t else Ftilde tj (prev tj)

private lemma eulerStep_of_le {Ftilde : ℝ → ℝ → ℝ} {t₀ x₀ h : ℝ} {j : ℕ} {t : ℝ}
    (ht : t ≤ t₀ + (j : ℝ) * h) :
    eulerStep Ftilde t₀ x₀ h (j + 1) t = eulerStep Ftilde t₀ x₀ h j t := by
  simp only [eulerStep, ht, ↓reduceIte]

private lemma eulerStep_of_ge {Ftilde : ℝ → ℝ → ℝ} {t₀ x₀ h : ℝ} {j : ℕ} {t : ℝ}
    (ht : t₀ + (j : ℝ) * h ≤ t) :
    eulerStep Ftilde t₀ x₀ h (j + 1) t =
      eulerStep Ftilde t₀ x₀ h j (t₀ + (j : ℝ) * h) +
        (t - (t₀ + (j : ℝ) * h)) *
          Ftilde (t₀ + (j : ℝ) * h) (eulerStep Ftilde t₀ x₀ h j (t₀ + (j : ℝ) * h)) := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp [eulerStep]
  · have hnot : ¬ t ≤ t₀ + (j : ℝ) * h := not_le.mpr hgt
    simp only [eulerStep, hnot, ↓reduceIte]

private lemma eulerStep_agree {Ftilde : ℝ → ℝ → ℝ} {t₀ x₀ h : ℝ} (hh : 0 ≤ h)
    {j k : ℕ} (hjk : j ≤ k) {t : ℝ} (ht : t ≤ t₀ + (j : ℝ) * h) :
    eulerStep Ftilde t₀ x₀ h k t = eulerStep Ftilde t₀ x₀ h j t := by
  induction hjk with
  | refl => rfl
  | @step m hjm ih =>
    have htm : t ≤ t₀ + (m : ℝ) * h := ht.trans (by gcongr; exact_mod_cast hjm)
    rw [eulerStep_of_le htm, ih]

private lemma eulerStep_lipschitz {Ftilde : ℝ → ℝ → ℝ} {t₀ x₀ h M : ℝ} (hh : 0 ≤ h)
    (hM0 : 0 ≤ M) (hM : ∀ t x, |Ftilde t x| ≤ M) (k : ℕ) :
    ∀ s t : ℝ, t₀ ≤ s → s ≤ t → t ≤ t₀ + (k : ℝ) * h →
      |eulerStep Ftilde t₀ x₀ h k t - eulerStep Ftilde t₀ x₀ h k s| ≤ M * (t - s) := by
  induction k with
  | zero =>
    intro s t _ hst _
    simp [eulerStep, mul_nonneg hM0 (sub_nonneg.mpr hst)]
  | succ j ih =>
    intro s t hs0 hst htj
    set tj : ℝ := t₀ + (j : ℝ) * h
    have htj_ge : t₀ ≤ tj := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh)
    by_cases htl : t ≤ tj
    · rw [eulerStep_of_le htl, eulerStep_of_le (hst.trans htl)]
      exact ih s t hs0 hst htl
    push Not at htl
    by_cases hsl : tj ≤ s
    · rw [eulerStep_of_ge hsl, eulerStep_of_ge htl.le]
      have hdiff :
          eulerStep Ftilde t₀ x₀ h j tj + (t - tj) * Ftilde tj (eulerStep Ftilde t₀ x₀ h j tj) -
          (eulerStep Ftilde t₀ x₀ h j tj + (s - tj) * Ftilde tj (eulerStep Ftilde t₀ x₀ h j tj)) =
          (t - s) * Ftilde tj (eulerStep Ftilde t₀ x₀ h j tj) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _ _) (sub_nonneg.mpr hst)
    push Not at hsl
    rw [eulerStep_of_le hsl.le, eulerStep_of_ge htl.le]
    have h1 := ih s tj hs0 hsl.le le_rfl
    have h2 : |eulerStep Ftilde t₀ x₀ h j tj +
        (t - tj) * Ftilde tj (eulerStep Ftilde t₀ x₀ h j tj) -
        eulerStep Ftilde t₀ x₀ h j tj| ≤ M * (t - tj) := by
      have hsub : eulerStep Ftilde t₀ x₀ h j tj +
          (t - tj) * Ftilde tj (eulerStep Ftilde t₀ x₀ h j tj) -
          eulerStep Ftilde t₀ x₀ h j tj =
          (t - tj) * Ftilde tj (eulerStep Ftilde t₀ x₀ h j tj) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (sub_nonneg.mpr htl.le), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _ _) (sub_nonneg.mpr htl.le)
    calc
      |eulerStep Ftilde t₀ x₀ h j tj + (t - tj) * Ftilde tj (eulerStep Ftilde t₀ x₀ h j tj) -
          eulerStep Ftilde t₀ x₀ h j s|
        ≤ |eulerStep Ftilde t₀ x₀ h j tj + (t - tj) * Ftilde tj (eulerStep Ftilde t₀ x₀ h j tj) -
            eulerStep Ftilde t₀ x₀ h j tj| +
          |eulerStep Ftilde t₀ x₀ h j tj - eulerStep Ftilde t₀ x₀ h j s| := abs_sub_le _ _ _
      _ ≤ M * (t - tj) + M * (tj - s) := add_le_add h2 h1
      _ = M * (t - s) := by ring

private lemma intervalIntegrable_congr_ae_uIoc {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (h : ∀ᵐ s ∂volume, s ∈ uIoc a b → f s = g s) :
    IntervalIntegrable g volume a b :=
  hf.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr h)

private lemma eulerStep_integral {Ftilde : ℝ → ℝ → ℝ} {t₀ x₀ h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    ∀ t : ℝ, t₀ ≤ t → t ≤ t₀ + (k : ℝ) * h →
      IntervalIntegrable (eulerStepRHS Ftilde t₀ x₀ h k) volume t₀ t ∧
        eulerStep Ftilde t₀ x₀ h k t = x₀ + ∫ s in t₀..t, eulerStepRHS Ftilde t₀ x₀ h k s := by
  induction k with
  | zero =>
    intro t ht0 htle
    simp only [Nat.cast_zero, zero_mul, add_zero] at htle
    have hteq : t = t₀ := le_antisymm htle ht0
    subst hteq
    exact ⟨IntervalIntegrable.refl, by simp [eulerStep]⟩
  | succ j ih =>
    intro t ht0 htj
    set tj : ℝ := t₀ + (j : ℝ) * h
    have htj_ge : t₀ ≤ tj := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh)
    let g_next := eulerStepRHS Ftilde t₀ x₀ h (j + 1)
    let g_prev := eulerStepRHS Ftilde t₀ x₀ h j
    let c : ℝ := Ftilde tj (eulerStep Ftilde t₀ x₀ h j tj)
    have hcongr_left : ∀ {a b : ℝ}, a ≤ b → b ≤ tj →
        (∀ᵐ s ∂volume, s ∈ uIoc a b → g_next s = g_prev s) := by
      intro a b hab hbj
      refine Eventually.of_forall fun s hs ↦ ?_
      rw [uIoc_of_le hab] at hs
      have hstj : s ≤ tj := hs.2.trans hbj
      simp only [g_next, eulerStepRHS, hstj, ↓reduceIte, g_prev, tj]
    have hcongr_right : ∀ {a b : ℝ}, tj ≤ a → a ≤ b →
        (∀ᵐ s ∂volume, s ∈ uIoc a b → g_next s = c) := by
      intro a b hja hab
      have hne : ∀ᵐ s ∂volume, s ≠ tj := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hstj hs
      rw [uIoc_of_le hab] at hs
      have hgt : ¬ s ≤ tj := fun hle ↦ hstj (le_antisymm hle (hja.trans hs.1.le))
      simp only [g_next, eulerStepRHS, hgt, ↓reduceIte, c, tj]
    by_cases htl : t ≤ tj
    · obtain ⟨hint, heq⟩ := ih t ht0 htl
      refine ⟨intervalIntegrable_congr_ae_uIoc hint
        ((hcongr_left (a := t₀) (b := t) ht0 htl).mono fun _ h hs ↦ (h hs).symm), ?_⟩
      rw [eulerStep_of_le htl, heq,
        intervalIntegral.integral_congr_ae (hcongr_left (a := t₀) (b := t) ht0 htl)]
    push Not at htl
    obtain ⟨hint1, heq1⟩ := ih tj htj_ge le_rfl
    have hint1' : IntervalIntegrable g_next volume t₀ tj :=
      intervalIntegrable_congr_ae_uIoc hint1
        ((hcongr_left (a := t₀) (b := tj) htj_ge le_rfl).mono fun _ h hs ↦ (h hs).symm)
    have hint2 : IntervalIntegrable g_next volume tj t :=
      intervalIntegrable_congr_ae_uIoc intervalIntegrable_const
        ((hcongr_right (a := tj) (b := t) le_rfl htl.le).mono fun _ h hs ↦ (h hs).symm)
    refine ⟨hint1'.trans hint2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1' hint2,
      intervalIntegral.integral_congr_ae (hcongr_left (a := t₀) (b := tj) htj_ge le_rfl),
      intervalIntegral.integral_congr_ae (hcongr_right (a := tj) (b := t) le_rfl htl.le),
      intervalIntegral.integral_const, smul_eq_mul, ← add_assoc, ← heq1, eulerStep_of_ge htl.le]

private lemma eulerStepRHS_is_eval {Ftilde : ℝ → ℝ → ℝ} {t₀ x₀ h : ℝ} (hh : 0 < h) (k : ℕ) :
    ∀ s ∈ Icc t₀ (t₀ + (k : ℝ) * h), ∃ τ ∈ Icc t₀ (t₀ + (k : ℝ) * h),
      |s - τ| ≤ h ∧ eulerStepRHS Ftilde t₀ x₀ h k s = Ftilde τ (eulerStep Ftilde t₀ x₀ h k τ) := by
  induction k with
  | zero =>
    intro s hs
    simp only [Nat.cast_zero, zero_mul, add_zero, Icc_self, mem_singleton_iff] at hs
    rw [hs]
    exact ⟨t₀, by simp, by simp [hh.le], rfl⟩
  | succ j ih =>
    intro s hs
    set tj : ℝ := t₀ + (j : ℝ) * h
    have htj_ge : t₀ ≤ tj := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh.le)
    by_cases htl : s ≤ tj
    · obtain ⟨τ, hτ, hd, heq⟩ := ih s ⟨hs.1, htl⟩
      refine ⟨τ, ⟨hτ.1, hτ.2.trans (by push_cast; nlinarith)⟩, hd, ?_⟩
      dsimp only [tj] at htl
      simp only [eulerStepRHS, htl, ↓reduceIte, heq, eulerStep_of_le hτ.2]
    push Not at htl
    refine ⟨tj, ⟨htj_ge, by dsimp [tj]; push_cast; nlinarith⟩, ?_, ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr htl.le)]
      dsimp [tj] at htl ⊢
      push_cast at hs
      linarith [hs.2]
    · have hnot : ¬ s ≤ tj := not_le.mpr htl
      dsimp only [tj] at hnot
      simp only [eulerStepRHS, hnot, ↓reduceIte]
      rw [eulerStep_of_le le_rfl]

private lemma glue_hasDerivWithinAt_Icc {y₁ y₂ : ℝ → ℝ} {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hjoin : y₁ b = y₂ b)
    (hy₁ : ∀ t ∈ Icc a b, HasDerivWithinAt y₁ (f (y₁ t)) (Icc a b) t)
    (hy₂ : ∀ t ∈ Icc b c, HasDerivWithinAt y₂ (f (y₂ t)) (Icc b c) t) :
    ∀ t ∈ Icc a c,
      HasDerivWithinAt (fun u ↦ if u ≤ b then y₁ u else y₂ u)
        (f (if t ≤ b then y₁ t else y₂ t)) (Icc a c) t := by
  let y : ℝ → ℝ := fun u ↦ if u ≤ b then y₁ u else y₂ u
  have hy_left : ∀ u ≤ b, y u = y₁ u := fun u hu ↦ by simp only [y, hu, ↓reduceIte]
  have hy_right : ∀ u ≥ b, y u = y₂ u := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hgt
    · simp [y, hjoin]
    · have hnot : ¬ u ≤ b := not_le.mpr hgt
      simp only [y, hnot, ↓reduceIte]
  intro t ht
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · have hd1 : HasDerivWithinAt y (f (y t)) (Icc a b) t := by
      rw [hy_left t hlt.le]
      exact (hy₁ t ⟨ht.1, hlt.le⟩).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun u hu ↦ hy_left u hu.2)
        (hy_left t hlt.le)
    exact hd1.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio b, isOpen_Iio, hlt, fun u ⟨hu1, hu2⟩ ↦ ⟨hu2.1, le_of_lt hu1⟩⟩)
  · rcases eq_or_lt_of_le hab with hab_eq | hab_lt
    · have hd2 : HasDerivWithinAt y (f (y t)) (Icc t c) t := by
        rw [hy_right t le_rfl]
        exact (hy₂ t ⟨le_rfl, hbc⟩).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun u hu ↦ hy_right u hu.1)
          (hy_right t le_rfl)
      change HasDerivWithinAt y (f (y t)) (Icc a c) t
      rwa [hab_eq]
    rcases eq_or_lt_of_le hbc with hbc_eq | hbc_lt
    · have hd1 : HasDerivWithinAt y (f (y t)) (Icc a t) t := by
        rw [hy_left t le_rfl]
        exact (hy₁ t ⟨hab_lt.le, le_rfl⟩).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun u hu ↦ hy_left u hu.2)
          (hy_left t le_rfl)
      change HasDerivWithinAt y (f (y t)) (Icc a c) t
      rwa [← hbc_eq]
    have hd1_cc : HasDerivWithinAt y (f (y t)) (Icc a t) t := by
      rw [hy_left t le_rfl]
      exact (hy₁ t ⟨hab_lt.le, le_rfl⟩).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun u hu ↦ hy_left u hu.2)
        (hy_left t le_rfl)
    have hd1 : HasDerivWithinAt y (f (y t)) (Iic t) t :=
      hd1_cc.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Ioi a, isOpen_Ioi, hab_lt, fun u ⟨hu1, hu2⟩ ↦ ⟨le_of_lt hu1, hu2⟩⟩)
    have hd2_cc : HasDerivWithinAt y (f (y t)) (Icc t c) t := by
      rw [hy_right t le_rfl]
      exact (hy₂ t ⟨le_rfl, hbc_lt.le⟩).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun u hu ↦ hy_right u hu.1)
        (hy_right t le_rfl)
    have hd2 : HasDerivWithinAt y (f (y t)) (Ici t) t :=
      hd2_cc.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio c, isOpen_Iio, hbc_lt, fun u ⟨hu1, hu2⟩ ↦ ⟨hu2, le_of_lt hu1⟩⟩)
    have huniv : HasDerivWithinAt y (f (y t)) univ t := by
      simpa only [Iic_union_Ici] using hd1.union hd2
    exact huniv.mono (subset_univ _)
  · have hd2 : HasDerivWithinAt y (f (y t)) (Icc b c) t := by
      rw [hy_right t hgt.le]
      exact (hy₂ t ⟨hgt.le, ht.2⟩).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun u hu ↦ hy_right u hu.1)
        (hy_right t hgt.le)
    exact hd2.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Ioi b, isOpen_Ioi, hgt, fun u ⟨hu1, hu2⟩ ↦ ⟨le_of_lt hu1, hu2.2⟩⟩)

end Helpers

section MainTheorems

/-- **One-dimensional Cauchy--Peano existence theorem.**
If `F : ℝ → ℝ → ℝ` is continuous on `[t₀, t₀ + T] × [x₀ - r, x₀ + r]` with `0 < T`, `0 < r`,
`|F t x| ≤ M` on that rectangle, and `M * T ≤ r`, then there exists `y : ℝ → ℝ` with `y t₀ = x₀`,
`y t ∈ [x₀ - r, x₀ + r]`, and `HasDerivWithinAt y (F t (y t)) [t₀, t₀ + T] t` for all
`t ∈ [t₀, t₀ + T]`. -/
theorem exists_hasDerivWithinAt_Icc_of_continuousOn {F : ℝ → ℝ → ℝ} {t₀ x₀ T r M : ℝ}
    (hT : 0 < T) (hr : 0 < r) (hM0 : 0 ≤ M) (hMT : M * T ≤ r)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc t₀ (t₀ + T) ×ˢ Icc (x₀ - r) (x₀ + r)))
    (hF_bound : ∀ t ∈ Icc t₀ (t₀ + T), ∀ x ∈ Icc (x₀ - r) (x₀ + r), |F t x| ≤ M) :
    ∃ y : ℝ → ℝ, y t₀ = x₀ ∧ (∀ t ∈ Icc t₀ (t₀ + T), y t ∈ Icc (x₀ - r) (x₀ + r)) ∧
      ∀ t ∈ Icc t₀ (t₀ + T), HasDerivWithinAt y (F t (y t)) (Icc t₀ (t₀ + T)) t := by
  let Ftilde : ℝ → ℝ → ℝ := fun t x ↦
    F (clampIcc t₀ (t₀ + T) t) (clampIcc (x₀ - r) (x₀ + r) x)
  have hFtilde_cont : Continuous (Function.uncurry Ftilde) :=
    hF_cont.comp_continuous
      ((continuous_clampIcc t₀ (t₀ + T)).comp continuous_fst |>.prodMk
        ((continuous_clampIcc (x₀ - r) (x₀ + r)).comp continuous_snd))
      (fun p ↦ ⟨clampIcc_mem (by linarith) p.1, clampIcc_mem (by linarith) p.2⟩)
  have hFtilde_bound : ∀ t x, |Ftilde t x| ≤ M := fun t x ↦
    hF_bound _ (clampIcc_mem (by linarith) t) _ (clampIcc_mem (by linarith) x)
  let h : ℕ → ℝ := fun n ↦ T / ((n : ℝ) + 1)
  have hh_pos : ∀ n, 0 < h n := fun n ↦ div_pos hT (by positivity)
  have hh_top : ∀ n, t₀ + ((n + 1 : ℕ) : ℝ) * h n = t₀ + T := by
    intro n
    dsimp [h]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  let α := Icc t₀ (t₀ + T)
  have hlip_n : ∀ n : ℕ, LipschitzWith (Real.toNNReal M)
      (fun t : α ↦ eulerStep Ftilde t₀ x₀ (h n) (n + 1) t.val) := by
    intro n
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Real.coe_toNNReal M hM0, Real.dist_eq]
    rcases le_total s.val t.val with hst | hts
    · have hdist : dist s t = t.val - s.val := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      rw [hdist, abs_sub_comm]
      exact eulerStep_lipschitz (hh_pos n).le hM0 hFtilde_bound (n + 1) s.val t.val s.property.1 hst
        ((hh_top n).symm ▸ t.property.2)
    · have hdist : dist s t = s.val - t.val := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
      rw [hdist]
      exact eulerStep_lipschitz (hh_pos n).le hM0 hFtilde_bound (n + 1) t.val s.val t.property.1 hts
        ((hh_top n).symm ▸ s.property.2)
  let φ : ℕ → α →ᵇ ℝ := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : α ↦ eulerStep Ftilde t₀ x₀ (h n) (n + 1) t.val, (hlip_n n).continuous⟩
  have hφ_t₀ : ∀ n : ℕ, φ n ⟨t₀, left_mem_Icc.mpr (by linarith)⟩ = x₀ := by
    intro n
    change eulerStep Ftilde t₀ x₀ (h n) (n + 1) t₀ = x₀
    rw [eulerStep_agree (hh_pos n).le (Nat.zero_le (n + 1)) (by simp)]
    rfl
  have hφ_mem : ∀ n : ℕ, ∀ t : α, φ n t ∈ Icc (x₀ - r) (x₀ + r) := by
    intro n t
    have hdist : |φ n t - φ n ⟨t₀, left_mem_Icc.mpr (by linarith)⟩| ≤ M * (t.val - t₀) := by
      have h1 := (hlip_n n).dist_le_mul t ⟨t₀, left_mem_Icc.mpr (by linarith)⟩
      have hdt : dist t ⟨t₀, left_mem_Icc.mpr (by linarith)⟩ = t.val - t₀ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t.property.1)]
      rw [Real.coe_toNNReal M hM0, hdt] at h1
      exact h1
    rw [hφ_t₀ n, abs_sub_le_iff] at hdist
    have hMT' : M * (t.val - t₀) ≤ r :=
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr t.property.2) hM0).trans hMT
    exact ⟨by linarith [hdist.2], by linarith [hdist.1]⟩
  have heqcont : Equicontinuous ((↑) : Set.range φ → α → ℝ) := by
    intro s
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (M + 1), div_pos hε (by positivity), ?_⟩
    rintro t hts ⟨_, n, rfl⟩
    have h1 := (hlip_n n).dist_le_mul s t
    rw [Real.coe_toNNReal M hM0] at h1
    calc
      dist (φ n s) (φ n t) ≤ M * dist s t := h1
      _ = M * dist t s := by rw [dist_comm]
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hts.le hM0
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  have hcomp : IsCompact (closure (Set.range φ)) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (x₀ - r) (x₀ + r)) isCompact_Icc
      (Set.range φ) (fun f u hf ↦ by obtain ⟨k, rfl⟩ := hf; exact hφ_mem k u)
      heqcont
  obtain ⟨y_bdd, _, ns, hns_mono, hns_tend⟩ :=
    hcomp.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  have heval_tend : ∀ t : α, Tendsto (fun m ↦ φ (ns m) t) atTop (𝓝 (y_bdd t)) := by
    intro t
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun m ↦ BoundedContinuousFunction.dist_coe_le_dist t) ?_)
    exact tendsto_iff_dist_tendsto_zero.mp hns_tend
  let y : ℝ → ℝ := fun t ↦ y_bdd ⟨clampIcc t₀ (t₀ + T) t, clampIcc_mem (by linarith) t⟩
  have hy_eq : ∀ t : α, y t.val = y_bdd t := by
    intro t
    have hcl : (⟨clampIcc t₀ (t₀ + T) t.val, clampIcc_mem (by linarith) t.val⟩ : α) = t :=
      Subtype.ext (clampIcc_eq_self t.property)
    simp [y, hcl]
  have hy_t₀ : y t₀ = x₀ := by
    have ht₀_mem : t₀ ∈ α := left_mem_Icc.mpr (by linarith)
    have htend0 := heval_tend ⟨t₀, ht₀_mem⟩
    simp_rw [hφ_t₀] at htend0
    rw [hy_eq ⟨t₀, ht₀_mem⟩]
    exact tendsto_nhds_unique htend0 tendsto_const_nhds
  have hy_mem : ∀ t ∈ Icc t₀ (t₀ + T), y t ∈ Icc (x₀ - r) (x₀ + r) := by
    intro t ht
    rw [hy_eq ⟨t, ht⟩]
    exact isClosed_Icc.mem_of_tendsto (heval_tend ⟨t, ht⟩)
      (Eventually.of_forall fun m ↦ hφ_mem (ns m) ⟨t, ht⟩)
  have hy_cont : ContinuousOn y (Icc t₀ (t₀ + T)) := by
    intro t ht
    have hc : Continuous (fun s : ℝ ↦
        y_bdd ⟨clampIcc t₀ (t₀ + T) s, clampIcc_mem (by linarith) s⟩) :=
      y_bdd.continuous.comp ((continuous_clampIcc t₀ (t₀ + T)).subtype_mk _)
    exact hc.continuousWithinAt
  have hRHS_cont : ContinuousOn (fun s ↦ F s (y s)) (Icc t₀ (t₀ + T)) :=
    hF_cont.comp (continuousOn_id.prodMk hy_cont) (fun s hs ↦ ⟨hs, hy_mem s hs⟩)
  have hy_int : ∀ t ∈ Icc t₀ (t₀ + T), y t = x₀ + ∫ s in t₀..t, F s (y s) := by
    intro t ht
    let g_m (m : ℕ) (s : ℝ) : ℝ := eulerStepRHS Ftilde t₀ x₀ (h (ns m)) (ns m + 1) s
    have hK_unif : UniformContinuousOn (Function.uncurry Ftilde)
        (Icc t₀ (t₀ + T) ×ˢ Icc (x₀ - r) (x₀ + r)) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        hFtilde_cont.continuousOn
    have hg_unif : ∀ ε > 0, ∀ᶠ m in atTop, ∀ s ∈ Icc t₀ (t₀ + T),
        |g_m m s - F s (y s)| ≤ ε := by
      intro ε hε
      rw [Metric.uniformContinuousOn_iff] at hK_unif
      obtain ⟨δ, hδ, hδ_unif⟩ := hK_unif ε hε
      have hy_ucont : UniformContinuousOn y (Icc t₀ (t₀ + T)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hy_cont
      rw [Metric.uniformContinuousOn_iff] at hy_ucont
      obtain ⟨δ₁, hδ₁, hδ₁_unif⟩ := hy_ucont (δ / 2) (half_pos hδ)
      have hh_tend : Tendsto (fun m ↦ h (ns m)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ T / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact h1.comp hns_mono.tendsto_atTop
      have hdist_tend : Tendsto (fun m ↦ dist (φ (ns m)) y_bdd) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hns_tend
      have hbnd_pos : 0 < (δ / 2) / (M + 1) := div_pos (half_pos hδ) (by positivity)
      filter_upwards [hh_tend.eventually (gt_mem_nhds (lt_min hδ (lt_min hδ₁ hbnd_pos))),
        hdist_tend.eventually (gt_mem_nhds hbnd_pos)] with m hm_h hm_φ s hs
      have hm_h1 : h (ns m) < δ := lt_of_lt_of_le hm_h (min_le_left _ _)
      have hm_h2 : h (ns m) < δ₁ :=
        lt_of_lt_of_le hm_h ((min_le_right _ _).trans (min_le_left _ _))
      obtain ⟨τ, hτ_top, hdist_τ, heq_g⟩ := eulerStepRHS_is_eval (hh_pos (ns m)) (ns m + 1) s
        ⟨hs.1, (hh_top (ns m)).symm ▸ hs.2⟩
      have hτ_mem : τ ∈ Icc t₀ (t₀ + T) := ⟨hτ_top.1, (hh_top (ns m)) ▸ hτ_top.2⟩
      set x_m := eulerStep Ftilde t₀ x₀ (h (ns m)) (ns m + 1) τ
      have hxm_mem : x_m ∈ Icc (x₀ - r) (x₀ + r) := hφ_mem (ns m) ⟨τ, hτ_mem⟩
      have hd_t : dist τ s < δ := by
        rw [Real.dist_eq, abs_sub_comm]
        exact hdist_τ.trans_lt hm_h1
      have hd_x : dist x_m (y s) < δ := by
        rw [Real.dist_eq]
        have h1 : |φ (ns m) ⟨τ, hτ_mem⟩ - y_bdd ⟨τ, hτ_mem⟩| ≤ dist (φ (ns m)) y_bdd := by
          simpa only [Real.dist_eq] using
            BoundedContinuousFunction.dist_coe_le_dist (f := φ (ns m)) (g := y_bdd) ⟨τ, hτ_mem⟩
        have h2 : dist (y τ) (y s) < δ / 2 := by
          refine hδ₁_unif τ hτ_mem s hs ?_
          rw [Real.dist_eq, abs_sub_comm]
          exact hdist_τ.trans_lt hm_h2
        rw [hy_eq ⟨τ, hτ_mem⟩, Real.dist_eq] at h2
        have htri : |x_m - y s| ≤ |φ (ns m) ⟨τ, hτ_mem⟩ - y_bdd ⟨τ, hτ_mem⟩| +
            |y_bdd ⟨τ, hτ_mem⟩ - y s| :=
          abs_sub_le x_m (y_bdd ⟨τ, hτ_mem⟩) (y s)
        have hm1_ge : (1 : ℝ) ≤ M + 1 := by linarith [hM0]
        calc
          |x_m - y s|
            ≤ |φ (ns m) ⟨τ, hτ_mem⟩ - y_bdd ⟨τ, hτ_mem⟩| + |y_bdd ⟨τ, hτ_mem⟩ - y s| := htri
          _ < (δ / 2) / (M + 1) + δ / 2 := add_lt_add (h1.trans_lt hm_φ) h2
          _ ≤ δ / 2 + δ / 2 := add_le_add (div_le_self (half_pos hδ).le hm1_ge) le_rfl
          _ = δ := add_halves δ
      have hp_dist : dist (τ, x_m) (s, y s) < δ := max_lt hd_t hd_x
      have heq_F : F s (y s) = Ftilde s (y s) := by
        simp [Ftilde, clampIcc_eq_self hs, clampIcc_eq_self (hy_mem s hs)]
      change |eulerStepRHS Ftilde t₀ x₀ (h (ns m)) (ns m + 1) s - F s (y s)| ≤ ε
      rw [heq_g, heq_F, ← Real.dist_eq]
      exact (hδ_unif (τ, x_m) ⟨hτ_mem, hxm_mem⟩ (s, y s) ⟨hs, hy_mem s hs⟩ hp_dist).le
    have hint_tend : Tendsto (fun m ↦ ∫ s in t₀..t, g_m m s) atTop
        (𝓝 (∫ s in t₀..t, F s (y s))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hg_unif (ε / (2 * T)) (by positivity))
      refine ⟨N, fun m hm ↦ ?_⟩
      have hi_m : IntervalIntegrable (g_m m) volume t₀ t :=
        (eulerStep_integral (hh_pos (ns m)).le (ns m + 1) t ht.1
          ((hh_top (ns m)).symm ▸ ht.2)).1
      have hi_F : IntervalIntegrable (fun s ↦ F s (y s)) volume t₀ t :=
        (hRHS_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_m hi_F]
      have hbound : ‖∫ s in t₀..t, (g_m m s - F s (y s))‖ ≤ (ε / (2 * T)) * |t - t₀| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs
          rw [Real.norm_eq_abs]
          exact hN m hm s ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hbound
      calc
        |∫ s in t₀..t, (g_m m s - F s (y s))| ≤ (ε / (2 * T)) * (t - t₀) := hbound
        _ ≤ (ε / (2 * T)) * T :=
            mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr ht.2) (by positivity)
        _ = ε / 2 := by field_simp [hT.ne']
        _ < ε := half_lt_self hε
    have hlhs_tend : Tendsto (fun m ↦ eulerStep Ftilde t₀ x₀ (h (ns m)) (ns m + 1) t) atTop
        (𝓝 (y t)) := by
      rw [hy_eq ⟨t, ht⟩]
      exact heval_tend ⟨t, ht⟩
    have hrhs_tend : Tendsto (fun m ↦ x₀ + ∫ s in t₀..t, g_m m s) atTop
        (𝓝 (x₀ + ∫ s in t₀..t, F s (y s))) :=
      tendsto_const_nhds.add hint_tend
    have heq_m : (fun m ↦ eulerStep Ftilde t₀ x₀ (h (ns m)) (ns m + 1) t) =
        fun m ↦ x₀ + ∫ s in t₀..t, g_m m s := by
      ext m
      exact (eulerStep_integral (hh_pos (ns m)).le (ns m + 1) t ht.1
        ((hh_top (ns m)).symm ▸ ht.2)).2
    rw [heq_m] at hlhs_tend
    exact tendsto_nhds_unique hlhs_tend hrhs_tend
  refine ⟨y, hy_t₀, hy_mem, fun t ht ↦ ?_⟩
  let g_ext : ℝ → ℝ := fun s ↦ F (clampIcc t₀ (t₀ + T) s) (y (clampIcc t₀ (t₀ + T) s))
  have hg_cont : Continuous g_ext := by
    have h1 : Continuous (fun s ↦ (clampIcc t₀ (t₀ + T) s, y (clampIcc t₀ (t₀ + T) s))) :=
      (continuous_clampIcc t₀ (t₀ + T)).prodMk
        (y_bdd.continuous.comp
          (((continuous_clampIcc t₀ (t₀ + T)).comp (continuous_clampIcc t₀ (t₀ + T))).subtype_mk _))
    have h2 : ContinuousOn (Function.uncurry F) (Icc t₀ (t₀ + T) ×ˢ Icc (x₀ - r) (x₀ + r)) :=
      hF_cont
    exact h2.comp_continuous h1 fun s ↦
      ⟨clampIcc_mem (by linarith) s, hy_mem _ (clampIcc_mem (by linarith) s)⟩
  have hd_int : HasDerivAt (fun u ↦ ∫ s in t₀..u, g_ext s) (g_ext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable t₀ t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hge_eq : g_ext t = F t (y t) := by
    simp [g_ext, clampIcc_eq_self ht]
  rw [hge_eq] at hd_int
  have hcongr_eq : ∀ u ∈ Icc t₀ (t₀ + T), y u = x₀ + ∫ s in t₀..u, g_ext s := by
    intro u hu
    rw [hy_int u hu]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hu.1] at hs
    simp [g_ext, clampIcc_eq_self ⟨hs.1, hs.2.trans hu.2⟩]
  have hd_add : HasDerivWithinAt (fun u ↦ x₀ + ∫ s in t₀..u, g_ext s) (F t (y t))
      (Icc t₀ (t₀ + T)) t :=
    ((hasDerivAt_const t x₀).add hd_int).congr_deriv (zero_add (F t (y t))) |>.hasDerivWithinAt
  exact hd_add.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun u hu ↦ hcongr_eq u hu) (hcongr_eq t ht)

/-- **Global forward continuation on `[t₀, ∞)` under a priori compact bounds.**
Suppose `f : ℝ → ℝ` is continuous on `(0, ∞)`, `x₀ > 0`, and `lo, hi : ℝ → ℝ` satisfy
`0 < lo T ≤ hi T` for all `T > 0` with `lo` antitone and `hi` monotone on `(0, ∞)`. If every
positive solution `y` on `[t₀, t₀ + T]` starting at `x₀` satisfies `lo T ≤ y t ≤ hi T` on
`[t₀, t₀ + T]`, then there exists a global solution `y : ℝ → ℝ` on `[t₀, ∞)` with `y t₀ = x₀`
and `0 < y t` for all `t ≥ t₀`. -/
theorem exists_forall_ge_hasDerivWithinAt_Ici_of_bounds {f lo hi : ℝ → ℝ} {t₀ x₀ : ℝ}
    (hx₀ : 0 < x₀) (hf_cont : ContinuousOn f (Ioi 0))
    (hlo_pos : ∀ T > 0, 0 < lo T) (hlohi : ∀ T > 0, lo T ≤ hi T)
    (hlo_anti : AntitoneOn lo (Ioi 0)) (hhi_mono : MonotoneOn hi (Ioi 0))
    (hx₀_bounds : ∀ T > 0, x₀ ∈ Icc (lo T) (hi T))
    (hbounds : ∀ T > 0, ∀ y : ℝ → ℝ, y t₀ = x₀ → (∀ t ∈ Icc t₀ (t₀ + T), 0 < y t) →
      (∀ t ∈ Icc t₀ (t₀ + T), HasDerivWithinAt y (f (y t)) (Icc t₀ (t₀ + T)) t) →
      ∀ t ∈ Icc t₀ (t₀ + T), y t ∈ Icc (lo T) (hi T)) :
    ∃ y : ℝ → ℝ, y t₀ = x₀ ∧
      ∀ t ∈ Ici t₀, 0 < y t ∧ HasDerivWithinAt y (f (y t)) (Ici t₀) t := by
  have hex_extend : ∀ (N : ℕ) (Y₀ : ℝ → ℝ),
      Y₀ t₀ = x₀ → (∀ t ∈ Icc t₀ (t₀ + (N : ℝ)), 0 < Y₀ t) →
      (∀ t ∈ Icc t₀ (t₀ + (N : ℝ)), HasDerivWithinAt Y₀ (f (Y₀ t)) (Icc t₀ (t₀ + (N : ℝ))) t) →
      ∃ Y₁ : ℝ → ℝ, (∀ t ≤ t₀ + (N : ℝ), Y₁ t = Y₀ t) ∧
        (∀ t ∈ Icc t₀ (t₀ + ((N + 1 : ℕ) : ℝ)), 0 < Y₁ t) ∧
        (∀ t ∈ Icc t₀ (t₀ + ((N + 1 : ℕ) : ℝ)),
          HasDerivWithinAt Y₁ (f (Y₁ t)) (Icc t₀ (t₀ + ((N + 1 : ℕ) : ℝ))) t) := by
    intro N Y₀ hY₀_init hY₀_pos hY₀_deriv
    let T_next : ℝ := (N + 1 : ℕ)
    have hTn_pos : 0 < T_next := by dsimp [T_next]; positivity
    let a : ℝ := lo T_next / 2
    let b : ℝ := hi T_next + 1
    have ha_pos : 0 < a := half_pos (hlo_pos T_next hTn_pos)
    have hab : a ≤ b := by dsimp [a, b]; linarith [hlo_pos T_next hTn_pos, hlohi T_next hTn_pos]
    have hf_ab : ContinuousOn f (Icc a b) := hf_cont.mono fun x hx ↦ ha_pos.trans_le hx.1
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_ab
    let M : ℝ := max M₀ 0 + 1
    have hM_pos : 0 < M := by dsimp [M]; linarith [le_max_right M₀ 0]
    let r : ℝ := min (lo T_next / 2) 1
    have hr_pos : 0 < r := lt_min (half_pos (hlo_pos T_next hTn_pos)) zero_lt_one
    let δ : ℝ := r / M
    have hδ_pos : 0 < δ := div_pos hr_pos hM_pos
    have hstep : ∀ m : ℕ, ∃ Ym : ℝ → ℝ, (∀ t ≤ t₀ + (N : ℝ), Ym t = Y₀ t) ∧
        (∀ t ∈ Icc t₀ (t₀ + (N : ℝ) + min 1 ((m : ℝ) * δ)), 0 < Ym t) ∧
        (∀ t ∈ Icc t₀ (t₀ + (N : ℝ) + min 1 ((m : ℝ) * δ)),
          HasDerivWithinAt Ym (f (Ym t)) (Icc t₀ (t₀ + (N : ℝ) + min 1 ((m : ℝ) * δ))) t) := by
      intro m
      induction m with
      | zero =>
        refine ⟨Y₀, fun _ _ ↦ rfl, ?_, ?_⟩
        · simpa using hY₀_pos
        · simpa using hY₀_deriv
      | succ m ihm =>
        obtain ⟨Ym, hYm_eq, hYm_pos, hYm_deriv⟩ := ihm
        let s₁ : ℝ := (N : ℝ) + min 1 ((m : ℝ) * δ)
        let s₂ : ℝ := (N : ℝ) + min 1 (((m + 1 : ℕ) : ℝ) * δ)
        have hmd_nn : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg m) hδ_pos.le
        have hs₁_nonneg : 0 ≤ s₁ :=
          add_nonneg (Nat.cast_nonneg N) (le_min zero_le_one hmd_nn)
        have hs₁₂ : s₁ ≤ s₂ := by
          dsimp [s₁, s₂]
          gcongr
          linarith [hδ_pos.le]
        rcases eq_or_lt_of_le hs₁₂ with heq | hlt
        · have hassoc : t₀ + (N : ℝ) + min 1 (((m + 1 : ℕ) : ℝ) * δ) =
              t₀ + (N : ℝ) + min 1 ((m : ℝ) * δ) := by
            have heq' : (N : ℝ) + min 1 (((m + 1 : ℕ) : ℝ) * δ) =
                (N : ℝ) + min 1 ((m : ℝ) * δ) := heq.symm
            linarith
          refine ⟨Ym, hYm_eq, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · rw [hassoc] at ht; exact hYm_pos t ht
          · rw [hassoc] at ht ⊢; exact hYm_deriv t ht
        have hYm_init : Ym t₀ = x₀ := by
          rw [hYm_eq t₀ (le_add_of_nonneg_right (Nat.cast_nonneg N)), hY₀_init]
        have hs₁_le : s₁ ≤ T_next := by
          dsimp [s₁, T_next]; push_cast; linarith [min_le_left (1 : ℝ) ((m : ℝ) * δ)]
        have hYm_bnd : Ym (t₀ + s₁) ∈ Icc (lo T_next) (hi T_next) := by
          rcases eq_or_lt_of_le hs₁_nonneg with hs₁0 | hs₁_pos
          · rw [← hs₁0, add_zero, hYm_init]
            exact hx₀_bounds T_next hTn_pos
          · have hb := hbounds s₁ hs₁_pos Ym hYm_init
              (fun t ht ↦ hYm_pos t ⟨ht.1, by have := ht.2; simp only [s₁] at this; linarith⟩)
              (fun t ht ↦ by
                have heqI : Icc t₀ (t₀ + s₁) = Icc t₀ (t₀ + (N : ℝ) + min 1 ((m : ℝ) * δ)) := by
                  simp only [s₁, add_assoc]
                rw [heqI] at ht ⊢
                exact hYm_deriv t ht)
              (t₀ + s₁) ⟨by linarith, le_rfl⟩
            exact ⟨(hlo_anti hs₁_pos hTn_pos hs₁_le).trans hb.1,
              hb.2.trans (hhi_mono hs₁_pos hTn_pos hs₁_le)⟩
        have hrect_sub : Icc (Ym (t₀ + s₁) - r) (Ym (t₀ + s₁) + r) ⊆ Icc a b := by
          intro x hx
          refine ⟨?_, ?_⟩
          · have : r ≤ lo T_next / 2 := min_le_left _ _
            dsimp [a]; linarith [hx.1, hYm_bnd.1]
          · have : r ≤ 1 := min_le_right _ _
            dsimp [b]; linarith [hx.2, hYm_bnd.2]
        have hdt_pos : 0 < s₂ - s₁ := sub_pos.mpr hlt
        have hdt_le : s₂ - s₁ ≤ δ := by
          dsimp [s₁, s₂]
          have h1 : min 1 (((m + 1 : ℕ) : ℝ) * δ) ≤ ((m + 1 : ℕ) : ℝ) * δ := min_le_right _ _
          have hlt1 : min 1 ((m : ℝ) * δ) < 1 := by
            have : s₁ < s₂ := hlt
            dsimp [s₁, s₂] at this
            linarith [min_le_left (1 : ℝ) (((m + 1 : ℕ) : ℝ) * δ)]
          have h2 : min 1 ((m : ℝ) * δ) = (m : ℝ) * δ :=
            min_eq_right (le_of_not_gt fun hgt ↦
              by rw [min_eq_left hgt.le] at hlt1; exact lt_irrefl _ hlt1)
          push_cast at h1 ⊢
          linarith
        have hMdt : M * (s₂ - s₁) ≤ r := by
          calc M * (s₂ - s₁) ≤ M * δ := mul_le_mul_of_nonneg_left hdt_le hM_pos.le
            _ = r := by dsimp [δ]; field_simp [hM_pos.ne']
        obtain ⟨Z, hZ_init, hZ_mem, hZ_deriv⟩ :=
          exists_hasDerivWithinAt_Icc_of_continuousOn (F := fun _ x ↦ f x)
            hdt_pos hr_pos hM_pos.le hMdt
            ((hf_ab.mono hrect_sub).comp continuousOn_snd (fun p hp ↦ hp.2))
            (fun _ _ x hx ↦
              ((hM₀ x (hrect_sub hx)).trans (le_max_left M₀ 0)).trans (by dsimp [M]; linarith))
        have hadd_eq : t₀ + s₁ + (s₂ - s₁) = t₀ + s₂ := by ring
        rw [hadd_eq] at hZ_mem hZ_deriv
        let Ym' : ℝ → ℝ := fun t ↦ if t ≤ t₀ + s₁ then Ym t else Z t
        refine ⟨Ym', ?_, ?_, ?_⟩
        · intro t ht
          have hle1 : t ≤ t₀ + s₁ := by
            have hmin0 : (0 : ℝ) ≤ min 1 ((m : ℝ) * δ) := le_min zero_le_one hmd_nn
            dsimp [s₁]; linarith
          simp only [Ym', hle1, ↓reduceIte, hYm_eq t ht]
        · intro t ht
          have ht' : t ∈ Icc t₀ (t₀ + s₂) := ⟨ht.1, by dsimp [s₂]; linarith [ht.2]⟩
          rcases le_total t (t₀ + s₁) with hle | hge
          · simp only [Ym', hle, ↓reduceIte]
            exact hYm_pos t ⟨ht'.1, by dsimp [s₁] at hle; linarith⟩
          · rcases eq_or_lt_of_le hge with rfl | hgt
            · simp only [Ym', le_rfl, ↓reduceIte]
              exact hYm_pos (t₀ + s₁) ⟨by linarith, by dsimp [s₁]; linarith⟩
            · have hnot : ¬ t ≤ t₀ + s₁ := not_le.mpr hgt
              simp only [Ym', hnot, ↓reduceIte]
              exact ha_pos.trans_le (hrect_sub (hZ_mem t ⟨hge, ht'.2⟩)).1
        · intro t ht
          have heq_I : Icc t₀ (t₀ + (N : ℝ) + min 1 (((m + 1 : ℕ) : ℝ) * δ)) =
              Icc t₀ (t₀ + s₂) := by
            dsimp [s₂]; ring_nf
          rw [heq_I] at ht ⊢
          refine glue_hasDerivWithinAt_Icc (by linarith) (by linarith) hZ_init.symm
            (fun u hu ↦ ?_) hZ_deriv t ht
          have heq_I1 : Icc t₀ (t₀ + s₁) = Icc t₀ (t₀ + (N : ℝ) + min 1 ((m : ℝ) * δ)) := by
            dsimp [s₁]; ring_nf
          rw [heq_I1] at hu ⊢
          exact hYm_deriv u hu
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    have hmin_eq : min 1 ((m : ℝ) * δ) = 1 :=
      min_eq_left (((div_lt_iff₀ hδ_pos).mp hm).le)
    obtain ⟨Y₁, hY₁_eq, hY₁_pos, hY₁_deriv⟩ := hstep m
    rw [hmin_eq] at hY₁_pos hY₁_deriv
    have haddN : t₀ + (N : ℝ) + 1 = t₀ + ((N + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [haddN] at hY₁_pos hY₁_deriv
    exact ⟨Y₁, hY₁_eq, hY₁_pos, hY₁_deriv⟩
  let P : ℕ → (ℝ → ℝ) → Prop := fun N Y ↦
    Y t₀ = x₀ ∧ (∀ t ∈ Icc t₀ (t₀ + (N : ℝ)), 0 < Y t) ∧
      (∀ t ∈ Icc t₀ (t₀ + (N : ℝ)), HasDerivWithinAt Y (f (Y t)) (Icc t₀ (t₀ + (N : ℝ))) t)
  have hP0 : P 0 (fun _ ↦ x₀) := by
    refine ⟨rfl, fun _ _ ↦ hx₀, fun t ht ↦ ?_⟩
    have hteq : t = t₀ := le_antisymm (by simpa using ht.2) ht.1
    subst hteq
    simp only [Nat.cast_zero, add_zero, Icc_self]
    rw [hasDerivWithinAt_iff_tendsto_slope]
    simp
  have hPsucc : ∀ N Y, P N Y → ∃ Y', (∀ t ≤ t₀ + (N : ℝ), Y' t = Y t) ∧ P (N + 1) Y' := by
    intro N Y ⟨h1, h2, h3⟩
    obtain ⟨Y', hY'_eq, hY'_pos, hY'_deriv⟩ := hex_extend N Y h1 h2 h3
    exact ⟨Y', hY'_eq, ⟨by rw [hY'_eq t₀ (le_add_of_nonneg_right (Nat.cast_nonneg N)), h1],
      hY'_pos, hY'_deriv⟩⟩
  let tower : (N : ℕ) → {Y : ℝ → ℝ // P N Y} :=
    Nat.rec ⟨fun _ ↦ x₀, hP0⟩ fun N prev ↦
      ⟨Classical.choose (hPsucc N prev.val prev.property),
        (Classical.choose_spec (hPsucc N prev.val prev.property)).2⟩
  have htower_agree : ∀ (M N : ℕ), M ≤ N →
    ∀ t ≤ t₀ + (M : ℝ), (tower N).val t = (tower M).val t := by
    intro M N hMN
    induction hMN with
    | refl => intro _ _; rfl
    | @step K hMK ih =>
      intro t ht
      have hspec := (Classical.choose_spec (hPsucc K (tower K).val (tower K).property)).1
      have hleK : t ≤ t₀ + (K : ℝ) := ht.trans (by gcongr; exact_mod_cast hMK)
      exact (hspec t hleK).trans (ih t ht)
  let idxOf : ℝ → ℕ := fun t ↦ ⌊max 0 (t - t₀)⌋₊ + 1
  let y : ℝ → ℝ := fun t ↦ (tower (idxOf t)).val t
  have hy_agree : ∀ (N : ℕ) {t : ℝ}, t₀ ≤ t → t < t₀ + (N : ℝ) → y t = (tower N).val t := by
    intro N t ht0 htN
    have hle : idxOf t ≤ N := by
      dsimp [idxOf]
      rw [max_eq_right (sub_nonneg.mpr ht0)]
      have hlt : ⌊t - t₀⌋₊ < N := (Nat.floor_lt (sub_nonneg.mpr ht0)).mpr (by linarith)
      exact Nat.succ_le_of_lt hlt
    refine (htower_agree (idxOf t) N hle t ?_).symm
    dsimp [idxOf]
    rw [max_eq_right (sub_nonneg.mpr ht0)]
    push_cast
    linarith [Nat.lt_floor_add_one (t - t₀)]
  refine ⟨y, ?_, ?_⟩
  · have h0 : t₀ < t₀ + ((1 : ℕ) : ℝ) := by norm_num
    rw [hy_agree 1 le_rfl h0]
    exact (tower 1).property.1
  · intro t ht
    let N : ℕ := idxOf t
    have htN : t < t₀ + (N : ℝ) := by
      dsimp [N, idxOf]
      rw [max_eq_right (sub_nonneg.mpr ht)]
      push_cast
      linarith [Nat.lt_floor_add_one (t - t₀)]
    have hy_eq_N : y t = (tower N).val t := hy_agree N ht htN
    refine ⟨?_, ?_⟩
    · rw [hy_eq_N]
      exact (tower N).property.2.1 t ⟨ht, htN.le⟩
    · have hdN := (tower N).property.2.2 t ⟨ht, htN.le⟩
      have hnhds : Iio (t₀ + (N : ℝ)) ∈ 𝓝 t := Iio_mem_nhds htN
      have hd_sub : HasDerivWithinAt y (f (y t)) (Ici t₀ ∩ Iio (t₀ + (N : ℝ))) t := by
        rw [hy_eq_N]
        refine (hdN.mono fun u (hu : u ∈ Ici t₀ ∩ Iio (t₀ + (N : ℝ))) ↦ ⟨hu.1, hu.2.le⟩)
          |>.congr_of_eventuallyEq ?_ hy_eq_N
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        exact Eventually.of_forall fun u (hu : u ∈ Ici t₀ ∩ Iio (t₀ + (N : ℝ))) ↦
          hy_agree N hu.1 hu.2
      exact hd_sub.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hnhds))

end MainTheorems

end ODE
