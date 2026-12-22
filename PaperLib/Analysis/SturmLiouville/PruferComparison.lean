/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SturmLiouville.PruferCore

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Prüfer Root Counting and $L^1$ Phase Comparison

This module establishes the Prüfer interior root-counting theorem on `[a, b]` and the weak and
strict Sturm–Prüfer phase comparison theorems for $L^1$ Sturm–Liouville equations.

## Main declarations

* `SturmLiouville.hasExactRoots_of_pruferAngle_bounds`: if the Prüfer angle starts in `[0, π)` and
  ends in `(mπ, (m + 1)π]`, then the solution has precisely `m` interior zeros in `(a, b)`.
* `SturmLiouville.pruferAngle_le`: weak $L^1$ Prüfer phase comparison theorem.
* `SturmLiouville.pruferAngle_lt_of_open`: strict $L^1$ Prüfer phase comparison under strict
  inequality a.e. on a nonempty open subinterval.

## References

* Y. Sh. Ilyasov, N. F. Valeev, *On an inverse spectral problem and a generalized Sturm's nodal
  theorem for nonlinear boundary value problems*, arXiv:1809.00229 (2018) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace SturmLiouville

section RootCountingAndComparison

private lemma eventually_gt_of_hasDerivWithinAt_Ioi {f : ℝ → ℝ} {f' x : ℝ}
    (h : HasDerivWithinAt f f' (Ioi x) x) (hf' : 0 < f') : ∀ᶠ y in 𝓝[>] x, f x < f y := by
  rw [hasDerivWithinAt_iff_tendsto] at h
  filter_upwards [h.eventually (Iio_mem_nhds (half_pos hf')), self_mem_nhdsWithin] with y hy1 hy2
  have hpos : 0 < y - x := sub_pos.mpr hy2
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos,
    inv_mul_lt_iff₀ hpos] at hy1
  linarith [(abs_lt.mp hy1).1, mul_pos hpos (half_pos hf')]

private lemma eventually_lt_of_hasDerivWithinAt_Iio {f : ℝ → ℝ} {f' x : ℝ}
    (h : HasDerivWithinAt f f' (Iio x) x) (hf' : 0 < f') : ∀ᶠ y in 𝓝[<] x, f y < f x := by
  rw [hasDerivWithinAt_iff_tendsto] at h
  filter_upwards [h.eventually (Iio_mem_nhds (half_pos hf')), self_mem_nhdsWithin] with y hy1 hy2
  have hpos : 0 < x - y := sub_pos.mpr hy2
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_pos hpos,
    inv_mul_lt_iff₀ hpos] at hy1
  linarith [(abs_lt.mp hy1).2, mul_pos hpos (half_pos hf')]

/-- Upward crossing preservation: if `θ` crosses integer multiples of `π` with derivative `1`
and `kπ ≤ θ(t₁)`, then `kπ < θ(t)` for all `t ∈ (t₁, b]`. -/
theorem angle_gt_int_mul_pi {θ : ℝ → ℝ} {a b t₁ : ℝ}
    (hθ_cont : ContinuousOn θ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, Real.sin (θ t) = 0 → HasDerivWithinAt θ 1 (Icc a b) t)
    (ht₁ : t₁ ∈ Ico a b) (k : ℤ) (hle : (k : ℝ) * Real.pi ≤ θ t₁) :
    ∀ t ∈ Ioc t₁ b, (k : ℝ) * Real.pi < θ t := by
  have hev : ∀ᶠ s in 𝓝[>] t₁, (k : ℝ) * Real.pi < θ s := by
    rcases hle.lt_or_eq with hlt | heq
    · exact ((hθ_cont t₁ (Ico_subset_Icc_self ht₁)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem ht₁)).eventually (Ioi_mem_nhds hlt)
    · have hd := (hderiv t₁ (Ico_subset_Icc_self ht₁)
        (by rw [← heq, Real.sin_int_mul_pi])).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ht₁)
      filter_upwards [eventually_gt_of_hasDerivWithinAt_Ioi hd zero_lt_one] with s hs; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set t₂ : ℝ := (t₁ + min (t₁ + δ) b) / 2
  have ht₂_gt : t₁ < t₂ := by
    have h1 : t₁ < t₁ + δ := lt_add_of_pos_right t₁ hδ_pos
    have h2 : t₁ < min (t₁ + δ) b := lt_min h1 ht₁.2; dsimp only [t₂]; linarith
  have ht₂_init : ∀ s ∈ Ioc t₁ t₂, (k : ℝ) * Real.pi < θ s := fun s hs ↦ by
    refine hδ ⟨?_, hs.1⟩
    have h1 : min (t₁ + δ) b ≤ t₁ + δ := min_le_left _ _
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    dsimp only [t₂] at hs; linarith [hs.2]
  intro t ht; by_contra! hbad
  have ht₂_lt : t₂ < t := lt_of_not_ge fun hle2 ↦ absurd (ht₂_init t ⟨ht.1, hle2⟩) (not_lt.mpr hbad)
  have hS_comp : IsCompact {s ∈ Icc t₂ b | θ s ≤ (k : ℝ) * Real.pi} :=
    isCompact_Icc.of_isClosed_subset
      ((hθ_cont.mono (Icc_subset_Icc (ht₁.1.trans ht₂_gt.le) le_rfl)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic) fun _ hs ↦ hs.1
  obtain ⟨tstar, htstar_mem, htstar_min⟩ := hS_comp.exists_isMinOn ⟨t, ⟨ht₂_lt.le, ht.2⟩, hbad⟩
    continuous_id.continuousOn
  have htstar_gt : t₂ < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h ↦
    absurd (ht₂_init t₂ ⟨ht₂_gt, le_rfl⟩) (not_lt.mpr (h ▸ htstar_mem.2))
  have hmem_lt : Icc a b ∈ 𝓝[<] tstar :=
    mem_of_superset (Icc_mem_nhdsLT (ht₁.1.trans_lt (ht₂_gt.trans htstar_gt)))
      (Icc_subset_Icc_right htstar_mem.1.2)
  have htstar_ge : (k : ℝ) * Real.pi ≤ θ tstar := by
    refine ge_of_tendsto ((hθ_cont tstar ⟨ht₁.1.trans (ht₂_gt.trans htstar_gt).le,
      htstar_mem.1.2⟩).mono_of_mem_nhdsWithin hmem_lt).tendsto ?_
    filter_upwards [Ioo_mem_nhdsLT htstar_gt] with s hs; by_contra! hlt
    exact absurd (htstar_min ⟨⟨hs.1.le, hs.2.le.trans htstar_mem.1.2⟩, hlt.le⟩) (not_le.mpr hs.2)
  have htstar_eq : θ tstar = (k : ℝ) * Real.pi := le_antisymm htstar_mem.2 htstar_ge
  have hd := (hderiv tstar ⟨ht₁.1.trans (ht₂_gt.trans htstar_gt).le, htstar_mem.1.2⟩
    (by rw [htstar_eq, Real.sin_int_mul_pi])).mono_of_mem_nhdsWithin hmem_lt
  obtain ⟨s, hs1, hs2⟩ :=
    ((eventually_lt_of_hasDerivWithinAt_Iio hd zero_lt_one).and (Ioo_mem_nhdsLT htstar_gt)).exists
  exact absurd (htstar_min ⟨⟨hs2.1.le, hs2.2.le.trans htstar_mem.1.2⟩,
    (hs1.trans_eq htstar_eq).le⟩) (not_le.mpr hs2.2)

private lemma angle_lt_int_mul_pi {θ : ℝ → ℝ} {a b t₂ : ℝ}
    (hθ_cont : ContinuousOn θ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, Real.sin (θ t) = 0 → HasDerivWithinAt θ 1 (Icc a b) t)
    (ht₂ : t₂ ∈ Ioc a b) (k : ℤ) (hle : θ t₂ ≤ (k : ℝ) * Real.pi) :
    ∀ t ∈ Ico a t₂, θ t < (k : ℝ) * Real.pi := by
  let ψ : ℝ → ℝ := fun t ↦ -θ (a + b - t)
  have hmap : MapsTo (fun t ↦ a + b - t) (Icc a b) (Icc a b) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hψ_cont : ContinuousOn ψ (Icc a b) :=
    (hθ_cont.comp (continuous_const.sub continuous_id).continuousOn hmap).neg
  have hψ_deriv : ∀ t ∈ Icc a b, Real.sin (ψ t) = 0 → HasDerivWithinAt ψ 1 (Icc a b) t := by
    intro t ht hsin
    have hdθ := hderiv (a + b - t) (hmap ht) (by simpa [ψ, Real.sin_neg] using hsin)
    have hdlin : HasDerivWithinAt (fun r : ℝ ↦ a + b - r) (-1) (Icc a b) t :=
      ((hasDerivWithinAt_const t (Icc a b) (a + b)).sub
        (hasDerivWithinAt_id t (Icc a b))).congr_deriv (by ring)
    exact (hdθ.comp t hdlin hmap).neg.congr_deriv (by ring)
  intro t ht
  have hgt := angle_gt_int_mul_pi (t₁ := a + b - t₂) hψ_cont hψ_deriv
    ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ (-k)
    (by dsimp only [ψ]; rw [show a + b - (a + b - t₂) = t₂ by ring]; push_cast; linarith)
    (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  dsimp only [ψ] at hgt; rw [show a + b - (a + b - t) = t by ring] at hgt
  push_cast at hgt; linarith

/-- If the Prüfer angle starts in `[0, π)` and ends in `(mπ, (m + 1)π]`, then `u` has
precisely `m` interior zeros in `(a, b)`. -/
theorem hasExactRoots_of_pruferAngle_bounds {q : ℝ → ℝ} {lam : ℝ}
    {u u' : ℝ → ℝ} {a b θ₀ : ℝ} {m : ℕ} (hab : a < b)
    (hsol : IsSlOdeSolOn q lam u u' a b)
    (hne : ∀ t ∈ Set.Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0)
    (ha_cos : u' a = pruferRadius u u' a * Real.cos θ₀)
    (ha_sin : u a = pruferRadius u u' a * Real.sin θ₀)
    (ha_mem : pruferAngle q lam u u' a θ₀ a ∈ Set.Ico 0 Real.pi)
    (hb_mem :
      pruferAngle q lam u u' a θ₀ b ∈ Set.Ioc ((m : ℝ) * Real.pi) (((m : ℝ) + 1) * Real.pi)) :
    HasExactRoots u a b m := by
  classical
  let θ := pruferAngle q lam u u' a θ₀
  have hθ_cont := continuousOn_pruferAngle (θ₀ := θ₀) hab.le hsol hne
  have hθ_deriv : ∀ t ∈ Icc a b, Real.sin (θ t) = 0 → HasDerivWithinAt θ 1 (Icc a b) t :=
    fun t ht hsin ↦ hasDerivWithinAt_pruferAngle_of_sin_eq_zero hab hsol hne ha_cos ha_sin ht hsin
  have hpolar := pruferAngle_polar_eq hab.le hsol hne ha_cos ha_sin
  have ha0 : (0 : ℤ) * Real.pi ≤ θ a := by rw [Int.cast_zero, zero_mul]; exact ha_mem.1
  have h_pos_Ioc : ∀ t ∈ Ioc a b, 0 < θ t := fun t ht ↦ by
    have hgt := angle_gt_int_mul_pi hθ_cont hθ_deriv (left_mem_Ico.mpr hab) 0 ha0 t ht
    simpa only [Int.cast_zero, zero_mul] using hgt
  have h_lt_Ico : ∀ t ∈ Ico a b, θ t < ((m + 1 : ℕ) : ℝ) * Real.pi := fun t ht ↦ by
    have hb_le : θ b ≤ ((m + 1 : ℤ) : ℝ) * Real.pi := by push_cast; exact hb_mem.2
    have hlt :=
      angle_lt_int_mul_pi hθ_cont hθ_deriv (right_mem_Ioc.mpr hab) (m + 1 : ℤ) hb_le t ht
    push_cast at hlt ⊢; exact hlt
  have hex : ∀ j ∈ Finset.Icc 1 m, ∃ x ∈ Ioo a b, θ x = (j : ℝ) * Real.pi := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj.2
    exact intermediate_value_Ioo hab.le hθ_cont
      ⟨by nlinarith [ha_mem.2, Real.pi_pos], by nlinarith [hb_mem.1, Real.pi_pos]⟩
  let root : ℕ → ℝ := fun j ↦
    if h : ∃ x ∈ Ioo a b, θ x = (j : ℝ) * Real.pi then Classical.choose h else a
  have hroot_spec : ∀ j ∈ Finset.Icc 1 m, root j ∈ Ioo a b ∧ θ (root j) = (j : ℝ) * Real.pi :=
    fun j hj ↦ by simpa only [root, dite_eq_left (hex j hj)] using Classical.choose_spec (hex j hj)
  refine ⟨(Finset.Icc 1 m).image root, ?_, ?_⟩
  · ext x
    simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩; obtain ⟨hx_mem, hx_eq⟩ := hroot_spec j (Finset.mem_Icc.mpr hj)
      refine ⟨hx_mem, ?_⟩; rw [(hpolar (root j) (Ioo_subset_Icc_self hx_mem)).2.1]
      change pruferRadius u u' (root j) * Real.sin (θ (root j)) = 0
      rw [hx_eq, show (j : ℝ) * Real.pi = ((j : ℤ) : ℝ) * Real.pi by norm_num,
        Real.sin_int_mul_pi, mul_zero]
    · rintro ⟨hx_mem, hux⟩
      have hr_pos := pruferRadius_pos (hne x (Ioo_subset_Icc_self hx_mem))
      have hsin : Real.sin (θ x) = 0 := by
        rw [(hpolar x (Ioo_subset_Icc_self hx_mem)).2.1] at hux
        exact (mul_eq_zero.mp hux).resolve_left hr_pos.ne'
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have hk_pos : 0 < k := by
        have hgt := h_pos_Ioc x (Ioo_subset_Ioc_self hx_mem); rw [← hk] at hgt
        exact_mod_cast pos_of_mul_pos_left hgt Real.pi_pos.le
      have hk_lt : k < (m + 1 : ℤ) := by
        have hlt := h_lt_Ico x (Ioo_subset_Ico_self hx_mem); rw [← hk] at hlt
        exact_mod_cast lt_of_mul_lt_mul_right hlt Real.pi_pos.le
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk_pos.le).symm⟩
      have hj_mem : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine ⟨j, Finset.mem_Icc.mp hj_mem, ?_⟩; obtain ⟨hr_mem, hr_eq⟩ := hroot_spec j hj_mem
      by_contra! hne_x; rcases hne_x.lt_or_gt with hlt_x | hgt_x
      · have hgt := angle_gt_int_mul_pi hθ_cont hθ_deriv (Ioo_subset_Ico_self hr_mem) (j : ℤ)
          (by change (j : ℝ) * Real.pi ≤ θ (root j); exact hr_eq.ge) x ⟨hlt_x, hx_mem.2.le⟩
        have h1 : ((j : ℤ) : ℝ) * Real.pi = θ x := by simpa using hk
        linarith
      · have hgt := angle_gt_int_mul_pi hθ_cont hθ_deriv (Ioo_subset_Ico_self hx_mem) (j : ℤ)
          (by change (j : ℝ) * Real.pi ≤ θ x; simpa using hk.le) (root j) ⟨hgt_x, hr_mem.2.le⟩
        have h1 : ((j : ℤ) : ℝ) * Real.pi = θ (root j) := by push_cast; exact hr_eq.symm
        linarith
  · rw [Finset.card_image_of_injOn]
    · simp [Nat.card_Icc]
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (hroot_spec j₁ hj₁).2; have h2 := (hroot_spec j₂ hj₂).2; rw [heq] at h1
      exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne' (h1.symm.trans h2)

private lemma prufer_trig_diff_le_abs {q₁ q₂ lam₁ lam₂ θ₁ θ₂ : ℝ}
    (hq : lam₁ - q₁ ≤ lam₂ - q₂) :
    (Real.cos θ₁ ^ 2 + (lam₁ - q₁) * Real.sin θ₁ ^ 2) -
      (Real.cos θ₂ ^ 2 + (lam₂ - q₂) * Real.sin θ₂ ^ 2) ≤ (2 + 2 * |lam₂ - q₂|) * |θ₁ - θ₂| := by
  have hsin_abs : |Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2| ≤ 2 * |θ₁ - θ₂| := by
    rw [show Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2 =
      (Real.sin θ₁ - Real.sin θ₂) * (Real.sin θ₁ + Real.sin θ₂) by ring, abs_mul]
    have h2 : |Real.sin θ₁ + Real.sin θ₂| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one θ₁, Real.abs_sin_le_one θ₂])
    nlinarith [Real.abs_sin_sub_sin_le θ₁ θ₂, abs_nonneg (Real.sin θ₁ - Real.sin θ₂),
      abs_nonneg (Real.sin θ₁ + Real.sin θ₂)]
  have hcos : Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2 ≤ 2 * |θ₁ - θ₂| := by
    linarith [Real.cos_sq_add_sin_sq θ₁, Real.cos_sq_add_sin_sq θ₂,
      neg_le_abs (Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2)]
  have hq_mul : (lam₁ - q₁) * Real.sin θ₁ ^ 2 - (lam₂ - q₂) * Real.sin θ₂ ^ 2 ≤
      2 * |lam₂ - q₂| * |θ₁ - θ₂| := by
    calc (lam₁ - q₁) * Real.sin θ₁ ^ 2 - (lam₂ - q₂) * Real.sin θ₂ ^ 2
      _ ≤ (lam₂ - q₂) * (Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg (Real.sin θ₁))]
      _ ≤ |lam₂ - q₂| * |Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |lam₂ - q₂| * (2 * |θ₁ - θ₂|) := mul_le_mul_of_nonneg_left hsin_abs (abs_nonneg _)
      _ = 2 * |lam₂ - q₂| * |θ₁ - θ₂| := by ring
  linarith

/-- Integrability of `cos² θ(s) + (λ - q(s)) sin² θ(s)` on `[a, b]` for continuous `θ` and
$L^1$ potential `q`. -/
theorem prufer_trig_integrableOn {q : ℝ → ℝ} {lam a b : ℝ} {θ : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo a b)) (hθ : ContinuousOn θ (Icc a b)) :
    IntegrableOn (fun s ↦ Real.cos (θ s) ^ 2 + (lam - q s) * Real.sin (θ s) ^ 2) (Icc a b) :=
  (Real.continuous_cos.comp_continuousOn hθ).pow 2 |>.integrableOn_Icc.add
    (integrableOn_mul_continuousOn_Icc
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
        ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hq))
      ((Real.continuous_sin.comp_continuousOn hθ).pow 2))

/-- Subinterval integral formula for `pruferAngle` differences on `[a, b]`. -/
theorem prufer_angle_sub_eq_integral {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    {a b θ₀ c d : ℝ} (hab : a ≤ b) (hsol : IsSlOdeSolOn q lam u u' a b)
    (hne : ∀ t ∈ Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0)
    (ha_cos : u' a = pruferRadius u u' a * Real.cos θ₀)
    (ha_sin : u a = pruferRadius u u' a * Real.sin θ₀) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    pruferAngle q lam u u' a θ₀ d - pruferAngle q lam u u' a θ₀ c =
      ∫ s in c..d, (Real.cos (pruferAngle q lam u u' a θ₀ s) ^ 2 +
        (lam - q s) * Real.sin (pruferAngle q lam u u' a θ₀ s) ^ 2) := by
  have hp := pruferAngle_polar_eq hab hsol hne ha_cos ha_sin
  have hg := prufer_trig_integrableOn (lam := lam) hsol.2.2.1
    (continuousOn_pruferAngle (θ₀ := θ₀) hab hsol hne)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn_Icc hg (left_mem_Icc.mpr hab) hc)
    (intervalIntegrable_of_integrableOn_Icc hg hc hd)
  linarith [(hp d hd).2.2, (hp c hc).2.2]

/-- $L^1$ Prüfer phase comparison: if `θ₁(a) ≤ θ₂(a)` and `λ₁ - q₁ ≤ λ₂ - q₂` a.e. on
`(a, b)`, then `θ₁(t) ≤ θ₂(t)` for all `t ∈ [a, b]`. -/
theorem pruferAngle_le {q₁ q₂ : ℝ → ℝ} {lam₁ lam₂ : ℝ}
    {u₁ u₁' u₂ u₂' : ℝ → ℝ} {a b θ₁₀ θ₂₀ : ℝ} (hab : a ≤ b)
    (h₁ : IsSlOdeSolOn q₁ lam₁ u₁ u₁' a b) (h₂ : IsSlOdeSolOn q₂ lam₂ u₂ u₂' a b)
    (hne₁ : ∀ t ∈ Set.Icc a b, u₁ t ^ 2 + u₁' t ^ 2 ≠ 0)
    (hne₂ : ∀ t ∈ Set.Icc a b, u₂ t ^ 2 + u₂' t ^ 2 ≠ 0)
    (ha₁_cos : u₁' a = pruferRadius u₁ u₁' a * Real.cos θ₁₀)
    (ha₁_sin : u₁ a = pruferRadius u₁ u₁' a * Real.sin θ₁₀)
    (ha₂_cos : u₂' a = pruferRadius u₂ u₂' a * Real.cos θ₂₀)
    (ha₂_sin : u₂ a = pruferRadius u₂ u₂' a * Real.sin θ₂₀)
    (hθa : pruferAngle q₁ lam₁ u₁ u₁' a θ₁₀ a ≤ pruferAngle q₂ lam₂ u₂ u₂' a θ₂₀ a)
    (hle : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo a b), lam₁ - q₁ s ≤ lam₂ - q₂ s) :
    ∀ t ∈ Set.Icc a b,
      pruferAngle q₁ lam₁ u₁ u₁' a θ₁₀ t ≤ pruferAngle q₂ lam₂ u₂ u₂' a θ₂₀ t := by
  let θ₁ := pruferAngle q₁ lam₁ u₁ u₁' a θ₁₀; let θ₂ := pruferAngle q₂ lam₂ u₂ u₂' a θ₂₀
  let Δ : ℝ → ℝ := fun t ↦ θ₁ t - θ₂ t
  have hθ₁_cont := continuousOn_pruferAngle (θ₀ := θ₁₀) hab h₁ hne₁
  have hθ₂_cont := continuousOn_pruferAngle (θ₀ := θ₂₀) hab h₂ hne₂
  have hΔ_cont := hθ₁_cont.sub hθ₂_cont
  have hg₁_int := prufer_trig_integrableOn (lam := lam₁) h₁.2.2.1 hθ₁_cont
  have hg₂_int := prufer_trig_integrableOn (lam := lam₂) h₂.2.2.1 hθ₂_cont
  let k : ℝ → ℝ := fun s ↦ 2 + 2 * |lam₂ - q₂ s|
  have hk_int : IntegrableOn k (Icc a b) := (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
    (((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
      ((integrableOn_Icc_iff_integrableOn_Ioo).mpr h₂.2.2.1)).abs.const_mul 2)
  have hkΔ_int := integrableOn_mul_continuousOn_Icc hk_int hΔ_cont
  have hle_ioc : ∀ᵐ s, s ∈ Ioc a b → lam₁ - q₁ s ≤ lam₂ - q₂ s := by
    rwa [← ae_restrict_iff' measurableSet_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  intro t₂ ht₂; by_contra! hbad
  have hS_comp : IsCompact {t ∈ Icc a t₂ | Δ t ≤ 0} := isCompact_Icc.of_isClosed_subset
    ((hΔ_cont.mono (Icc_subset_Icc_right ht₂.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic) fun _ ht ↦ ht.1
  obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := hS_comp.exists_isMaxOn ⟨a, ⟨le_rfl, ht₂.1⟩, sub_nonpos.mpr hθa⟩
    continuous_id.continuousOn
  have ht₁_lt : t₁ < t₂ := lt_of_le_of_ne ht₁_mem.1.2 fun h ↦ by
    have ht1_le := ht₁_mem.2; rw [h] at ht1_le; dsimp only [Δ] at ht1_le; linarith
  have hΔ_pos_on : ∀ s ∈ Ioc t₁ t₂, 0 < Δ s := fun s hs ↦ by
    by_contra! hle0
    exact absurd (ht₁_max ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, hle0⟩) (not_le.mpr hs.1)
  have hsub12 := Icc_subset_Icc ht₁_mem.1.1 ht₂.2
  have hgr : ∀ t ∈ Icc t₁ t₂, Δ t ≤ 0 + ∫ s in t₁..t, k s * Δ s := fun t ht ↦ by
    have htb := hsub12 ht; have ht₁b : t₁ ∈ Icc a b := ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht₂.2⟩
    have hsub_int : Δ t - Δ t₁ = ∫ s in t₁..t,
        ((Real.cos (θ₁ s) ^ 2 + (lam₁ - q₁ s) * Real.sin (θ₁ s) ^ 2) -
          (Real.cos (θ₂ s) ^ 2 + (lam₂ - q₂ s) * Real.sin (θ₂ s) ^ 2)) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_of_integrableOn_Icc hg₁_int ht₁b htb)
        (intervalIntegrable_of_integrableOn_Icc hg₂_int ht₁b htb),
        ← prufer_angle_sub_eq_integral hab h₁ hne₁ ha₁_cos ha₁_sin ht₁b htb,
        ← prufer_angle_sub_eq_integral hab h₂ hne₂ ha₂_cos ha₂_sin ht₁b htb]
      dsimp only [Δ, θ₁, θ₂]; ring
    have hpt : (fun s ↦ (Real.cos (θ₁ s) ^ 2 + (lam₁ - q₁ s) * Real.sin (θ₁ s) ^ 2) -
        (Real.cos (θ₂ s) ^ 2 + (lam₂ - q₂ s) * Real.sin (θ₂ s) ^ 2)) ≤ᵐ[volume.restrict (Icc t₁ t)]
        fun s ↦ k s * Δ s := by
      rw [Filter.EventuallyLE, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hle_ioc] with s hs hst
      have htrig := prufer_trig_diff_le_abs (θ₁ := θ₁ s) (θ₂ := θ₂ s)
        (hs ⟨ht₁_mem.1.1.trans_lt hst.1, hst.2.trans (ht.2.trans ht₂.2)⟩)
      rw [abs_of_pos (hΔ_pos_on s ⟨hst.1, hst.2.trans ht.2⟩)] at htrig; exact htrig
    have hint_le := intervalIntegral.integral_mono_ae_restrict ht.1
      ((intervalIntegrable_of_integrableOn_Icc hg₁_int ht₁b htb).sub
        (intervalIntegrable_of_integrableOn_Icc hg₂_int ht₁b htb))
      (intervalIntegrable_of_integrableOn_Icc hkΔ_int ht₁b htb) hpt
    have h1 : θ₁ t₁ - θ₂ t₁ ≤ 0 := ht₁_mem.2
    change θ₁ t - θ₂ t - (θ₁ t₁ - θ₂ t₁) = _ at hsub_int
    change _ ≤ ∫ s in t₁..t, k s * (θ₁ s - θ₂ s) at hint_le
    change θ₁ t - θ₂ t ≤ 0 + ∫ s in t₁..t, k s * (θ₁ s - θ₂ s); linarith
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (hΔ_cont.mono hsub12)
    (hk_int.mono_set hsub12) (Eventually.of_forall fun _ ↦ by positivity) hgr
    t₂ ⟨ht₁_lt.le, le_rfl⟩
  rw [zero_mul] at hres; have h2 : θ₁ t₂ - θ₂ t₂ ≤ 0 := hres; linarith

private lemma exists_lt_of_ae_lt_on_Ioo {q₁ q₂ : ℝ → ℝ} {lam₁ lam₂ : ℝ}
    {u₁ u₁' u₂ u₂' : ℝ → ℝ} {a b c d θ₁₀ θ₂₀ : ℝ} (hab : a < b)
    (h₁ : IsSlOdeSolOn q₁ lam₁ u₁ u₁' a b) (h₂ : IsSlOdeSolOn q₂ lam₂ u₂ u₂' a b)
    (hne₁ : ∀ t ∈ Icc a b, u₁ t ^ 2 + u₁' t ^ 2 ≠ 0)
    (hne₂ : ∀ t ∈ Icc a b, u₂ t ^ 2 + u₂' t ^ 2 ≠ 0)
    (ha₁_cos : u₁' a = pruferRadius u₁ u₁' a * Real.cos θ₁₀)
    (ha₁_sin : u₁ a = pruferRadius u₁ u₁' a * Real.sin θ₁₀)
    (ha₂_cos : u₂' a = pruferRadius u₂ u₂' a * Real.cos θ₂₀)
    (ha₂_sin : u₂ a = pruferRadius u₂ u₂' a * Real.sin θ₂₀)
    (hθ_le : ∀ t ∈ Icc a b, pruferAngle q₁ lam₁ u₁ u₁' a θ₁₀ t ≤ pruferAngle q₂ lam₂ u₂ u₂' a θ₂₀ t)
    (hcd : c < d) (hsub : Ioo c d ⊆ Ioo a b)
    (hlt : ∀ᵐ s ∂volume.restrict (Ioo c d), lam₁ - q₁ s < lam₂ - q₂ s) :
    ∃ t₀ ∈ Ioo c d, pruferAngle q₁ lam₁ u₁ u₁' a θ₁₀ t₀ < pruferAngle q₂ lam₂ u₂ u₂' a θ₂₀ t₀ := by
  let θ₁ := pruferAngle q₁ lam₁ u₁ u₁' a θ₁₀; let θ₂ := pruferAngle q₂ lam₂ u₂ u₂' a θ₂₀
  have hθ₁_cont := continuousOn_pruferAngle (θ₀ := θ₁₀) hab.le h₁ hne₁
  have hθ₂_cont := continuousOn_pruferAngle (θ₀ := θ₂₀) hab.le h₂ hne₂
  have hg₁_int := prufer_trig_integrableOn (lam := lam₁) h₁.2.2.1 hθ₁_cont
  have hg₂_int := prufer_trig_integrableOn (lam := lam₂) h₂.2.2.1 hθ₂_cont
  by_contra! hnot
  have heq_cd : ∀ t ∈ Ioo c d, θ₁ t = θ₂ t := fun t ht ↦
    le_antisymm (hθ_le t (Ioo_subset_Icc_self (hsub ht))) (hnot t ht)
  have hex_s₀ : ∃ s₀ ∈ Ioo c d, Real.sin (θ₁ s₀) ≠ 0 := by
    set m : ℝ := (c + d) / 2
    have hm_cd : m ∈ Ioo c d := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_ab := hsub hm_cd
    by_cases hsm : Real.sin (θ₁ m) = 0
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsm
      have hd := (hasDerivWithinAt_pruferAngle_of_sin_eq_zero hab h₁ hne₁ ha₁_cos ha₁_sin
        (Ioo_subset_Icc_self hm_ab) hsm).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem (Ioo_subset_Ico_self hm_ab))
      have hlt_pi : ∀ᶠ s in 𝓝[>] m, θ₁ s < (k : ℝ) * Real.pi + Real.pi :=
        ((hθ₁_cont m (Ioo_subset_Icc_self hm_ab)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT_of_mem (Ioo_subset_Ico_self hm_ab))).eventually
          (Iio_mem_nhds (by linarith [Real.pi_pos]))
      obtain ⟨s₀, hs₀_gt, hs₀_lt, hs₀_d⟩ :=
        ((eventually_gt_of_hasDerivWithinAt_Ioi hd zero_lt_one).and
          (hlt_pi.and (Ioo_mem_nhdsGT hm_cd.2))).exists
      refine ⟨s₀, ⟨hm_cd.1.trans hs₀_d.1, hs₀_d.2⟩, fun h0 ↦ ?_⟩
      obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp h0
      have hj1 : k < j := by
        have h1 : (k : ℝ) * Real.pi < (j : ℝ) * Real.pi := by linarith
        exact_mod_cast lt_of_mul_lt_mul_right h1 Real.pi_pos.le
      have hj2 : j < k + 1 := by
        have h1 : (j : ℝ) * Real.pi < ((k + 1 : ℤ) : ℝ) * Real.pi := by push_cast; linarith
        exact_mod_cast lt_of_mul_lt_mul_right h1 Real.pi_pos.le
      omega
    · exact ⟨m, hm_cd, hsm⟩
  obtain ⟨s₀, hs₀_cd, hs₀_sin⟩ := hex_s₀; have hs₀_ab := hsub hs₀_cd
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (((Real.continuous_sin.comp_continuousOn hθ₁_cont).pow 2).continuousAt
      (Icc_mem_nhds hs₀_ab.1 hs₀_ab.2))
    (Real.sin (θ₁ s₀) ^ 2 / 2) (half_pos (sq_pos_iff.mpr hs₀_sin))
  set η : ℝ := min (δ / 2) (min ((s₀ - c) / 2) ((d - s₀) / 2))
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos)
    (lt_min (half_pos (sub_pos.mpr hs₀_cd.1)) (half_pos (sub_pos.mpr hs₀_cd.2)))
  set c' : ℝ := s₀ - η; set d' : ℝ := s₀ + η; have hc'd' : c' < d' := by linarith
  have hsub' : Icc c' d' ⊆ Ioo c d := fun s hs ↦ by
    have h1 : η ≤ (s₀ - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : η ≤ (d - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc'ab := Ioo_subset_Icc_self (hsub (hsub' ⟨le_rfl, hc'd'.le⟩))
  have hd'ab := Ioo_subset_Icc_self (hsub (hsub' ⟨hc'd'.le, le_rfl⟩))
  let h_int : ℝ → ℝ := fun s ↦ ((lam₂ - q₂ s) - (lam₁ - q₁ s)) * Real.sin (θ₁ s) ^ 2
  have hdiff_zero : ∫ s in c'..d', h_int s = 0 := by
    have hcongr : ∫ s in c'..d', h_int s =
        ∫ s in c'..d', ((Real.cos (θ₂ s) ^ 2 + (lam₂ - q₂ s) * Real.sin (θ₂ s) ^ 2) -
          (Real.cos (θ₁ s) ^ 2 + (lam₁ - q₁ s) * Real.sin (θ₁ s) ^ 2)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        dsimp only [h_int]; rw [heq_cd s (hsub' (uIcc_of_le hc'd'.le ▸ hs))]; ring
    have hc'eq : θ₁ c' = θ₂ c' := heq_cd c' (hsub' ⟨le_rfl, hc'd'.le⟩)
    have hd'eq : θ₁ d' = θ₂ d' := heq_cd d' (hsub' ⟨hc'd'.le, le_rfl⟩)
    rw [hcongr, intervalIntegral.integral_sub
      (intervalIntegrable_of_integrableOn_Icc hg₂_int hc'ab hd'ab)
      (intervalIntegrable_of_integrableOn_Icc hg₁_int hc'ab hd'ab),
      ← prufer_angle_sub_eq_integral hab.le h₂ hne₂ ha₂_cos ha₂_sin hc'ab hd'ab,
      ← prufer_angle_sub_eq_integral hab.le h₁ hne₁ ha₁_cos ha₁_sin hc'ab hd'ab]
    change θ₂ d' - θ₂ c' - (θ₁ d' - θ₁ c') = 0; rw [hc'eq, hd'eq, sub_self]
  have h_ae_pos : ∀ᵐ s ∂volume.restrict (Ioc c' d'), 0 < h_int s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun s hs ↦ hsub' ⟨hs.1.le, hs.2⟩) hlt,
      ae_restrict_mem measurableSet_Ioc] with s hs_lt hs_mem
    have hlt_abs := hδ (x := s) (by
      rw [Real.dist_eq, abs_lt]; have hηδ : η ≤ δ / 2 := min_le_left _ _
      exact ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩)
    rw [Real.dist_eq, abs_lt] at hlt_abs
    dsimp only [Function.comp_apply, Pi.pow_apply] at hlt_abs
    exact mul_pos (sub_pos.mpr hs_lt) (by linarith)
  have hh_integrable : IntervalIntegrable h_int volume c' d' :=
    intervalIntegrable_of_integrableOn_Icc (integrableOn_mul_continuousOn_Icc
      (((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
        ((integrableOn_Icc_iff_integrableOn_Ioo).mpr h₂.2.2.1)).sub
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
          ((integrableOn_Icc_iff_integrableOn_Ioo).mpr h₁.2.2.1)))
      ((Real.continuous_sin.comp_continuousOn hθ₁_cont).pow 2)) hc'ab hd'ab
  have hsupp_pos : 0 < volume (Function.support h_int ∩ Ioc c' d') := by
    rw [← Measure.restrict_apply' (μ := volume) measurableSet_Ioc, pos_iff_ne_zero]; intro hzero
    have hsupp_eq : Function.support h_int = {x | h_int x ≠ 0} := rfl; rw [hsupp_eq] at hzero
    have hae0 : ∀ᵐ s ∂volume.restrict (Ioc c' d'), h_int s = 0 := ae_iff.mpr hzero
    have : NeBot (ae (volume.restrict (Ioc c' d'))) := ae_neBot.mpr (by simp [hc'd'])
    obtain ⟨s, hs1, hs2⟩ := (h_ae_pos.and hae0).exists; linarith
  have hint_pos := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae'
    (by rw [uIoc_of_le hc'd'.le]; exact h_ae_pos.mono fun _ h ↦ h.le)
    hh_integrable).mpr ⟨hc'd', hsupp_pos⟩
  linarith

/-- Strict $L^1$ Prüfer phase comparison: if in addition `a < b` and `λ₁ - q₁ < λ₂ - q₂` a.e.
on some nonempty open subinterval `(c, d) ⊆ (a, b)`, then `θ₁(b) < θ₂(b)`. -/
theorem pruferAngle_lt_of_open {q₁ q₂ : ℝ → ℝ} {lam₁ lam₂ : ℝ}
    {u₁ u₁' u₂ u₂' : ℝ → ℝ} {a b c d θ₁₀ θ₂₀ : ℝ} (hab : a < b)
    (h₁ : IsSlOdeSolOn q₁ lam₁ u₁ u₁' a b) (h₂ : IsSlOdeSolOn q₂ lam₂ u₂ u₂' a b)
    (hne₁ : ∀ t ∈ Set.Icc a b, u₁ t ^ 2 + u₁' t ^ 2 ≠ 0)
    (hne₂ : ∀ t ∈ Set.Icc a b, u₂ t ^ 2 + u₂' t ^ 2 ≠ 0)
    (ha₁_cos : u₁' a = pruferRadius u₁ u₁' a * Real.cos θ₁₀)
    (ha₁_sin : u₁ a = pruferRadius u₁ u₁' a * Real.sin θ₁₀)
    (ha₂_cos : u₂' a = pruferRadius u₂ u₂' a * Real.cos θ₂₀)
    (ha₂_sin : u₂ a = pruferRadius u₂ u₂' a * Real.sin θ₂₀)
    (hθa : pruferAngle q₁ lam₁ u₁ u₁' a θ₁₀ a ≤ pruferAngle q₂ lam₂ u₂ u₂' a θ₂₀ a)
    (hle : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo a b), lam₁ - q₁ s ≤ lam₂ - q₂ s)
    (hcd : c < d) (hsub : Set.Ioo c d ⊆ Set.Ioo a b)
    (hlt : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo c d), lam₁ - q₁ s < lam₂ - q₂ s) :
    pruferAngle q₁ lam₁ u₁ u₁' a θ₁₀ b < pruferAngle q₂ lam₂ u₂ u₂' a θ₂₀ b := by
  let θ₁ := pruferAngle q₁ lam₁ u₁ u₁' a θ₁₀; let θ₂ := pruferAngle q₂ lam₂ u₂ u₂' a θ₂₀
  have hθ_le := pruferAngle_le hab.le h₁ h₂ hne₁ hne₂ ha₁_cos ha₁_sin ha₂_cos ha₂_sin hθa hle
  have hθ₁_cont := continuousOn_pruferAngle (θ₀ := θ₁₀) hab.le h₁ hne₁
  have hθ₂_cont := continuousOn_pruferAngle (θ₀ := θ₂₀) hab.le h₂ hne₂
  have hg₁_int := prufer_trig_integrableOn (lam := lam₁) h₁.2.2.1 hθ₁_cont
  have hg₂_int := prufer_trig_integrableOn (lam := lam₂) h₂.2.2.1 hθ₂_cont
  obtain ⟨t₀, ht₀_cd, ht₀_lt⟩ := exists_lt_of_ae_lt_on_Ioo hab h₁ h₂ hne₁ hne₂
    ha₁_cos ha₁_sin ha₂_cos ha₂_sin hθ_le hcd hsub hlt
  have ht₀_ab := Ioo_subset_Icc_self (hsub ht₀_cd)
  let Φ : ℝ → ℝ := fun t ↦ θ₂ t - θ₁ t
  have hΦ_cont := (hθ₂_cont.mono (Icc_subset_Icc_left ht₀_ab.1)).sub
    (hθ₁_cont.mono (Icc_subset_Icc_left ht₀_ab.1))
  let k : ℝ → ℝ := fun s ↦ 2 + 2 * |lam₂ - q₂ s|
  have hk_int : IntegrableOn k (Icc a b) := (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
    (((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
      ((integrableOn_Icc_iff_integrableOn_Ioo).mpr h₂.2.2.1)).abs.const_mul 2)
  have hkΦ_int := integrableOn_mul_continuousOn_Icc
    (hk_int.mono_set (Icc_subset_Icc_left ht₀_ab.1)) hΦ_cont
  have hle_ioc : ∀ᵐ s, s ∈ Ioc a b → lam₁ - q₁ s ≤ lam₂ - q₂ s := by
    rwa [← ae_restrict_iff' measurableSet_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hgr : ∀ t ∈ Icc t₀ b, Φ t ≤ Φ b + ∫ s in t..b, k s * Φ s := fun t ht ↦ by
    have htb : t ∈ Icc a b := ⟨ht₀_ab.1.trans ht.1, ht.2⟩; have hbb := right_mem_Icc.mpr hab.le
    have hsub_int : Φ t = Φ b - ∫ s in t..b,
        ((Real.cos (θ₂ s) ^ 2 + (lam₂ - q₂ s) * Real.sin (θ₂ s) ^ 2) -
          (Real.cos (θ₁ s) ^ 2 + (lam₁ - q₁ s) * Real.sin (θ₁ s) ^ 2)) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_of_integrableOn_Icc hg₂_int htb hbb)
        (intervalIntegrable_of_integrableOn_Icc hg₁_int htb hbb),
        ← prufer_angle_sub_eq_integral hab.le h₂ hne₂ ha₂_cos ha₂_sin htb hbb,
        ← prufer_angle_sub_eq_integral hab.le h₁ hne₁ ha₁_cos ha₁_sin htb hbb]
      dsimp only [Φ, θ₁, θ₂]; ring
    have hpt : (fun x ↦ -((Real.cos (θ₂ x) ^ 2 + (lam₂ - q₂ x) * Real.sin (θ₂ x) ^ 2) -
        (Real.cos (θ₁ x) ^ 2 + (lam₁ - q₁ x) * Real.sin (θ₁ x) ^ 2))) ≤ᵐ[volume.restrict (Icc t b)]
        fun s ↦ k s * Φ s := by
      rw [Filter.EventuallyLE, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hle_ioc] with s hs hst
      have hsab : s ∈ Ioc a b := ⟨htb.1.trans_lt hst.1, hst.2⟩
      have htrig := prufer_trig_diff_le_abs (θ₁ := θ₁ s) (θ₂ := θ₂ s) (hs hsab)
      rw [abs_of_nonpos (sub_nonpos.mpr (hθ_le s (Ioc_subset_Icc_self hsab))), neg_sub] at htrig
      dsimp only [k, Φ, θ₁, θ₂] at *; linarith
    have hint_le : (∫ s in t..b, -((Real.cos (θ₂ s) ^ 2 + (lam₂ - q₂ s) * Real.sin (θ₂ s) ^ 2) -
        (Real.cos (θ₁ s) ^ 2 + (lam₁ - q₁ s) * Real.sin (θ₁ s) ^ 2))) ≤ ∫ s in t..b, k s * Φ s :=
      intervalIntegral.integral_mono_ae_restrict ht.2
        ((intervalIntegrable_of_integrableOn_Icc hg₂_int htb hbb).sub
          (intervalIntegrable_of_integrableOn_Icc hg₁_int htb hbb)).neg
        (intervalIntegrable_of_integrableOn_Icc hkΦ_int ⟨ht.1, ht.2⟩ ⟨ht₀_ab.2, le_rfl⟩) hpt
    rw [intervalIntegral.integral_neg] at hint_le; linarith
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hΦ_cont
    (hk_int.mono_set (Icc_subset_Icc_left ht₀_ab.1)) (Eventually.of_forall fun _ ↦ by positivity)
    hgr t₀ ⟨le_rfl, ht₀_ab.2⟩
  by_contra! hle_b
  have hprod := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_b)
    (Real.exp_pos (∫ s in t₀..b, k s)).le
  have hres0 : θ₂ t₀ - θ₁ t₀ ≤ (θ₂ b - θ₁ b) * Real.exp (∫ s in t₀..b, k s) := hres
  linarith

end RootCountingAndComparison

end SturmLiouville
