/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.LienardCenter.Basic

import PaperLib.Analysis.ODE.LienardCenter.Polar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Sufficiency of Oddness for Analytic Liénard Phase Centers

Proof that if `f` and `g` are real-analytic at `0` with `f` and `g` odd near `0`, `f 0 = g 0 = 0`,
and `0 < deriv g 0`, then `(0, 0)` is a local phase center (`ODE.isPhaseCenter_of_eventually_odd`).

## References

* Olga S. Rozanova, *Criterion of singularity formation for radial solutions of the pressureless
  Euler-Poisson equations in exceptional dimension*, arXiv:2408.13794 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped Interval NNReal

namespace ODE

section Sufficiency

private def clampR (r x : ℝ) : ℝ := max (-r) (min r x)

private lemma lipschitzWith_one_clampR (r : ℝ) : LipschitzWith 1 (clampR r) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  have h1 : ∀ a b, clampR r a - clampR r b ≤ |a - b| := fun a b ↦ by
    rcases le_total (-r) r with hr | hr
    · dsimp [clampR]
      rcases le_total a (-r) with ha1 | ha1 <;> rcases le_total a r with ha2 | ha2 <;>
        rcases le_total b (-r) with hb1 | hb1 <;> rcases le_total b r with hb2 | hb2 <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right,
          ha1, ha2, hb1, hb2, hr] <;> linarith [le_abs_self (a - b), abs_nonneg (a - b)]
    · dsimp [clampR]; rw [max_eq_left ((min_le_left _ _).trans hr),
        max_eq_left ((min_le_left _ _).trans hr), sub_self]; exact abs_nonneg _
  exact ⟨h1 x y, by rw [abs_sub_comm]; exact h1 y x⟩

private lemma clampR_mem_Icc {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : clampR r x ∈ Icc (-r) r :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_self {r x : ℝ} (hx : x ∈ Icc (-r) r) : clampR r x = x := by
  simp [clampR, min_eq_right hx.2, max_eq_right hx.1]


private lemma hasDerivWithinAt_Icc_glue {u u' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (h2 : ∀ s ∈ Icc b c, HasDerivWithinAt u (u' s) (Icc b c) s) :
    ∀ s ∈ Icc a c, HasDerivWithinAt u (u' s) (Icc a c) s := fun s hs ↦ by
  rcases lt_trichotomy s b with hlt | heq | hgt
  · exact (h1 s ⟨hs.1, hlt.le⟩).mono_of_mem_nhdsWithin (mem_of_superset
      (inter_mem_nhdsWithin (Icc a c) (Iio_mem_nhds hlt)) fun x hx ↦ ⟨hx.1.1, hx.2.le⟩)
  · subst heq; have hun := (h1 s ⟨hab, le_rfl⟩).union (h2 s ⟨le_rfl, hbc⟩)
    rwa [Icc_union_Icc_eq_Icc hab hbc] at hun
  · exact (h2 s ⟨hgt.le, hs.2⟩).mono_of_mem_nhdsWithin (mem_of_superset
      (inter_mem_nhdsWithin (Icc a c) (Ioi_mem_nhds hgt)) fun x hx ↦ ⟨hx.2.le, hx.1.2⟩)

private lemma hasDerivAt_periodic_of_Icc {u₀ u'₀ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_end : u₀ T = u₀ 0) (hu'_end : u'₀ T = u'₀ 0)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt u₀ (u'₀ s) (Icc 0 T) s) :
    ∀ t, HasDerivAt (fun x ↦ u₀ (x - (⌊x / T⌋ : ℝ) * T)) (u'₀ (t - (⌊t / T⌋ : ℝ) * T)) t := by
  let U : ℝ → ℝ := fun x ↦ u₀ (x - (⌊x / T⌋ : ℝ) * T)
  have hshift_Ico : ∀ (k : ℤ) {s : ℝ}, s ∈ Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T) →
      ⌊s / T⌋ = k := fun k s hs ↦ Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hT).mpr hs.1, (div_lt_iff₀ hT).mpr hs.2⟩
  have hshift_Icc : ∀ (k : ℤ) {s : ℝ}, s ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T) →
      U s = u₀ (s - (k : ℝ) * T) := fun k s hs ↦ by
    rcases hs.2.eq_or_lt with heq | hlt
    · have hk1 : ((k : ℝ) + 1) * T = ((k + 1 : ℤ) : ℝ) * T := by push_cast; ring
      dsimp only [U]; rw [heq, hshift_Ico (k + 1) ⟨hk1.ge, by rw [hk1]; linarith⟩,
        show ((k : ℝ) + 1) * T - ((k + 1 : ℤ) : ℝ) * T = 0 by push_cast; ring,
        show ((k : ℝ) + 1) * T - (k : ℝ) * T = T by ring, hu_end]
    · dsimp only [U]; rw [hshift_Ico k ⟨hs.1, hlt⟩]
  have hd_cell : ∀ (m : ℤ) {t : ℝ}, t ∈ Icc ((m : ℝ) * T) (((m : ℝ) + 1) * T) →
      HasDerivWithinAt U (u'₀ (t - (m : ℝ) * T)) (Icc ((m : ℝ) * T) (((m : ℝ) + 1) * T)) t := by
    intro m t ht
    have hmps : MapsTo (fun s : ℝ ↦ s - (m : ℝ) * T)
        (Icc ((m : ℝ) * T) (((m : ℝ) + 1) * T)) (Icc 0 T) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := ((hd (t - (m : ℝ) * T) ⟨by linarith [ht.1], by linarith [ht.2]⟩).scomp t
      ((hasDerivAt_id' t).sub_const ((m : ℝ) * T)).hasDerivWithinAt hmps).congr_deriv (by ring)
    exact h1.congr (fun _ hs ↦ hshift_Icc m hs) (hshift_Icc m ht)
  intro t; set k : ℤ := ⌊t / T⌋; change HasDerivAt U (u'₀ (t - (k : ℝ) * T)) t
  have hk1 : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
  have hk2 : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
  rcases hk1.eq_or_lt with heq | htlt
  · have hright := (hd_cell k ⟨hk1, hk2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ico_mem_nhdsGE hk2) fun s hs ↦ ⟨hk1.trans hs.1, hs.2.le⟩)
    have ht_end : t = (((k - 1 : ℤ) : ℝ) + 1) * T := by push_cast; linarith
    have hlt' : ((k - 1 : ℤ) : ℝ) * T < t := by push_cast; linarith
    have ht_sub_1 : t - ((k - 1 : ℤ) : ℝ) * T = T := by push_cast; linarith [heq]
    have ht_sub_0 : t - (k : ℝ) * T = 0 := by linarith [heq]
    have hleft := ((hd_cell (k - 1) ⟨hlt'.le, ht_end.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsLE hlt')
        fun s hs ↦ ⟨hs.1.le, hs.2.trans ht_end.le⟩)).congr_deriv
      (by rw [ht_sub_1, hu'_end, ← ht_sub_0])
    exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici]; exact hleft.union hright)
  · exact (hd_cell k ⟨hk1, hk2.le⟩).hasDerivAt (Icc_mem_nhds htlt hk2)

private lemma exists_isLienardSol_periodic_of_halfCycle {f g y y' : ℝ → ℝ} {τ₁ : ℝ}
    (hτ₁ : 0 < τ₁) (hy : ∀ t ∈ Icc 0 τ₁, HasDerivWithinAt y (y' t) (Icc 0 τ₁) t)
    (hy' : ∀ t ∈ Icc 0 τ₁, HasDerivWithinAt y' (-(f (y t) * y' t + g (y t))) (Icc 0 τ₁) t)
    (hy0 : y 0 = 0) (hyτ : y τ₁ = 0) (hy'0 : 0 < y' 0) (hy'τ : y' τ₁ < 0)
    (hy_pos : ∀ t ∈ Ioo 0 τ₁, 0 < y t) (hf_odd : ∀ t ∈ Icc 0 τ₁, f (-y t) = -f (y t))
    (hg_odd : ∀ t ∈ Icc 0 τ₁, g (-y t) = -g (y t)) :
    ∃ Y : ℝ → ℝ, IsLienardSol f g Y ∧ Function.Periodic Y (2 * τ₁) ∧
      (∀ T' ∈ Ioo 0 (2 * τ₁), ¬ Function.Periodic Y T') ∧
      EqOn Y y (Icc 0 τ₁) ∧ (∀ t ∈ Icc 0 τ₁, deriv Y t = y' t) ∧
      (∀ t, ∃ s ∈ Icc 0 τ₁, |Y t| = |y s| ∧ |deriv Y t| = |y' s|) := by
  let T := 2 * τ₁; have hT : 0 < T := by positivity
  let Y₀ : ℝ → ℝ := fun s ↦ if s ≤ τ₁ then y s else -y (T - s)
  let Y'₀ : ℝ → ℝ := fun s ↦ if s ≤ τ₁ then y' s else y' (T - s)
  have hY₀_l : EqOn Y₀ y (Icc 0 τ₁) := fun _ hs ↦ ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim
  have hY'₀_l : EqOn Y'₀ y' (Icc 0 τ₁) := fun _ hs ↦ ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim
  have hY₀_r : EqOn Y₀ (fun s ↦ -y (T - s)) (Icc τ₁ T) := fun s hs ↦ by
    dsimp [Y₀]; split_ifs with h
    · rw [le_antisymm h hs.1, show T - τ₁ = τ₁ by dsimp [T]; ring, hyτ, neg_zero]
    · rfl
  have hY'₀_r : EqOn Y'₀ (fun s ↦ y' (T - s)) (Icc τ₁ T) := fun s hs ↦ by
    dsimp [Y'₀]; split_ifs with h
    · rw [le_antisymm h hs.1, show T - τ₁ = τ₁ by dsimp [T]; ring]
    · rfl
  have hmps : MapsTo (fun s : ℝ ↦ T - s) (Icc τ₁ T) (Icc 0 τ₁) :=
    fun s hs ↦ ⟨by dsimp [T]; linarith [hs.2], by dsimp [T]; linarith [hs.1]⟩
  have hdY₀ := hasDerivWithinAt_Icc_glue (u := Y₀) (u' := Y'₀) (a := 0) (b := τ₁) (c := T)
    hτ₁.le (by dsimp [T]; linarith)
    (fun s hs ↦ ((hy s hs).congr hY₀_l (hY₀_l hs)).congr_deriv (hY'₀_l hs).symm)
    (fun s hs ↦ ((((hy (T - s) (hmps hs)).scomp s
      ((hasDerivAt_id' s).const_sub T).hasDerivWithinAt hmps).neg).congr_deriv
      (by ring)).congr hY₀_r (hY₀_r hs) |>.congr_deriv (hY'₀_r hs).symm)
  have hdY'₀ := hasDerivWithinAt_Icc_glue (u := Y'₀)
    (u' := fun s ↦ -(f (Y₀ s) * Y'₀ s + g (Y₀ s))) (a := 0) (b := τ₁) (c := T)
    hτ₁.le (by dsimp [T]; linarith)
    (fun s hs ↦ ((hy' s hs).congr hY'₀_l (hY'₀_l hs)).congr_deriv (by rw [hY₀_l hs, hY'₀_l hs]))
    (fun s hs ↦ ((hy' (T - s) (hmps hs)).scomp s
      ((hasDerivAt_id' s).const_sub T).hasDerivWithinAt hmps |>.congr
      hY'₀_r (hY'₀_r hs)).congr_deriv
      (by rw [hY₀_r hs, hY'₀_r hs, hf_odd _ (hmps hs), hg_odd _ (hmps hs)]; simp; ring))
  have hY₀_end : Y₀ T = Y₀ 0 := by
    rw [hY₀_r ⟨by linarith, le_rfl⟩, hY₀_l ⟨le_rfl, hτ₁.le⟩]; simp [T, hy0]
  have hY'₀_end : Y'₀ T = Y'₀ 0 := by
    rw [hY'₀_r ⟨by linarith, le_rfl⟩, hY'₀_l ⟨le_rfl, hτ₁.le⟩]; simp [T]
  let Y : ℝ → ℝ := fun t ↦ Y₀ (t - (⌊t / T⌋ : ℝ) * T)
  let Y' : ℝ → ℝ := fun t ↦ Y'₀ (t - (⌊t / T⌋ : ℝ) * T)
  have hY_d := hasDerivAt_periodic_of_Icc hT hY₀_end hY'₀_end hdY₀
  have hY'_d := hasDerivAt_periodic_of_Icc hT hY'₀_end (by rw [hY₀_end, hY'₀_end]) hdY'₀
  have hY_per : Function.Periodic Y T := fun t ↦ by
    dsimp only [Y]; rw [show (t + T) / T = t / T + 1 by field_simp [hT.ne'], Int.floor_add_one]
    push_cast; congr 1; ring
  have hY_Ico : ∀ s ∈ Ico 0 T, Y s = Y₀ s ∧ deriv Y s = Y'₀ s := fun s hs ↦ by
    have hfl : ⌊s / T⌋ = 0 := Int.floor_eq_iff.mpr
      ⟨by simp only [Int.cast_zero]; exact div_nonneg hs.1 hT.le,
       (div_lt_iff₀ hT).mpr (by simpa using hs.2)⟩
    exact ⟨by dsimp [Y]; rw [hfl]; simp, by rw [(hY_d s).deriv]; simp [hfl]⟩
  have hY_eqOn : EqOn Y y (Icc 0 τ₁) := fun t ht ↦
    ((hY_Ico t ⟨ht.1, by dsimp [T]; linarith [ht.2]⟩).1).trans (hY₀_l ht)
  have hderiv_eq : ∀ t ∈ Icc 0 τ₁, deriv Y t = y' t := fun t ht ↦
    ((hY_Ico t ⟨ht.1, by dsimp [T]; linarith [ht.2]⟩).2).trans (hY'₀_l ht)
  refine ⟨Y, ⟨Y', hY_d, hY'_d⟩, hY_per, fun T' hT' hper' ↦ ?_, hY_eqOn, hderiv_eq, fun t ↦ ?_⟩
  · have hYT' : Y T' = 0 := (by simpa using hper' 0 : Y T' = Y 0).trans
      ((hY_eqOn ⟨le_rfl, hτ₁.le⟩).trans hy0)
    rcases lt_trichotomy T' τ₁ with hlt | heq | hgt
    · exact (hy_pos T' ⟨hT'.1, hlt⟩).ne' ((hY_eqOn ⟨hT'.1.le, hlt.le⟩).symm.trans hYT')
    · subst heq
      have hd_eq : deriv Y T' = deriv Y 0 := by
        have hY_d' : ∀ s, HasDerivAt Y (deriv Y s) s :=
          fun s ↦ (hY_d s).congr_deriv (hY_d s).deriv.symm
        have hcomp : HasDerivAt (fun x ↦ Y (x + T')) (deriv Y T') 0 := by
          simpa [Function.comp_def] using
            (hY_d' (0 + T')).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const T')
        rw [← (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (hper' x).symm)).deriv]
      have h' := hd_eq.symm
      rw [hderiv_eq 0 ⟨le_rfl, hτ₁.le⟩, hderiv_eq T' ⟨hτ₁.le, le_rfl⟩] at h'; linarith
    · have hneg := (hY_Ico T' ⟨hT'.1.le, hT'.2⟩).1.trans (hY₀_r ⟨hgt.le, hT'.2.le⟩)
      rw [hYT'] at hneg; linarith [hy_pos (T - T') ⟨by linarith [hT'.2], by dsimp [T]; linarith⟩]
  · set u := t - (⌊t / T⌋ : ℝ) * T
    have hu_Ico : u ∈ Ico 0 T := ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))],
      by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]⟩
    rcases le_or_gt u τ₁ with hu | hu
    · exact ⟨u, ⟨hu_Ico.1, hu⟩, by rw [show Y t = Y₀ u from rfl, hY₀_l ⟨hu_Ico.1, hu⟩],
        by rw [(hY_d t).deriv]; exact congrArg abs (hY'₀_l ⟨hu_Ico.1, hu⟩)⟩
    · exact ⟨T - u, hmps ⟨hu.le, hu_Ico.2.le⟩,
        by rw [show Y t = Y₀ u from rfl, hY₀_r ⟨hu.le, hu_Ico.2.le⟩, abs_neg],
        by rw [(hY_d t).deriv]; exact congrArg abs (hY'₀_r ⟨hu.le, hu_Ico.2.le⟩)⟩


private lemma clamped_traj_trapped {f g F u : ℝ → ℝ} {r₁ R₁ c₁ c₂ K_F T₀ δ_w s_sign : ℝ}
    {Kf Kg : ℝ≥0} (hr₁ : 0 < r₁) (hR₁ : 0 < R₁) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hK_F : 0 ≤ K_F) (hR₁_c : R₁ < c₁ * r₁) (hT₀ : 0 ≤ T₀)
    (hs_sign : s_sign = 1 ∨ s_sign = -1) (hu_cont : ContinuousOn u (Icc (-r₁) r₁))
    (h_box : ∀ y ∈ Icc (-r₁) r₁, HasDerivAt F (f y) y ∧ u y * deriv u y = g y ∧
      HasDerivAt u (deriv u y) y ∧ c₁ ≤ deriv u y ∧ deriv u y ≤ c₂ ∧
      c₁ * |y| ≤ |u y| ∧ |F y| ≤ K_F * u y ^ 2)
    (hF0 : F 0 = 0) (hg0 : g 0 = 0) (hu0_val : u 0 = 0)
    (hKf : LipschitzOnWith Kf F (Icc (-r₁) r₁)) (hKg : LipschitzOnWith Kg g (Icc (-r₁) r₁))
    (hδ_w : δ_w ^ 2 * Real.exp (2 * c₂ * K_F * R₁ * T₀) < R₁ ^ 2)
    {y₀ z₀ : ℝ} (hy₀ : |y₀| < r₁) (hw₀_pos : 0 < u y₀ ^ 2 + z₀ ^ 2)
    (hw₀_lt : u y₀ ^ 2 + z₀ ^ 2 < δ_w ^ 2) :
    let V_cl : ℝ × ℝ → ℝ × ℝ := fun p ↦ (clampR R₁ p.2 - F (clampR r₁ p.1), -g (clampR r₁ p.1))
    ∃ hV : LipschitzWith (max (1 + Kf) Kg) V_cl, ∀ t ∈ Icc 0 T₀,
      let p := ODE.globalSolution V_cl hV (y₀, z₀) (s_sign * t)
      |p.1| < r₁ ∧ 0 < u p.1 ^ 2 + p.2 ^ 2 ∧ u p.1 ^ 2 + p.2 ^ 2 < R₁ ^ 2 ∧ |p.2| < R₁ := by
  intro V_cl; have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc₁₂
  have hV : LipschitzWith (max (1 + Kf) Kg) V_cl := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Prod.dist_eq, NNReal.coe_max, max_mul_of_nonneg _ _ dist_nonneg]
    have hc1 := (lipschitzWith_one_clampR r₁).dist_le_mul p.1 q.1
    have hc2 := (lipschitzWith_one_clampR R₁).dist_le_mul p.2 q.2
    rw [NNReal.coe_one, one_mul] at hc1 hc2
    have hF1 := (hKf.dist_le_mul (clampR r₁ p.1) (clampR_mem_Icc hr₁.le p.1) (clampR r₁ q.1)
      (clampR_mem_Icc hr₁.le q.1)).trans (mul_le_mul_of_nonneg_left hc1 Kf.coe_nonneg)
    have hg1 := (hKg.dist_le_mul (clampR r₁ p.1) (clampR_mem_Icc hr₁.le p.1) (clampR r₁ q.1)
      (clampR_mem_Icc hr₁.le q.1)).trans (mul_le_mul_of_nonneg_left hc1 Kg.coe_nonneg)
    have htri : dist (clampR R₁ p.2 - F (clampR r₁ p.1)) (clampR R₁ q.2 - F (clampR r₁ q.1)) ≤
        dist (clampR R₁ p.2) (clampR R₁ q.2) + dist (F (clampR r₁ p.1)) (F (clampR r₁ q.1)) := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
        show (clampR R₁ p.2 - F (clampR r₁ p.1)) - (clampR R₁ q.2 - F (clampR r₁ q.1)) =
          (clampR R₁ p.2 - clampR R₁ q.2) + (F (clampR r₁ q.1) - F (clampR r₁ p.1)) by ring]
      simpa [abs_sub_comm (F (clampR r₁ p.1))] using
        abs_add_le (clampR R₁ p.2 - clampR R₁ q.2) (F (clampR r₁ q.1) - F (clampR r₁ p.1))
    have h1 : dist (clampR R₁ p.2 - F (clampR r₁ p.1)) (clampR R₁ q.2 - F (clampR r₁ q.1)) ≤
        (1 + (Kf : ℝ)) * dist p q := calc
      _ ≤ dist p.2 q.2 + (Kf : ℝ) * dist p.1 q.1 := by linarith
      _ ≤ dist p q + (Kf : ℝ) * dist p q := by
          gcongr <;> [exact le_max_right _ _; exact le_max_left _ _]
      _ = (1 + Kf : ℝ) * dist p q := by ring
    have h2 : dist (-g (clampR r₁ p.1)) (-g (clampR r₁ q.1)) ≤ (Kg : ℝ) * dist p q := by
      rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, ← Real.dist_eq]
      exact hg1.trans (mul_le_mul_of_nonneg_left
        (le_max_left (dist p.1 q.1) (dist p.2 q.2)) Kg.coe_nonneg)
    push_cast at h1 ⊢; exact max_le_max h1 h2
  refine ⟨hV, ?_⟩
  let γ := ODE.globalSolution V_cl hV (y₀, z₀)
  let Y : ℝ → ℝ := fun t ↦ (γ (s_sign * t)).1; let Z : ℝ → ℝ := fun t ↦ (γ (s_sign * t)).2
  let w_cl : ℝ → ℝ := fun t ↦ u (clampR r₁ (Y t)) ^ 2 + Z t ^ 2
  have hY_c : Continuous Y :=
    continuous_fst.comp ((ODE.continuous_globalSolution_apply V_cl hV (y₀, z₀)).comp (by fun_prop))
  have hZ_c : Continuous Z :=
    continuous_snd.comp ((ODE.continuous_globalSolution_apply V_cl hV (y₀, z₀)).comp (by fun_prop))
  have hwcl_c : Continuous w_cl := ((hu_cont.comp_continuous
    ((lipschitzWith_one_clampR r₁).continuous.comp hY_c)
    (fun t ↦ clampR_mem_Icc hr₁.le (Y t))).pow 2).add (hZ_c.pow 2)
  have hexp : (1 : ℝ) ≤ Real.exp (2 * c₂ * K_F * R₁ * T₀) := Real.one_le_exp (by positivity)
  have hδ_lt_R : δ_w ^ 2 < R₁ ^ 2 := by nlinarith [sq_nonneg δ_w]
  let B : Set ℝ := {t ∈ Icc 0 T₀ | r₁ ≤ |Y t| ∨ R₁ ^ 2 ≤ w_cl t}
  have hwcl0 : w_cl 0 = u y₀ ^ 2 + z₀ ^ 2 := by
    simp [w_cl, Y, Z, γ, ODE.globalSolution_zero,
      clampR_eq_self (abs_lt.mp hy₀ |>.imp le_of_lt le_of_lt)]
  have h0_not : (0 : ℝ) ∉ B := by
    rintro ⟨-, h0⟩; rw [hwcl0] at h0; simp only [Y, γ, mul_zero, ODE.globalSolution_zero] at h0
    rcases h0 with h0 | h0 <;> linarith
  have hB_empty : B = ∅ := by
    by_contra hne; obtain ⟨t_star, hts_mem⟩ := ne_empty_iff_nonempty.mp hne
    let t₁ := sInf B
    have ht₁_mem : t₁ ∈ B := (isClosed_Icc.inter ((isClosed_le continuous_const
      (continuous_abs.comp hY_c)).union (isClosed_le continuous_const hwcl_c))).csInf_mem
      ⟨t_star, hts_mem⟩ ⟨0, fun _ ht ↦ ht.1.1⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 (fun h ↦ h0_not (h ▸ ht₁_mem))
    have hlt_Ico : ∀ s ∈ Ico 0 t₁, |Y s| < r₁ ∧ w_cl s < R₁ ^ 2 := fun s hs ↦ by
      have hs_not : s ∉ B := fun hsB ↦ (csInf_le (s := B) ⟨0, fun _ ht ↦ ht.1.1⟩ hsB).not_gt hs.2
      exact ⟨not_le.mp fun h ↦ hs_not ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, Or.inl h⟩,
        not_le.mp fun h ↦ hs_not ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, Or.inr h⟩⟩
    have ht₁_le_Y : |Y t₁| ≤ r₁ := le_of_tendsto
      ((continuous_abs.comp hY_c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs; exact (hlt_Ico s ⟨hs.1.le, hs.2⟩).1.le)
    have ht₁_le_w : w_cl t₁ ≤ R₁ ^ 2 := le_of_tendsto
      (hwcl_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs; exact (hlt_Ico s ⟨hs.1.le, hs.2⟩).2.le)
    have hw_deriv : ∀ s ∈ Ioo 0 t₁,
        HasDerivAt w_cl (-2 * s_sign * u (Y s) * deriv u (Y s) * F (Y s)) s := fun s hs ↦ by
      have hs_box := hlt_Ico s ⟨hs.1.le, hs.2⟩
      have hYs_Icc : Y s ∈ Icc (-r₁) r₁ := abs_lt.mp hs_box.1 |>.imp le_of_lt le_of_lt
      have hZs_sq : Z s ^ 2 < R₁ ^ 2 := by
        have := sq_nonneg (u (clampR r₁ (Y s))); dsimp only [w_cl] at hs_box; linarith
      have hZs_Icc : Z s ∈ Icc (-R₁) R₁ := by
        have hlt : |Z s| < R₁ := by
          rw [← abs_of_pos hR₁]; exact sq_lt_sq.mp (by simpa [Real.norm_eq_abs] using hZs_sq)
        exact abs_lt.mp hlt |>.imp le_of_lt le_of_lt
      have hlin : HasDerivAt (fun x : ℝ ↦ s_sign * x) s_sign s := by
        simpa using (hasDerivAt_id' s).const_mul s_sign
      have hγ_d : HasDerivAt (fun x ↦ γ (s_sign * x)) (s_sign • V_cl (Y s, Z s)) s := by
        convert (ODE.hasDerivAt_globalSolution V_cl hV (y₀, z₀)
          (s_sign * s)).hasFDerivAt.comp_hasDerivAt s hlin using 1
        · rfl
        · simp [Y, Z, γ]
      have hV_eq : V_cl (Y s, Z s) = (Z s - F (Y s), -g (Y s)) := by
        simp [V_cl, clampR_eq_self hYs_Icc, clampR_eq_self hZs_Icc]
      have hY_d : HasDerivAt Y (s_sign * (Z s - F (Y s))) s := by
        convert (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hγ_d using 1
        · rfl
        · simp [hV_eq, smul_eq_mul]
      have hZ_d : HasDerivAt Z (s_sign * (-g (Y s))) s := by
        convert (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hγ_d using 1
        · rfl
        · simp [hV_eq, smul_eq_mul]
      obtain ⟨-, hode, hu_d, -, -, -, -⟩ := h_box (Y s) hYs_Icc
      have hucl_ev : (fun t ↦ u (clampR r₁ (Y t))) =ᶠ[𝓝 s] fun t ↦ u (Y t) := by
        filter_upwards [(isOpen_lt (continuous_abs.comp hY_c) continuous_const).mem_nhds hs_box.1]
          with t ht; rw [clampR_eq_self (abs_lt.mp ht |>.imp le_of_lt le_of_lt)]
      have hu_Y_d : HasDerivAt (fun t ↦ u (clampR r₁ (Y t)))
          (deriv u (Y s) * (s_sign * (Z s - F (Y s)))) s :=
        (hu_d.comp s hY_d).congr_of_eventuallyEq hucl_ev
      exact ((hu_Y_d.pow 2).fun_add (hZ_d.pow 2)).congr_deriv (by
        rw [clampR_eq_self hYs_Icc]
        calc 2 * u (Y s) ^ 1 * (deriv u (Y s) * (s_sign * (Z s - F (Y s)))) +
              2 * Z s ^ 1 * (s_sign * (-g (Y s)))
            = 2 * s_sign * u (Y s) * deriv u (Y s) * (Z s - F (Y s)) -
                2 * s_sign * Z s * (u (Y s) * deriv u (Y s)) := by rw [hode]; ring
          _ = -2 * s_sign * u (Y s) * deriv u (Y s) * F (Y s) := by ring)
    have hgron := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht₁_pos.le hwcl_c.continuousOn
      continuousOn_const intervalIntegrable_const hw_deriv (fun s hs ↦ by
        have hs_box := hlt_Ico s ⟨hs.1.le, hs.2⟩
        have hYs_Icc : Y s ∈ Icc (-r₁) r₁ := abs_lt.mp hs_box.1 |>.imp le_of_lt le_of_lt
        obtain ⟨-, -, -, hc₁_le, hc₂_le, -, hF_le⟩ := h_box (Y s) hYs_Icc
        have hu_abs_le : |u (Y s)| ≤ R₁ := abs_le.mpr (abs_le_of_sq_le_sq' (by
          have := hs_box.2; dsimp only [w_cl] at this; rw [clampR_eq_self hYs_Icc] at this
          linarith [sq_nonneg (Z s)]) hR₁.le)
        have hss : |s_sign| = 1 := by rcases hs_sign with rfl | rfl <;> simp
        refine (le_abs_self _).trans ?_
        rw [show |-2 * s_sign * u (Y s) * deriv u (Y s) * F (Y s)| =
            2 * |s_sign| * |u (Y s)| * |deriv u (Y s)| * |F (Y s)| by
          simp only [abs_mul, abs_neg, abs_two], hss, mul_one, abs_of_nonneg (hc₁.le.trans hc₁_le)]
        have hdu_pos : 0 ≤ deriv u (Y s) := hc₁.le.trans hc₁_le
        have h2b : 0 ≤ 2 * R₁ * c₂ := by positivity
        have h2 : 2 * |u (Y s)| * deriv u (Y s) * |F (Y s)| ≤
            2 * R₁ * c₂ * (K_F * u (Y s) ^ 2) :=
          mul_le_mul (by gcongr) hF_le (abs_nonneg _) h2b
        have h3 : u (Y s) ^ 2 ≤ w_cl s := by
          dsimp only [w_cl]; rw [clampR_eq_self hYs_Icc]; linarith [sq_nonneg (Z s)]
        calc 2 * |u (Y s)| * deriv u (Y s) * |F (Y s)|
            ≤ 2 * R₁ * c₂ * (K_F * u (Y s) ^ 2) := h2
          _ ≤ 2 * R₁ * c₂ * (K_F * w_cl s) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK_F) h2b
          _ = (2 * c₂ * K_F * R₁) * w_cl s := by ring)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hwcl0] at hgron
    have hexp_le : Real.exp (t₁ * (2 * c₂ * K_F * R₁)) ≤ Real.exp (2 * c₂ * K_F * R₁ * T₀) :=
      Real.exp_le_exp.mpr
        (by rw [mul_comm t₁]; exact mul_le_mul_of_nonneg_left ht₁_mem.1.2 (by positivity))
    have hw_lt : w_cl t₁ < R₁ ^ 2 := by
      calc w_cl t₁ ≤ (u y₀ ^ 2 + z₀ ^ 2) * Real.exp (t₁ * (2 * c₂ * K_F * R₁)) := hgron
        _ ≤ δ_w ^ 2 * Real.exp (2 * c₂ * K_F * R₁ * T₀) :=
            mul_le_mul hw₀_lt.le hexp_le (Real.exp_pos _).le (sq_nonneg δ_w)
        _ < R₁ ^ 2 := hδ_w
    rcases ht₁_mem.2 with hY_eq | hw_ge
    · have hYt₁_Icc : Y t₁ ∈ Icc (-r₁) r₁ := abs_le.mp ht₁_le_Y
      have hu_lb : c₁ * r₁ ≤ |u (Y t₁)| := by
        rw [← le_antisymm ht₁_le_Y hY_eq]; exact (h_box (Y t₁) hYt₁_Icc).2.2.2.2.2.1
      have hsq_gt : R₁ ^ 2 < u (Y t₁) ^ 2 := by
        simpa [sq_abs] using pow_lt_pow_left₀ (hR₁_c.trans_le hu_lb) hR₁.le two_ne_zero
      have hw_gt : R₁ ^ 2 < w_cl t₁ := by
        dsimp only [w_cl]; rw [clampR_eq_self hYt₁_Icc]; linarith [sq_nonneg (Z t₁)]
      linarith
    · linarith
  have hzero_eq : ODE.globalSolution V_cl hV (0, 0) = 0 := by
    refine (ODE.eq_globalSolution V_cl hV (γ := 0) fun t ↦ ?_).symm
    have hV0 : V_cl (0, 0) = (0, 0) := by
      simp [V_cl, clampR_eq_self ⟨by linarith, hr₁.le⟩,
        clampR_eq_self ⟨by linarith, hR₁.le⟩, hF0, hg0]
    change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ × ℝ)) (V_cl (0, 0)) t
    rw [hV0]; exact hasDerivAt_const t _
  intro t ht; have ht_not : t ∉ B := hB_empty ▸ notMem_empty t
  have hY_lt : |Y t| < r₁ := not_le.mp fun h ↦ ht_not ⟨ht, Or.inl h⟩
  have hYs_Icc : Y t ∈ Icc (-r₁) r₁ := abs_lt.mp hY_lt |>.imp le_of_lt le_of_lt
  have hw_lt : u (Y t) ^ 2 + Z t ^ 2 < R₁ ^ 2 := by
    have := not_le.mp fun h ↦ ht_not ⟨ht, Or.inr h⟩; dsimp only [w_cl] at this
    rwa [clampR_eq_self hYs_Icc] at this
  have hZ_lt : |Z t| < R₁ := by
    rw [← abs_of_pos hR₁]; exact sq_lt_sq.mp (by simpa [Real.norm_eq_abs] using
      (by linarith [sq_nonneg (u (Y t))] : Z t ^ 2 < R₁ ^ 2))
  have hw_pos : 0 < u (Y t) ^ 2 + Z t ^ 2 := by
    by_contra! hle
    have hu0 : u (Y t) = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u (Y t)), sq_nonneg (Z t)])
    have hZ0 : Z t = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u (Y t)), sq_nonneg (Z t)])
    have hY0 : Y t = 0 := by
      have := (h_box (Y t) hYs_Icc).2.2.2.2.2.1; rw [hu0, abs_zero] at this
      exact abs_eq_zero.mp (by nlinarith [abs_nonneg (Y t)])
    have hpt0 : γ (s_sign * t) = (0, 0) := Prod.ext hY0 hZ0
    have hp0_eq : (y₀, z₀) = (0, 0) := calc
      (y₀, z₀) = γ (s_sign * t + (-(s_sign * t))) := by simp [γ]
      _ = ODE.globalSolution V_cl hV (γ (s_sign * t)) (-(s_sign * t)) :=
          ODE.globalSolution_add V_cl hV (y₀, z₀) (s_sign * t) (-(s_sign * t))
      _ = (0, 0) := by rw [hpt0, hzero_eq]; rfl
    have hyz := Prod.mk.inj hp0_eq; rw [hyz.1, hyz.2, hu0_val] at hw₀_pos; linarith
  exact ⟨hY_lt, hw_pos, hw_lt, hZ_lt⟩

private lemma hw₀_lt_aux {d dw c k y v uy fy : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (hd : 0 < d)
    (hdw : 0 < dw) (hd1 : d ≤ 1) (hd2 : d ≤ dw / (2 * c + 4))
    (hd3 : d ≤ dw / (2 * (k * c ^ 2 + 2))) (hy : |y| < d) (hv : |v| < d)
    (huy : |uy| ≤ c * |y|) (hfy : |fy| ≤ k * uy ^ 2) :
    uy ^ 2 + (v + fy) ^ 2 < dw ^ 2 := by
  have h_u1 : |uy| < dw / 2 := calc |uy| ≤ c * |y| := huy
    _ ≤ c * d := mul_le_mul_of_nonneg_left hy.le hc.le
    _ ≤ c * (dw / (2 * c + 4)) := mul_le_mul_of_nonneg_left hd2 hc.le
    _ < dw / 2 := by rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have h_sq1 : uy ^ 2 ≤ (c * |y|) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg uy) huy 2; rwa [sq_abs] at h
  have h_sq2 : |y| ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy.le 2
  have h_d2 : d ^ 2 ≤ d := by rw [sq]; exact mul_le_of_le_one_right hd.le hd1
  have h_fy1 : |fy| ≤ k * c ^ 2 * d := calc |fy| ≤ k * uy ^ 2 := hfy
    _ ≤ k * (c * |y|) ^ 2 := mul_le_mul_of_nonneg_left h_sq1 hk
    _ = k * c ^ 2 * |y| ^ 2 := by ring
    _ ≤ k * c ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_left h_sq2 (by positivity)
    _ ≤ k * c ^ 2 * d := mul_le_mul_of_nonneg_left h_d2 (by positivity)
  have h_z1 : |v + fy| < dw / 2 := calc |v + fy| ≤ |v| + |fy| := abs_add_le v fy
    _ < d + k * c ^ 2 * d := by linarith [hv, h_fy1]
    _ = (k * c ^ 2 + 1) * d := by ring
    _ ≤ (k * c ^ 2 + 2) * d := by nlinarith [hd]
    _ ≤ (k * c ^ 2 + 2) * (dw / (2 * (k * c ^ 2 + 2))) :=
        mul_le_mul_of_nonneg_left hd3 (by positivity)
    _ = dw / 2 := by field_simp [(by positivity : 0 < k * c ^ 2 + 2)]
  have hu2 : uy ^ 2 < (dw / 2) ^ 2 := by
    have h := pow_lt_pow_left₀ h_u1 (abs_nonneg uy) two_ne_zero; rwa [sq_abs] at h
  have hz2 : (v + fy) ^ 2 < (dw / 2) ^ 2 := by
    have h := pow_lt_pow_left₀ h_z1 (abs_nonneg (v + fy)) two_ne_zero; rwa [sq_abs] at h
  nlinarith

private lemma periodic_half_of_trapped {f g F u Y Z : ℝ → ℝ}
    {r₁ R₁ c₁ K_F T₀ y₀ v₀ ε : ℝ} {Kg Kf : ℝ≥0}
    (hr₁_pos : 0 < r₁) (hc₁_pos : 0 < c₁) (hK_F_nn : 0 ≤ K_F) (hT₀_pos : 0 < T₀)
    (hr₁_lt_ε : r₁ < ε) (hR₁_K : K_F * R₁ ≤ 1 / 2) (hR₁_vel : R₁ + K_F * R₁ ^ 2 < ε)
    (hT₀_def : T₀ = 3 * π / c₁)
    (hf_odd_r₁ : ∀ y ∈ Icc (-r₁) r₁, f (-y) = -f y)
    (hF0 : F 0 = 0) (hu0_val : u 0 = 0)
    (hKg : LipschitzOnWith Kg g (Icc (-r₁) r₁)) (hKf : LipschitzOnWith Kf F (Icc (-r₁) r₁))
    (hdu_c : ContinuousOn (deriv u) (Icc (-r₁) r₁))
    (hF_d : ∀ y ∈ Icc (-r₁) r₁, HasDerivAt F (f y) y)
    (hu_p : ∀ y ∈ Icc (-r₁) r₁, g (-y) = -g y ∧ u (-y) = -u y ∧ u y * deriv u y = g y ∧
      HasDerivAt u (deriv u y) y ∧ c₁ ≤ deriv u y)
    (hu_bd : ∀ y ∈ Icc (-r₁) r₁, c₁ * |y| ≤ |u y| ∧ |F y| ≤ K_F * u y ^ 2)
    (hu0_nn : 0 ≤ u y₀) (hw₀_pos : 0 < u y₀ ^ 2 + (v₀ + F y₀) ^ 2)
    (hY0 : Y 0 = y₀) (hZ0 : Z 0 = v₀ + F y₀)
    (htrap : ∀ t ∈ Icc (-T₀) T₀, |Y t| < r₁ ∧ 0 < u (Y t) ^ 2 + Z t ^ 2 ∧
      u (Y t) ^ 2 + Z t ^ 2 < R₁ ^ 2 ∧ |Z t| < R₁)
    (hY_d : ∀ t ∈ Icc (-T₀) T₀, HasDerivAt Y (Z t - F (Y t)) t)
    (hZ_d : ∀ t ∈ Icc (-T₀) T₀, HasDerivAt Z (-g (Y t)) t) :
    ∃ y : ℝ → ℝ, ∃ T > 0, IsLienardSol f g y ∧ y 0 = y₀ ∧ deriv y 0 = v₀ ∧
      Function.Periodic y T ∧ (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic y T') ∧
      (∀ t, ‖(y t, deriv y t)‖ < ε ∧ |y t| < r₁) := by
  let z₀ := v₀ + F y₀
  have hmaps_Y : MapsTo Y (Icc (-T₀) T₀) (Icc (-r₁) r₁) :=
    fun t ht ↦ abs_lt.mp (htrap t ht).1 |>.imp le_of_lt le_of_lt
  have hu_c : ContinuousOn u (Icc (-r₁) r₁) :=
    fun y hy ↦ (hu_p y hy).2.2.2.1.continuousAt.continuousWithinAt
  let ζ : ℂ := ⟨u y₀, z₀⟩; let θ₀ := Complex.arg ζ
  have hζ_norm : ‖ζ‖ = √(u y₀ ^ 2 + z₀ ^ 2) := by
    rw [Complex.norm_def]; simp [Complex.normSq, ζ, sq]
  have hθ₀_Icc : θ₀ ∈ Icc (-(π / 2)) (π / 2) := by
    have hcos_nn : 0 ≤ Real.cos θ₀ := by
      have h := Complex.norm_mul_cos_arg ζ; rw [hζ_norm] at h
      exact nonneg_of_mul_nonneg_right (h.symm ▸ hu0_nn) (Real.sqrt_pos.mpr hw₀_pos)
    have hlt := Complex.neg_pi_lt_arg ζ; have hle := Complex.arg_le_pi ζ
    refine ⟨?_, ?_⟩
    · by_contra! h; have h1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩ (x := θ₀ + π)
      rw [Real.cos_add_pi] at h1; linarith
    · by_contra! h; have h1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩ (x := θ₀ - π)
      rw [Real.cos_sub_pi] at h1; linarith
  obtain ⟨θ, hθ0_val, hθ_c, hθ_anti, hθ_lin, hθ_eq⟩ := polar_cherkas_omega_le (a := -T₀) (b := T₀)
    (t₀ := 0) (θ₀ := θ₀) (by linarith) hT₀_pos.le hc₁_pos hK_F_nn hKg hdu_c hKf.continuousOn
    (fun y hy ↦ ⟨(hu_p y hy).2.2.1, (hu_p y hy).2.2.2.1, (hu_p y hy).2.2.2.2⟩)
    (fun y hy ↦ (hu_bd y hy).2) hmaps_Y hY_d hZ_d (fun t ht ↦ (htrap t ht).2.1)
    (fun t ht ↦ (mul_le_mul_of_nonneg_left (htrap t ht).2.2.2.le hK_F_nn).trans hR₁_K)
    (by rw [hY0, hZ0, ← hζ_norm]; exact (Complex.norm_mul_cos_arg ζ).symm)
    (by rw [hY0, hZ0, ← hζ_norm]; exact (Complex.norm_mul_sin_arg ζ).symm)
  have hθ_neg : π / 2 < θ (-T₀) := by
    have h := hθ_lin ⟨le_rfl, by linarith⟩ ⟨by linarith, hT₀_pos.le⟩ (by linarith)
    have hmul : c₁ / 2 * (-T₀) = -(3 * π / 2) := by
      rw [hT₀_def]; field_simp [hc₁_pos.ne']
    dsimp only at h; rw [mul_zero, add_zero, hθ0_val, hmul] at h
    linarith only [h, hθ₀_Icc.1, Real.pi_pos]
  have hθ_pos : θ T₀ < -(π / 2) := by
    have h := hθ_lin ⟨by linarith, hT₀_pos.le⟩ ⟨by linarith, le_rfl⟩ hT₀_pos.le
    have hmul : c₁ / 2 * T₀ = 3 * π / 2 := by
      rw [hT₀_def]; field_simp [hc₁_pos.ne']
    dsimp only at h; rw [mul_zero, add_zero, hθ0_val, hmul] at h
    linarith only [h, hθ₀_Icc.2, Real.pi_pos]
  obtain ⟨t_a, hta_mem, hta_eq⟩ := intermediate_value_Icc' (by linarith : -T₀ ≤ 0)
    (hθ_c.mono (Icc_subset_Icc_right hT₀_pos.le))
    (by rw [hθ0_val]; exact ⟨hθ₀_Icc.2, hθ_neg.le⟩)
  obtain ⟨t_b, htb_mem, htb_eq⟩ := intermediate_value_Icc' hT₀_pos.le
    (hθ_c.mono (Icc_subset_Icc_left (by linarith : -T₀ ≤ 0)))
    (by rw [hθ0_val]; exact ⟨hθ_pos.le, hθ₀_Icc.1⟩)
  have htab_lt : t_a < t_b := by
    by_contra! hle
    have h := hθ_anti.antitoneOn ⟨(by linarith : -T₀ ≤ 0).trans htb_mem.1, htb_mem.2⟩
      ⟨hta_mem.1, hta_mem.2.trans hT₀_pos.le⟩ hle
    linarith only [h, hta_eq, htb_eq, Real.pi_pos]
  let τ₁ := t_b - t_a; have hτ₁ : 0 < τ₁ := sub_pos.mpr htab_lt
  let y_h : ℝ → ℝ := fun s ↦ Y (t_a + s)
  let y'_h : ℝ → ℝ := fun s ↦ Z (t_a + s) - F (Y (t_a + s))
  have hmap_ab : MapsTo (fun s : ℝ ↦ t_a + s) (Icc 0 τ₁) (Icc (-T₀) T₀) := fun s hs ↦
    ⟨by linarith [hta_mem.1, hs.1], by linarith [htb_mem.2, hs.2]⟩
  have hy_h_d : ∀ s ∈ Icc 0 τ₁, HasDerivWithinAt y_h (y'_h s) (Icc 0 τ₁) s := fun s hs ↦ by
    simpa [Function.comp_def, y_h, y'_h] using ((hY_d (t_a + s) (hmap_ab hs)).comp s
      ((hasDerivAt_id' s).const_add t_a)).hasDerivWithinAt
  have hy'_h_d : ∀ s ∈ Icc 0 τ₁,
      HasDerivWithinAt y'_h (-(f (y_h s) * y'_h s + g (y_h s))) (Icc 0 τ₁) s := fun s hs ↦ by
    have ht := hmap_ab hs; have hYm := hmaps_Y ht
    have hZ_comp := (hZ_d (t_a + s) ht).comp s ((hasDerivAt_id' s).const_add t_a)
    have hF_comp := ((hF_d (Y (t_a + s)) hYm).comp (t_a + s) (hY_d (t_a + s) ht)).comp s
      ((hasDerivAt_id' s).const_add t_a)
    convert (hZ_comp.sub hF_comp).hasDerivWithinAt using 1
    · rfl
    · dsimp [y_h, y'_h]; ring
  have hY_at_zero : ∀ t ∈ Icc (-T₀) T₀, θ t = π / 2 ∨ θ t = -(π / 2) → Y t = 0 := fun t ht hth ↦ by
    have hcos0 : Real.cos (θ t) = 0 := by rcases hth with h | h <;> simp [h]
    have hu0 : u (Y t) = 0 := by rw [(hθ_eq t ht).1, hcos0, mul_zero]
    have h1 := (hu_bd (Y t) (hmaps_Y ht)).1
    rw [hu0, abs_zero] at h1
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 hc₁_pos) (abs_nonneg (Y t)))
  have hya : y_h 0 = 0 := by
    change Y (t_a + 0) = 0; rw [add_zero]
    exact hY_at_zero t_a ⟨hta_mem.1, hta_mem.2.trans hT₀_pos.le⟩ (Or.inl hta_eq)
  have hyb : y_h τ₁ = 0 := by
    change Y (t_a + (t_b - t_a)) = 0; rw [add_sub_cancel]
    exact hY_at_zero t_b ⟨(by linarith : -T₀ ≤ 0).trans htb_mem.1, htb_mem.2⟩ (Or.inr htb_eq)
  have hy'a : 0 < y'_h 0 := by
    have hmem : t_a ∈ Icc (-T₀) T₀ := ⟨hta_mem.1, hta_mem.2.trans hT₀_pos.le⟩
    have hZ_eq := (hθ_eq t_a hmem).2; rw [hta_eq, Real.sin_pi_div_two, mul_one] at hZ_eq
    have hya' : Y (t_a + 0) = 0 := hya
    dsimp [y'_h]; rw [hya', hF0, sub_zero, add_zero, hZ_eq]
    exact Real.sqrt_pos.mpr (htrap t_a hmem).2.1
  have hy'b : y'_h τ₁ < 0 := by
    have hmem : t_b ∈ Icc (-T₀) T₀ := ⟨(by linarith : -T₀ ≤ 0).trans htb_mem.1, htb_mem.2⟩
    have hZ_eq := (hθ_eq t_b hmem).2
    rw [htb_eq, Real.sin_neg, Real.sin_pi_div_two, mul_neg_one] at hZ_eq
    have hyb' : Y (t_a + τ₁) = 0 := hyb
    dsimp [y'_h]; rw [hyb', hF0, sub_zero, show t_a + τ₁ = t_b by dsimp [τ₁]; ring, hZ_eq]
    exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (htrap t_b hmem).2.1)
  have hy_pos : ∀ s ∈ Ioo 0 τ₁, 0 < y_h s := fun s hs ↦ by
    have hmem : t_a + s ∈ Icc (-T₀) T₀ := hmap_ab (Ioo_subset_Icc_self hs)
    have h1 := hθ_anti ⟨hta_mem.1, hta_mem.2.trans hT₀_pos.le⟩ hmem (by linarith [hs.1])
    have h2 := hθ_anti hmem ⟨(by linarith : -T₀ ≤ 0).trans htb_mem.1, htb_mem.2⟩
      (by linarith [hs.2])
    rw [hta_eq] at h1; rw [htb_eq] at h2
    have hu_pos : 0 < u (y_h s) := by
      dsimp only [y_h]; rw [(hθ_eq (t_a + s) hmem).1]
      exact mul_pos (Real.sqrt_pos.mpr (htrap (t_a + s) hmem).2.1)
        (Real.cos_pos_of_mem_Ioo ⟨h2, h1⟩)
    by_contra! hle
    have hy_le : u (y_h s) ≤ 0 := by
      have hml := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-r₁) r₁) hu_c
        (fun z hz ↦ (hu_p z (interior_subset hz)).2.2.2.1.hasDerivWithinAt)
        fun z hz ↦ hc₁_pos.le.trans (hu_p z (interior_subset hz)).2.2.2.2
      have h := hml (hmaps_Y hmem) ⟨by linarith, hr₁_pos.le⟩ hle
      rwa [hu0_val] at h
    linarith
  obtain ⟨Y_per, hYp_sol, hYp_per, hYp_min, hYp_eq, hYp_d, hYp_bnd⟩ :=
    exists_isLienardSol_periodic_of_halfCycle hτ₁ hy_h_d hy'_h_d hya hyb hy'a hy'b hy_pos
      (fun s hs ↦ hf_odd_r₁ _ (hmaps_Y (hmap_ab hs)))
      (fun s hs ↦ (hu_p _ (hmaps_Y (hmap_ab hs))).1)
  let s₀ := -t_a
  have hs₀_mem : s₀ ∈ Icc 0 τ₁ :=
    ⟨by linarith [hta_mem.2], by dsimp [s₀, τ₁]; linarith [htb_mem.1]⟩
  let y_sol : ℝ → ℝ := fun t ↦ Y_per (t + s₀)
  refine ⟨y_sol, 2 * τ₁, mul_pos two_pos hτ₁, hYp_sol.comp_add_const s₀, ?_, ?_, ?_, ?_, ?_⟩
  · change Y_per (0 + s₀) = y₀; rw [zero_add, hYp_eq hs₀_mem]
    change Y (t_a + (-t_a)) = y₀; rw [add_neg_cancel, hY0]
  · have hd : HasDerivAt y_sol (deriv Y_per (0 + s₀)) 0 :=
      ((hYp_sol.hasDerivAt_deriv (0 + s₀)).comp (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).add_const s₀)).congr_deriv (mul_one _)
    rw [zero_add] at hd; rw [hd.deriv, hYp_d s₀ hs₀_mem]
    change Z (t_a + (-t_a)) - F (Y (t_a + (-t_a))) = v₀
    rw [add_neg_cancel, hY0, hZ0]; ring
  · intro t; dsimp [y_sol]; rw [add_right_comm]; exact hYp_per (t + s₀)
  · intro T' hT' hper'; apply hYp_min T' hT'; intro t
    have h1 := hper' (t - s₀); dsimp only [y_sol] at h1
    rwa [sub_add_cancel, show t - s₀ + T' + s₀ = t + T' by ring] at h1
  · intro t
    have hd : deriv y_sol t = deriv Y_per (t + s₀) :=
      (((hYp_sol.hasDerivAt_deriv (t + s₀)).comp t
        ((hasDerivAt_id' t).add_const s₀)).congr_deriv (mul_one _)).deriv
    obtain ⟨s, hs_mem, hs_y, hs_d⟩ := hYp_bnd (t + s₀)
    have hts := htrap (t_a + s) (hmap_ab hs_mem)
    have hy_t_eq : |y_sol t| < r₁ := by
      change |Y_per (t + s₀)| < r₁; rw [hs_y]; exact hts.1
    refine ⟨?_, hy_t_eq⟩
    rw [Prod.norm_def, max_lt_iff]; refine ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs]; exact hy_t_eq.trans hr₁_lt_ε
    · rw [Real.norm_eq_abs, hd, hs_d]
      have hF_bd : |F (Y (t_a + s))| ≤ K_F * R₁ ^ 2 :=
        (hu_bd _ (hmaps_Y (hmap_ab hs_mem))).2.trans (mul_le_mul_of_nonneg_left
          (by linarith [hts.2.2.1, sq_nonneg (Z (t_a + s))]) hK_F_nn)
      exact ((abs_sub _ _).trans (add_le_add hts.2.2.2.le hF_bd)).trans_lt hR₁_vel

private lemma isPhaseCenter_half_of_eventually_odd {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y)
    (hf_odd : ∀ᶠ y in 𝓝 0, f (-y) = -f y) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hg'0 : 0 < deriv g 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₁ > 0, (∀ y ∈ Icc (-r₁) r₁, f (-y) = -f y ∧ g (-y) = -g y ∧
        cherkasCoord g (-y) = -cherkasCoord g y) ∧
      ∃ δ > 0, ∀ y₀ v₀ : ℝ, (y₀, v₀) ≠ (0, 0) → ‖(y₀, v₀)‖ < δ → 0 ≤ cherkasCoord g y₀ →
        ∃ y : ℝ → ℝ, ∃ T > 0, IsLienardSol f g y ∧ y 0 = y₀ ∧ deriv y 0 = v₀ ∧
          Function.Periodic y T ∧ (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic y T') ∧
          (∀ t, ‖(y t, deriv y t)‖ < ε ∧ |y t| < r₁) := by
  let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f s; let u := cherkasCoord g
  obtain ⟨r_f, hr_f, hball_f⟩ := Metric.eventually_nhds_iff_ball.1 hf_odd
  obtain ⟨_, r₁, _, _, c₁, c₂, K_F, Kf, Kg, _, hr₁_pos, hr₁_le, _, _, hc₁_pos, hc₁₂, hK_F_nn,
    _, _, hdu_c, hKf, hKg, _, hF_d, hu_p, hu_bd, _⟩ :=
    exists_cherkas_box hf hg hg_odd hf0 hg0 hg'0 (lt_min (half_pos hε) (half_pos hr_f))
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁₂
  have hf_odd_r₁ : ∀ y ∈ Icc (-r₁) r₁, f (-y) = -f y := fun y hy ↦ hball_f y <| by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    have := hr₁_le.trans (min_le_right _ _); exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hr₁_lt_ε : r₁ < ε := hr₁_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  let R₁ := min (min (ε / 2) (c₁ * r₁ / 2)) (min (1 / (2 * K_F + 2))
    (ε / (2 * (1 + K_F * (ε + 1)))))
  have hR₁_pos : 0 < R₁ := by positivity
  have hR₁_c : R₁ < c₁ * r₁ := (min_le_left _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self (by positivity)))
  have hR₁_K : K_F * R₁ ≤ 1 / 2 := by
    have hle : R₁ ≤ 1 / (2 * K_F + 2) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at hle; linarith
  have hR₁_vel : R₁ + K_F * R₁ ^ 2 < ε := by
    have h1 : R₁ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h3 : R₁ + K_F * R₁ ^ 2 ≤ R₁ * (1 + 1 / 2) := by nlinarith [hR₁_K]
    nlinarith [h1, hR₁_pos]
  let T₀ : ℝ := 3 * π / c₁; have hT₀_pos : 0 < T₀ := by positivity
  let E_exp := Real.exp (2 * c₂ * K_F * R₁ * T₀)
  let δ_w := R₁ / (2 * √E_exp); have hδ_w_pos : 0 < δ_w := by positivity
  have hδ_w_bound : δ_w ^ 2 * E_exp < R₁ ^ 2 := by
    have hE_pos : 0 < E_exp := Real.exp_pos _
    have hsq : δ_w ^ 2 * E_exp = R₁ ^ 2 / 4 := by
      dsimp only [δ_w]; rw [div_pow, mul_pow, Real.sq_sqrt hE_pos.le]
      field_simp [hE_pos.ne']; ring
    linarith [sq_pos_of_pos hR₁_pos]
  let δ := min 1 (min (r₁ / 2) (min (δ_w / (2 * c₂ + 4)) (δ_w / (2 * (K_F * c₂ ^ 2 + 2)))))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨r₁, hr₁_pos, fun y hy ↦ ⟨hf_odd_r₁ y hy, (hu_p y hy).1, (hu_p y hy).2.1⟩,
    δ, hδ_pos, fun y₀ v₀ hne hnorm hu0_nn ↦ ?_⟩
  have hy₀_lt_δ : |y₀| < δ := (le_max_left _ _).trans_lt hnorm
  have hv₀_lt_δ : |v₀| < δ := (le_max_right _ _).trans_lt hnorm
  have hδ_r₁ : δ ≤ r₁ / 2 := (min_le_right 1 _).trans (min_le_left _ _)
  have hy₀_abs : |y₀| < r₁ := by linarith [hy₀_lt_δ, hδ_r₁, hr₁_pos]
  have hy₀_mem : y₀ ∈ Icc (-r₁) r₁ := abs_lt.mp hy₀_abs |>.imp le_of_lt le_of_lt
  let z₀ := v₀ + F y₀
  have hu_y₀_abs : |u y₀| ≤ c₂ * |y₀| := (hu_bd y₀ hy₀_mem).2.1
  have hFy₀_abs : |F y₀| ≤ K_F * u y₀ ^ 2 := (hu_bd y₀ hy₀_mem).2.2
  have hw₀_pos : 0 < u y₀ ^ 2 + z₀ ^ 2 := by
    by_contra! hle
    have hu_zero : u y₀ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u y₀), sq_nonneg z₀])
    have hz_zero : z₀ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u y₀), sq_nonneg z₀])
    have hy_zero : y₀ = 0 := by
      have h1 := (hu_bd y₀ hy₀_mem).1; change c₁ * |y₀| ≤ |u y₀| at h1
      rw [hu_zero, abs_zero] at h1
      exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 hc₁_pos) (abs_nonneg y₀))
    have hv_zero : v₀ = 0 := by simpa [z₀, F, hy_zero] using hz_zero
    exact hne (Prod.ext hy_zero hv_zero)
  have hw₀_lt : u y₀ ^ 2 + z₀ ^ 2 < δ_w ^ 2 :=
    hw₀_lt_aux hc₂_pos hK_F_nn hδ_pos hδ_w_pos (min_le_left _ _)
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      hy₀_lt_δ hv₀_lt_δ hu_y₀_abs hFy₀_abs
  have hF0 : F 0 = 0 := by simp [F]
  have hu0_val : u 0 = 0 := cherkasCoord_zero g
  have hbox_sub : ∀ y ∈ Icc (-r₁) r₁, HasDerivAt F (f y) y ∧ u y * deriv u y = g y ∧
      HasDerivAt u (deriv u y) y ∧ c₁ ≤ deriv u y ∧ deriv u y ≤ c₂ ∧
      c₁ * |y| ≤ |u y| ∧ |F y| ≤ K_F * u y ^ 2 := fun y hy ↦
    ⟨hF_d y hy, (hu_p y hy).2.2.1, (hu_p y hy).2.2.2.1, (hu_p y hy).2.2.2.2.1,
      (hu_p y hy).2.2.2.2.2.1, (hu_bd y hy).1, (hu_bd y hy).2.2⟩
  have hu_c : ContinuousOn u (Icc (-r₁) r₁) :=
    fun y hy ↦ (hu_p y hy).2.2.2.1.continuousAt.continuousWithinAt
  obtain ⟨hV, hpos_t⟩ := clamped_traj_trapped (F := F) (u := u) hr₁_pos hR₁_pos hc₁_pos hc₁₂
    hK_F_nn hR₁_c hT₀_pos.le (Or.inl rfl) hu_c hbox_sub hF0 hg0 hu0_val hKf hKg
    hδ_w_bound hy₀_abs hw₀_pos hw₀_lt
  obtain ⟨hV', hneg_t⟩ := clamped_traj_trapped (F := F) (u := u) hr₁_pos hR₁_pos hc₁_pos hc₁₂
    hK_F_nn hR₁_c hT₀_pos.le (Or.inr rfl) hu_c hbox_sub hF0 hg0 hu0_val hKf hKg
    hδ_w_bound hy₀_abs hw₀_pos hw₀_lt
  let V_cl : ℝ × ℝ → ℝ × ℝ := fun p ↦ (clampR R₁ p.2 - F (clampR r₁ p.1), -g (clampR r₁ p.1))
  let γ := ODE.globalSolution V_cl hV (y₀, z₀)
  let Y : ℝ → ℝ := fun t ↦ (γ t).1; let Z : ℝ → ℝ := fun t ↦ (γ t).2
  have htrap : ∀ t ∈ Icc (-T₀) T₀,
      |Y t| < r₁ ∧ 0 < u (Y t) ^ 2 + Z t ^ 2 ∧ u (Y t) ^ 2 + Z t ^ 2 < R₁ ^ 2 ∧ |Z t| < R₁ := by
    intro t ht; rcases le_total 0 t with ht0 | ht0
    · simpa [Y, Z, γ] using hpos_t t ⟨ht0, ht.2⟩
    · have h := hneg_t (-t) ⟨by linarith, by linarith [ht.1]⟩
      rw [ODE.globalSolution_congr V_cl hV' hV (y₀, z₀)] at h; simpa [Y, Z, γ, neg_one_mul] using h
  have hY_d : ∀ t ∈ Icc (-T₀) T₀, HasDerivAt Y (Z t - F (Y t)) t := fun t ht ↦ by
    have htr := htrap t ht
    have hV_eq : V_cl (Y t, Z t) = (Z t - F (Y t), -g (Y t)) := by
      simp [V_cl, clampR_eq_self (abs_lt.mp htr.1 |>.imp le_of_lt le_of_lt),
        clampR_eq_self (abs_lt.mp htr.2.2.2 |>.imp le_of_lt le_of_lt)]
    convert (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (ODE.hasDerivAt_globalSolution V_cl hV (y₀, z₀) t) using 1
    · rfl
    · simp [Y, Z, γ, hV_eq]
  have hZ_d : ∀ t ∈ Icc (-T₀) T₀, HasDerivAt Z (-g (Y t)) t := fun t ht ↦ by
    have htr := htrap t ht
    have hV_eq : V_cl (Y t, Z t) = (Z t - F (Y t), -g (Y t)) := by
      simp [V_cl, clampR_eq_self (abs_lt.mp htr.1 |>.imp le_of_lt le_of_lt),
        clampR_eq_self (abs_lt.mp htr.2.2.2 |>.imp le_of_lt le_of_lt)]
    convert (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (ODE.hasDerivAt_globalSolution V_cl hV (y₀, z₀) t) using 1
    · rfl
    · simp [Y, Z, γ, hV_eq]
  exact periodic_half_of_trapped hr₁_pos hc₁_pos hK_F_nn hT₀_pos hr₁_lt_ε hR₁_K hR₁_vel rfl
    hf_odd_r₁ hF0 hu0_val hKg hKf hdu_c hF_d
    (fun y hy ↦ ⟨(hu_p y hy).1, (hu_p y hy).2.1, (hu_p y hy).2.2.1,
      (hu_p y hy).2.2.2.1, (hu_p y hy).2.2.2.2.1⟩)
    (fun y hy ↦ ⟨(hu_bd y hy).1, (hu_bd y hy).2.2⟩)
    hu0_nn hw₀_pos (by simp [Y, γ]) (by simp [Z, γ, z₀]) htrap hY_d hZ_d

/-- **Sufficiency half of Cherkas's center criterion**: if `f` and `g` are analytic at `0`,
both odd near `0`, with `f 0 = 0`, `g 0 = 0`, and `0 < deriv g 0`, then `(0, 0)` is a local
phase center. -/
theorem isPhaseCenter_of_eventually_odd {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y)
    (hf_odd : ∀ᶠ y in 𝓝 0, f (-y) = -f y) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hg'0 : 0 < deriv g 0) : IsPhaseCenter f g := by
  intro ε hε
  obtain ⟨r₁, hr₁, h_odd_r₁, δ, hδ, h_half⟩ :=
    isPhaseCenter_half_of_eventually_odd hf hg hg_odd hf_odd hf0 hg0 hg'0 hε
  refine ⟨min δ r₁, lt_min hδ hr₁, fun y₀ v₀ hne hnorm ↦ ?_⟩
  have hnorm_δ : ‖(y₀, v₀)‖ < δ := lt_of_lt_of_le hnorm (min_le_left _ _)
  have hy₀_r₁ : y₀ ∈ Icc (-r₁) r₁ := abs_lt.mp
    ((le_max_left _ _).trans_lt (lt_of_lt_of_le hnorm (min_le_right _ _))) |>.imp le_of_lt le_of_lt
  by_cases hu : 0 ≤ cherkasCoord g y₀
  · obtain ⟨y, T, hT, hsol, hy0, hv0, hper, hmin, hbnd⟩ := h_half y₀ v₀ hne hnorm_δ hu
    exact ⟨y, T, hT, hsol, hy0, hv0, hper, hmin, fun t ↦ (hbnd t).1⟩
  · have hneg_ne : (-y₀, v₀) ≠ (0, 0) := fun h ↦
      hne (by simp only [Prod.mk.injEq, neg_eq_zero] at h; exact Prod.ext h.1 h.2)
    have hneg_norm : ‖(-y₀, v₀)‖ < δ := by simpa [Prod.norm_def] using hnorm_δ
    have hneg_u : 0 ≤ cherkasCoord g (-y₀) := by rw [(h_odd_r₁ y₀ hy₀_r₁).2.2]; linarith
    obtain ⟨y_aux, T, hT, hsol, hy0, hv0, hper, hmin, hbnd⟩ :=
      h_half (-y₀) v₀ hneg_ne hneg_norm hneg_u
    have h_in_r₁ : ∀ t, y_aux t ∈ Icc (-r₁) r₁ :=
      fun t ↦ abs_lt.mp (hbnd t).2 |>.imp le_of_lt le_of_lt
    refine ⟨fun t ↦ -y_aux (-t), T, hT, hsol.neg_comp_neg_of_odd
      (fun t ↦ (h_odd_r₁ _ (h_in_r₁ t)).1) (fun t ↦ (h_odd_r₁ _ (h_in_r₁ t)).2.1),
      by simp [hy0], ?_, ?_, ?_, ?_⟩
    · have hd : HasDerivAt (fun s : ℝ ↦ -y_aux (-s)) (deriv y_aux 0) 0 := by
        have hcomp : HasDerivAt (fun s : ℝ ↦ y_aux (-s)) (-deriv y_aux 0) 0 := by
          simpa [Function.comp_def] using
            (hsol.hasDerivAt_deriv (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        exact hcomp.neg.congr_deriv (by ring)
      rw [hd.deriv, hv0]
    · intro t; dsimp; rw [show -(t + T) = -t - T by ring]
      have h1 := hper (-t - T); rw [sub_add_cancel] at h1; exact congrArg Neg.neg h1.symm
    · intro T' hT' hper'; apply hmin T' hT'; intro t
      have h1 := neg_inj.mp (hper' (-t - T'))
      rw [show -(-t - T' + T') = t by ring, show -(-t - T') = t + T' by ring] at h1
      exact h1.symm
    · intro t
      have hd : deriv (fun s ↦ -y_aux (-s)) t = deriv y_aux (-t) := by
        have hcomp : HasDerivAt (fun s : ℝ ↦ y_aux (-s)) (-deriv y_aux (-t)) t := by
          simpa [Function.comp_def] using
            (hsol.hasDerivAt_deriv (-t)).comp t (hasDerivAt_neg t)
        exact (hcomp.neg.congr_deriv (by ring)).deriv
      rw [hd]; simpa [Prod.norm_def] using (hbnd (-t)).1


end Sufficiency

end ODE
