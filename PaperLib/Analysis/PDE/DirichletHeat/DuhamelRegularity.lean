/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DirichletHeat.HeatSemigroup
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Duhamel Regularity for the 1D Dirichlet Heat Semigroup

Continuity, time-differentiability (`HasDerivAt` and `HasDerivWithinAt` on compact intervals
`[0, T]`), and strong $H^2((0, 1))$ Duhamel mild-to-strong regularity for
$$J(t) = \int_0^t \mathrm{e}^{s \Delta_D} H(t - s)\,\mathrm{d}s$$
whenever $H \in C^1([0, T]; L^2((0, 1)))$ and $u_0 \in H^2((0, 1)) \cap H^1_0((0, 1))$.

## Main declarations

* `DirichletHeat.continuous_duhamelHeatIntegral`,
  `DirichletHeat.hasDerivAt_duhamelHeatIntegral`,
  `DirichletHeat.hasDerivWithinAt_duhamelHeatIntegral_Icc`,
  `DirichletHeat.exists_duhamel_heat_sol_Icc`.

## References

* Luke Bhan, Yuanyuan Shi, Iasson Karafyllis, Miroslav Krstic, James B. Rawlings,
  *Moving-Horizon Estimators for Hyperbolic and Parabolic PDEs in 1-D*, arXiv:2401.02516 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace DirichletHeat

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral TauCeti
open TauCeti.PDE (unitIntervalSineHilbertBasis)
open scoped ContDiff ENNReal InnerProductSpace Interval Real

private lemma summable_lp_sq (f : lp (fun _ : ℕ ↦ ℝ) 2) : Summable fun k : ℕ ↦ (f k) ^ 2 := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] using
    (memℓp_gen_iff (by norm_num)).1 f.memℓp

private lemma exists_c1_extension_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {H H' : ℝ → E}
    (hH : ∀ t ∈ Icc 0 T, HasDerivWithinAt H (H' t) (Icc 0 T) t)
    (hH' : ContinuousOn H' (Icc 0 T)) :
    ∃ Hext H'ext : ℝ → E, EqOn Hext H (Icc 0 T) ∧ EqOn H'ext H' (Icc 0 T) ∧
      Continuous H'ext ∧ ∀ t : ℝ, HasDerivAt Hext (H'ext t) t := by
  classical
  let Hext : ℝ → E := fun r ↦
    if r < 0 then H 0 + r • H' 0 else if T < r then H T + (r - T) • H' T else H r
  let H'ext : ℝ → E := fun r ↦ H' (projIcc 0 T hT.le r)
  have heqIcc : EqOn Hext H (Icc 0 T) := fun r hr ↦ by
    dsimp only [Hext]; rw [ite_eq_right (not_lt.2 hr.1), ite_eq_right (not_lt.2 hr.2)]
  have heq'Icc : EqOn H'ext H' (Icc 0 T) := fun r hr ↦ by
    dsimp only [H'ext]; rw [projIcc_of_mem hT.le hr]
  have hc' : Continuous H'ext :=
    hH'.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun _ ↦ (projIcc 0 T hT.le _).property
  refine ⟨Hext, H'ext, heqIcc, heq'Icc, hc', fun r ↦ ?_⟩
  rcases lt_trichotomy r 0 with hr0 | rfl | hr0
  · have hH'r : H'ext r = H' 0 := by
      dsimp only [H'ext]; rw [projIcc_of_le_left hT.le hr0.le]
    rw [hH'r]
    have hleft : HasDerivAt (fun s : ℝ ↦ H 0 + s • H' 0) (H' 0) r := by
      simpa using ((hasDerivAt_id r).smul_const (H' 0)).const_add (H 0)
    refine hleft.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr0] with s hs
    dsimp only [Hext]; rw [ite_eq_left (show s < 0 from hs)]
  · have hT0 : ¬ T < 0 := not_lt_of_gt hT
    have hL : HasDerivWithinAt Hext (H' 0) (Iic 0) 0 := by
      have h0 : HasDerivWithinAt (fun s : ℝ ↦ H 0 + s • H' 0) (H' 0) (Iic 0) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (H' 0)).const_add
          (H 0)).hasDerivWithinAt
      refine h0.congr (fun s hs ↦ ?_) ?_
      · rcases lt_or_eq_of_le (show s ≤ 0 from hs) with hs0 | rfl
        · dsimp only [Hext]; rw [ite_eq_left hs0]
        · dsimp only [Hext]; rw [ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_right hT0]; simp
      · dsimp only [Hext]; rw [ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_right hT0]; simp
    have hR : HasDerivWithinAt Hext (H' 0) (Ici 0) 0 := by
      have h1 := (hH 0 (left_mem_Icc.2 hT.le)).congr (fun s hs ↦ heqIcc hs)
        (heqIcc (left_mem_Icc.2 hT.le))
      have hnh : Icc 0 T ∈ 𝓝[Ici 0] 0 := Icc_mem_nhdsGE hT
      exact (hasDerivWithinAt_iff_tendsto.2 ((hasDerivWithinAt_iff_tendsto.1 h1).mono_left
        (nhdsWithin_le_of_mem hnh)))
    have hH'0 : H'ext 0 = H' 0 := by simp [H'ext]
    rw [hH'0]
    simpa [Iic_union_Ici] using hL.union hR
  · rcases lt_trichotomy r T with hrT | hrTeq | hrT
    · have hIoo : Ioo 0 T ∈ 𝓝 r := Ioo_mem_nhds hr0 hrT
      have h1 : HasDerivAt H (H' r) r :=
        ((hH r ⟨hr0.le, hrT.le⟩).mono Ioo_subset_Icc_self).hasDerivAt hIoo
      rw [show H'ext r = H' r from heq'Icc ⟨hr0.le, hrT.le⟩]
      exact h1.congr_of_eventuallyEq
        (Eventually.mono hIoo fun s hs ↦ heqIcc (Ioo_subset_Icc_self hs))
    · subst r
      have hT0 : ¬ T < 0 := not_lt_of_gt hT
      have hL : HasDerivWithinAt Hext (H' T) (Iic T) T := by
        have h1 := (hH T (right_mem_Icc.2 hT.le)).congr (fun s hs ↦ heqIcc hs)
          (heqIcc (right_mem_Icc.2 hT.le))
        have hnh : Icc 0 T ∈ 𝓝[Iic T] T := Icc_mem_nhdsLE hT
        exact (hasDerivWithinAt_iff_tendsto.2 ((hasDerivWithinAt_iff_tendsto.1 h1).mono_left
          (nhdsWithin_le_of_mem hnh)))
      have hR : HasDerivWithinAt Hext (H' T) (Ici T) T := by
        have h0 : HasDerivWithinAt (fun s : ℝ ↦ H T + (s - T) • H' T) (H' T) (Ici T) T := by
          simpa using (((hasDerivAt_id T).sub_const T).smul_const (H' T)).const_add
            (H T) |>.hasDerivWithinAt
        refine h0.congr (fun s hs ↦ ?_) ?_
        · rcases lt_or_eq_of_le (show T ≤ s from hs) with hTs | hTs_eq
          · have hs0 : ¬ s < 0 := not_lt.2 (hT.le.trans hTs.le)
            dsimp only [Hext]; rw [ite_eq_right hs0, ite_eq_left hTs]
          · subst s
            dsimp only [Hext]; rw [ite_eq_right hT0, ite_eq_right (lt_irrefl T)]; simp
        · dsimp only [Hext]; rw [ite_eq_right hT0, ite_eq_right (lt_irrefl T)]; simp
      rw [show H'ext T = H' T from heq'Icc (right_mem_Icc.2 hT.le)]
      simpa [Iic_union_Ici] using hL.union hR
    · have hright : HasDerivAt (fun s : ℝ ↦ H T + (s - T) • H' T) (H' T) r := by
        simpa using (((hasDerivAt_id r).sub_const T).smul_const (H' T)).const_add (H T)
      have hH'r : H'ext r = H' T := by
        dsimp only [H'ext]; rw [projIcc_of_right_le hT.le hrT.le]
      rw [hH'r]
      refine hright.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hrT] with s hs
      have hs0 : ¬ s < 0 := not_lt.2 (hT.le.trans hs.le)
      dsimp only [Hext]; rw [ite_eq_right hs0, ite_eq_left (show T < s from hs)]

/-- Continuity in $t \in \mathbb{R}$ of the Duhamel convolution
$t \mapsto \int_0^t \mathrm{e}^{s\Delta_D} H(t - s)\,\mathrm{d}s$ for continuous
$H \colon \mathbb{R} \to L^2((0, 1))$. -/
theorem continuous_duhamelHeatIntegral {H : ℝ → L2₀} (hH : Continuous H) :
    Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H (t - s)) := by
  have hint_eq : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H (t - s))) =
      ∫ τ in (0 : ℝ)..t, unitIntervalHeatSemigroup (t - τ) (H τ) := fun t ↦ by
    have heq : (fun s ↦ unitIntervalHeatSemigroup s (H (t - s))) =
        fun s ↦ unitIntervalHeatSemigroup (t - (t - s)) (H (t - s)) :=
      funext fun s ↦ by rw [sub_sub_cancel]
    rw [heq, intervalIntegral.integral_comp_sub_left
      (fun τ ↦ unitIntervalHeatSemigroup (t - τ) (H τ)) t, sub_zero, sub_self]
  simp_rw [hint_eq]
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : Set ℝ := Icc (-(|t₀| + 1)) (|t₀| + 1)
  have hcK : IsCompact (K ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  let F : ℝ × ℝ → L2₀ := fun p ↦ unitIntervalHeatSemigroup (p.1 - p.2) (H p.2)
  have hFc : Continuous F :=
    continuous_unitIntervalHeatSemigroup_uncurry.comp
      ((continuous_fst.sub continuous_snd).prodMk (hH.comp continuous_snd))
  have hUnif := hcK.uniformContinuousOn_of_continuous hFc.continuousOn
  obtain ⟨M, hM⟩ := hcK.exists_bound_of_continuousOn hFc.continuousOn
  let M' : ℝ := max M 1
  have hM' : 0 < M' := by positivity
  let ε₁ : ℝ := ε / (2 * (|t₀| + 2))
  obtain ⟨δ₁, hδ₁, hUc⟩ := Metric.uniformContinuousOn_iff.1 hUnif ε₁ (by positivity)
  refine ⟨min (min 1 δ₁) (ε / (2 * M')), by positivity, fun t hdt ↦ ?_⟩
  rw [Real.dist_eq] at hdt
  have hdt1 : |t - t₀| < 1 := hdt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdtδ : |t - t₀| < δ₁ := hdt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdtM : |t - t₀| < ε / (2 * M') := hdt.trans_le (min_le_right _ _)
  have htK : t ∈ K := ⟨by linarith [abs_le.1 hdt1.le, neg_abs_le t₀],
    by linarith [le_abs_self t₀, abs_le.1 hdt1.le]⟩
  have ht₀K : t₀ ∈ K := ⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩
  have hsplit : (∫ τ in (0 : ℝ)..t, F (t, τ)) - (∫ τ in (0 : ℝ)..t₀, F (t₀, τ)) =
      (∫ τ in (0 : ℝ)..t₀, (F (t, τ) - F (t₀, τ))) + ∫ τ in t₀..t, F (t, τ) := by
    have h1 : IntervalIntegrable (fun τ ↦ F (t, τ)) volume 0 t₀ :=
      (hFc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t₀
    have h2 : IntervalIntegrable (fun τ ↦ F (t, τ)) volume t₀ t :=
      (hFc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t₀ t
    have h3 : IntervalIntegrable (fun τ ↦ F (t₀, τ)) volume 0 t₀ :=
      (hFc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t₀
    have had := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [← had, intervalIntegral.integral_sub h1 h3]
    abel
  rw [dist_eq_norm, hsplit]
  have hN1 : ‖∫ τ in (0 : ℝ)..t₀, (F (t, τ) - F (t₀, τ))‖ ≤ ε₁ * |t₀ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    have hτK : τ ∈ K := by
      have h1 : τ ∈ uIcc 0 t₀ := Ioc_subset_Icc_self hτ
      rcases le_total 0 t₀ with h0 | h0
      · rw [uIcc_of_le h0] at h1
        exact ⟨by linarith [h1.1, abs_nonneg t₀], by linarith [h1.2, le_abs_self t₀]⟩
      · rw [uIcc_of_ge h0] at h1
        exact ⟨by linarith [h1.1, neg_abs_le t₀], by linarith [h1.2, abs_nonneg t₀]⟩
    have hdist : dist (t, τ) (t₀, τ) < δ₁ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hdtδ
    simpa only [dist_eq_norm] using (hUc (t, τ) ⟨htK, hτK⟩ (t₀, τ) ⟨ht₀K, hτK⟩ hdist).le
  have hN2 : ‖∫ τ in t₀..t, F (t, τ)‖ ≤ M' * |t - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    have hτK : τ ∈ K := by
      have h1 : τ ∈ uIcc t₀ t := Ioc_subset_Icc_self hτ
      rcases le_total t₀ t with hle | hle
      · rw [uIcc_of_le hle] at h1; exact ⟨(ht₀K.1).trans h1.1, h1.2.trans htK.2⟩
      · rw [uIcc_of_ge hle] at h1; exact ⟨(htK.1).trans h1.1, h1.2.trans ht₀K.2⟩
    exact (hM (t, τ) ⟨htK, hτK⟩).trans (le_max_left M 1)
  have hB1 : ε₁ * |t₀ - 0| < ε / 2 := by
    rw [sub_zero]
    calc ε₁ * |t₀| ≤ ε₁ * (|t₀| + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < ε₁ * (|t₀| + 2) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε / 2 := by dsimp only [ε₁]; field_simp
  have hB2 : M' * |t - t₀| < ε / 2 := by
    calc M' * |t - t₀| < M' * (ε / (2 * M')) := mul_lt_mul_of_pos_left hdtM hM'
      _ = ε / 2 := by field_simp
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Time derivative of the Duhamel convolution
$t \mapsto \int_0^t \mathrm{e}^{s\Delta_D} H(t - s)\,\mathrm{d}s$ when $H \in C^1(\mathbb{R};
L^2((0, 1)))$. -/
theorem hasDerivAt_duhamelHeatIntegral {H H' : ℝ → L2₀}
    (hH : ∀ t : ℝ, HasDerivAt H (H' t) t) (hH' : Continuous H') (t : ℝ) :
    HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, unitIntervalHeatSemigroup s (H (r - s)))
      (unitIntervalHeatSemigroup t (H 0) +
        ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H' (t - s))) t := by
  let J : ℝ → L2₀ := fun r ↦ ∫ s in (0 : ℝ)..r, unitIntervalHeatSemigroup s (H (r - s))
  let D : L2₀ := unitIntervalHeatSemigroup t (H 0) +
    ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H' (t - s))
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun r ↦ (hH r).continuousAt
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let K : Set ℝ := Icc (-(2 * |t| + 2)) (2 * |t| + 2)
  have hUnif' := isCompact_Icc.uniformContinuousOn_of_continuous hH'.continuousOn (s := K)
  let ε₁ : ℝ := ε / (2 * (|t| + 1))
  obtain ⟨δ₁, hδ₁, hUc'⟩ := Metric.uniformContinuousOn_iff.1 hUnif' ε₁ (by positivity)
  let P : ℝ × ℝ → L2₀ := fun p ↦ unitIntervalHeatSemigroup p.1 (H p.2)
  have hPc : Continuous P :=
    continuous_unitIntervalHeatSemigroup_uncurry.comp
      (continuous_fst.prodMk (hHc.comp continuous_snd))
  obtain ⟨δ₂, hδ₂, hPc_ball⟩ := Metric.continuousAt_iff.1 (hPc.continuousAt (x := (t, 0)))
    (ε / 2) (half_pos hε)
  refine ⟨min 1 (min δ₁ δ₂), by positivity, fun t₁ ht₁ne hdt ↦ ?_⟩
  rw [Real.dist_eq] at hdt
  have hdt1 : |t₁ - t| < 1 := hdt.trans_le (min_le_left _ _)
  have hdtδ₁ : |t₁ - t| < δ₁ := hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdtδ₂ : |t₁ - t| < δ₂ := hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hI_t : ∀ r : ℝ, IntervalIntegrable (fun s ↦ unitIntervalHeatSemigroup s (H (r - s)))
      volume 0 t := fun r ↦
    (continuous_unitIntervalHeatSemigroup_uncurry.comp
      (continuous_id.prodMk (hHc.comp (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
  have hI_tt : ∀ r : ℝ, IntervalIntegrable (fun s ↦ unitIntervalHeatSemigroup s (H (r - s)))
      volume t r := fun r ↦
    (continuous_unitIntervalHeatSemigroup_uncurry.comp
      (continuous_id.prodMk (hHc.comp (continuous_const.sub continuous_id)))).intervalIntegrable t r
  have hI_H' : IntervalIntegrable (fun s ↦ unitIntervalHeatSemigroup s (H' (t - s)))
      volume 0 t :=
    (continuous_unitIntervalHeatSemigroup_uncurry.comp
      (continuous_id.prodMk (hH'.comp (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
  have hJ_split : J t₁ - J t =
      (∫ s in (0 : ℝ)..t, (unitIntervalHeatSemigroup s (H (t₁ - s)) -
        unitIntervalHeatSemigroup s (H (t - s)))) +
      ∫ s in t..t₁, unitIntervalHeatSemigroup s (H (t₁ - s)) := by
    have had := intervalIntegral.integral_add_adjacent_intervals (hI_t t₁) (hI_tt t₁)
    change (∫ s in (0 : ℝ)..t₁, _) - (∫ s in (0 : ℝ)..t, _) = _
    rw [← had, intervalIntegral.integral_sub (hI_t t₁) (hI_t t)]
    abel
  have hne : t₁ - t ≠ 0 := sub_ne_zero.2 ht₁ne
  have hslope_eq : slope J t t₁ - D =
      (∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s
        ((t₁ - t)⁻¹ • (H (t₁ - s) - H (t - s)) - H' (t - s))) +
      ((t₁ - t)⁻¹ • ∫ s in t..t₁, (unitIntervalHeatSemigroup s (H (t₁ - s)) -
        unitIntervalHeatSemigroup t (H 0))) := by
    have hconst : (∫ _s in t..t₁, unitIntervalHeatSemigroup t (H 0)) =
        (t₁ - t) • unitIntervalHeatSemigroup t (H 0) := intervalIntegral.integral_const _
    have hpart1 : (t₁ - t)⁻¹ • (∫ s in (0 : ℝ)..t, (unitIntervalHeatSemigroup s (H (t₁ - s)) -
          unitIntervalHeatSemigroup s (H (t - s)))) -
          (∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H' (t - s))) =
        ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s
          ((t₁ - t)⁻¹ • (H (t₁ - s) - H (t - s)) - H' (t - s)) := by
      have hdiff : IntervalIntegrable (fun s ↦ unitIntervalHeatSemigroup s (H (t₁ - s)) -
          unitIntervalHeatSemigroup s (H (t - s))) volume 0 t := (hI_t t₁).sub (hI_t t)
      have hdiff_smul : IntervalIntegrable (fun s ↦ (t₁ - t)⁻¹ •
          (unitIntervalHeatSemigroup s (H (t₁ - s)) -
            unitIntervalHeatSemigroup s (H (t - s)))) volume 0 t :=
        hdiff.smul (t₁ - t)⁻¹
      rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub hdiff_smul hI_H']
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← map_sub, ← map_smul, ← map_sub]
    have hpart2 : (t₁ - t)⁻¹ • (∫ s in t..t₁, unitIntervalHeatSemigroup s (H (t₁ - s))) -
          unitIntervalHeatSemigroup t (H 0) =
        (t₁ - t)⁻¹ • ∫ s in t..t₁, (unitIntervalHeatSemigroup s (H (t₁ - s)) -
          unitIntervalHeatSemigroup t (H 0)) := by
      rw [intervalIntegral.integral_sub (hI_tt t₁) intervalIntegrable_const,
        hconst, smul_sub, inv_smul_smul₀ hne]
    have hsplit_slope :
        (t₁ - t)⁻¹ • ((∫ s in (0 : ℝ)..t, (unitIntervalHeatSemigroup s (H (t₁ - s)) -
            unitIntervalHeatSemigroup s (H (t - s)))) +
          (∫ s in t..t₁, unitIntervalHeatSemigroup s (H (t₁ - s)))) -
          (unitIntervalHeatSemigroup t (H 0) +
            ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H' (t - s))) =
        ((t₁ - t)⁻¹ • (∫ s in (0 : ℝ)..t, (unitIntervalHeatSemigroup s (H (t₁ - s)) -
            unitIntervalHeatSemigroup s (H (t - s)))) -
          ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H' (t - s))) +
        ((t₁ - t)⁻¹ • (∫ s in t..t₁, unitIntervalHeatSemigroup s (H (t₁ - s))) -
          unitIntervalHeatSemigroup t (H 0)) := by
      rw [smul_add]; abel
    rw [slope_def_module, hJ_split]
    dsimp only [D]
    rw [hsplit_slope, hpart1, hpart2]
  have hB1 : ‖∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s
      ((t₁ - t)⁻¹ • (H (t₁ - s) - H (t - s)) - H' (t - s))‖ < ε / 2 := by
    have hpt : ∀ s ∈ Ι (0 : ℝ) t, ‖unitIntervalHeatSemigroup s
        ((t₁ - t)⁻¹ • (H (t₁ - s) - H (t - s)) - H' (t - s))‖ ≤ ε₁ := fun s hs ↦ by
      refine (norm_unitIntervalHeatSemigroup_apply_le_norm s _).trans ?_
      have hIntH' : IntervalIntegrable (fun r ↦ H' (r - s)) volume t t₁ :=
        Continuous.intervalIntegrable (by fun_prop) t t₁
      have hftc : H (t₁ - s) - H (t - s) = ∫ r in t..t₁, H' (r - s) := by
        have hcomp : ∀ r : ℝ, HasDerivAt (fun x ↦ H (x - s)) (H' (r - s)) r := fun r ↦ by
          have hsub : HasDerivAt (fun x : ℝ ↦ x - s) 1 r := (hasDerivAt_id r).sub_const s
          simpa only [Function.comp_def, one_smul] using (hH (r - s)).scomp r hsub
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hcomp r) hIntH').symm
      have hsub : (t₁ - t)⁻¹ • (H (t₁ - s) - H (t - s)) - H' (t - s) =
          (t₁ - t)⁻¹ • ∫ r in t..t₁, (H' (r - s) - H' (t - s)) := by
        rw [hftc, intervalIntegral.integral_sub hIntH' intervalIntegrable_const,
          intervalIntegral.integral_const _, smul_sub, inv_smul_smul₀ hne]
      rw [hsub, norm_smul, norm_inv, Real.norm_eq_abs]
      have hle_int : ‖∫ r in t..t₁, (H' (r - s) - H' (t - s))‖ ≤ ε₁ * |t₁ - t| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
        have hsI : s ∈ uIcc 0 t := Ioc_subset_Icc_self hs
        have hrI : r ∈ uIcc t t₁ := Ioc_subset_Icc_self hr
        have hs_abs : |s| ≤ |t| := by
          rcases le_total 0 t with h0t | h0t
          · rw [uIcc_of_le h0t] at hsI; rw [abs_of_nonneg hsI.1, abs_of_nonneg h0t]; exact hsI.2
          · rw [uIcc_of_ge h0t] at hsI
            rw [abs_of_nonpos hsI.2, abs_of_nonpos h0t]; linarith [hsI.1]
        have hrt_abs : |r - t| ≤ |t₁ - t| := by
          rcases le_total t t₁ with htt₁ | htt₁
          · rw [uIcc_of_le htt₁] at hrI
            rw [abs_of_nonneg (sub_nonneg.2 hrI.1), abs_of_nonneg (sub_nonneg.2 htt₁)]
            linarith [hrI.2]
          · rw [uIcc_of_ge htt₁] at hrI
            rw [abs_of_nonpos (sub_nonpos.2 hrI.2), abs_of_nonpos (sub_nonpos.2 htt₁)]
            linarith [hrI.1]
        have htsK : t - s ∈ K := by
          have := abs_sub t s
          have h1 : |t - s| ≤ 2 * |t| := by linarith [hs_abs]
          have := abs_le.1 h1
          exact ⟨by linarith, by linarith⟩
        have hrsK : r - s ∈ K := by
          have h1 : |r - s| ≤ |r - t| + |t - s| := by
            simpa [sub_add_sub_cancel] using abs_add_le (r - t) (t - s)
          have h2 : |r - s| ≤ 2 * |t| + 1 := by linarith [hrt_abs, hdt1, abs_sub t s, hs_abs]
          have := abs_le.1 h2
          exact ⟨by linarith, by linarith⟩
        have hdist : dist (r - s) (t - s) < δ₁ := by
          rw [Real.dist_eq, show (r - s) - (t - s) = r - t by ring]
          exact hrt_abs.trans_lt hdtδ₁
        simpa only [dist_eq_norm] using (hUc' (r - s) hrsK (t - s) htsK hdist).le
      calc |t₁ - t|⁻¹ * ‖∫ r in t..t₁, (H' (r - s) - H' (t - s))‖
          ≤ |t₁ - t|⁻¹ * (ε₁ * |t₁ - t|) := mul_le_mul_of_nonneg_left hle_int (by positivity)
        _ = ε₁ := by
          have hne' : |t₁ - t| ≠ 0 := abs_ne_zero.2 hne
          field_simp
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_lt ?_
    rw [sub_zero]
    calc ε₁ * |t| < ε₁ * (|t| + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε / 2 := by dsimp only [ε₁]; field_simp
  have hB2 : ‖(t₁ - t)⁻¹ • ∫ s in t..t₁, (unitIntervalHeatSemigroup s (H (t₁ - s)) -
      unitIntervalHeatSemigroup t (H 0))‖ ≤ ε / 2 := by
    have hpt : ∀ s ∈ Ι t t₁,
        ‖unitIntervalHeatSemigroup s (H (t₁ - s)) - unitIntervalHeatSemigroup t (H 0)‖ ≤
          ε / 2 := fun s hs ↦ by
      have hsI : s ∈ uIcc t t₁ := Ioc_subset_Icc_self hs
      have hst : |s - t| ≤ |t₁ - t| := by
        rcases le_total t t₁ with htt₁ | htt₁
        · rw [uIcc_of_le htt₁] at hsI
          rw [abs_of_nonneg (sub_nonneg.2 hsI.1), abs_of_nonneg (sub_nonneg.2 htt₁)]
          linarith [hsI.2]
        · rw [uIcc_of_ge htt₁] at hsI
          rw [abs_of_nonpos (sub_nonpos.2 hsI.2), abs_of_nonpos (sub_nonpos.2 htt₁)]
          linarith [hsI.1]
      have hts : |t₁ - s| ≤ |t₁ - t| := by
        rcases le_total t t₁ with htt₁ | htt₁
        · rw [uIcc_of_le htt₁] at hsI
          rw [abs_of_nonneg (sub_nonneg.2 hsI.2), abs_of_nonneg (sub_nonneg.2 htt₁)]
          linarith [hsI.1]
        · rw [uIcc_of_ge htt₁] at hsI
          rw [abs_of_nonpos (sub_nonpos.2 hsI.1), abs_of_nonpos (sub_nonpos.2 htt₁)]
          linarith [hsI.2]
      have hdist : dist (s, t₁ - s) (t, 0) < δ₂ :=
        max_lt (by rw [Real.dist_eq]; exact hst.trans_lt hdtδ₂)
          (by rw [Real.dist_eq, sub_zero]; exact hts.trans_lt hdtδ₂)
      simpa only [dist_eq_norm] using (hPc_ball hdist).le
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    have hne' : |t₁ - t| ≠ 0 := abs_ne_zero.2 hne
    calc |t₁ - t|⁻¹ * ‖∫ s in t..t₁, (unitIntervalHeatSemigroup s (H (t₁ - s)) -
          unitIntervalHeatSemigroup t (H 0))‖
        ≤ |t₁ - t|⁻¹ * ((ε / 2) * |t₁ - t|) :=
          mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const hpt)
            (by positivity)
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm, hslope_eq]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Within-interval `[0, T]` time derivative of the Duhamel convolution
$t \mapsto \int_0^t \mathrm{e}^{s\Delta_D} H(t - s)\,\mathrm{d}s$ when $H \in C^1([0, T];
L^2((0, 1)))$ (`0 < T`). -/
theorem hasDerivWithinAt_duhamelHeatIntegral_Icc {T : ℝ} (hT : 0 < T) {H H' : ℝ → L2₀}
    (hH : ∀ t ∈ Icc 0 T, HasDerivWithinAt H (H' t) (Icc 0 T) t)
    (hH' : ContinuousOn H' (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, unitIntervalHeatSemigroup s (H (r - s)))
      (unitIntervalHeatSemigroup t (H 0) +
        ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H' (t - s))) (Icc 0 T) t := by
  obtain ⟨Hext, H'ext, heqH, heqH', hcH', hdH⟩ := exists_c1_extension_Icc hT hH hH'
  have hd := (hasDerivAt_duhamelHeatIntegral hdH hcH' t).hasDerivWithinAt (s := Icc 0 T)
  have hcongr : EqOn (fun r ↦ ∫ s in (0 : ℝ)..r, unitIntervalHeatSemigroup s (H (r - s)))
      (fun r ↦ ∫ s in (0 : ℝ)..r, unitIntervalHeatSemigroup s (Hext (r - s))) (Icc 0 T) :=
    fun r hr ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hr.1] at hs
      rw [heqH ⟨by linarith [hs.2], by linarith [hs.1, hr.2]⟩]
  refine (hd.congr hcongr (hcongr ht)).congr_deriv ?_
  rw [heqH (left_mem_Icc.2 hT.le)]
  congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    rw [heqH' ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩]

private lemma repr_duhamelHeatIntegral_ibp {H H' : ℝ → L2₀}
    (hH : ∀ t : ℝ, HasDerivAt H (H' t) t) (hH' : Continuous H') {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    -dirichletHeatEigenval k *
        unitIntervalSineHilbertBasis.repr
          (∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H (t - s))) k =
      unitIntervalSineHilbertBasis.repr
        (unitIntervalHeatSemigroup t (H 0) +
          (∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H' (t - s))) - H t) k := by
  let B := unitIntervalSineHilbertBasis
  have hcH : Continuous H := continuous_iff_continuousAt.2 fun r ↦ (hH r).continuousAt
  let μ := dirichletHeatEigenval k
  let h_k : ℝ → ℝ := fun τ ↦ B.repr (H τ) k
  let h'_k : ℝ → ℝ := fun τ ↦ B.repr (H' τ) k
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (-μ * (t - τ))
  let L : L2₀ →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).comp B.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have h_deriv : ∀ τ : ℝ, HasDerivAt h_k (h'_k τ) τ := fun τ ↦ by
    change HasDerivAt (fun r ↦ L (H r)) (L (H' τ)) τ
    exact L.hasFDerivAt.comp_hasDerivAt τ (hH τ)
  have φ_deriv : ∀ τ : ℝ, HasDerivAt φ (μ * φ τ) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -μ * (t - r)) μ τ := by
      simpa using (((hasDerivAt_id τ).const_sub t).const_mul (-μ))
    have hexp : HasDerivAt φ (Real.exp (-μ * (t - τ)) * μ) τ :=
      (Real.hasDerivAt_exp _).comp τ hlin
    rwa [mul_comm] at hexp
  have hrepr_conv : ∀ (G : ℝ → L2₀) (hGc : Continuous G),
      B.repr (∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (G (t - s))) k =
        ∫ τ in (0 : ℝ)..t, φ τ * B.repr (G τ) k := fun G hGc ↦ by
    have hInt : IntervalIntegrable (fun s ↦ unitIntervalHeatSemigroup s (G (t - s))) volume 0 t :=
      (continuous_unitIntervalHeatSemigroup_uncurry.comp
        (continuous_id.prodMk (hGc.comp (continuous_const.sub continuous_id)))).intervalIntegrable
        0 t
    change L (∫ s in (0 : ℝ)..t, _) = _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm L hInt]
    have hstep : (∫ s in (0 : ℝ)..t, L (unitIntervalHeatSemigroup s (G (t - s)))) =
        ∫ s in (0 : ℝ)..t, Real.exp (-μ * s) * B.repr (G (t - s)) k :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs0 : 0 ≤ s := (uIcc_of_le ht ▸ hs).1
        change B.repr (unitIntervalHeatSemigroup s (G (t - s))) k = _
        rw [unitIntervalHeatSemigroup_repr, max_eq_left hs0]
    have heq : (fun s ↦ Real.exp (-μ * s) * B.repr (G (t - s)) k) =
        fun s ↦ Real.exp (-μ * (t - (t - s))) * B.repr (G (t - s)) k :=
      funext fun s ↦ by rw [sub_sub_cancel]
    rw [hstep, heq, intervalIntegral.integral_comp_sub_left
      (fun τ ↦ Real.exp (-μ * (t - τ)) * B.repr (G τ) k) t, sub_zero, sub_self]
  have hφ'_int : IntervalIntegrable (fun τ ↦ μ * φ τ) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have h'_k_int : IntervalIntegrable h'_k volume 0 t :=
    (L.continuous.comp hH').intervalIntegrable 0 t
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun τ _ ↦ φ_deriv τ) (fun τ _ ↦ h_deriv τ) hφ'_int h'_k_int
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, map_add, FunLike.coe_add, Pi.add_apply,
    unitIntervalHeatSemigroup_repr, max_eq_left ht, hrepr_conv H hcH, hrepr_conv H' hH',
    ← intervalIntegral.integral_const_mul]
  have h_eq1 : (∫ x in (0 : ℝ)..t, -μ * (φ x * h_k x)) =
      -∫ x in (0 : ℝ)..t, (μ * φ x) * h_k x := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [h_eq1, hibp]
  dsimp only [φ, h_k, h'_k]
  rw [sub_self, sub_zero, mul_zero, Real.exp_zero, one_mul]
  ring

private lemma continuousOn_h2_of_val_secondDeriv {s : Set ℝ} {u : ℝ → H2₀} {f g : ℝ → L2₀}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (huf : ∀ t ∈ s, Wkp.value 2 (u t) = f t)
    (hug : ∀ t ∈ s, h2SecondDerivLp (u t) = g t) : ContinuousOn u s := by
  obtain ⟨C, hC0, hEhr⟩ := exists_norm_h2_le_norm_value_add_norm_h2SecondDerivLp
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let ε' : ℝ := ε / (2 * (C + 1))
  obtain ⟨δ₁, hδ₁, hf_u⟩ := Metric.continuousOn_iff.1 hf t₀ ht₀ ε' (by positivity)
  obtain ⟨δ₂, hδ₂, hg_u⟩ := Metric.continuousOn_iff.1 hg t₀ ht₀ ε' (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdt ↦ ?_⟩
  have hval : Wkp.value 2 (u t - u t₀) = f t - f t₀ := by
    rw [← Wkp.valueL_apply 2, map_sub, Wkp.valueL_apply, Wkp.valueL_apply, huf t ht, huf t₀ ht₀]
  have hdd : h2SecondDerivLp (u t - u t₀) = g t - g t₀ := by
    rw [h2SecondDerivLp_sub, hug t ht, hug t₀ ht₀]
  have h1 : ‖u t - u t₀‖ ≤ C * (‖f t - f t₀‖ + ‖g t - g t₀‖) := by
    simpa only [hval, hdd] using hEhr (u t - u t₀)
  have hd1 : ‖f t - f t₀‖ < ε' := by
    simpa only [dist_eq_norm] using hf_u t ht (hdt.trans_le (min_le_left _ _))
  have hd2 : ‖g t - g t₀‖ < ε' := by
    simpa only [dist_eq_norm] using hg_u t ht (hdt.trans_le (min_le_right _ _))
  rw [dist_eq_norm]
  have hle : ‖u t - u t₀‖ ≤ C * (2 * ε') := h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC0)
  refine hle.trans_lt ?_
  have hCeq : C * (2 * (ε / (2 * (C + 1)))) = ε * (C / (C + 1)) := by
    have hne : (C + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  dsimp only [ε']; rw [hCeq]
  exact mul_lt_of_lt_one_right hε ((div_lt_one (by linarith)).2 (by linarith))

/-- Strong $H^2((0, 1))$ Duhamel solution on $[0, T]$ (`0 < T`) to the pure heat equation
$\partial_t v = v'' + H(t)$ with homogeneous Dirichlet boundary conditions and $v(0) = u_0$. -/
theorem exists_duhamel_heat_sol_Icc {T : ℝ} (hT : 0 < T) {u₀ : H2₀}
    (hu₀ : HasDirichletZeroBC u₀) {H H' : ℝ → L2₀}
    (hH : ∀ t ∈ Icc 0 T, HasDerivWithinAt H (H' t) (Icc 0 T) t)
    (hH' : ContinuousOn H' (Icc 0 T)) :
    ∃ v : ℝ → H2₀, ContinuousOn v (Icc 0 T) ∧ v 0 = u₀ ∧
      (∀ t ∈ Icc 0 T, HasDirichletZeroBC (v t) ∧
        Wkp.value 2 (v t) = unitIntervalHeatSemigroup t (Wkp.value 2 u₀) +
          ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H (t - s)) ∧
        HasDerivWithinAt (fun r ↦ Wkp.value 2 (v r))
          (h2SecondDerivLp (v t) + H t) (Icc 0 T) t) := by
  classical
  obtain ⟨Hext, H'ext, heqH, _, hcH', hdH⟩ := exists_c1_extension_Icc hT hH hH'
  have hcH : Continuous Hext := continuous_iff_continuousAt.2 fun r ↦ (hdH r).continuousAt
  let J : ℝ → L2₀ := fun t ↦ ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (Hext (t - s))
  let J' : ℝ → L2₀ := fun t ↦
    unitIntervalHeatSemigroup t (Hext 0) +
      ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H'ext (t - s))
  have hJd : ∀ t : ℝ, HasDerivAt J (J' t) t :=
    fun t ↦ hasDerivAt_duhamelHeatIntegral hdH hcH' t
  have hJc : Continuous J := continuous_duhamelHeatIntegral hcH
  have hJ'c : Continuous J' :=
    (continuous_unitIntervalHeatSemigroup_apply (Hext 0)).add (continuous_duhamelHeatIntegral hcH')
  let B := unitIntervalSineHilbertBasis
  have hSumJ : ∀ t ≥ (0 : ℝ), Summable fun k : ℕ ↦
      (dirichletHeatEigenval k * B.repr (J t) k) ^ 2 := fun t ht ↦ by
    refine (summable_lp_sq (B.repr (J' t - Hext t))).congr fun k ↦ ?_
    calc (B.repr (J' t - Hext t) k) ^ 2
        = (-dirichletHeatEigenval k * B.repr (J t) k) ^ 2 := by
          rw [← repr_duhamelHeatIntegral_ibp hdH hcH' ht k]
      _ = (dirichletHeatEigenval k * B.repr (J t) k) ^ 2 := by ring
  choose w hwBC hwRepr using fun t (ht : 0 ≤ t) ↦
    exists_h2_hasDirichletZeroBC_of_summable (hSumJ t ht)
  obtain ⟨hom, hhom_cont, hhom0, hhom_props, _⟩ := exists_h2_unitIntervalHeatSemigroup_sol hu₀
  let wFun : ℝ → H2₀ := fun t ↦ if ht : 0 ≤ t then w t ht else 0
  have hwFun_eq : ∀ t (ht : 0 ≤ t), wFun t = w t ht := fun t ht ↦ by
    dsimp only [wFun]; exact dite_eq_left ht
  have hwFun_val : ∀ t ∈ Ici (0 : ℝ), Wkp.value 2 (wFun t) = J t := fun t ht ↦ by
    rw [hwFun_eq t ht]
    exact B.repr.injective (lp.ext (funext (hwRepr t ht)))
  have hwFun_BC : ∀ t ≥ (0 : ℝ), HasDirichletZeroBC (wFun t) := fun t ht ↦ by
    rw [hwFun_eq t ht]; exact hwBC t ht
  have hwFun_dd : ∀ t ∈ Ici (0 : ℝ), h2SecondDerivLp (wFun t) = J' t - Hext t := fun t ht ↦ by
    refine B.repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [repr_h2SecondDerivLp_of_hasDirichletZeroBC (hwFun_BC t ht) k, hwFun_val t ht]
    exact repr_duhamelHeatIntegral_ibp hdH hcH' ht k
  have hwFun_cont : ContinuousOn wFun (Ici 0) :=
    continuousOn_h2_of_val_secondDeriv hJc.continuousOn (hJ'c.sub hcH).continuousOn
      hwFun_val hwFun_dd
  have hw0 : wFun 0 = 0 := by
    have h0 : Wkp.value 2 (wFun 0) = 0 := by rw [hwFun_val 0 le_rfl]; simp [J]
    exact Wkp.ext 2 (by rw [h0, ← Wkp.valueL_apply 2, map_zero])
  let v : ℝ → H2₀ := fun t ↦ hom t + wFun t
  refine ⟨v, hhom_cont.mono Icc_subset_Ici_self |>.add (hwFun_cont.mono Icc_subset_Ici_self),
    by simp [v, hhom0, hw0], fun t ht ↦ ?_⟩
  have hJt_eq : J t = ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (H (t - s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      rw [heqH ⟨by linarith [hs.1, hs.2], by linarith [hs.1, ht.2]⟩]
  refine ⟨(hhom_props t ht.1).2.1.add (hwFun_BC t ht.1), ?_, ?_⟩
  · dsimp only [v]
    rw [← Wkp.valueL_apply 2 (hom t + wFun t), map_add, Wkp.valueL_apply, Wkp.valueL_apply,
      (hhom_props t ht.1).1, hwFun_val t ht.1, hJt_eq]
  · have hd_sum := ((hhom_props t ht.1).2.2.mono Icc_subset_Ici_self).add
      ((hJd t).hasDerivWithinAt (s := Icc 0 T))
    have hEq_Icc : EqOn (fun r ↦ Wkp.value 2 (hom r) + J r) (fun r ↦ Wkp.value 2 (v r))
        (Icc 0 T) := fun r hr ↦ by
      dsimp only [v]
      rw [← Wkp.valueL_apply 2 (hom r + wFun r), map_add, Wkp.valueL_apply, Wkp.valueL_apply,
        hwFun_val r hr.1]
    refine (hd_sum.congr (fun r hr ↦ (hEq_Icc hr).symm) (hEq_Icc ht).symm).congr_deriv ?_
    dsimp only [v]
    rw [h2SecondDerivLp_add, hwFun_dd t ht.1, heqH ht]
    dsimp only [J']
    abel

end DirichletHeat

end
