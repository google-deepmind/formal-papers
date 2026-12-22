module

public import PaperLib.Analysis.FractionalCalculus.BernsteinConvolution.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Volterra Integral Identity and Caputo–Riemann–Liouville Bridge

Establishes the unconditional Volterra integral identity for the generalized Caputo–Bernstein
derivative and derives the boundary defect bridge $\mathcal{D}_t^f u(t) = \mathbb{D}_t^f u(t) -
\nu_f(t) u(0)$ at every continuity point $t \in (0, T)$ of the Stieltjes tail kernel $\nu_f$.

## Main declarations

- `MeasureTheory.integral_Ioc_bernsteinCaputoDeriv_eq`: unconditional Volterra integral identity
  on $(0, T]$ for $u \in C^1([0, T])$.
- `MeasureTheory.hasDerivAt_integral_bernsteinTail_mul`: explicit derivative of
  $\tau \mapsto \int_{(0, \tau]} u(\tau - s)\,\nu_f(s)\,\mathrm{d}s$ at continuity points of
  `bernsteinTail a ν`.
- `MeasureTheory.bernsteinCaputoDeriv_eq_bernsteinRLDeriv_sub`,
  `MeasureTheory.bernsteinRLDeriv_eq_bernsteinCaputoDeriv_add`: the Caputo–Riemann–Liouville
  boundary defect relation.

## References

* Fabrizio Cinque, Enzo Orsingher, *Interacting point processes*, arXiv:2510.12531 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set TauCeti
open scoped ContDiff NNReal Topology

namespace MeasureTheory

section Bridge

private lemma exists_continuous_eqOn_Icc_bound {T : ℝ} {g : ℝ → ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) :
    ∃ gext : ℝ → ℝ, Continuous gext ∧ EqOn gext g (Icc 0 T) ∧ ∃ M ≥ 0, ∀ t, |gext t| ≤ M := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min T t)
  have hmem : ∀ t, clamp t ∈ Icc 0 T := fun t ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hcont : Continuous fun t ↦ g (clamp t) :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨fun t ↦ g (clamp t), hcont, fun t ht ↦ ?_, M,
    (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, hT⟩), fun t ↦ ?_⟩
  · simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  · simpa only [Real.norm_eq_abs] using hM (clamp t) (hmem t)

private lemma integrableOn_comp_sub_mul_bernsteinTail {a T : ℝ} {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ g (τ - s) * bernsteinTail a ν s) (Ioc 0 τ) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have htail := integrableOn_bernsteinTail_Ioc a hν τ
  have hmeas_g : AEStronglyMeasurable (fun s ↦ g (τ - s)) (volume.restrict (Ioc 0 τ)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine hg.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦ ?_
    exact ⟨sub_nonneg.mpr hs.2, (sub_le_self τ hs.1.le).trans hτ.2⟩
  refine (htail.norm.const_mul M).mono'
    (hmeas_g.mul (aestronglyMeasurable_bernsteinTail a ν _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hmem : τ - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self τ hs.1.le).trans hτ.2⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM (τ - s) hmem) (norm_nonneg (bernsteinTail a ν s))

private lemma continuousOn_conv_bernsteinTail {a T : ℝ} {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) {g : ℝ → ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun τ ↦ ∫ s in Ioc 0 τ, g (τ - s) * bernsteinTail a ν s) (Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | _
  · simp [continuousOn_singleton]
  · obtain ⟨gext, hgext_cont, hgext_eq, M, hM_nn, hgext_le⟩ :=
      exists_continuous_eqOn_Icc_bound hT hg
    let μ : Measure ℝ := volume.restrict (Ioc 0 T)
    let F : ℝ → ℝ → ℝ := fun τ s ↦
      (Ioc 0 τ).indicator (fun s ↦ gext (τ - s) * bernsteinTail a ν s) s
    have hdom : Integrable (fun s ↦ M * |bernsteinTail a ν s|) μ :=
      (integrableOn_bernsteinTail_Ioc a hν T).norm.const_mul M
    have hcont : Continuous fun τ ↦ ∫ s, F τ s ∂μ := by
      rw [continuous_iff_continuousAt]
      intro τ₀
      refine continuousAt_of_dominated ?_ ?_ hdom ?_
      · exact Eventually.of_forall fun τ ↦ AEStronglyMeasurable.indicator
          ((hgext_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            (aestronglyMeasurable_bernsteinTail a ν μ)) measurableSet_Ioc
      · refine Eventually.of_forall fun τ ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
        by_cases hsτ : s ∈ Ioc 0 τ
        · simp only [F, indicator_of_mem hsτ, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hgext_le (τ - s)) (abs_nonneg _)
        · simp only [F, indicator_of_notMem hsτ, norm_zero]
          exact mul_nonneg hM_nn (abs_nonneg _)
      · have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ τ₀ := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hcont_pt : ContinuousAt (fun τ ↦ gext (τ - s) * bernsteinTail a ν s) τ₀ :=
            ((hgext_cont.continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
              continuousAt_const)
          refine hcont_pt.congr ?_
          filter_upwards [Ioi_mem_nhds hlt] with τ hτ
          dsimp only [F]
          rw [indicator_of_mem (s := Ioc 0 τ) ⟨hs.1, (mem_Ioi.mp hτ).le⟩]
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [Iio_mem_nhds hgt] with τ hτ
          dsimp only [F]
          rw [indicator_of_notMem (s := Ioc 0 τ) fun h ↦ by linarith [h.2, mem_Iio.mp hτ]]
    refine hcont.continuousOn.congr fun τ hτ ↦ ?_
    have hsub : Ioc 0 τ ⊆ Ioc 0 T := Ioc_subset_Ioc_right hτ.2
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hgext_eq ⟨sub_nonneg.mpr hs.2, (sub_le_self τ hs.1.le).trans hτ.2⟩]

private lemma contDiffOn_Icc_derivWithin_eq_and_integral {T : ℝ} {u : ℝ → ℝ}
    (hT : 0 < T) (hu : ContDiffOn ℝ 1 u (Icc 0 T)) :
    ContinuousOn (derivWithin u (Icc 0 T)) (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, derivWithin u (Icc 0 T) t = deriv u t) ∧
      (∀ y ∈ Icc 0 T, ∫ r in Ioo 0 y, derivWithin u (Icc 0 T) r = u y - u 0) := by
  refine ⟨hu.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl,
    fun t ht ↦ derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), fun y hy ↦ ?_⟩
  have hcongr : ∫ r in Ioo 0 y, derivWithin u (Icc 0 T) r = ∫ r in Ioo 0 y, deriv u r :=
    setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 (hr.2.trans_le hy.2))
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]
  exact intervalIntegral.integral_deriv_of_contDiffOn_Icc (hu.mono (Icc_subset_Icc_right hy.2)) hy.1

private lemma hasDerivAt_setIntegral_Ioc_of_continuousOn {T t : ℝ} {H : ℝ → ℝ}
    (hH : ContinuousOn H (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun y ↦ ∫ τ in Ioc 0 y, H τ) (H t) t := by
  obtain ⟨Hext, hHext, hHext_eq, -⟩ :=
    exists_continuous_eqOn_Icc_bound (ht.1.le.trans ht.2.le) hH
  have hderiv : HasDerivAt (fun y ↦ ∫ τ in (0 : ℝ)..y, Hext τ) (Hext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hHext.intervalIntegrable 0 t)
      hHext.aestronglyMeasurable.stronglyMeasurableAtFilter hHext.continuousAt
  rw [hHext_eq (Ioo_subset_Icc_self ht)] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  rw [intervalIntegral.integral_of_le hy.1.le]
  exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
    (hHext_eq ⟨hτ.1.le, hτ.2.trans hy.2.le⟩).symm

/-- **Unconditional Volterra integral identity** for `bernsteinCaputoDeriv`: for any Bernstein Lévy
measure $\nu$, $T \ge 0$, and $u \in C^1([0, T])$,
$\int_{(0, T]} (\mathcal{D}_t^f u)(t)\,\mathrm{d}t =
b(u(T) - u(0)) + \int_{(0, T]} u(T - s)\,\nu_f(s)\,\mathrm{d}s -
u(0)\int_{(0, T]} \nu_f(s)\,\mathrm{d}s$. -/
theorem integral_Ioc_bernsteinCaputoDeriv_eq (a b : ℝ) {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) {T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc 0 T)) :
    ∫ t in Ioc 0 T, bernsteinCaputoDeriv a b ν u t =
      b * (u T - u 0) + (∫ s in Ioc 0 T, u (T - s) * bernsteinTail a ν s) -
        u 0 * ∫ s in Ioc 0 T, bernsteinTail a ν s := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · let g : ℝ → ℝ := derivWithin u (Icc 0 T)
    obtain ⟨hg_cont, hg_eq, hg_int⟩ := contDiffOn_Icc_derivWithin_eq_and_integral hT_pos hu
    obtain ⟨gext, hgext_cont, hgext_eq, M, hM_nn, hgext_le⟩ :=
      exists_continuous_eqOn_Icc_bound hT_pos.le hg_cont
    let μ : Measure ℝ := volume.restrict (Ioo 0 T)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
    let K : ℝ × ℝ → ℝ := S.indicator fun p ↦ gext (p.1 - p.2) * bernsteinTail a ν p.2
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
      ((hgext_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        ((measurable_bernsteinTail a ν).comp measurable_snd).aestronglyMeasurable).indicator hS
    have hK_slice : ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 T, K (t, s) =
        (Ioo 0 t).indicator (fun s ↦ g (t - s) * bernsteinTail a ν s) s := by
      intro t ht s hs
      by_cases hst : s < t
      · have hmem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
        dsimp only [K, S, g]
        rw [indicator_of_mem hst, indicator_of_mem hmem,
          hgext_eq ⟨(sub_pos.mpr hst).le, (sub_le_self t hs.1.le).trans ht.2.le⟩]
      · simp [K, S, hst]
    have htail_oo : IntegrableOn (bernsteinTail a ν) (Ioo 0 T) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact integrableOn_bernsteinTail_Ioc a hν T
    have hK_int : Integrable K (μ.prod μ) := by
      rw [integrable_prod_iff hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
        have hint_t : IntegrableOn (fun s ↦ g (t - s) * bernsteinTail a ν s) (Ioo 0 t) := by
          rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact integrableOn_comp_sub_mul_bernsteinTail hν hg_cont (Ioo_subset_Icc_self ht)
        have hint : Integrable ((Ioo 0 t).indicator fun s ↦ g (t - s) * bernsteinTail a ν s) μ := by
          rwa [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
        exact hint.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact (hK_slice t ht s hs).symm)
      · have hC_int : Integrable (fun _ : ℝ ↦ M * ∫ s in Ioo 0 T, |bernsteinTail a ν s|) μ :=
          integrable_const _
        refine hC_int.mono' hK_meas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hK_t_meas : AEStronglyMeasurable (fun s ↦ K (t, s)) μ :=
          ((hgext_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            (aestronglyMeasurable_bernsteinTail a ν μ)).indicator
            (measurableSet_lt measurable_id measurable_const)
        have hbound_ae : ∀ᵐ s ∂μ, ‖K (t, s)‖ ≤ M * |bernsteinTail a ν s| := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
          dsimp only [K, S]
          by_cases hst : s < t
          · rw [indicator_of_mem hst, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hgext_le _) (abs_nonneg _)
          · rw [indicator_of_notMem hst, norm_zero]
            exact mul_nonneg hM_nn (abs_nonneg _)
        have hnorm_le : ∫ s, ‖K (t, s)‖ ∂μ ≤ ∫ s, M * |bernsteinTail a ν s| ∂μ :=
          integral_mono_ae ((htail_oo.norm.const_mul M).mono' hK_t_meas.norm
            (by
              filter_upwards [hbound_ae] with s hs
              simpa only [Real.norm_eq_abs, abs_abs] using hs))
            (htail_oo.norm.const_mul M) hbound_ae
        simpa only [integral_const_mul] using hnorm_le
    have hlhs : (∫ t in Ioo 0 T, ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s) =
        ∫ t in Ioo 0 T, ∫ s in Ioo 0 T, K (t, s) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
      have hcongr_t : ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s =
          ∫ s in Ioo 0 t, g (t - s) * bernsteinTail a ν s := by
        rw [integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [g]
        rw [hg_eq (t - s) ⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).trans ht.2⟩]
      have hslice : ∫ s in Ioo 0 T, K (t, s) = ∫ s in Ioo 0 T,
          (Ioo 0 t).indicator (fun s ↦ g (t - s) * bernsteinTail a ν s) s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hK_slice t ht s hs
      rw [hcongr_t, hslice, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset hsub]
    have hrhs : (∫ s in Ioo 0 T, ∫ t in Ioo 0 T, K (t, s)) =
        (∫ s in Ioc 0 T, u (T - s) * bernsteinTail a ν s) -
          u 0 * ∫ s in Ioc 0 T, bernsteinTail a ν s := by
      have hstep : ∀ s ∈ Ioo 0 T, ∫ t in Ioo 0 T, K (t, s) =
          (u (T - s) - u 0) * bernsteinTail a ν s := by
        intro s hs
        have hsub : Ioo s T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hs.1.le
        have hslice : ∫ t in Ioo 0 T, K (t, s) = ∫ t in Ioo 0 T,
            (Ioo s T).indicator (fun t ↦ g (t - s) * bernsteinTail a ν s) t := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          by_cases hst : s < t
          · dsimp only [K, S, g]
            rw [indicator_of_mem hst, indicator_of_mem (show t ∈ Ioo s T from ⟨hst, ht.2⟩),
              hgext_eq ⟨(sub_pos.mpr hst).le, (sub_le_self t hs.1.le).trans ht.2.le⟩]
          · simp [K, S, hst]
        rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
          integral_mul_const]
        congr 1
        have hcomp := intervalIntegral.integral_comp_sub_right g s (a := s) (b := T)
        simp only [sub_self] at hcomp
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le, hcomp,
          intervalIntegral.integral_of_le (sub_pos.mpr hs.2).le, integral_Ioc_eq_integral_Ioo,
          hg_int (T - s) ⟨(sub_pos.mpr hs.2).le, sub_le_self T hs.1.le⟩]
      have hu_int : IntegrableOn (fun s ↦ u (T - s) * bernsteinTail a ν s) (Ioc 0 T) :=
        integrableOn_comp_sub_mul_bernsteinTail hν hu.continuousOn
          (⟨hT_pos.le, le_rfl⟩ : T ∈ Icc 0 T)
      have hu0_int : IntegrableOn (fun s ↦ u 0 * bernsteinTail a ν s) (Ioc 0 T) :=
        (integrableOn_bernsteinTail_Ioc a hν T).const_mul (u 0)
      rw [setIntegral_congr_fun measurableSet_Ioo hstep, ← integral_Ioc_eq_integral_Ioo,
        show (fun s ↦ (u (T - s) - u 0) * bernsteinTail a ν s) =
          fun s ↦ u (T - s) * bernsteinTail a ν s - u 0 * bernsteinTail a ν s from
            funext fun _ ↦ by ring,
        integral_sub hu_int hu0_int, integral_const_mul]
    have hconv_eq : (∫ t in Ioc 0 T, ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s) =
        (∫ s in Ioc 0 T, u (T - s) * bernsteinTail a ν s) -
          u 0 * ∫ s in Ioc 0 T, bernsteinTail a ν s := by
      rw [integral_Ioc_eq_integral_Ioo, hlhs,
        integral_integral_swap (f := fun t s ↦ K (t, s)) hK_int, hrhs]
    have hb_int : IntegrableOn (fun t ↦ b * deriv u t) (Ioc 0 T) := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (((hg_cont.const_mul b).integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun
        (fun t ht ↦ by dsimp only [g]; rw [hg_eq t ht]) measurableSet_Ioo
    have hconv_cont : ContinuousOn (fun τ ↦ ∫ s in Ioc 0 τ, g (τ - s) * bernsteinTail a ν s)
        (Icc 0 T) :=
      continuousOn_conv_bernsteinTail hν hT_pos.le hg_cont
    have hconv_int : IntegrableOn
        (fun t ↦ ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s) (Ioc 0 T) := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine ((hconv_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp only [g]
        rw [hg_eq (t - s) ⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).trans ht.2⟩]
    have hb_val : ∫ t in Ioc 0 T, b * deriv u t = b * (u T - u 0) := by
      rw [integral_Ioc_eq_integral_Ioo, integral_const_mul,
        show ∫ t in Ioo 0 T, deriv u t = ∫ t in Ioo 0 T, g t from
          setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ (hg_eq t ht).symm,
        hg_int T (⟨hT_pos.le, le_rfl⟩ : T ∈ Icc 0 T)]
    rw [show (fun t ↦ bernsteinCaputoDeriv a b ν u t) =
        fun t ↦ b * deriv u t + ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s from
        funext fun _ ↦ rfl,
      integral_add hb_int hconv_int, hb_val, hconv_eq]
    ring

/-- Explicit derivative of the convolution integral
$\tau \mapsto \int_{(0, \tau]} u(\tau - s)\,\nu_f(s)\,\mathrm{d}s$ at any continuity point
$t \in (0, T)$ of `bernsteinTail a ν` when $u \in C^1([0, T])$. -/
theorem hasDerivAt_integral_bernsteinTail_mul (a : ℝ) {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) {u : ℝ → ℝ} {T t : ℝ} (hu : ContDiffOn ℝ 1 u (Icc 0 T))
    (ht : t ∈ Ioo 0 T) (hcont : ContinuousAt (bernsteinTail a ν) t) :
    HasDerivAt (fun τ ↦ ∫ s in Ioc 0 τ, u (τ - s) * bernsteinTail a ν s)
      ((∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s) +
        bernsteinTail a ν t * u 0) t := by
  have hT_pos : 0 < T := ht.1.trans ht.2
  let g : ℝ → ℝ := derivWithin u (Icc 0 T)
  obtain ⟨hg_cont, hg_eq, -⟩ := contDiffOn_Icc_derivWithin_eq_and_integral hT_pos hu
  let H : ℝ → ℝ := fun τ ↦ ∫ s in Ioc 0 τ, g (τ - s) * bernsteinTail a ν s
  have hH_cont : ContinuousOn H (Icc 0 T) :=
    continuousOn_conv_bernsteinTail hν hT_pos.le hg_cont
  have hd1 : HasDerivAt (fun τ ↦ ∫ r in Ioc 0 τ, H r) (H t) t :=
    hasDerivAt_setIntegral_Ioc_of_continuousOn hH_cont ht
  have hd_tail : HasDerivAt (fun τ ↦ ∫ s in Ioc 0 τ, bernsteinTail a ν s)
      (bernsteinTail a ν t) t := by
    have hsm : StronglyMeasurableAtFilter (bernsteinTail a ν) (𝓝 t) volume :=
      (measurable_bernsteinTail a ν).stronglyMeasurable.stronglyMeasurableAtFilter
    have hint : IntervalIntegrable (bernsteinTail a ν) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
        (integrableOn_bernsteinTail_Ioc a hν t)
    refine (intervalIntegral.integral_hasDerivAt_right hint hsm hcont).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    rw [intervalIntegral.integral_of_le hτ.1.le]
  have hd_sum := hd1.add (hd_tail.const_mul (u 0))
  have hHt_eq : H t = ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s := by
    rw [show H t = ∫ s in Ioc 0 t, g (t - s) * bernsteinTail a ν s from rfl,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      dsimp only [g]
      rw [hg_eq (t - s) ⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).trans ht.2⟩]
  have hev : (fun τ ↦ ∫ s in Ioc 0 τ, u (τ - s) * bernsteinTail a ν s) =ᶠ[𝓝 t]
      fun τ ↦ (∫ r in Ioc 0 τ, H r) + u 0 * ∫ s in Ioc 0 τ, bernsteinTail a ν s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    have hvol := integral_Ioc_bernsteinCaputoDeriv_eq a 0 hν hτ.1.le
      (hu.mono (Icc_subset_Icc_right hτ.2.le))
    simp only [bernsteinCaputoDeriv_def, zero_mul, zero_add] at hvol
    have hcongr_H : ∫ r in Ioc 0 τ, H r =
        ∫ r in Ioc 0 τ, ∫ s in Ioc 0 r, deriv u (r - s) * bernsteinTail a ν s := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [show H r = ∫ s in Ioc 0 r, g (r - s) * bernsteinTail a ν s from rfl,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [g]
      rw [hg_eq (r - s) ⟨sub_pos.mpr hs.2, (sub_lt_self r hs.1).trans (hr.2.trans hτ.2)⟩]
    rw [hcongr_H, hvol]
    ring
  rw [hHt_eq, mul_comm (u 0) (bernsteinTail a ν t)] at hd_sum
  exact hd_sum.congr_of_eventuallyEq hev

/-- **Caputo–Riemann–Liouville boundary defect formula**: for a Bernstein Lévy measure $\nu$,
$u \in C^1([0, T])$, and any continuity point $t \in (0, T)$ of `bernsteinTail a ν`,
$(\mathcal{D}_t^f u)(t) = (\mathbb{D}_t^f u)(t) - \nu_f(t) u(0)$. -/
theorem bernsteinCaputoDeriv_eq_bernsteinRLDeriv_sub (a b : ℝ) {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) {u : ℝ → ℝ} {T t : ℝ} (hu : ContDiffOn ℝ 1 u (Icc 0 T))
    (ht : t ∈ Ioo 0 T) (hcont : ContinuousAt (bernsteinTail a ν) t) :
    bernsteinCaputoDeriv a b ν u t =
      bernsteinRLDeriv a b ν u t - bernsteinTail a ν t * u 0 := by
  rw [bernsteinRLDeriv_def, (hasDerivAt_integral_bernsteinTail_mul a hν hu ht hcont).deriv,
    bernsteinCaputoDeriv_def]
  ring

/-- Companion boundary defect identity:
$(\mathbb{D}_t^f u)(t) = (\mathcal{D}_t^f u)(t) + \nu_f(t) u(0)$ at every continuity point
$t \in (0, T)$ of `bernsteinTail a ν`. -/
theorem bernsteinRLDeriv_eq_bernsteinCaputoDeriv_add (a b : ℝ) {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) {u : ℝ → ℝ} {T t : ℝ} (hu : ContDiffOn ℝ 1 u (Icc 0 T))
    (ht : t ∈ Ioo 0 T) (hcont : ContinuousAt (bernsteinTail a ν) t) :
    bernsteinRLDeriv a b ν u t =
      bernsteinCaputoDeriv a b ν u t + bernsteinTail a ν t * u 0 := by
  linarith [bernsteinCaputoDeriv_eq_bernsteinRLDeriv_sub a b hν hu ht hcont]

end Bridge

end MeasureTheory
