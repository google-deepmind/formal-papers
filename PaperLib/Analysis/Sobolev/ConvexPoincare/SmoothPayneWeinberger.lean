module

public import PaperLib.Analysis.Sobolev.ConvexPoincare.ConvexBisection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Average

import PaperLib.Analysis.Sobolev.ConvexPoincare.LogConcaveWirtinger
import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Smooth Payne–Weinberger Inequality on Bounded Convex Domains

This module proves the sharp Payne–Weinberger Poincaré–Wirtinger inequality for `C¹` functions on
any nonempty, bounded, open convex domain `V ⊂ EuclideanSpace ℝ (Fin d)`:
$$\int_V \left(g(x) - \fint_V g\right)^2\,\mathrm{d}x
  \le \left(\frac{D}{\pi}\right)^2 \int_V \|\nabla g(x)\|^2\,\mathrm{d}x,$$
whenever `‖x - y‖ ≤ D` for all `x, y ∈ V`, and `g` is `C¹` on an open neighborhood `U ⊇ closure V`.

## Main declarations

* `ConvexPoincare.payne_weinberger_smooth_sub_average`: sharp `C¹` Payne–Weinberger inequality on
  bounded open convex sets in `EuclideanSpace ℝ (Fin d)` (`d ≥ 0`).
* `ConvexPoincare.payne_weinberger_smooth_sub_average_univ`: specialization for globally `C¹`
  functions `ContDiff ℝ 1 g`.

## References

* L. E. Payne and H. F. Weinberger, *An optimal Poincaré inequality for convex domains*,
  Arch. Rational Mech. Anal. 5 (1960), 286–292.
* M. Bebendorf, *A note on the Poincaré inequality for convex domains*,
  Arch. Math. 80 (2003), 394–398.
* Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, Nils Christian Stenseth, *Modeling the
  process of speciation using a multi-scale framework including error estimates*,
  arXiv:2102.04746 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ConvexPoincare

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. One-Dimensional Projection Intervals of Open Convex Sets -/

private lemma isOpen_image_inner_unit {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_open : IsOpen S)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    IsOpen ((fun x ↦ ⟪e, x⟫) '' S) := by
  rw [Metric.isOpen_iff]
  rintro t ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hS_open x hx
  refine ⟨r, hr, fun s hs ↦ ?_⟩
  have hmem : x + (s - ⟪e, x⟫) • e ∈ S := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he,
      mul_one]
    simpa [Real.dist_eq] using hs
  refine ⟨x + (s - ⟪e, x⟫) • e, hmem, ?_⟩
  dsimp only
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  ring

private lemma image_inner_unit_eq_Ioo {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_open : IsOpen S) (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    let I := (fun x ↦ ⟪e, x⟫) '' S
    sInf I < sSup I ∧ I = Ioo (sInf I) (sSup I) := by
  let I := (fun x ↦ ⟪e, x⟫) '' S
  have hI_open : IsOpen I := isOpen_image_inner_unit hS_open he
  have hI_conv : Convex ℝ I :=
    hS_conv.linear_image (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) e).toLinearMap
  have hI_bdd : Bornology.IsBounded I :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) e).lipschitzWith.isBounded_image hS_bdd
  have hI_ne : I.Nonempty := hS_ne.image _
  have hsub1 : I ⊆ Ioo (sInf I) (sSup I) := by
    have hsub : I ⊆ Icc (sInf I) (sSup I) :=
      fun t ht ↦ ⟨csInf_le hI_bdd.bddBelow ht, le_csSup hI_bdd.bddAbove ht⟩
    calc I = interior I := hI_open.interior_eq.symm
      _ ⊆ interior (Icc (sInf I) (sSup I)) := interior_mono hsub
      _ = Ioo (sInf I) (sSup I) := interior_Icc
  have hsub2 : Ioo (sInf I) (sSup I) ⊆ I := by
    rintro t ⟨ht1, ht2⟩
    obtain ⟨t₁, ht₁, hlt1⟩ := exists_lt_of_csInf_lt hI_ne ht1
    obtain ⟨t₂, ht₂, hlt2⟩ := exists_lt_of_lt_csSup hI_ne ht2
    exact hI_conv.ordConnected.out ht₁ ht₂ ⟨hlt1.le, hlt2.le⟩
  have heq : I = Ioo (sInf I) (sSup I) := Subset.antisymm hsub1 hsub2
  obtain ⟨t, ht⟩ := hI_ne
  have ht_mem := hsub1 ht
  exact ⟨ht_mem.1.trans ht_mem.2, heq⟩

private lemma sup_sub_inf_image_inner_le {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_ne : S.Nonempty)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    {D : ℝ} (hD : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) :
    let I := (fun x ↦ ⟪e, x⟫) '' S
    sSup I - sInf I ≤ D := by
  let I := (fun x ↦ ⟪e, x⟫) '' S
  have hI_ne : I.Nonempty := hS_ne.image _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, ht₁⟩ :=
    exists_lt_of_csInf_lt hI_ne (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨_, ⟨x₂, hx₂, rfl⟩, ht₂⟩ := exists_lt_of_lt_csSup hI_ne (sub_lt_self _ (half_pos hε))
  have hcs : ⟪e, x₂⟫ - ⟪e, x₁⟫ ≤ D := by
    rw [← inner_sub_right]
    calc ⟪e, x₂ - x₁⟫ ≤ ‖e‖ * ‖x₂ - x₁‖ := real_inner_le_norm _ _
      _ = ‖x₂ - x₁‖ := by rw [he, one_mul]
      _ ≤ D := hD x₂ hx₂ x₁ hx₁
  linarith

private lemma image_closure_inner_unit_eq_Icc {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_open : IsOpen S) (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    let I := (fun x ↦ ⟪e, x⟫) '' S
    (fun x ↦ ⟪e, x⟫) '' closure S = Icc (sInf I) (sSup I) := by
  let I := (fun x ↦ ⟪e, x⟫) '' S
  obtain ⟨hab, hI_eq⟩ := image_inner_unit_eq_Ioo hS_open hS_bdd hS_conv hS_ne he
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪e, x⟫ :=
    continuous_const.inner continuous_id
  have him_closed : IsClosed ((fun x ↦ ⟪e, x⟫) '' closure S) :=
    (hS_bdd.isCompact_closure.image hcont).isClosed
  have hcl_I : closure I = Icc (sInf I) (sSup I) := by
    conv_lhs => dsimp only [I]; rw [hI_eq, closure_Ioo hab.ne]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hmem : ⟪e, x⟫ ∈ closure I := hcont.continuousOn.image_closure (mem_image_of_mem _ hx)
    rwa [hcl_I] at hmem
  · have hsub : I ⊆ (fun x ↦ ⟪e, x⟫) '' closure S := Set.image_mono subset_closure
    have hcl_sub := him_closed.closure_subset_iff.2 hsub
    rwa [hcl_I] at hcl_sub

/-! ### 2. Hyperplane-Slice Fubini Identity and One-Needle Estimate -/

private lemma needle_slice_integral_eq {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_open : IsOpen S) (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Icc (sInf ((fun x ↦ ⟪e, x⟫) '' S))
      (sSup ((fun x ↦ ⟪e, x⟫) '' S)))) :
    let a := sInf ((fun x ↦ ⟪e, x⟫) '' S)
    let b := sSup ((fun x ↦ ⟪e, x⟫) '' S)
    let w : ℝ → ℝ≥0∞ := fun t ↦ volume {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin d)) + t • e ∈ S}
    ∫ x in S, H ⟪e, x⟫ = ∫ t in a..b, H t * (w t).toReal := by
  let a := sInf ((fun x ↦ ⟪e, x⟫) '' S)
  let b := sSup ((fun x ↦ ⟪e, x⟫) '' S)
  let w : ℝ → ℝ≥0∞ := fun t ↦ volume {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin d)) + t • e ∈ S}
  obtain ⟨hab, hI_eq⟩ := image_inner_unit_eq_Ioo hS_open hS_bdd hS_conv hS_ne he
  let eqv := TauCeti.orthogonalLineEquiv e he
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hpre_meas : MeasurableSet (eqv ⁻¹' S) :=
    (hS_open.preimage eqv.continuous).measurableSet
  have hpre_vol : (volume.prod volume) (eqv ⁻¹' S) < ⊤ := by
    rw [hmp.measure_preimage hS_meas.nullMeasurableSet]
    exact hS_bdd.measure_lt_top
  have h_eq1 : ∫ x in S, H ⟪e, x⟫ = ∫ q in eqv ⁻¹' S, H q.2 := by
    rw [← hmp.setIntegral_preimage_emb eqv.toHomeomorph.measurableEmbedding (fun x ↦ H ⟪e, x⟫) S]
    refine setIntegral_congr_fun hpre_meas fun q _ ↦ ?_
    rw [TauCeti.orthogonalLineEquiv_apply, TauCeti.inner_add_smul e he q.1 q.2]
  have hq_mem : ∀ {q : (ℝ ∙ e)ᗮ × ℝ}, q ∈ eqv ⁻¹' S → q.2 ∈ Icc a b := fun {q} hq ↦ by
    have hq_im : q.2 ∈ (fun x ↦ ⟪e, x⟫) '' S := by
      refine ⟨eqv q, hq, ?_⟩
      dsimp only
      rw [TauCeti.orthogonalLineEquiv_apply, TauCeti.inner_add_smul e he q.1 q.2]
    rw [hI_eq] at hq_im
    exact Ioo_subset_Icc_self hq_im
  obtain ⟨MH, hMH⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  have hint_prod : Integrable ((eqv ⁻¹' S).indicator fun q : (ℝ ∙ e)ᗮ × ℝ ↦ H q.2)
      (volume.prod volume) := by
    have hconst_int : IntegrableOn (fun _ : (ℝ ∙ e)ᗮ × ℝ ↦ MH) (eqv ⁻¹' S) (volume.prod volume) :=
      integrableOn_const hpre_vol.ne
    refine (hconst_int.integrable_indicator hpre_meas).mono' ?_ (.of_forall fun q ↦ ?_)
    · have hH_meas : AEStronglyMeasurable
          (fun q : (ℝ ∙ e)ᗮ × ℝ ↦ (Icc a b).indicator H q.2) (volume.prod volume) :=
        ((aestronglyMeasurable_indicator_iff measurableSet_Icc).2
          (hH.aestronglyMeasurable measurableSet_Icc)).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have heq_ind : ((eqv ⁻¹' S).indicator fun q : (ℝ ∙ e)ᗮ × ℝ ↦ H q.2) =
          (eqv ⁻¹' S).indicator fun q ↦ (Icc a b).indicator H q.2 := by
        ext q
        by_cases hq : q ∈ eqv ⁻¹' S
        · simp [indicator_of_mem, hq, hq_mem hq]
        · simp [indicator_of_notMem, hq]
      rw [heq_ind]
      exact (aestronglyMeasurable_indicator_iff hpre_meas).2
        (hH_meas.mono_measure Measure.restrict_le_self)
    · by_cases hq : q ∈ eqv ⁻¹' S
      · rw [indicator_of_mem hq, indicator_of_mem hq]
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hMH q.2 (hq_mem hq)
      · simp [indicator_of_notMem hq]
  have hprod_symm := MeasureTheory.integral_prod_symm
    ((eqv ⁻¹' S).indicator fun q : (ℝ ∙ e)ᗮ × ℝ ↦ H q.2) hint_prod
  dsimp only at hprod_symm ⊢
  rw [h_eq1, ← MeasureTheory.integral_indicator hpre_meas,
    show (volume : Measure ((ℝ ∙ e)ᗮ × ℝ)) = volume.prod volume from rfl, hprod_symm]
  have h_inner : ∀ t : ℝ,
      (∫ y : (ℝ ∙ e)ᗮ, (eqv ⁻¹' S).indicator (fun q : (ℝ ∙ e)ᗮ × ℝ ↦ H q.2) (y, t)) =
        (Ioo a b).indicator (fun s ↦ H s * (w s).toReal) t := fun t ↦ by
    let St : Set (ℝ ∙ e)ᗮ := {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin d)) + t • e ∈ S}
    have heq_f : (fun y : (ℝ ∙ e)ᗮ ↦
          (eqv ⁻¹' S).indicator (fun q : (ℝ ∙ e)ᗮ × ℝ ↦ H q.2) (y, t)) =
        St.indicator fun _ ↦ H t := by
      ext y
      by_cases hy : y ∈ St
      · have hy' : (y, t) ∈ eqv ⁻¹' S := by
          simpa [St, eqv, TauCeti.orthogonalLineEquiv_apply] using hy
        simp [indicator_of_mem hy, indicator_of_mem hy']
      · have hy' : (y, t) ∉ eqv ⁻¹' S := by
          simpa [St, eqv, TauCeti.orthogonalLineEquiv_apply] using hy
        simp [indicator_of_notMem hy, indicator_of_notMem hy']
    have hSt_meas : MeasurableSet St :=
      (hS_open.preimage (continuous_subtypeVal.add continuous_const)).measurableSet
    rw [heq_f, MeasureTheory.integral_indicator hSt_meas, setIntegral_const, smul_eq_mul,
      Measure.real_def]
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht, mul_comm]
    · have hempty : St = ∅ := by
        ext y
        simp only [St, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hy
        have him : t ∈ (fun x ↦ ⟪e, x⟫) '' S :=
          ⟨(y : EuclideanSpace ℝ (Fin d)) + t • e, hy, TauCeti.inner_add_smul e he y t⟩
        rw [hI_eq] at him
        exact ht him
      simp [hempty, indicator_of_notMem ht]
  simp_rw [h_inner]
  rw [MeasureTheory.integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le]

private lemma needle_cell_wirtinger_eps {d : ℕ}
    {S U K : Set (EuclideanSpace ℝ (Fin d))}
    (hS_open : IsOpen S) (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) (hU_open : IsOpen U) (hSK : closure S ⊆ K)
    {r₀ δ η₁ ε D M₀ M₁ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ < r₀)
    (hK_ball : ∀ x ∈ closure S, Metric.ball x r₀ ⊆ K) (hK_sub : K ⊆ U) (hK_conv : Convex ℝ K)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 1 g U)
    (hg_int : ∫ x in S, g x = 0)
    (hM₀ : ∀ x ∈ K, |g x| ≤ M₀) (hM₁ : ∀ x ∈ K, ‖∇ g x‖ ≤ M₁)
    (hUnif : ∀ x ∈ K, ∀ z ∈ K, ‖x - z‖ ≤ δ → ‖∇ g x - ∇ g z‖ ≤ η₁)
    (hD : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D)
    {p e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    (hcyl : ∀ x ∈ S, ‖x - p - ⟪e, x - p⟫ • e‖ ≤ δ)
    (hε1 : (2 * M₁ * δ) * (2 * M₀ + M₁ * δ) ≤ ε / 2)
    (hε2 : (D / Real.pi) ^ 2 * ((2 * M₁ + η₁) * η₁) ≤ ε / 2)
    (hM₁_nn : 0 ≤ M₁) (hη₁_nn : 0 ≤ η₁) :
    (∫ x in S, g x ^ 2) ≤ (D / Real.pi) ^ 2 * (∫ x in S, ‖∇ g x‖ ^ 2) + ε * volume.real S := by
  let I := (fun x ↦ ⟪e, x⟫) '' S
  let a := sInf I
  let b := sSup I
  obtain ⟨hab, hI_eq⟩ := image_inner_unit_eq_Ioo hS_open hS_bdd hS_conv hS_ne he
  have hba_le : b - a ≤ D := sup_sub_inf_image_inner_le hS_ne he hD
  let y₀ : EuclideanSpace ℝ (Fin d) := p - ⟪e, p⟫ • e
  let line : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ y₀ + t • e
  have hdist_pt : ∀ x ∈ closure S, ‖line ⟪e, x⟫ - x‖ ≤ δ := by
    have hcyl_cl : ∀ x ∈ closure S, ‖x - p - ⟪e, x - p⟫ • e‖ ≤ δ := by
      have hcont_fn : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - p - ⟪e, z - p⟫ • e‖ := by
        fun_prop
      exact (isClosed_le hcont_fn continuous_const).closure_subset_iff.2 hcyl
    intro x hx_cl
    have hid : line ⟪e, x⟫ - x = -(x - p - ⟪e, x - p⟫ • e) := by
      simp only [line, y₀, inner_sub_right, sub_smul]; abel
    rw [hid, norm_neg]
    exact hcyl_cl x hx_cl
  have hline_K : ∀ t ∈ Icc a b, line t ∈ K := by
    intro t ht
    rw [← image_closure_inner_unit_eq_Icc hS_open hS_bdd hS_conv hS_ne he] at ht
    obtain ⟨x, hx_cl, rfl⟩ := ht
    have hdist : dist (line ⟪e, x⟫) x < r₀ := by
      rw [dist_eq_norm]
      exact (hdist_pt x hx_cl).trans_lt hδ_le
    exact hK_ball x hx_cl (Metric.mem_ball.2 hdist)
  let γ : ℝ → ℝ := fun t ↦ g (line t)
  let γ' : ℝ → ℝ := fun t ↦ ⟪∇ g (line t), e⟫
  have hline_deriv : ∀ t : ℝ, HasDerivAt line e t := fun t ↦ by
    simpa [line] using ((hasDerivAt_id t).smul_const e).const_add y₀
  have hγ_deriv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t := fun t ht ↦ by
    have hdiff : DifferentiableAt ℝ g (line t) :=
      (hg.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds (hK_sub (hline_K t ht)))
    have hgrad : HasFDerivAt g
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ g (line t))) (line t) := by
      simpa using hdiff.hasGradientAt.hasFDerivAt
    rw [hasDerivAt_iff_hasFDerivAt]
    refine (hgrad.comp t (hline_deriv t).hasFDerivAt).congr_fderiv ?_
    ext
    simp [γ']
  have hg_grad_cont : ContinuousOn (fun x ↦ ∇ g x) U := by
    have hfd : ContinuousOn (fderiv ℝ g) U :=
      (hg.continuousOn_fderivWithin hU_open.uniqueDiffOn le_rfl).congr fun x hx ↦
        (fderivWithin_of_isOpen hU_open hx).symm
    let toVec := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    change ContinuousOn (fun x ↦ toVec (fderiv ℝ g x)) U
    exact toVec.continuous.comp_continuousOn hfd
  have hline_cont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hγ'_cont : ContinuousOn γ' (Icc a b) :=
    (hg_grad_cont.comp hline_cont.continuousOn fun t ht ↦ hK_sub (hline_K t ht)).inner
      continuousOn_const
  have hγ_cont : ContinuousOn γ (Icc a b) := fun t ht ↦
    (hγ_deriv t ht).continuousAt.continuousWithinAt
  let w : ℝ → ℝ≥0∞ := fun t ↦ volume {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin d)) + t • e ∈ S}
  have hw_lc : TauCeti.LogConcave w := by
    let T : (ℝ × (ℝ ∙ e)ᗮ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun q ↦ (q.2 : EuclideanSpace ℝ (Fin d)) + q.1 • e
        map_add' := fun q₁ q₂ ↦ by simp [add_smul]; abel
        map_smul' := fun c q ↦ by simp [smul_smul, smul_add]
        cont := (continuous_subtypeVal.comp continuous_snd).add
          (continuous_fst.smul continuous_const) }
    exact Convex.logConcave_measure_preimage_prodMk
      (fun θ hθ₀ hθ₁ ↦ TauCeti.hasPrekopaLeindler_volume (↥(ℝ ∙ e)ᗮ) hθ₀ hθ₁)
      (hS_open.preimage T.continuous).measurableSet (hS_conv.linear_preimage T.toLinearMap)
  have hw_pos : ∀ t ∈ Ioo a b, 0 < w t := fun t ht ↦
    TauCeti.volume_hyperplaneSection_pos e he (hS_open.interior_eq.symm ▸ (hI_eq ▸ ht))
  have hw_top : ∀ t ∈ Ioo a b, w t < ⊤ := fun t _ ↦
    Bornology.IsBounded.volume_hyperplaneSection_lt_top hS_bdd e t
  have hwirt := logConcave_sub_weightedAverage_wirtinger hab hw_lc hw_pos hw_top hγ_deriv hγ'_cont
  let mγ : ℝ := (∫ t in a..b, γ t * (w t).toReal) / ∫ t in a..b, (w t).toReal
  change (∫ t in a..b, (γ t - mγ) ^ 2 * (w t).toReal) ≤
    ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, γ' t ^ 2 * (w t).toReal at hwirt
  have hS_vol_pos : 0 < volume.real S :=
    ENNReal.toReal_pos (hS_open.measure_pos volume hS_ne).ne' hS_bdd.measure_lt_top.ne
  have hw_int_eq : ∫ t in a..b, (w t).toReal = volume.real S := by
    have h1 := needle_slice_integral_eq hS_open hS_bdd hS_conv hS_ne he (H := fun _ ↦ (1 : ℝ))
      continuousOn_const
    simpa [setIntegral_const, smul_eq_mul, mul_one] using h1.symm
  have hγ_int_eq : ∫ t in a..b, γ t * (w t).toReal = ∫ x in S, γ ⟪e, x⟫ :=
    (needle_slice_integral_eq hS_open hS_bdd hS_conv hS_ne he hγ_cont).symm
  have hγ_sq_eq :
      ∫ t in a..b, (γ t - mγ) ^ 2 * (w t).toReal = ∫ x in S, (γ ⟪e, x⟫ - mγ) ^ 2 :=
    (needle_slice_integral_eq hS_open hS_bdd hS_conv hS_ne he
      ((hγ_cont.sub continuousOn_const).pow 2)).symm
  have hγ'_sq_eq : ∫ t in a..b, γ' t ^ 2 * (w t).toReal = ∫ x in S, γ' ⟪e, x⟫ ^ 2 :=
    (needle_slice_integral_eq hS_open hS_bdd hS_conv hS_ne he (hγ'_cont.pow 2)).symm
  have hS_K : S ⊆ K := subset_closure.trans hSK
  have hdiff_pt : ∀ x ∈ S, |g x - γ ⟪e, x⟫| ≤ M₁ * δ := fun x hx ↦ by
    have hz_K : line ⟪e, x⟫ ∈ K := hline_K _ (Ioo_subset_Icc_self (hI_eq ▸ ⟨x, hx, rfl⟩))
    have hdiff_K : ∀ z ∈ K, DifferentiableAt ℝ g z := fun z hz ↦
      (hg.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds (hK_sub hz))
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := g) hdiff_K
      (fun z hz ↦ TauCeti.norm_gradient_eq_norm_fderiv g z ▸ hM₁ z hz)
      hK_conv hz_K (hS_K hx)
    rw [Real.norm_eq_abs, norm_sub_rev] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (hdist_pt x (subset_closure hx)) hM₁_nn)
  have hcl_U : closure S ⊆ U := hSK.trans hK_sub
  have hI_cl_eq : (fun x ↦ ⟪e, x⟫) '' closure S = Icc a b :=
    image_closure_inner_unit_eq_Icc hS_open hS_bdd hS_conv hS_ne he
  have hγ_comp_cont : ContinuousOn (fun x ↦ γ ⟪e, x⟫) (closure S) :=
    hγ_cont.comp (continuous_const.inner continuous_id).continuousOn fun x hx ↦
      hI_cl_eq ▸ mem_image_of_mem _ hx
  have hγ'_comp_cont : ContinuousOn (fun x ↦ γ' ⟪e, x⟫) (closure S) :=
    hγ'_cont.comp (continuous_const.inner continuous_id).continuousOn fun x hx ↦
      hI_cl_eq ▸ mem_image_of_mem _ hx
  have hint_g : IntegrableOn g S volume :=
    ((hg.continuousOn.mono hcl_U).integrableOn_compact hS_bdd.isCompact_closure).mono_set
      subset_closure
  have hint_γ : IntegrableOn (fun x ↦ γ ⟪e, x⟫) S volume :=
    (hγ_comp_cont.integrableOn_compact hS_bdd.isCompact_closure).mono_set subset_closure
  have hmγ_bound : |mγ| ≤ M₁ * δ := by
    have hmγ_eq : mγ = (∫ x in S, (γ ⟪e, x⟫ - g x)) / volume.real S := by
      dsimp only [mγ]
      rw [hw_int_eq, hγ_int_eq, integral_sub hint_γ hint_g, hg_int, sub_zero]
    have hnorm_sub : ∫ x in S, ‖γ ⟪e, x⟫ - g x‖ ≤ volume.real S * (M₁ * δ) := by
      have hconst : ∫ _ in S, (M₁ * δ) = volume.real S * (M₁ * δ) := by
        rw [setIntegral_const, smul_eq_mul]
      rw [← hconst]
      refine setIntegral_mono_on (hint_γ.sub hint_g).norm
        (integrableOn_const hS_bdd.measure_lt_top.ne) hS_open.measurableSet fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hdiff_pt x hx
    rw [hmγ_eq, abs_div, abs_of_pos hS_vol_pos, div_le_iff₀ hS_vol_pos]
    calc |∫ x in S, (γ ⟪e, x⟫ - g x)| = ‖∫ x in S, (γ ⟪e, x⟫ - g x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in S, ‖γ ⟪e, x⟫ - g x‖ := norm_integral_le_integral_norm _
      _ ≤ volume.real S * (M₁ * δ) := hnorm_sub
      _ = M₁ * δ * volume.real S := mul_comm _ _
  have hint_g2 : IntegrableOn (fun x ↦ g x ^ 2) S volume :=
    (((hg.continuousOn.mono hcl_U).pow 2).integrableOn_compact
      hS_bdd.isCompact_closure).mono_set subset_closure
  have hint_γ2 : IntegrableOn (fun x ↦ (γ ⟪e, x⟫ - mγ) ^ 2) S volume :=
    (((hγ_comp_cont.sub continuousOn_const).pow 2).integrableOn_compact
      hS_bdd.isCompact_closure).mono_set subset_closure
  have hLHS_diff :
      (∫ x in S, g x ^ 2) ≤ (∫ x in S, (γ ⟪e, x⟫ - mγ) ^ 2) + (ε / 2) * volume.real S := by
    have hconst : ∫ _ in S, (ε / 2) = (ε / 2) * volume.real S := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst, ← integral_add hint_γ2 (integrableOn_const hS_bdd.measure_lt_top.ne)]
    refine setIntegral_mono_on hint_g2 (hint_γ2.add (integrableOn_const hS_bdd.measure_lt_top.ne))
      hS_open.measurableSet fun x hx ↦ ?_
    have h1 : |g x - (γ ⟪e, x⟫ - mγ)| ≤ 2 * M₁ * δ := by
      have htri : |g x - (γ ⟪e, x⟫ - mγ)| ≤ |g x - γ ⟪e, x⟫| + |mγ| := by
        rw [show g x - (γ ⟪e, x⟫ - mγ) = (g x - γ ⟪e, x⟫) + mγ by ring]
        exact abs_add_le _ _
      linarith [hdiff_pt x hx, hmγ_bound]
    have h2 : |g x + (γ ⟪e, x⟫ - mγ)| ≤ 2 * M₀ + M₁ * δ := by
      have ht_mem : ⟪e, x⟫ ∈ Icc a b := Ioo_subset_Icc_self (hI_eq ▸ ⟨x, hx, rfl⟩)
      have hg_x : |g x| ≤ M₀ := hM₀ x (hS_K hx)
      have hg_line : |γ ⟪e, x⟫| ≤ M₀ := hM₀ (line ⟪e, x⟫) (hline_K _ ht_mem)
      have htri1 : |g x + (γ ⟪e, x⟫ - mγ)| ≤ |g x| + |γ ⟪e, x⟫ - mγ| := abs_add_le _ _
      have htri2 : |γ ⟪e, x⟫ - mγ| ≤ |γ ⟪e, x⟫| + |mγ| := abs_sub _ _
      linarith [hmγ_bound]
    have hprod : g x ^ 2 - (γ ⟪e, x⟫ - mγ) ^ 2 ≤ (2 * M₁ * δ) * (2 * M₀ + M₁ * δ) := by
      calc g x ^ 2 - (γ ⟪e, x⟫ - mγ) ^ 2
          = (g x - (γ ⟪e, x⟫ - mγ)) * (g x + (γ ⟪e, x⟫ - mγ)) := by ring
        _ ≤ |(g x - (γ ⟪e, x⟫ - mγ)) * (g x + (γ ⟪e, x⟫ - mγ))| := le_abs_self _
        _ = |g x - (γ ⟪e, x⟫ - mγ)| * |g x + (γ ⟪e, x⟫ - mγ)| := abs_mul _ _
        _ ≤ (2 * M₁ * δ) * (2 * M₀ + M₁ * δ) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hM₁_nn) hδ_pos.le)
    linarith [hε1]
  have hint_γ'2 : IntegrableOn (fun x ↦ γ' ⟪e, x⟫ ^ 2) S volume :=
    ((hγ'_comp_cont.pow 2).integrableOn_compact hS_bdd.isCompact_closure).mono_set subset_closure
  have hint_grad2 : IntegrableOn (fun x ↦ ‖∇ g x‖ ^ 2) S volume :=
    (((hg_grad_cont.norm.pow 2).mono hcl_U).integrableOn_compact
      hS_bdd.isCompact_closure).mono_set subset_closure
  have hRHS_diff :
      (∫ x in S, γ' ⟪e, x⟫ ^ 2) ≤ (∫ x in S, ‖∇ g x‖ ^ 2) + (2 * M₁ + η₁) * η₁ * volume.real S := by
    have hconst : ∫ _ in S, ((2 * M₁ + η₁) * η₁) = (2 * M₁ + η₁) * η₁ * volume.real S := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst, ← integral_add hint_grad2 (integrableOn_const hS_bdd.measure_lt_top.ne)]
    refine setIntegral_mono_on hint_γ'2
      (hint_grad2.add (integrableOn_const hS_bdd.measure_lt_top.ne))
      hS_open.measurableSet fun x hx ↦ ?_
    have hz_K : line ⟪e, x⟫ ∈ K := hline_K _ (Ioo_subset_Icc_self (hI_eq ▸ ⟨x, hx, rfl⟩))
    have hγ'_le : γ' ⟪e, x⟫ ^ 2 ≤ ‖∇ g (line ⟪e, x⟫)‖ ^ 2 := by
      have hcs : |γ' ⟪e, x⟫| ≤ ‖∇ g (line ⟪e, x⟫)‖ := by
        simpa [γ', he] using abs_real_inner_le_norm (∇ g (line ⟪e, x⟫)) e
      rw [← sq_abs (γ' ⟪e, x⟫)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hdiff_norm : ‖∇ g (line ⟪e, x⟫)‖ - ‖∇ g x‖ ≤ η₁ :=
      (norm_sub_norm_le _ _).trans
        (hUnif (line ⟪e, x⟫) hz_K x (hS_K hx) (hdist_pt x (subset_closure hx)))
    have hsum_norm : ‖∇ g (line ⟪e, x⟫)‖ + ‖∇ g x‖ ≤ 2 * M₁ := by
      linarith [hM₁ (line ⟪e, x⟫) hz_K, hM₁ x (hS_K hx)]
    have hsq_diff : ‖∇ g (line ⟪e, x⟫)‖ ^ 2 - ‖∇ g x‖ ^ 2 ≤ (2 * M₁ + η₁) * η₁ := by
      rcases le_total ‖∇ g (line ⟪e, x⟫)‖ ‖∇ g x‖ with hle | hle
      · have hnp : ‖∇ g (line ⟪e, x⟫)‖ ^ 2 - ‖∇ g x‖ ^ 2 ≤ 0 :=
          sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) hle 2)
        exact hnp.trans (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hM₁_nn) hη₁_nn) hη₁_nn)
      · calc ‖∇ g (line ⟪e, x⟫)‖ ^ 2 - ‖∇ g x‖ ^ 2
            = (‖∇ g (line ⟪e, x⟫)‖ - ‖∇ g x‖) * (‖∇ g (line ⟪e, x⟫)‖ + ‖∇ g x‖) := by ring
          _ ≤ η₁ * (2 * M₁) :=
            mul_le_mul hdiff_norm hsum_norm (add_nonneg (norm_nonneg _) (norm_nonneg _)) hη₁_nn
          _ ≤ (2 * M₁ + η₁) * η₁ := by nlinarith [sq_nonneg η₁]
    linarith [hγ'_le, hsq_diff]
  have hba_sq : ((b - a) / Real.pi) ^ 2 ≤ (D / Real.pi) ^ 2 := by
    have h1 : 0 ≤ (b - a) / Real.pi := div_nonneg (sub_nonneg.2 hab.le) Real.pi_pos.le
    have h2 : (b - a) / Real.pi ≤ D / Real.pi := div_le_div_of_nonneg_right hba_le Real.pi_pos.le
    exact pow_le_pow_left₀ h1 h2 2
  have hγ'_int_nn : 0 ≤ ∫ x in S, γ' ⟪e, x⟫ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hD_sq_nn : 0 ≤ (D / Real.pi) ^ 2 := sq_nonneg _
  rw [hγ_sq_eq, hγ'_sq_eq] at hwirt
  have hS_vol_nn : 0 ≤ volume.real S := measureReal_nonneg
  have h2 : ((b - a) / Real.pi) ^ 2 * (∫ x in S, γ' ⟪e, x⟫ ^ 2) ≤
      (D / Real.pi) ^ 2 * (∫ x in S, γ' ⟪e, x⟫ ^ 2) :=
    mul_le_mul_of_nonneg_right hba_sq hγ'_int_nn
  have h3 : (D / Real.pi) ^ 2 * (∫ x in S, γ' ⟪e, x⟫ ^ 2) ≤
      (D / Real.pi) ^ 2 * ((∫ x in S, ‖∇ g x‖ ^ 2) + (2 * M₁ + η₁) * η₁ * volume.real S) :=
    mul_le_mul_of_nonneg_left hRHS_diff hD_sq_nn
  have h4 : (D / Real.pi) ^ 2 * ((2 * M₁ + η₁) * η₁) * volume.real S ≤ (ε / 2) * volume.real S :=
    mul_le_mul_of_nonneg_right hε2 hS_vol_nn
  linarith

/-! ### 3. Main Smooth Payne–Weinberger Inequality for All Dimensions -/

private lemma payne_weinberger_smooth_dim_one
    {V U : Set (EuclideanSpace ℝ (Fin 1))}
    (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hV_conv : Convex ℝ V)
    (hV_ne : V.Nonempty) (hU_open : IsOpen U) (hVU : closure V ⊆ U)
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hg : ContDiffOn ℝ 1 g U)
    {D : ℝ} (hD : ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ D) :
    ∫ x in V, (g x - ⨍ y in V, g y) ^ 2 ≤ (D / Real.pi) ^ 2 * ∫ x in V, ‖∇ g x‖ ^ 2 := by
  let ψ : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      invFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun x ↦ by
        change |x 0| = ‖x‖
        rw [EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] }
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hψ_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ψ x = ⟪e₀, x⟫ := fun x ↦ by
    change x 0 = ⟪e₀, x⟫
    simp [e₀, PiLp.inner_apply]
  have hψ_symm : ∀ t : ℝ, ψ.symm t = t • e₀ := fun t ↦ by
    change WithLp.toLp 2 (fun _ : Fin 1 ↦ t) = t • e₀
    ext i; fin_cases i; simp [e₀]
  have hI_eq : ψ '' V = (fun x ↦ ⟪e₀, x⟫) '' V := by
    ext t; simp [hψ_eq]
  let I := (fun x ↦ ⟪e₀, x⟫) '' V
  let a := sInf I
  let b := sSup I
  obtain ⟨hab, hI_oo⟩ := image_inner_unit_eq_Ioo hV_open hV_bdd hV_conv hV_ne he₀
  have hba_le : b - a ≤ D := sup_sub_inf_image_inner_le hV_ne he₀ hD
  have hIcc_eq : ψ '' closure V = Icc a b := by
    simpa [hψ_eq] using image_closure_inner_unit_eq_Icc hV_open hV_bdd hV_conv hV_ne he₀
  have hsubU : ∀ t ∈ Icc a b, ψ.symm t ∈ U := by
    intro t ht
    rw [← hIcc_eq] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    simpa using hVU hx
  let h : ℝ → ℝ := fun t ↦ g (ψ.symm t)
  have hh_c1 : ContDiffOn ℝ 1 h (Icc a b) :=
    hg.comp ψ.symm.toContinuousLinearEquiv.contDiff.contDiffOn fun t ht ↦ hsubU t ht
  have hwirt := TauCeti.integral_sub_average_sq_le_wirtinger_of_contDiffOn hab hh_c1
  have hmp := ψ.measurePreserving
  have hV_eq_pre : V = ψ ⁻¹' Ioo a b := by
    ext x
    rw [mem_preimage, ← hI_oo, ← hI_eq]
    exact ⟨fun hx ↦ mem_image_of_mem _ hx, fun ⟨y, hy, hyx⟩ ↦ ψ.injective hyx ▸ hy⟩
  have hmean_eq : (⨍ y in uIoc a b, h y) = ⨍ y in V, g y := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, uIoc_of_le hab.le]
    have hV_vol_eq : volume.real V = volume.real (Ioc a b) := by
      rw [hV_eq_pre, Measure.real_def, Measure.real_def,
        hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo, Real.volume_Ioc]
    have hint_eq : ∫ y in Ioc a b, h y = ∫ x in V, g x := by
      rw [integral_Ioc_eq_integral_Ioo, hV_eq_pre,
        ← hmp.setIntegral_preimage_emb ψ.toHomeomorph.measurableEmbedding h (Ioo a b)]
      refine setIntegral_congr_fun (hV_eq_pre ▸ hV_open.measurableSet) fun x _ ↦ ?_
      simp [h]
    rw [hV_vol_eq, hint_eq]
  have hLHS_eq :
      ∫ t in a..b, (h t - ⨍ y in uIoc a b, h y) ^ 2 = ∫ x in V, (g x - ⨍ y in V, g y) ^ 2 := by
    rw [hmean_eq, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    have hpre := (hmp.setIntegral_preimage_emb ψ.toHomeomorph.measurableEmbedding
      (fun t ↦ (h t - ⨍ y in V, g y) ^ 2) (Ioo a b)).symm
    rw [← hV_eq_pre] at hpre
    rw [hpre]
    refine setIntegral_congr_fun hV_open.measurableSet fun x _ ↦ ?_
    simp [h]
  have hRHS_eq : ∫ t in a..b, deriv h t ^ 2 = ∫ x in V, ‖∇ g x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    have hpre := (hmp.setIntegral_preimage_emb ψ.toHomeomorph.measurableEmbedding
      (fun t ↦ deriv h t ^ 2) (Ioo a b)).symm
    rw [← hV_eq_pre] at hpre
    rw [hpre]
    refine setIntegral_congr_fun hV_open.measurableSet fun x hx ↦ ?_
    have hxU : x ∈ U := hVU (subset_closure hx)
    have hdiff : DifferentiableAt ℝ g x :=
      (hg.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hxU)
    have hline : HasDerivAt ψ.symm e₀ (ψ x) := by
      rw [show (ψ.symm : ℝ → EuclideanSpace ℝ (Fin 1)) = fun t ↦ t • e₀ from funext hψ_symm]
      simpa using (hasDerivAt_id (ψ x)).smul_const e₀
    have hcomp : HasDerivAt h ⟪∇ g x, e₀⟫ (ψ x) := by
      have hgrad : HasFDerivAt g (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (∇ g x))
          (ψ.symm (ψ x)) := by
        simpa using hdiff.hasGradientAt.hasFDerivAt
      rw [hasDerivAt_iff_hasFDerivAt]
      refine (hgrad.comp (ψ x) hline.hasFDerivAt).congr_fderiv ?_
      ext
      simp
    have hderiv_eq : deriv h (ψ x) = ∇ g x 0 := by
      rw [hcomp.deriv, real_inner_comm, ← hψ_eq (∇ g x)]
      rfl
    have hnorm_eq : ‖∇ g x‖ ^ 2 = (∇ g x 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hderiv_eq, hnorm_eq]
  have hba_sq : ((b - a) / Real.pi) ^ 2 ≤ (D / Real.pi) ^ 2 := by
    have h1 : 0 ≤ (b - a) / Real.pi := div_nonneg (sub_nonneg.2 hab.le) Real.pi_pos.le
    have h2 : (b - a) / Real.pi ≤ D / Real.pi := div_le_div_of_nonneg_right hba_le Real.pi_pos.le
    exact pow_le_pow_left₀ h1 h2 2
  have hRHS_nn : 0 ≤ ∫ x in V, ‖∇ g x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hLHS_eq, hRHS_eq] at hwirt
  exact hwirt.trans (mul_le_mul_of_nonneg_right hba_sq hRHS_nn)

/-- **Smooth Payne–Weinberger Poincaré–Wirtinger inequality** on any bounded open convex domain
`V ⊂ EuclideanSpace ℝ (Fin d)` (`d ≥ 0`) whose closure is contained in an open domain `U` on
which `g` is `C¹`:
$$\int_V \left(g(x) - \fint_V g\right)^2\,\mathrm{d}x
  \le \left(\frac{D}{\pi}\right)^2 \int_V \|\nabla g(x)\|^2\,\mathrm{d}x$$
whenever `‖x - y‖ ≤ D` for all `x, y ∈ V`. -/
theorem payne_weinberger_smooth_sub_average {d : ℕ}
    {V U : Set (EuclideanSpace ℝ (Fin d))}
    (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hV_conv : Convex ℝ V)
    (hU_open : IsOpen U) (hVU : closure V ⊆ U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 1 g U)
    {D : ℝ} (hD : ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ D) :
    ∫ x in V, (g x - ⨍ y in V, g y) ^ 2 ≤ (D / Real.pi) ^ 2 * ∫ x in V, ‖∇ g x‖ ^ 2 := by
  rcases V.eq_empty_or_nonempty with rfl | hV_ne
  · simp
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨x₀, hx₀⟩ := hV_ne
    have hV_vol_pos : 0 < volume.real V :=
      ENNReal.toReal_pos (hV_open.measure_pos volume ⟨x₀, hx₀⟩).ne' hV_bdd.measure_lt_top.ne
    have hconst : EqOn g (fun _ ↦ g x₀) V := fun y _ ↦ congrArg g (Subsingleton.elim y x₀)
    have havg : ⨍ y in V, g y = g x₀ := by
      rw [setAverage_eq, setIntegral_congr_fun hV_open.measurableSet hconst, setIntegral_const,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hV_vol_pos.ne', one_mul]
    have hzero : ∫ x in V, (g x - ⨍ y in V, g y) ^ 2 = 0 := by
      rw [setIntegral_congr_fun hV_open.measurableSet fun x hx ↦ by
        rw [havg, hconst hx, sub_self, zero_pow two_ne_zero]]
      simp
    rw [hzero]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  by_cases hd1 : d = 1
  · subst hd1
    exact payne_weinberger_smooth_dim_one hV_open hV_bdd hV_conv hV_ne hU_open hVU hg hD
  have hd2 : 2 ≤ d := by omega
  let m : ℝ := ⨍ y in V, g y
  let g₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ g x - m
  have hg₀ : ContDiffOn ℝ 1 g₀ U := hg.sub contDiffOn_const
  have hgrad_eq : ∀ x ∈ U, ∇ g₀ x = ∇ g x := fun x hx ↦ by
    have hdiff : DifferentiableAt ℝ g x :=
      (hg.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hx)
    exact HasGradientAt.gradient (hdiff.hasGradientAt.sub_const m)
  have hV_vol_pos : 0 < volume.real V :=
    ENNReal.toReal_pos (hV_open.measure_pos volume hV_ne).ne' hV_bdd.measure_lt_top.ne
  have hint_g : IntegrableOn g V volume :=
    ((hg.continuousOn.mono hVU).integrableOn_compact hV_bdd.isCompact_closure).mono_set
      subset_closure
  have hint_g₀ : IntegrableOn g₀ V volume :=
    hint_g.sub (integrableOn_const hV_bdd.measure_lt_top.ne)
  have hV_int_g₀ : ∫ x in V, g₀ x = 0 := by
    rw [show g₀ = fun x ↦ g x - m from rfl, integral_sub hint_g
      (integrableOn_const hV_bdd.measure_lt_top.ne), setIntegral_const, smul_eq_mul]
    have hm_eq : m = (volume.real V)⁻¹ * ∫ x in V, g x := by
      simp [m, setAverage_eq, smul_eq_mul]
    rw [hm_eq, ← mul_assoc, mul_inv_cancel₀ hV_vol_pos.ne', one_mul, sub_self]
  have hLHS_eq : ∫ x in V, g₀ x ^ 2 = ∫ x in V, (g x - m) ^ 2 := rfl
  have hRHS_eq : ∫ x in V, ‖∇ g₀ x‖ ^ 2 = ∫ x in V, ‖∇ g x‖ ^ 2 := by
    refine setIntegral_congr_fun hV_open.measurableSet fun x hx ↦ ?_
    rw [hgrad_eq x (hVU (subset_closure hx))]
  rw [← hLHS_eq, ← hRHS_eq]
  refine le_of_forall_pos_le_add fun ε_tot hε_tot ↦ ?_
  let ε : ℝ := ε_tot / (volume.real V + 1)
  have hε_pos : 0 < ε := div_pos hε_tot (by linarith)
  have hε_vol : ε * volume.real V ≤ ε_tot := by
    calc ε * volume.real V
        ≤ ε * (volume.real V + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
      _ = ε_tot := div_mul_cancel₀ ε_tot (by positivity)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    hV_bdd.isCompact_closure.exists_cthickening_subset_open hU_open hVU
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.cthickening r₀ (closure V)
  have hK_cpt : IsCompact K := hV_bdd.isCompact_closure.cthickening
  have hK_conv : Convex ℝ K := hV_conv.closure.cthickening r₀
  have hK_sub : K ⊆ U := hr₀_sub
  have hVK : closure V ⊆ K := Metric.self_subset_cthickening (closure V)
  have hK_ball : ∀ x ∈ closure V, Metric.ball x r₀ ⊆ K := fun x hx ↦
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_cthickening hx r₀)
  have hg₀_grad_cont : ContinuousOn (fun x ↦ ∇ g₀ x) U := by
    have hfd : ContinuousOn (fderiv ℝ g₀) U := by
      have hfw := hg₀.continuousOn_fderivWithin hU_open.uniqueDiffOn le_rfl
      exact hfw.congr fun x hx ↦ (fderivWithin_of_isOpen hU_open hx).symm
    have hfun : (fun x ↦ ∇ g₀ x) = fun x ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ g₀ x) := rfl
    rw [hfun]
    let toVec := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    exact toVec.continuous.comp_continuousOn hfd
  obtain ⟨M₀', hM₀'⟩ := hK_cpt.exists_bound_of_continuousOn (hg₀.continuousOn.mono hK_sub)
  obtain ⟨M₁', hM₁'⟩ := hK_cpt.exists_bound_of_continuousOn (hg₀_grad_cont.mono hK_sub)
  let M₀ : ℝ := max M₀' 0
  let M₁ : ℝ := max M₁' 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hM₀ : ∀ x ∈ K, |g₀ x| ≤ M₀ := fun x hx ↦ (hM₀' x hx).trans (le_max_left _ _)
  have hM₁ : ∀ x ∈ K, ‖∇ g₀ x‖ ≤ M₁ := fun x hx ↦ (hM₁' x hx).trans (le_max_left _ _)
  let η₁ : ℝ := min 1 (ε / (2 * (((D / Real.pi) ^ 2 + 1) * (2 * M₁ + 1))))
  have hη₁_pos : 0 < η₁ := lt_min zero_lt_one (div_pos hε_pos (by positivity))
  have hη₁_le : η₁ ≤ 1 := min_le_left _ _
  have hε2 : (D / Real.pi) ^ 2 * ((2 * M₁ + η₁) * η₁) ≤ ε / 2 := by
    have h1 : (D / Real.pi) ^ 2 ≤ (D / Real.pi) ^ 2 + 1 := by linarith
    have h2 : 2 * M₁ + η₁ ≤ 2 * M₁ + 1 := by linarith
    have h3 : η₁ ≤ ε / (2 * (((D / Real.pi) ^ 2 + 1) * (2 * M₁ + 1))) := min_le_right _ _
    have h4 : (((D / Real.pi) ^ 2 + 1) * (2 * M₁ + 1)) * η₁ ≤ ε / 2 := by
      calc (((D / Real.pi) ^ 2 + 1) * (2 * M₁ + 1)) * η₁
          ≤ (((D / Real.pi) ^ 2 + 1) * (2 * M₁ + 1)) *
              (ε / (2 * (((D / Real.pi) ^ 2 + 1) * (2 * M₁ + 1)))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ε / 2 := by field_simp
    calc (D / Real.pi) ^ 2 * ((2 * M₁ + η₁) * η₁)
        ≤ ((D / Real.pi) ^ 2 + 1) * ((2 * M₁ + 1) * η₁) := by gcongr
      _ = (((D / Real.pi) ^ 2 + 1) * (2 * M₁ + 1)) * η₁ := by ring
      _ ≤ ε / 2 := h4
  have hUnifCont : UniformContinuousOn (fun x ↦ ∇ g₀ x) K :=
    hK_cpt.uniformContinuousOn_of_continuous (hg₀_grad_cont.mono hK_sub)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.1 hUnifCont η₁ hη₁_pos
  let δ : ℝ := min (min (r₀ / 2) (δ₁ / 2))
    (min 1 (ε / (2 * ((2 * M₁ + 1) * (2 * M₀ + M₁ + 1)))))
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hr₀_pos) (half_pos hδ₁_pos))
    (lt_min zero_lt_one (div_pos hε_pos (by positivity)))
  have hδ_lt_r₀ : δ < r₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀_pos)
  have hδ_lt_δ₁ : δ < δ₁ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁_pos)
  have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hUnif : ∀ x ∈ K, ∀ z ∈ K, ‖x - z‖ ≤ δ → ‖∇ g₀ x - ∇ g₀ z‖ ≤ η₁ := fun x hx z hz hxz ↦ by
    have hlt : dist x z < δ₁ := by rw [dist_eq_norm]; exact hxz.trans_lt hδ_lt_δ₁
    have hdist := (hδ₁ x hx z hz hlt).le
    rwa [dist_eq_norm] at hdist
  have hε1 : (2 * M₁ * δ) * (2 * M₀ + M₁ * δ) ≤ ε / 2 := by
    have hδ_eps : δ ≤ ε / (2 * ((2 * M₁ + 1) * (2 * M₀ + M₁ + 1))) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1 : 2 * M₁ ≤ 2 * M₁ + 1 := by linarith
    have h2 : 2 * M₀ + M₁ * δ ≤ 2 * M₀ + M₁ + 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hδ_le_one hM₁_nn]
    calc (2 * M₁ * δ) * (2 * M₀ + M₁ * δ)
        ≤ ((2 * M₁ + 1) * (2 * M₀ + M₁ + 1)) * δ := by
          have := mul_le_mul h1 h2 (by positivity) (by positivity)
          nlinarith [hδ_pos.le]
      _ ≤ ((2 * M₁ + 1) * (2 * M₀ + M₁ + 1)) *
            (ε / (2 * ((2 * M₁ + 1) * (2 * M₀ + M₁ + 1)))) :=
          mul_le_mul_of_nonneg_left hδ_eps (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : 0 < (2 * M₁ + 1) * (2 * M₀ + M₁ + 1)).ne']
  obtain ⟨ι, hFin, _, S, hSV, hS_open, hS_bdd, hS_conv, hS_ne, hS_int, hS_pw, hV_null, hS_cyl⟩ :=
    exists_convex_needle_partition hd2 hV_open hV_bdd hV_conv hV_ne hint_g₀ hV_int_g₀ hδ_pos
  have hcell : ∀ k : ι,
      (∫ x in S k, g₀ x ^ 2) ≤
        (D / Real.pi) ^ 2 * (∫ x in S k, ‖∇ g₀ x‖ ^ 2) + ε * volume.real (S k) := fun k ↦ by
    obtain ⟨p, e, he, hcyl⟩ := hS_cyl k
    have hSK : closure (S k) ⊆ K := (closure_mono (hSV k)).trans hVK
    have hSk_ball : ∀ x ∈ closure (S k), Metric.ball x r₀ ⊆ K := fun x hx ↦
      hK_ball x (closure_mono (hSV k) hx)
    have hSk_D : ∀ x ∈ S k, ∀ y ∈ S k, ‖x - y‖ ≤ D := fun x hx y hy ↦ hD x (hSV k hx) y (hSV k hy)
    exact needle_cell_wirtinger_eps (hS_open k) (hS_bdd k) (hS_conv k) (hS_ne k) hU_open hSK
      hδ_pos hδ_lt_r₀ hSk_ball hK_sub hK_conv hg₀ (hS_int k) hM₀ hM₁ hUnif hSk_D he hcyl
      hε1 hε2 hM₁_nn hη₁_pos.le
  have hUnion_ae : (⋃ k : ι, S k) =ᵐ[volume] V := by
    rw [ae_eq_set]
    exact ⟨by rw [sdiff_eq_empty.mpr (iUnion_subset hSV), measure_empty], hV_null⟩
  have hsum_g₀ : ∫ x in V, g₀ x ^ 2 = ∑ k : ι, ∫ x in S k, g₀ x ^ 2 := by
    have hint_V : IntegrableOn (fun x ↦ g₀ x ^ 2) V volume :=
      (((hg₀.continuousOn.mono hVU).pow 2).integrableOn_compact hV_bdd.isCompact_closure).mono_set
        subset_closure
    rw [← Measure.restrict_congr_set hUnion_ae]
    exact integral_iUnion_fintype (fun k ↦ (hS_open k).measurableSet) hS_pw
      fun k ↦ hint_V.mono_set (hSV k)
  have hsum_grad : ∫ x in V, ‖∇ g₀ x‖ ^ 2 = ∑ k : ι, ∫ x in S k, ‖∇ g₀ x‖ ^ 2 := by
    have hint_V : IntegrableOn (fun x ↦ ‖∇ g₀ x‖ ^ 2) V volume :=
      (((hg₀_grad_cont.norm.pow 2).mono hVU).integrableOn_compact
        hV_bdd.isCompact_closure).mono_set subset_closure
    rw [← Measure.restrict_congr_set hUnion_ae]
    exact integral_iUnion_fintype (fun k ↦ (hS_open k).measurableSet) hS_pw
      fun k ↦ hint_V.mono_set (hSV k)
  have hsum_vol : volume.real V = ∑ k : ι, volume.real (S k) := by
    have hint_V : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) V volume :=
      integrableOn_const hV_bdd.measure_lt_top.ne
    have h1 : ∫ _ in V, (1 : ℝ) = ∑ k : ι, ∫ _ in S k, (1 : ℝ) := by
      rw [← Measure.restrict_congr_set hUnion_ae]
      exact integral_iUnion_fintype (fun k ↦ (hS_open k).measurableSet) hS_pw
        fun k ↦ hint_V.mono_set (hSV k)
    simpa [setIntegral_const, smul_eq_mul, mul_one] using h1
  calc (∫ x in V, g₀ x ^ 2)
      = ∑ k : ι, ∫ x in S k, g₀ x ^ 2 := hsum_g₀
    _ ≤ ∑ k : ι, ((D / Real.pi) ^ 2 * (∫ x in S k, ‖∇ g₀ x‖ ^ 2) + ε * volume.real (S k)) :=
        Finset.sum_le_sum fun k _ ↦ hcell k
    _ = (D / Real.pi) ^ 2 * (∑ k : ι, ∫ x in S k, ‖∇ g₀ x‖ ^ 2) +
          ε * ∑ k : ι, volume.real (S k) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (D / Real.pi) ^ 2 * (∫ x in V, ‖∇ g₀ x‖ ^ 2) + ε * volume.real V := by
        rw [← hsum_grad, ← hsum_vol]
    _ ≤ (D / Real.pi) ^ 2 * (∫ x in V, ‖∇ g₀ x‖ ^ 2) + ε_tot := by linarith [hε_vol]

/-- Specialization of `ConvexPoincare.payne_weinberger_smooth_sub_average` to globally `C¹`
functions `ContDiff ℝ 1 g`. -/
theorem payne_weinberger_smooth_sub_average_univ {d : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hV_conv : Convex ℝ V)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g)
    {D : ℝ} (hD : ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ D) :
    ∫ x in V, (g x - ⨍ y in V, g y) ^ 2 ≤ (D / Real.pi) ^ 2 * ∫ x in V, ‖∇ g x‖ ^ 2 :=
  payne_weinberger_smooth_sub_average hV_open hV_bdd hV_conv isOpen_univ (subset_univ _)
    hg.contDiffOn hD

end ConvexPoincare
