module

public import PaperLib.Analysis.PDE.QuasilinearEvolution.Defs
public import PaperLib.Analysis.PDE.QuasilinearEvolution.BallSteklov
public import PaperLib.Analysis.PDE.QuasilinearEvolution.LinearEvolutionY

import PaperLib.Analysis.PDE.QuasilinearEvolution.LinearEvolutionX
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kato's Local Existence Theorem on Admissible Hilbert Scales

Establishes Kato's local existence theorem for autonomous quasilinear evolution equations
$$
  \frac{d}{dt}(\iota u)(t) + A_Y(u(t))\,u(t) = \iota(f(u(t))), \qquad u(0) = u_0,
$$
on an admissible Hilbert-space scale $\iota : Y \hookrightarrow X$ with topological isomorphism
$S : Y \simeq_L X$ (without separability assumptions on `X` or `Y`) via Picard iteration on a
closed `S`-ball, uniform contraction in $C([0, \tau]; X)$, weak-compactness limit extraction in
`Y`, and a Fubini-based Duhamel-to-classical upgrade. All declarations are proved under standard
Lean axioms.

## Main declarations

* `PaperLib.QuasilinearEvolution.integrableOn_katoLinearEvoY_apply`: Bochner integrability of
  `s ↦ katoLinearEvoY ... t s (g s)` on `Set.Ioc 0 t` for bounded `AEStronglyMeasurable` `g`.
* `PaperLib.QuasilinearEvolution.kato_local_existence_in_S_ball`: uniform local existence on a
  positive horizon `τ > 0` for all initial data `‖u₀‖ ≤ r`, returning a trajectory `u` in a closed
  `S`-ball solving the quasilinear Cauchy problem on `lifespanIco (ENNReal.ofReal τ)` together with
  strong `Y`-continuity and the variation-of-constants Duhamel formula on `Set.Icc 0 τ`.
* `PaperLib.QuasilinearEvolution.kato_local_existence`: clean local existence corollary on
  `lifespanIco (ENNReal.ofReal τ)`.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped Topology NNReal ENNReal
open Filter MeasureTheory Set

open QuasilinearEvolution

namespace PaperLib.QuasilinearEvolution

open TauCeti.Semigroups

/-! ### 1. Bochner measurability and integrability for `katoLinearEvoY` -/

section Integrability

private lemma aestronglyMeasurable_strongCont_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set ℝ} (hK : MeasurableSet K) (L : ℝ → E →L[ℝ] E)
    (hL : ∀ y : E, ContinuousOn (fun s ↦ L s y) K) {w : ℝ → E}
    (hw : AEStronglyMeasurable w (volume.restrict K)) :
    AEStronglyMeasurable (fun s ↦ L s (w s)) (volume.restrict K) := by
  let μ := volume.restrict K
  have hs_asm : ∀ s : SimpleFunc ℝ E, AEStronglyMeasurable (fun r ↦ L r (s r)) μ := fun s ↦ by
    let g : E → ℝ → E := fun c ↦ (s ⁻¹' {c}).indicator (fun r ↦ L r c)
    have hsum : AEStronglyMeasurable (∑ c ∈ s.range, g c) μ :=
      Finset.sum_induction g (fun f ↦ AEStronglyMeasurable f μ)
        (fun _ _ ha hb ↦ ha.add hb) aestronglyMeasurable_zero fun c _ ↦
        ((hL c).aestronglyMeasurable hK).indicator (s.measurableSet_fiber c)
    refine hsum.congr (Eventually.of_forall fun r ↦ ?_)
    simp only [Finset.sum_apply, g]
    rw [Finset.sum_eq_single (s r)]
    · simp
    · intro c _ hc; simp [hc.symm]
    · intro hnot; exact absurd (s.mem_range_self r) hnot
  have hlim : AEStronglyMeasurable (fun r ↦ L r (hw.mk w r)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hs_asm (hw.stronglyMeasurable_mk.approx n))
      (Eventually.of_forall fun r ↦
        ((L r).continuous.tendsto _).comp (hw.stronglyMeasurable_mk.tendsto_approx r))
  exact hlim.congr (hw.ae_eq_mk.mono fun r hr ↦ by dsimp only; rw [hr])

private lemma continuousOn_katoLinearEvoY_Icc_right {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)
    {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T)) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (y : Y) :
    ContinuousOn (fun s ↦ katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s y)
      (Set.Icc 0 T) := by
  refine ((continuousOn_katoLinearEvoY_apply hι_inj hι_dense d hT hv_ball hv_cont y).comp
    (continuous_const.prodMk (continuous_const.min continuous_id)).continuousOn
    (s := Set.Icc 0 T) fun s hs ↦ ⟨le_min ht0 hs.1, min_le_left t s, htT⟩).congr fun s _ ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rcases le_or_gt s t with hst | hts
  · rw [min_eq_right hst]
  · rw [min_eq_left hts.le, katoLinearEvoY_of_le hι_inj hι_dense d hT hv_ball hv_cont hts.le,
      katoLinearEvoY_self_apply, one_apply_eq_self]

/-- For `0 ≤ t ≤ T`, any bounded `AEStronglyMeasurable` curve `g : ℝ → Y` on `Set.Ioc 0 t`
yields a Bochner integrable map `s ↦ katoLinearEvoY ... t s (g s)` on `Set.Ioc 0 t`, without
separability hypotheses on `X` or `Y`. -/
theorem integrableOn_katoLinearEvoY_apply {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)
    {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {g : ℝ → Y} (hg_asm : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 t)))
    {M : ℝ} (hg_bd : ∀ s ∈ Set.Ioc 0 t, ‖g s‖ ≤ M) :
    IntegrableOn (fun s ↦ katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s (g s))
      (Set.Ioc 0 t) volume := by
  have hsub : Set.Ioc 0 t ⊆ Set.Icc 0 T :=
    (Set.Ioc_subset_Ioc_right htT).trans Set.Ioc_subset_Icc_self
  have h_asm : AEStronglyMeasurable
      (fun s ↦ katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s (g s))
      (volume.restrict (Set.Ioc 0 t)) :=
    aestronglyMeasurable_strongCont_apply measurableSet_Ioc
      (fun s ↦ katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s)
      (fun y ↦ (continuousOn_katoLinearEvoY_Icc_right hι_inj hι_dense d hT hv_ball hv_cont ht0 htT
        y).mono hsub) hg_asm
  let C : ℝ := ‖(S.symm : X →L[ℝ] Y)‖ * ‖(S : Y →L[ℝ] X)‖ *
    Real.exp ((d.ω + d.boundB) * T) * max M 0
  refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' h_asm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have h_op : ‖katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s‖ ≤
      ‖(S.symm : X →L[ℝ] Y)‖ * ‖(S : Y →L[ℝ] X)‖ * Real.exp ((d.ω + d.boundB) * T) :=
    (norm_katoLinearEvoY_le hι_inj hι_dense d hT hv_ball hv_cont hs.1.le hs.2 htT).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [hs.1]) (add_nonneg d.ω_nonneg d.boundB_nonneg)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  exact ((katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s).le_opNorm _).trans
    (mul_le_mul h_op ((hg_bd s hs).trans (le_max_left _ _)) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)))

private lemma aestronglyMeasurable_comp_f_Icc {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι)
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    (hA4 : IsBiscaleLipschitz ι f) {T : ℝ} (hT : 0 < T)
    {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T)) :
    AEStronglyMeasurable (fun s ↦ f (v s)) (volume.restrict (Set.Icc 0 T)) :=
  hA4.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_of_weak_continuousOn_Icc hT.le
    (weak_continuousOn_of_norm_bdd_of_continuousOn_map hι_inj
      (fun t ht ↦ d.R_spec (v t) (hv_ball t ht)) hv_cont))

private lemma integrableOn_katoLinearEvoY_comp_f {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    (hA4 : IsBiscaleLipschitz ι f) {T : ℝ} (hT : 0 < T)
    {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T)) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntegrableOn (fun s ↦ katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s (f (v s)))
      (Set.Ioc 0 t) volume :=
  integrableOn_katoLinearEvoY_apply hι_inj hι_dense d hT hv_ball hv_cont ht0 htT
    ((aestronglyMeasurable_comp_f_Icc hι_inj d hA4 hT hv_ball hv_cont).mono_measure
      (Measure.restrict_mono ((Set.Ioc_subset_Ioc_right htT).trans Set.Ioc_subset_Icc_self) le_rfl))
    fun s hs ↦ d.f_norm_le (v s) (hv_ball s ⟨hs.1.le, hs.2.trans htT⟩)

end Integrability

/-! ### 2. Picard iteration map: continuity, `S`-ball invariance, and contraction -/

section PicardMap

private def katoPicardMap {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)
    (u₀ : Y) {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T)) (t : ℝ) : Y :=
  katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t 0 u₀ +
    ∫ s in Set.Ioc 0 t, katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s (f (v s))

private lemma katoPicardMap_zero {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)
    (u₀ : Y) {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T)) :
    katoPicardMap hι_inj hι_dense d hT u₀ hv_ball hv_cont 0 = u₀ := by
  simp [katoPicardMap]

private lemma continuousOn_katoPicardMap {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    (hA4 : IsBiscaleLipschitz ι f) {T : ℝ} (hT : 0 < T) (u₀ : Y)
    {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T)) :
    ContinuousOn (katoPicardMap hι_inj hι_dense d hT u₀ hv_ball hv_cont) (Set.Icc 0 T) := by
  let V := katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont
  have h1 : ContinuousOn (fun t ↦ V t 0 u₀) (Set.Icc 0 T) :=
    (continuousOn_katoLinearEvoY_apply hι_inj hι_dense d hT hv_ball hv_cont u₀).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨le_rfl, ht.1, ht.2⟩
  have h2 : ContinuousOn (fun t ↦ ∫ s in Set.Ioc 0 t, V t s (f (v s))) (Set.Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let F : Set.Icc 0 T → ℝ → Y :=
      fun t s ↦ (Set.Ioc 0 t.val).indicator (fun s ↦ V t.val s (f (v s))) s
    have h_eq : ((Set.Icc 0 T).domRestrict fun t ↦ ∫ s in Set.Ioc 0 t, V t s (f (v s))) =
        fun t ↦ ∫ s in Set.Ioc 0 T, F t s := funext fun t ↦ by
      dsimp only [Set.domRestrict, F]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right t.property.2)]
    rw [h_eq, continuous_iff_continuousAt]
    intro t₀
    let bound : ℝ := ‖(S.symm : X →L[ℝ] Y)‖ * ‖(S : Y →L[ℝ] X)‖ *
      Real.exp ((d.ω + d.boundB) * T) * d.boundF
    have hbound_nn : 0 ≤ bound := by
      have := d.boundF_nonneg; positivity
    have hfv_Ioc : AEStronglyMeasurable (fun s ↦ f (v s)) (volume.restrict (Set.Ioc 0 T)) :=
      (aestronglyMeasurable_comp_f_Icc hι_inj d hA4 hT hv_ball hv_cont).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have h_asm : ∀ t : Set.Icc 0 T, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioc 0 T)) :=
      fun t ↦ (aestronglyMeasurable_strongCont_apply measurableSet_Ioc (fun s ↦ V t.val s)
        (fun y ↦ (continuousOn_katoLinearEvoY_Icc_right hι_inj hι_dense d hT hv_ball hv_cont
          t.property.1 t.property.2 y).mono Set.Ioc_subset_Icc_self) hfv_Ioc).indicator
          measurableSet_Ioc
    have h_bd : ∀ t : Set.Icc 0 T, ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), ‖F t s‖ ≤ bound :=
      fun t ↦ ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ by
        dsimp only [F]
        by_cases hmem : s ∈ Set.Ioc 0 t.val
        · rw [Set.indicator_of_mem hmem]
          have h_op : ‖V t.val s‖ ≤ ‖(S.symm : X →L[ℝ] Y)‖ * ‖(S : Y →L[ℝ] X)‖ *
              Real.exp ((d.ω + d.boundB) * T) :=
            (norm_katoLinearEvoY_le hι_inj hι_dense d hT hv_ball hv_cont
              hmem.1.le hmem.2 t.property.2).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                  (by linarith [hmem.1, t.property.2])
                  (add_nonneg d.ω_nonneg d.boundB_nonneg)))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          exact ((V t.val s).le_opNorm _).trans (mul_le_mul h_op
            (d.f_norm_le (v s) (hv_ball s (Set.Ioc_subset_Icc_self hs))) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)))
        · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hbound_nn
    have hnot : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), s ∉ ({t₀.val} : Set ℝ) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr ((Set.finite_singleton _).measure_zero volume))
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ bound)
      (Eventually.of_forall h_asm) (Eventually.of_forall h_bd)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hnot] with s hs hs_ne
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · have hev_open : IsOpen {t : Set.Icc 0 T | s < t.val} :=
        isOpen_lt continuous_const continuous_subtypeVal
      have hev : ∀ᶠ t in 𝓝 t₀, s < t.val := hev_open.mem_nhds hlt
      have hF0 : F t₀ s = V t₀.val s (f (v s)) := by
        have hmem : s ∈ Set.Ioc 0 t₀.val := ⟨hs.1, hlt.le⟩
        dsimp only [F]; rw [Set.indicator_of_mem hmem]
      rw [hF0]
      have hcont_pt : ContinuousOn (fun t : Set.Icc 0 T ↦ V t.val s (f (v s)))
          {t : Set.Icc 0 T | s < t.val} :=
        (continuousOn_katoLinearEvoY_apply hι_inj hι_dense d hT hv_ball hv_cont (f (v s))).comp
          (continuous_subtypeVal.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨hs.1.le, ht.le, t.property.2⟩
      have hlim : Tendsto (fun t : Set.Icc 0 T ↦ V t.val s (f (v s))) (𝓝 t₀)
          (𝓝 (V t₀.val s (f (v s)))) :=
        (nhdsWithin_eq_nhds.mpr hev) ▸ hcont_pt.continuousWithinAt hlt
      exact hlim.congr' (hev.mono fun t ht ↦ by
        have hmem : s ∈ Set.Ioc 0 t.val := ⟨hs.1, ht.le⟩
        dsimp only [F]; rw [Set.indicator_of_mem hmem])
    · have hev : ∀ᶠ t in 𝓝 t₀, t.val < s :=
        (isOpen_lt continuous_subtypeVal continuous_const).mem_nhds hgt
      have hF0 : F t₀ s = 0 := by
        have hnot_mem : s ∉ Set.Ioc 0 t₀.val := fun h ↦ not_lt_of_ge h.2 hgt
        dsimp only [F]; rw [Set.indicator_of_notMem hnot_mem]
      rw [hF0]
      exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ by
        have hnot_mem : s ∉ Set.Ioc 0 t.val := fun h ↦ not_lt_of_ge h.2 ht
        dsimp only [F]; rw [Set.indicator_of_notMem hnot_mem])
  exact h1.add h2

private lemma norm_S_katoPicardMap_le {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    (hA4 : IsBiscaleLipschitz ι f) {T : ℝ} (hT : 0 < T)
    (hT_exp : Real.exp ((d.ω + d.boundB) * T) ≤ 2)
    (hT_int : T * (2 * ‖(S : Y →L[ℝ] X)‖ * d.boundF) ≤ 1)
    {R₀ : ℝ} (hRS_eq : R_S = 2 * R₀ + 1) {u₀ : Y} (hu₀ : ‖S u₀‖ ≤ R₀)
    {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T, ‖S (katoPicardMap hι_inj hι_dense d hT u₀ hv_ball hv_cont t)‖ ≤ R_S := by
  intro t ht
  let V := katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont
  have h_int := integrableOn_katoLinearEvoY_comp_f hι_inj hι_dense d hA4 hT hv_ball hv_cont
    ht.1 ht.2
  have hcomm : S (∫ s in Set.Ioc 0 t, V t s (f (v s))) =
      ∫ s in Set.Ioc 0 t, S (V t s (f (v s))) :=
    ((S : Y →L[ℝ] X).integral_comp_comm h_int).symm
  have h1 : ‖S (V t 0 u₀)‖ ≤ 2 * R₀ := by
    have hS0 := norm_S_katoLinearEvoY_apply_le hι_inj hι_dense d hT hv_ball hv_cont le_rfl ht.1 ht.2
      u₀
    have hexp : Real.exp ((d.ω + d.boundB) * (t - 0)) ≤ 2 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2])
        (add_nonneg d.ω_nonneg d.boundB_nonneg))).trans hT_exp
    exact hS0.trans (mul_le_mul hexp hu₀ (norm_nonneg _) zero_le_two)
  have h2 : ‖∫ s in Set.Ioc 0 t, S (V t s (f (v s)))‖ ≤ 1 := by
    have hpt : ∀ s ∈ Set.Ioc 0 t, ‖S (V t s (f (v s)))‖ ≤ 2 * ‖(S : Y →L[ℝ] X)‖ * d.boundF :=
      fun s hs ↦ by
        have hSs := norm_S_katoLinearEvoY_apply_le hι_inj hι_dense d hT hv_ball hv_cont
          hs.1.le hs.2 ht.2 (f (v s))
        have hexp : Real.exp ((d.ω + d.boundB) * (t - s)) ≤ 2 :=
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2])
            (add_nonneg d.ω_nonneg d.boundB_nonneg))).trans hT_exp
        have hSfs : ‖S (f (v s))‖ ≤ ‖(S : Y →L[ℝ] X)‖ * d.boundF :=
          ((S : Y →L[ℝ] X).le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (d.f_norm_le (v s) (hv_ball s ⟨hs.1.le, hs.2.trans ht.2⟩)) (norm_nonneg _))
        exact hSs.trans ((mul_le_mul hexp hSfs (norm_nonneg _) zero_le_two).trans_eq (by ring))
    have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (C := 2 * ‖(S : Y →L[ℝ] X)‖ * d.boundF) (measure_Ioc_lt_top (μ := volume)) hpt
    rw [Real.volume_real_Ioc_of_le ht.1, sub_zero] at hnorm
    exact hnorm.trans ((mul_le_mul_of_nonneg_left ht.2
      (by have := d.boundF_nonneg; positivity)).trans (by linarith))
  calc ‖S (katoPicardMap hι_inj hι_dense d hT u₀ hv_ball hv_cont t)‖
      = ‖S (V t 0 u₀) + ∫ s in Set.Ioc 0 t, S (V t s (f (v s)))‖ := by
        dsimp only [katoPicardMap]; rw [map_add, hcomm]
    _ ≤ ‖S (V t 0 u₀)‖ + ‖∫ s in Set.Ioc 0 t, S (V t s (f (v s)))‖ := norm_add_le _ _
    _ ≤ 2 * R₀ + 1 := add_le_add h1 h2
    _ = R_S := hRS_eq.symm

private noncomputable def katoContractionConst {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
    (d : KatoBallBounds ι S A A_Y B f R_S) (R₀ : ℝ) : ℝ :=
  let E_X := Real.exp d.ω
  let E_Y := ‖(S.symm : X →L[ℝ] Y)‖ * Real.exp (d.ω + d.boundB)
  E_X * (d.C₁ * E_Y * R₀ + d.C₃ + d.C₁ * (E_Y * ‖(S : Y →L[ℝ] X)‖ * d.boundF))

private lemma katoContractionConst_nonneg {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
    (d : KatoBallBounds ι S A A_Y B f R_S) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    0 ≤ katoContractionConst d R₀ := by
  dsimp [katoContractionConst]
  have := d.C₁_nonneg; have := d.C₃_nonneg; have := d.boundF_nonneg; positivity

private lemma norm_map_katoPicardMap_sub_le {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    (hA4 : IsBiscaleLipschitz ι f) {T : ℝ} (hT : 0 < T) (hT_le : T ≤ 1)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {u₀ : Y} (hu₀ : ‖S u₀‖ ≤ R₀)
    {v₁ v₂ : ℝ → Y} (hv₁_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v₁ t)‖ ≤ R_S)
    (hv₁_cont : ContinuousOn (ι ∘ v₁) (Set.Icc 0 T))
    (hv₂_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v₂ t)‖ ≤ R_S)
    (hv₂_cont : ContinuousOn (ι ∘ v₂) (Set.Icc 0 T))
    {M_diff : ℝ} (hM_nn : 0 ≤ M_diff)
    (h_diff : ∀ s ∈ Set.Icc 0 T, ‖ι (v₁ s) - ι (v₂ s)‖ ≤ M_diff) :
    ∀ t ∈ Set.Icc 0 T,
      ‖ι (katoPicardMap hι_inj hι_dense d hT u₀ hv₁_ball hv₁_cont t) -
          ι (katoPicardMap hι_inj hι_dense d hT u₀ hv₂_ball hv₂_cont t)‖ ≤
        katoContractionConst d R₀ * T * M_diff := by
  intro t ht
  let U₁ := katoLinearEvoX hι_inj hι_dense d hT hv₁_ball hv₁_cont
  let U₂ := katoLinearEvoX hι_inj hι_dense d hT hv₂_ball hv₂_cont
  let V₁ := katoLinearEvoY hι_inj hι_dense d hT hv₁_ball hv₁_cont
  let V₂ := katoLinearEvoY hι_inj hι_dense d hT hv₂_ball hv₂_cont
  let E_X := Real.exp d.ω
  let E_Y := ‖(S.symm : X →L[ℝ] Y)‖ * Real.exp (d.ω + d.boundB)
  have hEX_bd : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → ‖U₁ b a‖ ≤ E_X := fun {a b} ha hab hb ↦
    (norm_katoLinearEvoX_le hι_inj hι_dense d hT hv₁_ball hv₁_cont ha hab hb).trans
      (Real.exp_le_exp.mpr (by nlinarith [d.ω_nonneg]))
  have hEY_bd : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → ∀ y : Y,
      ‖V₂ b a y‖ ≤ E_Y * ‖S y‖ := fun {a b} ha hab hb y ↦ by
    have hS_bd := norm_S_katoLinearEvoY_apply_le hι_inj hι_dense d hT hv₂_ball hv₂_cont ha hab hb y
    have hexp : Real.exp ((d.ω + d.boundB) * (b - a)) ≤ Real.exp (d.ω + d.boundB) :=
      Real.exp_le_exp.mpr (by nlinarith [add_nonneg d.ω_nonneg d.boundB_nonneg])
    calc ‖V₂ b a y‖ = ‖S.symm (S (V₂ b a y))‖ := by rw [S.symm_apply_apply]
      _ ≤ ‖(S.symm : X →L[ℝ] Y)‖ * (Real.exp (d.ω + d.boundB) * ‖S y‖) :=
        ((S.symm : X →L[ℝ] Y).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (hS_bd.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))) (norm_nonneg _))
      _ = E_Y * ‖S y‖ := by dsimp [E_Y]; ring
  have hAY_diff : ∀ r ∈ Set.Icc 0 T, ‖A_Y (v₂ r) - A_Y (v₁ r)‖ ≤ d.C₁ * M_diff := fun r hr ↦
    (d.A_Y_lipschitz (v₂ r) (v₁ r) (hv₂_ball r hr) (hv₁_ball r hr)).trans
      (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact h_diff r hr) d.C₁_nonneg)
  have hint₁ := integrableOn_katoLinearEvoY_comp_f hι_inj hι_dense d hA4 hT hv₁_ball hv₁_cont
    ht.1 ht.2
  have hint₂ := integrableOn_katoLinearEvoY_comp_f hι_inj hι_dense d hA4 hT hv₂_ball hv₂_cont
    ht.1 ht.2
  have hmap₁ : ι (katoPicardMap hι_inj hι_dense d hT u₀ hv₁_ball hv₁_cont t) =
      U₁ t 0 (ι u₀) + ∫ s in Set.Ioc 0 t, U₁ t s (ι (f (v₁ s))) := by
    dsimp only [katoPicardMap]
    rw [map_add, map_katoLinearEvoY_apply hι_inj hι_dense d hT hv₁_ball hv₁_cont le_rfl ht.1 ht.2,
      ← ι.integral_comp_comm hint₁]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    exact map_katoLinearEvoY_apply hι_inj hι_dense d hT hv₁_ball hv₁_cont hs.1.le hs.2 ht.2 _
  have hmap₂ : ι (katoPicardMap hι_inj hι_dense d hT u₀ hv₂_ball hv₂_cont t) =
      U₂ t 0 (ι u₀) + ∫ s in Set.Ioc 0 t, U₂ t s (ι (f (v₂ s))) := by
    dsimp only [katoPicardMap]
    rw [map_add, map_katoLinearEvoY_apply hι_inj hι_dense d hT hv₂_ball hv₂_cont le_rfl ht.1 ht.2,
      ← ι.integral_comp_comm hint₂]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    exact map_katoLinearEvoY_apply hι_inj hι_dense d hT hv₂_ball hv₂_cont hs.1.le hs.2 ht.2 _
  have htermA : ‖U₁ t 0 (ι u₀) - U₂ t 0 (ι u₀)‖ ≤ E_X * (d.C₁ * E_Y * R₀) * T * M_diff := by
    rw [katoLinearEvoX_sub_katoLinearEvoX_apply_eq_integral hι_inj hι_dense d hT hv₁_ball hv₁_cont
      hv₂_ball hv₂_cont le_rfl ht.1 ht.2 u₀]
    have hpt : ∀ r ∈ Set.Ioc 0 t,
        ‖U₁ t r ((A_Y (v₂ r) - A_Y (v₁ r)) (V₂ r 0 u₀))‖ ≤
          E_X * (d.C₁ * E_Y * R₀) * M_diff := fun r hr ↦ by
      have hV2 := (hEY_bd le_rfl hr.1.le (hr.2.trans ht.2) u₀).trans
        (mul_le_mul_of_nonneg_left hu₀ (by positivity))
      calc ‖U₁ t r ((A_Y (v₂ r) - A_Y (v₁ r)) (V₂ r 0 u₀))‖
          ≤ ‖U₁ t r‖ * (‖A_Y (v₂ r) - A_Y (v₁ r)‖ * ‖V₂ r 0 u₀‖) :=
            ((U₁ t r).le_opNorm _).trans (mul_le_mul_of_nonneg_left
              ((A_Y (v₂ r) - A_Y (v₁ r)).le_opNorm _) (norm_nonneg _))
        _ ≤ E_X * ((d.C₁ * M_diff) * (E_Y * R₀)) :=
          mul_le_mul (hEX_bd hr.1.le hr.2 ht.2)
            (mul_le_mul (hAY_diff r ⟨hr.1.le, hr.2.trans ht.2⟩) hV2 (norm_nonneg _)
              (mul_nonneg d.C₁_nonneg hM_nn))
            (by positivity) (Real.exp_nonneg _)
        _ = E_X * (d.C₁ * E_Y * R₀) * M_diff := by ring
    have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (C := E_X * (d.C₁ * E_Y * R₀) * M_diff) (measure_Ioc_lt_top (μ := volume)) hpt
    rw [Real.volume_real_Ioc_of_le ht.1, sub_zero] at hnorm
    exact hnorm.trans ((mul_le_mul_of_nonneg_left ht.2
      (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (mul_nonneg d.C₁_nonneg (by positivity)) hR₀)) hM_nn)).trans_eq (by ring))
  have hint_diff : (∫ s in Set.Ioc 0 t, U₁ t s (ι (f (v₁ s)))) -
      ∫ s in Set.Ioc 0 t, U₂ t s (ι (f (v₂ s))) =
      ∫ s in Set.Ioc 0 t, (U₁ t s (ι (f (v₁ s))) - U₂ t s (ι (f (v₂ s)))) := by
    refine (MeasureTheory.integral_sub ?_ ?_).symm
    · exact MeasureTheory.IntegrableOn.congr_fun (ι.integrable_comp hint₁) (fun s hs ↦
        map_katoLinearEvoY_apply hι_inj hι_dense d hT hv₁_ball hv₁_cont hs.1.le hs.2 ht.2 _)
        measurableSet_Ioc
    · exact MeasureTheory.IntegrableOn.congr_fun (ι.integrable_comp hint₂) (fun s hs ↦
        map_katoLinearEvoY_apply hι_inj hι_dense d hT hv₂_ball hv₂_cont hs.1.le hs.2 ht.2 _)
        measurableSet_Ioc
  have htermB : ‖(∫ s in Set.Ioc 0 t, U₁ t s (ι (f (v₁ s)))) -
        ∫ s in Set.Ioc 0 t, U₂ t s (ι (f (v₂ s)))‖ ≤
      E_X * (d.C₃ + d.C₁ * (E_Y * ‖(S : Y →L[ℝ] X)‖ * d.boundF)) * T * M_diff := by
    rw [hint_diff]
    let C_B := E_X * (d.C₃ + d.C₁ * (E_Y * ‖(S : Y →L[ℝ] X)‖ * d.boundF))
    have hCB_nn : 0 ≤ C_B := by
      have := d.C₁_nonneg; have := d.C₃_nonneg; have := d.boundF_nonneg; positivity
    have hpt : ∀ s ∈ Set.Ioc 0 t,
        ‖U₁ t s (ι (f (v₁ s))) - U₂ t s (ι (f (v₂ s)))‖ ≤ C_B * M_diff := fun s hs ↦ by
      have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hsplit : U₁ t s (ι (f (v₁ s))) - U₂ t s (ι (f (v₂ s))) =
          U₁ t s (ι (f (v₁ s)) - ι (f (v₂ s))) +
            (U₁ t s (ι (f (v₂ s))) - U₂ t s (ι (f (v₂ s)))) := by
        rw [map_sub]; abel
      have hb1 : ‖U₁ t s (ι (f (v₁ s)) - ι (f (v₂ s)))‖ ≤ E_X * d.C₃ * M_diff := by
        have hfl := d.map_f_lipschitz (v₁ s) (v₂ s) (hv₁_ball s hs_Icc) (hv₂_ball s hs_Icc)
        exact ((U₁ t s).le_opNorm _).trans ((mul_le_mul (hEX_bd hs.1.le hs.2 ht.2)
          (hfl.trans (mul_le_mul_of_nonneg_left (h_diff s hs_Icc) d.C₃_nonneg))
          (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring))
      have hb2 : ‖U₁ t s (ι (f (v₂ s))) - U₂ t s (ι (f (v₂ s)))‖ ≤
          E_X * (d.C₁ * (E_Y * ‖(S : Y →L[ℝ] X)‖ * d.boundF)) * M_diff := by
        rw [katoLinearEvoX_sub_katoLinearEvoX_apply_eq_integral hι_inj hι_dense d hT
          hv₁_ball hv₁_cont hv₂_ball hv₂_cont hs.1.le hs.2 ht.2 (f (v₂ s))]
        have h_inner : ∀ r ∈ Set.Ioc s t,
            ‖U₁ t r ((A_Y (v₂ r) - A_Y (v₁ r)) (V₂ r s (f (v₂ s))))‖ ≤
              E_X * (d.C₁ * (E_Y * ‖(S : Y →L[ℝ] X)‖ * d.boundF)) * M_diff := fun r hr ↦ by
          have hSfs : ‖S (f (v₂ s))‖ ≤ ‖(S : Y →L[ℝ] X)‖ * d.boundF :=
            ((S : Y →L[ℝ] X).le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (d.f_norm_le (v₂ s) (hv₂_ball s hs_Icc)) (norm_nonneg _))
          have hV2 := (hEY_bd hs.1.le hr.1.le (hr.2.trans ht.2) (f (v₂ s))).trans
            (mul_le_mul_of_nonneg_left hSfs (by positivity))
          calc ‖U₁ t r ((A_Y (v₂ r) - A_Y (v₁ r)) (V₂ r s (f (v₂ s))))‖
              ≤ ‖U₁ t r‖ * (‖A_Y (v₂ r) - A_Y (v₁ r)‖ * ‖V₂ r s (f (v₂ s))‖) :=
                ((U₁ t r).le_opNorm _).trans (mul_le_mul_of_nonneg_left
                  ((A_Y (v₂ r) - A_Y (v₁ r)).le_opNorm _) (norm_nonneg _))
            _ ≤ E_X * ((d.C₁ * M_diff) * (E_Y * (‖(S : Y →L[ℝ] X)‖ * d.boundF))) :=
              mul_le_mul (hEX_bd (hs.1.le.trans hr.1.le) hr.2 ht.2)
                (mul_le_mul (hAY_diff r ⟨hs.1.le.trans hr.1.le, hr.2.trans ht.2⟩) hV2
                  (norm_nonneg _) (mul_nonneg d.C₁_nonneg hM_nn))
                (by positivity) (Real.exp_nonneg _)
            _ = E_X * (d.C₁ * (E_Y * ‖(S : Y →L[ℝ] X)‖ * d.boundF)) * M_diff := by ring
        have hnorm2 := MeasureTheory.norm_setIntegral_le_of_norm_le_const
          (C := E_X * (d.C₁ * (E_Y * ‖(S : Y →L[ℝ] X)‖ * d.boundF)) * M_diff)
          (measure_Ioc_lt_top (μ := volume)) h_inner
        rw [Real.volume_real_Ioc_of_le hs.2] at hnorm2
        have hts_le_one : t - s ≤ 1 := by linarith [hs.1, ht.2, hT_le]
        exact hnorm2.trans ((mul_le_mul_of_nonneg_left hts_le_one
          (by have := d.C₁_nonneg; have := d.boundF_nonneg; positivity)).trans_eq (mul_one _))
      rw [hsplit]
      exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by dsimp [C_B]; ring))
    have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (C := C_B * M_diff) (measure_Ioc_lt_top (μ := volume)) hpt
    rw [Real.volume_real_Ioc_of_le ht.1, sub_zero] at hnorm
    exact hnorm.trans ((mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hCB_nn hM_nn)).trans_eq
      (by ring))
  have hsub_eq : ι (katoPicardMap hι_inj hι_dense d hT u₀ hv₁_ball hv₁_cont t) -
      ι (katoPicardMap hι_inj hι_dense d hT u₀ hv₂_ball hv₂_cont t) =
      (U₁ t 0 (ι u₀) - U₂ t 0 (ι u₀)) +
        ((∫ s in Set.Ioc 0 t, U₁ t s (ι (f (v₁ s)))) -
          ∫ s in Set.Ioc 0 t, U₂ t s (ι (f (v₂ s)))) := by
    rw [hmap₁, hmap₂]; abel
  rw [hsub_eq]
  exact (norm_add_le _ _).trans ((add_le_add htermA htermB).trans_eq
    (by dsimp [katoContractionConst, E_X, E_Y]; ring))

end PicardMap

/-! ### 3. Picard sequence, uniform Cauchy limit, and weak-limit fixed point -/

section PicardFixedPoint

private structure BallCurve {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ι : Y →L[ℝ] X) (S : Y ≃L[ℝ] X) (R_S T : ℝ) where
  fn : ℝ → Y
  ball : ∀ t ∈ Set.Icc 0 T, ‖S (fn t)‖ ≤ R_S
  cont : ContinuousOn (ι ∘ fn) (Set.Icc 0 T)

private noncomputable def katoPicardSeq {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    (hA4 : IsBiscaleLipschitz ι f) {T : ℝ} (hT : 0 < T)
    (hT_exp : Real.exp ((d.ω + d.boundB) * T) ≤ 2)
    (hT_int : T * (2 * ‖(S : Y →L[ℝ] X)‖ * d.boundF) ≤ 1)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hRS_eq : R_S = 2 * R₀ + 1)
    {u₀ : Y} (hu₀ : ‖S u₀‖ ≤ R₀) :
    ℕ → BallCurve ι S R_S T
  | 0 =>
      ⟨fun _ ↦ u₀, fun _ _ ↦ hu₀.trans (by linarith), continuousOn_const⟩
  | n + 1 =>
      let prev := katoPicardSeq hι_inj hι_dense d hA4 hT hT_exp hT_int hR₀ hRS_eq hu₀ n
      ⟨katoPicardMap hι_inj hι_dense d hT u₀ prev.ball prev.cont,
        norm_S_katoPicardMap_le hι_inj hι_dense d hA4 hT hT_exp hT_int hRS_eq hu₀ prev.ball
          prev.cont,
        ι.continuous.comp_continuousOn
          (continuousOn_katoPicardMap hι_inj hι_dense d hA4 hT u₀ prev.ball prev.cont)⟩

private lemma uniformCauchySeqOn_of_le_half_pow {X : Type*} [NormedAddCommGroup X]
    {F : ℕ → ℝ → X} {s : Set ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ n : ℕ, ∀ t ∈ s, ‖F (n + 1) t - F n t‖ ≤ (1 / 2 : ℝ) ^ n * M) :
    UniformCauchySeqOn F Filter.atTop s := by
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ k :=
    fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
  have htail : ∀ (m n : ℕ), m ≤ n → ∀ t ∈ s,
      ‖F n t - F m t‖ ≤ 2 * (1 / 2 : ℝ) ^ m * M := fun m n hmn t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have htele : ∀ l : ℕ, F (m + l) t - F m t =
        ∑ j ∈ Finset.range l, (F (m + j + 1) t - F (m + j) t) := fun l ↦ by
      induction l with
      | zero => simp
      | succ l ih => rw [Finset.sum_range_succ, ← ih, ← add_assoc]; abel
    have hsum_le : ∑ j ∈ Finset.range k, ‖F (m + j + 1) t - F (m + j) t‖ ≤
        2 * (1 / 2 : ℝ) ^ m * M := by
      calc ∑ j ∈ Finset.range k, ‖F (m + j + 1) t - F (m + j) t‖
          ≤ ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ (m + j) * M) :=
            Finset.sum_le_sum fun j _ ↦ hstep (m + j) t ht
        _ = (1 / 2 : ℝ) ^ m * M * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add]; ring
        _ ≤ (1 / 2 : ℝ) ^ m * M * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hgeom k]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
        _ = 2 * (1 / 2 : ℝ) ^ m * M := by ring
    exact htele k ▸ (norm_sum_le _ _).trans hsum_le
  rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ 2 * (1 / 2 : ℝ) ^ N * M) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2).mul_const M
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N, fun m hm n hn t ht ↦ ?_⟩
  have hN_lt : 2 * (1 / 2 : ℝ) ^ N * M < ε := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  rw [dist_eq_norm]
  rcases le_total m n with hmn | hnm
  · rw [norm_sub_rev]
    refine (htail m n hmn t ht).trans_lt (lt_of_le_of_lt ?_ hN_lt)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) zero_le_two) hM
  · refine (htail n m hnm t ht).trans_lt (lt_of_le_of_lt ?_ hN_lt)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) zero_le_two) hM

private lemma exists_picard_fixedPoint_in_S_ball {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    (S : Y ≃L[ℝ] X) {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    (hA4 : IsBiscaleLipschitz ι f) {T : ℝ} (hT : 0 < T) (hT_le : T ≤ 1)
    (hT_exp : Real.exp ((d.ω + d.boundB) * T) ≤ 2)
    (hT_int : T * (2 * ‖(S : Y →L[ℝ] X)‖ * d.boundF) ≤ 1)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hRS_eq : R_S = 2 * R₀ + 1)
    (h_contr : katoContractionConst d R₀ * T ≤ 1 / 2)
    {u₀ : Y} (hu₀ : ‖S u₀‖ ≤ R₀) :
    ∃ u : ℝ → Y,
      u 0 = u₀ ∧
      ContinuousOn u (Set.Icc 0 T) ∧
      ∃ (hu_ball : ∀ t ∈ Set.Icc 0 T, ‖S (u t)‖ ≤ R_S)
        (hu_cont : ContinuousOn (ι ∘ u) (Set.Icc 0 T)),
        ∀ t ∈ Set.Icc 0 T,
          u t = katoPicardMap hι_inj hι_dense d hT u₀ hu_ball hu_cont t := by
  let v := katoPicardSeq hι_inj hι_dense d hA4 hT hT_exp hT_int hR₀ hRS_eq hu₀
  let M_init : ℝ := 2 * ‖ι‖ * d.R
  have hM_nn : 0 ≤ M_init := by have := d.R_pos.le; positivity
  have h_geom : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      ‖ι ((v (n + 1)).fn t) - ι ((v n).fn t)‖ ≤ (1 / 2 : ℝ) ^ n * M_init := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [pow_zero, one_mul]
      have h0 : ‖(v 0).fn t‖ ≤ d.R := d.R_spec _ ((v 0).ball t ht)
      have h1 : ‖(v 1).fn t‖ ≤ d.R := d.R_spec _ ((v 1).ball t ht)
      calc ‖ι ((v 1).fn t) - ι ((v 0).fn t)‖
          = ‖ι ((v 1).fn t - (v 0).fn t)‖ := by rw [← map_sub]
        _ ≤ ‖ι‖ * ‖(v 1).fn t - (v 0).fn t‖ := ι.le_opNorm _
        _ ≤ ‖ι‖ * (‖(v 1).fn t‖ + ‖(v 0).fn t‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ ‖ι‖ * (d.R + d.R) := mul_le_mul_of_nonneg_left (add_le_add h1 h0) (norm_nonneg _)
        _ = M_init := by dsimp [M_init]; ring
    | succ n ih =>
      intro t ht
      have hstep := norm_map_katoPicardMap_sub_le hι_inj hι_dense d hA4 hT hT_le hR₀.le hu₀
        (v (n + 1)).ball (v (n + 1)).cont (v n).ball (v n).cont (by positivity) ih t ht
      have h_le := hstep.trans (mul_le_mul_of_nonneg_right h_contr (by positivity))
      exact h_le.trans_eq (by rw [pow_succ']; ring)
  have h_ucauchy : UniformCauchySeqOn (fun n t ↦ ι ((v n).fn t)) Filter.atTop (Set.Icc 0 T) :=
    uniformCauchySeqOn_of_le_half_pow hM_nn h_geom
  let w : ℝ → X := fun t ↦ limUnder Filter.atTop (fun n ↦ ι ((v n).fn t))
  have hw_pt : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ ι ((v n).fn t)) atTop (𝓝 (w t)) := by
    intro t ht
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (h_ucauchy.cauchySeq ht)
    dsimp only [w]; rwa [hx.limUnder_eq]
  have hw_unif : TendstoUniformlyOn (fun n t ↦ ι ((v n).fn t)) w atTop (Set.Icc 0 T) :=
    h_ucauchy.tendstoUniformlyOn_of_tendsto hw_pt
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    hw_unif.continuousOn (Eventually.frequently (Eventually.of_forall fun n ↦ (v n).cont))
  obtain ⟨u, hu_spec⟩ := exists_weak_limit_in_S_ball hι_inj S d.R_S_pos.le
    (fun n t ht ↦ (v n).ball t ht) hw_pt
  have hu_ball : ∀ t ∈ Set.Icc 0 T, ‖S (u t)‖ ≤ R_S := fun t ht ↦ (hu_spec t ht).2.1
  have hu_eq_w : Set.EqOn (ι ∘ u) w (Set.Icc 0 T) := fun t ht ↦ (hu_spec t ht).1
  have hu_cont : ContinuousOn (ι ∘ u) (Set.Icc 0 T) := hw_cont.congr hu_eq_w
  have hu_fixed : ∀ t ∈ Set.Icc 0 T,
      u t = katoPicardMap hι_inj hι_dense d hT u₀ hu_ball hu_cont t := fun t ht ↦ by
    apply hι_inj
    apply eq_of_forall_dist_le
    intro ε hε
    rw [dist_eq_norm]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hw_unif)
      (ε / 2) (by positivity))
    have h_close : ∀ s ∈ Set.Icc 0 T, ‖ι ((v N).fn s) - ι (u s)‖ ≤ ε / 2 := fun s hs ↦ by
      have h1 := hN N le_rfl s hs
      rw [dist_eq_norm, ← (hu_spec s hs).1, norm_sub_rev] at h1
      exact h1.le
    have h_vN1 : ‖ι (u t) - ι ((v (N + 1)).fn t)‖ < ε / 2 := by
      have h1 := hN (N + 1) (Nat.le_succ N) t ht
      rwa [dist_eq_norm, ← (hu_spec t ht).1] at h1
    have h_contr_u : ‖ι ((v (N + 1)).fn t) -
        ι (katoPicardMap hι_inj hι_dense d hT u₀ hu_ball hu_cont t)‖ ≤ (1 / 2) * (ε / 2) :=
      (norm_map_katoPicardMap_sub_le hι_inj hι_dense d hA4 hT hT_le hR₀.le hu₀
        (v N).ball (v N).cont hu_ball hu_cont (by positivity) h_close t ht).trans
        (mul_le_mul_of_nonneg_right h_contr (by positivity))
    calc ‖ι (u t) - ι (katoPicardMap hι_inj hι_dense d hT u₀ hu_ball hu_cont t)‖
        ≤ ‖ι (u t) - ι ((v (N + 1)).fn t)‖ +
            ‖ι ((v (N + 1)).fn t) -
              ι (katoPicardMap hι_inj hι_dense d hT u₀ hu_ball hu_cont t)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 2 + (1 / 2) * (ε / 2) := add_le_add h_vN1.le h_contr_u
      _ ≤ ε := by linarith
  have hu_contY : ContinuousOn u (Set.Icc 0 T) :=
    (continuousOn_katoPicardMap hι_inj hι_dense d hA4 hT u₀ hu_ball hu_cont).congr hu_fixed
  have hu_zero : u 0 = u₀ := by
    rw [hu_fixed 0 ⟨le_rfl, hT.le⟩, katoPicardMap_zero]
  exact ⟨u, hu_zero, hu_contY, hu_ball, hu_cont, hu_fixed⟩

end PicardFixedPoint

/-! ### 4. Duhamel-to-classical upgrade via Fubini and Fundamental Theorem of Calculus -/

section ClassicalUpgrade

private lemma continuousOn_katoLinearEvoY_comp_pair {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)
    {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))
    {t : ℝ} (htT : t ≤ T) {g : ℝ → Y} (hg : ContinuousOn g (Set.Icc 0 t)) :
    ContinuousOn (fun p : ℝ × ℝ ↦
        katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont p.2 p.1 (g p.1))
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ t} := by
  let V := katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont
  let S_le : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ t}
  let C_V : ℝ := ‖(S.symm : X →L[ℝ] Y)‖ * ‖(S : Y →L[ℝ] X)‖ *
    Real.exp ((d.ω + d.boundB) * T)
  have hCV_pos : 0 < C_V + 1 := by
    have := d.ω_nonneg; have := d.boundB_nonneg
    have := mul_nonneg (norm_nonneg (S.symm : X →L[ℝ] Y)) (norm_nonneg (S : Y →L[ℝ] X))
    positivity
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hg_pt : ContinuousWithinAt (fun p : ℝ × ℝ ↦ g p.1) S_le p₀ :=
    (hg.continuousWithinAt ⟨hp₀.1, hp₀.2.1.trans hp₀.2.2⟩).comp
      continuous_fst.continuousWithinAt fun p hp ↦ ⟨hp.1, hp.2.1.trans hp.2.2⟩
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousWithinAt_iff.mp hg_pt
    (ε / (2 * (C_V + 1))) (by positivity)
  have hV_pt : ContinuousWithinAt (fun p : ℝ × ℝ ↦ V p.2 p.1 (g p₀.1)) S_le p₀ :=
    ((continuousOn_katoLinearEvoY_apply hι_inj hι_dense d hT hv_ball hv_cont (g p₀.1)).comp
      continuous_swap.continuousOn (s := S_le)
      fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans htT⟩).continuousWithinAt hp₀
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousWithinAt_iff.mp hV_pt (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist ↦ ?_⟩
  have h1 := hδ₁_spec hp (hdist.trans_le (min_le_left _ _))
  have h2 := hδ₂_spec hp (hdist.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at h1 h2 ⊢
  have hV_op : ‖V p.2 p.1‖ ≤ C_V :=
    (norm_katoLinearEvoY_le hι_inj hι_dense d hT hv_ball hv_cont hp.1 hp.2.1
      (hp.2.2.trans htT)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [hp.1, hp.2.2])
          (add_nonneg d.ω_nonneg d.boundB_nonneg)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hsplit : V p.2 p.1 (g p.1) - V p₀.2 p₀.1 (g p₀.1) =
      V p.2 p.1 (g p.1 - g p₀.1) + (V p.2 p.1 (g p₀.1) - V p₀.2 p₀.1 (g p₀.1)) := by
    rw [map_sub]; abel
  have h_first : ‖V p.2 p.1 (g p.1 - g p₀.1)‖ < ε / 2 := by
    calc ‖V p.2 p.1 (g p.1 - g p₀.1)‖
        ≤ ‖V p.2 p.1‖ * ‖g p.1 - g p₀.1‖ := (V p.2 p.1).le_opNorm _
      _ ≤ (C_V + 1) * ‖g p.1 - g p₀.1‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C_V + 1) * (ε / (2 * (C_V + 1))) := mul_lt_mul_of_pos_left h1 hCV_pos
      _ = ε / 2 := by field_simp [hCV_pos.ne']
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma isQuasilinearSolutionOn_of_eq_picard {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    (hA2 : IsRestrictedLipschitz ι A A_Y) (hA4 : IsBiscaleLipschitz ι f)
    {τ : ℝ} (hτ : 0 < τ) {u₀ : Y} {u : ℝ → Y}
    (hu_zero : u 0 = u₀)
    (hu_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (u t)‖ ≤ R_S)
    (hu_contY : ContinuousOn u (Set.Icc 0 τ))
    (hu_eq : ∀ t ∈ Set.Icc 0 τ,
      u t = katoLinearEvoY hι_inj hι_dense d hτ hu_ball
          (ι.continuous.comp_continuousOn hu_contY) t 0 u₀ +
        ∫ s in Set.Ioc 0 t,
          katoLinearEvoY hι_inj hι_dense d hτ hu_ball
            (ι.continuous.comp_continuousOn hu_contY) t s (f (u s))) :
    IsQuasilinearSolutionOn ι A_Y f u₀ (ENNReal.ofReal τ) u := by
  let hu_cont : ContinuousOn (ι ∘ u) (Set.Icc 0 τ) := ι.continuous.comp_continuousOn hu_contY
  let V := katoLinearEvoY hι_inj hι_dense d hτ hu_ball hu_cont
  let U := katoLinearEvoX hι_inj hι_dense d hτ hu_ball hu_cont
  let F : ℝ → X := fun r ↦ -(A_Y (u r) (u r)) + ι (f (u r))
  have hF_cont : ContinuousOn F (Set.Icc 0 τ) :=
    ((hA2.continuous.comp_continuousOn hu_contY).clm_apply hu_contY).neg.add
      (ι.continuous.comp_continuousOn (hA4.continuous.comp_continuousOn hu_contY))
  have h_integral_eq : ∀ t ∈ Set.Icc 0 τ, ι (u t) = ι u₀ + ∫ r in (0 : ℝ)..t, F r := by
    intro t ht
    have hV_int_t := integrableOn_katoLinearEvoY_comp_f hι_inj hι_dense d hA4 hτ hu_ball hu_cont
      ht.1 ht.2
    have hmap_u : ι (u t) = U t 0 (ι u₀) + ∫ s in Set.Ioc 0 t, U t s (ι (f (u s))) := by
      rw [hu_eq t ht, map_add, map_katoLinearEvoY_apply hι_inj hι_dense d hτ hu_ball hu_cont
        le_rfl ht.1 ht.2, ← ι.integral_comp_comm hV_int_t]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      exact map_katoLinearEvoY_apply hι_inj hι_dense d hτ hu_ball hu_cont hs.1.le hs.2 ht.2 _
    have hU0 : U t 0 (ι u₀) = ι u₀ - ∫ r in Set.Ioc 0 t, A_Y (u r) (V r 0 u₀) := by
      have h := katoLinearEvoX_sub_self_eq_integral_left hι_inj hι_dense d hτ hu_ball hu_cont
        le_rfl ht.1 ht.2 u₀
      calc U t 0 (ι u₀) = ι u₀ + (U t 0 (ι u₀) - ι u₀) := by abel
        _ = ι u₀ - ∫ r in Set.Ioc 0 t, A_Y (u r) (V r 0 u₀) := by rw [h]; abel
    have hUs_eq : ∀ s ∈ Set.Ioc 0 t, U t s (ι (f (u s))) =
        ι (f (u s)) - ∫ r in Set.Ioc s t, A_Y (u r) (V r s (f (u s))) := fun s hs ↦ by
      have h := katoLinearEvoX_sub_self_eq_integral_left hι_inj hι_dense d hτ hu_ball hu_cont
        hs.1.le hs.2 ht.2 (f (u s))
      calc U t s (ι (f (u s))) = ι (f (u s)) + (U t s (ι (f (u s))) - ι (f (u s))) := by abel
        _ = ι (f (u s)) - ∫ r in Set.Ioc s t, A_Y (u r) (V r s (f (u s))) := by rw [h]; abel
    let K : ℝ → ℝ → X := fun s r ↦ if s < r then A_Y (u r) (V r s (f (u s))) else 0
    have hK_int : Integrable (Function.uncurry K)
        ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) := by
      let S_le : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ t}
      let S_lt : Set (ℝ × ℝ) := S_le ∩ {p : ℝ × ℝ | p.1 < p.2}
      have hS_le_closed : IsClosed S_le :=
        (isClosed_le continuous_const continuous_fst).inter
          ((isClosed_le continuous_fst continuous_snd).inter
            (isClosed_le continuous_snd continuous_const))
      have hS_lt_meas : MeasurableSet S_lt :=
        hS_le_closed.measurableSet.inter (isOpen_lt continuous_fst continuous_snd).measurableSet
      have hf_u_cont : ContinuousOn (fun s ↦ f (u s)) (Set.Icc 0 t) :=
        (hA4.continuous.comp_continuousOn hu_contY).mono (Set.Icc_subset_Icc_right ht.2)
      have hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.2 p.1 (f (u p.1))) S_le :=
        continuousOn_katoLinearEvoY_comp_pair hι_inj hι_dense d hτ hu_ball hu_cont ht.2 hf_u_cont
      have hAY_cont : ContinuousOn (fun p : ℝ × ℝ ↦ A_Y (u p.2)) S_le :=
        (hA2.continuous.comp_continuousOn hu_contY).comp continuousOn_snd
          fun p hp ↦ ⟨hp.1.trans hp.2.1, hp.2.2.trans ht.2⟩
      have hprod_cont : ContinuousOn (fun p : ℝ × ℝ ↦ A_Y (u p.2) (V p.2 p.1 (f (u p.1)))) S_lt :=
        (isBoundedBilinearMap_apply.continuous.comp_continuousOn
          (hAY_cont.prodMk hV_cont)).mono Set.inter_subset_left
      have h_ind_asm : AEStronglyMeasurable
          (S_lt.indicator (fun p : ℝ × ℝ ↦ A_Y (u p.2) (V p.2 p.1 (f (u p.1)))))
          (volume.prod volume) :=
        (aestronglyMeasurable_indicator_iff hS_lt_meas).mpr
          (hprod_cont.aestronglyMeasurable hS_lt_meas)
      have hK_asm : AEStronglyMeasurable (Function.uncurry K)
          ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) := by
        rw [MeasureTheory.Measure.prod_restrict]
        refine (h_ind_asm.mono_measure Measure.restrict_le_self).congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        dsimp only [Function.uncurry, K]
        by_cases hlt : p.1 < p.2
        · have hp_mem : p ∈ S_lt := ⟨⟨hp.1.1.le, hlt.le, hp.2.2⟩, hlt⟩
          rw [Set.indicator_of_mem hp_mem]
          simp only [hlt, ↓reduceIte]
        · have hp_not : p ∉ S_lt := fun h ↦ hlt h.2
          rw [Set.indicator_of_notMem hp_not]
          simp only [hlt, ↓reduceIte]
      have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
      let M_K : ℝ := d.boundA * (‖(S.symm : X →L[ℝ] Y)‖ * ‖(S : Y →L[ℝ] X)‖ *
        Real.exp ((d.ω + d.boundB) * τ) * d.boundF)
      have hMK_nn : 0 ≤ M_K := by
        have := d.boundA_nonneg; have := d.boundF_nonneg; positivity
      refine MeasureTheory.Integrable.of_bound hK_asm M_K ?_
      rw [MeasureTheory.Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      dsimp only [Function.uncurry, K]
      by_cases hlt : p.1 < p.2
      · simp only [hlt, ↓reduceIte]
        have hA_bd : ‖A_Y (u p.2)‖ ≤ d.boundA :=
          d.A_Y_norm_le (u p.2) (hu_ball p.2 ⟨hp.2.1.le, hp.2.2.trans ht.2⟩)
        have hV_op : ‖V p.2 p.1‖ ≤ ‖(S.symm : X →L[ℝ] Y)‖ * ‖(S : Y →L[ℝ] X)‖ *
            Real.exp ((d.ω + d.boundB) * τ) :=
          (norm_katoLinearEvoY_le hι_inj hι_dense d hτ hu_ball hu_cont hp.1.1.le hlt.le
            (hp.2.2.trans ht.2)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (by linarith [hp.1.1, hp.2.2, ht.2])
                (add_nonneg d.ω_nonneg d.boundB_nonneg)))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        have hf_bd : ‖f (u p.1)‖ ≤ d.boundF :=
          d.f_norm_le (u p.1) (hu_ball p.1 ⟨hp.1.1.le, hp.1.2.trans ht.2⟩)
        calc ‖A_Y (u p.2) (V p.2 p.1 (f (u p.1)))‖
            ≤ ‖A_Y (u p.2)‖ * (‖V p.2 p.1‖ * ‖f (u p.1)‖) :=
              ((A_Y (u p.2)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
                ((V p.2 p.1).le_opNorm _) (norm_nonneg _))
          _ ≤ M_K := mul_le_mul hA_bd (mul_le_mul hV_op hf_bd (norm_nonneg _)
                (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)))
                (by positivity) d.boundA_nonneg
      · simp only [hlt, ↓reduceIte, norm_zero]; exact hMK_nn
    have hfubini := MeasureTheory.integral_integral_swap hK_int
    have hK_lhs : (∫ s in Set.Ioc 0 t, ∫ r in Set.Ioc 0 t, K s r) =
        ∫ s in Set.Ioc 0 t, ∫ r in Set.Ioc s t, A_Y (u r) (V r s (f (u s))) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have h_ind : (fun r ↦ K s r) = (Set.Ioi s).indicator (fun r ↦ A_Y (u r) (V r s (f (u s)))) :=
        funext fun r ↦ by rw [Set.indicator_apply]; simp only [Set.mem_Ioi]; rfl
      have h_inter : Set.Ioc 0 t ∩ Set.Ioi s = Set.Ioc s t := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun ⟨⟨_, hrt⟩, hsr⟩ ↦ ⟨hsr, hrt⟩, fun ⟨hsr, hrt⟩ ↦ ⟨⟨hs.1.trans hsr, hrt⟩, hsr⟩⟩
      rw [h_ind, MeasureTheory.setIntegral_indicator measurableSet_Ioi, h_inter]
    have hK_rhs : (∫ r in Set.Ioc 0 t, ∫ s in Set.Ioc 0 t, K s r) =
        ∫ r in Set.Ioc 0 t, A_Y (u r) (∫ s in Set.Ioc 0 r, V r s (f (u s))) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have h_ind : (fun s ↦ K s r) = (Set.Iio r).indicator (fun s ↦ A_Y (u r) (V r s (f (u s)))) :=
        funext fun s ↦ by rw [Set.indicator_apply]; simp only [Set.mem_Iio]; rfl
      have h_inter : Set.Ioc 0 t ∩ Set.Iio r = Set.Ioo 0 r := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
        exact ⟨fun ⟨⟨hs0, _⟩, hsr⟩ ↦ ⟨hs0, hsr⟩, fun ⟨hs0, hsr⟩ ↦ ⟨⟨hs0, hsr.le.trans hr.2⟩, hsr⟩⟩
      rw [h_ind, MeasureTheory.setIntegral_indicator measurableSet_Iio, h_inter,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact (A_Y (u r)).integral_comp_comm
        (integrableOn_katoLinearEvoY_comp_f hι_inj hι_dense d hA4 hτ hu_ball hu_cont hr.1.le
          (hr.2.trans ht.2))
    have h_f_int : IntegrableOn (fun s ↦ ι (f (u s))) (Set.Ioc 0 t) volume :=
      ((ι.continuous.comp_continuousOn
        (hA4.continuous.comp_continuousOn hu_contY)).mono
        (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h_U_int : IntegrableOn (fun s ↦ U t s (ι (f (u s)))) (Set.Ioc 0 t) volume :=
      MeasureTheory.IntegrableOn.congr_fun (ι.integrable_comp hV_int_t) (fun s hs ↦
        map_katoLinearEvoY_apply hι_inj hι_dense d hτ hu_ball hu_cont hs.1.le hs.2 ht.2 _)
        measurableSet_Ioc
    have h_inner_int : IntegrableOn
        (fun s ↦ ∫ r in Set.Ioc s t, A_Y (u r) (V r s (f (u s)))) (Set.Ioc 0 t) volume :=
      MeasureTheory.IntegrableOn.congr_fun (h_f_int.sub h_U_int) (fun s hs ↦ by
        dsimp only [Pi.sub_apply]; rw [hUs_eq s hs]; abel) measurableSet_Ioc
    have h_rhs_split : ∫ s in Set.Ioc 0 t, U t s (ι (f (u s))) =
        (∫ s in Set.Ioc 0 t, ι (f (u s))) -
          ∫ r in Set.Ioc 0 t, A_Y (u r) (∫ s in Set.Ioc 0 r, V r s (f (u s))) := by
      rw [setIntegral_congr_fun measurableSet_Ioc hUs_eq, MeasureTheory.integral_sub h_f_int
        h_inner_int, ← hK_lhs, hfubini, hK_rhs]
    have h_V0_int : IntegrableOn (fun r ↦ A_Y (u r) (V r 0 u₀)) (Set.Ioc 0 t) volume := by
      have h_cont : ContinuousOn (fun r ↦ A_Y (u r) (V r 0 u₀)) (Set.Icc 0 t) :=
        isBoundedBilinearMap_apply.continuous.comp_continuousOn
          (((hA2.continuous.comp_continuousOn hu_contY).mono (Set.Icc_subset_Icc_right ht.2)).prodMk
            ((continuousOn_katoLinearEvoY_apply hι_inj hι_dense d hτ hu_ball hu_cont u₀).comp
              (continuousOn_id.prodMk continuousOn_const)
              fun r hr ↦ ⟨le_rfl, hr.1, hr.2.trans ht.2⟩))
      exact h_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h_AYu_int : IntegrableOn (fun r ↦ A_Y (u r) (u r)) (Set.Ioc 0 t) volume := by
      have h_cont : ContinuousOn (fun r ↦ A_Y (u r) (u r)) (Set.Icc 0 t) :=
        isBoundedBilinearMap_apply.continuous.comp_continuousOn
          (((hA2.continuous.comp_continuousOn hu_contY).mono (Set.Icc_subset_Icc_right ht.2)).prodMk
            (hu_contY.mono (Set.Icc_subset_Icc_right ht.2)))
      exact h_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h_Vint_int : IntegrableOn
        (fun r ↦ A_Y (u r) (∫ s in Set.Ioc 0 r, V r s (f (u s)))) (Set.Ioc 0 t) volume :=
      MeasureTheory.IntegrableOn.congr_fun (h_AYu_int.sub h_V0_int) (fun r hr ↦ by
        dsimp only [Pi.sub_apply]
        have h_ur := hu_eq r ⟨hr.1.le, hr.2.trans ht.2⟩
        rw [h_ur, map_add]; abel) measurableSet_Ioc
    have h_A_comb : (∫ r in Set.Ioc 0 t, A_Y (u r) (V r 0 u₀)) +
        (∫ r in Set.Ioc 0 t, A_Y (u r) (∫ s in Set.Ioc 0 r, V r s (f (u s)))) =
        ∫ r in Set.Ioc 0 t, A_Y (u r) (u r) := by
      rw [← MeasureTheory.integral_add h_V0_int h_Vint_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [← map_add, ← hu_eq r ⟨hr.1.le, hr.2.trans ht.2⟩]
    have h_AYu_neg : IntegrableOn (fun r ↦ -(A_Y (u r) (u r))) (Set.Ioc 0 t) volume :=
      h_AYu_int.neg
    have h_F_eq : (∫ r in (0 : ℝ)..t, F r) =
        -(∫ r in Set.Ioc 0 t, A_Y (u r) (u r)) + ∫ r in Set.Ioc 0 t, ι (f (u r)) := by
      rw [intervalIntegral.integral_of_le ht.1]
      dsimp only [F]
      rw [MeasureTheory.integral_add h_AYu_neg h_f_int, MeasureTheory.integral_neg]
    rw [hmap_u, hU0, h_rhs_split, h_F_eq]
    rw [show ι u₀ - (∫ r in Set.Ioc 0 t, A_Y (u r) (V r 0 u₀)) +
        ((∫ s in Set.Ioc 0 t, ι (f (u s))) -
          ∫ r in Set.Ioc 0 t, A_Y (u r) (∫ s in Set.Ioc 0 r, V r s (f (u s)))) =
      ι u₀ - ((∫ r in Set.Ioc 0 t, A_Y (u r) (V r 0 u₀)) +
        ∫ r in Set.Ioc 0 t, A_Y (u r) (∫ s in Set.Ioc 0 r, V r s (f (u s)))) +
        ∫ s in Set.Ioc 0 t, ι (f (u s)) by abel]
    rw [h_A_comb]; abel
  rw [isQuasilinearSolutionOn_iff, lifespanIco_ofReal]
  refine ⟨hu_zero, hu_contY.mono Set.Ico_subset_Icc_self, fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Set.Icc 0 τ := Set.Ico_subset_Icc_self ht
  have : Fact (t ∈ Set.Icc 0 τ) := ⟨ht_Icc⟩
  have hF_int : IntervalIntegrable F volume 0 t :=
    (hF_cont.mono (Set.uIcc_of_le ht.1 ▸ Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable
  have h_deriv : HasDerivWithinAt (fun r ↦ ι u₀ + ∫ s in (0 : ℝ)..r, F s) (F t) (Set.Icc 0 τ) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right hF_int
      (hF_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hF_cont t ht_Icc)).const_add (ι u₀)
  exact (h_deriv.congr (fun s hs ↦ h_integral_eq s hs) (h_integral_eq t ht_Icc)).mono
    Set.Ico_subset_Icc_self

end ClassicalUpgrade

/-! ### 5. Main local existence theorems -/

section MainTheorems

/-- **Kato's Local Existence Theorem in an `S`-Ball**: under hypotheses `(A1)`–`(A4)` on an
admissible Hilbert-space scale `ι : Y →L[ℝ] X` with `S : Y ≃L[ℝ] X`, for every radius `r > 0`
there exist an `S`-ball radius `R_S > 0` and a positive lifespan `τ > 0` such that every initial
datum `‖u₀‖ ≤ r` admits a classical solution `u` on `lifespanIco (ENNReal.ofReal τ)` that is
continuous on `Set.Icc 0 τ`, stays in `{w : Y | ‖S w‖ ≤ R_S}`, and satisfies the Duhamel
variation-of-constants integral formula on `Set.Icc 0 τ`. -/
theorem kato_local_existence_in_S_ball
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    (S : Y ≃L[ℝ] X)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A)
    (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA3 : IsIntertwinedCommutator ι S A B)
    (hA4 : IsBiscaleLipschitz ι f)
    {r : ℝ} (hr : 0 < r) :
    ∃ (R_S : ℝ) (hRS : 0 < R_S) (τ : ℝ) (hτ : 0 < τ),
      let d := KatoBallBounds.ofHypotheses hA1 hA2 hA3 hA4 hRS
      ∀ u₀ : Y, ‖u₀‖ ≤ r →
        ∃ u : ℝ → Y,
          IsQuasilinearSolutionOn ι A_Y f u₀ (ENNReal.ofReal τ) u ∧
          ContinuousOn u (Set.Icc 0 τ) ∧
          ∃ (hu_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (u t)‖ ≤ R_S)
            (hu_cont : ContinuousOn (ι ∘ u) (Set.Icc 0 τ)),
            ∀ t ∈ Set.Icc 0 τ,
              u t = katoLinearEvoY hι_inj hι_dense d hτ hu_ball hu_cont t 0 u₀ +
                ∫ s in Set.Ioc 0 t,
                  katoLinearEvoY hι_inj hι_dense d hτ hu_ball hu_cont t s (f (u s)) := by
  let R₀ : ℝ := ‖(S : Y →L[ℝ] X)‖ * r + 1
  have hR₀ : 0 < R₀ := by positivity
  let R_S : ℝ := 2 * R₀ + 1
  have hRS : 0 < R_S := by positivity
  let d := KatoBallBounds.ofHypotheses hA1 hA2 hA3 hA4 hRS
  let C_contr : ℝ := katoContractionConst d R₀
  have hC_contr_nn : 0 ≤ C_contr := katoContractionConst_nonneg d hR₀.le
  let τ : ℝ := min 1 (min (Real.log 2 / (d.ω + d.boundB + 1))
    (min (1 / (2 * ‖(S : Y →L[ℝ] X)‖ * d.boundF + 1)) (1 / (2 * C_contr + 2))))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hτ : 0 < τ := by
    have := d.ω_nonneg; have := d.boundB_nonneg; have := d.boundF_nonneg
    exact lt_min one_pos (lt_min (div_pos hlog2 (by positivity))
      (lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (by positivity))))
  have hτ_le_one : τ ≤ 1 := min_le_left _ _
  have hτ_exp : Real.exp ((d.ω + d.boundB) * τ) ≤ 2 := by
    have h1 : τ ≤ Real.log 2 / (d.ω + d.boundB + 1) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (d.ω + d.boundB) * τ ≤ Real.log 2 := by
      have hden : 0 < d.ω + d.boundB + 1 := by
        have := d.ω_nonneg; have := d.boundB_nonneg; positivity
      have hmul := mul_le_mul_of_nonneg_left h1 (add_nonneg d.ω_nonneg d.boundB_nonneg)
      have hfrac : (d.ω + d.boundB) * (Real.log 2 / (d.ω + d.boundB + 1)) ≤ Real.log 2 := by
        rw [mul_div_assoc', div_le_iff₀ hden]
        nlinarith [hlog2]
      exact hmul.trans hfrac
    exact (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log (by norm_num))
  have hτ_int : τ * (2 * ‖(S : Y →L[ℝ] X)‖ * d.boundF) ≤ 1 := by
    have h1 : τ ≤ 1 / (2 * ‖(S : Y →L[ℝ] X)‖ * d.boundF + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hden : 0 < 2 * ‖(S : Y →L[ℝ] X)‖ * d.boundF + 1 := by
      have := d.boundF_nonneg; positivity
    have hmul := mul_le_mul_of_nonneg_right h1
      (by have := d.boundF_nonneg; positivity : 0 ≤ 2 * ‖(S : Y →L[ℝ] X)‖ * d.boundF)
    refine hmul.trans ?_
    rw [one_div_mul_eq_div, div_le_one hden]
    linarith
  have hτ_contr : C_contr * τ ≤ 1 / 2 := by
    have h1 : τ ≤ 1 / (2 * C_contr + 2) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hden : 0 < 2 * C_contr + 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hC_contr_nn
    refine hmul.trans ?_
    rw [mul_one_div, div_le_div_iff₀ hden two_pos]
    linarith
  refine ⟨R_S, hRS, τ, hτ, fun u₀ hu₀ ↦ ?_⟩
  have hu₀_S : ‖S u₀‖ ≤ R₀ :=
    ((S : Y →L[ℝ] X).le_opNorm u₀).trans
      ((mul_le_mul_of_nonneg_left hu₀ (norm_nonneg _)).trans (by dsimp [R₀]; linarith))
  obtain ⟨u, hu_zero, hu_contY, hu_ball, hu_cont, hu_fixed⟩ :=
    exists_picard_fixedPoint_in_S_ball hι_inj hι_dense S d hA4 hτ hτ_le_one hτ_exp hτ_int hR₀ rfl
      hτ_contr hu₀_S
  have hu_sol : IsQuasilinearSolutionOn ι A_Y f u₀ (ENNReal.ofReal τ) u :=
    isQuasilinearSolutionOn_of_eq_picard hι_inj hι_dense d hA2 hA4 hτ hu_zero hu_ball hu_contY
      hu_fixed
  exact ⟨u, hu_sol, hu_contY, hu_ball, hu_cont, hu_fixed⟩

/-- **Kato's Local Existence Theorem**: under hypotheses `(A1)`–`(A4)` on an admissible
Hilbert-space scale `ι : Y →L[ℝ] X` with `S : Y ≃L[ℝ] X`, for every radius `r > 0` there exists
`τ > 0` such that every initial datum `‖u₀‖ ≤ r` admits a classical solution on
`lifespanIco (ENNReal.ofReal τ)`. -/
theorem kato_local_existence
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    (S : Y ≃L[ℝ] X)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A)
    (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA3 : IsIntertwinedCommutator ι S A B)
    (hA4 : IsBiscaleLipschitz ι f)
    {r : ℝ} (hr : 0 < r) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ u₀ : Y, ‖u₀‖ ≤ r →
      ∃ u : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f u₀ (ENNReal.ofReal τ) u := by
  obtain ⟨_, _, τ, hτ, hball⟩ :=
    kato_local_existence_in_S_ball hι_inj hι_dense S hA1 hA2 hA3 hA4 hr
  exact ⟨τ, hτ, fun u₀ hu₀ ↦ let ⟨u, hu_sol, _⟩ := hball u₀ hu₀; ⟨u, hu_sol⟩⟩

end MainTheorems

end PaperLib.QuasilinearEvolution

end
