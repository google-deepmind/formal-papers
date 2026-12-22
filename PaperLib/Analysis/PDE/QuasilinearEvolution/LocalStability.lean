module

public import PaperLib.Analysis.PDE.QuasilinearEvolution.Defs
public import PaperLib.Analysis.PDE.QuasilinearEvolution.BallSteklov
public import PaperLib.Analysis.PDE.QuasilinearEvolution.LinearEvolutionX
public import PaperLib.Analysis.PDE.QuasilinearEvolution.LinearEvolutionY

import PaperLib.Analysis.PDE.QuasilinearEvolution.LocalExistence
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Kato's $S$-Duhamel Identity and Uniform Local Stability on Admissible Hilbert Scales

Establishes Kato's $S$-intertwined Duhamel identity (`S_duhamel_of_duhamel_Y`) for $Y$-valued
Duhamel solutions in a closed $S$-ball and proves Kato's uniform-on-balls local well-posedness and
continuous dependence theorem (`kato_local_wellposed`) on admissible Hilbert-space scales
$\iota : Y \hookrightarrow X$ with topological isomorphism $S : Y \simeq_L X$, without separability
assumptions on `X` or `Y`. All declarations are proved under standard Lean axioms.

## Main declarations

* `PaperLib.QuasilinearEvolution.S_duhamel_of_duhamel_Y`: transforms a `katoLinearEvoY` Duhamel
  integral identity in `Y` on `[0, τ]` into a `katoLinearEvoX` Duhamel identity for `S (u t)` in `X`
  via the Fubini theorem.
* `PaperLib.QuasilinearEvolution.kato_local_wellposed`: uniform-on-balls local existence and
  continuous dependence in `Y` on `[0, τ)` for initial data `‖u₀‖ ≤ r`, matching the local
  well-posedness hypothesis of `PaperLib.QuasilinearEvolution.kato_global_flow_of_local_wellposed`.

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

/-! ### 1. Continuity, measurability, and Fubini helpers -/

section Helpers

private lemma continuousOn_of_lipschitzOn_ball {X Y E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E]
    (S : Y ≃L[ℝ] X) (R_S C : ℝ) (hC : 0 ≤ C) (G : Y → E)
    (hG : ∀ w₁ w₂ : Y, ‖S w₁‖ ≤ R_S → ‖S w₂‖ ≤ R_S → ‖G w₁ - G w₂‖ ≤ C * ‖w₁ - w₂‖) :
    ContinuousOn G {w : Y | ‖S w‖ ≤ R_S} := by
  rw [Metric.continuousOn_iff]
  intro w₀ hw₀ ε hε
  have hK : 0 < C + 1 := by linarith
  refine ⟨ε / (C + 1), div_pos hε hK, fun w hw hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  calc ‖G w - G w₀‖ ≤ C * ‖w - w₀‖ := hG w w₀ hw hw₀
    _ ≤ (C + 1) * ‖w - w₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma aestronglyMeasurable_strongCont_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set ℝ} (hK : MeasurableSet K) (L : ℝ → E →L[ℝ] E)
    (hL : ∀ x : E, ContinuousOn (fun s ↦ L s x) K) {w : ℝ → E}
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

private lemma continuousOn_katoLinearEvoX_Icc_right {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)
    {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T)) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x : X) :
    ContinuousOn (fun s ↦ katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s x)
      (Set.Icc 0 T) := by
  refine ((continuousOn_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont x).comp
    (continuous_const.prodMk (continuous_const.min continuous_id)).continuousOn
    (s := Set.Icc 0 T) fun s hs ↦ ⟨le_min ht0 hs.1, min_le_left t s, htT⟩).congr fun s _ ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rcases le_or_gt s t with hst | hts
  · rw [min_eq_right hst]
  · rw [min_eq_left hts.le, katoLinearEvoX_of_le hι_inj hι_dense d hT hv_ball hv_cont hts.le,
      katoLinearEvoX_self, one_apply_eq_self]

private lemma integrableOn_katoLinearEvoX_apply {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)
    {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T)
    {g : ℝ → X} (hg_asm : AEStronglyMeasurable g (volume.restrict (Set.Ioc a t)))
    {M : ℝ} (hg_bd : ∀ s ∈ Set.Ioc a t, ‖g s‖ ≤ M) :
    IntegrableOn (fun s ↦ katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s (g s))
      (Set.Ioc a t) volume := by
  have hsub : Set.Ioc a t ⊆ Set.Icc 0 T := (Set.Ioc_subset_Ioc ha htT).trans Set.Ioc_subset_Icc_self
  have h_asm : AEStronglyMeasurable
      (fun s ↦ katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s (g s))
      (volume.restrict (Set.Ioc a t)) :=
    aestronglyMeasurable_strongCont_apply measurableSet_Ioc
      (fun s ↦ katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s)
      (fun x ↦ (continuousOn_katoLinearEvoX_Icc_right hι_inj hι_dense d hT hv_ball hv_cont
        (ha.trans hat) htT x).mono hsub) hg_asm
  let C : ℝ := Real.exp (d.ω * T) * max M 0
  refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' h_asm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have h_op : ‖katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s‖ ≤ Real.exp (d.ω * T) :=
    (norm_katoLinearEvoX_le hι_inj hι_dense d hT hv_ball hv_cont (ha.trans hs.1.le) hs.2
      htT).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ha, hs.1, htT])
        d.ω_nonneg))
  exact ((katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s).le_opNorm _).trans
    (mul_le_mul h_op ((hg_bd s hs).trans (le_max_left _ _)) (norm_nonneg _) (Real.exp_nonneg _))

private lemma continuousOn_katoLinearEvoX_comp_right {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)
    {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))
    {t : ℝ} (htT : t ≤ T) {S_set : Set (ℝ × ℝ)}
    (hS_sub : ∀ p ∈ S_set, 0 ≤ p.2 ∧ p.2 ≤ t)
    {w : ℝ × ℝ → X} (hw : ContinuousOn w S_set) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t p.2 (w p)) S_set := by
  let U := katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont
  let C_U : ℝ := Real.exp (d.ω * T)
  have hCU_pos : 0 < C_U := Real.exp_pos _
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousWithinAt_iff.mp (hw.continuousWithinAt hp₀)
    (ε / (2 * C_U)) (by positivity)
  have hU_pt : ContinuousWithinAt (fun p : ℝ × ℝ ↦ U t p.2 (w p₀)) S_set p₀ :=
    ((continuousOn_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont (w p₀)).comp
      (continuousOn_const.prodMk continuousOn_snd)
      fun p hp ↦ ⟨(hS_sub p hp).1, (hS_sub p hp).2, htT⟩).continuousWithinAt hp₀
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousWithinAt_iff.mp hU_pt (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist ↦ ?_⟩
  have h1 := hδ₁_spec hp (hdist.trans_le (min_le_left _ _))
  have h2 := hδ₂_spec hp (hdist.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at h1 h2 ⊢
  have hU_op : ‖U t p.2‖ ≤ C_U :=
    (norm_katoLinearEvoX_le hι_inj hι_dense d hT hv_ball hv_cont (hS_sub p hp).1
      (hS_sub p hp).2 htT).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [(hS_sub p hp).1, htT]) d.ω_nonneg))
  have hsplit : U t p.2 (w p) - U t p₀.2 (w p₀) =
      U t p.2 (w p - w p₀) + (U t p.2 (w p₀) - U t p₀.2 (w p₀)) := by
    rw [map_sub]; abel
  have h_first : ‖U t p.2 (w p - w p₀)‖ < ε / 2 := by
    calc ‖U t p.2 (w p - w p₀)‖
        ≤ ‖U t p.2‖ * ‖w p - w p₀‖ := (U t p.2).le_opNorm _
      _ ≤ C_U * ‖w p - w p₀‖ := mul_le_mul_of_nonneg_right hU_op (norm_nonneg _)
      _ < C_U * (ε / (2 * C_U)) := mul_lt_mul_of_pos_left h1 hCU_pos
      _ = ε / 2 := by field_simp [hCU_pos.ne']
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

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

private lemma continuousOn_f_comp_of_ball {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    {τ : ℝ} {u : ℝ → Y} (hu_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (u t)‖ ≤ R_S)
    (hu_contY : ContinuousOn u (Set.Icc 0 τ)) :
    ContinuousOn (fun t ↦ f (u t)) (Set.Icc 0 τ) :=
  (continuousOn_of_lipschitzOn_ball S R_S d.C₄ d.C₄_nonneg f d.f_lipschitz).comp hu_contY hu_ball

private lemma continuousOn_B_comp_of_ball {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    {τ : ℝ} {u : ℝ → Y} (hu_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (u t)‖ ≤ R_S)
    (hu_contY : ContinuousOn u (Set.Icc 0 τ)) :
    ContinuousOn (fun t ↦ B (u t)) (Set.Icc 0 τ) :=
  (continuousOn_of_lipschitzOn_ball S R_S d.C₂ d.C₂_nonneg B d.B_lipschitz).comp hu_contY hu_ball

private lemma continuousOn_A_Y_comp_of_ball {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    {τ : ℝ} {u : ℝ → Y} (hu_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (u t)‖ ≤ R_S)
    (hu_contY : ContinuousOn u (Set.Icc 0 τ)) :
    ContinuousOn (fun t ↦ A_Y (u t)) (Set.Icc 0 τ) :=
  (continuousOn_of_lipschitzOn_ball S R_S (d.C₁ * ‖ι‖) (mul_nonneg d.C₁_nonneg (norm_nonneg _)) A_Y
    fun w₁ w₂ h₁ h₂ ↦ (d.A_Y_lipschitz w₁ w₂ h₁ h₂).trans (by
      rw [← map_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left (ι.le_opNorm _) d.C₁_nonneg)).comp
    hu_contY hu_ball

private lemma continuousOn_S_duhamel_forcing {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    {τ : ℝ} {u : ℝ → Y} (hu_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (u t)‖ ≤ R_S)
    (hu_contY : ContinuousOn u (Set.Icc 0 τ)) :
    ContinuousOn (fun s ↦ S (f (u s)) - B (u s) (S (u s))) (Set.Icc 0 τ) :=
  (S.continuous.comp_continuousOn (continuousOn_f_comp_of_ball d hu_ball hu_contY)).sub
    (isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((continuousOn_B_comp_of_ball d hu_ball hu_contY).prodMk
        (S.continuous.comp_continuousOn hu_contY)))

end Helpers

/-! ### 2. Kato's $S$-Duhamel identity -/

section SDuhamel

/-- **Kato's $S$-Duhamel Identity**: if a continuous curve `u : ℝ → Y` stays inside the closed
`S`-ball `{w : Y | ‖S w‖ ≤ R_S}` on `[0, τ]` (`τ > 0`) and satisfies the `Y`-valued Duhamel
equation for `katoLinearEvoY` with forcing `f ∘ u`, then `S ∘ u` satisfies the `X`-valued Duhamel
equation for `katoLinearEvoX` with forcing `s ↦ S (f (u s)) - B (u s) (S (u s))` on `[0, τ]`,
without separability assumptions on `X` or `Y`. -/
theorem S_duhamel_of_duhamel_Y
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
    {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S)
    {τ : ℝ} (hτ : 0 < τ) {u₀ : Y} {u : ℝ → Y}
    (hu_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (u t)‖ ≤ R_S)
    (hu_contY : ContinuousOn u (Set.Icc 0 τ))
    (hu_eq : ∀ t ∈ Set.Icc 0 τ,
      u t = katoLinearEvoY hι_inj hι_dense d hτ hu_ball
          (ι.continuous.comp_continuousOn hu_contY) t 0 u₀ +
        ∫ s in Set.Ioc 0 t,
          katoLinearEvoY hι_inj hι_dense d hτ hu_ball
            (ι.continuous.comp_continuousOn hu_contY) t s (f (u s))) :
    ∀ t ∈ Set.Icc 0 τ,
      S (u t) =
        katoLinearEvoX hι_inj hι_dense d hτ hu_ball
            (ι.continuous.comp_continuousOn hu_contY) t 0 (S u₀) +
          ∫ s in Set.Ioc 0 t,
            katoLinearEvoX hι_inj hι_dense d hτ hu_ball
              (ι.continuous.comp_continuousOn hu_contY) t s
              (S (f (u s)) - B (u s) (S (u s))) := by
  intro t ht
  let hu_cont : ContinuousOn (ι ∘ u) (Set.Icc 0 τ) := ι.continuous.comp_continuousOn hu_contY
  let V := katoLinearEvoY hι_inj hι_dense d hτ hu_ball hu_cont
  let U := katoLinearEvoX hι_inj hι_dense d hτ hu_ball hu_cont
  have hf_cont : ContinuousOn (fun s ↦ f (u s)) (Set.Icc 0 τ) :=
    continuousOn_f_comp_of_ball d hu_ball hu_contY
  have hB_cont : ContinuousOn (fun s ↦ B (u s)) (Set.Icc 0 τ) :=
    continuousOn_B_comp_of_ball d hu_ball hu_contY
  have hV_int : ∀ {r : ℝ}, 0 ≤ r → r ≤ t →
      IntegrableOn (fun s ↦ V r s (f (u s))) (Set.Ioc 0 r) volume := fun {r} hr0 hrt ↦
    integrableOn_katoLinearEvoY_apply hι_inj hι_dense d hτ hu_ball hu_cont hr0 (hrt.trans ht.2)
      ((hf_cont.mono ((Set.Ioc_subset_Ioc_right (hrt.trans ht.2)).trans
        Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)
      fun s hs ↦ d.f_norm_le (u s) (hu_ball s ⟨hs.1.le, hs.2.trans (hrt.trans ht.2)⟩)
  have hS_comm : S (∫ s in Set.Ioc 0 t, V t s (f (u s))) =
      ∫ s in Set.Ioc 0 t, S (V t s (f (u s))) :=
    ((S : Y →L[ℝ] X).integral_comp_comm (hV_int ht.1 le_rfl)).symm
  have hSV0 : S (V t 0 u₀) =
      U t 0 (S u₀) - ∫ r in Set.Ioc 0 t, U t r (B (u r) (S (V r 0 u₀))) :=
    S_katoLinearEvoY_apply_eq_duhamel hι_inj hι_dense d hτ hu_ball hu_cont le_rfl ht.1 ht.2 u₀
  have hSVs : ∀ s ∈ Set.Ioc 0 t, S (V t s (f (u s))) =
      U t s (S (f (u s))) -
        ∫ r in Set.Ioc s t, U t r (B (u r) (S (V r s (f (u s))))) := fun s hs ↦
    S_katoLinearEvoY_apply_eq_duhamel hι_inj hι_dense d hτ hu_ball hu_cont hs.1.le hs.2 ht.2
      (f (u s))
  let K : ℝ → ℝ → X := fun s r ↦
    if s < r then U t r (B (u r) (S (V r s (f (u s))))) else 0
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
    have hV_pair : ContinuousOn (fun p : ℝ × ℝ ↦ V p.2 p.1 (f (u p.1))) S_le :=
      continuousOn_katoLinearEvoY_comp_pair hι_inj hι_dense d hτ hu_ball hu_cont ht.2
        (hf_cont.mono (Set.Icc_subset_Icc_right ht.2))
    have hB_pair : ContinuousOn (fun p : ℝ × ℝ ↦ B (u p.2)) S_le :=
      hB_cont.comp continuousOn_snd fun p hp ↦ ⟨hp.1.trans hp.2.1, hp.2.2.trans ht.2⟩
    have hBSV_pair : ContinuousOn (fun p : ℝ × ℝ ↦ B (u p.2) (S (V p.2 p.1 (f (u p.1))))) S_le :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (hB_pair.prodMk (S.continuous.comp_continuousOn hV_pair))
    have hprod_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ U t p.2 (B (u p.2) (S (V p.2 p.1 (f (u p.1)))))) S_lt :=
      (continuousOn_katoLinearEvoX_comp_right hι_inj hι_dense d hτ hu_ball hu_cont ht.2
        (S_set := S_le) (fun p hp ↦ ⟨hp.1.trans hp.2.1, hp.2.2⟩) hBSV_pair).mono
          Set.inter_subset_left
    have h_ind_asm : AEStronglyMeasurable
        (S_lt.indicator (fun p : ℝ × ℝ ↦ U t p.2 (B (u p.2) (S (V p.2 p.1 (f (u p.1)))))))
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
    let M_K : ℝ := Real.exp (d.ω * τ) * d.boundB *
      (Real.exp ((d.ω + d.boundB) * τ) * ‖(S : Y →L[ℝ] X)‖ * d.boundF)
    have hMK_nn : 0 ≤ M_K := by
      have := d.boundB_nonneg; have := d.boundF_nonneg; positivity
    refine MeasureTheory.Integrable.of_bound hK_asm M_K ?_
    rw [MeasureTheory.Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    dsimp only [Function.uncurry, K]
    by_cases hlt : p.1 < p.2
    · simp only [hlt, ↓reduceIte]
      have hU_bd : ‖U t p.2‖ ≤ Real.exp (d.ω * τ) :=
        (norm_katoLinearEvoX_le hι_inj hι_dense d hτ hu_ball hu_cont hp.2.1.le hp.2.2 ht.2).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hp.2.1, ht.2])
            d.ω_nonneg))
      have hB_bd : ‖B (u p.2)‖ ≤ d.boundB :=
        d.B_norm_le (u p.2) (hu_ball p.2 ⟨hp.2.1.le, hp.2.2.trans ht.2⟩)
      have hSV_bd : ‖S (V p.2 p.1 (f (u p.1)))‖ ≤
          Real.exp ((d.ω + d.boundB) * τ) * ‖(S : Y →L[ℝ] X)‖ * d.boundF := by
        have h1 := norm_S_katoLinearEvoY_apply_le hι_inj hι_dense d hτ hu_ball hu_cont
          hp.1.1.le hlt.le (hp.2.2.trans ht.2) (f (u p.1))
        have hexp : Real.exp ((d.ω + d.boundB) * (p.2 - p.1)) ≤ Real.exp ((d.ω + d.boundB) * τ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hp.1.1, hp.2.2, ht.2])
            (add_nonneg d.ω_nonneg d.boundB_nonneg))
        have hSf : ‖S (f (u p.1))‖ ≤ ‖(S : Y →L[ℝ] X)‖ * d.boundF :=
          ((S : Y →L[ℝ] X).le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (d.f_norm_le (u p.1) (hu_ball p.1 ⟨hp.1.1.le, hp.1.2.trans ht.2⟩)) (norm_nonneg _))
        exact h1.trans ((mul_le_mul hexp hSf (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
          (by ring))
      calc ‖U t p.2 (B (u p.2) (S (V p.2 p.1 (f (u p.1)))))‖
          ≤ ‖U t p.2‖ * (‖B (u p.2)‖ * ‖S (V p.2 p.1 (f (u p.1)))‖) :=
            ((U t p.2).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((B (u p.2)).le_opNorm _) (norm_nonneg _))
        _ ≤ M_K := (mul_le_mul hU_bd (mul_le_mul hB_bd hSV_bd (norm_nonneg _) d.boundB_nonneg)
            (by positivity) (Real.exp_nonneg _)).trans_eq (by dsimp [M_K]; ring)
    · simp only [hlt, ↓reduceIte, norm_zero]; exact hMK_nn
  have hfubini := MeasureTheory.integral_integral_swap hK_int
  have hK_lhs : (∫ s in Set.Ioc 0 t, ∫ r in Set.Ioc 0 t, K s r) =
      ∫ s in Set.Ioc 0 t, ∫ r in Set.Ioc s t, U t r (B (u r) (S (V r s (f (u s))))) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have h_ind : (fun r ↦ K s r) =
        (Set.Ioi s).indicator (fun r ↦ U t r (B (u r) (S (V r s (f (u s)))))) :=
      funext fun r ↦ by rw [Set.indicator_apply]; simp only [Set.mem_Ioi]; rfl
    have h_inter : Set.Ioc 0 t ∩ Set.Ioi s = Set.Ioc s t := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun ⟨⟨_, hrt⟩, hsr⟩ ↦ ⟨hsr, hrt⟩, fun ⟨hsr, hrt⟩ ↦ ⟨⟨hs.1.trans hsr, hrt⟩, hsr⟩⟩
    rw [h_ind, MeasureTheory.setIntegral_indicator measurableSet_Ioi, h_inter]
  have hK_rhs : (∫ r in Set.Ioc 0 t, ∫ s in Set.Ioc 0 t, K s r) =
      ∫ r in Set.Ioc 0 t, U t r (B (u r) (S (∫ s in Set.Ioc 0 r, V r s (f (u s))))) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have h_ind : (fun s ↦ K s r) =
        (Set.Iio r).indicator (fun s ↦ U t r (B (u r) (S (V r s (f (u s)))))) :=
      funext fun s ↦ by rw [Set.indicator_apply]; simp only [Set.mem_Iio]; rfl
    have h_inter : Set.Ioc 0 t ∩ Set.Iio r = Set.Ioo 0 r := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨⟨hs0, _⟩, hsr⟩ ↦ ⟨hs0, hsr⟩, fun ⟨hs0, hsr⟩ ↦ ⟨⟨hs0, hsr.le.trans hr.2⟩, hsr⟩⟩
    rw [h_ind, MeasureTheory.setIntegral_indicator measurableSet_Iio, h_inter,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact ((U t r).comp ((B (u r)).comp (S : Y →L[ℝ] X))).integral_comp_comm
      (hV_int hr.1.le hr.2)
  have h_USf_int : IntegrableOn (fun s ↦ U t s (S (f (u s)))) (Set.Ioc 0 t) volume :=
    integrableOn_katoLinearEvoX_apply hι_inj hι_dense d hτ hu_ball hu_cont le_rfl ht.1 ht.2
      ((S.continuous.comp_continuousOn hf_cont).mono
        ((Set.Ioc_subset_Ioc_right ht.2).trans Set.Ioc_subset_Icc_self) |>.aestronglyMeasurable
          measurableSet_Ioc)
      fun s hs ↦ ((S : Y →L[ℝ] X).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (d.f_norm_le (u s) (hu_ball s ⟨hs.1.le, hs.2.trans ht.2⟩))
          (norm_nonneg _))
  have h_SV_int : IntegrableOn (fun s ↦ S (V t s (f (u s)))) (Set.Ioc 0 t) volume :=
    (S : Y →L[ℝ] X).integrable_comp (hV_int ht.1 le_rfl)
  have h_inner_int : IntegrableOn
      (fun s ↦ ∫ r in Set.Ioc s t, U t r (B (u r) (S (V r s (f (u s)))))) (Set.Ioc 0 t) volume :=
    MeasureTheory.IntegrableOn.congr_fun (h_USf_int.sub h_SV_int) (fun s hs ↦ by
      dsimp only [Pi.sub_apply]; rw [hSVs s hs]; abel) measurableSet_Ioc
  have h_UBV0_int : IntegrableOn (fun r ↦ U t r (B (u r) (S (V r 0 u₀)))) (Set.Ioc 0 t) volume := by
    have hV0_cont : ContinuousOn (fun r ↦ V r 0 u₀) (Set.Icc 0 t) :=
      (continuousOn_katoLinearEvoY_apply hι_inj hι_dense d hτ hu_ball hu_cont u₀).comp
        (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨le_rfl, hr.1, hr.2.trans ht.2⟩
    have hBSV0_cont : ContinuousOn (fun r ↦ B (u r) (S (V r 0 u₀))) (Set.Icc 0 t) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hB_cont.mono (Set.Icc_subset_Icc_right ht.2)).prodMk
          (S.continuous.comp_continuousOn hV0_cont))
    exact integrableOn_katoLinearEvoX_apply hι_inj hι_dense d hτ hu_ball hu_cont le_rfl ht.1 ht.2
      ((hBSV0_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      fun r hr ↦ ((B _).le_opNorm _).trans (mul_le_mul
        (d.B_norm_le (u r) (hu_ball r ⟨hr.1.le, hr.2.trans ht.2⟩))
        ((norm_S_katoLinearEvoY_apply_le hι_inj hι_dense d hτ hu_ball hu_cont le_rfl hr.1.le
          (hr.2.trans ht.2) u₀).trans (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.1, hr.2, ht.2])
              (add_nonneg d.ω_nonneg d.boundB_nonneg))) (norm_nonneg _)))
        (norm_nonneg _) d.boundB_nonneg)
  have h_UBSu_int : IntegrableOn (fun r ↦ U t r (B (u r) (S (u r)))) (Set.Ioc 0 t) volume := by
    have hBSu_cont : ContinuousOn (fun r ↦ B (u r) (S (u r))) (Set.Icc 0 τ) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (hB_cont.prodMk (S.continuous.comp_continuousOn hu_contY))
    exact integrableOn_katoLinearEvoX_apply hι_inj hι_dense d hτ hu_ball hu_cont le_rfl ht.1 ht.2
      ((hBSu_cont.mono ((Set.Ioc_subset_Ioc_right ht.2).trans Set.Ioc_subset_Icc_self)
        |>.aestronglyMeasurable measurableSet_Ioc))
      fun r hr ↦ ((B _).le_opNorm _).trans (mul_le_mul
        (d.B_norm_le (u r) (hu_ball r ⟨hr.1.le, hr.2.trans ht.2⟩))
        (hu_ball r ⟨hr.1.le, hr.2.trans ht.2⟩) (norm_nonneg _) d.boundB_nonneg)
  have h_UBint_int : IntegrableOn
      (fun r ↦ U t r (B (u r) (S (∫ s in Set.Ioc 0 r, V r s (f (u s)))))) (Set.Ioc 0 t) volume :=
    MeasureTheory.IntegrableOn.congr_fun (h_UBSu_int.sub h_UBV0_int) (fun r hr ↦ by
      dsimp only [Pi.sub_apply]
      rw [hu_eq r ⟨hr.1.le, hr.2.trans ht.2⟩, map_add, map_add, map_add]; abel) measurableSet_Ioc
  have h_comb : (∫ r in Set.Ioc 0 t, U t r (B (u r) (S (V r 0 u₀)))) +
      (∫ r in Set.Ioc 0 t, U t r (B (u r) (S (∫ s in Set.Ioc 0 r, V r s (f (u s)))))) =
      ∫ r in Set.Ioc 0 t, U t r (B (u r) (S (u r))) := by
    rw [← MeasureTheory.integral_add h_UBV0_int h_UBint_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [← map_add, ← map_add, ← map_add, ← hu_eq r ⟨hr.1.le, hr.2.trans ht.2⟩]
  have h_rhs_sub : (∫ s in Set.Ioc 0 t, U t s (S (f (u s)) - B (u s) (S (u s)))) =
      (∫ s in Set.Ioc 0 t, U t s (S (f (u s)))) -
        ∫ s in Set.Ioc 0 t, U t s (B (u s) (S (u s))) := by
    rw [← MeasureTheory.integral_sub h_USf_int h_UBSu_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [map_sub]
  have h_sv_eq : (∫ s in Set.Ioc 0 t, S (V t s (f (u s)))) =
      (∫ s in Set.Ioc 0 t, U t s (S (f (u s)))) -
        ∫ r in Set.Ioc 0 t, U t r (B (u r) (S (∫ s in Set.Ioc 0 r, V r s (f (u s))))) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hSVs,
      MeasureTheory.integral_sub h_USf_int h_inner_int, ← hK_lhs, hfubini, hK_rhs]
  rw [hu_eq t ht, map_add, hS_comm, hSV0, h_sv_eq, h_rhs_sub]
  rw [show (U t 0 (S u₀) - ∫ r in Set.Ioc 0 t, U t r (B (u r) (S (V r 0 u₀)))) +
      ((∫ s in Set.Ioc 0 t, U t s (S (f (u s)))) -
        ∫ r in Set.Ioc 0 t, U t r (B (u r) (S (∫ s in Set.Ioc 0 r, V r s (f (u s)))))) =
      U t 0 (S u₀) + (∫ s in Set.Ioc 0 t, U t s (S (f (u s)))) -
        ((∫ r in Set.Ioc 0 t, U t r (B (u r) (S (V r 0 u₀)))) +
          ∫ r in Set.Ioc 0 t, U t r (B (u r) (S (∫ s in Set.Ioc 0 r, V r s (f (u s)))))) by abel]
  rw [h_comb]; abel

end SDuhamel

/-! ### 3. `X`-Gronwall, `S`-Gronwall, and `kato_local_wellposed` -/

section LocalWellposed

private noncomputable def katoXGronwallConst {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
    (d : KatoBallBounds ι S A A_Y B f R_S) (τ R_S_val : ℝ) : ℝ :=
  let M_X : ℝ := Real.exp (d.ω * τ)
  let M_Y : ℝ := ‖(S.symm : X →L[ℝ] Y)‖ * Real.exp ((d.ω + d.boundB) * τ)
  let K_X : ℝ := M_X * (d.C₁ * M_Y * R_S_val + d.C₃ +
    τ * (d.C₁ * M_Y * ‖(S : Y →L[ℝ] X)‖ * d.boundF))
  M_X * ‖ι‖ * Real.exp (K_X * τ)

private lemma katoXGronwallConst_nonneg {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
    (d : KatoBallBounds ι S A A_Y B f R_S) (τ R_S_val : ℝ) :
    0 ≤ katoXGronwallConst d τ R_S_val := by
  dsimp [katoXGronwallConst]; positivity

private lemma norm_map_sub_le_of_duhamel_Y {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι)
    (hι_dense : Dense (Set.range ι)) {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X}
    {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
    (d : KatoBallBounds ι S A A_Y B f R_S) {τ : ℝ} (hτ : 0 < τ)
    {u₀ v₀ : Y} {u v : ℝ → Y}
    (hu_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (u t)‖ ≤ R_S) (hu_contY : ContinuousOn u (Set.Icc 0 τ))
    (hu_eq : ∀ t ∈ Set.Icc 0 τ,
      u t = katoLinearEvoY hι_inj hι_dense d hτ hu_ball
          (ι.continuous.comp_continuousOn hu_contY) t 0 u₀ +
        ∫ s in Set.Ioc 0 t,
          katoLinearEvoY hι_inj hι_dense d hτ hu_ball
            (ι.continuous.comp_continuousOn hu_contY) t s (f (u s)))
    (hv_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (v t)‖ ≤ R_S) (hv_contY : ContinuousOn v (Set.Icc 0 τ))
    (hv_eq : ∀ t ∈ Set.Icc 0 τ,
      v t = katoLinearEvoY hι_inj hι_dense d hτ hv_ball
          (ι.continuous.comp_continuousOn hv_contY) t 0 v₀ +
        ∫ s in Set.Ioc 0 t,
          katoLinearEvoY hι_inj hι_dense d hτ hv_ball
            (ι.continuous.comp_continuousOn hv_contY) t s (f (v s))) :
    ∀ t ∈ Set.Icc 0 τ, ‖ι (v t) - ι (u t)‖ ≤ katoXGronwallConst d τ R_S * ‖v₀ - u₀‖ := by
  let hu_cont : ContinuousOn (ι ∘ u) (Set.Icc 0 τ) := ι.continuous.comp_continuousOn hu_contY
  let hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 τ) := ι.continuous.comp_continuousOn hv_contY
  let V_u := katoLinearEvoY hι_inj hι_dense d hτ hu_ball hu_cont
  let U_u := katoLinearEvoX hι_inj hι_dense d hτ hu_ball hu_cont
  let V_v := katoLinearEvoY hι_inj hι_dense d hτ hv_ball hv_cont
  let U_v := katoLinearEvoX hι_inj hι_dense d hτ hv_ball hv_cont
  let M_X : ℝ := Real.exp (d.ω * τ)
  let M_Y : ℝ := ‖(S.symm : X →L[ℝ] Y)‖ * Real.exp ((d.ω + d.boundB) * τ)
  have hMY_nn : 0 ≤ M_Y := by positivity
  let K_X : ℝ := M_X * (d.C₁ * M_Y * R_S + d.C₃ +
    τ * (d.C₁ * M_Y * ‖(S : Y →L[ℝ] X)‖ * d.boundF))
  have hKX_nn : 0 ≤ K_X := by
    have := d.C₁_nonneg; have := d.C₃_nonneg; have := d.boundF_nonneg; have := d.R_S_pos.le
    positivity
  let φ : ℝ → ℝ := fun t ↦ ‖ι (v t) - ι (u t)‖
  have hφ_cont : ContinuousOn φ (Set.Icc 0 τ) := (hv_cont.sub hu_cont).norm
  have hu₀_S : ‖S u₀‖ ≤ R_S := by
    have h0 := hu_eq 0 ⟨le_rfl, hτ.le⟩
    simp only [katoLinearEvoY_self_apply, Set.Ioc_self, MeasureTheory.setIntegral_empty,
      add_zero] at h0
    rw [← h0]; exact hu_ball 0 ⟨le_rfl, hτ.le⟩
  have hAYu_cont : ContinuousOn (fun r ↦ A_Y (u r)) (Set.Icc 0 τ) :=
    continuousOn_A_Y_comp_of_ball d hu_ball hu_contY
  have hAYv_cont : ContinuousOn (fun r ↦ A_Y (v r)) (Set.Icc 0 τ) :=
    continuousOn_A_Y_comp_of_ball d hv_ball hv_contY
  have hfu_cont : ContinuousOn (fun r ↦ f (u r)) (Set.Icc 0 τ) :=
    continuousOn_f_comp_of_ball d hu_ball hu_contY
  have hfv_cont : ContinuousOn (fun r ↦ f (v r)) (Set.Icc 0 τ) :=
    continuousOn_f_comp_of_ball d hv_ball hv_contY
  have hUX_bd : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ τ → ‖U_v b a‖ ≤ M_X := fun {a b} ha hab hb ↦
    (norm_katoLinearEvoX_le hι_inj hι_dense d hτ hv_ball hv_cont ha hab hb).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) d.ω_nonneg))
  have hVY_bd : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ τ → ∀ y : Y,
      ‖V_u b a y‖ ≤ M_Y * ‖S y‖ := fun {a b} ha hab hb y ↦ by
    have h_exp : Real.exp ((d.ω + d.boundB) * (b - a)) ≤ Real.exp ((d.ω + d.boundB) * τ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ha, hb])
        (add_nonneg d.ω_nonneg d.boundB_nonneg))
    have hS_bd := (norm_S_katoLinearEvoY_apply_le hι_inj hι_dense d hτ hu_ball hu_cont ha hab hb
      y).trans (mul_le_mul_of_nonneg_right h_exp (norm_nonneg _))
    exact (show ‖V_u b a y‖ = ‖S.symm (S (V_u b a y))‖ by rw [S.symm_apply_apply]).trans_le
      (((S.symm : X →L[ℝ] Y).le_opNorm _).trans ((mul_le_mul_of_nonneg_left hS_bd
        (norm_nonneg _)).trans_eq (by dsimp [M_Y]; ring)))
  have h_gron : ∀ t ∈ Set.Icc 0 τ, φ t ≤ M_X * ‖ι‖ * ‖v₀ - u₀‖ + K_X * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    have hVu_int : IntegrableOn (fun s ↦ V_u t s (f (u s))) (Set.Ioc 0 t) volume :=
      integrableOn_katoLinearEvoY_apply hι_inj hι_dense d hτ hu_ball hu_cont ht.1 ht.2
        ((hfu_cont.mono ((Set.Ioc_subset_Ioc_right ht.2).trans
          Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)
        fun s hs ↦ d.f_norm_le (u s) (hu_ball s ⟨hs.1.le, hs.2.trans ht.2⟩)
    have hVv_int : IntegrableOn (fun s ↦ V_v t s (f (v s))) (Set.Ioc 0 t) volume :=
      integrableOn_katoLinearEvoY_apply hι_inj hι_dense d hτ hv_ball hv_cont ht.1 ht.2
        ((hfv_cont.mono ((Set.Ioc_subset_Ioc_right ht.2).trans
          Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)
        fun s hs ↦ d.f_norm_le (v s) (hv_ball s ⟨hs.1.le, hs.2.trans ht.2⟩)
    have hmap_u : ι (u t) = U_u t 0 (ι u₀) + ∫ s in Set.Ioc 0 t, U_u t s (ι (f (u s))) := by
      rw [hu_eq t ht, map_add, map_katoLinearEvoY_apply hι_inj hι_dense d hτ hu_ball hu_cont
        le_rfl ht.1 ht.2, ← ι.integral_comp_comm hVu_int]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        map_katoLinearEvoY_apply hι_inj hι_dense d hτ hu_ball hu_cont hs.1.le hs.2 ht.2 _
    have hmap_v : ι (v t) = U_v t 0 (ι v₀) + ∫ s in Set.Ioc 0 t, U_v t s (ι (f (v s))) := by
      rw [hv_eq t ht, map_add, map_katoLinearEvoY_apply hι_inj hι_dense d hτ hv_ball hv_cont
        le_rfl ht.1 ht.2, ← ι.integral_comp_comm hVv_int]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        map_katoLinearEvoY_apply hι_inj hι_dense d hτ hv_ball hv_cont hs.1.le hs.2 ht.2 _
    have hUvv_int : IntegrableOn (fun s ↦ U_v t s (ι (f (v s)))) (Set.Ioc 0 t) volume :=
      MeasureTheory.IntegrableOn.congr_fun (ι.integrable_comp hVv_int) (fun s hs ↦
        map_katoLinearEvoY_apply hι_inj hι_dense d hτ hv_ball hv_cont hs.1.le hs.2 ht.2 _)
        measurableSet_Ioc
    have hUuu_int : IntegrableOn (fun s ↦ U_u t s (ι (f (u s)))) (Set.Ioc 0 t) volume :=
      MeasureTheory.IntegrableOn.congr_fun (ι.integrable_comp hVu_int) (fun s hs ↦
        map_katoLinearEvoY_apply hι_inj hι_dense d hτ hu_ball hu_cont hs.1.le hs.2 ht.2 _)
        measurableSet_Ioc
    have hUvu_int : IntegrableOn (fun s ↦ U_v t s (ι (f (u s)))) (Set.Ioc 0 t) volume :=
      integrableOn_katoLinearEvoX_apply hι_inj hι_dense d hτ hv_ball hv_cont le_rfl ht.1 ht.2
        ((ι.continuous.comp_continuousOn hfu_cont |>.mono ((Set.Ioc_subset_Ioc_right ht.2).trans
          Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)
        fun s hs ↦ (ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (d.f_norm_le (u s) (hu_ball s ⟨hs.1.le, hs.2.trans ht.2⟩)) (norm_nonneg _))
    have hint_split : (∫ s in Set.Ioc 0 t, U_v t s (ι (f (v s)))) -
        ∫ s in Set.Ioc 0 t, U_u t s (ι (f (u s))) =
        (∫ s in Set.Ioc 0 t, U_v t s (ι (f (v s)) - ι (f (u s)))) +
          ∫ s in Set.Ioc 0 t, (U_v t s (ι (f (u s))) - U_u t s (ι (f (u s)))) := by
      have h1 : (∫ s in Set.Ioc 0 t, U_v t s (ι (f (v s)) - ι (f (u s)))) =
          (∫ s in Set.Ioc 0 t, U_v t s (ι (f (v s)))) -
            ∫ s in Set.Ioc 0 t, U_v t s (ι (f (u s))) := by
        rw [← MeasureTheory.integral_sub hUvv_int hUvu_int]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ map_sub _ _ _
      rw [h1, MeasureTheory.integral_sub hUvu_int hUuu_int]; abel
    have hterm1 : ‖U_v t 0 (ι (v₀ - u₀))‖ ≤ M_X * ‖ι‖ * ‖v₀ - u₀‖ :=
      ((U_v t 0).le_opNorm _).trans ((mul_le_mul (hUX_bd le_rfl ht.1 ht.2) (ι.le_opNorm _)
        (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring))
    have hφ_int : IntegrableOn φ (Set.Ioc 0 t) volume :=
      (hφ_cont.mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hterm2 : ‖U_v t 0 (ι u₀) - U_u t 0 (ι u₀)‖ ≤
        M_X * d.C₁ * M_Y * R_S * ∫ r in Set.Ioc 0 t, φ r := by
      rw [katoLinearEvoX_sub_katoLinearEvoX_apply_eq_integral hι_inj hι_dense d hτ hv_ball hv_cont
        hu_ball hu_cont le_rfl ht.1 ht.2 u₀]
      have hVu0_cont : ContinuousOn (fun r ↦ V_u r 0 u₀) (Set.Icc 0 t) :=
        (continuousOn_katoLinearEvoY_apply hι_inj hι_dense d hτ hu_ball hu_cont u₀).comp
          (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨le_rfl, hr.1, hr.2.trans ht.2⟩
      have h_in_cont : ContinuousOn (fun r ↦ (A_Y (u r) - A_Y (v r)) (V_u r 0 u₀))
          (Set.Icc 0 t) :=
        isBoundedBilinearMap_apply.continuous.comp_continuousOn
          (((hAYu_cont.sub hAYv_cont).mono (Set.Icc_subset_Icc_right ht.2)).prodMk hVu0_cont)
      have h_int2 : IntegrableOn (fun r ↦ U_v t r ((A_Y (u r) - A_Y (v r)) (V_u r 0 u₀)))
          (Set.Ioc 0 t) volume :=
        integrableOn_katoLinearEvoX_apply hι_inj hι_dense d hτ hv_ball hv_cont le_rfl ht.1 ht.2
          ((h_in_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
          fun r hr ↦ by
            have hr_Icc : r ∈ Set.Icc 0 τ := ⟨hr.1.le, hr.2.trans ht.2⟩
            have hA_bd : ‖A_Y (u r) - A_Y (v r)‖ ≤ 2 * d.boundA :=
              (norm_sub_le _ _).trans (by
                linarith [d.A_Y_norm_le (u r) (hu_ball r hr_Icc),
                  d.A_Y_norm_le (v r) (hv_ball r hr_Icc)])
            exact ((A_Y (u r) - A_Y (v r)).le_opNorm _).trans (mul_le_mul hA_bd
              ((hVY_bd le_rfl hr.1.le (hr.2.trans ht.2) u₀).trans
                (mul_le_mul_of_nonneg_left hu₀_S hMY_nn))
              (norm_nonneg _) (by have := d.boundA_nonneg; positivity))
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hmono := MeasureTheory.setIntegral_mono_on h_int2.norm
        (hφ_int.const_mul (M_X * d.C₁ * M_Y * R_S)) measurableSet_Ioc fun r hr ↦ by
          have hr_Icc : r ∈ Set.Icc 0 τ := ⟨hr.1.le, hr.2.trans ht.2⟩
          have hA : ‖A_Y (u r) - A_Y (v r)‖ ≤ d.C₁ * φ r :=
            (d.A_Y_lipschitz (u r) (v r) (hu_ball r hr_Icc) (hv_ball r hr_Icc)).trans_eq
              (by simp only [φ, norm_sub_rev])
          have hV := (hVY_bd le_rfl hr.1.le (hr.2.trans ht.2) u₀).trans
            (mul_le_mul_of_nonneg_left hu₀_S hMY_nn)
          calc ‖U_v t r ((A_Y (u r) - A_Y (v r)) (V_u r 0 u₀))‖
              ≤ ‖U_v t r‖ * (‖A_Y (u r) - A_Y (v r)‖ * ‖V_u r 0 u₀‖) :=
                ((U_v t r).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left ((A_Y _ - A_Y _).le_opNorm _) (norm_nonneg _))
            _ ≤ M_X * ((d.C₁ * φ r) * (M_Y * R_S)) :=
              mul_le_mul (hUX_bd hr.1.le hr.2 ht.2) (mul_le_mul hA hV (norm_nonneg _)
                (mul_nonneg d.C₁_nonneg (norm_nonneg _))) (by positivity) (Real.exp_nonneg _)
            _ = M_X * d.C₁ * M_Y * R_S * φ r := by ring
      rwa [MeasureTheory.integral_const_mul] at hmono
    have hterm3 : ‖∫ s in Set.Ioc 0 t, U_v t s (ι (f (v s)) - ι (f (u s)))‖ ≤
        M_X * d.C₃ * ∫ r in Set.Ioc 0 t, φ r := by
      have h_int3 : IntegrableOn (fun s ↦ U_v t s (ι (f (v s)) - ι (f (u s))))
          (Set.Ioc 0 t) volume :=
        MeasureTheory.IntegrableOn.congr_fun (hUvv_int.sub hUvu_int) (fun s _ ↦ by
          dsimp only [Pi.sub_apply]; rw [map_sub]) measurableSet_Ioc
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hmono := MeasureTheory.setIntegral_mono_on h_int3.norm
        (hφ_int.const_mul (M_X * d.C₃)) measurableSet_Ioc fun s hs ↦ by
          have hs_Icc : s ∈ Set.Icc 0 τ := ⟨hs.1.le, hs.2.trans ht.2⟩
          exact ((U_v t s).le_opNorm _).trans ((mul_le_mul (hUX_bd hs.1.le hs.2 ht.2)
            (d.map_f_lipschitz (v s) (u s) (hv_ball s hs_Icc) (hu_ball s hs_Icc))
            (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring))
      rwa [MeasureTheory.integral_const_mul] at hmono
    let C₄_const : ℝ := M_X * d.C₁ * M_Y * ‖(S : Y →L[ℝ] X)‖ * d.boundF
    have hC₄_nn : 0 ≤ C₄_const := by
      have := d.C₁_nonneg; have := d.boundF_nonneg; positivity
    have hterm4 : ‖∫ s in Set.Ioc 0 t, (U_v t s (ι (f (u s))) - U_u t s (ι (f (u s))))‖ ≤
        τ * C₄_const * ∫ r in Set.Ioc 0 t, φ r := by
      have hpt4 : ∀ s ∈ Set.Ioc 0 t,
          ‖U_v t s (ι (f (u s))) - U_u t s (ι (f (u s)))‖ ≤
            C₄_const * ∫ r in Set.Ioc 0 t, φ r := fun s hs ↦ by
        rw [katoLinearEvoX_sub_katoLinearEvoX_apply_eq_integral hι_inj hι_dense d hτ hv_ball hv_cont
          hu_ball hu_cont hs.1.le hs.2 ht.2 (f (u s))]
        have hVus_cont : ContinuousOn (fun r ↦ V_u r s (f (u s))) (Set.Icc s t) :=
          (continuousOn_katoLinearEvoY_apply hι_inj hι_dense d hτ hu_ball hu_cont
            (f (u s))).comp (continuousOn_id.prodMk continuousOn_const)
            fun r hr ↦ ⟨hs.1.le, hr.1, hr.2.trans ht.2⟩
        have h_in4_cont : ContinuousOn
            (fun r ↦ (A_Y (u r) - A_Y (v r)) (V_u r s (f (u s)))) (Set.Icc s t) :=
          isBoundedBilinearMap_apply.continuous.comp_continuousOn
            (((hAYu_cont.sub hAYv_cont).mono (Set.Icc_subset_Icc hs.1.le ht.2)).prodMk hVus_cont)
        have hSf_bd : ‖S (f (u s))‖ ≤ ‖(S : Y →L[ℝ] X)‖ * d.boundF :=
          ((S : Y →L[ℝ] X).le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (d.f_norm_le (u s) (hu_ball s ⟨hs.1.le, hs.2.trans ht.2⟩)) (norm_nonneg _))
        have h_int4 : IntegrableOn
            (fun r ↦ U_v t r ((A_Y (u r) - A_Y (v r)) (V_u r s (f (u s)))))
            (Set.Ioc s t) volume :=
          integrableOn_katoLinearEvoX_apply hι_inj hι_dense d hτ hv_ball hv_cont hs.1.le hs.2 ht.2
            ((h_in4_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
            fun r hr ↦ by
              have hr_Icc : r ∈ Set.Icc 0 τ := ⟨hs.1.le.trans hr.1.le, hr.2.trans ht.2⟩
              have hA_bd : ‖A_Y (u r) - A_Y (v r)‖ ≤ 2 * d.boundA :=
                (norm_sub_le _ _).trans (by
                  linarith [d.A_Y_norm_le (u r) (hu_ball r hr_Icc),
                    d.A_Y_norm_le (v r) (hv_ball r hr_Icc)])
              exact ((A_Y (u r) - A_Y (v r)).le_opNorm _).trans (mul_le_mul hA_bd
                ((hVY_bd hs.1.le hr.1.le (hr.2.trans ht.2) (f (u s))).trans
                  (mul_le_mul_of_nonneg_left hSf_bd hMY_nn))
                (norm_nonneg _) (by have := d.boundA_nonneg; positivity))
        have hsub_st : Set.Ioc s t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_left hs.1.le
        have hmono4 := MeasureTheory.setIntegral_mono_on h_int4.norm
          ((hφ_int.mono_set hsub_st).const_mul C₄_const) measurableSet_Ioc fun r hr ↦ by
            have hr_Icc : r ∈ Set.Icc 0 τ := ⟨hs.1.le.trans hr.1.le, hr.2.trans ht.2⟩
            have hA : ‖A_Y (u r) - A_Y (v r)‖ ≤ d.C₁ * φ r :=
              (d.A_Y_lipschitz (u r) (v r) (hu_ball r hr_Icc) (hv_ball r hr_Icc)).trans_eq
                (by simp only [φ, norm_sub_rev])
            have hV := (hVY_bd hs.1.le hr.1.le (hr.2.trans ht.2) (f (u s))).trans
              (mul_le_mul_of_nonneg_left hSf_bd hMY_nn)
            calc ‖U_v t r ((A_Y (u r) - A_Y (v r)) (V_u r s (f (u s))))‖
                ≤ ‖U_v t r‖ * (‖A_Y (u r) - A_Y (v r)‖ * ‖V_u r s (f (u s))‖) :=
                  ((U_v t r).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_left ((A_Y _ - A_Y _).le_opNorm _) (norm_nonneg _))
              _ ≤ M_X * ((d.C₁ * φ r) * (M_Y * (‖(S : Y →L[ℝ] X)‖ * d.boundF))) :=
                mul_le_mul (hUX_bd (hs.1.le.trans hr.1.le) hr.2 ht.2)
                  (mul_le_mul hA hV (norm_nonneg _) (mul_nonneg d.C₁_nonneg (norm_nonneg _)))
                  (by positivity) (Real.exp_nonneg _)
              _ = C₄_const * φ r := by dsimp [C₄_const]; ring
        rw [MeasureTheory.integral_const_mul] at hmono4
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans (hmono4.trans ?_)
        exact mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set hφ_int
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Filter.EventuallySubset.of_subset hsub_st)) hC₄_nn
      have hnorm4 := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (C := C₄_const * ∫ r in Set.Ioc 0 t, φ r) (measure_Ioc_lt_top (μ := volume)) hpt4
      rw [Real.volume_real_Ioc_of_le ht.1, sub_zero] at hnorm4
      exact hnorm4.trans ((mul_le_mul_of_nonneg_left ht.2
        (mul_nonneg hC₄_nn (MeasureTheory.integral_nonneg fun r ↦
          norm_nonneg (ι (v r) - ι (u r))))).trans_eq (by ring))
    have hsplit : ι (v t) - ι (u t) = U_v t 0 (ι (v₀ - u₀)) + (U_v t 0 (ι u₀) - U_u t 0 (ι u₀)) +
        ((∫ s in Set.Ioc 0 t, U_v t s (ι (f (v s)) - ι (f (u s)))) +
          ∫ s in Set.Ioc 0 t, (U_v t s (ι (f (u s))) - U_u t s (ι (f (u s))))) := by
      rw [← hint_split, hmap_v, hmap_u, map_sub ι v₀ u₀, map_sub (U_v t 0) (ι v₀) (ι u₀)]; abel
    have hbd : φ t ≤ M_X * ‖ι‖ * ‖v₀ - u₀‖ + K_X * ∫ s in Set.Ioc 0 t, φ s := by
      dsimp only [φ]
      rw [hsplit]
      calc ‖U_v t 0 (ι (v₀ - u₀)) + (U_v t 0 (ι u₀) - U_u t 0 (ι u₀)) +
              ((∫ s in Set.Ioc 0 t, U_v t s (ι (f (v s)) - ι (f (u s)))) +
                ∫ s in Set.Ioc 0 t, (U_v t s (ι (f (u s))) - U_u t s (ι (f (u s)))))‖
          ≤ ‖U_v t 0 (ι (v₀ - u₀))‖ + ‖U_v t 0 (ι u₀) - U_u t 0 (ι u₀)‖ +
              (‖∫ s in Set.Ioc 0 t, U_v t s (ι (f (v s)) - ι (f (u s)))‖ +
                ‖∫ s in Set.Ioc 0 t, (U_v t s (ι (f (u s))) - U_u t s (ι (f (u s))))‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
        _ ≤ M_X * ‖ι‖ * ‖v₀ - u₀‖ + M_X * d.C₁ * M_Y * R_S * (∫ r in Set.Ioc 0 t, φ r) +
              (M_X * d.C₃ * (∫ r in Set.Ioc 0 t, φ r) +
                τ * C₄_const * (∫ r in Set.Ioc 0 t, φ r)) := by linarith
        _ = M_X * ‖ι‖ * ‖v₀ - u₀‖ + K_X * ∫ s in Set.Ioc 0 t, φ s := by
            dsimp [K_X, C₄_const]; ring
    rwa [← intervalIntegral.integral_of_le ht.1] at hbd
  intro t ht
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc hKX_nn
    (ae_restrict_of_forall_mem measurableSet_Icc h_gron) ht (h_gron t ht)
  have hexp : Real.exp (K_X * (t - 0)) ≤ Real.exp (K_X * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hKX_nn)
  exact hgr.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by
    dsimp [katoXGronwallConst, M_X, M_Y, K_X]; ring))

private noncomputable def katoXDiffConst {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
    (d : KatoBallBounds ι S A A_Y B f R_S) (τ R_S_val : ℝ) : ℝ :=
  τ * Real.exp (d.ω * τ) * d.C₁ * katoXGronwallConst d τ R_S_val *
    (‖(S.symm : X →L[ℝ] Y)‖ * Real.exp ((d.ω + d.boundB) * τ) * ‖(S : Y →L[ℝ] X)‖)

private lemma katoXDiffConst_nonneg {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
    (d : KatoBallBounds ι S A A_Y B f R_S) {τ : ℝ} (hτ : 0 ≤ τ) (R_S_val : ℝ) :
    0 ≤ katoXDiffConst d τ R_S_val := by
  dsimp [katoXDiffConst]
  have := d.C₁_nonneg; have := katoXGronwallConst_nonneg d τ R_S_val; positivity

private lemma norm_evoX_sub_evoX_apply_le {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι)
    (hι_dense : Dense (Set.range ι)) {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X}
    {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
    (d : KatoBallBounds ι S A A_Y B f R_S) {τ : ℝ} (hτ : 0 < τ)
    {u₀ v₀ : Y} {u v : ℝ → Y}
    (hu_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (u t)‖ ≤ R_S) (hu_contY : ContinuousOn u (Set.Icc 0 τ))
    (hv_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (v t)‖ ≤ R_S) (hv_contY : ContinuousOn v (Set.Icc 0 τ))
    (hX_bd : ∀ r ∈ Set.Icc 0 τ, ‖ι (v r) - ι (u r)‖ ≤ katoXGronwallConst d τ R_S * ‖v₀ - u₀‖)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) (x : X) (y : Y) :
    ‖katoLinearEvoX hι_inj hι_dense d hτ hv_ball (ι.continuous.comp_continuousOn hv_contY) t s x -
        katoLinearEvoX hι_inj hι_dense d hτ hu_ball
          (ι.continuous.comp_continuousOn hu_contY) t s x‖ ≤
      2 * Real.exp (d.ω * τ) * ‖x - ι y‖ + katoXDiffConst d τ R_S * ‖y‖ * ‖v₀ - u₀‖ := by
  let hu_cont : ContinuousOn (ι ∘ u) (Set.Icc 0 τ) := ι.continuous.comp_continuousOn hu_contY
  let hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 τ) := ι.continuous.comp_continuousOn hv_contY
  let V_u := katoLinearEvoY hι_inj hι_dense d hτ hu_ball hu_cont
  let U_u := katoLinearEvoX hι_inj hι_dense d hτ hu_ball hu_cont
  let U_v := katoLinearEvoX hι_inj hι_dense d hτ hv_ball hv_cont
  let M_X : ℝ := Real.exp (d.ω * τ)
  let M_Y : ℝ := ‖(S.symm : X →L[ℝ] Y)‖ * Real.exp ((d.ω + d.boundB) * τ)
  have hMY_nn : 0 ≤ M_Y := by positivity
  have hUv_op : ‖U_v t s‖ ≤ M_X :=
    (norm_katoLinearEvoX_le hι_inj hι_dense d hτ hv_ball hv_cont hs hst ht).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) d.ω_nonneg))
  have hUu_op : ‖U_u t s‖ ≤ M_X :=
    (norm_katoLinearEvoX_le hι_inj hι_dense d hτ hu_ball hu_cont hs hst ht).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) d.ω_nonneg))
  have h_approx : ‖(U_v t s - U_u t s) (x - ι y)‖ ≤ 2 * M_X * ‖x - ι y‖ :=
    ((U_v t s - U_u t s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _))
  have h_iota : ‖U_v t s (ι y) - U_u t s (ι y)‖ ≤ katoXDiffConst d τ R_S * ‖y‖ * ‖v₀ - u₀‖ := by
    rw [katoLinearEvoX_sub_katoLinearEvoX_apply_eq_integral hι_inj hι_dense d hτ hv_ball hv_cont
      hu_ball hu_cont hs hst ht y]
    have hpt : ∀ r ∈ Set.Ioc s t,
        ‖U_v t r ((A_Y (u r) - A_Y (v r)) (V_u r s y))‖ ≤
          M_X * d.C₁ * (katoXGronwallConst d τ R_S * ‖v₀ - u₀‖) *
            (M_Y * ‖(S : Y →L[ℝ] X)‖ * ‖y‖) := fun r hr ↦ by
      have hr_Icc : r ∈ Set.Icc 0 τ := ⟨hs.trans hr.1.le, hr.2.trans ht⟩
      have hUr : ‖U_v t r‖ ≤ M_X :=
        (norm_katoLinearEvoX_le hι_inj hι_dense d hτ hv_ball hv_cont (hs.trans hr.1.le) hr.2
          ht).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs, hr.1, ht])
            d.ω_nonneg))
      have hA : ‖A_Y (u r) - A_Y (v r)‖ ≤ d.C₁ * (katoXGronwallConst d τ R_S * ‖v₀ - u₀‖) :=
        (d.A_Y_lipschitz (u r) (v r) (hu_ball r hr_Icc) (hv_ball r hr_Icc)).trans
          (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hX_bd r hr_Icc) d.C₁_nonneg)
      have h_exp : Real.exp ((d.ω + d.boundB) * (r - s)) ≤ Real.exp ((d.ω + d.boundB) * τ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs, hr.2, ht])
          (add_nonneg d.ω_nonneg d.boundB_nonneg))
      have hS_V := (norm_S_katoLinearEvoY_apply_le hι_inj hι_dense d hτ hu_ball hu_cont hs
        hr.1.le (hr.2.trans ht) y).trans (mul_le_mul_of_nonneg_right h_exp (norm_nonneg _))
      have hV : ‖V_u r s y‖ ≤ M_Y * ‖(S : Y →L[ℝ] X)‖ * ‖y‖ :=
        (show ‖V_u r s y‖ = ‖S.symm (S (V_u r s y))‖ by rw [S.symm_apply_apply]).trans_le
          (((S.symm : X →L[ℝ] Y).le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hS_V.trans
            (mul_le_mul_of_nonneg_left ((S : Y →L[ℝ] X).le_opNorm y) (Real.exp_nonneg _)))
            (norm_nonneg _)).trans_eq (by dsimp [M_Y]; ring)))
      calc ‖U_v t r ((A_Y (u r) - A_Y (v r)) (V_u r s y))‖
          ≤ ‖U_v t r‖ * (‖A_Y (u r) - A_Y (v r)‖ * ‖V_u r s y‖) :=
            ((U_v t r).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((A_Y _ - A_Y _).le_opNorm _) (norm_nonneg _))
        _ ≤ M_X * ((d.C₁ * (katoXGronwallConst d τ R_S * ‖v₀ - u₀‖)) *
              (M_Y * ‖(S : Y →L[ℝ] X)‖ * ‖y‖)) :=
            mul_le_mul hUr (mul_le_mul hA hV (norm_nonneg _)
              (mul_nonneg d.C₁_nonneg (mul_nonneg (katoXGronwallConst_nonneg d τ R_S)
                (norm_nonneg _)))) (by positivity) (Real.exp_nonneg _)
        _ = M_X * d.C₁ * (katoXGronwallConst d τ R_S * ‖v₀ - u₀‖) *
              (M_Y * ‖(S : Y →L[ℝ] X)‖ * ‖y‖) := by ring
    have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (C := M_X * d.C₁ * (katoXGronwallConst d τ R_S * ‖v₀ - u₀‖) *
        (M_Y * ‖(S : Y →L[ℝ] X)‖ * ‖y‖)) (measure_Ioc_lt_top (μ := volume)) hpt
    rw [Real.volume_real_Ioc_of_le hst] at hnorm
    have hts : t - s ≤ τ := by linarith
    have hC_nn : 0 ≤ M_X * d.C₁ * (katoXGronwallConst d τ R_S * ‖v₀ - u₀‖) *
        (M_Y * ‖(S : Y →L[ℝ] X)‖ * ‖y‖) := by
      have := d.C₁_nonneg; have := katoXGronwallConst_nonneg d τ R_S; positivity
    exact hnorm.trans ((mul_le_mul_of_nonneg_left hts hC_nn).trans_eq (by
      dsimp [katoXDiffConst, M_X, M_Y]; ring))
  have hsplit : U_v t s x - U_u t s x = (U_v t s - U_u t s) (x - ι y) +
      (U_v t s (ι y) - U_u t s (ι y)) := by
    simp only [sub_apply, map_sub]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add h_approx h_iota)

private lemma exists_finset_dense_cover_Icc {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : Y →L[ℝ] X} (hι_dense : Dense (Set.range ι))
    {τ ρ : ℝ} (hρ : 0 < ρ) {g : ℝ → X} (hg : ContinuousOn g (Set.Icc 0 τ)) :
    ∃ F : Finset Y, ∀ s ∈ Set.Icc 0 τ, ∃ y ∈ F, ‖g s - ι y‖ < ρ := by
  have hcomp : IsCompact (g '' Set.Icc 0 τ) := isCompact_Icc.image_of_continuousOn hg
  have hcov : g '' Set.Icc 0 τ ⊆ ⋃ y : Y, Metric.ball (ι y) ρ := fun x _ ↦ by
    obtain ⟨y, hy⟩ := Metric.mem_closure_range_iff.mp (hι_dense x) ρ hρ
    exact Set.mem_iUnion.mpr ⟨y, hy⟩
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun y : Y ↦ Metric.ball (ι y) ρ)
    (fun _ ↦ Metric.isOpen_ball) hcov
  refine ⟨F, fun s hs ↦ ?_⟩
  obtain ⟨y, hy_mem, hy_ball⟩ := Set.mem_iUnion₂.mp (hF ⟨s, hs, rfl⟩)
  exact ⟨y, hy_mem, by simpa only [Metric.mem_ball, dist_eq_norm] using hy_ball⟩

private noncomputable def katoSGronwallRate {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
    (d : KatoBallBounds ι S A A_Y B f R_S) (τ R_S_val : ℝ) : ℝ :=
  Real.exp (d.ω * τ) * (‖(S : Y →L[ℝ] X)‖ * d.C₄ * ‖(S.symm : X →L[ℝ] Y)‖ +
    d.C₂ * R_S_val * ‖(S.symm : X →L[ℝ] Y)‖ + d.boundB)

private lemma katoSGronwallRate_nonneg {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
    (d : KatoBallBounds ι S A A_Y B f R_S) (τ : ℝ) :
    0 ≤ katoSGronwallRate d τ R_S := by
  dsimp [katoSGronwallRate]
  have := d.C₄_nonneg; have := d.C₂_nonneg; have := d.boundB_nonneg; have := d.R_S_pos.le
  positivity

private lemma norm_S_sub_le_of_duhamel_Y {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι)
    (hι_dense : Dense (Set.range ι)) {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X}
    {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
    (d : KatoBallBounds ι S A A_Y B f R_S) {τ : ℝ} (hτ : 0 < τ)
    {u₀ v₀ : Y} {u v : ℝ → Y}
    (hu_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (u t)‖ ≤ R_S) (hu_contY : ContinuousOn u (Set.Icc 0 τ))
    (hu_eq : ∀ t ∈ Set.Icc 0 τ,
      u t = katoLinearEvoY hι_inj hι_dense d hτ hu_ball
          (ι.continuous.comp_continuousOn hu_contY) t 0 u₀ +
        ∫ s in Set.Ioc 0 t,
          katoLinearEvoY hι_inj hι_dense d hτ hu_ball
            (ι.continuous.comp_continuousOn hu_contY) t s (f (u s)))
    (hv_ball : ∀ t ∈ Set.Icc 0 τ, ‖S (v t)‖ ≤ R_S) (hv_contY : ContinuousOn v (Set.Icc 0 τ))
    (hv_eq : ∀ t ∈ Set.Icc 0 τ,
      v t = katoLinearEvoY hι_inj hι_dense d hτ hv_ball
          (ι.continuous.comp_continuousOn hv_contY) t 0 v₀ +
        ∫ s in Set.Ioc 0 t,
          katoLinearEvoY hι_inj hι_dense d hτ hv_ball
            (ι.continuous.comp_continuousOn hv_contY) t s (f (v s)))
    (y₀ : Y) (F : Finset Y) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : ∀ s ∈ Set.Icc 0 τ, ∃ y ∈ F, ‖(S (f (u s)) - B (u s) (S (u s))) - ι y‖ ≤ ρ) :
    ∀ t ∈ Set.Icc 0 τ,
      ‖S (v t) - S (u t)‖ ≤
        (2 * Real.exp (d.ω * τ) * ‖S u₀ - ι y₀‖ + 2 * τ * Real.exp (d.ω * τ) * ρ +
          (Real.exp (d.ω * τ) * ‖(S : Y →L[ℝ] X)‖ + katoXDiffConst d τ R_S * ‖y₀‖ +
            τ * katoXDiffConst d τ R_S * ∑ y ∈ F, ‖y‖) * ‖v₀ - u₀‖) *
          Real.exp (katoSGronwallRate d τ R_S * τ) := by
  let hu_cont : ContinuousOn (ι ∘ u) (Set.Icc 0 τ) := ι.continuous.comp_continuousOn hu_contY
  let hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 τ) := ι.continuous.comp_continuousOn hv_contY
  let U_u := katoLinearEvoX hι_inj hι_dense d hτ hu_ball hu_cont
  let U_v := katoLinearEvoX hι_inj hι_dense d hτ hv_ball hv_cont
  let g_u : ℝ → X := fun s ↦ S (f (u s)) - B (u s) (S (u s))
  let g_v : ℝ → X := fun s ↦ S (f (v s)) - B (v s) (S (v s))
  let M_X : ℝ := Real.exp (d.ω * τ)
  let K_diff : ℝ := katoXDiffConst d τ R_S
  have hKdiff_nn : 0 ≤ K_diff := katoXDiffConst_nonneg d hτ.le R_S
  let C_S : ℝ := katoSGronwallRate d τ R_S
  have hCS_nn : 0 ≤ C_S := katoSGronwallRate_nonneg d τ
  let c₀ : ℝ := 2 * M_X * ‖S u₀ - ι y₀‖ + 2 * τ * M_X * ρ +
    (M_X * ‖(S : Y →L[ℝ] X)‖ + K_diff * ‖y₀‖ + τ * K_diff * ∑ y ∈ F, ‖y‖) * ‖v₀ - u₀‖
  have hX_bd : ∀ r ∈ Set.Icc 0 τ, ‖ι (v r) - ι (u r)‖ ≤ katoXGronwallConst d τ R_S * ‖v₀ - u₀‖ :=
    norm_map_sub_le_of_duhamel_Y hι_inj hι_dense d hτ hu_ball hu_contY hu_eq hv_ball hv_contY
      hv_eq
  have hgu_cont : ContinuousOn g_u (Set.Icc 0 τ) :=
    continuousOn_S_duhamel_forcing d hu_ball hu_contY
  have hgv_cont : ContinuousOn g_v (Set.Icc 0 τ) :=
    continuousOn_S_duhamel_forcing d hv_ball hv_contY
  let M_g : ℝ := ‖(S : Y →L[ℝ] X)‖ * d.boundF + d.boundB * R_S
  have hgu_bd : ∀ s ∈ Set.Icc 0 τ, ‖g_u s‖ ≤ M_g := fun s hs ↦
    (norm_sub_le _ _).trans (add_le_add
      (((S : Y →L[ℝ] X).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (d.f_norm_le (u s) (hu_ball s hs)) (norm_nonneg _)))
      (((B (u s)).le_opNorm _).trans (mul_le_mul
        (d.B_norm_le (u s) (hu_ball s hs)) (hu_ball s hs) (norm_nonneg _) d.boundB_nonneg)))
  have hgv_bd : ∀ s ∈ Set.Icc 0 τ, ‖g_v s‖ ≤ M_g := fun s hs ↦
    (norm_sub_le _ _).trans (add_le_add
      (((S : Y →L[ℝ] X).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (d.f_norm_le (v s) (hv_ball s hs)) (norm_nonneg _)))
      (((B (v s)).le_opNorm _).trans (mul_le_mul
        (d.B_norm_le (v s) (hv_ball s hs)) (hv_ball s hs) (norm_nonneg _) d.boundB_nonneg)))
  let φ_S : ℝ → ℝ := fun t ↦ ‖S (v t) - S (u t)‖
  have hφS_cont : ContinuousOn φ_S (Set.Icc 0 τ) :=
    ((S.continuous.comp_continuousOn hv_contY).sub
      (S.continuous.comp_continuousOn hu_contY)).norm
  have h_gron : ∀ t ∈ Set.Icc 0 τ, φ_S t ≤ c₀ + C_S * ∫ s in (0 : ℝ)..t, φ_S s := fun t ht ↦ by
    have hSu := S_duhamel_of_duhamel_Y hι_inj hι_dense d hτ hu_ball hu_contY hu_eq t ht
    have hSv := S_duhamel_of_duhamel_Y hι_inj hι_dense d hτ hv_ball hv_contY hv_eq t ht
    have hsub_t : Set.Ioc 0 t ⊆ Set.Icc 0 τ :=
      (Set.Ioc_subset_Ioc_right ht.2).trans Set.Ioc_subset_Icc_self
    have hUvv_int : IntegrableOn (fun s ↦ U_v t s (g_v s)) (Set.Ioc 0 t) volume :=
      integrableOn_katoLinearEvoX_apply hι_inj hι_dense d hτ hv_ball hv_cont le_rfl ht.1 ht.2
        ((hgv_cont.mono hsub_t).aestronglyMeasurable measurableSet_Ioc)
        fun s hs ↦ hgv_bd s (hsub_t hs)
    have hUvu_int : IntegrableOn (fun s ↦ U_v t s (g_u s)) (Set.Ioc 0 t) volume :=
      integrableOn_katoLinearEvoX_apply hι_inj hι_dense d hτ hv_ball hv_cont le_rfl ht.1 ht.2
        ((hgu_cont.mono hsub_t).aestronglyMeasurable measurableSet_Ioc)
        fun s hs ↦ hgu_bd s (hsub_t hs)
    have hUuu_int : IntegrableOn (fun s ↦ U_u t s (g_u s)) (Set.Ioc 0 t) volume :=
      integrableOn_katoLinearEvoX_apply hι_inj hι_dense d hτ hu_ball hu_cont le_rfl ht.1 ht.2
        ((hgu_cont.mono hsub_t).aestronglyMeasurable measurableSet_Ioc)
        fun s hs ↦ hgu_bd s (hsub_t hs)
    have hint_split : (∫ s in Set.Ioc 0 t, U_v t s (g_v s)) -
        ∫ s in Set.Ioc 0 t, U_u t s (g_u s) =
        (∫ s in Set.Ioc 0 t, U_v t s (g_v s - g_u s)) +
          ∫ s in Set.Ioc 0 t, (U_v t s (g_u s) - U_u t s (g_u s)) := by
      have h1 : (∫ s in Set.Ioc 0 t, U_v t s (g_v s - g_u s)) =
          (∫ s in Set.Ioc 0 t, U_v t s (g_v s)) - ∫ s in Set.Ioc 0 t, U_v t s (g_u s) := by
        rw [← MeasureTheory.integral_sub hUvv_int hUvu_int]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ map_sub _ _ _
      rw [h1, MeasureTheory.integral_sub hUvu_int hUuu_int]; abel
    have hterm1 : ‖U_v t 0 (S (v₀ - u₀))‖ ≤ M_X * ‖(S : Y →L[ℝ] X)‖ * ‖v₀ - u₀‖ := by
      have hUv0 : ‖U_v t 0‖ ≤ M_X :=
        (norm_katoLinearEvoX_le hι_inj hι_dense d hτ hv_ball hv_cont le_rfl ht.1 ht.2).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) d.ω_nonneg))
      exact ((U_v t 0).le_opNorm _).trans ((mul_le_mul hUv0 ((S : Y →L[ℝ] X).le_opNorm _)
        (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring))
    have hterm2 : ‖U_v t 0 (S u₀) - U_u t 0 (S u₀)‖ ≤
        2 * M_X * ‖S u₀ - ι y₀‖ + K_diff * ‖y₀‖ * ‖v₀ - u₀‖ :=
      norm_evoX_sub_evoX_apply_le hι_inj hι_dense d hτ hu_ball hu_contY hv_ball hv_contY hX_bd
        le_rfl ht.1 ht.2 (S u₀) y₀
    have hφS_int : IntegrableOn φ_S (Set.Ioc 0 t) volume :=
      (hφS_cont.mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hterm3 : ‖∫ s in Set.Ioc 0 t, U_v t s (g_v s - g_u s)‖ ≤
        C_S * ∫ s in Set.Ioc 0 t, φ_S s := by
      have h_int3 : IntegrableOn (fun s ↦ U_v t s (g_v s - g_u s)) (Set.Ioc 0 t) volume :=
        MeasureTheory.IntegrableOn.congr_fun (hUvv_int.sub hUvu_int) (fun s _ ↦
          (map_sub (U_v t s) (g_v s) (g_u s)).symm) measurableSet_Ioc
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hmono := MeasureTheory.setIntegral_mono_on h_int3.norm (hφS_int.const_mul C_S)
        measurableSet_Ioc fun s hs ↦ by
          have hs_Icc := hsub_t hs
          have hU_bd : ‖U_v t s‖ ≤ M_X :=
            (norm_katoLinearEvoX_le hι_inj hι_dense d hτ hv_ball hv_cont hs.1.le hs.2 ht.2).trans
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2])
                d.ω_nonneg))
          have hvu_norm : ‖v s - u s‖ ≤ ‖(S.symm : X →L[ℝ] Y)‖ * φ_S s := by
            rw [show v s - u s = S.symm (S (v s) - S (u s)) by
              rw [map_sub, S.symm_apply_apply, S.symm_apply_apply]]
            exact (S.symm : X →L[ℝ] Y).le_opNorm _
          have h_f : ‖S (f (v s) - f (u s))‖ ≤
              ‖(S : Y →L[ℝ] X)‖ * d.C₄ * ‖(S.symm : X →L[ℝ] Y)‖ * φ_S s :=
            ((S : Y →L[ℝ] X).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
              ((d.f_lipschitz (v s) (u s) (hv_ball s hs_Icc) (hu_ball s hs_Icc)).trans
                (mul_le_mul_of_nonneg_left hvu_norm d.C₄_nonneg)) (norm_nonneg _)).trans_eq
              (by ring))
          have h_B1 : ‖(B (v s) - B (u s)) (S (u s))‖ ≤
              d.C₂ * R_S * ‖(S.symm : X →L[ℝ] Y)‖ * φ_S s :=
            ((B (v s) - B (u s)).le_opNorm _).trans ((mul_le_mul
              ((d.B_lipschitz (v s) (u s) (hv_ball s hs_Icc) (hu_ball s hs_Icc)).trans
                (mul_le_mul_of_nonneg_left hvu_norm d.C₂_nonneg))
              (hu_ball s hs_Icc) (norm_nonneg _) (by have := d.C₂_nonneg; positivity)).trans_eq
              (by ring))
          have h_B2 : ‖B (v s) (S (v s) - S (u s))‖ ≤ d.boundB * φ_S s :=
            ((B (v s)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (d.B_norm_le (v s) (hv_ball s hs_Icc)) (norm_nonneg _))
          have hg_split : g_v s - g_u s = S (f (v s) - f (u s)) -
              ((B (v s) - B (u s)) (S (u s)) + B (v s) (S (v s) - S (u s))) := by
            dsimp [g_v, g_u]; simp only [map_sub, sub_apply]; abel
          have hg_norm : ‖g_v s - g_u s‖ ≤ (‖(S : Y →L[ℝ] X)‖ * d.C₄ * ‖(S.symm : X →L[ℝ] Y)‖ +
              d.C₂ * R_S * ‖(S.symm : X →L[ℝ] Y)‖ + d.boundB) * φ_S s := by
            rw [hg_split]
            calc ‖S (f (v s) - f (u s)) -
                    ((B (v s) - B (u s)) (S (u s)) + B (v s) (S (v s) - S (u s)))‖
                ≤ ‖S (f (v s) - f (u s))‖ +
                    (‖(B (v s) - B (u s)) (S (u s))‖ + ‖B (v s) (S (v s) - S (u s))‖) :=
                  (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
              _ ≤ _ := by linarith
          exact ((U_v t s).le_opNorm _).trans ((mul_le_mul hU_bd hg_norm (norm_nonneg _)
            (Real.exp_nonneg _)).trans_eq (by dsimp [C_S, katoSGronwallRate, M_X]; ring))
      rwa [MeasureTheory.integral_const_mul] at hmono
    have hterm4 : ‖∫ s in Set.Ioc 0 t, (U_v t s (g_u s) - U_u t s (g_u s))‖ ≤
        τ * (2 * M_X * ρ + K_diff * (∑ y ∈ F, ‖y‖) * ‖v₀ - u₀‖) := by
      have h_int4 : IntegrableOn (fun s ↦ U_v t s (g_u s) - U_u t s (g_u s))
          (Set.Ioc 0 t) volume := hUvu_int.sub hUuu_int
      have hpt4 : ∀ s ∈ Set.Ioc 0 t, ‖U_v t s (g_u s) - U_u t s (g_u s)‖ ≤
          2 * M_X * ρ + K_diff * (∑ y ∈ F, ‖y‖) * ‖v₀ - u₀‖ := fun s hs ↦ by
        obtain ⟨y, hy_mem, hy_bd⟩ := hF s (hsub_t hs)
        have h_diff := norm_evoX_sub_evoX_apply_le hι_inj hι_dense d hτ hu_ball hu_contY
          hv_ball hv_contY hX_bd hs.1.le hs.2 ht.2 (g_u s) y
        have hy_le : ‖y‖ ≤ ∑ z ∈ F, ‖z‖ :=
          Finset.single_le_sum (fun z _ ↦ norm_nonneg z) hy_mem
        have h1 : 2 * M_X * ‖g_u s - ι y‖ ≤ 2 * M_X * ρ :=
          mul_le_mul_of_nonneg_left hy_bd (by positivity)
        have h2 : K_diff * ‖y‖ * ‖v₀ - u₀‖ ≤ K_diff * (∑ z ∈ F, ‖z‖) * ‖v₀ - u₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le hKdiff_nn) (norm_nonneg _)
        linarith
      have hnorm4 := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (C := 2 * M_X * ρ + K_diff * (∑ y ∈ F, ‖y‖) * ‖v₀ - u₀‖)
        (measure_Ioc_lt_top (μ := volume)) hpt4
      rw [Real.volume_real_Ioc_of_le ht.1, sub_zero] at hnorm4
      exact hnorm4.trans ((mul_le_mul_of_nonneg_left ht.2 (by
        have : 0 ≤ ∑ y ∈ F, ‖y‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        positivity)).trans_eq (by ring))
    have hsplit : S (v t) - S (u t) = U_v t 0 (S (v₀ - u₀)) + (U_v t 0 (S u₀) - U_u t 0 (S u₀)) +
        ((∫ s in Set.Ioc 0 t, U_v t s (g_v s - g_u s)) +
          ∫ s in Set.Ioc 0 t, (U_v t s (g_u s) - U_u t s (g_u s))) := by
      rw [hSv, hSu, ← hint_split, map_sub S v₀ u₀, map_sub (U_v t 0)]
      dsimp only [g_v, g_u]; abel
    have hbd : φ_S t ≤ c₀ + C_S * ∫ s in Set.Ioc 0 t, φ_S s := by
      dsimp only [φ_S]
      rw [hsplit]
      calc ‖U_v t 0 (S (v₀ - u₀)) + (U_v t 0 (S u₀) - U_u t 0 (S u₀)) +
              ((∫ s in Set.Ioc 0 t, U_v t s (g_v s - g_u s)) +
                ∫ s in Set.Ioc 0 t, (U_v t s (g_u s) - U_u t s (g_u s)))‖
          ≤ ‖U_v t 0 (S (v₀ - u₀))‖ + ‖U_v t 0 (S u₀) - U_u t 0 (S u₀)‖ +
              (‖∫ s in Set.Ioc 0 t, U_v t s (g_v s - g_u s)‖ +
                ‖∫ s in Set.Ioc 0 t, (U_v t s (g_u s) - U_u t s (g_u s))‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
        _ ≤ M_X * ‖(S : Y →L[ℝ] X)‖ * ‖v₀ - u₀‖ +
              (2 * M_X * ‖S u₀ - ι y₀‖ + K_diff * ‖y₀‖ * ‖v₀ - u₀‖) +
              (C_S * (∫ s in Set.Ioc 0 t, φ_S s) +
                τ * (2 * M_X * ρ + K_diff * (∑ y ∈ F, ‖y‖) * ‖v₀ - u₀‖)) := by linarith
        _ = c₀ + C_S * ∫ s in Set.Ioc 0 t, φ_S s := by dsimp [c₀]; ring
    rwa [← intervalIntegral.integral_of_le ht.1] at hbd
  intro t ht
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφS_cont.integrableOn_Icc hCS_nn
    (ae_restrict_of_forall_mem measurableSet_Icc h_gron) ht (h_gron t ht)
  have hexp : Real.exp (C_S * (t - 0)) ≤ Real.exp (C_S * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hCS_nn)
  have hc₀_nn : 0 ≤ c₀ := by
    have : 0 ≤ ∑ y ∈ F, ‖y‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [c₀]; positivity
  exact hgr.trans ((mul_le_mul_of_nonneg_left hexp hc₀_nn).trans_eq (by
    dsimp [c₀, M_X, K_diff, C_S]))

/-- **Kato's Uniform Local Stability and Well-Posedness Theorem**: under `(A1)`–`(A4)` on an
admissible Hilbert-space scale `ι : Y →L[ℝ] X` with `S : Y ≃L[ℝ] X` (without separability
hypotheses on `X` or `Y`), for every radius `r > 0` there exists a uniform lifespan `τ > 0` such
that every initial datum `‖u₀‖ ≤ r` admits a classical solution `u` on
`lifespanIco (ENNReal.ofReal τ)` depending continuously on initial data in `‖·‖_Y` uniformly on
`Set.Ico 0 τ` across all solutions on `lifespanIco (ENNReal.ofReal τ)`. -/
theorem kato_local_wellposed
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
    ∃ τ : ℝ, 0 < τ ∧
      ∀ u₀ : Y, ‖u₀‖ ≤ r →
        ∃ u : ℝ → Y,
          IsQuasilinearSolutionOn ι A_Y f u₀ (ENNReal.ofReal τ) u ∧
          (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
            ∀ (v₀ : Y) (v : ℝ → Y), ‖v₀‖ ≤ r → ‖v₀ - u₀‖ < δ →
              IsQuasilinearSolutionOn ι A_Y f v₀ (ENNReal.ofReal τ) v →
              ∀ t ∈ Set.Ico 0 τ, ‖v t - u t‖ < ε) := by
  obtain ⟨R_S, hRS, τ, hτ, hex⟩ :=
    kato_local_existence_in_S_ball hι_inj hι_dense S hA1 hA2 hA3 hA4 hr
  let d := KatoBallBounds.ofHypotheses hA1 hA2 hA3 hA4 hRS
  let M_X : ℝ := Real.exp (d.ω * τ)
  let K_diff : ℝ := katoXDiffConst d τ R_S
  let C_S : ℝ := katoSGronwallRate d τ R_S
  refine ⟨τ, hτ, fun u₀ hu₀ ↦ ?_⟩
  obtain ⟨u, hu_sol, hu_contY, hu_ball, _, hu_duh⟩ := hex u₀ hu₀
  refine ⟨u, hu_sol, fun ε hε ↦ ?_⟩
  let η : ℝ := ε / (2 * (‖(S.symm : X →L[ℝ] Y)‖ + 1) * Real.exp (C_S * τ))
  have hη_pos : 0 < η := by positivity
  obtain ⟨y₀, hy₀⟩ := Metric.mem_closure_range_iff.mp (hι_dense (S u₀)) (η / (8 * (M_X + 1)))
    (by positivity)
  have hy₀_norm : ‖S u₀ - ι y₀‖ < η / (8 * (M_X + 1)) := by
    simpa only [dist_eq_norm] using hy₀
  let ρ : ℝ := η / (8 * (τ + 1) * (M_X + 1))
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨F, hF⟩ := exists_finset_dense_cover_Icc hι_dense hρ_pos
    (continuousOn_S_duhamel_forcing d hu_ball hu_contY)
  let C_lin : ℝ := M_X * ‖(S : Y →L[ℝ] X)‖ + K_diff * ‖y₀‖ + τ * K_diff * ∑ y ∈ F, ‖y‖
  have hClin_nn : 0 ≤ C_lin := by
    have : 0 ≤ K_diff := katoXDiffConst_nonneg d hτ.le R_S
    have : 0 ≤ ∑ y ∈ F, ‖y‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  let δ : ℝ := η / (2 * (C_lin + 1))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun v₀ v hv₀_r hv₀_u₀ hv_sol t ht ↦ ?_⟩
  obtain ⟨v_loc, hv_loc_sol, hv_loc_contY, hv_loc_ball, _, hv_loc_duh⟩ := hex v₀ hv₀_r
  have hv_eq_vloc : v t = v_loc t := by
    have heq := eqOn_of_isQuasilinearSolutionOn hι_inj hA1 hA2 hA4 hv_sol hv_loc_sol
    rw [min_self, lifespanIco_ofReal] at heq
    exact heq ht
  have hS_bd := norm_S_sub_le_of_duhamel_Y hι_inj hι_dense d hτ hu_ball hu_contY hu_duh
    hv_loc_ball hv_loc_contY hv_loc_duh y₀ F hρ_pos.le
    (fun s hs ↦ let ⟨y, hy_mem, hy_lt⟩ := hF s hs; ⟨y, hy_mem, hy_lt.le⟩)
    t (Set.Ico_subset_Icc_self ht)
  have hMX1_ne : M_X + 1 ≠ 0 := by dsimp [M_X]; positivity
  have h_t1 : 2 * M_X * ‖S u₀ - ι y₀‖ ≤ η / 4 := by
    have h1 : 2 * M_X * ‖S u₀ - ι y₀‖ ≤ 2 * (M_X + 1) * (η / (8 * (M_X + 1))) :=
      mul_le_mul (by linarith) hy₀_norm.le (norm_nonneg _) (by positivity)
    exact h1.trans_eq (by field_simp [hMX1_ne]; ring)
  have h_t2 : 2 * τ * M_X * ρ ≤ η / 4 := by
    have h_mul : 2 * τ * M_X * ρ ≤ 2 * (τ + 1) * (M_X + 1) * ρ := by
      have h1 : τ * M_X ≤ (τ + 1) * (M_X + 1) := by nlinarith [Real.exp_pos (d.ω * τ)]
      calc 2 * τ * M_X * ρ = 2 * (τ * M_X) * ρ := by ring
        _ ≤ 2 * ((τ + 1) * (M_X + 1)) * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hρ_pos.le
        _ = 2 * (τ + 1) * (M_X + 1) * ρ := by ring
    have hτ1_ne : τ + 1 ≠ 0 := by positivity
    exact h_mul.trans_eq (by dsimp [ρ]; field_simp [hτ1_ne, hMX1_ne]; ring)
  have h_t3 : C_lin * ‖v₀ - u₀‖ < η / 2 := by
    have hClin_ne : C_lin + 1 ≠ 0 := by positivity
    calc C_lin * ‖v₀ - u₀‖ ≤ (C_lin + 1) * ‖v₀ - u₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C_lin + 1) * δ := mul_lt_mul_of_pos_left hv₀_u₀ (by linarith)
      _ = η / 2 := by dsimp [δ]; field_simp [hClin_ne]
  have hS_eta : ‖S (v_loc t) - S (u t)‖ ≤ η * Real.exp (C_S * τ) := by
    have hc_le : 2 * M_X * ‖S u₀ - ι y₀‖ + 2 * τ * M_X * ρ + C_lin * ‖v₀ - u₀‖ ≤ η := by linarith
    exact hS_bd.trans (mul_le_mul_of_nonneg_right hc_le (Real.exp_nonneg _))
  have h_norm_eq : ‖v_loc t - u t‖ = ‖S.symm (S (v_loc t) - S (u t))‖ := by
    rw [map_sub, S.symm_apply_apply, S.symm_apply_apply]
  have hSsym_ne : ‖(S.symm : X →L[ℝ] Y)‖ + 1 ≠ 0 := by positivity
  have hexp_ne : Real.exp (C_S * τ) ≠ 0 := (Real.exp_pos _).ne'
  rw [hv_eq_vloc, h_norm_eq]
  calc ‖S.symm (S (v_loc t) - S (u t))‖
      ≤ ‖(S.symm : X →L[ℝ] Y)‖ * ‖S (v_loc t) - S (u t)‖ := (S.symm : X →L[ℝ] Y).le_opNorm _
    _ ≤ ‖(S.symm : X →L[ℝ] Y)‖ * (η * Real.exp (C_S * τ)) :=
        mul_le_mul_of_nonneg_left hS_eta (norm_nonneg _)
    _ < (‖(S.symm : X →L[ℝ] Y)‖ + 1) * (η * Real.exp (C_S * τ)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (mul_pos hη_pos (Real.exp_pos _))
    _ = ε / 2 := by dsimp [η]; field_simp [hSsym_ne, hexp_ne]
    _ < ε := half_lt_self hε

end LocalWellposed

end PaperLib.QuasilinearEvolution

end
