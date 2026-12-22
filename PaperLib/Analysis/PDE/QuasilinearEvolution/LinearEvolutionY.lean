module

public import PaperLib.Analysis.PDE.QuasilinearEvolution.LinearEvolutionX

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Nonautonomous Linear Evolution Family on `Y` via Volterra Fixed Point and Steklov Limits

Constructs the nonautonomous linear evolution family `katoLinearEvoY` on `Y` associated with a
trajectory `v : ℝ → Y` in a closed `S`-ball `‖S (v t)‖ ≤ R_S` with `ι ∘ v` continuous on
`[0, T]`, establishes strong `Y`-convergence of the Steklov step chains `stepEvoY`, proves the
Duhamel identity for `S (katoLinearEvoY ... t s y)`, and derives the limit integral and two-curve
comparison identities on `X`. All declarations are proved under standard Lean axioms.

## Main declarations

* `PaperLib.QuasilinearEvolution.katoTriangle`: the compact evolution triangle
  `Δ_T = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}` with `compactSpace_katoTriangle`.
* `PaperLib.QuasilinearEvolution.katoVolterraW`: unique continuous solution in `C(katoTriangle T,
  X)` of the Duhamel–Volterra integral equation with forcing `B (v r)`.
* `PaperLib.QuasilinearEvolution.tendsto_S_stepEvoY_katoVolterraW`: uniform convergence in `t ∈ [s,
  T]` of `S (stepEvoY ... t s y)` to `katoVolterraW ... (S y) ⟨(t, s), _⟩`.
* `PaperLib.QuasilinearEvolution.katoLinearEvoY`: strong-limit nonautonomous `Y`-evolution family on
  `0 ≤ s ≤ t ≤ T` (extended by `1` outside), with convergence from `stepEvoY`, intertwining with
  `katoLinearEvoX`, exponential `S`-norm growth, cocycle composition, joint strong continuity on
  `katoTriangle T`, and the commutator Duhamel identity `S_katoLinearEvoY_apply_eq_duhamel`.
* `PaperLib.QuasilinearEvolution.katoLinearEvoX_sub_self_eq_integral_left`,
  `PaperLib.QuasilinearEvolution.katoLinearEvoX_sub_self_eq_integral_right`,
  `PaperLib.QuasilinearEvolution.katoLinearEvoX_sub_katoLinearEvoX_apply_eq_integral`: limit
  left/right integral representations and two-curve difference integral formula.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped Topology NNReal
open Filter MeasureTheory Set

open QuasilinearEvolution

namespace PaperLib.QuasilinearEvolution

open TauCeti.Semigroups

/-! ### 1. Compact evolution triangle and measurable helpers -/

/-- The evolution triangle `Δ_T = {(t, s) ∈ ℝ × ℝ | 0 ≤ s ∧ s ≤ t ∧ t ≤ T}`. -/
@[expose] def katoTriangle (T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}

/-- Definitional unfolding of `katoTriangle`. -/
theorem katoTriangle_def (T : ℝ) :
    katoTriangle T = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} := rfl

/-- Membership characterization for `katoTriangle`. -/
@[simp, grind =] theorem mem_katoTriangle {T : ℝ} {p : ℝ × ℝ} :
    p ∈ katoTriangle T ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T := Iff.rfl

/-- `katoTriangle T` is a closed subset of `ℝ × ℝ`. -/
theorem isClosed_katoTriangle (T : ℝ) : IsClosed (katoTriangle T) := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | p.2 ≤ p.1} := isClosed_le continuous_snd continuous_fst
  have h3 : IsClosed {p : ℝ × ℝ | p.1 ≤ T} := isClosed_le continuous_fst continuous_const
  simpa only [katoTriangle_def, Set.ofPred_and] using h1.inter (h2.inter h3)

/-- `katoTriangle T` is compact in `ℝ × ℝ` via `isCompact_Icc.prod isCompact_Icc` and
closedness. -/
theorem isCompact_katoTriangle (T : ℝ) : IsCompact (katoTriangle T) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_katoTriangle T) fun _ hp ↦
    ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩

/-- `katoTriangle T` is a compact topological space. -/
theorem compactSpace_katoTriangle (T : ℝ) : CompactSpace (katoTriangle T) :=
  isCompact_iff_compactSpace.mp (isCompact_katoTriangle T)

scoped instance instCompactSpaceKatoTriangle (T : ℝ) : CompactSpace (katoTriangle T) :=
  compactSpace_katoTriangle T

section Helpers

private lemma intervalIntegral_sub_pow_div_factorial (s t : ℝ) (k : ℕ) :
    ∫ r in s..t, (r - s) ^ k / (k.factorial : ℝ) =
      (t - s) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have h := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ u ^ k / (k.factorial : ℝ)) s (a := s) (b := t)
  rw [sub_self] at h
  rw [h, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp

private lemma norm_integral_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set ℝ} (hK : MeasurableSet K) {f g : ℝ → E} {b : ℝ → ℝ}
    (hf : IntegrableOn f K volume) (hg : IntegrableOn g K volume)
    (hb : IntegrableOn b K volume) (hle : ∀ r ∈ K, ‖f r - g r‖ ≤ b r) :
    ‖(∫ r in K, f r) - ∫ r in K, g r‖ ≤ ∫ r in K, b r := by
  rw [← integral_sub hf hg]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hf.sub hg).norm hb hK hle)

private lemma aestronglyMeasurable_strongCont_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K : Set ℝ} (hK : MeasurableSet K) (L : ℝ → X →L[ℝ] X)
    (hL : ∀ x : X, ContinuousOn (fun r ↦ L r x) K) {w : ℝ → X}
    (hw : AEStronglyMeasurable w (volume.restrict K)) :
    AEStronglyMeasurable (fun r ↦ L r (w r)) (volume.restrict K) := by
  let μ := volume.restrict K
  have hs_asm : ∀ s : SimpleFunc ℝ X, AEStronglyMeasurable (fun r ↦ L r (s r)) μ := fun s ↦ by
    let g : X → ℝ → X := fun c ↦ (s ⁻¹' {c}).indicator (fun r ↦ L r c)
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

private lemma integrableOn_steklovStepFun_Ioc' {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) (T : ℝ) {N : ℕ} (hN : 0 < N) :
    IntegrableOn (steklovStepFun v T N) (Set.Ioc 0 T) volume := by
  have hmeas : Measurable (steklovGridIndex T N) := by
    rw [show steklovGridIndex T N = fun r ↦ min (N - 1) (Nat.floor (r * (N : ℝ) / T)) from
      funext fun r ↦ by rw [steklovGridIndex_def]]
    exact measurable_const.min (Nat.measurable_floor.comp
      ((continuous_id.mul continuous_const).div_const T).measurable)
  let g : ℕ → ℝ → Y := fun j ↦
    {r : ℝ | steklovGridIndex T N r = j}.indicator (fun _ ↦ steklovStepVal v T N j)
  have hsum : IntegrableOn (∑ j ∈ Finset.range N, g j) (Set.Ioc 0 T) volume :=
    Finset.sum_induction g (fun f ↦ IntegrableOn f (Set.Ioc 0 T) volume)
      (fun _ _ ha hb ↦ ha.add hb) integrableOn_zero fun j _ ↦
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator
        (hmeas (measurableSet_singleton j))
  refine hsum.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
  simp only [Finset.sum_apply, g]
  have hlt : steklovGridIndex T N r < N := by
    rw [steklovGridIndex_def, ← stepGridIndex_def]; exact stepGridIndex_lt hN r
  rw [Finset.sum_eq_single (steklovGridIndex T N r)]
  · rw [Set.indicator_of_mem rfl, steklovStepFun_of_mem v N (Set.Ioc_subset_Icc_self hr)]
  · intro j _ hj; exact Set.indicator_of_notMem (fun (h : steklovGridIndex T N r = j) ↦ hj h.symm) _
  · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot

private lemma aestronglyMeasurable_comp_S_ball {X Y E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace E]
    (S : Y ≃L[ℝ] X) {R_S : ℝ} (hRS : 0 < R_S) {G : Y → E}
    (hG : ContinuousOn G {w : Y | ‖S w‖ ≤ R_S}) {K : Set ℝ} (hK : MeasurableSet K) {u : ℝ → Y}
    (hu_asm : AEStronglyMeasurable u (volume.restrict K)) (hu_ball : ∀ r ∈ K, ‖S (u r)‖ ≤ R_S) :
    AEStronglyMeasurable (fun r ↦ G (u r)) (volume.restrict K) := by
  let proj : Y → Y := fun y ↦ S.symm ((R_S / max R_S ‖S y‖) • S y)
  have hne : ∀ y : Y, max R_S ‖S y‖ ≠ 0 := fun y ↦ (lt_of_lt_of_le hRS (le_max_left _ _)).ne'
  have hproj_cont : Continuous proj := S.symm.continuous.comp ((Continuous.div continuous_const
    (continuous_const.max (continuous_norm.comp S.continuous)) hne).smul S.continuous)
  have hproj_ball : ∀ y : Y, ‖S (proj y)‖ ≤ R_S := fun y ↦ by
    have hmax : 0 < max R_S ‖S y‖ := lt_of_lt_of_le hRS (le_max_left _ _)
    dsimp only [proj]
    rw [S.apply_symm_apply, norm_smul, Real.norm_of_nonneg (div_nonneg hRS.le hmax.le),
      div_mul_eq_mul_div, div_le_iff₀ hmax]
    exact mul_le_mul_of_nonneg_left (le_max_right R_S ‖S y‖) hRS.le
  refine ((hG.comp_continuous hproj_cont hproj_ball).comp_aestronglyMeasurable hu_asm).congr ?_
  filter_upwards [ae_restrict_mem hK] with r hr
  dsimp only [Function.comp_def, proj]
  rw [max_eq_left (hu_ball r hr), div_self hRS.ne', one_smul, S.symm_apply_apply]

private lemma continuousOn_of_lipschitzOn_ball {X Y E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E]
    (S : Y ≃L[ℝ] X) (R_S C : ℝ) (hC : 0 ≤ C) (G : Y → E)
    (hG : ∀ w₁ w₂ : Y, ‖S w₁‖ ≤ R_S → ‖S w₂‖ ≤ R_S → ‖G w₁ - G w₂‖ ≤ C * ‖w₁ - w₂‖) :
    ContinuousOn G {w : Y | ‖S w‖ ≤ R_S} := by
  rw [Metric.continuousOn_iff]; intro w₀ hw₀ ε hε
  have hK : 0 < C + 1 := by linarith
  refine ⟨ε / (C + 1), div_pos hε hK, fun w hw hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  calc ‖G w - G w₀‖ ≤ C * ‖w - w₀‖ := hG w w₀ hw hw₀
    _ ≤ (C + 1) * ‖w - w₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma integrableOn_Ioc_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {a b C : ℝ} {L : ℝ → E₁ →L[ℝ] E₂} {u : ℝ → E₁}
    (hL : AEStronglyMeasurable L (volume.restrict (Set.Ioc a b)))
    (hu : AEStronglyMeasurable u (volume.restrict (Set.Ioc a b)))
    (hbd : ∀ r ∈ Set.Ioc a b, ‖L r (u r)‖ ≤ C) :
    IntegrableOn (fun r ↦ L r (u r)) (Set.Ioc a b) volume := by
  refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hL.prodMk hu)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; exact hbd r hr

section CurveHelpers

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
  {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
  {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)
  {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
  (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))

include hι_inj d hv_ball hv_cont in
private lemma integrableOn_S_ball : IntegrableOn v (Set.Icc 0 T) volume :=
  have hv_bdd : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ d.R := fun t ht ↦ d.R_spec (v t) (hv_ball t ht)
  integrableOn_Icc_of_norm_bdd_of_weak_continuousOn hv_bdd
    (weak_continuousOn_of_norm_bdd_of_continuousOn_map hι_inj hv_bdd hv_cont)

include d in
private lemma continuousOn_B_S_ball : ContinuousOn B {w : Y | ‖S w‖ ≤ R_S} :=
  continuousOn_of_lipschitzOn_ball S R_S d.C₂ d.C₂_nonneg B d.B_lipschitz

include d in
private lemma continuousOn_A_Y_S_ball : ContinuousOn A_Y {w : Y | ‖S w‖ ≤ R_S} :=
  continuousOn_of_lipschitzOn_ball S R_S (d.C₁ * ‖ι‖) (mul_nonneg d.C₁_nonneg (norm_nonneg _)) A_Y
    fun w₁ w₂ h₁ h₂ ↦ (d.A_Y_lipschitz w₁ w₂ h₁ h₂).trans (by
      rw [← map_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left (ι.le_opNorm _) d.C₁_nonneg)

include hι_inj d hT hv_ball hv_cont in
private lemma norm_S_steklovStepVal_branch_le' (N j : ℕ) :
    ‖S (if j < N then steklovStepVal v T N j else 0)‖ ≤ R_S := by
  by_cases hj : j < N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    exact norm_S_steklovStepVal_le S hT (lt_of_le_of_lt (Nat.zero_le j) hj)
      (integrableOn_S_ball hι_inj d hv_ball hv_cont) hv_ball j hj
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, map_zero, norm_zero]; exact d.R_S_pos.le

include hι_inj d hT hv_ball hv_cont in
private lemma norm_S_steklovStepFun_le {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    ‖S (steklovStepFun v T N r)‖ ≤ R_S := by
  rw [steklovStepFun_of_mem v N hr]
  have hlt : steklovGridIndex T N r < N := by
    rw [steklovGridIndex_def, ← stepGridIndex_def]; exact stepGridIndex_lt hN r
  exact norm_S_steklovStepVal_le S hT hN
    (integrableOn_S_ball hι_inj d hv_ball hv_cont) hv_ball (steklovGridIndex T N r) hlt

include hι_inj d hT hv_ball hv_cont in
private lemma norm_A_Y_steklovStepFun_sub_le {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    ‖A_Y (steklovStepFun v T N r) - A_Y (v r)‖ ≤
      d.C₁ * ‖ι‖ * ‖steklovStepFun v T N r - v r‖ :=
  (d.A_Y_lipschitz _ _ (norm_S_steklovStepFun_le hι_inj d hT hv_ball hv_cont hN hr)
    (hv_ball r hr)).trans (by rw [← map_sub]; exact (mul_le_mul_of_nonneg_left
      (ι.le_opNorm _) d.C₁_nonneg).trans_eq (by ring))

omit hT in
include hι_inj d hv_ball hv_cont in
private lemma integrableOn_steklovStepFun_sub {N : ℕ} (hN : 0 < N) :
    IntegrableOn (fun r ↦ ‖steklovStepFun v T N r - v r‖) (Set.Ioc 0 T) volume :=
  ((integrableOn_steklovStepFun_Ioc' v T hN).sub
    ((integrableOn_S_ball hι_inj d hv_ball hv_cont).mono_set Set.Ioc_subset_Icc_self)).norm

include hι_inj d hT hv_ball hv_cont in
private lemma exists_nat_mul_integral_steklovStepFun_sub_lt (C : ℝ) (hC : 0 ≤ C) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {a b : ℝ}, 0 ≤ a → b ≤ T →
      C * ∫ r in Set.Ioc a b, ‖steklovStepFun v T N r - v r‖ < δ := by
  have hlim := (tendsto_integral_norm_steklovStepFun_sub hT
    (integrableOn_S_ball hι_inj d hv_ball hv_cont)).const_mul (C + 1)
  rw [mul_zero] at hlim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  refine ⟨max N₀ 1, fun N hN {a b} ha hb ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hN)
  have hmono := setIntegral_mono_set (integrableOn_steklovStepFun_sub hι_inj d hv_ball hv_cont
    hN_pos) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.EventuallySubset.of_subset (Set.Ioc_subset_Ioc ha hb))
  have hlt := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by linarith)
    (integral_nonneg fun _ ↦ norm_nonneg _))] at hlt
  exact ((mul_le_mul_of_nonneg_left hmono hC).trans (mul_le_mul_of_nonneg_right (by linarith)
    (integral_nonneg fun _ ↦ norm_nonneg _))).trans_lt hlt

include hι_inj hι_dense d hT hv_ball hv_cont in
private lemma continuousOn_katoLinearEvoX_Icc {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x : X) :
    ContinuousOn (fun r ↦ katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t r x)
      (Set.Icc 0 T) := by
  refine ((continuousOn_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont x).comp
    (continuous_const.prodMk (continuous_const.min continuous_id)).continuousOn
    (s := Set.Icc 0 T) fun r hr ↦ ⟨le_min ht0 hr.1, min_le_left t r, htT⟩).congr fun r _ ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rcases le_or_gt r t with hrt | htr
  · rw [min_eq_right hrt]
  · rw [min_eq_left htr.le, katoLinearEvoX_of_le hι_inj hι_dense d hT hv_ball hv_cont htr.le,
      katoLinearEvoX_self, one_apply_eq_self]

include hι_inj d hv_ball hv_cont in
private lemma aestronglyMeasurable_B_v :
    AEStronglyMeasurable (fun r ↦ B (v r)) (volume.restrict (Set.Ioc 0 T)) :=
  aestronglyMeasurable_comp_S_ball S d.R_S_pos (continuousOn_B_S_ball d) measurableSet_Ioc
    ((integrableOn_S_ball hι_inj d hv_ball hv_cont).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
    (fun _ hr ↦ hv_ball _ (Set.Ioc_subset_Icc_self hr))

include hι_inj d hv_ball hv_cont in
private lemma aestronglyMeasurable_A_Y_v :
    AEStronglyMeasurable (fun r ↦ A_Y (v r)) (volume.restrict (Set.Ioc 0 T)) :=
  aestronglyMeasurable_comp_S_ball S d.R_S_pos (continuousOn_A_Y_S_ball d) measurableSet_Ioc
    ((integrableOn_S_ball hι_inj d hv_ball hv_cont).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
    (fun _ hr ↦ hv_ball _ (Set.Ioc_subset_Icc_self hr))

include hι_inj d hT hv_ball hv_cont in
private lemma aestronglyMeasurable_A_Y_steklov {N : ℕ} (hN : 0 < N) :
    AEStronglyMeasurable (fun r ↦ A_Y (steklovStepFun v T N r)) (volume.restrict (Set.Ioc 0 T)) :=
  aestronglyMeasurable_comp_S_ball S d.R_S_pos (continuousOn_A_Y_S_ball d) measurableSet_Ioc
    (integrableOn_steklovStepFun_Ioc' v T hN).aestronglyMeasurable
    (fun _ hr ↦ norm_S_steklovStepFun_le hι_inj d hT hv_ball hv_cont hN
      (Set.Ioc_subset_Icc_self hr))

include hι_inj hι_dense d hT hv_ball hv_cont in
private lemma norm_katoLinearEvoX_le_exp_omega_T {t r : ℝ} (ht : t ≤ T) (hr : 0 ≤ r) :
    ‖katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t r‖ ≤ Real.exp (d.ω * T) := by
  rcases le_or_gt r t with hrt | htr
  · exact (norm_katoLinearEvoX_le hι_inj hι_dense d hT hv_ball hv_cont hr hrt ht).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) d.ω_nonneg))
  · rw [katoLinearEvoX_of_le hι_inj hι_dense d hT hv_ball hv_cont htr.le]
    exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X)).trans
      (Real.one_le_exp (mul_nonneg d.ω_nonneg hT.le))

include hι_inj d hT hv_ball hv_cont in
private lemma norm_stepEvoX_steklov_le {N : ℕ} (hN : 0 < N) {t r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    (ht : t ≤ T) :
    ‖stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N t r‖ ≤
      Real.exp (d.ω * T) :=
  (norm_stepEvoX_le (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T
    (fun j _ τ ↦ norm_steklovStepSemigroupX_le hι_inj d hT hv_ball hv_cont N j τ)
    hN hr hrt ht).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) d.ω_nonneg))

include hι_inj d hT hv_ball hv_cont in
private lemma norm_S_stepEvoY_steklov_le {N : ℕ} (hN : 0 < N) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ T) (y : Y) :
    ‖S (stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N r s y)‖ ≤
      Real.exp ((d.ω + d.boundB) * T) * ‖S y‖ :=
  (norm_S_stepEvoY_apply_le S (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T
    (fun j _ τ z ↦ norm_S_steklovStepSemigroupY_apply_le hι_inj d hT hv_ball hv_cont N j τ z)
    hN hs hsr hr y).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith) (add_nonneg d.ω_nonneg d.boundB_nonneg)))
    (norm_nonneg _))

include hι_inj d hT hv_ball hv_cont in
private lemma norm_stepEvoY_steklov_le {N : ℕ} (hN : 0 < N) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ T) (y : Y) :
    ‖stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N r s y‖ ≤
      ‖(S.symm : X →L[ℝ] Y)‖ * Real.exp ((d.ω + d.boundB) * T) * ‖S y‖ :=
  (show ‖stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N r s y‖ =
      ‖S.symm (S (stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N r s y))‖ by
        rw [S.symm_apply_apply]).trans_le (((S.symm : X →L[ℝ] Y).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (norm_S_stepEvoY_steklov_le hι_inj d hT hv_ball hv_cont hN hs hsr hr
      y) (norm_nonneg _)).trans_eq (by ring)))

include hι_inj hι_dense d hT hv_ball hv_cont in
private lemma norm_integral_stepEvoX_sub_katoLinearEvoX_le {N : ℕ} (hN : 0 < N) {s τ : ℝ}
    (hs : 0 ≤ s) (hτ : τ ≤ T) {g₁ g₂ : ℝ → X} {b : ℝ → ℝ}
    (hg₁ : IntegrableOn g₁ (Set.Ioc s τ) volume) (hg₂ : IntegrableOn g₂ (Set.Ioc 0 T) volume)
    (hb : IntegrableOn b (Set.Ioc s τ) volume) (hle : ∀ r ∈ Set.Ioc s τ, ‖g₁ r - g₂ r‖ ≤ b r) :
    ‖(∫ r in Set.Ioc s τ,
        stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N τ r (g₁ r)) -
      ∫ r in Set.Ioc s τ,
        katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont τ r (g₂ r)‖ ≤
      Real.exp (d.ω * T) * (∫ r in Set.Ioc s τ, b r) +
        ∫ r in Set.Ioc 0 τ,
          ‖stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N τ r (g₂ r) -
            katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont τ r (g₂ r)‖ := by
  let TX := steklovStepSemigroupX hι_inj d hT hv_ball hv_cont
  let U := katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont
  have hsub : Set.Ioc s τ ⊆ Set.Ioc 0 τ := Set.Ioc_subset_Ioc_left hs
  have hg₂_0τ := hg₂.mono_set (Set.Ioc_subset_Ioc_right hτ)
  have mkInt : ∀ {K : Set ℝ} {L : ℝ → X →L[ℝ] X} {w : ℝ → X},
      MeasurableSet K → (∀ x, ContinuousOn (fun r ↦ L r x) K) →
      (∀ r ∈ K, ‖L r‖ ≤ Real.exp (d.ω * T)) → IntegrableOn w K volume →
      IntegrableOn (fun r ↦ L r (w r)) K volume := fun {K L w} hK hL hLn hw ↦ by
    refine (hw.norm.const_mul (Real.exp (d.ω * T))).mono'
      (aestronglyMeasurable_strongCont_apply hK L hL hw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK] with r hr
    exact ((L r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hLn r hr) (norm_nonneg _))
  have hf₁ := mkInt measurableSet_Ioc (L := fun r ↦ stepEvoX (TX N) T N τ r)
    (fun x ↦ ((continuousOn_stepEvoX_apply (TX N) T N x).comp
      (continuousOn_const.prodMk continuousOn_id) (s := Set.Ioc s τ)
      fun r hr ↦ ⟨hs.trans hr.1.le, hr.2, hτ⟩).congr fun _ _ ↦ rfl)
    (fun r hr ↦ norm_stepEvoX_steklov_le hι_inj d hT hv_ball hv_cont hN (hs.trans hr.1.le) hr.2 hτ)
    hg₁
  have hf₂_0τ := mkInt measurableSet_Ioc (L := fun r ↦ U τ r)
    (fun x ↦ ((continuousOn_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont x).comp
      (continuousOn_const.prodMk continuousOn_id) (s := Set.Ioc 0 τ)
      fun r hr ↦ ⟨hr.1.le, hr.2, hτ⟩).congr fun _ _ ↦ rfl)
    (fun r hr ↦ norm_katoLinearEvoX_le_exp_omega_T hι_inj hι_dense d hT hv_ball hv_cont hτ hr.1.le)
    hg₂_0τ
  have hf₃_0τ := mkInt measurableSet_Ioc (L := fun r ↦ stepEvoX (TX N) T N τ r)
    (fun x ↦ ((continuousOn_stepEvoX_apply (TX N) T N x).comp
      (continuousOn_const.prodMk continuousOn_id) (s := Set.Ioc 0 τ)
      fun r hr ↦ ⟨hr.1.le, hr.2, hτ⟩).congr fun _ _ ↦ rfl)
    (fun r hr ↦ norm_stepEvoX_steklov_le hι_inj d hT hv_ball hv_cont hN hr.1.le hr.2 hτ) hg₂_0τ
  have hdiff_0τ : IntegrableOn (fun r ↦ ‖stepEvoX (TX N) T N τ r (g₂ r) - U τ r (g₂ r)‖)
      (Set.Ioc 0 τ) volume := (hf₃_0τ.sub hf₂_0τ).norm
  have hsum : IntegrableOn (fun r ↦ Real.exp (d.ω * T) * b r +
      ‖stepEvoX (TX N) T N τ r (g₂ r) - U τ r (g₂ r)‖) (Set.Ioc s τ) volume :=
    (hb.const_mul _).add (hdiff_0τ.mono_set hsub)
  have hbd := norm_integral_sub_le measurableSet_Ioc hf₁ (hf₂_0τ.mono_set hsub) hsum fun r hr ↦ by
    have hsplit : stepEvoX (TX N) T N τ r (g₁ r) - U τ r (g₂ r) =
        stepEvoX (TX N) T N τ r (g₁ r - g₂ r) +
          (stepEvoX (TX N) T N τ r (g₂ r) - U τ r (g₂ r)) := by rw [map_sub]; abel
    have h1 := ((stepEvoX (TX N) T N τ r).le_opNorm _).trans (mul_le_mul
      (norm_stepEvoX_steklov_le hι_inj d hT hv_ball hv_cont hN (hs.trans hr.1.le) hr.2 hτ)
      (hle r hr) (norm_nonneg _) (Real.exp_nonneg _))
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add h1 le_rfl)
  rw [integral_add (hb.const_mul _) (hdiff_0τ.mono_set hsub), integral_const_mul] at hbd
  exact hbd.trans (add_le_add le_rfl (setIntegral_mono_set hdiff_0τ
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.EventuallySubset.of_subset hsub)))

include hι_inj hι_dense d hT hv_ball hv_cont in
private lemma tendsto_integral_stepEvoX_apply_of_tendsto_L1
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {gN : ℕ → ℝ → X} {g : ℝ → X}
    (hgN : ∀ N, 0 < N → IntegrableOn (gN N) (Set.Ioc s t) volume)
    (hg : IntegrableOn g (Set.Ioc 0 T) volume)
    (hg_lim : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∫ r in Set.Ioc s t, ‖gN N r - g r‖ < ε) :
    Tendsto (fun N : ℕ ↦ ∫ r in Set.Ioc s t,
      stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N t r (gN N r))
      Filter.atTop (𝓝 (∫ r in Set.Ioc s t,
        katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t r (g r))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let M_X : ℝ := Real.exp (d.ω * T); have hMX_pos : 0 < M_X := Real.exp_pos _
  obtain ⟨N₁, hN₁⟩ := hg_lim (ε / (2 * M_X)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := tendsto_integral_norm_stepEvoX_sub_katoLinearEvoX hι_inj hι_dense d hT
    hv_ball hv_cont hg (ε := ε / 2) (by positivity)
  refine ⟨max N₁ (max N₂ 1), fun N hN ↦ ?_⟩
  have hN_1 : N₁ ≤ N := by omega
  have hN_2 : N₂ ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have hb_int : IntegrableOn (fun r ↦ ‖gN N r - g r‖) (Set.Ioc s t) volume :=
    ((hgN N hN_pos).sub (hg.mono_set (Set.Ioc_subset_Ioc hs ht))).norm
  have hbd := norm_integral_stepEvoX_sub_katoLinearEvoX_le hι_inj hι_dense d hT hv_ball hv_cont
    hN_pos hs ht (hgN N hN_pos) hg hb_int fun _ _ ↦ le_rfl
  have hterm1 : M_X * ∫ r in Set.Ioc s t, ‖gN N r - g r‖ < ε / 2 :=
    (mul_lt_mul_of_pos_left (hN₁ N hN_1) hMX_pos).trans_eq (by field_simp [hMX_pos.ne'])
  have hterm2 := hN₂ N hN_2 t ⟨hs.trans hst, ht⟩
  rw [dist_eq_norm]; linarith

end CurveHelpers

end Helpers

/-! ### 2. Duhamel–Volterra fixed point on `katoTriangle T` -/

section VolterraFixedPoint

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
  {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
  {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)
  {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
  (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))

private def clampTri {T : ℝ} (p : katoTriangle T) (r : ℝ) : katoTriangle T :=
  ⟨(max p.val.2 (min p.val.1 r), p.val.2),
    ⟨p.property.1, le_max_left _ _,
      max_le (p.property.2.1.trans p.property.2.2) ((min_le_left _ _).trans p.property.2.2)⟩⟩

private lemma clampTri_eq_of_mem {T : ℝ} {p : katoTriangle T} {r : ℝ}
    (hr : r ∈ Set.Icc p.val.2 p.val.1) : (clampTri p r).val = (r, p.val.2) := by
  simp only [clampTri, min_eq_right hr.2, max_eq_right hr.1]

include hι_inj hι_dense d hT hv_ball hv_cont

private lemma norm_volterraIntegrand_le (w : C(katoTriangle T, X)) {M_w : ℝ}
    (hMw : ∀ q : katoTriangle T, ‖w q‖ ≤ M_w) (p : katoTriangle T) {r : ℝ} (hr : r ∈ Set.Ioc 0 T) :
    ‖katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.val.1 r (B (v r) (w (clampTri p r)))‖ ≤
      Real.exp (d.ω * T) * d.boundB * M_w :=
  ((katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.val.1 r).le_opNorm _).trans
    ((mul_le_mul (norm_katoLinearEvoX_le_exp_omega_T hι_inj hι_dense d hT hv_ball hv_cont
      p.property.2.2 hr.1.le) (((B (v r)).le_opNorm _).trans (mul_le_mul (d.B_norm_le (v r)
      (hv_ball r (Set.Ioc_subset_Icc_self hr))) (hMw _) (norm_nonneg _) d.boundB_nonneg))
      (by positivity) (Real.exp_nonneg _)).trans_eq (by ring))

private lemma integrableOn_volterraIntegrand (w : C(katoTriangle T, X)) (p : katoTriangle T) :
    IntegrableOn (fun r ↦ katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.val.1 r
        (B (v r) (w (clampTri p r)))) (Set.Ioc 0 T) volume := by
  have hw_cont : Continuous (fun r ↦ w (clampTri p r)) :=
    w.continuous.comp (Continuous.subtype_mk
      ((continuous_const.max (continuous_const.min continuous_id)).prodMk continuous_const) _)
  have h_asm := aestronglyMeasurable_strongCont_apply measurableSet_Ioc
    (fun r ↦ katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.val.1 r)
    (fun x ↦ (continuousOn_katoLinearEvoX_Icc hι_inj hι_dense d hT hv_ball hv_cont
      (p.property.1.trans p.property.2.1) p.property.2.2 x).mono Set.Ioc_subset_Icc_self)
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((aestronglyMeasurable_B_v hι_inj d hv_ball hv_cont).prodMk hw_cont.aestronglyMeasurable))
  obtain ⟨M_w, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn w.continuous.continuousOn
  refine (integrableOn_const (C := Real.exp (d.ω * T) * d.boundB * max M_w 0)
    (hs := measure_Ioc_lt_top.ne)).mono' h_asm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact norm_volterraIntegrand_le hι_inj hι_dense d hT hv_ball hv_cont w
    (fun q ↦ (hMw q (Set.mem_univ q)).trans (le_max_left _ _)) p hr

private lemma continuous_katoVolterraInt (w : C(katoTriangle T, X)) :
    Continuous (fun p : katoTriangle T ↦ ∫ r in Set.Ioc p.val.2 p.val.1,
      katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.val.1 r (B (v r) (w (clampTri p r))))
        := by
  let U := katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont
  let F : katoTriangle T → ℝ → X := fun p r ↦
    (Set.Ioc p.val.2 p.val.1).indicator (fun r ↦ U p.val.1 r (B (v r) (w (clampTri p r)))) r
  rw [show (fun p : katoTriangle T ↦ ∫ r in Set.Ioc p.val.2 p.val.1,
      U p.val.1 r (B (v r) (w (clampTri p r)))) = fun p ↦ ∫ r in Set.Ioc 0 T, F p r from
    funext fun p ↦ by rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc p.property.1 p.property.2.2)]]
  rw [continuous_iff_continuousAt]; intro p₀
  obtain ⟨M_w, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn w.continuous.continuousOn
  let bound : ℝ := Real.exp (d.ω * T) * d.boundB * max M_w 0
  have hnot_mem : ∀ᵐ r ∂(volume.restrict (Set.Ioc 0 T)), r ∉ ({p₀.val.2, p₀.val.1} : Set ℝ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr ((Set.toFinite _).measure_zero volume))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ bound)
    (Eventually.of_forall fun p ↦ (integrableOn_volterraIntegrand hι_inj hι_dense d hT hv_ball
      hv_cont w p).aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun p ↦ ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    dsimp only [F]; by_cases hmem : r ∈ Set.Ioc p.val.2 p.val.1
    · rw [Set.indicator_of_mem hmem]
      exact norm_volterraIntegrand_le hι_inj hι_dense d hT hv_ball hv_cont w
        (fun q ↦ (hMw q (Set.mem_univ q)).trans (le_max_left _ _)) p hr
    · rw [Set.indicator_of_notMem hmem, norm_zero]; have := d.boundB_nonneg; positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, hnot_mem] with r hr hr_ne
    rcases lt_or_gt_of_ne (fun h ↦ hr_ne (Or.inl h)) with hlt1 | hgt1
    · have hev : ∀ᶠ p in 𝓝 p₀, r < p.val.2 :=
        (isOpen_lt continuous_const (continuous_snd.comp continuous_subtypeVal)).mem_nhds hlt1
      have hF0 : F p₀ r = 0 := by
        dsimp only [F]
        exact Set.indicator_of_notMem (s := Set.Ioc p₀.val.2 p₀.val.1)
          (fun h ↦ not_lt_of_ge h.1.le hlt1) _
      rw [hF0]; exact tendsto_const_nhds.congr' (hev.mono fun p hp ↦ by
        dsimp only [F]
        exact (Set.indicator_of_notMem (s := Set.Ioc p.val.2 p.val.1)
          (fun h ↦ not_lt_of_ge h.1.le hp) _).symm)
    · rcases lt_or_gt_of_ne (fun h ↦ hr_ne (Or.inr h)) with hlt2 | hgt2
      · have hev_open : IsOpen {p : katoTriangle T | p.val.2 < r ∧ r < p.val.1} :=
          (isOpen_lt (continuous_snd.comp continuous_subtypeVal) continuous_const).inter
            (isOpen_lt continuous_const (continuous_fst.comp continuous_subtypeVal))
        have hev : ∀ᶠ p in 𝓝 p₀, p.val.2 < r ∧ r < p.val.1 := hev_open.mem_nhds ⟨hgt1, hlt2⟩
        have hF0 : F p₀ r = U p₀.val.1 r (B (v r) (w (clampTri p₀ r))) := by
          dsimp only [F]
          exact Set.indicator_of_mem (s := Set.Ioc p₀.val.2 p₀.val.1) ⟨hgt1, hlt2.le⟩ _
        rw [hF0]
        let z := B (v r) (w (clampTri p₀ r))
        have hclamp_cont : Continuous (fun p : katoTriangle T ↦ clampTri p r) :=
          Continuous.subtype_mk (((continuous_snd.comp continuous_subtypeVal).max
            ((continuous_fst.comp continuous_subtypeVal).min continuous_const)).prodMk
            (continuous_snd.comp continuous_subtypeVal)) _
        have hz_lim : Tendsto (fun p : katoTriangle T ↦ B (v r) (w (clampTri p r))) (𝓝 p₀)
            (𝓝 z) := ((B (v r)).continuous.comp (w.continuous.comp hclamp_cont)).tendsto p₀
        have hU_lim : Tendsto (fun p : katoTriangle T ↦ U p.val.1 r z) (𝓝 p₀)
            (𝓝 (U p₀.val.1 r z)) := by
          have hc := (continuousOn_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont z).comp
            ((continuous_fst.comp continuous_subtypeVal).prodMk continuous_const).continuousOn
            (s := {p : katoTriangle T | p.val.2 < r ∧ r < p.val.1})
            (fun p hp ↦ ⟨p.property.1.trans hp.1.le, hp.2.le, p.property.2.2⟩)
          exact (nhdsWithin_eq_nhds.mpr hev) ▸ hc.continuousWithinAt ⟨hgt1, hlt2⟩
        have hdiff_lim : Tendsto (fun p : katoTriangle T ↦
            U p.val.1 r (B (v r) (w (clampTri p r)) - z)) (𝓝 p₀) (𝓝 0) := by
          refine squeeze_zero_norm (fun p ↦ ((U p.val.1 r).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (norm_katoLinearEvoX_le_exp_omega_T hι_inj hι_dense d hT
              hv_ball hv_cont p.property.2.2 hr.1.le) (norm_nonneg _))) ?_
          simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp
            (tendsto_sub_nhds_zero_iff.mpr hz_lim)).const_mul (Real.exp (d.ω * T))
        have hsum := hdiff_lim.add hU_lim; rw [zero_add] at hsum
        refine hsum.congr' (hev.mono fun p hp ↦ ?_)
        dsimp only [F]
        rw [Set.indicator_of_mem (s := Set.Ioc p.val.2 p.val.1) ⟨hp.1, hp.2.le⟩, map_sub,
          sub_add_cancel]
      · have hev : ∀ᶠ p in 𝓝 p₀, p.val.1 < r :=
          (isOpen_lt (continuous_fst.comp continuous_subtypeVal) continuous_const).mem_nhds hgt2
        have hF0 : F p₀ r = 0 := by
          dsimp only [F]
          exact Set.indicator_of_notMem (s := Set.Ioc p₀.val.2 p₀.val.1)
            (fun h ↦ not_lt_of_ge h.2 hgt2) _
        rw [hF0]; exact tendsto_const_nhds.congr' (hev.mono fun p hp ↦ by
          dsimp only [F]
          exact (Set.indicator_of_notMem (s := Set.Ioc p.val.2 p.val.1)
            (fun h ↦ not_lt_of_ge h.2 hp) _).symm)

private def katoVolterraMap (x : X) (w : C(katoTriangle T, X)) : C(katoTriangle T, X) where
  toFun p := katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.val.1 p.val.2 x -
    ∫ r in Set.Ioc p.val.2 p.val.1,
      katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.val.1 r (B (v r) (w (clampTri p r)))
  continuous_toFun :=
    ((continuousOn_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont x).comp_continuous
      continuous_subtypeVal fun p ↦ p.property).sub
      (continuous_katoVolterraInt hι_inj hι_dense d hT hv_ball hv_cont w)

private lemma katoVolterraMap_iterate_bound (x : X) :
    ∀ (k : ℕ) (w₁ w₂ : C(katoTriangle T, X)) (p : katoTriangle T),
      ‖((katoVolterraMap hι_inj hι_dense d hT hv_ball hv_cont x)^[k] w₁) p -
          ((katoVolterraMap hι_inj hι_dense d hT hv_ball hv_cont x)^[k] w₂) p‖ ≤
        (Real.exp (d.ω * T) * d.boundB) ^ k * (p.val.1 - p.val.2) ^ k / (k.factorial : ℝ) *
          dist w₁ w₂ := by
  let Φ := katoVolterraMap hι_inj hι_dense d hT hv_ball hv_cont x
  let C : ℝ := Real.exp (d.ω * T) * d.boundB
  have hC : 0 ≤ C := mul_nonneg (Real.exp_nonneg _) d.boundB_nonneg
  intro k; induction k with
  | zero =>
    intro w₁ w₂ p
    simpa only [Function.iterate_zero_apply, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
      div_one, ← dist_eq_norm] using ContinuousMap.dist_apply_le_dist p
  | succ k ih =>
    intro w₁ w₂ p
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    let g₁ := Φ^[k] w₁; let g₂ := Φ^[k] w₂
    let U := katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont
    have hsub : Set.Ioc p.val.2 p.val.1 ⊆ Set.Ioc 0 T :=
      Set.Ioc_subset_Ioc p.property.1 p.property.2.2
    have hdiff : (Φ g₁) p - (Φ g₂) p =
        (∫ r in Set.Ioc p.val.2 p.val.1, U p.val.1 r (B (v r) (g₂ (clampTri p r)))) -
          ∫ r in Set.Ioc p.val.2 p.val.1, U p.val.1 r (B (v r) (g₁ (clampTri p r))) := by
      change (U p.val.1 p.val.2 x - _) - (U p.val.1 p.val.2 x - _) = _
      rw [sub_sub_sub_cancel_left]
    have hrhs_int : IntegrableOn (fun r ↦ C ^ (k + 1) * dist w₁ w₂ *
        ((r - p.val.2) ^ k / (k.factorial : ℝ))) (Set.Ioc p.val.2 p.val.1) volume :=
      (by fun_prop : Continuous fun r ↦ C ^ (k + 1) * dist w₁ w₂ *
        ((r - p.val.2) ^ k / (k.factorial : ℝ))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hmono := norm_integral_sub_le measurableSet_Ioc
      ((integrableOn_volterraIntegrand hι_inj hι_dense d hT hv_ball hv_cont g₂ p).mono_set hsub)
      ((integrableOn_volterraIntegrand hι_inj hι_dense d hT hv_ball hv_cont g₁ p).mono_set hsub)
      hrhs_int fun r hr ↦ by
        have h_ih := ih w₁ w₂ (clampTri p r)
        rw [clampTri_eq_of_mem ⟨hr.1.le, hr.2⟩, norm_sub_rev] at h_ih
        rw [← _root_.map_sub, ← _root_.map_sub]
        calc ‖U p.val.1 r (B (v r) (g₂ (clampTri p r) - g₁ (clampTri p r)))‖
            ≤ ‖U p.val.1 r‖ * (‖B (v r)‖ * ‖g₂ (clampTri p r) - g₁ (clampTri p r)‖) :=
              ((U p.val.1 r).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((B (v r)).le_opNorm _) (norm_nonneg _))
          _ ≤ Real.exp (d.ω * T) * (d.boundB * (C ^ k * (r - p.val.2) ^ k / (k.factorial : ℝ) *
                dist w₁ w₂)) :=
              mul_le_mul (norm_katoLinearEvoX_le_exp_omega_T hι_inj hι_dense d hT hv_ball hv_cont
                p.property.2.2 (p.property.1.trans hr.1.le)) (mul_le_mul (d.B_norm_le (v r)
                (hv_ball r (Set.Ioc_subset_Icc_self (hsub hr)))) h_ih (norm_nonneg _)
                d.boundB_nonneg) (by positivity) (Real.exp_nonneg _)
          _ = C ^ (k + 1) * dist w₁ w₂ * ((r - p.val.2) ^ k / (k.factorial : ℝ)) := by
              simp only [C, pow_succ']; ring
    rw [hdiff]
    refine hmono.trans ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le p.property.2.1,
      intervalIntegral_sub_pow_div_factorial p.val.2 p.val.1 k]
    exact le_of_eq (by ring)

private lemma exists_unique_katoVolterraW (x : X) :
    ∃! w : C(katoTriangle T, X), katoVolterraMap hι_inj hι_dense d hT hv_ball hv_cont x w = w := by
  let Φ := katoVolterraMap hι_inj hι_dense d hT hv_ball hv_cont x
  let C : ℝ := Real.exp (d.ω * T) * d.boundB
  have hC : 0 ≤ C := mul_nonneg (Real.exp_nonneg _) d.boundB_nonneg
  have hdist : ∀ (k : ℕ) (w₁ w₂ : C(katoTriangle T, X)),
      dist (Φ^[k] w₁) (Φ^[k] w₂) ≤ (C * T) ^ k / (k.factorial : ℝ) * dist w₁ w₂ := fun k w₁ w₂ ↦ by
    rw [ContinuousMap.dist_le (by positivity)]
    intro p; rw [dist_eq_norm]
    refine (katoVolterraMap_iterate_bound hι_inj hι_dense d hT hv_ball hv_cont x k w₁ w₂ p).trans ?_
    have hpow : (p.val.1 - p.val.2) ^ k ≤ T ^ k :=
      pow_le_pow_left₀ (sub_nonneg.mpr p.property.2.1)
        (by linarith [p.property.1, p.property.2.2]) k
    calc C ^ k * (p.val.1 - p.val.2) ^ k / (k.factorial : ℝ) * dist w₁ w₂
        ≤ C ^ k * T ^ k / (k.factorial : ℝ) * dist w₁ w₂ := by gcongr
      _ = (C * T) ^ k / (k.factorial : ℝ) * dist w₁ w₂ := by simp only [C, mul_pow]
  obtain ⟨k, hk⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop (C * T)).eventually
    (gt_mem_nhds zero_lt_one)).exists
  have hcontr : ContractingWith ⟨(C * T) ^ k / (k.factorial : ℝ), by positivity⟩ Φ^[k] :=
    ⟨hk, LipschitzWith.of_dist_le_mul (hdist k)⟩
  have : Nonempty C(katoTriangle T, X) := ⟨ContinuousMap.const _ 0⟩
  exact ⟨hcontr.fixedPoint Φ^[k], hcontr.isFixedPt_fixedPoint_iterate, fun w hw ↦
    hcontr.fixedPoint_unique (Function.IsFixedPt.iterate hw k).eq⟩

/-- Unique continuous solution `w ∈ C(katoTriangle T, X)` of the Volterra–Duhamel equation
`w(t, s) = U(t, s) x - ∫_{Ioc s t} U(t, r)(B(v r)(w(r, s))) dr`. -/
def katoVolterraW (x : X) : C(katoTriangle T, X) :=
  (exists_unique_katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont x).choose

/-- Fixed-point integral equation satisfied by `katoVolterraW`. -/
theorem katoVolterraW_eq (x : X) (p : katoTriangle T) :
    katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont x p =
      katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.val.1 p.val.2 x -
        ∫ r in Set.Ioc p.val.2 p.val.1,
          katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.val.1 r
            (B (v r) (katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont x
              ⟨(max p.val.2 (min p.val.1 r), p.val.2), p.property.1, le_max_left _ _,
                max_le (p.property.2.1.trans p.property.2.2)
                  ((min_le_left _ _).trans p.property.2.2)⟩)) :=
  congrArg (fun f : C(katoTriangle T, X) ↦ f p)
    (exists_unique_katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont x).choose_spec.1.symm

/-- Uniqueness of continuous solutions in `C(katoTriangle T, X)` to the `katoVolterraW`
Volterra–Duhamel equation. -/
theorem eq_katoVolterraW_of_eq {x : X} {w : C(katoTriangle T, X)}
    (hw : ∀ p : katoTriangle T, w p =
      katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.val.1 p.val.2 x -
        ∫ r in Set.Ioc p.val.2 p.val.1,
          katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.val.1 r
            (B (v r) (w ⟨(max p.val.2 (min p.val.1 r), p.val.2), p.property.1, le_max_left _ _,
              max_le (p.property.2.1.trans p.property.2.2)
                ((min_le_left _ _).trans p.property.2.2)⟩))) :
    w = katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont x :=
  (exists_unique_katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont x).choose_spec.2 w
    (ContinuousMap.ext fun p ↦ (hw p).symm)

end VolterraFixedPoint

/-! ### 3. Strong `Y`-convergence of `stepEvoY` and construction of `katoLinearEvoY` -/

section LinearEvoY

private def clampTriS (s T t : ℝ) (hs : 0 ≤ s) (hsT : s ≤ T) : katoTriangle T :=
  ⟨(max s (min T t), s), hs, le_max_left _ _, max_le hsT (min_le_left _ _)⟩

private lemma clampTriS_eq {s T t : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (ht : t ∈ Set.Icc s T) :
    clampTriS s T t hs hsT = ⟨(t, s), hs, ht.1, ht.2⟩ := by
  ext <;> simp [clampTriS, min_eq_right ht.2, max_eq_right ht.1]

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
  {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
  {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)
  {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
  (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))

include hι_inj hι_dense d hT hv_ball hv_cont

/-- Uniform convergence in `t ∈ Set.Icc s T` of `S (stepEvoY ... t s y)` to
`katoVolterraW ... (S y) ⟨(t, s), _⟩` for every `0 ≤ s ≤ T` and `y : Y`. -/
theorem tendstoUniformlyOn_S_stepEvoY_katoVolterraW {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (y : Y) :
    TendstoUniformlyOn
      (fun N t ↦ S (stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N t s y))
      (fun t ↦ katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont (S y)
        ⟨(max s (min T t), s), hs, le_max_left _ _, max_le hsT (min_le_left _ _)⟩)
      Filter.atTop (Set.Icc s T) := by
  let TX := steklovStepSemigroupX hι_inj d hT hv_ball hv_cont
  let TY := steklovStepSemigroupY hι_inj d hT hv_ball hv_cont
  let U := katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont
  let W := katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont (S y)
  let w : ℕ → ℕ → Y := fun N j ↦ if j < N then steklovStepVal v T N j else 0
  let M_X : ℝ := Real.exp (d.ω * T); let C_B : ℝ := M_X * d.boundB
  have hCB_nn : 0 ≤ C_B := mul_nonneg (Real.exp_nonneg _) d.boundB_nonneg
  obtain ⟨K_W0, hKW0⟩ := isCompact_univ.exists_bound_of_continuousOn W.continuous.continuousOn
  let K_W : ℝ := max K_W0 0
  have hW_le : ∀ p : katoTriangle T, ‖W p‖ ≤ K_W := fun p ↦ (hKW0 p (Set.mem_univ p)).trans
    (le_max_left _ _)
  let z_ref : ℝ → X := (Set.Icc s T).indicator (fun r ↦ W (clampTriS s T r hs hsT))
  let g_ref : ℝ → X := fun r ↦ B (v r) (z_ref r)
  have hclamp_cont : Continuous (fun t : ℝ ↦ clampTriS s T t hs hsT) := Continuous.subtype_mk
    ((continuous_const.max (continuous_const.min continuous_id)).prodMk continuous_const) _
  have hg_ref_int : IntegrableOn g_ref (Set.Ioc 0 T) volume :=
    integrableOn_Ioc_apply (aestronglyMeasurable_B_v hι_inj d hv_ball hv_cont)
      ((W.continuous.comp hclamp_cont).stronglyMeasurable.indicator
        measurableSet_Icc).aestronglyMeasurable
      fun r hr ↦ by
        have hz : ‖z_ref r‖ ≤ K_W := by
          dsimp [z_ref]; by_cases hmem : r ∈ Set.Icc s T
          · rw [Set.indicator_of_mem hmem]; exact hW_le _
          · rw [Set.indicator_of_notMem hmem, norm_zero]; exact le_max_right _ _
        exact ((B (v r)).le_opNorm _).trans (mul_le_mul
          (d.B_norm_le (v r) (hv_ball r (Set.Ioc_subset_Icc_self hr))) hz (norm_nonneg _)
          d.boundB_nonneg)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let ε' : ℝ := ε / (2 * Real.exp (C_B * T)); have hε' : 0 < ε' := by positivity
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_stepEvoX_katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont (S y)))
    (ε' / 3) (by positivity))
  obtain ⟨N₂, hN₂⟩ := exists_nat_mul_integral_steklovStepFun_sub_lt hι_inj d hT hv_ball hv_cont
    (M_X * d.C₂ * K_W) (by have := d.C₂_nonneg; positivity) (ε' / 3) (by positivity)
  obtain ⟨N₃, hN₃⟩ := tendsto_integral_norm_stepEvoX_sub_katoLinearEvoX hι_inj hι_dense d hT
    hv_ball hv_cont hg_ref_int (ε := ε' / 3) (by positivity)
  refine Filter.eventually_atTop.mpr ⟨max (max N₁ N₂) (max N₃ 1), fun N hN t ht ↦ ?_⟩
  have ⟨hN_1, hN_2, hN_3, hN_pos⟩ : N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N ∧ 0 < N := by omega
  let φ : ℝ → ℝ := fun r ↦ ‖S (stepEvoY (TY N) T N r s y) - W (clampTriS s T r hs hsT)‖
  have hφ_cont : ContinuousOn φ (Set.Icc s T) :=
    ((S.continuous.comp ((continuous_stepEvoY_apply (TY N) T N y).comp
      (continuous_id.prodMk continuous_const))).sub
      (W.continuous.comp hclamp_cont)).norm.continuousOn
  have hφ_gron : ∀ τ ∈ Set.Icc s T, φ τ ≤ ε' + C_B * ∫ r in s..τ, φ r := fun τ hτ ↦ by
    have hsub_sτ : Set.Ioc s τ ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc hs hτ.2
    have hduhN := S_stepEvoY_apply_eq_duhamel S B (w N) (TX N) (TY N) hT hN_pos hs hτ.1 hτ.2
      (fun j _ τ' hτ' x ↦ by
        have h := S_steklovStepSemigroupY_apply_eq_duhamel hι_inj d hT hv_ball hv_cont N j hτ'
          (S.symm x)
        rwa [S.apply_symm_apply] at h) y
    have hW_eq := katoVolterraW_eq hι_inj hι_dense d hT hv_ball hv_cont (S y) ⟨(τ, s), hs, hτ.1,
      hτ.2⟩
    let g₁ : ℝ → X := fun r ↦ B (steklovStepFun v T N r) (S (stepEvoY (TY N) T N r s y))
    have hg₁_int : IntegrableOn g₁ (Set.Ioc s τ) volume :=
      integrableOn_Ioc_apply
        ((aestronglyMeasurable_comp_S_ball S d.R_S_pos (continuousOn_B_S_ball d) measurableSet_Ioc
          (integrableOn_steklovStepFun_Ioc' v T hN_pos).aestronglyMeasurable
          (fun _ hr ↦ norm_S_steklovStepFun_le hι_inj d hT hv_ball hv_cont hN_pos
            (Set.Ioc_subset_Icc_self hr))).mono_measure (Measure.restrict_mono hsub_sτ le_rfl))
        (((S.continuous.continuousOn.comp ((continuous_stepEvoY_apply (TY N) T N y).comp
          (continuous_id.prodMk continuous_const)).continuousOn (fun _ _ ↦ Set.mem_univ _)).mono
          (Set.Ioc_subset_Icc_self.trans' hsub_sτ)).aestronglyMeasurable measurableSet_Ioc)
        fun r hr ↦ ((B _).le_opNorm _).trans (mul_le_mul (d.B_norm_le _ (norm_S_steklovStepFun_le
          hι_inj d hT hv_ball hv_cont hN_pos (Set.Ioc_subset_Icc_self (hsub_sτ hr))))
          (norm_S_stepEvoY_steklov_le hι_inj d hT hv_ball hv_cont hN_pos hs hr.1.le
            (hr.2.trans hτ.2) y) (norm_nonneg _) d.boundB_nonneg)
    have hφ_Icc : IntegrableOn φ (Set.Icc s τ) volume :=
      (hφ_cont.mono (Set.Icc_subset_Icc_right hτ.2)).integrableOn_Icc
    have hbφ_int : IntegrableOn (fun r ↦ d.boundB * φ r) (Set.Ioc s τ) volume :=
      (hφ_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul d.boundB
    have hbv_int := ((integrableOn_steklovStepFun_sub hι_inj d hv_ball hv_cont hN_pos).mono_set
      hsub_sτ).const_mul (d.C₂ * K_W)
    have hb_sum : IntegrableOn (fun r ↦ d.boundB * φ r +
        d.C₂ * K_W * ‖steklovStepFun v T N r - v r‖) (Set.Ioc s τ) volume := hbφ_int.add hbv_int
    have hbd := norm_integral_stepEvoX_sub_katoLinearEvoX_le hι_inj hι_dense d hT hv_ball hv_cont
      hN_pos hs hτ.2 hg₁_int hg_ref_int hb_sum fun r hr ↦ by
        have hr_Icc := Set.Ioc_subset_Icc_self (hsub_sτ hr)
        have hr_sT : r ∈ Set.Icc s T := ⟨hr.1.le, hr.2.trans hτ.2⟩
        have hsplit : g₁ r - g_ref r = B (steklovStepFun v T N r) (S (stepEvoY (TY N) T N r s y) -
            W (clampTriS s T r hs hsT)) + (B (steklovStepFun v T N r) - B (v r)) (z_ref r) := by
          dsimp [g₁, g_ref, z_ref]; rw [Set.indicator_of_mem hr_sT, map_sub, sub_apply]; abel
        have h1 : ‖B (steklovStepFun v T N r)
            (S (stepEvoY (TY N) T N r s y) - W (clampTriS s T r hs hsT))‖ ≤ d.boundB * φ r :=
          ((B _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (d.B_norm_le _
            (norm_S_steklovStepFun_le hι_inj d hT hv_ball hv_cont hN_pos hr_Icc)) (norm_nonneg _))
        have hz : ‖z_ref r‖ ≤ K_W := by
          dsimp [z_ref]; rw [Set.indicator_of_mem hr_sT]; exact hW_le _
        have h2 : ‖(B (steklovStepFun v T N r) - B (v r)) (z_ref r)‖ ≤
            d.C₂ * K_W * ‖steklovStepFun v T N r - v r‖ :=
          ((B _ - B _).le_opNorm _).trans ((mul_le_mul (d.B_lipschitz _ _
            (norm_S_steklovStepFun_le hι_inj d hT hv_ball hv_cont hN_pos hr_Icc) (hv_ball r hr_Icc))
            hz (norm_nonneg _) (mul_nonneg d.C₂_nonneg (norm_nonneg _))).trans_eq (by ring))
        rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
    rw [integral_add hbφ_int hbv_int, integral_const_mul, integral_const_mul] at hbd
    have hφ_int_eq : (∫ a in Set.Ioc s τ, φ a) = ∫ a in s..τ, φ a :=
      (intervalIntegral.integral_of_le hτ.1).symm
    have hf₁_eq : (∫ r in Set.Ioc s τ,
        stepEvoX (TX N) T N τ r (B (stepPiece (w N) T N r) (S (stepEvoY (TY N) T N r s y)))) =
        ∫ r in Set.Ioc s τ, stepEvoX (TX N) T N τ r (g₁ r) :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        dsimp [g₁, w]; rw [stepPiece_steklovStepVal_eq v hN_pos (hsub_sτ hr)]
    have hf₂_eq : (∫ r in Set.Ioc s τ, U τ r (B (v r) (W ⟨(max s (min τ r), s), hs, le_max_left _ _,
        max_le (hτ.1.trans hτ.2) ((min_le_left _ _).trans hτ.2)⟩))) =
        ∫ r in Set.Ioc s τ, U τ r (g_ref r) :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        dsimp [g_ref, z_ref]
        have hr_Icc : r ∈ Set.Icc s T := ⟨hr.1.le, hr.2.trans hτ.2⟩
        have hpt : (⟨(max s (min τ r), s), hs, le_max_left _ _,
            max_le (hτ.1.trans hτ.2) ((min_le_left _ _).trans hτ.2)⟩ : katoTriangle T) =
            ⟨(r, s), hs, hr.1.le, hr.2.trans hτ.2⟩ := by
          ext <;> simp [min_eq_right hr.2, max_eq_right hr.1.le]
        rw [hpt, Set.indicator_of_mem hr_Icc, clampTriS_eq hs hsT hr_Icc]
    have hnorm₂ := hN₂ N hN_2 hs hτ.2
    have hnorm₃' : ∫ r in Set.Ioc 0 τ, ‖stepEvoX (TX N) T N τ r (g_ref r) - U τ r (g_ref r)‖ <
        ε' / 3 := hN₃ N hN_3 τ ⟨hs.trans hτ.1, hτ.2⟩
    have hinit : ‖stepEvoX (TX N) T N τ s (S y) - U τ s (S y)‖ < ε' / 3 := by
      have h1 := hN₁ N hN_1 (τ, s) ⟨hs, hτ.1, hτ.2⟩
      rw [dist_eq_norm, norm_sub_rev] at h1; exact h1
    have hsplit_eq : S (stepEvoY (TY N) T N τ s y) - W (clampTriS s T τ hs hsT) =
        (stepEvoX (TX N) T N τ s (S y) - U τ s (S y)) -
          ((∫ r in Set.Ioc s τ, stepEvoX (TX N) T N τ r (g₁ r)) -
            ∫ r in Set.Ioc s τ, U τ r (g_ref r)) := by
      rw [clampTriS_eq hs hsT hτ, hduhN, hW_eq, hf₁_eq, hf₂_eq]; abel
    change ‖S (stepEvoY (TY N) T N τ s y) - W (clampTriS s T τ hs hsT)‖ ≤
      ε' + C_B * ∫ r in s..τ, φ r
    rw [hsplit_eq]
    have hbd' : ‖(∫ r in Set.Ioc s τ, stepEvoX (TX N) T N τ r (g₁ r)) -
        ∫ r in Set.Ioc s τ, U τ r (g_ref r)‖ ≤
        (C_B * ∫ r in s..τ, φ r) +
        (M_X * d.C₂ * K_W * ∫ r in Set.Ioc s τ, ‖steklovStepFun v T N r - v r‖) +
        ∫ r in Set.Ioc 0 τ, ‖stepEvoX (TX N) T N τ r (g_ref r) - U τ r (g_ref r)‖ := by
      have hbd0 : ‖(∫ r in Set.Ioc s τ, stepEvoX (TX N) T N τ r (g₁ r)) -
          ∫ r in Set.Ioc s τ, U τ r (g_ref r)‖ ≤
          M_X * ((d.boundB * ∫ a in Set.Ioc s τ, φ a) +
            d.C₂ * K_W * ∫ a in Set.Ioc s τ, ‖steklovStepFun v T N a - v a‖) +
          ∫ r in Set.Ioc 0 τ, ‖stepEvoX (TX N) T N τ r (g_ref r) - U τ r (g_ref r)‖ := hbd
      rw [hφ_int_eq, mul_add] at hbd0
      have h1' : M_X * (d.boundB * ∫ a in s..τ, φ a) = C_B * ∫ r in s..τ, φ r := by
        dsimp [C_B]; ring
      have h2' : M_X * (d.C₂ * K_W * ∫ a in Set.Ioc s τ, ‖steklovStepFun v T N a - v a‖) =
          M_X * d.C₂ * K_W * ∫ r in Set.Ioc s τ, ‖steklovStepFun v T N r - v r‖ := by ring
      linarith
    exact (norm_sub_le _ _).trans (by linarith [hbd', hnorm₂, hnorm₃', hinit])
  have hlt : φ t < ε := by
    calc φ t ≤ ε' * Real.exp (C_B * (t - s)) :=
          TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc hCB_nn
            (ae_restrict_of_forall_mem measurableSet_Icc hφ_gron) ht (hφ_gron t ht)
      _ ≤ ε' * Real.exp (C_B * T) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1, ht.2]) hCB_nn))
          hε'.le
      _ = ε / 2 := by dsimp [ε']; field_simp
      _ < ε := half_lt_self hε
  rw [dist_eq_norm, norm_sub_rev]; exact hlt

/-- Supremum convergence on `Set.Icc s T` of `‖S (stepEvoY ... t s y) - katoVolterraW ... (S y)
⟨(t, s), _⟩‖` to `0` as `N → ∞` for every `0 ≤ s ≤ T` and `y : Y`. -/
theorem tendsto_S_stepEvoY_katoVolterraW {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (y : Y) :
    Tendsto (fun N : ℕ ↦ ⨆ t : Set.Icc s T,
        ‖S (stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N t.val s y) -
          katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont (S y)
            ⟨(t.val, s), hs, t.property.1, t.property.2⟩‖) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_S_stepEvoY_katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont hs hsT y)
    (ε / 2) (by positivity))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hne : Nonempty (Set.Icc s T) := ⟨⟨s, le_rfl, hsT⟩⟩
  have hpt : ∀ t : Set.Icc s T,
      ‖S (stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N t.val s y) -
        katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont (S y)
          ⟨(t.val, s), hs, t.property.1, t.property.2⟩‖ ≤ ε / 2 := fun t ↦ by
    have h1 := hN₀ N hN t.val t.property
    rw [dist_eq_norm, norm_sub_rev] at h1
    simpa only [min_eq_right t.property.2, max_eq_right t.property.1] using h1.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
  linarith [ciSup_le hpt]

private lemma tendsto_stepEvoY_S_symm_katoVolterraW {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (y : Y) :
    Tendsto (fun N : ℕ ↦ stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N t s y)
      Filter.atTop (𝓝 (S.symm (katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont (S y)
        ⟨(t, s), hs, hst, ht⟩))) := by
  have hlim := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_S_stepEvoY_katoVolterraW
    hι_inj hι_dense d hT hv_ball hv_cont hs (hst.trans ht) y)
  have hpt : Tendsto (fun N : ℕ ↦
      S (stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N t s y)) Filter.atTop
      (𝓝 (katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont (S y) ⟨(t, s), hs, hst, ht⟩)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlim ε hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have h1 := hN₀ N hN t ⟨hst, ht⟩
    rw [dist_comm] at h1; simpa only [min_eq_right ht, max_eq_right hst] using h1
  exact ((S.symm.continuous.tendsto _).comp hpt).congr fun N ↦ S.symm_apply_apply _

/-- Strong-limit nonautonomous linear evolution operator family on `Y` associated with `v` on
`0 ≤ s ≤ t ≤ T` (extended by `1` outside). -/
def katoLinearEvoY (t s : ℝ) : Y →L[ℝ] Y :=
  if h : 0 ≤ s ∧ s ≤ t ∧ t ≤ T then
    let lim := fun y ↦ tendsto_stepEvoY_S_symm_katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont
      h.1 h.2.1 h.2.2 y
    LinearMap.mkContinuous
      { toFun := fun y ↦
          S.symm (katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont (S y) ⟨(t, s), h⟩)
        map_add' := fun y₁ y₂ ↦ tendsto_nhds_unique ((lim (y₁ + y₂)).congr fun N ↦
          (stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N t s).map_add y₁ y₂)
          ((lim y₁).add (lim y₂))
        map_smul' := fun c y ↦ by
          have hc := (lim (c • y)).congr fun N ↦
            (stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N t s).map_smul c y
          simpa only [RingHom.id_apply] using tendsto_nhds_unique hc ((lim y).const_smul c) }
      (‖(S.symm : X →L[ℝ] Y)‖ * ‖(S : Y →L[ℝ] X)‖ * Real.exp ((d.ω + d.boundB) * (t - s)))
      (fun y ↦ le_of_tendsto (lim y).norm ((eventually_ge_atTop 1).mono fun N hN ↦ by
        have hS := norm_S_stepEvoY_apply_le S
          (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T (fun j _ τ z ↦
            norm_S_steklovStepSemigroupY_apply_le hι_inj d hT hv_ball hv_cont N j τ z)
          hN h.1 h.2.1 h.2.2 y
        calc ‖stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N t s y‖
            = ‖S.symm (S (stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N)
                T N t s y))‖ := by rw [S.symm_apply_apply]
          _ ≤ ‖(S.symm : X →L[ℝ] Y)‖ * (Real.exp ((d.ω + d.boundB) * (t - s)) *
                (‖(S : Y →L[ℝ] X)‖ * ‖y‖)) := ((S.symm : X →L[ℝ] Y).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_left
                ((S : Y →L[ℝ] X).le_opNorm y) (Real.exp_nonneg _))) (norm_nonneg _))
          _ = ‖(S.symm : X →L[ℝ] Y)‖ * ‖(S : Y →L[ℝ] X)‖ *
                Real.exp ((d.ω + d.boundB) * (t - s)) * ‖y‖ := by ring))
  else 1

private lemma katoLinearEvoY_apply_of_mem {t s : ℝ} (h : (t, s) ∈ katoTriangle T) (y : Y) :
    katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s y =
      S.symm (katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont (S y) ⟨(t, s), h⟩) := by
  rw [katoLinearEvoY]; simp only [h.1, h.2.1, h.2.2, and_self, ↓reduceDIte,
    LinearMap.mkContinuous_apply]; rfl

private lemma S_katoLinearEvoY_apply_of_mem {t s : ℝ} (h : (t, s) ∈ katoTriangle T) (y : Y) :
    S (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s y) =
      katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont (S y) ⟨(t, s), h⟩ := by
  rw [katoLinearEvoY_apply_of_mem hι_inj hι_dense d hT hv_ball hv_cont h y, S.apply_symm_apply]

/-- Pointwise convergence in `Y` of `stepEvoY` to `katoLinearEvoY` on `0 ≤ s ≤ t ≤ T`. -/
theorem tendsto_stepEvoY_katoLinearEvoY_apply {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (y : Y) :
    Tendsto
      (fun N : ℕ ↦ stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N t s y)
      Filter.atTop (𝓝 (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s y)) := by
  rw [katoLinearEvoY_apply_of_mem hι_inj hι_dense d hT hv_ball hv_cont ⟨hs, hst, ht⟩ y]
  exact tendsto_stepEvoY_S_symm_katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont hs hst ht y

/-- Uniform convergence in `Y` on `t ∈ Set.Icc s T` of `stepEvoY` to `katoLinearEvoY`. -/
theorem tendstoUniformlyOn_stepEvoY_katoLinearEvoY {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (y : Y) :
    TendstoUniformlyOn
      (fun N t ↦ stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N t s y)
      (fun t ↦ katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s y)
      Filter.atTop (Set.Icc s T) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let M_S : ℝ := ‖(S.symm : X →L[ℝ] Y)‖ + 1; have hMS_pos : 0 < M_S := by positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_S_stepEvoY_katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont hs hsT y)
    (ε / M_S) (by positivity))
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN t ht ↦ ?_⟩
  have h1 := hN₀ N hN t ht; simp only [min_eq_right ht.2, max_eq_right ht.1] at h1
  rw [← S_katoLinearEvoY_apply_of_mem hι_inj hι_dense d hT hv_ball hv_cont ⟨hs, ht.1, ht.2⟩ y,
    dist_eq_norm] at h1
  rw [dist_eq_norm, ← S.symm_apply_apply (katoLinearEvoY _ _ _ _ _ _ t s y -
    stepEvoY _ T N t s y), map_sub]
  calc ‖S.symm (S (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s y) -
          S (stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N t s y))‖
      ≤ M_S * ‖S (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s y) -
          S (stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T N t s y)‖ :=
        ((S.symm : X →L[ℝ] Y).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (by dsimp [M_S]; linarith) (norm_nonneg _))
    _ < M_S * (ε / M_S) := mul_lt_mul_of_pos_left h1 hMS_pos
    _ = ε := mul_div_cancel₀ ε hMS_pos.ne'

/-- Identity property `katoLinearEvoY ... s s = 1` at equal times. -/
theorem katoLinearEvoY_self (s : ℝ) :
    katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont s s = 1 := by
  by_cases hs : 0 ≤ s ∧ s ≤ s ∧ s ≤ T
  · ext y
    have hlim := tendsto_stepEvoY_katoLinearEvoY_apply hι_inj hι_dense d hT hv_ball hv_cont
      hs.1 hs.2.1 hs.2.2 y
    simp_rw [stepEvoY_self_apply] at hlim
    simpa only [one_apply_eq_self] using tendsto_nhds_unique hlim tendsto_const_nhds
  · rw [katoLinearEvoY, dite_eq_right_iff.mpr fun h ↦ absurd h hs]

/-- Pointwise identity property `katoLinearEvoY ... s s y = y` at equal times. -/
@[simp] theorem katoLinearEvoY_self_apply (s : ℝ) (y : Y) :
    katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont s s y = y := by
  rw [katoLinearEvoY_self]; rfl

/-- When `t ≤ s`, `katoLinearEvoY ... t s = 1`. -/
theorem katoLinearEvoY_of_le {t s : ℝ} (hts : t ≤ s) :
    katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s = 1 := by
  rcases hts.eq_or_lt with rfl | hlt
  · exact katoLinearEvoY_self hι_inj hι_dense d hT hv_ball hv_cont t
  · rw [katoLinearEvoY, dite_eq_right_iff.mpr fun h ↦ absurd h.2.1 (not_le_of_gt hlt)]

/-- Embedding intertwining `ι (katoLinearEvoY ... t s y) = katoLinearEvoX ... t s (ι y)` on
`0 ≤ s ≤ t ≤ T`. -/
theorem map_katoLinearEvoY_apply {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (y : Y) :
    ι (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s y) =
      katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s (ι y) := by
  have hY := (ι.continuous.tendsto _).comp
    (tendsto_stepEvoY_katoLinearEvoY_apply hι_inj hι_dense d hT hv_ball hv_cont hs hst ht y)
  have hX := tendsto_stepEvoX_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont
    hs hst ht (ι y)
  rw [← show (fun N : ℕ ↦ ι (stepEvoY (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N)
      T N t s y)) = _ from funext fun N ↦ map_stepEvoY_apply ι _ _ T N
    (fun j _ τ z ↦ map_steklovStepSemigroupY_apply hι_inj d hT hv_ball hv_cont N j τ z) t s y] at hX
  exact tendsto_nhds_unique hY hX

/-- Embedding intertwining `ι (katoLinearEvoY ... t s y) = katoLinearEvoX ... t s (ι y)` when
`t ≤ s`. -/
theorem map_katoLinearEvoY_apply_of_le {t s : ℝ} (hts : t ≤ s) (y : Y) :
    ι (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s y) =
      katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s (ι y) := by
  rw [katoLinearEvoY_of_le hι_inj hι_dense d hT hv_ball hv_cont hts,
    katoLinearEvoX_of_le hι_inj hι_dense d hT hv_ball hv_cont hts,
    one_apply_eq_self, one_apply_eq_self]

/-- Exponential `S`-norm growth bound for `katoLinearEvoY` on `0 ≤ s ≤ t ≤ T`. -/
theorem norm_S_katoLinearEvoY_apply_le {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (y : Y) :
    ‖S (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s y)‖ ≤
      Real.exp ((d.ω + d.boundB) * (t - s)) * ‖S y‖ :=
  le_of_tendsto ((S.continuous.tendsto _).comp (tendsto_stepEvoY_katoLinearEvoY_apply
    hι_inj hι_dense d hT hv_ball hv_cont hs hst ht y)).norm
    ((eventually_ge_atTop 1).mono fun N hN ↦ norm_S_stepEvoY_apply_le S
      (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N) T (fun j _ τ z ↦
        norm_S_steklovStepSemigroupY_apply_le hι_inj d hT hv_ball hv_cont N j τ z)
      hN hs hst ht y)

private lemma norm_katoLinearEvoY_apply_le {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T)
    (y : Y) :
    ‖katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont r s y‖ ≤
      ‖(S.symm : X →L[ℝ] Y)‖ * Real.exp ((d.ω + d.boundB) * T) * ‖S y‖ := by
  have hS_y : ‖S (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont r s y)‖ ≤
      Real.exp ((d.ω + d.boundB) * T) * ‖S y‖ :=
    (norm_S_katoLinearEvoY_apply_le hι_inj hι_dense d hT hv_ball hv_cont hs hsr hr y).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith) (add_nonneg d.ω_nonneg d.boundB_nonneg))) (norm_nonneg _))
  exact (show ‖katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont r s y‖ =
      ‖S.symm (S (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont r s y))‖ by
        rw [S.symm_apply_apply]).trans_le (((S.symm : X →L[ℝ] Y).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left hS_y (norm_nonneg _)).trans_eq (by ring)))

/-- Operator-norm bound for `katoLinearEvoY` on `0 ≤ s ≤ t ≤ T`. -/
theorem norm_katoLinearEvoY_le {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s‖ ≤
      ‖(S.symm : X →L[ℝ] Y)‖ * ‖(S : Y →L[ℝ] X)‖ * Real.exp ((d.ω + d.boundB) * (t - s)) := by
  rw [katoLinearEvoY]; simp only [hs, hst, ht, and_self, ↓reduceDIte]
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)) _

/-- Pointwise cocycle composition law for `katoLinearEvoY` on `0 ≤ s ≤ r ≤ t ≤ T`. -/
theorem katoLinearEvoY_comp_apply {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t)
    (ht : t ≤ T) (y : Y) :
    katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t r
      (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont r s y) =
      katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s y := by
  apply hι_inj
  rw [map_katoLinearEvoY_apply hι_inj hι_dense d hT hv_ball hv_cont (hs.trans hsr) hrt ht,
    map_katoLinearEvoY_apply hι_inj hι_dense d hT hv_ball hv_cont hs hsr (hrt.trans ht),
    map_katoLinearEvoY_apply hι_inj hι_dense d hT hv_ball hv_cont hs (hsr.trans hrt) ht,
    katoLinearEvoX_comp_apply hι_inj hι_dense d hT hv_ball hv_cont hs hsr hrt ht]

/-- Cocycle composition law for `katoLinearEvoY` on `0 ≤ s ≤ r ≤ t ≤ T`. -/
theorem katoLinearEvoY_comp {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (ht : t ≤ T) :
    katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t r ∘L
        katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont r s =
      katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s :=
  ContinuousLinearMap.ext fun y ↦
    katoLinearEvoY_comp_apply hι_inj hι_dense d hT hv_ball hv_cont hs hsr hrt ht y

/-- Joint strong continuity of `(t, s) ↦ katoLinearEvoY ... t s y` on
`{p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}`. -/
theorem continuousOn_katoLinearEvoY_apply (y : Y) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont p.1 p.2 y)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (S.symm.continuous.comp
    (katoVolterraW hι_inj hι_dense d hT hv_ball hv_cont (S y)).continuous).congr fun p ↦
    (katoLinearEvoY_apply_of_mem hι_inj hι_dense d hT hv_ball hv_cont p.property y).symm

/-- Global Duhamel identity for `S (katoLinearEvoY ... t s y)` on `0 ≤ s ≤ t ≤ T`. -/
theorem S_katoLinearEvoY_apply_eq_duhamel {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (y : Y) :
    S (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont t s y) =
      katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s (S y) -
        ∫ r in Set.Ioc s t,
          katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t r
            (B (v r) (S (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont r s y))) := by
  rw [S_katoLinearEvoY_apply_of_mem hι_inj hι_dense d hT hv_ball hv_cont ⟨hs, hst, ht⟩ y,
    katoVolterraW_eq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have hr_tri : (r, s) ∈ katoTriangle T := ⟨hs, hr.1.le, hr.2.trans ht⟩
  have h_pt : (⟨(max s (min t r), s), hs, le_max_left _ _,
      max_le (hst.trans ht) ((min_le_left _ _).trans ht)⟩ : katoTriangle T) = ⟨(r, s), hr_tri⟩ := by
    ext <;> simp [min_eq_right hr.2, max_eq_right hr.1.le]
  rw [h_pt, S_katoLinearEvoY_apply_of_mem hι_inj hι_dense d hT hv_ball hv_cont hr_tri y]

end LinearEvoY

/-! ### 4. Limit integral and two-curve comparison identities -/

section LimitIntegrals

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
  {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
  {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)

private lemma norm_A_Y_sub_le_two_boundA {w₁ w₂ : Y} (h₁ : ‖S w₁‖ ≤ R_S) (h₂ : ‖S w₂‖ ≤ R_S) :
    ‖A_Y w₂ - A_Y w₁‖ ≤ 2 * d.boundA := by
  refine (norm_sub_le _ _).trans ?_
  linarith [d.A_Y_norm_le w₂ h₂, d.A_Y_norm_le w₁ h₁]

/-- **Left limit integral identity**: for `0 ≤ s ≤ t ≤ T` and `y : Y`,
`katoLinearEvoX ... t s (ι y) - ι y = -∫ r in Set.Ioc s t, A_Y (v r) (katoLinearEvoY ... r s y)`. -/
theorem katoLinearEvoX_sub_self_eq_integral_left
    {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (y : Y) :
    katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s (ι y) - ι y =
      -∫ r in Set.Ioc s t,
        A_Y (v r) (katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont r s y) := by
  let TX := steklovStepSemigroupX hι_inj d hT hv_ball hv_cont
  let TY := steklovStepSemigroupY hι_inj d hT hv_ball hv_cont
  let V := katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont
  let w : ℕ → ℕ → Y := fun N j ↦ if j < N then steklovStepVal v T N j else 0
  have hint_eq : ∀ N : ℕ, 0 < N → stepEvoX (TX N) T N t s (ι y) - ι y =
      -∫ r in Set.Ioc s t, A_Y (steklovStepFun v T N r) (stepEvoY (TY N) T N r s y) := by
    intro N hN
    rw [stepEvoX_sub_self_eq_integral_left ι A A_Y (w N) (TX N) (TY N) hT hN hs hst ht
      (fun j _ ↦ steklovStepSemigroupX_generator hι_inj d hT hv_ball hv_cont N j)
      (fun j _ z ↦ d.A_Y_spec _ z (norm_S_steklovStepVal_branch_le' hι_inj d hT hv_ball hv_cont
        N j))
      (fun j _ τ z ↦ map_steklovStepSemigroupY_apply hι_inj d hT hv_ball hv_cont N j τ z) y]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      dsimp [w]; rw [stepPiece_steklovStepVal_eq v hN (Set.Ioc_subset_Ioc hs ht hr)]
  have hLHS : Tendsto (fun N : ℕ ↦
        -∫ r in Set.Ioc s t, A_Y (steklovStepFun v T N r) (stepEvoY (TY N) T N r s y))
      Filter.atTop (𝓝 (katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s (ι y) - ι y)) :=
    ((tendsto_stepEvoX_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont hs hst ht
      (ι y)).sub tendsto_const_nhds).congr' ((eventually_ge_atTop 1).mono fun N hN ↦ hint_eq N hN)
  have hRHS_lim : Tendsto
      (fun N : ℕ ↦ ∫ r in Set.Ioc s t, A_Y (steklovStepFun v T N r) (stepEvoY (TY N) T N r s y))
      Filter.atTop (𝓝 (∫ r in Set.Ioc s t, A_Y (v r) (V r s y))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let K_Y : ℝ := ‖(S.symm : X →L[ℝ] Y)‖ * Real.exp ((d.ω + d.boundB) * T) * ‖S y‖
    have hKY_nn : 0 ≤ K_Y := by have := d.ω_nonneg; have := d.boundB_nonneg; positivity
    obtain ⟨N₁, hN₁⟩ := exists_nat_mul_integral_steklovStepFun_sub_lt hι_inj d hT hv_ball hv_cont
      (d.C₁ * ‖ι‖ * K_Y) (by have := d.C₁_nonneg; positivity) (ε / 2) (by positivity)
    let C_A : ℝ := d.boundA * (t - s) + 1
    have hCA_pos : 0 < C_A := by have := d.boundA_nonneg; nlinarith
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_stepEvoY_katoLinearEvoY hι_inj hι_dense d hT hv_ball hv_cont hs
        (hst.trans ht) y)) (ε / (2 * C_A)) (by positivity))
    refine ⟨max N₁ (max N₂ 1), fun N hN ↦ ?_⟩
    have ⟨hN_1, hN_2, hN_pos⟩ : N₁ ≤ N ∧ N₂ ≤ N ∧ 0 < N := by omega
    have hsub : Set.Ioc s t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc hs ht
    have hV_N_cont : ContinuousOn (fun r ↦ stepEvoY (TY N) T N r s y) (Set.Icc s t) :=
      ((continuous_stepEvoY_apply (TY N) T N y).comp
        (continuous_id.prodMk continuous_const)).continuousOn
    have hfN_int : IntegrableOn
        (fun r ↦ A_Y (steklovStepFun v T N r) (stepEvoY (TY N) T N r s y))
        (Set.Ioc s t) volume :=
      integrableOn_Ioc_apply
        ((aestronglyMeasurable_A_Y_steklov hι_inj d hT hv_ball hv_cont hN_pos).mono_measure
          (Measure.restrict_mono hsub le_rfl))
        ((hV_N_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        fun r hr ↦ ((A_Y _).le_opNorm _).trans (mul_le_mul (d.A_Y_norm_le _
          (norm_S_steklovStepFun_le hι_inj d hT hv_ball hv_cont hN_pos
            (Set.Ioc_subset_Icc_self (hsub hr))))
          (norm_stepEvoY_steklov_le hι_inj d hT hv_ball hv_cont hN_pos hs hr.1.le
            (hr.2.trans ht) y) (norm_nonneg _) d.boundA_nonneg)
    have hf_int : IntegrableOn (fun r ↦ A_Y (v r) (V r s y)) (Set.Ioc s t) volume :=
      integrableOn_Ioc_apply
        ((aestronglyMeasurable_A_Y_v hι_inj d hv_ball hv_cont).mono_measure
          (Measure.restrict_mono hsub le_rfl))
        ((((continuousOn_katoLinearEvoY_apply hι_inj hι_dense d hT hv_ball hv_cont y).comp
          (continuousOn_id.prodMk continuousOn_const) (s := Set.Icc s t)
          fun r hr ↦ ⟨hs, hr.1, hr.2.trans ht⟩).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        fun r hr ↦ ((A_Y _).le_opNorm _).trans (mul_le_mul (d.A_Y_norm_le _ (hv_ball r
          (Set.Ioc_subset_Icc_self (hsub hr)))) (norm_katoLinearEvoY_apply_le hι_inj hι_dense d hT
          hv_ball hv_cont hs hr.1.le (hr.2.trans ht) y) (norm_nonneg _) d.boundA_nonneg)
    have hb1 := ((integrableOn_steklovStepFun_sub hι_inj d hv_ball hv_cont hN_pos).mono_set
      hsub).const_mul (d.C₁ * ‖ι‖ * K_Y)
    have hb2 : IntegrableOn (fun _ : ℝ ↦ d.boundA * (ε / (2 * C_A))) (Set.Ioc s t) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hb_sum : IntegrableOn (fun r ↦ d.C₁ * ‖ι‖ * K_Y * ‖steklovStepFun v T N r - v r‖ +
        d.boundA * (ε / (2 * C_A))) (Set.Ioc s t) volume := hb1.add hb2
    have hbd := norm_integral_sub_le measurableSet_Ioc hfN_int hf_int hb_sum fun r hr ↦ by
      have hr_Icc := Set.Ioc_subset_Icc_self (hsub hr)
      have hsplit : A_Y (steklovStepFun v T N r) (stepEvoY (TY N) T N r s y) - A_Y (v r) (V r s y) =
          (A_Y (steklovStepFun v T N r) - A_Y (v r)) (stepEvoY (TY N) T N r s y) +
            A_Y (v r) (stepEvoY (TY N) T N r s y - V r s y) := by
              simp only [sub_apply, map_sub]; abel
      have h1 : ‖(A_Y (steklovStepFun v T N r) - A_Y (v r)) (stepEvoY (TY N) T N r s y)‖ ≤
          d.C₁ * ‖ι‖ * K_Y * ‖steklovStepFun v T N r - v r‖ :=
        ((A_Y _ - A_Y _).le_opNorm _).trans ((mul_le_mul (norm_A_Y_steklovStepFun_sub_le
          hι_inj d hT hv_ball hv_cont hN_pos hr_Icc) (norm_stepEvoY_steklov_le hι_inj d hT hv_ball
          hv_cont hN_pos hs hr.1.le (hr.2.trans ht) y) (norm_nonneg _)
          (by have := d.C₁_nonneg; positivity)).trans_eq (by ring))
      have hV_diff : ‖stepEvoY (TY N) T N r s y - V r s y‖ ≤ ε / (2 * C_A) := by
        have h := hN₂ N hN_2 r ⟨hr.1.le, hr.2.trans ht⟩
        rw [dist_eq_norm, norm_sub_rev] at h; exact h.le
      have h2 := ((A_Y (v r)).le_opNorm _).trans (mul_le_mul (d.A_Y_norm_le _ (hv_ball r hr_Icc))
        hV_diff (norm_nonneg _) d.boundA_nonneg)
      rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
    rw [integral_add hb1 hb2, integral_const_mul, setIntegral_const,
      Real.volume_real_Ioc_of_le hst, smul_eq_mul] at hbd
    have hterm1 := hN₁ N hN_1 hs ht
    have hterm2 : (t - s) * (d.boundA * (ε / (2 * C_A))) < ε / 2 := by
      have h1 : (t - s) * d.boundA < C_A := by dsimp [C_A]; linarith
      calc (t - s) * (d.boundA * (ε / (2 * C_A)))
          = ((t - s) * d.boundA) * (ε / (2 * C_A)) := by ring
        _ < C_A * (ε / (2 * C_A)) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = ε / 2 := by field_simp [hCA_pos.ne']
    rw [dist_eq_norm]; linarith
  exact tendsto_nhds_unique hLHS hRHS_lim.neg

/-- **Right limit integral identity**: for `0 ≤ s ≤ t ≤ T` and `y : Y`,
`katoLinearEvoX ... t s (ι y) - ι y = -∫ r in Set.Ioc s t, katoLinearEvoX ... t r (A_Y (v r) y)`. -/
theorem katoLinearEvoX_sub_self_eq_integral_right
    {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
    (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (y : Y) :
    katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s (ι y) - ι y =
      -∫ r in Set.Ioc s t,
        katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t r (A_Y (v r) y) := by
  let TX := steklovStepSemigroupX hι_inj d hT hv_ball hv_cont
  let w : ℕ → ℕ → Y := fun N j ↦ if j < N then steklovStepVal v T N j else 0
  have hint_eq : ∀ N : ℕ, 0 < N → stepEvoX (TX N) T N t s (ι y) - ι y =
      -∫ r in Set.Ioc s t, stepEvoX (TX N) T N t r (A_Y (steklovStepFun v T N r) y) := by
    intro N hN
    rw [stepEvoX_sub_self_eq_integral_right ι A A_Y (w N) (TX N) hT hN hs hst ht
      (fun j _ ↦ steklovStepSemigroupX_generator hι_inj d hT hv_ball hv_cont N j)
      (fun j _ z ↦ d.A_Y_spec _ z (norm_S_steklovStepVal_branch_le' hι_inj d hT hv_ball hv_cont
        N j)) y]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      dsimp [w]; rw [stepPiece_steklovStepVal_eq v hN (Set.Ioc_subset_Ioc hs ht hr)]
  have hLHS : Tendsto (fun N : ℕ ↦
        -∫ r in Set.Ioc s t, stepEvoX (TX N) T N t r (A_Y (steklovStepFun v T N r) y))
      Filter.atTop (𝓝 (katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s (ι y) - ι y)) :=
    ((tendsto_stepEvoX_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont hs hst ht
      (ι y)).sub tendsto_const_nhds).congr' ((eventually_ge_atTop 1).mono fun N hN ↦ hint_eq N hN)
  let gN : ℕ → ℝ → X := fun N r ↦ A_Y (steklovStepFun v T N r) y
  let g : ℝ → X := fun r ↦ A_Y (v r) y
  have hsub : Set.Ioc s t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc hs ht
  have hgN : ∀ N, 0 < N → IntegrableOn (gN N) (Set.Ioc s t) volume := fun N hN ↦ by
    refine (integrableOn_const (C := d.boundA * ‖y‖) (hs := measure_Ioc_lt_top.ne)).mono'
      (((ContinuousLinearMap.apply ℝ X y).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_A_Y_steklov hι_inj d hT hv_ball hv_cont hN)).mono_measure
        (Measure.restrict_mono hsub le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact ((A_Y _).le_opNorm y).trans (mul_le_mul_of_nonneg_right (d.A_Y_norm_le _
      (norm_S_steklovStepFun_le hι_inj d hT hv_ball hv_cont hN (Set.Ioc_subset_Icc_self (hsub hr))))
      (norm_nonneg y))
  have hg : IntegrableOn g (Set.Ioc 0 T) volume := by
    refine (integrableOn_const (C := d.boundA * ‖y‖) (hs := measure_Ioc_lt_top.ne)).mono'
      ((ContinuousLinearMap.apply ℝ X y).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_A_Y_v hι_inj d hv_ball hv_cont)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact ((A_Y (v r)).le_opNorm y).trans (mul_le_mul_of_nonneg_right
      (d.A_Y_norm_le (v r) (hv_ball r (Set.Ioc_subset_Icc_self hr))) (norm_nonneg y))
  have hg_lim : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∫ r in Set.Ioc s t, ‖gN N r - g r‖ < ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_mul_integral_steklovStepFun_sub_lt hι_inj d hT hv_ball hv_cont
      (d.C₁ * ‖ι‖ * ‖y‖) (by have := d.C₁_nonneg; positivity) ε hε
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN_pos : 0 < N := by omega
    have hdv := ((integrableOn_steklovStepFun_sub hι_inj d hv_ball hv_cont hN_pos).mono_set
      hsub).const_mul (d.C₁ * ‖ι‖ * ‖y‖)
    refine (setIntegral_mono_on ((hgN N hN_pos).sub (hg.mono_set hsub)).norm hdv measurableSet_Ioc
      fun r hr ↦ ?_).trans_lt (by rw [integral_const_mul]; exact hN₀ N (by omega) hs ht)
    dsimp only [Pi.sub_apply]
    exact (show gN N r - g r = (A_Y (steklovStepFun v T N r) - A_Y (v r)) y from rfl) ▸
      (((A_Y _ - A_Y _).le_opNorm y).trans (mul_le_mul_of_nonneg_right
        (norm_A_Y_steklovStepFun_sub_le hι_inj d hT hv_ball hv_cont hN_pos
          (Set.Ioc_subset_Icc_self (hsub hr))) (norm_nonneg y))).trans_eq (by ring)
  exact tendsto_nhds_unique hLHS (tendsto_integral_stepEvoX_apply_of_tendsto_L1
    hι_inj hι_dense d hT hv_ball hv_cont hs hst ht hgN hg hg_lim).neg

/-- **Two-curve difference integral identity**: for two curves `v₁, v₂` in the closed `S`-ball of
radius `R_S` with `ι ∘ v₁` and `ι ∘ v₂` continuous on `[0, T]`, `0 ≤ s ≤ t ≤ T`, and `y : Y`,
`katoLinearEvoX ... v₁ t s (ι y) - katoLinearEvoX ... v₂ t s (ι y) = ∫ r in Set.Ioc s t,
katoLinearEvoX ... v₁ t r ((A_Y (v₂ r) - A_Y (v₁ r)) (katoLinearEvoY ... v₂ r s y))`. -/
theorem katoLinearEvoX_sub_katoLinearEvoX_apply_eq_integral
    {v₁ v₂ : ℝ → Y}
    (hv₁_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v₁ t)‖ ≤ R_S)
    (hv₁_cont : ContinuousOn (ι ∘ v₁) (Set.Icc 0 T))
    (hv₂_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v₂ t)‖ ≤ R_S)
    (hv₂_cont : ContinuousOn (ι ∘ v₂) (Set.Icc 0 T))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (y : Y) :
    (katoLinearEvoX hι_inj hι_dense d hT hv₁_ball hv₁_cont t s (ι y)) -
        katoLinearEvoX hι_inj hι_dense d hT hv₂_ball hv₂_cont t s (ι y) =
      ∫ r in Set.Ioc s t,
        katoLinearEvoX hι_inj hι_dense d hT hv₁_ball hv₁_cont t r
          ((A_Y (v₂ r) - A_Y (v₁ r))
            (katoLinearEvoY hι_inj hι_dense d hT hv₂_ball hv₂_cont r s y)) := by
  let TX₁ := steklovStepSemigroupX hι_inj d hT hv₁_ball hv₁_cont
  let TX₂ := steklovStepSemigroupX hι_inj d hT hv₂_ball hv₂_cont
  let TY₂ := steklovStepSemigroupY hι_inj d hT hv₂_ball hv₂_cont
  let U₁ := katoLinearEvoX hι_inj hι_dense d hT hv₁_ball hv₁_cont
  let V₂ := katoLinearEvoY hι_inj hι_dense d hT hv₂_ball hv₂_cont
  let w₁ : ℕ → ℕ → Y := fun N j ↦ if j < N then steklovStepVal v₁ T N j else 0
  let w₂ : ℕ → ℕ → Y := fun N j ↦ if j < N then steklovStepVal v₂ T N j else 0
  let K_Y : ℝ := ‖(S.symm : X →L[ℝ] Y)‖ * Real.exp ((d.ω + d.boundB) * T) * ‖S y‖
  have hKY_nn : 0 ≤ K_Y := by have := d.ω_nonneg; have := d.boundB_nonneg; positivity
  let gN : ℕ → ℝ → X := fun N r ↦ (A_Y (steklovStepFun v₂ T N r) - A_Y (steklovStepFun v₁ T N r))
    (stepEvoY (TY₂ N) T N r s y)
  have hint_eq : ∀ N : ℕ, 0 < N → stepEvoX (TX₁ N) T N t s (ι y) - stepEvoX (TX₂ N) T N t s (ι y) =
      ∫ r in Set.Ioc s t, stepEvoX (TX₁ N) T N t r (gN N r) := fun N hN ↦ by
    rw [stepEvoX_sub_stepEvoX_apply_eq_integral ι A A_Y (w₁ N) (w₂ N)
      (TX₁ N) (TX₂ N) (TY₂ N) hT hN hN hs hst ht
      (fun j _ ↦ steklovStepSemigroupX_generator hι_inj d hT hv₁_ball hv₁_cont N j)
      (fun j _ z ↦ d.A_Y_spec _ z (norm_S_steklovStepVal_branch_le' hι_inj d hT hv₁_ball hv₁_cont
        N j))
      (fun j _ ↦ steklovStepSemigroupX_generator hι_inj d hT hv₂_ball hv₂_cont N j)
      (fun j _ z ↦ d.A_Y_spec _ z (norm_S_steklovStepVal_branch_le' hι_inj d hT hv₂_ball hv₂_cont
        N j))
      (fun j _ τ z ↦ map_steklovStepSemigroupY_apply hι_inj d hT hv₂_ball hv₂_cont N j τ z) y]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      dsimp [gN, w₁, w₂]
      rw [stepPiece_steklovStepVal_eq v₁ hN (Set.Ioc_subset_Ioc hs ht hr),
        stepPiece_steklovStepVal_eq v₂ hN (Set.Ioc_subset_Ioc hs ht hr)]
  have hLHS : Tendsto (fun N : ℕ ↦ ∫ r in Set.Ioc s t, stepEvoX (TX₁ N) T N t r (gN N r))
      Filter.atTop (𝓝 (U₁ t s (ι y) - katoLinearEvoX hι_inj hι_dense d hT hv₂_ball hv₂_cont t s
        (ι y))) :=
    ((tendsto_stepEvoX_katoLinearEvoX_apply hι_inj hι_dense d hT hv₁_ball hv₁_cont hs hst ht
      (ι y)).sub (tendsto_stepEvoX_katoLinearEvoX_apply hι_inj hι_dense d hT hv₂_ball hv₂_cont hs
      hst ht (ι y))).congr' ((eventually_ge_atTop 1).mono fun N hN ↦ hint_eq N hN)
  let V₂_ref : ℝ → Y := (Set.Icc s T).indicator (fun r ↦ V₂ r s y)
  have hV₂_cont : ContinuousOn (fun r ↦ V₂ r s y) (Set.Icc s T) :=
    (continuousOn_katoLinearEvoY_apply hι_inj hι_dense d hT hv₂_ball hv₂_cont y).comp
      (continuousOn_id.prodMk continuousOn_const) (fun r hr ↦ ⟨hs, hr.1, hr.2⟩)
  let g : ℝ → X := fun r ↦ (A_Y (v₂ r) - A_Y (v₁ r)) (V₂_ref r)
  have hsub : Set.Ioc s t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc hs ht
  have hgN : ∀ N, 0 < N → IntegrableOn (gN N) (Set.Ioc s t) volume := fun N hN ↦
    integrableOn_Ioc_apply
      (((aestronglyMeasurable_A_Y_steklov hι_inj d hT hv₂_ball hv₂_cont hN).sub
        (aestronglyMeasurable_A_Y_steklov hι_inj d hT hv₁_ball hv₁_cont hN)).mono_measure
        (Measure.restrict_mono hsub le_rfl))
      (((((continuous_stepEvoY_apply (TY₂ N) T N y).comp
        (continuous_id.prodMk continuous_const)).continuousOn).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      fun r hr ↦
        have hr_Icc := Set.Ioc_subset_Icc_self (hsub hr)
        ((A_Y _ - A_Y _).le_opNorm _).trans (mul_le_mul (norm_A_Y_sub_le_two_boundA d
          (norm_S_steklovStepFun_le hι_inj d hT hv₁_ball hv₁_cont hN hr_Icc)
          (norm_S_steklovStepFun_le hι_inj d hT hv₂_ball hv₂_cont hN hr_Icc))
          (norm_stepEvoY_steklov_le hι_inj d hT hv₂_ball hv₂_cont hN hs hr.1.le (hr.2.trans ht) y)
          (norm_nonneg _) (by have := d.boundA_nonneg; positivity))
  have hg : IntegrableOn g (Set.Ioc 0 T) volume :=
    integrableOn_Ioc_apply
      ((aestronglyMeasurable_A_Y_v hι_inj d hv₂_ball hv₂_cont).sub
        (aestronglyMeasurable_A_Y_v hι_inj d hv₁_ball hv₁_cont))
      (((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hV₂_cont.aestronglyMeasurable measurableSet_Icc)).mono_measure Measure.restrict_le_self)
      fun r hr ↦ by
        have hV : ‖V₂_ref r‖ ≤ K_Y := by
          dsimp [V₂_ref]; by_cases hmem : r ∈ Set.Icc s T
          · rw [Set.indicator_of_mem hmem]
            exact norm_katoLinearEvoY_apply_le hι_inj hι_dense d hT hv₂_ball hv₂_cont hs hmem.1
              hmem.2 y
          · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hKY_nn
        exact ((A_Y _ - A_Y _).le_opNorm _).trans (mul_le_mul (norm_A_Y_sub_le_two_boundA d
          (hv₁_ball r (Set.Ioc_subset_Icc_self hr)) (hv₂_ball r (Set.Ioc_subset_Icc_self hr)))
          hV (norm_nonneg _) (by have := d.boundA_nonneg; positivity))
  have hg_lim : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∫ r in Set.Ioc s t, ‖gN N r - g r‖ < ε := by
    intro ε hε
    let C_unif : ℝ := 2 * d.boundA * (t - s) + 1
    have hC_pos : 0 < C_unif := by have := d.boundA_nonneg; nlinarith
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_stepEvoY_katoLinearEvoY hι_inj hι_dense d hT hv₂_ball hv₂_cont hs
        (hst.trans ht) y)) (ε / (3 * C_unif)) (by positivity))
    obtain ⟨N₂, hN₂⟩ := exists_nat_mul_integral_steklovStepFun_sub_lt hι_inj d hT hv₁_ball hv₁_cont
      (d.C₁ * ‖ι‖ * K_Y) (by have := d.C₁_nonneg; positivity) (ε / 3) (by positivity)
    obtain ⟨N₃, hN₃⟩ := exists_nat_mul_integral_steklovStepFun_sub_lt hι_inj d hT hv₂_ball hv₂_cont
      (d.C₁ * ‖ι‖ * K_Y) (by have := d.C₁_nonneg; positivity) (ε / 3) (by positivity)
    refine ⟨max N₁ (max N₂ (max N₃ 1)), fun N hN ↦ ?_⟩
    have ⟨hN_1, hN_2, hN_3, hN_pos⟩ : N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N ∧ 0 < N := by omega
    have hb1 : IntegrableOn (fun _ : ℝ ↦ 2 * d.boundA * (ε / (3 * C_unif)))
        (Set.Ioc s t) volume := integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hb2 := ((integrableOn_steklovStepFun_sub hι_inj d hv₂_ball hv₂_cont hN_pos).mono_set
      hsub).const_mul (d.C₁ * ‖ι‖ * K_Y)
    have hb3 := ((integrableOn_steklovStepFun_sub hι_inj d hv₁_ball hv₁_cont hN_pos).mono_set
      hsub).const_mul (d.C₁ * ‖ι‖ * K_Y)
    have hb12 : IntegrableOn (fun r ↦ 2 * d.boundA * (ε / (3 * C_unif)) +
        d.C₁ * ‖ι‖ * K_Y * ‖steklovStepFun v₂ T N r - v₂ r‖) (Set.Ioc s t) volume := hb1.add hb2
    have hsum : IntegrableOn (fun r ↦ 2 * d.boundA * (ε / (3 * C_unif)) +
        d.C₁ * ‖ι‖ * K_Y * ‖steklovStepFun v₂ T N r - v₂ r‖ +
        d.C₁ * ‖ι‖ * K_Y * ‖steklovStepFun v₁ T N r - v₁ r‖) (Set.Ioc s t) volume :=
      hb12.add hb3
    have hmono := setIntegral_mono_on ((hgN N hN_pos).sub (hg.mono_set hsub)).norm hsum
      measurableSet_Ioc fun r hr ↦ by
        have hr_Icc := Set.Ioc_subset_Icc_self (hsub hr)
        have hr_sT : r ∈ Set.Icc s T := ⟨hr.1.le, hr.2.trans ht⟩
        have hsplit : gN N r - g r =
            (A_Y (steklovStepFun v₂ T N r) - A_Y (steklovStepFun v₁ T N r))
              (stepEvoY (TY₂ N) T N r s y - V₂ r s y) +
            ((A_Y (steklovStepFun v₂ T N r) - A_Y (v₂ r)) (V₂ r s y) -
              (A_Y (steklovStepFun v₁ T N r) - A_Y (v₁ r)) (V₂ r s y)) := by
          dsimp [gN, g, V₂_ref]; rw [Set.indicator_of_mem hr_sT]; simp only [sub_apply,
            map_sub]; abel
        have hV_diff : ‖stepEvoY (TY₂ N) T N r s y - V₂ r s y‖ ≤ ε / (3 * C_unif) := by
          have h := hN₁ N hN_1 r hr_sT; rw [dist_eq_norm, norm_sub_rev] at h; exact h.le
        have h1 := ((A_Y _ - A_Y _).le_opNorm _).trans (mul_le_mul (norm_A_Y_sub_le_two_boundA d
          (norm_S_steklovStepFun_le hι_inj d hT hv₁_ball hv₁_cont hN_pos hr_Icc)
          (norm_S_steklovStepFun_le hι_inj d hT hv₂_ball hv₂_cont hN_pos hr_Icc))
          hV_diff (norm_nonneg _) (by have := d.boundA_nonneg; positivity))
        have hV := norm_katoLinearEvoY_apply_le hι_inj hι_dense d hT hv₂_ball hv₂_cont hs hr.1.le
          (hr.2.trans ht) y
        have h2 : ‖(A_Y (steklovStepFun v₂ T N r) - A_Y (v₂ r)) (V₂ r s y)‖ ≤
            d.C₁ * ‖ι‖ * K_Y * ‖steklovStepFun v₂ T N r - v₂ r‖ :=
          ((A_Y _ - A_Y _).le_opNorm _).trans ((mul_le_mul (norm_A_Y_steklovStepFun_sub_le
            hι_inj d hT hv₂_ball hv₂_cont hN_pos hr_Icc) hV (norm_nonneg _)
            (by have := d.C₁_nonneg; positivity)).trans_eq (by ring))
        have h3 : ‖(A_Y (steklovStepFun v₁ T N r) - A_Y (v₁ r)) (V₂ r s y)‖ ≤
            d.C₁ * ‖ι‖ * K_Y * ‖steklovStepFun v₁ T N r - v₁ r‖ :=
          ((A_Y _ - A_Y _).le_opNorm _).trans ((mul_le_mul (norm_A_Y_steklovStepFun_sub_le
            hι_inj d hT hv₁_ball hv₁_cont hN_pos hr_Icc) hV (norm_nonneg _)
            (by have := d.C₁_nonneg; positivity)).trans_eq (by ring))
        dsimp only [Pi.sub_apply]
        rw [hsplit]
        exact ((norm_add_le _ _).trans (add_le_add h1
          ((norm_sub_le _ _).trans (add_le_add h2 h3)))).trans_eq (add_assoc _ _ _).symm
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_add hb12 hb3, integral_add hb1 hb2, setIntegral_const,
      Real.volume_real_Ioc_of_le hst, smul_eq_mul, integral_const_mul, integral_const_mul] at hmono
    have ht1 : (t - s) * (2 * d.boundA * (ε / (3 * C_unif))) < ε / 3 := by
      have h_lt : (t - s) * (2 * d.boundA) < C_unif := by dsimp [C_unif]; linarith
      calc (t - s) * (2 * d.boundA * (ε / (3 * C_unif)))
          = ((t - s) * (2 * d.boundA)) * (ε / (3 * C_unif)) := by ring
        _ < C_unif * (ε / (3 * C_unif)) := mul_lt_mul_of_pos_right h_lt (by positivity)
        _ = ε / 3 := by field_simp [hC_pos.ne']
    have ht2 := hN₃ N hN_3 hs ht; have ht3 := hN₂ N hN_2 hs ht
    linarith
  have hRHS := tendsto_integral_stepEvoX_apply_of_tendsto_L1 hι_inj hι_dense d hT hv₁_ball hv₁_cont
    hs hst ht hgN hg hg_lim
  rw [show ∫ r in Set.Ioc s t, U₁ t r (g r) = ∫ r in Set.Ioc s t,
      U₁ t r ((A_Y (v₂ r) - A_Y (v₁ r)) (V₂ r s y)) from
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      dsimp [g, V₂_ref]
      rw [Set.indicator_of_mem (⟨hr.1.le, hr.2.trans ht⟩ : r ∈ Set.Icc s T)]] at hRHS
  exact tendsto_nhds_unique hLHS hRHS

end LimitIntegrals

end PaperLib.QuasilinearEvolution

end
