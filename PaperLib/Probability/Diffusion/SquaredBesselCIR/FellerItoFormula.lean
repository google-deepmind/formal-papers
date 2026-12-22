module

public import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerItoProcess
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeAverage

/-!
# Set-Integral Itô Formulas for $L^2$ Itô Processes

This module develops both spatial $C^2$ and space-time set-integral Itô formulas for continuous
$L^2$ Itô processes on `TauCeti` and
`PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerItoProcess` under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.setIntegral_ito_space` and `ProbabilityTheory.integral_ito_space`:
  spatial $C^2$ Itô formula over any $\mathcal{F}_s$-measurable event $A$ (and over $\Omega$).
* `ProbabilityTheory.setIntegral_ito_spaceTime` and `ProbabilityTheory.integral_ito_spaceTime`:
  space-time Itô formula on $[s, t] \times \mathbb{R}$ over $A \in \mathcal{F}_s$ (and $\Omega$).

## References

* Miguel González, Pedro Martín-Chávez, Inés del Puerto, *Diffusion approximation of controlled
  branching processes using limit theorems for random step processes*, arXiv:2112.09887 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Unified space-time Itô formula engine -/

section ItoFormulaEngine

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma map_timeMeasure (t : ℝ≥0) :
    (timeMeasure t).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t := by ext r; simp
  rw [timeMeasure_def, ← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable
    measurableSet_Ioc, NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
    NNReal.range_coe, Measure.restrict_restrict_of_subset
      fun _ (hx : _ ∈ Ioc (0 : ℝ) (t : ℝ)) ↦ hx.1.le]

private lemma map_timeMeasure_restrict_Ioc_le {T a b : ℝ≥0} (hbT : b ≤ T) :
    ((timeMeasure T).restrict (Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (a : ℝ) (b : ℝ)) := by
  have hsub : Set.Ioc a b ⊆ Set.Ioc 0 b := fun _ hx ↦ ⟨lt_of_le_of_lt bot_le hx.1, hx.2⟩
  have h1 : (timeMeasure T).restrict (Ioc a b) = (timeMeasure b).restrict (Ioc a b) := by
    rw [← timeMeasure_restrict_of_le hbT, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by ext r; simp
  rw [h1, ← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_timeMeasure, Measure.restrict_restrict_of_subset]
  exact fun _ hx ↦ ⟨lt_of_le_of_lt a.coe_nonneg hx.1, hx.2⟩

private lemma integral_timeMeasure_restrict_Ioc {g : ℝ≥0 → ℝ} {T a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) :
    ∫ r, g r ∂((timeMeasure T).restrict (Ioc a b)) = ∫ r in (a : ℝ)..(b : ℝ), g r.toNNReal := by
  have him := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := (timeMeasure T).restrict (Ioc a b)) (g := fun r : ℝ ↦ g r.toNNReal)
  rw [map_timeMeasure_restrict_Ioc_le hbT] at him
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab), him]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp)

private lemma timeMeasure_restrict_Ico_eq_Ioc {T u v : ℝ≥0} :
    (timeMeasure T).restrict (Ico u v) = (timeMeasure T).restrict (Ioc u v) := by
  have hsing : ∀ x : ℝ≥0, timeMeasure T {x} = 0 := fun x ↦ by
    rw [timeMeasure_apply T (measurableSet_singleton x)]
    refine le_antisymm ((measure_mono (t := {(x : ℝ)}) ?_).trans (by simp)) bot_le
    rintro _ ⟨y, hy, rfl⟩
    exact Set.mem_singleton_iff.mpr (congrArg NNReal.toReal (Set.mem_singleton_iff.mp hy.1))
  refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine measure_mono_null (fun _ hx ↦ le_antisymm
      (not_lt.mp fun h ↦ hx.2 ⟨h, hx.1.2.le⟩) hx.1.1) (hsing u)
  · refine measure_mono_null (fun _ hx ↦ le_antisymm hx.1.2
      (not_lt.mp fun h ↦ hx.2 ⟨hx.1.1.le, h⟩)) (hsing v)

private lemma bi_memLp_tm {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) :=
  hH.memLp_timeMeasure T

private lemma ae_ii_of_tm {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hN : ∀ N : ℕ, ∀ᵐ ω ∂P, Integrable (fun r : ℝ≥0 ↦ H r ω) (timeMeasure N)) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
      IntervalIntegrable (fun u : ℝ ↦ H u.toNNReal ω) volume (s : ℝ) (t : ℝ) := by
  filter_upwards [ae_all_iff.mpr hN] with ω hω s t hst
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hst)).mpr ?_
  obtain ⟨N, hN⟩ := exists_nat_ge t
  rw [IntegrableOn, ← map_timeMeasure_restrict_Ioc_le hN,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
  simpa [Function.comp_def] using (hω N).restrict

private lemma bi_ae_ii {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
      IntervalIntegrable (fun u : ℝ ↦ H u.toNNReal ω) volume (s : ℝ) (t : ℝ) :=
  ae_ii_of_tm (H := H) fun N ↦ ((bi_memLp_tm hH N).integrable one_le_two).prod_left_ae

private lemma bi_ae_sq_ii {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
      IntervalIntegrable (fun u : ℝ ↦ H u.toNNReal ω ^ 2) volume (s : ℝ) (t : ℝ) :=
  ae_ii_of_tm (H := fun r ω ↦ H r ω ^ 2) fun N ↦ (bi_memLp_tm hH N).integrable_sq.prod_left_ae

private lemma bi_sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H₁ H₂ : ℝ≥0 → Ω → ℝ}
    (hH₁ : BrownianIntegrable ℱ P H₁) (hH₂ : BrownianIntegrable ℱ P H₂) :
    BrownianIntegrable ℱ P (fun t ω ↦ H₁ t ω - H₂ t ω) :=
  ⟨hH₁.isStronglyPredictable.sub hH₂.isStronglyPredictable, fun T ↦ by
    change MemLp (Function.uncurry H₁ - Function.uncurry H₂) 2 _
    exact (hH₁.memLp T).sub (hH₂.memLp T)⟩

private structure ItoCoreSpec (s t : ℝ≥0) (F Ft Fx Fxx : ℝ → ℝ → ℝ) where
  hF_cont : ContinuousOn (Function.uncurry F) (Icc (s : ℝ) t ×ˢ Set.univ)
  hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc (s : ℝ) t ×ˢ Set.univ)
  hFx_cont : ContinuousOn (Function.uncurry Fx) (Icc (s : ℝ) t ×ˢ Set.univ)
  hFxx_cont : ContinuousOn (Function.uncurry Fxx) (Icc (s : ℝ) t ×ˢ Set.univ)
  (M₀ M_t M₁ M₂ C_t C_rem : ℝ)
  (hM₀_nn : 0 ≤ M₀) (hMt_nn : 0 ≤ M_t) (hM₁_nn : 0 ≤ M₁)
  (hM₂_nn : 0 ≤ M₂) (hCt_nn : 0 ≤ C_t) (hCrem_nn : 0 ≤ C_rem)
  hF_lip : ∀ r ∈ Icc (s : ℝ) t, ∀ x y, |F r y - F r x| ≤ M₁ * |y - x|
  hF_zero : ∀ r ∈ Icc (s : ℝ) t, |F r 0| ≤ M₀
  hFt_bdd : ∀ r ∈ Icc (s : ℝ) t, ∀ x, |Ft r x| ≤ M_t
  hFx_bdd : ∀ r ∈ Icc (s : ℝ) t, ∀ x, |Fx r x| ≤ M₁
  hFxx_bdd : ∀ r ∈ Icc (s : ℝ) t, ∀ x, |Fxx r x| ≤ M₂
  hTaylor_t : ∀ r₁ ∈ Icc (s : ℝ) t, ∀ r₂ ∈ Icc (s : ℝ) t, r₁ ≤ r₂ → ∀ x,
    |F r₂ x - F r₁ x - Ft r₁ x * (r₂ - r₁)| ≤ C_t * (r₂ - r₁) ^ 2
  hTaylor_x_glob : ∀ r ∈ Icc (s : ℝ) t, ∀ x y,
    |F r y - F r x - Fx r x * (y - x) - (1 / 2 : ℝ) * Fxx r x * (y - x) ^ 2| ≤ C_rem * (y - x) ^ 2
  hTaylor_x_loc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc (s : ℝ) t, ∀ x y, |y - x| < δ →
    |F r y - F r x - Fx r x * (y - x) - (1 / 2 : ℝ) * Fxx r x * (y - x) ^ 2| ≤ ε * (y - x) ^ 2

private lemma ae_fst_mem {P : Measure Ω} {t : ℝ≥0} {S : Set ℝ≥0}
    (hS : MeasurableSet S) {A : Set Ω} :
    ∀ᵐ p : ℝ≥0 × Ω ∂(((timeMeasure t).restrict S).prod (P.restrict A)), p.1 ∈ S :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS)

private lemma ae_snd_of_ae {P : Measure Ω} {t : ℝ≥0} {S : Set ℝ≥0}
    {A : Set Ω} {q : Ω → Prop} (hq : ∀ᵐ ω ∂P, q ω) :
    ∀ᵐ p : ℝ≥0 × Ω ∂(((timeMeasure t).restrict S).prod (P.restrict A)), q p.2 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae hq)

private lemma continuous_slice {s t : ℝ≥0} {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Icc (s : ℝ) t ×ˢ Set.univ))
    {r : ℝ} (hr : r ∈ Icc (s : ℝ) t) : Continuous (fun x ↦ H r x) :=
  hH.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hr, trivial⟩

private lemma continuous_clamp {s t : ℝ≥0} (hst : s ≤ t) {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Icc (s : ℝ) t ×ˢ Set.univ)) :
    Continuous (fun p : ℝ × ℝ ↦ H (max (s : ℝ) (min (t : ℝ) p.1)) p.2) :=
  hH.comp_continuous ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
    continuous_snd) fun _ ↦ ⟨⟨le_max_left _ _, max_le (NNReal.coe_le_coe.mpr hst)
      (min_le_left _ _)⟩, trivial⟩

private lemma sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hf2 : IntervalIntegrable (fun z ↦ f z ^ 2) volume a b) :
    (∫ z in a..b, f z) ^ 2 ≤ (b - a) * ∫ z in a..b, f z ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  set c : ℝ := (∫ z in a..b, f z) / (b - a)
  have hnn : 0 ≤ ∫ z in a..b, (f z - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rw [show (fun z ↦ (f z - c) ^ 2) = fun z ↦ (f z ^ 2 - 2 * c * f z) + c ^ 2 by ext z; ring,
    intervalIntegral.integral_add (hf2.sub (hf.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hf2 (hf.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] at hnn
  have hc : c * (b - a) = ∫ z in a..b, f z := div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
  nlinarith [sq_nonneg (∫ z in a..b, f z)]

private lemma integral_set_mul_sq_sub {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) {a b : ℝ≥0} (hab : a ≤ b) {A : Set Ω}
    (hA : MeasurableSet[ℱ a] A) {φ : Ω → ℝ} (hφ : StronglyMeasurable[ℱ a] φ) :
    ∫ ω in A, φ ω * (W b ω - W a ω) ^ 2 ∂P = (∫ ω in A, φ ω ∂P) * ((b : ℝ) - a) := by
  rw [← integral_indicator (ℱ.le a A hA), ← integral_indicator (ℱ.le a A hA),
    show A.indicator (fun ω ↦ φ ω * (W b ω - W a ω) ^ 2) =
      fun ω ↦ A.indicator φ ω * (W b ω - W a ω) ^ 2 from
      funext fun _ ↦ Set.indicator_mul_left A φ _]
  have hind : IndepFun (A.indicator φ) (fun ω ↦ (W b ω - W a ω) ^ 2) P :=
    (hW.indepFun_sub hab (hφ.indicator hA).measurable).comp
      measurable_id (measurable_id.pow_const 2)
  simpa only [hW.toIsPreBrownianReal.integral_sq_sub_of_le hab] using
    hind.integral_fun_mul_eq_mul_integral ((hφ.indicator hA).mono (ℱ.le a)).aestronglyMeasurable
      ((hW.adapted.measurable.sub hW.adapted.measurable).pow_const 2).aestronglyMeasurable

private lemma aesm_comp_clamped {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {s t : ℝ≥0} (hst : s ≤ t) {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Icc (s : ℝ) t ×ˢ Set.univ))
    {Y : ℝ≥0 → Ω → ℝ} (hY_adp : StronglyAdapted ℱ Y)
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ Y r ω))
    {S : Set ℝ≥0} (hSm : MeasurableSet S) (hS : S ⊆ Icc s t) {A : Set Ω} :
    AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ H (p.1 : ℝ) (Y p.1 p.2))
      (((timeMeasure t).restrict S).prod (P.restrict A)) := by
  obtain ⟨Y', hY'_loc, hY'_ind⟩ :=
    hY_adp.exists_locallyBrownianIntegrable_indist_of_ae_continuous hY_cont
  refine ((continuous_clamp hst hH).measurable.comp ((NNReal.continuous_coe.measurable.comp
    measurable_fst).prodMk (hY'_loc.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable)
    |>.stronglyMeasurable.aestronglyMeasurable).congr ?_
  filter_upwards [ae_fst_mem hSm, ae_snd_of_ae hY'_ind] with p hp1 hp2
  have h1 := hS hp1
  dsimp only [Function.comp_apply, Function.uncurry]
  rw [min_eq_right (NNReal.coe_le_coe.mpr h1.2), max_eq_right (NNReal.coe_le_coe.mpr h1.1), hp2 p.1]

private lemma integrable_of_lip_memLp {P : Measure Ω} [IsFiniteMeasure P] {f : ℝ → ℝ}
    {M₀ M₁ : ℝ} (hf_cont : Continuous f) (h0 : |f 0| ≤ M₀)
    (hlip : ∀ x y, |f y - f x| ≤ M₁ * |y - x|) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    Integrable (fun ω ↦ f (Z ω)) P := by
  refine ((integrable_const M₀).add ((hZ.integrable one_le_two).norm.const_mul M₁)).mono'
    (hf_cont.comp_aestronglyMeasurable hZ.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  have h1 : |f (Z ω)| ≤ |f 0| + |f (Z ω) - f 0| := by
    simpa [sub_add_cancel] using abs_add_le (f 0) (f (Z ω) - f 0)
  have h2 := hlip 0 (Z ω); rw [sub_zero] at h2
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; linarith

private lemma prod_restrict_biUnion_eq {P : Measure Ω} [IsFiniteMeasure P] {t : ℝ≥0}
    {A : Set Ω} {n : ℕ} {S : Set ℝ≥0} {T : ℕ → Set ℝ≥0}
    (hU : S = ⋃ j ∈ Finset.range n, T j) (hTm : ∀ j, MeasurableSet (T j))
    (hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) T) :
    ((timeMeasure t).restrict S).prod (P.restrict A) = Measure.sum fun j : {j // j ∈ Finset.range n}
      ↦ ((timeMeasure t).restrict (T j.val)).prod (P.restrict A) := by
  rw [hU, Measure.restrict_biUnion_finset hdisj hTm]; exact Measure.prod_sum_left _ _

private lemma integrable_Ft_Fx_Fxx {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} {F Ft Fx Fxx : ℝ → ℝ → ℝ}
    (spec : ItoCoreSpec s t F Ft Fx Fxx) {Y μ H : ℝ≥0 → Ω → ℝ}
    (hY_adp : StronglyAdapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ Y r ω))
    (hμ : BrownianIntegrable ℱ P μ) (hH : BrownianIntegrable ℱ P H) :
    let μ_st := ((timeMeasure t).restrict (Ioc s t)).prod (P.restrict A)
    Integrable (fun p : ℝ≥0 × Ω ↦ Ft (p.1 : ℝ) (Y p.1 p.2) +
      Fx (p.1 : ℝ) (Y p.1 p.2) * μ p.1 p.2) μ_st ∧
    Integrable (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y p.1 p.2) * H p.1 p.2 ^ 2)
      μ_st := by
  intro μ_st
  have hIoc : Ioc s t ⊆ Icc s t := fun _ h ↦ ⟨h.1.le, h.2⟩
  have hμ_i : Integrable (Function.uncurry μ) μ_st :=
    ((bi_memLp_tm hμ t).integrable one_le_two).mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hH2_i : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2) μ_st :=
    ((bi_memLp_tm hH t).integrable_sq).mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hae : ∀ᵐ p : ℝ≥0 × Ω ∂μ_st, p.1 ∈ Ioc s t := ae_fst_mem measurableSet_Ioc
  refine ⟨((integrable_const spec.M_t).add (hμ_i.abs.const_mul spec.M₁)).mono'
      ((aesm_comp_clamped hst spec.hFt_cont hY_adp hY_cont measurableSet_Ioc hIoc).add
        ((aesm_comp_clamped hst spec.hFx_cont hY_adp hY_cont measurableSet_Ioc hIoc).mul
          hμ_i.aestronglyMeasurable))
      (hae.mono fun p hp ↦ ?_),
    (hH2_i.const_mul ((1 / 2 : ℝ) * spec.M₂)).mono'
      (((aesm_comp_clamped hst spec.hFxx_cont hY_adp hY_cont measurableSet_Ioc hIoc).const_mul
        _).mul hH2_i.aestronglyMeasurable)
      (hae.mono fun p hp ↦ ?_)⟩
  · have hpm : (p.1 : ℝ) ∈ Icc (s : ℝ) t :=
    ⟨NNReal.coe_le_coe.mpr hp.1.le, NNReal.coe_le_coe.mpr hp.2⟩
    rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add (spec.hFt_bdd _ hpm _)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (spec.hFx_bdd _ hpm _) (abs_nonneg _)))
  · have hpm : (p.1 : ℝ) ∈ Icc (s : ℝ) t :=
    ⟨NNReal.coe_le_coe.mpr hp.1.le, NNReal.coe_le_coe.mpr hp.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg (H p.1 p.2))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (spec.hFxx_bdd _ hpm _) (by norm_num)) (sq_nonneg _)

private lemma integral_sq_eq_eLpNorm_toReal_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : ∫ x, f x ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p :=
    (2 : ℝ≥0)) (by norm_num) hf.aestronglyMeasurable
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at hpow
  have h1 := ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
  have h2 : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = eLpNorm f 2 μ ^ 2 := by
    rw [hpow]; refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]; simp
  rw [← ENNReal.toReal_pow, ← h2, ← h1, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma setIntegral_ito_const_step {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    {μ Y : ℝ≥0 → Ω → ℝ} (hμ : BrownianIntegrable ℱ P μ)
    (hY_adp : StronglyAdapted ℱ Y) (hY_mem : ∀ r, MemLp (Y r) 2 P)
    {s u a b v t : ℝ≥0} (hsu : s ≤ u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v) (hvt : v ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {ξ : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hξ_sm : StronglyMeasurable[ℱ u] ξ)
    (hξ_bdd : ∀ ω, |ξ ω| ≤ C)
    (hY_step : ∀ᵐ ω ∂P,
      Y b ω = Y a ω + (∫ z in (a : ℝ)..(b : ℝ), μ z.toNNReal ω) + ξ ω * (W b ω - W a ω))
    {F Ft Fx Fxx : ℝ → ℝ → ℝ} (spec : ItoCoreSpec s t F Ft Fx Fxx)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hloc : ∀ r ∈ Icc (s : ℝ) t, ∀ x y, |y - x| < δ →
      |F r y - F r x - Fx r x * (y - x) - (1 / 2 : ℝ) * Fxx r x * (y - x) ^ 2| ≤ ε * (y - x) ^ 2) :
    |((∫ ω in A, F (b : ℝ) (Y b ω) ∂P) - (∫ ω in A, F (a : ℝ) (Y a ω) ∂P)) -
      ((∫ ω in A, Ft (a : ℝ) (Y a ω) ∂P) * ((b : ℝ) - a) +
       (∫ ω in A, (1 / 2 : ℝ) * Fxx (b : ℝ) (Y a ω) * ξ ω ^ 2 ∂P) * ((b : ℝ) - a) +
       ∫ ω in A, Fx (b : ℝ) (Y a ω + ξ ω * (W b ω - W a ω)) *
         (∫ z in (a : ℝ)..(b : ℝ), μ z.toNNReal ω) ∂P)| ≤
      spec.C_t * ((b : ℝ) - a) ^ 2 + ε * C ^ 2 * ((b : ℝ) - a) +
      (spec.C_rem / δ ^ 2) * (3 * C ^ 4 * ((b : ℝ) - a) ^ 2) +
      (spec.C_rem + spec.M₂ / 2) * ((b : ℝ) - a) *
        ∫ ω, (∫ z in (a : ℝ)..(b : ℝ), μ z.toNNReal ω ^ 2) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ha_mem : (a : ℝ) ∈ Icc (s : ℝ) t :=
    ⟨NNReal.coe_le_coe.mpr (hsu.trans hua), NNReal.coe_le_coe.mpr ((hab.trans hbv).trans hvt)⟩
  have hb_mem : (b : ℝ) ∈ Icc (s : ℝ) t :=
    ⟨NNReal.coe_le_coe.mpr ((hsu.trans hua).trans hab), NNReal.coe_le_coe.mpr (hbv.trans hvt)⟩
  have hAa : MeasurableSet[ℱ a] A := ℱ.mono (hsu.trans hua) A hA
  have hξ_a : StronglyMeasurable[ℱ a] ξ := hξ_sm.mono (ℱ.mono hua)
  set Δu : ℝ := (b : ℝ) - a
  set ΔG : Ω → ℝ := fun ω ↦ ξ ω * (W b ω - W a ω)
  set ΔD : Ω → ℝ := fun ω ↦ ∫ z in (a : ℝ)..(b : ℝ), μ z.toNNReal ω
  set Z : Ω → ℝ := fun ω ↦ Y a ω + ΔG ω
  have hΔG_mem : MemLp ΔG 2 P := hW.memLp_mul_sub hab hξ_a (MemLp.of_bound
    (hξ_a.mono (ℱ.le a)).aestronglyMeasurable C
    (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hξ_bdd ω))
  have hΔD_int : Integrable ΔD P := by
    simpa only [ΔD, Function.uncurry, integral_timeMeasure_restrict_Ioc hab le_rfl] using
      (((bi_memLp_tm hμ b).integrable one_le_two).mono_measure
        (Measure.prod_mono (Measure.restrict_le_self (s := Ioc a b)) le_rfl)).integral_prod_right
  have hμ2_int : Integrable (fun ω ↦ ∫ z in (a : ℝ)..(b : ℝ), μ z.toNNReal ω ^ 2) P := by
    simpa only [Function.uncurry, integral_timeMeasure_restrict_Ioc hab le_rfl] using
      (((bi_memLp_tm hμ b).integrable_sq).mono_measure
        (Measure.prod_mono (Measure.restrict_le_self (s := Ioc a b)) le_rfl)).integral_prod_right
  have hFa_i := integrable_of_lip_memLp (continuous_slice spec.hF_cont ha_mem)
    (spec.hF_zero _ ha_mem) (spec.hF_lip _ ha_mem) (hY_mem a)
  have hFb_i := integrable_of_lip_memLp (continuous_slice spec.hF_cont hb_mem)
    (spec.hF_zero _ hb_mem) (spec.hF_lip _ hb_mem) (hY_mem b)
  have hFt_i : Integrable (fun ω ↦ Ft (a : ℝ) (Y a ω)) P :=
    (integrable_const spec.M_t).mono' ((continuous_slice spec.hFt_cont
      ha_mem).comp_aestronglyMeasurable (hY_mem a).aestronglyMeasurable)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact spec.hFt_bdd _ ha_mem _)
  have hFxZ_i : Integrable (fun ω ↦ Fx (b : ℝ) (Z ω) * ΔD ω) P :=
    (hΔD_int.norm.const_mul spec.M₁).mono' (((continuous_slice spec.hFx_cont
      hb_mem).comp_aestronglyMeasurable ((hY_mem a).add hΔG_mem).aestronglyMeasurable).mul
      hΔD_int.aestronglyMeasurable) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (spec.hFx_bdd _ hb_mem _) (abs_nonneg _))
  have hFxG_i : Integrable (fun ω ↦ Fx (b : ℝ) (Y a ω) * ΔG ω) P :=
    ((hΔG_mem.integrable one_le_two).norm.const_mul spec.M₁).mono' (((continuous_slice spec.hFx_cont
      hb_mem).comp_aestronglyMeasurable (hY_mem a).aestronglyMeasurable).mul
      hΔG_mem.aestronglyMeasurable) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (spec.hFx_bdd _ hb_mem _) (abs_nonneg _))
  have hFxxG_i : Integrable (fun ω ↦ (1 / 2 : ℝ) * Fxx (b : ℝ) (Y a ω) * ΔG ω ^ 2) P :=
    (hΔG_mem.integrable_sq.const_mul ((1 / 2 : ℝ) * spec.M₂)).mono' ((((continuous_slice
      spec.hFxx_cont hb_mem).comp_aestronglyMeasurable (hY_mem a).aestronglyMeasurable).const_mul
      _).mul (hΔG_mem.aestronglyMeasurable.pow 2)) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (sq_nonneg (ΔG ω))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (spec.hFxx_bdd _ hb_mem _) (by norm_num)) (sq_nonneg _))
  have hFx_zero : ∫ ω in A, Fx (b : ℝ) (Y a ω) * ΔG ω ∂P = 0 := by
    rw [← integral_indicator (ℱ.le a A hAa),
      show A.indicator (fun ω ↦ Fx (b : ℝ) (Y a ω) * ΔG ω) =
        fun ω ↦ A.indicator (fun ω ↦ Fx (b : ℝ) (Y a ω) * ξ ω) ω * (W b ω - W a ω) from
        funext fun ω ↦ by by_cases h : ω ∈ A <;> simp [h, ΔG, mul_assoc]]
    exact hW.integral_mul_sub_eq_zero hab ((((continuous_slice spec.hFx_cont hb_mem).measurable.comp
      (hY_adp a).measurable).stronglyMeasurable.mul hξ_a).indicator hAa)
  have hFxx_eq : ∫ ω in A, (1 / 2 : ℝ) * Fxx (b : ℝ) (Y a ω) * ΔG ω ^ 2 ∂P =
      (∫ ω in A, (1 / 2 : ℝ) * Fxx (b : ℝ) (Y a ω) * ξ ω ^ 2 ∂P) * Δu := by
    rw [show (fun ω ↦ (1 / 2 : ℝ) * Fxx (b : ℝ) (Y a ω) * ΔG ω ^ 2) =
      fun ω ↦ ((1 / 2 : ℝ) * Fxx (b : ℝ) (Y a ω) * ξ ω ^ 2) * (W b ω - W a ω) ^ 2 by
        ext ω; simp [ΔG]; ring]
    exact integral_set_mul_sq_sub hW hab hAa (((((continuous_slice spec.hFxx_cont
      hb_mem).measurable.comp (hY_adp a).measurable).stronglyMeasurable).const_mul _).mul
        (hξ_a.pow 2))
  set rem : Ω → ℝ := fun ω ↦ (F (b : ℝ) (Y b ω) - F (a : ℝ) (Y a ω)) -
    (Ft (a : ℝ) (Y a ω) * Δu + Fx (b : ℝ) (Y a ω) * ΔG ω +
      (1 / 2 : ℝ) * Fxx (b : ℝ) (Y a ω) * ΔG ω ^ 2 + Fx (b : ℝ) (Z ω) * ΔD ω)
  have hrem_i : Integrable rem P :=
    (hFb_i.sub hFa_i).sub ((((hFt_i.mul_const Δu).add hFxG_i).add hFxxG_i).add hFxZ_i)
  have hrem_eq : ∫ ω in A, rem ω ∂P =
      ((∫ ω in A, F (b : ℝ) (Y b ω) ∂P) - (∫ ω in A, F (a : ℝ) (Y a ω) ∂P)) -
      ((∫ ω in A, Ft (a : ℝ) (Y a ω) ∂P) * Δu +
       (∫ ω in A, (1 / 2 : ℝ) * Fxx (b : ℝ) (Y a ω) * ξ ω ^ 2 ∂P) * Δu +
       ∫ ω in A, Fx (b : ℝ) (Z ω) * ΔD ω ∂P) := by
    have hL : Integrable (fun ω ↦ F (b : ℝ) (Y b ω) - F (a : ℝ) (Y a ω)) (P.restrict A) :=
      hFb_i.integrableOn.sub hFa_i.integrableOn
    have hR1 : Integrable (fun ω ↦ Ft (a : ℝ) (Y a ω) * Δu + Fx (b : ℝ) (Y a ω) * ΔG ω)
        (P.restrict A) := (hFt_i.integrableOn.mul_const Δu).add hFxG_i.integrableOn
    have hR2 : Integrable (fun ω ↦ Ft (a : ℝ) (Y a ω) * Δu + Fx (b : ℝ) (Y a ω) * ΔG ω +
        (1 / 2 : ℝ) * Fxx (b : ℝ) (Y a ω) * ΔG ω ^ 2) (P.restrict A) := hR1.add hFxxG_i.integrableOn
    have hR3 : Integrable (fun ω ↦ Ft (a : ℝ) (Y a ω) * Δu + Fx (b : ℝ) (Y a ω) * ΔG ω +
        (1 / 2 : ℝ) * Fxx (b : ℝ) (Y a ω) * ΔG ω ^ 2 + Fx (b : ℝ) (Z ω) * ΔD ω) (P.restrict A) :=
      hR2.add hFxZ_i.integrableOn
    dsimp only [rem]
    rw [integral_sub hL hR3, integral_sub hFb_i.integrableOn hFa_i.integrableOn,
      integral_add hR2 hFxZ_i.integrableOn, integral_add hR1 hFxxG_i.integrableOn,
      integral_add (hFt_i.integrableOn.mul_const Δu) hFxG_i.integrableOn,
      integral_mul_const, hFx_zero, hFxx_eq]; ring
  rw [← hrem_eq]
  set dom : Ω → ℝ := fun ω ↦ spec.C_t * Δu ^ 2 + ε * C ^ 2 * (W b ω - W a ω) ^ 2 +
    (spec.C_rem / δ ^ 2) * C ^ 4 * (W b ω - W a ω) ^ 4 +
    (spec.C_rem + spec.M₂ / 2) * Δu * (∫ z in (a : ℝ)..(b : ℝ), μ z.toNNReal ω ^ 2)
  have hi2 := (hW.toIsPreBrownianReal.integrable_pow_sub a b 2).const_mul (ε * C ^ 2)
  have hi4 :=
    (hW.toIsPreBrownianReal.integrable_pow_sub a b 4).const_mul ((spec.C_rem / δ ^ 2) * C ^ 4)
  have hi0 : Integrable (fun _ : Ω ↦ spec.C_t * Δu ^ 2) P := integrable_const _
  have hiD := hμ2_int.const_mul ((spec.C_rem + spec.M₂ / 2) * Δu)
  have hdom_ae : ∀ᵐ ω ∂P, |rem ω| ≤ dom ω := by
    filter_upwards [hY_step, bi_ae_ii hμ, bi_ae_sq_ii hμ] with ω hstep hμi hμ2i
    have hRt := spec.hTaylor_t _ ha_mem _ hb_mem (NNReal.coe_le_coe.mpr hab) (Y a ω)
    have hRG : |F (b : ℝ) (Z ω) - F (b : ℝ) (Y a ω) - Fx (b : ℝ) (Y a ω) * ΔG ω -
        (1 / 2 : ℝ) * Fxx (b : ℝ) (Y a ω) * ΔG ω ^ 2| ≤
        ε * C ^ 2 * (W b ω - W a ω) ^ 2 + (spec.C_rem / δ ^ 2) * C ^ 4 * (W b ω - W a ω) ^ 4 := by
      have hZY : Z ω - Y a ω = ΔG ω := by simp [Z]
      have hξ2 : ξ ω ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (ξ ω)]) (hξ_bdd ω)
      have hG2 : ΔG ω ^ 2 ≤ C ^ 2 * (W b ω - W a ω) ^ 2 := by
        simpa only [ΔG, mul_pow] using mul_le_mul_of_nonneg_right hξ2 (sq_nonneg _)
      have hG4 : ΔG ω ^ 4 ≤ C ^ 4 * (W b ω - W a ω) ^ 4 := by
        have hξ4 : ξ ω ^ 4 ≤ C ^ 4 := by
          have := mul_le_mul hξ2 hξ2 (sq_nonneg _) (sq_nonneg _); linarith
        simpa only [ΔG, mul_pow] using mul_le_mul_of_nonneg_right hξ4 (by positivity)
      by_cases hlt : |ΔG ω| < δ
      · have h1 := hloc _ hb_mem (Y a ω) (Z ω) (by rwa [hZY]); rw [hZY] at h1
        have h1' : ε * ΔG ω ^ 2 ≤ ε * C ^ 2 * (W b ω - W a ω) ^ 2 :=
          (mul_le_mul_of_nonneg_left hG2 hε.le).trans_eq (by ring)
        exact (h1.trans h1').trans (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (div_nonneg spec.hCrem_nn (sq_nonneg δ)) (by positivity))
            (by positivity)))
      · have h1 := spec.hTaylor_x_glob _ hb_mem (Y a ω) (Z ω); rw [hZY] at h1
        have hδ2 : δ ^ 2 ≤ ΔG ω ^ 2 := by
          rw [← sq_abs (ΔG ω)]; exact sq_le_sq' (by linarith [not_lt.mp hlt]) (not_lt.mp hlt)
        have h2 : ΔG ω ^ 2 ≤ ΔG ω ^ 4 / δ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hδ)]
          nlinarith [mul_le_mul_of_nonneg_left hδ2 (sq_nonneg (ΔG ω))]
        have h3 : spec.C_rem * ΔG ω ^ 2 ≤ (spec.C_rem / δ ^ 2) * C ^ 4 * (W b ω - W a ω) ^ 4 :=
          calc spec.C_rem * ΔG ω ^ 2
              ≤ (spec.C_rem / δ ^ 2) * ΔG ω ^ 4 :=
                (mul_le_mul_of_nonneg_left h2 spec.hCrem_nn).trans_eq (by ring)
            _ ≤ (spec.C_rem / δ ^ 2) * C ^ 4 * (W b ω - W a ω) ^ 4 :=
                (mul_le_mul_of_nonneg_left hG4
                  (div_nonneg spec.hCrem_nn (sq_nonneg δ))).trans_eq (by ring)
        exact (h1.trans h3).trans (le_add_of_nonneg_left (by positivity))
    have hRD : |F (b : ℝ) (Y b ω) - F (b : ℝ) (Z ω) - Fx (b : ℝ) (Z ω) * ΔD ω| ≤
        (spec.C_rem + spec.M₂ / 2) * Δu * (∫ z in (a : ℝ)..(b : ℝ), μ z.toNNReal ω ^ 2) := by
      have hYZ : Y b ω - Z ω = ΔD ω := by simp only [Z, ΔD, hstep]; ring
      have h1 := spec.hTaylor_x_glob _ hb_mem (Z ω) (Y b ω); rw [hYZ] at h1
      have h3 : |(1 / 2 : ℝ) * Fxx (b : ℝ) (Z ω) * ΔD ω ^ 2| ≤ (spec.M₂ / 2) * ΔD ω ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (sq_nonneg (ΔD ω))]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (spec.hFxx_bdd _ hb_mem (Z ω))
          (by norm_num)) (sq_nonneg _)).trans_eq (by ring)
      have htr := abs_add_le (F (b : ℝ) (Y b ω) - F (b : ℝ) (Z ω) - Fx (b : ℝ) (Z ω) * ΔD ω -
        (1 / 2 : ℝ) * Fxx (b : ℝ) (Z ω) * ΔD ω ^ 2) ((1 / 2 : ℝ) * Fxx (b : ℝ) (Z ω) * ΔD ω ^ 2)
      rw [sub_add_cancel] at htr
      have hcs := sq_intervalIntegral_le (NNReal.coe_le_coe.mpr hab) (hμi a b hab) (hμ2i a b hab)
      have h4 : (spec.C_rem + spec.M₂ / 2) * ΔD ω ^ 2 ≤
          (spec.C_rem + spec.M₂ / 2) * Δu * (∫ z in (a : ℝ)..(b : ℝ), μ z.toNNReal ω ^ 2) :=
        (mul_le_mul_of_nonneg_left hcs (by linarith [spec.hCrem_nn, spec.hM₂_nn])).trans_eq
          (by ring)
      linarith
    have hsplit : rem ω = (F (b : ℝ) (Y a ω) - F (a : ℝ) (Y a ω) - Ft (a : ℝ) (Y a ω) * Δu) +
        (F (b : ℝ) (Z ω) - F (b : ℝ) (Y a ω) - Fx (b : ℝ) (Y a ω) * ΔG ω -
          (1 / 2 : ℝ) * Fxx (b : ℝ) (Y a ω) * ΔG ω ^ 2) +
        (F (b : ℝ) (Y b ω) - F (b : ℝ) (Z ω) - Fx (b : ℝ) (Z ω) * ΔD ω) := by simp only [rem]; ring
    have htri : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z ↦
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [hsplit]; exact (htri _ _ _).trans (by dsimp only [dom]; linarith)
  have hadd1 := integral_add ((hi0.add hi2).add hi4) hiD
  have hadd2 := integral_add (hi0.add hi2) hi4; have hadd3 := integral_add hi0 hi2
  dsimp only [Pi.add_apply] at hadd1 hadd2 hadd3
  have hdom_eval : ∫ ω, dom ω ∂P = spec.C_t * Δu ^ 2 + ε * C ^ 2 * Δu +
      (spec.C_rem / δ ^ 2) * (3 * C ^ 4 * Δu ^ 2) +
      (spec.C_rem + spec.M₂ / 2) * Δu * ∫ ω, (∫ z in (a : ℝ)..(b : ℝ), μ z.toNNReal ω ^ 2) ∂P := by
    dsimp only [dom]
    rw [hadd1, hadd2, hadd3, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, integral_const_mul, hW.toIsPreBrownianReal.integral_sq_sub_of_le hab,
      hW.toIsPreBrownianReal.integral_pow_four_sub a b]; ring
  exact abs_integral_le_integral_abs.trans
    ((setIntegral_le_integral hrem_i.abs (.of_forall fun _ ↦ abs_nonneg _)).trans
      ((integral_mono_ae hrem_i.abs (((hi0.add hi2).add hi4).add hiD) hdom_ae).trans_eq hdom_eval))

private lemma setIntegral_ito_const_coeff {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω))
    {μ Y : ℝ≥0 → Ω → ℝ} (hμ : BrownianIntegrable ℱ P μ)
    (hY_adp : StronglyAdapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ Y r ω))
    (hY_mem : ∀ r, MemLp (Y r) 2 P)
    {s u v t : ℝ≥0} (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {ξ : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hξ_sm : StronglyMeasurable[ℱ u] ξ)
    (hξ_bdd : ∀ ω, |ξ ω| ≤ C)
    (hY_inc : ∀ᵐ ω ∂P, ∀ r ∈ Icc u v,
      Y r ω = Y u ω + (∫ z in (u : ℝ)..(r : ℝ), μ z.toNNReal ω) + ξ ω * (W r ω - W u ω))
    {F Ft Fx Fxx : ℝ → ℝ → ℝ} (spec : ItoCoreSpec s t F Ft Fx Fxx) :
    (∫ ω in A, F (v : ℝ) (Y v ω) ∂P) - (∫ ω in A, F (u : ℝ) (Y u ω) ∂P) =
      ∫ p, (Ft (p.1 : ℝ) (Y p.1 p.2) + Fx (p.1 : ℝ) (Y p.1 p.2) * μ p.1 p.2 +
        (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y p.1 p.2) * ξ p.2 ^ 2)
        ∂(((timeMeasure t).restrict (Ioc u v)).prod (P.restrict A)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · simp [Measure.restrict_empty]
  set μ_uv : Measure (ℝ≥0 × Ω) := ((timeMeasure t).restrict (Ico u v)).prod (P.restrict A)
  rw [← timeMeasure_restrict_Ico_eq_Ioc]
  have hst : s ≤ t := (hsu.trans huv).trans hvt
  have hvu_pos : (0 : ℝ) < (v : ℝ) - u := sub_pos.mpr (NNReal.coe_lt_coe.mpr huv_lt)
  have hμ_i : Integrable (Function.uncurry μ) μ_uv :=
    ((bi_memLp_tm hμ t).integrable one_le_two).mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  set T_int : ℝ≥0 × Ω → ℝ := fun p ↦ Ft (p.1 : ℝ) (Y p.1 p.2) +
    Fx (p.1 : ℝ) (Y p.1 p.2) * μ p.1 p.2 + (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y p.1 p.2) * ξ p.2 ^ 2
  set M_dom : ℝ≥0 × Ω → ℝ :=
    fun p ↦ spec.M_t + spec.M₁ * |μ p.1 p.2| + (1 / 2 : ℝ) * spec.M₂ * C ^ 2
  let g : ℕ → ℕ → ℝ≥0 := fun N j ↦ u + (j : ℝ≥0) * ((v - u) / ((N + 1 : ℕ) : ℝ≥0))
  have hg_coe : ∀ N j, (g N j : ℝ) = (u : ℝ) + (j : ℝ) * (((v : ℝ) - u) / (N + 1 : ℕ)) := by
    intro N j; simp only [g, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_sub huv,
      NNReal.coe_natCast]
  have hg_end : ∀ N, g N (N + 1) = v :=
    fun N ↦ NNReal.coe_injective (by rw [hg_coe]; field_simp; ring)
  have hg_mono : ∀ N {i j}, i ≤ j → g N i ≤ g N j := fun N _ _ hij ↦
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le)
  have hg_le_v : ∀ N {j}, j ≤ N + 1 → g N j ≤ v := fun N _ hj ↦ (hg_mono N hj).trans_eq (hg_end N)
  have hg_mem : ∀ N {j}, j ≤ N + 1 → (g N j : ℝ) ∈ Icc (s : ℝ) t := fun N _ hj ↦
    ⟨NNReal.coe_le_coe.mpr (hsu.trans le_self_add),
      NNReal.coe_le_coe.mpr ((hg_le_v N hj).trans hvt)⟩
  have hg_diff : ∀ N j, (g N (j + 1) : ℝ) - (g N j : ℝ) = ((v : ℝ) - u) / (N + 1 : ℕ) := by
    intro N j; rw [hg_coe, hg_coe]; push_cast; ring
  let idx : ℕ → ℝ≥0 → ℕ := fun N r ↦ ⌊((r : ℝ) - u) / (((v : ℝ) - u) / (N + 1 : ℕ))⌋₊
  have hidx_lt : ∀ N {r}, r ∈ Ico u v → idx N r < N + 1 := fun N r ⟨hru, hrv⟩ ↦ by
    have hh : 0 < ((v : ℝ) - u) / (N + 1 : ℕ) := by positivity
    exact (Nat.floor_lt (div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hru)) hh.le)).mpr
      (by rw [div_lt_iff₀ hh]; field_simp; linarith [NNReal.coe_lt_coe.mpr hrv])
  have hidx_eq : ∀ N j, j < N + 1 → ∀ r ∈ Ico (g N j) (g N (j + 1)), idx N r = j := by
    intro N j _ r ⟨hlo, hhi⟩
    have hh : 0 < ((v : ℝ) - u) / (N + 1 : ℕ) := by positivity
    rw [Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr
      (NNReal.coe_le_coe.mpr (le_self_add.trans hlo))) hh.le), le_div_iff₀ hh, div_lt_iff₀ hh]
    have h1 := NNReal.coe_le_coe.mpr hlo; have h2 := NNReal.coe_lt_coe.mpr hhi
    rw [hg_coe] at h1 h2; push_cast at h1 h2 ⊢; constructor <;> linarith
  let S : ℕ → ℝ≥0 × Ω → ℝ := fun N p ↦ Ft (g N (idx N p.1) : ℝ) (Y (g N (idx N p.1)) p.2) +
    (1 / 2 : ℝ) * Fxx (g N (idx N p.1 + 1) : ℝ) (Y (g N (idx N p.1)) p.2) * ξ p.2 ^ 2 +
    Fx (g N (idx N p.1 + 1) : ℝ) (Y (g N (idx N p.1)) p.2 +
      ξ p.2 * (W (g N (idx N p.1 + 1)) p.2 - W (g N (idx N p.1)) p.2)) * μ p.1 p.2
  have hS_info : ∀ N, Integrable (S N) μ_uv ∧
      ∫ p, S N p ∂μ_uv = ∑ j ∈ Finset.range (N + 1),
        ((∫ ω in A, Ft (g N j : ℝ) (Y (g N j) ω) ∂P) * ((g N (j + 1) : ℝ) - g N j) +
         (∫ ω in A, (1 / 2 : ℝ) * Fxx (g N (j + 1) : ℝ) (Y (g N j) ω) * ξ ω ^ 2 ∂P) *
           ((g N (j + 1) : ℝ) - g N j) +
         ∫ ω in A, Fx (g N (j + 1) : ℝ) (Y (g N j) ω + ξ ω * (W (g N (j + 1)) ω - W (g N j) ω)) *
           (∫ z in (g N j : ℝ)..(g N (j + 1) : ℝ), μ z.toNNReal ω) ∂P) := by
    intro N
    let term : ℕ → ℝ := fun j ↦
      (∫ ω in A, Ft (g N j : ℝ) (Y (g N j) ω) ∂P) * ((g N (j + 1) : ℝ) - g N j) +
      (∫ ω in A, (1 / 2 : ℝ) * Fxx (g N (j + 1) : ℝ) (Y (g N j) ω) * ξ ω ^ 2 ∂P) *
        ((g N (j + 1) : ℝ) - g N j) +
      ∫ ω in A, Fx (g N (j + 1) : ℝ) (Y (g N j) ω + ξ ω * (W (g N (j + 1)) ω - W (g N j) ω)) *
        (∫ z in (g N j : ℝ)..(g N (j + 1) : ℝ), μ z.toNNReal ω) ∂P
    have hμ_sum : μ_uv = Measure.sum fun j : {j // j ∈ Finset.range (N + 1)} ↦
        ((timeMeasure t).restrict (Ico (g N j.val) (g N (j.val + 1)))).prod (P.restrict A) :=
      prod_restrict_biUnion_eq (T := fun j ↦ Ico (g N j) (g N (j + 1))) (by
        ext r; simp only [Set.mem_Ico, mem_iUnion, Finset.mem_range]; constructor
        · intro ⟨hru, hrv⟩
          have hh : 0 < ((v : ℝ) - u) / (N + 1 : ℕ) := by positivity
          refine ⟨idx N r, hidx_lt N ⟨hru, hrv⟩, ?_, ?_⟩
          · rw [← NNReal.coe_le_coe, hg_coe]; dsimp only [idx]
            linarith [(le_div_iff₀ hh).mp (Nat.floor_le
              (div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hru)) hh.le))]
          · rw [← NNReal.coe_lt_coe, hg_coe]
            have hlt' := (div_lt_iff₀ hh).mp
              (Nat.lt_floor_add_one (((r : ℝ) - u) / (((v : ℝ) - u) / (N + 1 : ℕ))))
            dsimp only [idx]; push_cast at hlt' ⊢; linarith
        · rintro ⟨j, hj, hlo, hhi⟩
          exact ⟨le_self_add.trans hlo, hhi.trans_le (hg_le_v N (Nat.succ_le_of_lt hj))⟩)
        (fun _ ↦ measurableSet_Ico) (fun i _ j _ hne ↦ by
          rcases hne.lt_or_gt with hij | hji
          · exact Set.disjoint_left.mpr fun r h1 h2 ↦
              (h1.2.trans_le (hg_mono N (Nat.succ_le_of_lt hij))).not_ge h2.1
          · exact Set.disjoint_left.mpr fun r h1 h2 ↦
              (h2.2.trans_le (hg_mono N (Nat.succ_le_of_lt hji))).not_ge h1.1)
    have hpiece : ∀ j ∈ Finset.range (N + 1),
        let μj := ((timeMeasure t).restrict (Ico (g N j) (g N (j + 1)))).prod (P.restrict A)
        Integrable (S N) μj ∧ ∫ p, S N p ∂μj = term j := by
      intro j hj μj; have hjN := Finset.mem_range.mp hj
      have hj1 := hg_mem N (Nat.succ_le_of_lt hjN)
      set ψ1 : Ω → ℝ := fun ω ↦ Ft (g N j : ℝ) (Y (g N j) ω)
      set ψ2 : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * Fxx (g N (j + 1) : ℝ) (Y (g N j) ω) * ξ ω ^ 2
      set ψ3 : Ω → ℝ := fun ω ↦
        Fx (g N (j + 1) : ℝ) (Y (g N j) ω + ξ ω * (W (g N (j + 1)) ω - W (g N j) ω))
      have hψ1 : Integrable ψ1 (P.restrict A) := (integrable_const spec.M_t).mono'
        ((continuous_slice spec.hFt_cont (hg_mem N hjN.le)).comp_aestronglyMeasurable
          (hY_mem _).aestronglyMeasurable.restrict)
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact spec.hFt_bdd _ (hg_mem N hjN.le) _)
      have hψ2 : Integrable ψ2 (P.restrict A) :=
        (integrable_const ((1 / 2 : ℝ) * spec.M₂ * C ^ 2)).mono'
          ((((continuous_slice spec.hFxx_cont hj1).comp_aestronglyMeasurable
            (hY_mem _).aestronglyMeasurable.restrict).const_mul _).mul
            ((hξ_sm.mono (ℱ.le u)).aestronglyMeasurable.restrict.pow 2))
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (sq_nonneg (ξ ω))]
            have hξ2 : ξ ω ^ 2 ≤ C ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (ξ ω)]) (hξ_bdd ω)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (spec.hFxx_bdd _ hj1 _) (by norm_num))
              hξ2 (sq_nonneg _) (mul_nonneg (by norm_num) spec.hM₂_nn))
      have hμj : Integrable (Function.uncurry μ) μj :=
        ((bi_memLp_tm hμ t).integrable one_le_two).mono_measure
          (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      have h3m : AEStronglyMeasurable ψ3 (P.restrict A) :=
        (continuous_slice spec.hFx_cont hj1).comp_aestronglyMeasurable
          ((hY_mem _).aestronglyMeasurable.restrict.add
            ((hξ_sm.mono (ℱ.le u)).aestronglyMeasurable.restrict.mul
              ((hW.adapted.measurable.sub hW.adapted.measurable).aestronglyMeasurable.restrict)))
      have h3i : Integrable (fun p : ℝ≥0 × Ω ↦ ψ3 p.2 * μ p.1 p.2) μj :=
        (hμj.abs.const_mul spec.M₁).mono'
          ((h3m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
            hμj.aestronglyMeasurable) (.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (spec.hFx_bdd _ hj1 _) (abs_nonneg _))
      have hae_eq : S N =ᵐ[μj] fun p ↦ ψ1 p.2 + ψ2 p.2 + ψ3 p.2 * μ p.1 p.2 :=
        (ae_fst_mem measurableSet_Ico).mono fun p hp ↦ by
          simp only [S, ψ1, ψ2, ψ3, hidx_eq N j hjN p.1 hp]
      have h12i : Integrable (fun p : ℝ≥0 × Ω ↦ ψ1 p.2 + ψ2 p.2) μj :=
        (hψ1.comp_snd _).add (hψ2.comp_snd _)
      refine ⟨(h12i.add h3i).congr hae_eq.symm, ?_⟩
      have hmj : ((timeMeasure t).restrict (Ico (g N j) (g N (j + 1)))).real Set.univ =
          (g N (j + 1) : ℝ) - g N j := by
        rw [timeMeasure_restrict_Ico_eq_Ioc, Measure.real_def, Measure.restrict_apply_univ,
          timeMeasure_Ioc, min_eq_left ((hg_le_v N (Nat.succ_le_of_lt hjN)).trans hvt),
          ENNReal.toReal_ofReal (sub_nonneg.mpr
            (NNReal.coe_le_coe.mpr (hg_mono N (Nat.le_succ j))))]
      rw [integral_congr_ae hae_eq, integral_add h12i h3i,
        integral_add (hψ1.comp_snd _) (hψ2.comp_snd _), integral_prod _ (hψ1.comp_snd _),
        integral_prod _ (hψ2.comp_snd _)]
      dsimp only [term]
      rw [integral_const, integral_const, hmj, smul_eq_mul, smul_eq_mul,
        mul_comm ((g N (j + 1) : ℝ) - _), mul_comm ((g N (j + 1) : ℝ) - _),
        integral_prod_symm _ h3i]
      congr 1; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [ψ3]
      rw [integral_const_mul, timeMeasure_restrict_Ico_eq_Ioc,
        integral_timeMeasure_restrict_Ioc (hg_mono N (Nat.le_succ j))
          ((hg_le_v N (Nat.succ_le_of_lt hjN)).trans hvt)]
    have hSi : Integrable (S N) μ_uv := by
      rw [hμ_sum]; exact integrable_sum_measure (fun j ↦ (hpiece j.val j.property).1)
        (hasSum_fintype _).summable
    refine ⟨hSi, ?_⟩
    conv_lhs => rw [hμ_sum]
    rw [integral_sum_measure (by rwa [← hμ_sum]), tsum_fintype, Finset.univ_eq_attach,
      Finset.sum_congr rfl fun j _ ↦ (hpiece j.val j.property).2]
    exact Finset.sum_attach (Finset.range (N + 1)) term
  have hS_tendsto : Tendsto (fun N ↦ ∫ p, S N p ∂μ_uv) atTop (𝓝 (∫ p, T_int p ∂μ_uv)) := by
    refine tendsto_integral_of_dominated_convergence M_dom
      (fun N ↦ (hS_info N).1.aestronglyMeasurable)
      (((integrable_const _).add (hμ_i.abs.const_mul _)).add (integrable_const _)) (fun N ↦ ?_) ?_
    · filter_upwards [ae_fst_mem measurableSet_Ico] with p hp
      have hjN := hidx_lt N hp
      have hξ2 : ξ p.2 ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (ξ p.2)]) (hξ_bdd p.2)
      rw [Real.norm_eq_abs]; dsimp only [S, M_dom]
      have h1 := spec.hFt_bdd _ (hg_mem N hjN.le) (Y (g N (idx N p.1)) p.2)
      have h2 : |(1 / 2 : ℝ) * Fxx (g N (idx N p.1 + 1) : ℝ)
          (Y (g N (idx N p.1)) p.2) * ξ p.2 ^ 2| ≤ (1 / 2 : ℝ) * spec.M₂ * C ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (sq_nonneg (ξ p.2))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (spec.hFxx_bdd _ (hg_mem N (Nat.succ_le_of_lt hjN)) _) (by norm_num))
          hξ2 (sq_nonneg _) (mul_nonneg (by norm_num) spec.hM₂_nn)
      have h3 : |Fx (g N (idx N p.1 + 1) : ℝ) (Y (g N (idx N p.1)) p.2 +
          ξ p.2 * (W (g N (idx N p.1 + 1)) p.2 - W (g N (idx N p.1)) p.2)) * μ p.1 p.2| ≤
          spec.M₁ * |μ p.1 p.2| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (spec.hFx_bdd _ (hg_mem N (Nat.succ_le_of_lt hjN)) _) (abs_nonneg _)
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    · filter_upwards [ae_fst_mem measurableSet_Ico, ae_snd_of_ae hY_cont,
        ae_snd_of_ae hcW] with p hp hYc hWc
      have hhh : Tendsto (fun N : ℕ ↦ ((v : ℝ) - u) / (N + 1 : ℕ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hg0 : Tendsto (fun N ↦ g N (idx N p.1)) atTop (𝓝 p.1) := by
        rw [← NNReal.tendsto_coe]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [sub_zero] using tendsto_const_nhds.sub hhh)
          tendsto_const_nhds (fun N ↦ ?_) (fun N ↦ ?_)
        · have hh : 0 < ((v : ℝ) - u) / (N + 1 : ℕ) := by positivity
          have hlt' := (div_lt_iff₀ hh).mp
            (Nat.lt_floor_add_one (((p.1 : ℝ) - u) / (((v : ℝ) - u) / (N + 1 : ℕ))))
          rw [hg_coe]; dsimp only [idx]; push_cast at hlt' ⊢; linarith
        · have hh : 0 < ((v : ℝ) - u) / (N + 1 : ℕ) := by positivity
          have hle' := (le_div_iff₀ hh).mp (Nat.floor_le
            (div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hp.1)) hh.le))
          rw [hg_coe]; dsimp only [idx]; push_cast at hle' ⊢; linarith
      have hg1 : Tendsto (fun N ↦ g N (idx N p.1 + 1)) atTop (𝓝 p.1) :=
        NNReal.tendsto_coe.mp (by
          simpa only [add_zero] using ((NNReal.tendsto_coe.mpr hg0).add hhh).congr fun N ↦ by
            linarith [hg_diff N (idx N p.1)])
      have hY0 : Tendsto (fun N ↦ Y (g N (idx N p.1)) p.2) atTop (𝓝 (Y p.1 p.2)) :=
        (hYc.tendsto p.1).comp hg0
      have hZ0 : Tendsto (fun N ↦ Y (g N (idx N p.1)) p.2 + ξ p.2 *
          (W (g N (idx N p.1 + 1)) p.2 - W (g N (idx N p.1)) p.2)) atTop (𝓝 (Y p.1 p.2)) := by
        have hW0 : Tendsto (fun N ↦ W (g N (idx N p.1 + 1)) p.2 -
            W (g N (idx N p.1)) p.2) atTop (𝓝 0) := by
          simpa only [sub_self, Function.comp_def] using
            ((hWc.tendsto p.1).comp hg1).sub ((hWc.tendsto p.1).comp hg0)
        simpa only [mul_zero, add_zero] using hY0.add (hW0.const_mul (ξ p.2))
      have hcl : ∀ {H : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry H) (Icc (s : ℝ) t ×ˢ Set.univ) →
          ∀ {rs : ℕ → ℝ≥0} {xs : ℕ → ℝ}, (∀ N, (rs N : ℝ) ∈ Icc (s : ℝ) t) →
          Tendsto rs atTop (𝓝 p.1) → Tendsto xs atTop (𝓝 (Y p.1 p.2)) →
          Tendsto (fun N ↦ H (rs N : ℝ) (xs N)) atTop (𝓝 (H (p.1 : ℝ) (Y p.1 p.2))) := by
        intro H hH rs xs hrm hr hx
        have h1 := ((continuous_clamp hst hH).tendsto ((p.1 : ℝ), Y p.1 p.2)).comp
          ((NNReal.tendsto_coe.mpr hr).prodMk_nhds hx)
        rw [min_eq_right (NNReal.coe_le_coe.mpr (hp.2.le.trans hvt)),
          max_eq_right (NNReal.coe_le_coe.mpr (hsu.trans hp.1))] at h1
        exact h1.congr fun N ↦ by
          dsimp only [Function.comp_apply]; rw [min_eq_right (hrm N).2, max_eq_right (hrm N).1]
      have hgm1 : ∀ N, (g N (idx N p.1 + 1) : ℝ) ∈ Icc (s : ℝ) t :=
        fun N ↦ hg_mem N (Nat.succ_le_of_lt (hidx_lt N hp))
      have hsum := ((hcl spec.hFt_cont (fun N ↦ hg_mem N (hidx_lt N hp).le) hg0 hY0).add
        (((hcl spec.hFxx_cont hgm1 hg1 hY0).const_mul (1 / 2 : ℝ)).mul_const (ξ p.2 ^ 2))).add
        ((hcl spec.hFx_cont hgm1 hg1 hZ0).mul_const (μ p.1 p.2))
      simpa only [S, T_int, add_assoc,
        add_comm ((1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y p.1 p.2) * ξ p.2 ^ 2)] using hsum
  suffices hzero : |((∫ ω in A, F (v : ℝ) (Y v ω) ∂P) - (∫ ω in A, F (u : ℝ) (Y u ω) ∂P)) -
      ∫ p, T_int p ∂μ_uv| ≤ 0 by
    linarith [abs_nonneg (((∫ ω in A, F (v : ℝ) (Y v ω) ∂P) -
      (∫ ω in A, F (u : ℝ) (Y u ω) ∂P)) - ∫ p, T_int p ∂μ_uv), abs_nonpos_iff.mp hzero]
  refine le_of_forall_pos_le_add fun ε₀ hε₀ ↦ ?_
  set ε : ℝ := ε₀ / (C ^ 2 * ((v : ℝ) - u) + 1)
  obtain ⟨δ, hδ, hloc⟩ := spec.hTaylor_x_loc ε (div_pos hε₀ (by positivity))
  have hstep_sum : ∀ N : ℕ, |((∫ ω in A, F (v : ℝ) (Y v ω) ∂P) - (∫ ω in A, F (u : ℝ) (Y u ω) ∂P)) -
      ∫ p, S N p ∂μ_uv| ≤
      (spec.C_t * ((v : ℝ) - u) + (spec.C_rem / δ ^ 2) * (3 * C ^ 4 * ((v : ℝ) - u)) +
        (spec.C_rem + spec.M₂ / 2) * ∫ ω, (∫ z in (u : ℝ)..(v : ℝ), μ z.toNNReal ω ^ 2) ∂P) *
        (((v : ℝ) - u) / (N + 1 : ℕ)) + ε * C ^ 2 * ((v : ℝ) - u) := by
    intro N
    rw [show (∫ ω in A, F (v : ℝ) (Y v ω) ∂P) - (∫ ω in A, F (u : ℝ) (Y u ω) ∂P) =
        ∑ j ∈ Finset.range (N + 1), ((∫ ω in A, F (g N (j + 1) : ℝ) (Y (g N (j + 1)) ω) ∂P) -
          (∫ ω in A, F (g N j : ℝ) (Y (g N j) ω) ∂P)) by
      rw [Finset.sum_range_sub (fun j ↦ ∫ ω in A, F (g N j : ℝ) (Y (g N j) ω) ∂P) (N + 1), hg_end N]
      simp [g], (hS_info N).2, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun j ↦ spec.C_t * (((v : ℝ) - u) / (N + 1 : ℕ)) ^ 2 +
        ε * C ^ 2 * (((v : ℝ) - u) / (N + 1 : ℕ)) +
        (spec.C_rem / δ ^ 2) * (3 * C ^ 4 * (((v : ℝ) - u) / (N + 1 : ℕ)) ^ 2) +
        (spec.C_rem + spec.M₂ / 2) * (((v : ℝ) - u) / (N + 1 : ℕ)) *
          ∫ ω, (∫ z in (g N j : ℝ)..(g N (j + 1) : ℝ), μ z.toNNReal ω ^ 2) ∂P)
        fun j hj ↦ ?_).trans ?_)
    · have hjN := Finset.mem_range.mp hj
      have hst_j : ∀ᵐ ω ∂P, Y (g N (j + 1)) ω = Y (g N j) ω +
          (∫ z in (g N j : ℝ)..(g N (j + 1) : ℝ), μ z.toNNReal ω) +
          ξ ω * (W (g N (j + 1)) ω - W (g N j) ω) := by
        filter_upwards [hY_inc, bi_ae_ii hμ] with ω hinc hi
        have h1 := hinc (g N j) ⟨le_self_add, hg_le_v N hjN.le⟩
        have h2 := hinc (g N (j + 1)) ⟨le_self_add, hg_le_v N (Nat.succ_le_of_lt hjN)⟩
        have h3 := intervalIntegral.integral_add_adjacent_intervals (hi u (g N j) le_self_add)
          (hi (g N j) (g N (j + 1)) (hg_mono N (Nat.le_succ j)))
        linarith
      have hst := setIntegral_ito_const_step hW hμ hY_adp hY_mem (a := g N j) (b := g N (j + 1))
        (ε := ε) hsu le_self_add (hg_mono N (Nat.le_succ j)) (hg_le_v N (Nat.succ_le_of_lt hjN))
        hvt hA hC hξ_sm hξ_bdd hst_j spec (div_pos hε₀ (by positivity)) hδ hloc
      simpa only [hg_diff N j] using hst
    · have hμ_sum : ∑ j ∈ Finset.range (N + 1),
            ∫ ω, (∫ z in (g N j : ℝ)..(g N (j + 1) : ℝ), μ z.toNNReal ω ^ 2) ∂P =
          ∫ ω, (∫ z in (u : ℝ)..(v : ℝ), μ z.toNNReal ω ^ 2) ∂P := by
        rw [← integral_finsetSum _ fun j hj ↦ by
          simpa only [Function.uncurry,
            integral_timeMeasure_restrict_Ioc (hg_mono N (Nat.le_succ j))
              ((hg_le_v N (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans hvt)] using
            (((bi_memLp_tm hμ t).integrable_sq).mono_measure (Measure.prod_mono
              (Measure.restrict_le_self (s := Ioc (g N j) (g N (j + 1))))
              le_rfl)).integral_prod_right]
        refine integral_congr_ae ((bi_ae_sq_ii hμ).mono fun ω hω ↦ by
          simpa only [hg_end N, g, Nat.cast_zero, zero_mul, add_zero] using
            intervalIntegral.sum_integral_adjacent_intervals (a := fun j ↦ (g N j : ℝ)) (n := N + 1)
              fun j _ ↦ hω (g N j) (g N (j + 1)) (hg_mono N (Nat.le_succ j)))
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, hμ_sum]
      have hNpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact le_of_eq (by field_simp; ring)
  set K_bnd : ℝ := spec.C_t * ((v : ℝ) - u) + (spec.C_rem / δ ^ 2) * (3 * C ^ 4 * ((v : ℝ) - u)) +
    (spec.C_rem + spec.M₂ / 2) * ∫ ω, (∫ z in (u : ℝ)..(v : ℝ), μ z.toNNReal ω ^ 2) ∂P
  have hle_eps : |((∫ ω in A, F (v : ℝ) (Y v ω) ∂P) - (∫ ω in A, F (u : ℝ) (Y u ω) ∂P)) -
      ∫ p, T_int p ∂μ_uv| ≤ ε * C ^ 2 * ((v : ℝ) - u) :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hS_tendsto).abs
      (by
        have hdiv : Tendsto (fun N : ℕ ↦ ((v : ℝ) - u) / (N + 1 : ℕ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa only [mul_zero, zero_add] using (hdiv.const_mul K_bnd).add
          (tendsto_const_nhds (x := ε * C ^ 2 * ((v : ℝ) - u))))
      (.of_forall hstep_sum)
  have hε_le : ε * C ^ 2 * ((v : ℝ) - u) ≤ ε₀ := by
    dsimp only [ε]; rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith

private lemma simpleGains_piecewise_const {ℱ : Filtration ℝ≥0 mΩ} (W : ℝ≥0 → Ω → ℝ)
    {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {C : ℝ}
    (hτ : StrictMonoOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (hb : ∀ j < n, ∀ ω, ‖a j ω‖ ≤ C)
    {s t : ℝ≥0} (hst : s ≤ t) (k : ℕ) (hk : k ≤ n) :
    let v : ℕ → ℝ≥0 := fun j ↦ if j ≤ n then min t (max s (τ j)) else t
    let ξ : Ω → ℝ := if _ : k < n then a k else 0
    s ≤ v k ∧ v k ≤ v (k + 1) ∧ v (k + 1) ≤ t ∧
    (v k < v (k + 1) →
      StronglyMeasurable[ℱ (v k)] ξ ∧ (∀ ω, |ξ ω| ≤ max C 0) ∧
      (∀ r ∈ Icc (v k) (v (k + 1)), ∀ ω,
        simpleGains τ n a W r ω - simpleGains τ n a W (v k) ω = ξ ω * (W r ω - W (v k) ω)) ∧
      (∀ r ∈ Ioc (v k) (v (k + 1)), ∀ ω, simpleHolding τ n a r ω = ξ ω)) := by
  intro v ξ
  have hτm := hτ.monotoneOn
  have hvs : ∀ j, s ≤ v j := fun j ↦ by
    dsimp only [v]; split_ifs <;> [exact le_min hst (le_max_left _ _); exact hst]
  have hvt : ∀ j, v j ≤ t := fun j ↦ by
    dsimp only [v]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hv_step : v k ≤ v (k + 1) := by
    dsimp only [v]; simp only [hk, ↓reduceIte]; split_ifs with hk1
    · exact min_le_min_left t (max_le_max_left s (hτm (by simp [hk]) (by simp [hk1]) k.le_succ))
    · exact min_le_left _ _
  refine ⟨hvs k, hv_step, hvt (k + 1), fun hlt ↦ ?_⟩
  have hτk : τ k ≤ v k := by
    have hlt_t : min t (max s (τ k)) < t := by simpa [v, hk] using hlt.trans_le (hvt (k + 1))
    rw [show v k = max s (τ k) by
      simp only [v, hk, ↓reduceIte]
      exact min_eq_right ((min_lt_iff.mp hlt_t).resolve_left (lt_irrefl t)).le]
    exact le_max_right _ _
  by_cases hkn : k < n
  · have hvk1 : v (k + 1) ≤ τ (k + 1) := by
      have hk1 : k + 1 ≤ n := Nat.succ_le_of_lt hkn
      have hgt : s < τ (k + 1) := by
        by_contra hle
        exact ((hvs k).trans_lt hlt).ne'
          (by simp only [v, hk1, ↓reduceIte, max_eq_left (not_lt.mp hle), min_eq_right hst])
      simp only [v, hk1, ↓reduceIte, max_eq_right hgt.le]; exact min_le_right _ _
    refine ⟨by simpa [ξ, hkn] using (ha k hkn).mono (ℱ.mono hτk),
      fun ω ↦ by simpa [ξ, hkn, Real.norm_eq_abs] using (hb k hkn ω).trans (le_max_left C 0),
      fun r hr ω ↦ ?_, fun r hr ω ↦ ?_⟩
    · simp only [ξ, hkn, ↓reduceDIte, simpleGains_def, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k]
      · rw [min_eq_right (hr.2.trans hvk1), min_eq_left (hτk.trans hr.1),
          min_eq_right (hlt.le.trans hvk1), min_eq_left hτk]; ring
      · intro j hj hne; have hj' := Finset.mem_range.mp hj
        rcases hne.lt_or_gt with hjk | hkj
        · have h1 := (hτm (by simp [Nat.succ_le_of_lt hj']) (by simp [hk])
            (Nat.succ_le_of_lt hjk)).trans hτk
          have h0 := (hτm (by simp [hj'.le]) (by simp [Nat.succ_le_of_lt hj']) j.le_succ).trans h1
          rw [min_eq_left (h1.trans hr.1), min_eq_left (h0.trans hr.1), min_eq_left h1,
            min_eq_left h0, sub_self]
        · have h0 := hvk1.trans
            (hτm (by simp [Nat.succ_le_of_lt hkn]) (by simp [hj'.le]) (Nat.succ_le_of_lt hkj))
          have h1 := h0.trans (hτm (by simp [hj'.le]) (by simp [Nat.succ_le_of_lt hj']) j.le_succ)
          rw [min_eq_right (hr.2.trans h1), min_eq_right (hr.2.trans h0),
            min_eq_right (hlt.le.trans h1), min_eq_right (hlt.le.trans h0)]; ring
      · intro h; exact absurd (Finset.mem_range.mpr hkn) h
    · simp only [ξ, hkn, ↓reduceDIte, simpleHolding_def]
      rw [Finset.sum_eq_single k]
      · exact Set.indicator_of_mem
          (show r ∈ Ioc (τ k) (τ (k + 1)) from ⟨hτk.trans_lt hr.1, hr.2.trans hvk1⟩) _
      · intro j hj hne
        refine Set.indicator_of_notMem (fun hm ↦ ?_) _; have hj' := Finset.mem_range.mp hj
        rcases hne.lt_or_gt with hjk | hkj
        · exact (hm.2.trans ((hτm (by simp [Nat.succ_le_of_lt hj']) (by simp [hk])
            (Nat.succ_le_of_lt hjk)).trans hτk)).not_gt hr.1
        · exact (hr.2.trans (hvk1.trans (hτm (by simp [Nat.succ_le_of_lt hkn])
            (by simp [hj'.le]) (Nat.succ_le_of_lt hkj)))).not_gt hm.1
      · intro h; exact absurd (Finset.mem_range.mpr hkn) h
  · have hkn_eq : k = n := le_antisymm hk (not_lt.mp hkn)
    refine ⟨by simp only [ξ, hkn, ↓reduceDIte]; exact stronglyMeasurable_const,
      fun _ ↦ by simp [ξ, hkn], fun r hr ω ↦ ?_, fun r hr ω ↦ ?_⟩
    · simp only [ξ, hkn, ↓reduceDIte, Pi.zero_apply, zero_mul, simpleGains_def,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j hj ↦ ?_; have hj' := Finset.mem_range.mp hj
      have h1 := (hτm (by simp [Nat.succ_le_of_lt hj']) (by simp [hk])
        (hkn_eq ▸ Nat.succ_le_of_lt hj')).trans hτk
      have h0 := (hτm (by simp [hj'.le]) (by simp [Nat.succ_le_of_lt hj']) j.le_succ).trans h1
      rw [min_eq_left (h1.trans hr.1), min_eq_left (h0.trans hr.1), min_eq_left h1, min_eq_left h0,
        sub_self]
    · simp only [ξ, hkn, ↓reduceDIte, Pi.zero_apply, simpleHolding_def]
      refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hm ↦ ?_) _
      have hj' := Finset.mem_range.mp hj
      exact (hm.2.trans ((hτm (by simp [Nat.succ_le_of_lt hj']) (by simp [hk])
        (hkn_eq ▸ Nat.succ_le_of_lt hj')).trans hτk)).not_gt hr.1

private lemma tendsto_integral_sq_sub_of_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ m, MemLp (f m) 2 μ) (hg : MemLp g 2 μ)
    (hlim : Tendsto (fun m ↦ eLpNorm (fun x ↦ f m x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, |f m x ^ 2 - g x ^ 2| ∂μ) atTop (𝓝 0) := by
  have hsq_lim : Tendsto (fun m ↦ ∫ x, (f m x - g x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h : Tendsto (fun m ↦ (eLpNorm (fun x ↦ f m x - g x) 2 μ).toReal ^ 2) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((continuous_pow 2).tendsto 0).comp ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim)
    exact h.congr fun m ↦ (integral_sq_eq_eLpNorm_toReal_sq ((hf m).sub hg)).symm
  rw [Metric.tendsto_atTop]; intro ε hε
  set G := ∫ x, g x ^ 2 ∂μ
  have hG_nn : 0 ≤ G := integral_nonneg fun _ ↦ sq_nonneg _
  set c : ℝ := max 1 (8 * (G + 1) / ε)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  have h4c : (4 / c ^ 2) * G < ε / 2 := by
    have h1 : 8 * (G + 1) ≤ c * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
    have h2 : c ≤ c ^ 2 := by nlinarith [le_max_left (1 : ℝ) (8 * (G + 1) / ε)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc2_pos]; nlinarith
  set K : ℝ := c ^ 2 / 2 + 1 / c ^ 2
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hsq_lim (ε / (2 * K)) (by positivity)
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hpt : ∀ x, |f m x ^ 2 - g x ^ 2| ≤
      K * (f m x - g x) ^ 2 + (4 / c ^ 2) * g x ^ 2 := fun x ↦ by
    have h1 : |f m x ^ 2 - g x ^ 2| = |f m x - g x| * |f m x + g x| := by
      rw [← abs_mul]; congr 1; ring
    have h0 : (c * |f m x - g x| - |f m x + g x| / c) ^ 2 = c ^ 2 * (f m x - g x) ^ 2 -
        2 * (|f m x - g x| * |f m x + g x|) + (f m x + g x) ^ 2 / c ^ 2 := by
      rw [sub_sq, mul_pow, div_pow, sq_abs, sq_abs]; field_simp
    have hdiv := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (f m x - 3 * g x)] :
      (f m x + g x) ^ 2 ≤ 2 * (f m x - g x) ^ 2 + 8 * g x ^ 2) hc2_pos.le
    rw [h1]; dsimp only [K]
    linarith [sq_nonneg (c * |f m x - g x| - |f m x + g x| / c), h0,
      show (2 * (f m x - g x) ^ 2 + 8 * g x ^ 2) / c ^ 2 =
        2 * (1 / c ^ 2) * (f m x - g x) ^ 2 + 2 * (4 / c ^ 2) * g x ^ 2 by ring,
      show (c ^ 2 / 2 + 1 / c ^ 2) * (f m x - g x) ^ 2 =
        (1 / 2 : ℝ) * (c ^ 2 * (f m x - g x) ^ 2 + 2 * (1 / c ^ 2) * (f m x - g x) ^ 2) by ring]
  have hi_l : Integrable (fun x ↦ |f m x ^ 2 - g x ^ 2|) μ :=
    ((hf m).integrable_sq.sub hg.integrable_sq).abs
  have hi_r1 : Integrable (fun x ↦ K * (f m x - g x) ^ 2) μ :=
    ((hf m).sub hg).integrable_sq.const_mul K
  have hi_r2 : Integrable (fun x ↦ (4 / c ^ 2) * g x ^ 2) μ :=
    hg.integrable_sq.const_mul (4 / c ^ 2)
  have hint_le := integral_mono hi_l (hi_r1.add hi_r2) hpt
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_add hi_r1 hi_r2, integral_const_mul, integral_const_mul] at hint_le
  have hlt := hM m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
  have hKpos : 0 < K := by positivity
  have hKlt : K * ∫ x, (f m x - g x) ^ 2 ∂μ < ε / 2 := by
    have := mul_lt_mul_of_pos_left hlt hKpos
    rwa [show K * (ε / (2 * K)) = ε / 2 by field_simp [hKpos.ne']] at this
  linarith

private lemma setIntegral_ito_core {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsL2ItoProcess ℱ W P X μ σ)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {F Ft Fx Fxx : ℝ → ℝ → ℝ} (spec : ItoCoreSpec s t F Ft Fx Fxx) :
    (∫ ω in A, F (t : ℝ) (X t ω) ∂P) - (∫ ω in A, F (s : ℝ) (X s ω) ∂P) =
      ∫ r in (s : ℝ)..(t : ℝ),
        ∫ ω in A, (Ft r (X r.toNNReal ω) + Fx r (X r.toNNReal ω) * μ r.toNNReal ω +
          (1 / 2 : ℝ) * Fxx r (X r.toNNReal ω) * σ r.toNNReal ω ^ 2) ∂P := by
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨I, hI, hrep⟩ := hX.exists_itoIntegral
  obtain ⟨_, hI_mem, _, _⟩ := properties_of_isItoIntegral_brownianIntegrable
    hX.isFilteredPreBrownian hX.ae_continuous_W hX.brownianIntegrable_diff hI
  obtain ⟨n, τ, a, C, hτ0, hτ, ha, hb, hK_lim, hG_unif⟩ :=
    exists_bounded_simpleGains_approx_of_isItoIntegral
      hX.isFilteredPreBrownian hX.ae_continuous_W hX.brownianIntegrable_diff hI
  let K : ℕ → ℝ≥0 → Ω → ℝ := fun m ↦ simpleHolding (τ m) (n m) (a m)
  let G : ℕ → ℝ≥0 → Ω → ℝ := fun m ↦ simpleGains (τ m) (n m) (a m) W
  let Y : ℕ → ℝ≥0 → Ω → ℝ := fun m r ω ↦ X 0 ω + (∫ z in (0 : ℝ)..(r : ℝ), μ z.toNNReal ω) + G m r ω
  set μ_st : Measure (ℝ≥0 × Ω) := ((timeMeasure t).restrict (Ioc s t)).prod (P.restrict A)
  have hK_bi : ∀ m, BrownianIntegrable ℱ P (K m) := fun m ↦
    ⟨isStronglyPredictable_simpleHolding (ha m), fun T ↦
      MemLp.of_bound ((isStronglyPredictable_simpleHolding (ha m)).mono
        ℱ.predictable_le_prod).aestronglyMeasurable ((n m : ℝ) * max (C m) 0) (.of_forall fun p ↦ by
          simp only [Function.uncurry, K, simpleHolding_def]
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
          by_cases hm : p.1 ∈ Ioc (τ m j) (τ m (j + 1))
          · rw [Set.indicator_of_mem hm]
            exact (hb m j (Finset.mem_range.mp hj) p.2).trans (le_max_left _ _)
          · rw [Set.indicator_of_notMem hm, norm_zero]; exact le_max_right _ _)⟩
  have hG_ito : ∀ m, IsItoIntegral ℱ P W (K m) (G m) := fun m ↦
    ⟨isStronglyPredictable_simpleHolding (ha m),
      hX.ae_continuous_W.mono fun _ hω ↦ continuous_simpleGains hω,
      fun _ ↦ ⟨fun _ ↦ n m, fun _ ↦ τ m, fun _ ↦ a m, fun _ ↦ (hτ m).monotoneOn, fun _ ↦ ha m,
        fun _ hε ↦ by simp [K, hε.not_ge], fun _ hε ↦ by simp [G, hε.not_ge]⟩⟩
  have hG_mem : ∀ m r, MemLp (G m r) 2 P := fun m r ↦
    (properties_of_isItoIntegral_brownianIntegrable hX.isFilteredPreBrownian hX.ae_continuous_W
      (hK_bi m) (hG_ito m)).2.1 r
  have hY_adp : ∀ m, StronglyAdapted ℱ (Y m) := fun m r ↦ by
    have hdrift := hX.brownianIntegrable_drift.isStronglyPredictable.isStronglyProgressive
    refine (((hX.isStronglyPredictable_X.stronglyAdapted 0).mono (ℱ.mono bot_le)).add
      (hdrift.stronglyAdapted_timeIntegral r)).add ?_
    rw [show G m r = fun ω ↦ ∑ j ∈ Finset.range (n m),
        a m j ω * (W (min (τ m (j + 1)) r) ω - W (min (τ m j) r) ω) from
      funext fun ω ↦ simpleGains_def _ _ _ _ _ _]
    refine Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_
    by_cases hle : τ m j ≤ r
    · have hWa : ∀ q, StronglyMeasurable[ℱ r] (W (min q r)) := fun q ↦
        (hX.isFilteredPreBrownian.adapted _).stronglyMeasurable.mono (ℱ.mono (min_le_right _ _))
      exact ((ha m j (Finset.mem_range.mp hj)).mono (ℱ.mono hle)).mul ((hWa _).sub (hWa _))
    · have hle1 := (hτ m).monotoneOn (by simp [(Finset.mem_range.mp hj).le])
        (by simp [Nat.succ_le_of_lt (Finset.mem_range.mp hj)]) j.le_succ
      rw [show (fun ω ↦ a m j ω * (W (min (τ m (j + 1)) r) ω - W (min (τ m j) r) ω)) = 0 by
        ext ω; rw [min_eq_right ((not_le.mp hle).le.trans hle1), min_eq_right (not_le.mp hle).le,
          sub_self, mul_zero]; rfl]
      exact stronglyMeasurable_const
  have hY_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun r ↦ Y m r ω) := fun m ↦ by
    filter_upwards [hX.ae_continuous_W, hX.ae_continuous_X, hrep,
      hI.ae_continuous] with ω hWω hXω hr hIω
    rw [show (fun r ↦ Y m r ω) = fun r ↦ X r ω + (G m r ω - I r ω) from
      funext fun r ↦ by dsimp only [Y]; linarith [hr r]]
    exact hXω.add ((continuous_simpleGains hWω).sub hIω)
  have hY_mem : ∀ m r, MemLp (Y m r) 2 P := fun m r ↦
    ((hX.memLp_eval r).add ((hG_mem m r).sub (hI_mem r))).ae_eq
      (hrep.mono fun ω hω ↦ show X r ω + (G m r ω - I r ω) = Y m r ω by
        dsimp only [Y]; linarith [hω r])
  have hint_m : ∀ m {H}, BrownianIntegrable ℱ P H →
      Integrable (fun p : ℝ≥0 × Ω ↦ Ft (p.1 : ℝ) (Y m p.1 p.2) +
        Fx (p.1 : ℝ) (Y m p.1 p.2) * μ p.1 p.2) μ_st ∧
      Integrable (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2) * H p.1 p.2 ^ 2)
        μ_st := fun m _ hH ↦
    integrable_Ft_Fx_Fxx hst spec (hY_adp m) (hY_cont m) hX.brownianIntegrable_drift hH
  have hmono : μ_st ≤ (timeMeasure t).prod P :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hY_eq_m : ∀ m, (∫ ω in A, F (t : ℝ) (Y m t ω) ∂P) - (∫ ω in A, F (s : ℝ) (Y m s ω) ∂P) =
      ∫ p, (Ft (p.1 : ℝ) (Y m p.1 p.2) + Fx (p.1 : ℝ) (Y m p.1 p.2) * μ p.1 p.2 +
        (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2) * K m p.1 p.2 ^ 2) ∂μ_st := by
    intro m
    let v : ℕ → ℝ≥0 := fun k ↦ if k ≤ n m then min t (max s (τ m k)) else t
    have hv0 : v 0 = s := by simp [v, hτ0 m, hst]
    have hvn : v (n m + 1) = t := by simp [v]
    have hpiece : ∀ k ∈ Finset.range (n m + 1),
        (∫ ω in A, F (v (k + 1) : ℝ) (Y m (v (k + 1)) ω) ∂P) -
          (∫ ω in A, F (v k : ℝ) (Y m (v k) ω) ∂P) =
        ∫ p, (Ft (p.1 : ℝ) (Y m p.1 p.2) + Fx (p.1 : ℝ) (Y m p.1 p.2) * μ p.1 p.2 +
          (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2) * K m p.1 p.2 ^ 2)
          ∂(((timeMeasure t).restrict (Ioc (v k) (v (k + 1)))).prod (P.restrict A)) := by
      intro k hk
      obtain ⟨hsk, hkk1, hk1t, hstrict⟩ := simpleGains_piecewise_const W (hτ m) (ha m) (hb m) hst k
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rcases eq_or_lt_of_le hkk1 with heq | hlt
      · change v k = v (k + 1) at heq; simp [heq]
      obtain ⟨hξ_sm, hξ_bdd, hG_inc, hK_eq⟩ := hstrict hlt
      have hY_inc : ∀ᵐ ω ∂P, ∀ r ∈ Icc (v k) (v (k + 1)),
          Y m r ω = Y m (v k) ω + (∫ z in (v k : ℝ)..(r : ℝ), μ z.toNNReal ω) +
            (if _ : k < n m then a m k else 0) ω * (W r ω - W (v k) ω) := by
        filter_upwards [bi_ae_ii hX.brownianIntegrable_drift] with ω hi r hr
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (by simpa only [NNReal.coe_zero] using hi 0 (v k) bot_le) (hi (v k) r hr.1)
        have hG1 := hG_inc r hr ω; dsimp only [Y, G]; linarith
      rw [setIntegral_ito_const_coeff hX.isFilteredPreBrownian hX.ae_continuous_W
        hX.brownianIntegrable_drift (hY_adp m) (hY_cont m) (hY_mem m) hsk hkk1 hk1t hA
        (le_max_right _ _) hξ_sm hξ_bdd hY_inc spec]
      exact integral_congr_ae ((ae_fst_mem measurableSet_Ioc).mono fun p hp ↦ by
        dsimp only [K]; rw [hK_eq p.1 hp p.2])
    have hv_mono : MonotoneOn v (Set.Iic (n m + 1)) := fun i _ j hj hij ↦ by
      induction hij with
      | refl => exact le_rfl
      | @step d _ ih =>
        have hd : d ≤ n m := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Nat.lt_succ_self d) hj)
        exact (ih (by simp [hd.trans (Nat.le_succ _)])).trans
          (simpleGains_piecewise_const W (hτ m) (ha m) (hb m) hst d hd).2.1
    have hμ_sum : μ_st = Measure.sum fun k : {k // k ∈ Finset.range (n m + 1)} ↦
        ((timeMeasure t).restrict (Ioc (v k.val) (v (k.val + 1)))).prod (P.restrict A) :=
      prod_restrict_biUnion_eq (T := fun k ↦ Ioc (v k) (v (k + 1))) (by
        ext r; simp only [Set.mem_Ioc, mem_iUnion, Finset.mem_range]; constructor
        · intro ⟨hsr, hrt⟩; classical
          have hex : ∃ k ≤ n m + 1, r ≤ v k := ⟨n m + 1, le_rfl, hvn.symm ▸ hrt⟩
          set k0 := Nat.find hex
          have hk0 : k0 ≤ n m + 1 ∧ r ≤ v k0 := Nat.find_spec hex
          have hk0_pos : 0 < k0 := by
            by_contra h0; rw [Nat.eq_zero_of_not_pos h0, hv0] at hk0; exact hsr.not_ge hk0.2
          refine ⟨k0 - 1, by omega, ?_, by simpa [Nat.sub_add_cancel hk0_pos] using hk0.2⟩
          have hnot := Nat.find_min hex (Nat.sub_lt hk0_pos zero_lt_one)
          push Not at hnot; exact hnot (by omega)
        · rintro ⟨k, hk, h1, h2⟩
          obtain ⟨hsk, _, hk1t, _⟩ := simpleGains_piecewise_const W (hτ m) (ha m) (hb m) hst k
            (Nat.lt_succ_iff.mp hk)
          exact ⟨hsk.trans_lt h1, h2.trans hk1t⟩)
        (fun _ ↦ measurableSet_Ioc) (fun i hi j hj hne ↦ by
          rcases hne.lt_or_gt with hij | hji
          · exact Set.disjoint_left.mpr fun r h1 h2 ↦
              (h1.2.trans (hv_mono (by simp [Nat.succ_le_of_lt (Finset.mem_range.mp hi)])
                (by simp [(Finset.mem_range.mp hj).le]) (Nat.succ_le_of_lt hij))).not_gt h2.1
          · exact Set.disjoint_left.mpr fun r h1 h2 ↦
              (h2.2.trans (hv_mono (by simp [Nat.succ_le_of_lt (Finset.mem_range.mp hj)])
                (by simp [(Finset.mem_range.mp hi).le]) (Nat.succ_le_of_lt hji))).not_gt h1.1)
    have ⟨hi1, hi2⟩ := hint_m m (hK_bi m)
    rw [show (∫ ω in A, F (t : ℝ) (Y m t ω) ∂P) - (∫ ω in A, F (s : ℝ) (Y m s ω) ∂P) =
        ∑ k ∈ Finset.range (n m + 1), ((∫ ω in A, F (v (k + 1) : ℝ) (Y m (v (k + 1)) ω) ∂P) -
          (∫ ω in A, F (v k : ℝ) (Y m (v k) ω) ∂P)) by
      rw [Finset.sum_range_sub (fun k ↦ ∫ ω in A, F (v k : ℝ) (Y m (v k) ω) ∂P) (n m + 1),
        hvn, hv0], Finset.sum_congr rfl hpiece]
    conv_rhs => rw [hμ_sum]
    rw [integral_sum_measure (by rw [← hμ_sum]; exact hi1.add hi2), tsum_fintype,
      Finset.univ_eq_attach]
    exact (Finset.sum_attach (Finset.range (n m + 1)) _).symm
  have hLHS_lim : ∀ u ∈ Icc s t, Tendsto (fun m ↦ ∫ ω in A, F (u : ℝ) (Y m u ω) ∂P) atTop
      (𝓝 (∫ ω in A, F (u : ℝ) (X u ω) ∂P)) := by
    intro u hu
    have hum : (u : ℝ) ∈ Icc (s : ℝ) t := ⟨NNReal.coe_le_coe.mpr hu.1, NNReal.coe_le_coe.mpr hu.2⟩
    have hL2_0 : Tendsto (fun m ↦ ∫ ω, (G m u ω - I u ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have h1 : ∀ m, ∫ ω, (G m u ω - I u ω) ^ 2 ∂P = (eLpNorm (fun p ↦ K m p.1 p.2 - σ p.1 p.2) 2
          ((timeMeasure u).prod P)).toReal ^ 2 := fun m ↦
        ((properties_of_isItoIntegral_brownianIntegrable hX.isFilteredPreBrownian hX.ae_continuous_W
          (bi_sub (hK_bi m) hX.brownianIntegrable_diff)
          ((hG_ito m).sub hI)).2.2.1 u).trans
          (integral_sq_eq_eLpNorm_toReal_sq ((bi_memLp_tm (hK_bi m) u).sub
            (bi_memLp_tm hX.brownianIntegrable_diff u)))
      simp_rw [h1]
      simpa [Function.comp_def, K] using ((continuous_pow 2).tendsto 0).comp
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hK_lim u))
    have hL1_0 : Tendsto (fun m ↦ ∫ ω, |G m u ω - I u ω| ∂P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (Real.continuous_sqrt.tendsto 0).comp hL2_0)
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun m ↦ ?_
      rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      set c := ∫ ω, |G m u ω - I u ω| ∂P
      have hGI := (hG_mem m u).sub (hI_mem u)
      have hGI2 : Integrable (fun ω ↦ (G m u ω - I u ω) ^ 2) P := hGI.integrable_sq
      have hGI1 : Integrable (fun ω ↦ |G m u ω - I u ω|) P := (hGI.integrable one_le_two).abs
      have hGI_sub : Integrable (fun ω ↦ (G m u ω - I u ω) ^ 2 - 2 * c * |G m u ω - I u ω|) P :=
        hGI2.sub (hGI1.const_mul (2 * c))
      have hnn : 0 ≤ ∫ ω, (|G m u ω - I u ω| - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      rw [show (fun ω ↦ (|G m u ω - I u ω| - c) ^ 2) =
          fun ω ↦ ((G m u ω - I u ω) ^ 2 - 2 * c * |G m u ω - I u ω|) + c ^ 2
        by ext ω; rw [sub_sq, sq_abs]; ring,
        integral_add hGI_sub (integrable_const _), integral_sub hGI2 (hGI1.const_mul (2 * c)),
        integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
      nlinarith
    have hFX_i := integrable_of_lip_memLp (continuous_slice spec.hF_cont hum)
      (spec.hF_zero _ hum) (spec.hF_lip _ hum) (hX.memLp_eval u)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' (.of_forall fun m ↦ ?_)
      (by simpa using hL1_0.const_mul spec.M₁))
    have hFY_i := integrable_of_lip_memLp (continuous_slice spec.hF_cont hum)
      (spec.hF_zero _ hum) (spec.hF_lip _ hum) (hY_mem m u)
    have hsub_i : Integrable (fun ω ↦ F (u : ℝ) (Y m u ω) - F (u : ℝ) (X u ω)) P :=
      hFY_i.sub hFX_i
    have hGI1 : Integrable (fun ω ↦ spec.M₁ * |G m u ω - I u ω|) P :=
      (((hG_mem m u).sub (hI_mem u)).integrable one_le_two).abs.const_mul spec.M₁
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs,
      ← integral_sub hFY_i.integrableOn hFX_i.integrableOn]
    exact abs_integral_le_integral_abs.trans
      ((setIntegral_le_integral hsub_i.abs (.of_forall fun _ ↦ abs_nonneg _)).trans
        ((integral_mono_ae hsub_i.abs hGI1 (hrep.mono fun ω hω ↦ by
          have heq : Y m u ω - X u ω = G m u ω - I u ω := by dsimp only [Y]; linarith [hω u]
          simpa only [heq] using spec.hF_lip _ hum (X u ω) (Y m u ω))).trans_eq
          (integral_const_mul _ _)))
  have hY_ae_lim : ∀ᵐ p ∂μ_st, Tendsto (fun m ↦ Y m p.1 p.2) atTop (𝓝 (X p.1 p.2)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge t
    filter_upwards [ae_fst_mem measurableSet_Ioc, ae_snd_of_ae hrep,
      ae_snd_of_ae hG_unif] with p hp hωr hωu
    rw [hωr p.1]
    exact tendsto_const_nhds.add ((hωu N).tendsto_at ⟨bot_le, hp.2.trans hN⟩)
  have hμ_i : Integrable (Function.uncurry μ) μ_st :=
    ((bi_memLp_tm hX.brownianIntegrable_drift t).integrable one_le_two).mono_measure hmono
  have hσ2_i : Integrable (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 ^ 2) μ_st :=
    ((bi_memLp_tm hX.brownianIntegrable_diff t).integrable_sq).mono_measure hmono
  have h1_lim : Tendsto (fun m ↦ ∫ p, (Ft (p.1 : ℝ) (Y m p.1 p.2) +
      Fx (p.1 : ℝ) (Y m p.1 p.2) * μ p.1 p.2) ∂μ_st) atTop
      (𝓝 (∫ p, (Ft (p.1 : ℝ) (X p.1 p.2) + Fx (p.1 : ℝ) (X p.1 p.2) * μ p.1 p.2) ∂μ_st)) :=
    tendsto_integral_of_dominated_convergence (fun p ↦ spec.M_t + spec.M₁ * |μ p.1 p.2|)
      (fun m ↦ (hint_m m (hK_bi m)).1.aestronglyMeasurable)
      ((integrable_const _).add (hμ_i.abs.const_mul _))
      (fun m ↦ (ae_fst_mem measurableSet_Ioc).mono fun p hp ↦ by
        have hpm : (p.1 : ℝ) ∈ Icc (s : ℝ) t :=
          ⟨NNReal.coe_le_coe.mpr hp.1.le, NNReal.coe_le_coe.mpr hp.2⟩
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add (spec.hFt_bdd _ hpm _) (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (spec.hFx_bdd _ hpm _) (abs_nonneg _))))
      (by filter_upwards [ae_fst_mem measurableSet_Ioc, hY_ae_lim] with p hp hlim
          have hpm : (p.1 : ℝ) ∈ Icc (s : ℝ) t :=
            ⟨NNReal.coe_le_coe.mpr hp.1.le, NNReal.coe_le_coe.mpr hp.2⟩
          exact (((continuous_slice spec.hFt_cont hpm).tendsto _).comp hlim).add
            ((((continuous_slice spec.hFx_cont hpm).tendsto _).comp hlim).mul_const _))
  have h2_lim : Tendsto (fun m ↦ ∫ p,
      (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2) * K m p.1 p.2 ^ 2 ∂μ_st) atTop
      (𝓝 (∫ p, (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (X p.1 p.2) * σ p.1 p.2 ^ 2 ∂μ_st)) := by
    have hA_lim : Tendsto (fun m ↦ ∫ p,
        (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2) * σ p.1 p.2 ^ 2 ∂μ_st) atTop
        (𝓝 (∫ p, (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (X p.1 p.2) * σ p.1 p.2 ^ 2 ∂μ_st)) :=
      tendsto_integral_of_dominated_convergence (fun p ↦ (1 / 2 : ℝ) * spec.M₂ * σ p.1 p.2 ^ 2)
        (fun m ↦ (hint_m m hX.brownianIntegrable_diff).2.aestronglyMeasurable)
        (hσ2_i.const_mul _)
        (fun m ↦ (ae_fst_mem measurableSet_Ioc).mono fun p hp ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (sq_nonneg (σ p.1 p.2))]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (spec.hFxx_bdd _ ⟨NNReal.coe_le_coe.mpr hp.1.le,
              NNReal.coe_le_coe.mpr hp.2⟩ _) (by norm_num)) (sq_nonneg _))
        (by filter_upwards [ae_fst_mem measurableSet_Ioc, hY_ae_lim] with p hp hlim
            exact ((((continuous_slice spec.hFxx_cont ⟨NNReal.coe_le_coe.mpr hp.1.le,
              NNReal.coe_le_coe.mpr hp.2⟩).tendsto _).comp hlim).const_mul _).mul_const _)
    have hB_lim : Tendsto (fun m ↦ (∫ p,
        (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2) * K m p.1 p.2 ^ 2 ∂μ_st) -
        ∫ p, (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2) * σ p.1 p.2 ^ 2 ∂μ_st) atTop (𝓝 0) := by
      have hKsq : Tendsto (fun m ↦ ((1 / 2 : ℝ) * spec.M₂) *
          ∫ p, |K m p.1 p.2 ^ 2 - σ p.1 p.2 ^ 2| ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.uncurry] using (tendsto_integral_sq_sub_of_eLpNorm
          (fun m ↦ bi_memLp_tm (hK_bi m) t) (bi_memLp_tm hX.brownianIntegrable_diff t)
          (hK_lim t)).const_mul ((1 / 2 : ℝ) * spec.M₂)
      refine squeeze_zero_norm' (.of_forall fun m ↦ ?_) hKsq
      have hiK := (hint_m m (hK_bi m)).2
      have hiσ := (hint_m m hX.brownianIntegrable_diff).2
      have hdi : Integrable (fun p : ℝ≥0 × Ω ↦ |K m p.1 p.2 ^ 2 - σ p.1 p.2 ^ 2|)
          ((timeMeasure t).prod P) :=
        ((bi_memLp_tm (hK_bi m) t).integrable_sq.sub
          (bi_memLp_tm hX.brownianIntegrable_diff t).integrable_sq).abs
      rw [Real.norm_eq_abs, ← integral_sub hiK hiσ]
      calc |∫ p, ((1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2) * K m p.1 p.2 ^ 2 -
            (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2) * σ p.1 p.2 ^ 2) ∂μ_st|
          ≤ ∫ p, ((1 / 2 : ℝ) * spec.M₂) * |K m p.1 p.2 ^ 2 - σ p.1 p.2 ^ 2| ∂μ_st :=
            abs_integral_le_integral_abs.trans (integral_mono_ae (hiK.sub hiσ).abs
              ((hdi.mono_measure hmono).const_mul _)
              ((ae_fst_mem measurableSet_Ioc).mono fun p hp ↦ by
                dsimp only
                rw [show (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2) * K m p.1 p.2 ^ 2 -
                  (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2) * σ p.1 p.2 ^ 2 =
                  ((1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2)) *
                    (K m p.1 p.2 ^ 2 - σ p.1 p.2 ^ 2) by ring,
                  abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (spec.hFxx_bdd _ ⟨NNReal.coe_le_coe.mpr hp.1.le,
                    NNReal.coe_le_coe.mpr hp.2⟩ _) (by norm_num)) (abs_nonneg _)))
        _ ≤ ((1 / 2 : ℝ) * spec.M₂) * ∫ p, |K m p.1 p.2 ^ 2 -
            σ p.1 p.2 ^ 2| ∂((timeMeasure t).prod P) := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left
              (integral_mono_measure hmono (.of_forall fun _ ↦ abs_nonneg _) hdi)
              (mul_nonneg (by norm_num) spec.hM₂_nn)
    simpa using hB_lim.add hA_lim
  have ⟨hX1, hX2⟩ := integrable_Ft_Fx_Fxx (A := A) hst spec
    hX.isStronglyPredictable_X.stronglyAdapted hX.ae_continuous_X
    hX.brownianIntegrable_drift hX.brownianIntegrable_diff
  have hRHS_lim : Tendsto (fun m ↦ ∫ p, (Ft (p.1 : ℝ) (Y m p.1 p.2) +
      Fx (p.1 : ℝ) (Y m p.1 p.2) * μ p.1 p.2 +
      (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (Y m p.1 p.2) * K m p.1 p.2 ^ 2) ∂μ_st) atTop
      (𝓝 (∫ p, (Ft (p.1 : ℝ) (X p.1 p.2) + Fx (p.1 : ℝ) (X p.1 p.2) * μ p.1 p.2 +
        (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (X p.1 p.2) * σ p.1 p.2 ^ 2) ∂μ_st)) := by
    have hsum := h1_lim.add h2_lim; rw [← integral_add hX1 hX2] at hsum
    exact hsum.congr fun m ↦ (integral_add (hint_m m (hK_bi m)).1 (hint_m m (hK_bi m)).2).symm
  have hprod_eq := tendsto_nhds_unique ((hLHS_lim t ⟨hst, le_rfl⟩).sub (hLHS_lim s ⟨le_rfl, hst⟩))
    (hRHS_lim.congr fun m ↦ (hY_eq_m m).symm)
  have hX12 : Integrable (fun p : ℝ≥0 × Ω ↦ Ft (p.1 : ℝ) (X p.1 p.2) +
      Fx (p.1 : ℝ) (X p.1 p.2) * μ p.1 p.2 +
      (1 / 2 : ℝ) * Fxx (p.1 : ℝ) (X p.1 p.2) * σ p.1 p.2 ^ 2) μ_st := hX1.add hX2
  rw [hprod_eq, integral_prod _ hX12, integral_timeMeasure_restrict_Ioc hst le_rfl]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  have hr_nn : 0 ≤ r := (NNReal.coe_nonneg s).trans
    (by rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hst)] at hr; exact hr.1)
  simp only [Real.coe_toNNReal r hr_nn]

end ItoFormulaEngine

/-! ### 2. Spatial $C^2$ and space-time Itô formulas -/

section ItoFormulas

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma taylor_second_bound_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x y : ℝ) :
    ∃ c : ℝ, |c - x| ≤ |y - x| ∧
      |f y - f x - deriv f x * (y - x) - (1 / 2 : ℝ) * deriv (deriv f) x * (y - x) ^ 2| ≤
        |deriv (deriv f) c - deriv (deriv f) x| * (y - x) ^ 2 := by
  have hd1 := hf.differentiable (by norm_num)
  have hd2 := hf.differentiable_deriv_two
  set g : ℝ → ℝ :=
    fun u ↦ f u - f x - deriv f x * (u - x) - (1 / 2 : ℝ) * deriv (deriv f) x * (u - x) ^ 2
  set g' : ℝ → ℝ := fun u ↦ deriv f u - deriv f x - deriv (deriv f) x * (u - x)
  have hgd : ∀ u, HasDerivAt g (g' u) u := fun u ↦ by
    have h1 := ((hd1 u).hasDerivAt.sub_const (f x)).sub
      (((hasDerivAt_id u).sub_const x).const_mul (deriv f x))
    have h2 := (((hasDerivAt_id u).sub_const x).pow 2).const_mul ((1 / 2 : ℝ) * deriv (deriv f) x)
    convert h1.sub h2 using 1
    · ext v; simp [g]
    · dsimp only [g']; simp; ring
  have hg'd : ∀ u, HasDerivAt g' (deriv (deriv f) u - deriv (deriv f) x) u := fun u ↦ by
    have h1 := ((hd2 u).hasDerivAt.sub_const (deriv f x)).sub
      (((hasDerivAt_id u).sub_const x).const_mul (deriv (deriv f) x))
    convert h1 using 1
    · ext v; simp [g']
    · simp
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c₁, hc₁, h1⟩ := exists_hasDerivAt_eq_slope g g' hxy
      (fun u _ ↦ (hgd u).continuousAt.continuousWithinAt) (fun u _ ↦ hgd u)
    obtain ⟨c₂, hc₂, h2⟩ :=
      exists_hasDerivAt_eq_slope g' (fun u ↦ deriv (deriv f) u - deriv (deriv f) x) hc₁.1
      (fun u _ ↦ (hg'd u).continuousAt.continuousWithinAt) (fun u _ ↦ hg'd u)
    refine ⟨c₂, by
      rw [abs_of_pos (sub_pos.mpr hc₂.1), abs_of_pos (sub_pos.mpr hxy)]; linarith [hc₂.2, hc₁.2],
      ?_⟩
    rw [eq_div_iff (sub_ne_zero.mpr hxy.ne'), show g x = 0 by simp [g], sub_zero] at h1
    rw [eq_div_iff (sub_ne_zero.mpr hc₁.1.ne'), show g' x = 0 by simp [g'], sub_zero] at h2
    change |g y| ≤ _
    rw [show g y = (deriv (deriv f) c₂ - deriv (deriv f) x) * (c₁ - x) * (y - x) by nlinarith,
      abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hc₁.1), abs_of_pos (sub_pos.mpr hxy)]
    have hle := mul_le_mul_of_nonneg_left (show c₁ - x ≤ y - x by linarith [hc₁.2])
      (abs_nonneg (deriv (deriv f) c₂ - deriv (deriv f) x))
    exact (mul_le_mul_of_nonneg_right hle (sub_pos.mpr hxy).le).trans_eq (by ring)
  · exact ⟨x, by simp, by simp⟩
  · obtain ⟨c₁, hc₁, h1⟩ := exists_hasDerivAt_eq_slope g g' hyx
      (fun u _ ↦ (hgd u).continuousAt.continuousWithinAt) (fun u _ ↦ hgd u)
    obtain ⟨c₂, hc₂, h2⟩ :=
      exists_hasDerivAt_eq_slope g' (fun u ↦ deriv (deriv f) u - deriv (deriv f) x) hc₁.2
      (fun u _ ↦ (hg'd u).continuousAt.continuousWithinAt) (fun u _ ↦ hg'd u)
    refine ⟨c₂, by
      rw [abs_sub_comm, abs_sub_comm y, abs_of_pos (sub_pos.mpr hc₂.2),
        abs_of_pos (sub_pos.mpr hyx)]; linarith [hc₂.1, hc₁.1], ?_⟩
    rw [eq_div_iff (sub_ne_zero.mpr hyx.ne'), show g x = 0 by simp [g], zero_sub] at h1
    rw [eq_div_iff (sub_ne_zero.mpr hc₁.2.ne'), show g' x = 0 by simp [g'], zero_sub] at h2
    change |g y| ≤ _
    rw [show g y = (deriv (deriv f) c₂ - deriv (deriv f) x) * (x - c₁) * (x - y) by nlinarith,
      abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hc₁.2), abs_of_pos (sub_pos.mpr hyx)]
    have hle := mul_le_mul_of_nonneg_left (show x - c₁ ≤ x - y by linarith [hc₁.1])
      (abs_nonneg (deriv (deriv f) c₂ - deriv (deriv f) x))
    exact (mul_le_mul_of_nonneg_right hle (sub_pos.mpr hyx).le).trans_eq (by ring)

/-- **Spatial $C^2$ Itô set-integral formula**: for any $L^2$ Itô process $X$ with drift $\mu$ and
diffusion $\sigma$, any $f \in C^2(\mathbb{R})$ with bounded first and second derivatives and
uniformly continuous second derivative, $s \le t$, and $A \in \mathcal{F}_s$,
$\int_A f(X_t)\,\mathrm{d}P - \int_A f(X_s)\,\mathrm{d}P
  = \int_s^t \int_A \bigl(f'(X_r)\mu_r +
    \frac{1}{2} f''(X_r)\sigma_r^2\bigr)\,\mathrm{d}P\,\mathrm{d}r$. -/
theorem setIntegral_ito_space {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsL2ItoProcess ℱ W P X μ σ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hM₁ : ∃ M₁, ∀ x, |deriv f x| ≤ M₁) (hM₂ : ∃ M₂, ∀ x, |deriv (deriv f) x| ≤ M₂)
    (huc : UniformContinuous (deriv (deriv f)))
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, f (X t ω) ∂P) - (∫ ω in A, f (X s ω) ∂P) =
      ∫ r in (s : ℝ)..(t : ℝ),
        ∫ ω in A, (deriv f (X r.toNNReal ω) * μ r.toNNReal ω +
          (1 / 2 : ℝ) * deriv (deriv f) (X r.toNNReal ω) * σ r.toNNReal ω ^ 2) ∂P := by
  obtain ⟨M₁, hM₁⟩ := hM₁; obtain ⟨M₂, hM₂⟩ := hM₂
  let spec : ItoCoreSpec s t (fun _ x ↦ f x) (fun _ _ ↦ 0) (fun _ x ↦ deriv f x)
    (fun _ x ↦ deriv (deriv f) x) :=
    { hF_cont := (hf.continuous.comp continuous_snd).continuousOn
      hFt_cont := continuous_const.continuousOn
      hFx_cont := ((hf.continuous_deriv (by norm_num)).comp continuous_snd).continuousOn
      hFxx_cont := (huc.continuous.comp continuous_snd).continuousOn
      M₀ := |f 0|, M_t := 0, M₁ := M₁, M₂ := M₂, C_t := 0, C_rem := 2 * M₂
      hM₀_nn := abs_nonneg _, hMt_nn := le_rfl, hM₁_nn := (abs_nonneg _).trans (hM₁ 0),
      hM₂_nn := (abs_nonneg _).trans (hM₂ 0), hCt_nn := le_rfl,
      hCrem_nn := by linarith [(abs_nonneg _).trans (hM₂ 0)]
      hF_lip := fun _ _ x y ↦ by
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := Set.univ) (f := f) (f' := deriv f) (C := M₁)
          (fun u _ ↦ (hf.differentiable (by norm_num) u).hasDerivAt.hasDerivWithinAt)
          (fun u _ ↦ by simpa [Real.norm_eq_abs] using hM₁ u) convex_univ (mem_univ x) (mem_univ y)
      hF_zero := fun _ _ ↦ le_rfl, hFt_bdd := fun _ _ _ ↦ by simp,
      hFx_bdd := fun _ _ x ↦ hM₁ x, hFxx_bdd := fun _ _ x ↦ hM₂ x,
      hTaylor_t := fun _ _ _ _ _ _ ↦ by simp
      hTaylor_x_glob := fun _ _ x y ↦ by
        obtain ⟨c, _, hc⟩ := taylor_second_bound_of_contDiff hf x y
        have hdiff : |deriv (deriv f) c - deriv (deriv f) x| ≤ 2 * M₂ :=
          (abs_sub _ _).trans (by linarith [hM₂ c, hM₂ x])
        exact hc.trans (mul_le_mul_of_nonneg_right hdiff (sq_nonneg _))
      hTaylor_x_loc := fun ε hε ↦ by
        obtain ⟨δ, hδ, hδs⟩ := Metric.uniformContinuous_iff.mp huc ε hε
        refine ⟨δ, hδ, fun _ _ x y hxy ↦ ?_⟩
        obtain ⟨c, hc_le, hc⟩ := taylor_second_bound_of_contDiff hf x y
        have hlt := hδs (by rw [Real.dist_eq]; exact hc_le.trans_lt hxy)
        rw [Real.dist_eq] at hlt; exact hc.trans (mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)) }
  simpa only [zero_add] using setIntegral_ito_core hX hst hA spec

/-- **Spatial $C^2$ Itô expectation formula** (global case $A = \Omega$ of
`ProbabilityTheory.setIntegral_ito_space`). -/
theorem integral_ito_space {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsL2ItoProcess ℱ W P X μ σ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hM₁ : ∃ M₁, ∀ x, |deriv f x| ≤ M₁) (hM₂ : ∃ M₂, ∀ x, |deriv (deriv f) x| ≤ M₂)
    (huc : UniformContinuous (deriv (deriv f)))
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, f (X t ω) ∂P) - (∫ ω, f (X s ω) ∂P) =
      ∫ r in (s : ℝ)..(t : ℝ),
        ∫ ω, (deriv f (X r.toNNReal ω) * μ r.toNNReal ω +
          (1 / 2 : ℝ) * deriv (deriv f) (X r.toNNReal ω) * σ r.toNNReal ω ^ 2) ∂P := by
  simpa only [Measure.restrict_univ] using
    setIntegral_ito_space hX hf hM₁ hM₂ huc hst MeasurableSet.univ

/-- **Space-time Itô set-integral formula** on $[s, t] \times \mathbb{R}$ for bounded continuous
test functions $(F, F_t, F_x, F_{xx})$ obeying uniform second-order time and third-order space
Taylor bounds. -/
theorem setIntegral_ito_spaceTime {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsL2ItoProcess ℱ W P X μ σ)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {F Ft Fx Fxx : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc (s : ℝ) t ×ˢ Set.univ))
    (hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc (s : ℝ) t ×ˢ Set.univ))
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Icc (s : ℝ) t ×ˢ Set.univ))
    (hFxx_cont : ContinuousOn (Function.uncurry Fxx) (Icc (s : ℝ) t ×ˢ Set.univ))
    {M C_t C₂ C₃ : ℝ}
    (hF_bdd : ∀ r ∈ Icc (s : ℝ) t, ∀ x, |F r x| ≤ M)
    (hFt_bdd : ∀ r ∈ Icc (s : ℝ) t, ∀ x, |Ft r x| ≤ M)
    (hFx_bdd : ∀ r ∈ Icc (s : ℝ) t, ∀ x, |Fx r x| ≤ M)
    (hFxx_bdd : ∀ r ∈ Icc (s : ℝ) t, ∀ x, |Fxx r x| ≤ M)
    (hTaylor_t : ∀ r₁ ∈ Icc (s : ℝ) t, ∀ r₂ ∈ Icc (s : ℝ) t, r₁ ≤ r₂ → ∀ x,
      |F r₂ x - F r₁ x - Ft r₁ x * (r₂ - r₁)| ≤ C_t * (r₂ - r₁) ^ 2)
    (hTaylor_x : ∀ r ∈ Icc (s : ℝ) t, ∀ x y,
      |F r y - F r x - Fx r x * (y - x) - (1 / 2 : ℝ) * Fxx r x * (y - x) ^ 2| ≤
        min (C₂ * (y - x) ^ 2) (C₃ * |y - x| ^ 3)) :
    (∫ ω in A, F (t : ℝ) (X t ω) ∂P) - (∫ ω in A, F (s : ℝ) (X s ω) ∂P) =
      ∫ r in (s : ℝ)..(t : ℝ),
        ∫ ω in A, (Ft r (X r.toNNReal ω) + Fx r (X r.toNNReal ω) * μ r.toNNReal ω +
          (1 / 2 : ℝ) * Fxx r (X r.toNNReal ω) * σ r.toNNReal ω ^ 2) ∂P := by
  set M' := max M 0; set C₂' := max C₂ 0; set C₃' := max C₃ 0
  let spec : ItoCoreSpec s t F Ft Fx Fxx :=
    { hF_cont, hFt_cont, hFx_cont, hFxx_cont
      M₀ := M', M_t := M', M₁ := 2 * M' + C₂', M₂ := M', C_t := max C_t 0, C_rem := C₂'
      hM₀_nn := le_max_right _ _, hMt_nn := le_max_right _ _,
      hM₁_nn := by linarith [le_max_right M 0, le_max_right C₂ 0],
      hM₂_nn := le_max_right _ _, hCt_nn := le_max_right _ _, hCrem_nn := le_max_right _ _
      hF_lip := fun r hr x y ↦ by
        by_cases hle : |y - x| ≤ 1
        · have h1 := (hTaylor_x r hr x y).trans (min_le_left _ _)
          have htr := (abs_add_le (F r y - F r x - Fx r x * (y - x) -
            (1 / 2 : ℝ) * Fxx r x * (y - x) ^ 2)
            (Fx r x * (y - x) + (1 / 2 : ℝ) * Fxx r x * (y - x) ^ 2)).trans
            (add_le_add le_rfl (abs_add_le _ _))
          rw [show F r y - F r x - Fx r x * (y - x) - (1 / 2 : ℝ) * Fxx r x * (y - x) ^ 2 +
            (Fx r x * (y - x) + (1 / 2 : ℝ) * Fxx r x * (y - x) ^ 2) = F r y - F r x by ring,
            abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (sq_nonneg (y - x))] at htr
          have hsq : (y - x) ^ 2 ≤ |y - x| := by
            rw [← sq_abs (y - x)]; nlinarith [abs_nonneg (y - x)]
          have hC2 := (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (sq_nonneg (y - x))).trans
            (mul_le_mul_of_nonneg_left hsq (le_max_right C₂ 0))
          have hFx' := mul_le_mul_of_nonneg_right ((hFx_bdd r hr x).trans (le_max_left M 0))
            (abs_nonneg (y - x))
          have hFxx' := mul_le_mul (mul_le_mul_of_nonneg_left
            ((hFxx_bdd r hr x).trans (le_max_left M 0)) (by norm_num : (0 : ℝ) ≤ 1 / 2)) hsq
            (sq_nonneg _) (mul_nonneg (by norm_num) (le_max_right M 0))
          nlinarith [le_max_right M 0, abs_nonneg (y - x)]
        · have h1 : |F r y - F r x| ≤ 2 * M' := (abs_sub _ _).trans (by
            linarith [(hF_bdd r hr y).trans (le_max_left M 0),
              (hF_bdd r hr x).trans (le_max_left M 0)])
          nlinarith [not_le.mp hle, le_max_right M 0, le_max_right C₂ 0]
      hF_zero := fun r hr ↦ (hF_bdd r hr 0).trans (le_max_left _ _)
      hFt_bdd := fun r hr x ↦ (hFt_bdd r hr x).trans (le_max_left _ _)
      hFx_bdd := fun r hr x ↦ (hFx_bdd r hr x).trans
        (by linarith [le_max_left M 0, le_max_right M 0, le_max_right C₂ 0])
      hFxx_bdd := fun r hr x ↦ (hFxx_bdd r hr x).trans (le_max_left _ _)
      hTaylor_t := fun r₁ h₁ r₂ h₂ hle x ↦ (hTaylor_t r₁ h₁ r₂ h₂ hle x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      hTaylor_x_glob := fun r hr x y ↦ (hTaylor_x r hr x y).trans
        ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
      hTaylor_x_loc := fun ε hε ↦ ⟨ε / (C₃' + 1), by positivity, fun r hr x y hxy ↦ by
        have h1 := (hTaylor_x r hr x y).trans (min_le_right _ _)
        have h3 : |y - x| ^ 3 ≤ (ε / (C₃' + 1)) * (y - x) ^ 2 := by
          rw [pow_succ, ← sq_abs (y - x)]; nlinarith [sq_nonneg |y - x|]
        have h2 := (mul_le_mul_of_nonneg_right (show C₃ ≤ C₃' + 1 by linarith [le_max_left C₃ 0])
          (by positivity)).trans (mul_le_mul_of_nonneg_left h3 (by linarith [le_max_right C₃ 0]))
        rw [← mul_assoc, mul_div_cancel₀ ε (by linarith [le_max_right C₃ 0])] at h2; linarith⟩ }
  exact setIntegral_ito_core hX hst hA spec

/-- **Space-time Itô expectation formula** (global case $A = \Omega$ of
`ProbabilityTheory.setIntegral_ito_spaceTime`). -/
theorem integral_ito_spaceTime {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsL2ItoProcess ℱ W P X μ σ)
    {s t : ℝ≥0} (hst : s ≤ t) {F Ft Fx Fxx : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc (s : ℝ) t ×ˢ Set.univ))
    (hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc (s : ℝ) t ×ˢ Set.univ))
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Icc (s : ℝ) t ×ˢ Set.univ))
    (hFxx_cont : ContinuousOn (Function.uncurry Fxx) (Icc (s : ℝ) t ×ˢ Set.univ))
    {M C_t C₂ C₃ : ℝ}
    (hF_bdd : ∀ r ∈ Icc (s : ℝ) t, ∀ x, |F r x| ≤ M)
    (hFt_bdd : ∀ r ∈ Icc (s : ℝ) t, ∀ x, |Ft r x| ≤ M)
    (hFx_bdd : ∀ r ∈ Icc (s : ℝ) t, ∀ x, |Fx r x| ≤ M)
    (hFxx_bdd : ∀ r ∈ Icc (s : ℝ) t, ∀ x, |Fxx r x| ≤ M)
    (hTaylor_t : ∀ r₁ ∈ Icc (s : ℝ) t, ∀ r₂ ∈ Icc (s : ℝ) t, r₁ ≤ r₂ → ∀ x,
      |F r₂ x - F r₁ x - Ft r₁ x * (r₂ - r₁)| ≤ C_t * (r₂ - r₁) ^ 2)
    (hTaylor_x : ∀ r ∈ Icc (s : ℝ) t, ∀ x y,
      |F r y - F r x - Fx r x * (y - x) - (1 / 2 : ℝ) * Fxx r x * (y - x) ^ 2| ≤
        min (C₂ * (y - x) ^ 2) (C₃ * |y - x| ^ 3)) :
    (∫ ω, F (t : ℝ) (X t ω) ∂P) - (∫ ω, F (s : ℝ) (X s ω) ∂P) =
      ∫ r in (s : ℝ)..(t : ℝ),
        ∫ ω, (Ft r (X r.toNNReal ω) + Fx r (X r.toNNReal ω) * μ r.toNNReal ω +
          (1 / 2 : ℝ) * Fxx r (X r.toNNReal ω) * σ r.toNNReal ω ^ 2) ∂P := by
  simpa only [Measure.restrict_univ] using setIntegral_ito_spaceTime hX hst MeasurableSet.univ
    hF_cont hFt_cont hFx_cont hFxx_cont hF_bdd hFt_bdd hFx_bdd hFxx_bdd hTaylor_t hTaylor_x

end ItoFormulas

end ProbabilityTheory

end
