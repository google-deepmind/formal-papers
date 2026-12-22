module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Renewal.Basic

import PaperLib.Probability.LevyProcess.WienerHopf
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate

/-!
# Brownian Wiener–Hopf Factorization at Independent Exponential Horizons

Pathwise running infima (`processRunningInf`), the Brownian-to-Lévy bridge (`brownianRealExtend`,
`HasLaplaceExponent` with `w ↦ w ^ 2 / 2`), single-horizon and sequential Brownian Wiener–Hopf
factorizations at independent `Exp(q)` horizons (`expMeasure √(2 * q)` drops/rebounds and i.i.d.
`sequentialWienerHopfTerm`), and `stdWienerInfinitePi` / zero-path witnesses.

## Main declarations

* `ProbabilityTheory.processRunningInf`, `processRunningInf_def`, `processRunningInf_zero`,
  `processRunningInf_eq_neg_processRunningMax_neg`, `exists_mem_Icc_eq_processRunningInf`,
  `processRunningInf_le_of_mem_Icc`, `le_processRunningInf_iff`, `processRunningInf_nonpos_of_zero`,
  `measurable_processRunningInf`, `sInf_image_Ioo_eq_Icc_of_continuous`,
  `sInf_image_Ioo_eq_processRunningInf`, `sInf_image_Icc_shift_eq_add_processRunningInf`.
* `ProbabilityTheory.brownianRealExtend`, `brownianRealExtend_def`, `brownianRealExtend_apply`,
  `brownianRealExtend_of_nonneg`, `IsPreBrownianReal.isLevyProcess`,
  `IsPreBrownianReal.hasLaplaceExponent`,
  `IsPreBrownianReal.integral_exp_neg_exp_mul_processRunningInf_eq`,
  `IsPreBrownianReal.integral_exp_neg_exp_mul_processRunningMax_eq`,
  `IsPreBrownianReal.integral_exp_neg_exp_neg_mul_processRunningMax_eq`,
  `IsPreBrownianReal.wienerHopf_bounded_factorization_neg`,
  `IsPreBrownianReal.wienerHopf_bounded_factorization_rebound`.
* `ProbabilityTheory.indepFun_continuousMap_iff`,
  `IsPreBrownianReal.hasLaw_pair_neg_processRunningInf_sub_processRunningInf`,
  `IsPreBrownianReal.hasLaw_neg_processRunningInf_expMeasure`,
  `IsPreBrownianReal.hasLaw_sub_processRunningInf_expMeasure`,
  `IsPreBrownianReal.indepFun_neg_processRunningInf_sub_processRunningInf`,
  `IsPreBrownianReal.hasLaw_pair_neg_processRunningInf_sub_processRunningInf_of_eval`.
* `ProbabilityTheory.sequentialWienerHopfTerm`, `sequentialWienerHopfTerm_def`,
  `sequentialWienerHopfTerm_even`, `sequentialWienerHopfTerm_odd`,
  `sequentialWienerHopfTerm_nonneg`, `measurable_sequentialWienerHopfTerm`,
  `ae_sequentialWienerHopfTerm_Ioo`,
  `IsPreBrownianReal.hasLaw_pi_sequentialWienerHopfTerm`,
  `IsPreBrownianReal.iIndepFun_sequentialWienerHopfTerm`,
  `IsPreBrownianReal.hasLaw_sequentialWienerHopfTerm`,
  `IsPreBrownianReal.iIndepFun_sequentialWienerHopfTerm_of_eval`.
* `ProbabilityTheory.hasLaplaceExponent_gluedWienerProcess`,
  `exists_gluedWiener_exp_wienerHopf_witness`, `exists_gluedWiener_sequential_wienerHopf_witness`,
  `not_isPreBrownianReal_zero_expMeasure`, `not_hasLaw_neg_processRunningInf_zero_path`.

## References

* Guy Latouche, Giang T. Nguyen, Oscar Peralta, *Strong convergence to two-dimensional
  alternating Brownian motion processes*, arXiv:1910.06495 (2019) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Running Infimum and Shifted Interval Minima -/

section RunningInfimum

variable {Ω : Type*}

/-- **Running infimum** `sInf ((fun t ↦ B t ω) '' Set.Icc 0 T)` up to horizon `T : ℝ≥0`. -/
def processRunningInf (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  sInf ((fun t ↦ B t ω) '' Set.Icc 0 T)

/-- Definitional unfolding of `ProbabilityTheory.processRunningInf`. -/
theorem processRunningInf_def (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    processRunningInf B T ω = sInf ((fun t ↦ B t ω) '' Set.Icc 0 T) := rfl

/-- At horizon `T = 0`, `processRunningInf B 0 ω` equals `B 0 ω`. -/
@[simp, grind =] theorem processRunningInf_zero (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    processRunningInf B 0 ω = B 0 ω := by simp [processRunningInf_def]

/-- Reflection duality `processRunningInf B T ω = -processRunningMax (fun t ω' ↦ -B t ω') T ω`. -/
theorem processRunningInf_eq_neg_processRunningMax_neg (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    processRunningInf B T ω = -processRunningMax (fun t ω' ↦ -B t ω') T ω := by
  rw [processRunningInf_def, processRunningMax_def]
  have himg : (fun t ↦ -B t ω) '' Set.Icc 0 T = -((fun t ↦ B t ω) '' Set.Icc 0 T) := by
    ext y; simp [neg_eq_iff_eq_neg]
  rw [himg, Real.sSup_neg, neg_neg]

/-- On a continuous path, `processRunningInf B T ω` is attained at some time `t ∈ Set.Icc 0 T`. -/
theorem exists_mem_Icc_eq_processRunningInf {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (T : ℝ≥0) :
    ∃ t ∈ Set.Icc 0 T, B t ω = processRunningInf B T ω :=
  (isCompact_Icc.image_of_continuousOn hcont.continuousOn).sInf_mem
    ((nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ T)).image _)

/-- Pointwise bound `processRunningInf B T ω ≤ B t ω` for `t ∈ Set.Icc 0 T` on a continuous path. -/
theorem processRunningInf_le_of_mem_Icc {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) {t T : ℝ≥0} (ht : t ∈ Set.Icc 0 T) :
    processRunningInf B T ω ≤ B t ω :=
  csInf_le (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddBelow ⟨t, ht, rfl⟩

/-- Lower-bound characterization `a ≤ processRunningInf B T ω ↔ ∀ t ∈ Set.Icc 0 T, a ≤ B t ω`. -/
theorem le_processRunningInf_iff {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (T : ℝ≥0) (a : ℝ) :
    a ≤ processRunningInf B T ω ↔ ∀ t ∈ Set.Icc 0 T, a ≤ B t ω := by
  refine ⟨fun h t ht ↦ h.trans (processRunningInf_le_of_mem_Icc hcont ht), fun h ↦ ?_⟩
  obtain ⟨t, ht, heq⟩ := exists_mem_Icc_eq_processRunningInf hcont T
  exact heq ▸ h t ht

/-- On a continuous path vanishing at `0`, `processRunningInf B T ω ≤ 0`. -/
theorem processRunningInf_nonpos_of_zero {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (h0 : B 0 ω = 0) (T : ℝ≥0) :
    processRunningInf B T ω ≤ 0 :=
  (processRunningInf_le_of_mem_Icc hcont ⟨bot_le, bot_le⟩).trans_eq h0

/-- Borel measurability of `processRunningInf B T` for continuous measurable processes. -/
@[fun_prop] theorem measurable_processRunningInf [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) (T : ℝ≥0) :
    Measurable (processRunningInf B T) := by
  rw [show processRunningInf B T = fun ω ↦ -processRunningMax (fun t ω' ↦ -B t ω') T ω from
    funext fun ω ↦ processRunningInf_eq_neg_processRunningMax_neg B T ω]
  exact (measurable_processRunningMax (fun t ↦ (hmeas t).neg) (fun ω ↦ (hcont ω).neg) T).neg

/-- For continuous `f : ℝ≥0 → ℝ` and `a < b`,
`sInf (f '' Set.Ioo a b) = sInf (f '' Set.Icc a b)`. -/
theorem sInf_image_Ioo_eq_Icc_of_continuous {f : ℝ≥0 → ℝ} (hcont : Continuous f)
    {a b : ℝ≥0} (hab : a < b) :
    sInf (f '' Set.Ioo a b) = sInf (f '' Set.Icc a b) := by
  have hbdd : BddBelow (f '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddBelow
  refine le_antisymm ?_
    (csInf_le_csInf hbdd ((Set.nonempty_Ioo.mpr hab).image f) (image_mono Ioo_subset_Icc_self))
  refine le_csInf ((nonempty_Icc.mpr hab.le).image f) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hne_nhds : (𝓝[Set.Ioo a b] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo hab.ne).symm ▸ hx)
  have hle : ∀ y ∈ Set.Ioo a b, sInf (f '' Set.Ioo a b) ≤ f y := fun y hy ↦
    csInf_le (hbdd.mono (image_mono Ioo_subset_Icc_self)) ⟨y, hy, rfl⟩
  exact ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hle)

/-- For `0 < T` and continuous `B · ω`,
`sInf ((B · ω) '' Set.Ioo 0 T) = processRunningInf B T ω`. -/
theorem sInf_image_Ioo_eq_processRunningInf {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) {T : ℝ≥0} (hT : 0 < T) :
    sInf ((fun t ↦ B t ω) '' Set.Ioo 0 T) = processRunningInf B T ω :=
  sInf_image_Ioo_eq_Icc_of_continuous hcont hT

private lemma sInf_image_const_add {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) (c : ℝ) :
    sInf ((fun y ↦ c + y) '' S) = c + sInf S := by
  have ⟨m, hm⟩ := hbdd
  refine le_antisymm ?_
    (le_csInf (hne.image _) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ add_le_add_right (csInf_le hbdd hy) c)
  rw [← sub_le_iff_le_add']
  exact le_csInf hne fun y hy ↦ sub_le_iff_le_add'.mpr (csInf_le
    ⟨c + m, fun _ ⟨z, hz, hz_eq⟩ ↦ hz_eq ▸ add_le_add_right (hm hz) c⟩ ⟨y, hy, rfl⟩)

/-- Shift identity for closed-interval minima: for `a ≤ b` and continuous `B · ω`,
`sInf ((B · ω) '' [a, b])` equals `B a ω` plus the running infimum of the `a`-shifted process
on `[0, b - a]`. -/
theorem sInf_image_Icc_shift_eq_add_processRunningInf {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) {a b : ℝ≥0} (hab : a ≤ b) :
    sInf ((fun t ↦ B t ω) '' Set.Icc a b) =
      B a ω + processRunningInf (fun s ω' ↦ B (a + s) ω' - B a ω') (b - a) ω := by
  let B' : ℝ≥0 → Ω → ℝ := fun s ω' ↦ B (a + s) ω' - B a ω'
  have hB'_cont : Continuous (B' · ω) :=
    (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
  let S : Set ℝ := (fun s ↦ B' s ω) '' Set.Icc 0 (b - a)
  have hS_ne : S.Nonempty := (nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ b - a)).image (fun s ↦ B' s ω)
  have hS_bdd : BddBelow S := (isCompact_Icc.image_of_continuousOn hB'_cont.continuousOn).bddBelow
  have himg : (fun t ↦ B t ω) '' Set.Icc a b = (fun y ↦ B a ω + y) '' S := by
    ext z; simp only [S, B', mem_image, mem_Icc, exists_exists_and_eq_and]
    refine ⟨fun ⟨t, ⟨hat, htb⟩, h⟩ ↦ ⟨t - a, ⟨bot_le, tsub_le_tsub_right htb a⟩, by
        rw [add_tsub_cancel_of_le hat, ← h]; ring⟩,
      fun ⟨s, ⟨_, hs⟩, h⟩ ↦ ⟨a + s, ⟨le_self_add, (add_le_add_right hs a).trans_eq
        (add_tsub_cancel_of_le hab)⟩, by rw [← h]; ring⟩⟩
  rw [himg, sInf_image_const_add hS_ne hS_bdd (B a ω), processRunningInf_def]

end RunningInfimum

/-! ### 2. Brownian-to-Lévy Bridge and Exponential-Horizon Laplace Transforms -/

section BrownianLevyBridge

variable {Ω : Type*}

/-- Canonical real-line extension `brownianRealExtend B t ω = B t.toNNReal ω`. -/
def brownianRealExtend (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := B t.toNNReal ω

/-- Definitional unfolding of `ProbabilityTheory.brownianRealExtend`. -/
theorem brownianRealExtend_def (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    brownianRealExtend B t ω = B t.toNNReal ω := rfl

/-- Pointwise evaluation `brownianRealExtend B t ω = B t.toNNReal ω`. -/
@[simp, grind =] theorem brownianRealExtend_apply (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    brownianRealExtend B t ω = B t.toNNReal ω := rfl

/-- On nonnegative times `0 ≤ t`, `brownianRealExtend B t ω = B ⟨t, ht⟩ ω`. -/
theorem brownianRealExtend_of_nonneg (B : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    brownianRealExtend B t ω = B ⟨t, ht⟩ ω := by
  rw [brownianRealExtend_apply]; congr 1; ext; exact Real.coe_toNNReal t ht

private lemma image_brownianRealExtend_Icc {B : ℝ≥0 → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    (fun s ↦ brownianRealExtend B s ω) '' Set.Icc 0 t =
      (fun s ↦ B s ω) '' Set.Icc 0 t.toNNReal := by
  ext y; simp only [mem_image, mem_Icc, brownianRealExtend_apply]
  exact ⟨fun ⟨s, ⟨_, hst⟩, h⟩ ↦ ⟨s.toNNReal, ⟨bot_le, Real.toNNReal_le_toNNReal hst⟩, h⟩,
    fun ⟨s, ⟨_, hst⟩, h⟩ ↦ ⟨(s : ℝ), ⟨s.coe_nonneg,
      (Real.le_toNNReal_iff_coe_le ht).mp hst⟩, by simpa using h⟩⟩

variable [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Extending a measurable continuous pre-Brownian motion vanishing at `0` yields a càdlàg Lévy
process. -/
theorem IsPreBrownianReal.isLevyProcess (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) :
    IsLevyProcess P (brownianRealExtend B) := by
  have hP := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hind_ext : HasIndepIncrements (fun t : ℝ≥0 ↦ brownianRealExtend B (t : ℝ)) P := by
    convert hB.hasIndepIncrements using 1; ext t ω; simp
  refine ⟨⟨hP, fun t _ ↦ hmeas t.toNNReal, ae_of_all _ fun ω ↦ by simpa using h0 ω,
      hind_ext, fun s t hs hst ↦ ?_, fun t ht ε hε ↦ ?_⟩,
    fun ω ↦ by
      have hcad : (fun t : ℝ≥0 ↦ brownianRealExtend B (t : ℝ) ω) = (B · ω) := by ext t; simp
      exact hcad ▸ (hcont ω).isCadlag,
    fun ω ↦ by simpa using h0 ω⟩
  · have hsub := hB.hasLaw_sub_of_le (Real.toNNReal_le_toNNReal hst)
    have hev := hB.hasLaw_eval (t.toNNReal - s.toNNReal)
    have heq : (t - s).toNNReal = t.toNNReal - s.toNNReal := by
      ext; rw [Real.coe_toNNReal _ (sub_nonneg.mpr hst),
        NNReal.coe_sub (Real.toNNReal_le_toNNReal hst),
        Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst)]
    change Measure.map (B t.toNNReal - B s.toNNReal) P = Measure.map (B (t - s).toNNReal) P
    rw [heq, hsub.map_eq, hev.map_eq]
  · let F : ℝ → Ω → ℝ := fun s ω ↦
      {ω' | ε < ‖brownianRealExtend B s ω' - brownianRealExtend B t ω'‖}.indicator
        (fun _ ↦ (1 : ℝ)) ω
    have hm_ind (s : ℝ) : Measurable (F s) := measurable_one.indicator
      (measurableSet_lt measurable_const (((hmeas s.toNNReal).sub (hmeas t.toNNReal)).norm))
    have h_ind_lim (ω : Ω) : Tendsto (fun s ↦ F s ω) (𝓝[Ici 0] t) (𝓝 0) := by
      have hct : ContinuousAt (fun s ↦ brownianRealExtend B s ω) t :=
        ((hcont ω).comp continuous_real_toNNReal).continuousAt
      have hnorm : Tendsto (fun s ↦ ‖brownianRealExtend B s ω - brownianRealExtend B t ω‖)
          (𝓝[Ici 0] t) (𝓝 0) := by
        simpa only [sub_self, norm_zero] using
          ((hct.tendsto.sub (tendsto_const_nhds (x := brownianRealExtend B t ω))).norm.mono_left
            nhdsWithin_le_nhds)
      exact tendsto_const_nhds.congr' ((hnorm.eventually (gt_mem_nhds hε)).mono fun s hs ↦ by
        have hnot : ω ∉ {ω' | ε < ‖brownianRealExtend B s ω' - brownianRealExtend B t ω'‖} :=
          not_lt.mpr hs.le
        exact (Set.indicator_of_notMem hnot (fun _ ↦ (1 : ℝ))).symm)
    have hlim_real : Tendsto (fun s ↦ P.real
        {ω' | ε < ‖brownianRealExtend B s ω' - brownianRealExtend B t ω'‖}) (𝓝[Ici 0] t) (𝓝 0) := by
      have hdom := tendsto_integral_filter_of_dominated_convergence (μ := P) (F := F)
        (fun _ ↦ (1 : ℝ)) (Eventually.of_forall fun s ↦ (hm_ind s).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ ae_of_all _ fun ω ↦ by
          by_cases hω : ε < ‖brownianRealExtend B s ω - brownianRealExtend B t ω‖
          · have hm : ω ∈ {ω' | ε < ‖brownianRealExtend B s ω' - brownianRealExtend B t ω'‖} :=
              hω
            simp only [F, Set.indicator_of_mem hm, norm_one, le_rfl]
          · have hnm : ω ∉ {ω' | ε < ‖brownianRealExtend B s ω' - brownianRealExtend B t ω'‖} :=
              hω
            simp only [F, Set.indicator_of_notMem hnm, norm_zero, zero_le_one])
        (integrable_const 1) (ae_of_all _ h_ind_lim)
      have hrew : (fun s ↦ ∫ ω, F s ω ∂P) = fun s ↦ P.real
          {ω' | ε < ‖brownianRealExtend B s ω' - brownianRealExtend B t ω'‖} := funext fun s ↦
        integral_indicator_one (measurableSet_lt measurable_const
          (((hmeas s.toNNReal).sub (hmeas t.toNNReal)).norm))
      rw [hrew, integral_zero] at hdom; exact hdom
    have hev_top (s : ℝ) : P {ω' | ε < ‖brownianRealExtend B s ω' - brownianRealExtend B t ω'‖} =
        ENNReal.ofReal
          (P.real {ω' | ε < ‖brownianRealExtend B s ω' - brownianRealExtend B t ω'‖}) :=
      (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    simpa only [hev_top, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim_real

/-- A measurable continuous pre-Brownian motion vanishing at `0` satisfies
`HasLaplaceExponent P (brownianRealExtend B) (fun w ↦ w ^ 2 / 2)`. -/
theorem IsPreBrownianReal.hasLaplaceExponent (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) :
    HasLaplaceExponent P (brownianRealExtend B) (fun w ↦ w ^ 2 / 2) := by
  have hL := hB.isLevyProcess hmeas hcont h0
  refine ⟨⟨hL, fun ω ↦ ⟨hL.isCadlag ω, fun t ht ↦ ?_⟩⟩, fun t ht w _ ↦ ?_⟩
  · have hct : ContinuousAt (fun x ↦ brownianRealExtend B x ω) t :=
      ((hcont ω).comp continuous_real_toNNReal).continuousAt
    rw [pathLeftLim_eq_of_continuousAt ht hct]
  · have hlaw := hB.hasLaw_eval t.toNNReal
    refine ⟨hlaw.integrable_comp (integrable_exp_mul_gaussianReal w), ?_⟩
    have heq := hlaw.integral_comp (f := fun x ↦ Real.exp (w * x)) (by fun_prop)
    have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := t.toNNReal)) w
    simp only [mgf, id_eq, zero_mul, zero_add, Real.coe_toNNReal t ht] at hmgf
    change ∫ ω, ((fun x ↦ Real.exp (w * x)) ∘ B t.toNNReal) ω ∂P = Real.exp (t * (w ^ 2 / 2))
    rw [heq, hmgf]; congr 1; ring

/-- Exponential-horizon Laplace transform of the Brownian running infimum: for `q > 0` and `0 ≤ w`,
the `Exp(q)`-averaged Laplace transform of `processRunningInf B` equals `√(2 * q) / (√(2 * q) + w)`.
-/
theorem IsPreBrownianReal.integral_exp_neg_exp_mul_processRunningInf_eq
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) {q w : ℝ} (hq : 0 < q) (hw : 0 ≤ w) :
    ∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (w * processRunningInf B t.toNNReal ω) ∂P =
      √(2 * q) / (√(2 * q) + w) := by
  have hP := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hExp := hB.hasLaplaceExponent hmeas hcont h0
  let L := brownianRealExtend B
  have htop : Tendsto (fun u : ℝ ↦ u ^ 2 / 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id).atTop_div_const zero_lt_two
  have hΦ : laplaceRightInverse (fun u : ℝ ↦ u ^ 2 / 2) q = √(2 * q) :=
    laplaceRightInverse_sq_div_two hq.le
  have hθ_pos : 0 < √(2 * q) := Real.sqrt_pos.mpr (by positivity)
  have heq_sInf (u : ℝ) : (∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (u * processRunningInf B t.toNNReal ω) ∂P) = ∫ t in Set.Ioi (0 : ℝ),
      q * Real.exp (-q * t) * ∫ ω, Real.exp (u * sInf ((L · ω) '' Set.Icc 0 t)) ∂P :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg _ <| integral_congr_ae
      (ae_of_all _ fun ω ↦ by dsimp only; rw [image_brownianRealExtend_Icc ht.le ω,
        processRunningInf_def])
  have hformula {u : ℝ} (hu : 0 < u) (hne : u ≠ √(2 * q)) : (∫ t in Set.Ioi (0 : ℝ),
        q * Real.exp (-q * t) * ∫ ω, Real.exp (u * sInf ((L · ω) '' Set.Icc 0 t)) ∂P) =
      √(2 * q) / (√(2 * q) + u) := by
    rw [hExp.laplace_sInf_exp_eq htop hq hu (hΦ.symm ▸ hne), hΦ]
    set θ := √(2 * q)
    have hq_eq : q = θ ^ 2 / 2 := by rw [Real.sq_sqrt (by positivity)]; ring
    have hden1 : u ^ 2 / 2 - q ≠ 0 := by
      rw [show u ^ 2 / 2 - q = (u - θ) * (u + θ) / 2 by rw [hq_eq]; ring]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) (by linarith)) two_ne_zero
    have hden3 : u ^ 2 - θ ^ 2 ≠ 0 := by
      rw [show u ^ 2 - θ ^ 2 = (u - θ) * (u + θ) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hne) (by linarith)
    rw [hq_eq]; field_simp [hθ_pos.ne', hden1, (by linarith : θ + u ≠ 0), hden3,
      sub_ne_zero.mpr hne]; ring
  rw [heq_sInf w]
  rcases eq_or_lt_of_le hw with rfl | hwp
  · simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
      add_zero, div_self hθ_pos.ne']
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hq) 0]
    simp [mul_inv_cancel₀ hq.ne']
  · by_cases hne : w = √(2 * q)
    · subst hne
      have hcontL := (hExp.isLevyProcess.analyticOnNhd_laplace_sInf_exp hq _ hθ_pos).continuousAt
      have hcontR : ContinuousAt (fun u : ℝ ↦ √(2 * q) / (√(2 * q) + u)) √(2 * q) :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith)
      have hev : ∀ᶠ u in 𝓝[≠] √(2 * q), √(2 * q) / (√(2 * q) + u) = ∫ t in Set.Ioi (0 : ℝ),
          q * Real.exp (-q * t) * ∫ ω, Real.exp (u * sInf ((L · ω) '' Set.Icc 0 t)) ∂P := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hθ_pos), self_mem_nhdsWithin]
          with u hu hune
        exact (hformula hu hune).symm
      exact tendsto_nhds_unique (hcontL.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcontR.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    · exact hformula hwp hne

/-- Exponential-horizon MGF of `processRunningMax B` for `0 ≤ w < √(2 * q)`. -/
theorem IsPreBrownianReal.integral_exp_neg_exp_mul_processRunningMax_eq
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) {q w : ℝ} (hq : 0 < q) (hw0 : 0 ≤ w) (hwq : w < √(2 * q)) :
    ∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (w * processRunningMax B t.toNNReal ω) ∂P =
      √(2 * q) / (√(2 * q) - w) := by
  have hθ_pos : 0 < √(2 * q) := Real.sqrt_pos.mpr (by positivity)
  have hψθ : (√(2 * q)) ^ 2 / 2 = q := by rw [Real.sq_sqrt (by positivity)]; ring
  rw [← (hB.hasLaplaceExponent hmeas hcont h0).integral_exp_neg_exp_mul_sSup_eq
    hq hθ_pos hψθ hw0 hwq]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg _ <|
    integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [image_brownianRealExtend_Icc ht.le ω, processRunningMax_def])

/-- Exponential-horizon Laplace transform of `processRunningMax B` for `q > 0` and `0 ≤ w`. -/
theorem IsPreBrownianReal.integral_exp_neg_exp_neg_mul_processRunningMax_eq
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) {q w : ℝ} (hq : 0 < q) (hw : 0 ≤ w) :
    ∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (-w * processRunningMax B t.toNNReal ω) ∂P =
      √(2 * q) / (√(2 * q) + w) := by
  rw [← hB.neg.integral_exp_neg_exp_mul_processRunningInf_eq
    (fun t ↦ (hmeas t).neg) (fun ω ↦ (hcont ω).neg) (fun ω ↦ by simp [h0 ω]) hq hw]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg _ <|
    integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have heq := processRunningInf_eq_neg_processRunningMax_neg (-B) t.toNNReal ω
  have hneg_neg : (fun s ω' ↦ -(-B) s ω') = B := by ext s ω'; simp
  rw [hneg_neg] at heq
  have hmax : processRunningMax B t.toNNReal ω = -processRunningInf (-B) t.toNNReal ω := by linarith
  dsimp only; rw [hmax]; simp only [neg_mul, mul_neg, neg_neg]

/-- Bounded continuous Wiener–Hopf factorization on `-B` at an independent `Exp(q)` horizon. -/
theorem IsPreBrownianReal.wienerHopf_bounded_factorization_neg
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) {q : ℝ} (hq : 0 < q) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    (∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, f (-processRunningInf B t.toNNReal ω) *
          g (-(B t.toNNReal ω - processRunningInf B t.toNNReal ω)) ∂P) =
      (∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, f (-processRunningInf B t.toNNReal ω) ∂P) *
      (∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, g (-processRunningMax B t.toNNReal ω) ∂P) := by
  have hLneg := hB.neg.isLevyProcess (fun t ↦ (hmeas t).neg) (fun ω ↦ (hcont ω).neg)
    (fun ω ↦ by simp [h0 ω])
  have hfac := hLneg.wienerHopf_bounded_factorization hq hf hg hfb hgb
  have hsup (t : ℝ) (ht : 0 ≤ t) (ω : Ω) :
      sSup ((brownianRealExtend (-B) · ω) '' Set.Icc 0 t) = -processRunningInf B t.toNNReal ω := by
    rw [image_brownianRealExtend_Icc ht ω, ← processRunningMax_def]
    have heq := processRunningInf_eq_neg_processRunningMax_neg B t.toNNReal ω
    have h1 : processRunningMax (fun t ω' ↦ -B t ω') t.toNNReal ω =
        processRunningMax (-B) t.toNNReal ω := rfl
    linarith
  have hinf (t : ℝ) (ht : 0 ≤ t) (ω : Ω) :
      sInf ((brownianRealExtend (-B) · ω) '' Set.Icc 0 t) = -processRunningMax B t.toNNReal ω := by
    rw [image_brownianRealExtend_Icc ht ω, ← processRunningInf_def]
    have heq := processRunningInf_eq_neg_processRunningMax_neg (-B) t.toNNReal ω
    rwa [show (fun s ω' ↦ -(-B) s ω') = B from by ext s ω'; simp] at heq
  calc (∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, f (-processRunningInf B t.toNNReal ω) *
          g (-(B t.toNNReal ω - processRunningInf B t.toNNReal ω)) ∂P)
      = ∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, f (sSup ((brownianRealExtend (-B) · ω) '' Set.Icc 0 t)) *
            g (brownianRealExtend (-B) t ω -
              sSup ((brownianRealExtend (-B) · ω) '' Set.Icc 0 t)) ∂P :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg _ <| integral_congr_ae
          (ae_of_all _ fun ω ↦ (by
            dsimp only; rw [hsup t ht.le ω, brownianRealExtend_apply, Pi.neg_apply]
            congr 2; rw [Pi.neg_apply]; ring))
    _ = (∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, f (sSup ((brownianRealExtend (-B) · ω) '' Set.Icc 0 t)) ∂P) *
        (∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, g (sInf ((brownianRealExtend (-B) · ω) '' Set.Icc 0 t)) ∂P) := hfac
    _ = _ := by
        congr 1 <;> exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg _ <|
          integral_congr_ae (ae_of_all _ fun ω ↦ by
            dsimp only; first | rw [hsup t ht.le ω] | rw [hinf t ht.le ω])

/-- Unsigned bounded continuous Wiener–Hopf factorization at an independent `Exp(q)` horizon. -/
theorem IsPreBrownianReal.wienerHopf_bounded_factorization_rebound (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    {q : ℝ} (hq : 0 < q) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    (∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, f (-processRunningInf B t.toNNReal ω) *
          g (B t.toNNReal ω - processRunningInf B t.toNNReal ω) ∂P) =
      (∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, f (-processRunningInf B t.toNNReal ω) ∂P) *
      (∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, g (processRunningMax B t.toNNReal ω) ∂P) := by
  simpa only [Function.comp_apply, neg_neg] using
    hB.wienerHopf_bounded_factorization_neg hmeas hcont h0 hq hf
      (hg.comp continuous_neg) hfb ⟨hgb.choose, fun x ↦ hgb.choose_spec (-x)⟩

end BrownianLevyBridge

/-! ### 3. Brownian Wiener–Hopf Factorization at an Independent Exponential Time -/

section SingleExponentialWienerHopf

/-- Independence of `X : Ω → α` from `ω ↦ (⟨fun t ↦ B t ω, hcont ω⟩ : C(ℝ≥0, ℝ))` is equivalent
to independence from the coordinate process `ω ↦ (fun t ↦ B t ω)`. -/
theorem indepFun_continuousMap_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : Ω → α} {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (B · ω)) :
    IndepFun X (fun ω ↦ (⟨fun t ↦ B t ω, hcont ω⟩ : C(ℝ≥0, ℝ))) P ↔
      IndepFun X (fun ω t ↦ B t ω) P := by
  let Φ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ B t ω, hcont ω⟩
  refine ⟨fun h ↦ h.comp measurable_id (Measurable.of_eval fun t ↦ ContinuousMap.measurable_eval t),
    fun h ↦ indep_of_indep_of_le_right h ?_⟩
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense dense_univ,
    MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  have hev : (fun γ : C(ℝ≥0, ℝ) ↦ γ t.val) ∘ Φ =
      (fun f : ℝ≥0 → ℝ ↦ f t.val) ∘ (fun ω s ↦ B s ω) := rfl
  rw [hev, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply t.val).comap_le

private lemma continuous_eval_continuousMap_nnreal :
    Continuous (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ p.2 p.1) :=
  continuous_eval.comp (continuous_snd.prodMk continuous_fst)

private lemma measurable_sInf_Icc_add_continuousMap :
    Measurable (fun p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, ℝ) ↦
      sInf (p.2.2 '' Set.Icc p.1 (p.1 + p.2.1))) := by
  let r (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ≥0 := ⟨(k.val : ℝ) / (2 : ℝ) ^ m, by positivity⟩
  let M (m : ℕ) (p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, ℝ)) : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (2 ^ m + 1) ↦ p.2.2 (p.1 + r m k * p.2.1))
  have hMm (m : ℕ) : Measurable (M m) := by
    have hsup : Measurable (Finset.univ.sup' Finset.univ_nonempty
        fun k (p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, ℝ)) ↦ -p.2.2 (p.1 + r m k * p.2.1)) :=
      Finset.measurable_sup' Finset.univ_nonempty fun k _ ↦
        (continuous_eval.comp ((continuous_snd.comp continuous_snd).prodMk
          (continuous_fst.add (continuous_const.mul
            (continuous_fst.comp continuous_snd))))).measurable.neg
    rw [show M m = -(Finset.univ.sup' Finset.univ_nonempty
        fun k (p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, ℝ)) ↦ -p.2.2 (p.1 + r m k * p.2.1)) from by
      ext p; dsimp only [M, Pi.neg_apply]; rw [Finset.sup'_apply]
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun k _ ↦ neg_le.mp
        (Finset.le_sup' (fun k ↦ -p.2.2 (p.1 + r m k * p.2.1)) (Finset.mem_univ k)))
      exact le_neg.mp (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
        neg_le_neg (Finset.inf'_le (fun k ↦ p.2.2 (p.1 + r m k * p.2.1)) (Finset.mem_univ k)))]
    exact hsup.neg
  refine measurable_of_tendsto_metrizable hMm (tendsto_pi_nhds.mpr fun ⟨a, b, γ⟩ ↦ ?_)
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := ((isCompact_Icc (a := a) (b := a + b)).image_of_continuousOn
    γ.continuous.continuousOn).sInf_mem ((nonempty_Icc.mpr le_self_add).image γ)
  have hbdd := (isCompact_Icc (a := a) (b := a + b)).image_of_continuousOn
    γ.continuous.continuousOn |>.bddBelow
  have hr_le (m : ℕ) (k : Fin (2 ^ m + 1)) : r m k ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt) (by positivity)
  have hlow (m : ℕ) : sInf (γ '' Set.Icc a (a + b)) ≤ M m (a, b, γ) :=
    Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ csInf_le hbdd
      ⟨a + r m k * b, ⟨le_self_add, add_le_add_right (mul_le_of_le_one_left bot_le (hr_le m k)) a⟩,
        rfl⟩
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ b) with rfl | hb_pos
  · have ht₀a : t₀ = a := le_antisymm (by simpa using ht₀.2) ht₀.1
    refine tendsto_const_nhds.congr fun m ↦ le_antisymm (hlow m) <|
      (Finset.inf'_le (fun k ↦ γ (a + r m k * ⊥)) (Finset.mem_univ 0)).trans_eq (by
        rw [show r m 0 * ⊥ = 0 from mul_zero _, add_zero, show γ a = γ t₀ from congrArg γ ht₀a.symm,
          ht₀_eq])
  · have hb_real : (0 : ℝ) < (b : ℝ) := NNReal.coe_pos.mpr hb_pos
    let u : ℝ := ((t₀ : ℝ) - (a : ℝ)) / (b : ℝ)
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀.1)) hb_real.le
    have hu1 : u ≤ 1 := (div_le_one hb_real).mpr
      (sub_le_iff_le_add'.mpr (by exact_mod_cast ht₀.2))
    let km (m : ℕ) : Fin (2 ^ m + 1) :=
      ⟨min (2 ^ m) ⌊u * (2 : ℝ) ^ m⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
    have hkm_eq (m : ℕ) : (km m).val = ⌊u * (2 : ℝ) ^ m⌋₊ := min_eq_right (by
      by_contra hlt; push Not at hlt
      have h1 : ((2 ^ m + 1 : ℕ) : ℝ) ≤ (⌊u * (2 : ℝ) ^ m⌋₊ : ℝ) := by exact_mod_cast hlt
      have h2 := Nat.floor_le (mul_nonneg hu0 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m))
      have h3 : u * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m := mul_le_of_le_one_left (by positivity) hu1
      push_cast at h1; linarith)
    have hpt_lim : Tendsto (fun m : ℕ ↦ a + r m (km m) * b) atTop (𝓝 t₀) := by
      rw [← NNReal.tendsto_coe]
      have hdiff_le (m : ℕ) : |(r m (km m) : ℝ) - u| ≤ ((2 : ℝ) ^ m)⁻¹ := by
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        change |(km m : ℝ) / (2 : ℝ) ^ m - u| ≤ ((2 : ℝ) ^ m)⁻¹
        rw [hkm_eq m, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h2m).mpr
          (Nat.floor_le (mul_nonneg hu0 h2m.le))))]
        have hlt := Nat.lt_floor_add_one (u * (2 : ℝ) ^ m)
        have hlt' : u - ((2 : ℝ) ^ m)⁻¹ < (⌊u * (2 : ℝ) ^ m⌋₊ : ℝ) / (2 : ℝ) ^ m := by
          rw [show u - ((2 : ℝ) ^ m)⁻¹ = (u * (2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m by
            field_simp [h2m.ne'], div_lt_div_iff_of_pos_right h2m]; linarith
        linarith
      have hr_lim : Tendsto (fun m : ℕ ↦ (r m (km m) : ℝ)) atTop (𝓝 u) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun m ↦ by simpa [Real.norm_eq_abs] using hdiff_le m)
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      simpa [u, div_mul_cancel₀ _ hb_real.ne'] using
        (tendsto_const_nhds (x := (a : ℝ))).add (hr_lim.mul_const (b : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ht₀_eq ▸ (γ.continuous.tendsto t₀).comp hpt_lim) hlow
      fun m ↦ Finset.inf'_le (fun k ↦ γ (a + r m k * b)) (Finset.mem_univ (km m))

private lemma measurable_processRunningInf_pair :
    Measurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ sInf (p.2 '' Set.Icc 0 p.1)) := by
  rw [show (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ sInf (p.2 '' Set.Icc 0 p.1)) =
      (fun q : ℝ≥0 × ℝ≥0 × C(ℝ≥0, ℝ) ↦ sInf (q.2.2 '' Set.Icc q.1 (q.1 + q.2.1))) ∘
        fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (0, p.1, p.2) from by ext p; simp]
  exact measurable_sInf_Icc_add_continuousMap.comp
    (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))

private lemma ennreal_ofReal_pow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ENNReal.ofReal (r ^ n) = (ENNReal.ofReal r) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ENNReal.ofReal_mul (pow_nonneg hr k), ih]

private lemma hasLaw_pi_of_forall_integral_prod_exp_neg_eq {Ω ι : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ι → ℝ} (hU_meas : Measurable U) (hU_nonneg : ∀ ω i, 0 ≤ U ω i)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hlap : ∀ n : ι → ℕ, ∫ ω, ∏ i, Real.exp (-(n i : ℝ) * U ω i) ∂P =
      ∏ i, r i / (r i + (n i : ℝ))) :
    HasLaw U (Measure.pi fun i ↦ expMeasure (r i)) P := by
  have hprob : ∀ i, IsProbabilityMeasure (expMeasure (r i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hr i)
  let μ : Measure (ι → ℝ) := Measure.pi fun i ↦ expMeasure (r i)
  let X : Ω → ι → ℝ≥0∞ := fun ω i ↦ ENNReal.ofReal (U ω i)
  let Y : (ι → ℝ) → ι → ℝ≥0∞ := fun x i ↦ ENNReal.ofReal (x i)
  have hX_meas : Measurable X :=
    Measurable.of_eval fun i ↦ ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).comp hU_meas)
  have hY_meas : Measurable Y :=
    Measurable.of_eval fun i ↦ ENNReal.measurable_ofReal.comp (measurable_pi_apply i)
  have hexp_pt (n : ι → ℕ) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) :
      EReal.exp (∑ i, (n i : EReal) * -(ENNReal.ofReal (y i) : EReal)) =
        ENNReal.ofReal (∏ i, Real.exp (-(n i : ℝ) * y i)) := by
    rw [TauCeti.EReal.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [EReal.exp_nmul, EReal.coe_ennreal_ofReal, max_eq_left (hy i), ← EReal.coe_neg,
      EReal.exp_coe, ← ennreal_ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul]
    congr 2; ring
  have hμ_nonneg : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i := ae_all_iff.mpr fun i ↦
    (Measure.quasiMeasurePreserving_eval (fun j ↦ expMeasure (r j)) i).ae
      ((TauCeti.Probability.ae_pos_expMeasure (r i)).mono fun _ h ↦ h.le)
  have hID : IdentDistrib X Y P μ := by
    rw [TauCeti.Probability.identDistrib_iff_forall_lintegral_exp_sum_eq
      hX_meas.aemeasurable hY_meas.aemeasurable]
    intro n
    have hbd (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) : ‖∏ i, Real.exp (-(n i : ℝ) * y i)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)]
      exact Finset.prod_le_one₀ (fun _ _ ↦ Real.exp_nonneg _) fun i _ ↦ Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (hy i))
    have hX_int : Integrable (fun ω ↦ ∏ i, Real.exp (-(n i : ℝ) * U ω i)) P :=
      Integrable.of_bound (Finset.measurable_fun_prod _ fun i _ ↦
        Real.continuous_exp.measurable.comp (measurable_const.mul
          ((measurable_pi_apply i).comp hU_meas))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ hbd (U ω) (hU_nonneg ω))
    have hY_int : Integrable (fun x : ι → ℝ ↦ ∏ i, Real.exp (-(n i : ℝ) * x i)) μ :=
      Integrable.of_bound (Finset.measurable_fun_prod _ fun i _ ↦
        Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_pi_apply i))).aestronglyMeasurable 1 (hμ_nonneg.mono fun x hx ↦ hbd x hx)
    rw [lintegral_congr_ae (ae_of_all _ fun ω ↦ hexp_pt n (U ω) (hU_nonneg ω)),
      ← ofReal_integral_eq_lintegral_ofReal hX_int (ae_of_all _ fun _ ↦
        Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _), hlap n,
      lintegral_congr_ae (hμ_nonneg.mono fun x hx ↦ hexp_pt n x hx),
      ← ofReal_integral_eq_lintegral_ofReal hY_int (hμ_nonneg.mono fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)]
    congr 1; dsimp only [μ]
    rw [integral_fintype_prod_eq_prod (fun i x ↦ Real.exp (-(n i : ℝ) * x))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmgf := TauCeti.Probability.mgf_id_expMeasure (hr i)
      (by linarith [hr i, Nat.cast_nonneg (α := ℝ) (n i)] : -(n i : ℝ) < r i)
    simp only [mgf, id_eq] at hmgf; rw [hmgf]; ring_nf
  let toRealVec : (ι → ℝ≥0∞) → (ι → ℝ) := fun y i ↦ (y i).toReal
  have hmap := (hID.comp (Measurable.of_eval fun i ↦
    ENNReal.measurable_toReal.comp (measurable_pi_apply i) : Measurable toRealVec)).map_eq
  have hL : toRealVec ∘ X = U := funext fun ω ↦ funext fun i ↦ ENNReal.toReal_ofReal (hU_nonneg ω i)
  have hR : toRealVec ∘ Y =ᵐ[μ] id :=
    hμ_nonneg.mono fun x hx ↦ funext fun i ↦ ENNReal.toReal_ofReal (hx i)
  rw [hL, Measure.map_congr hR, Measure.map_id] at hmap
  exact ⟨hU_meas.aemeasurable, hmap⟩

private lemma map_continuousMap_eq_of_isPreBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P) (hcont₁ : ∀ ω, Continuous (B₁ · ω))
    (hcont₂ : ∀ ω, Continuous (B₂ · ω)) (hmeas₁ : ∀ t, Measurable (B₁ t))
    (hmeas₂ : ∀ t, Measurable (B₂ t)) :
    P.map (fun ω ↦ (⟨fun t ↦ B₁ t ω, hcont₁ ω⟩ : C(ℝ≥0, ℝ))) =
      P.map (fun ω ↦ (⟨fun t ↦ B₂ t ω, hcont₂ ω⟩ : C(ℝ≥0, ℝ))) := by
  have := (hB₁.hasLaw_eval 0).isProbabilityMeasure
  let Φ₁ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ B₁ t ω, hcont₁ ω⟩
  let Φ₂ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ B₂ t ω, hcont₂ ω⟩
  have hΦ₁ : Measurable Φ₁ :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hmeas₁ t
  have hΦ₂ : Measurable Φ₂ :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hmeas₂ t
  have hP₁ : IsProbabilityMeasure (P.map Φ₁) :=
    ⟨by rw [Measure.map_apply hΦ₁ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine (Measure.eq_iff_forall_finset_map_evalFinset_eq (P := P.map Φ₁) (Q := P.map Φ₂)).mpr
    fun I ↦ ?_
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset I) hΦ₁,
    Measure.map_map (ContinuousMap.measurable_evalFinset I) hΦ₂,
    show ContinuousMap.evalFinset I ∘ Φ₁ = fun ω ↦ I.restrict (fun t ↦ B₁ t ω) from by
      ext ω t; simp [Φ₁],
    show ContinuousMap.evalFinset I ∘ Φ₂ = fun ω ↦ I.restrict (fun t ↦ B₂ t ω) from by
      ext ω t; simp [Φ₂]]
  exact (hB₁.hasLaw I).map_eq.trans (hB₂.hasLaw I).map_eq.symm

private def pairExpTest (u v : ℝ) (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) : ℝ :=
  Real.exp (-u * max (-sInf (γ '' Set.Icc 0 t)) 0) *
    Real.exp (-v * max (γ t - sInf (γ '' Set.Icc 0 t)) 0)

private lemma measurable_pairExpTest (u v : ℝ) :
    Measurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ pairExpTest u v p.1 p.2) :=
  (Real.continuous_exp.measurable.comp (measurable_const.mul
    (measurable_processRunningInf_pair.neg.max measurable_const))).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      ((continuous_eval_continuousMap_nnreal.measurable.sub
        measurable_processRunningInf_pair).max measurable_const)))

private lemma measurable_pairExpTest_curry (u v : ℝ) (t : ℝ≥0) :
    Measurable (pairExpTest u v t) := by
  have hinf : Measurable (fun γ : C(ℝ≥0, ℝ) ↦ sInf (γ '' Set.Icc 0 t)) := by
    rw [show (fun γ : C(ℝ≥0, ℝ) ↦ sInf (γ '' Set.Icc 0 t)) =
        (fun q : ℝ≥0 × ℝ≥0 × C(ℝ≥0, ℝ) ↦ sInf (q.2.2 '' Set.Icc q.1 (q.1 + q.2.1))) ∘
          fun γ : C(ℝ≥0, ℝ) ↦ (0, t, γ) from by ext γ; simp]
    exact measurable_sInf_Icc_add_continuousMap.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact (Real.continuous_exp.measurable.comp (measurable_const.mul
    (hinf.neg.max measurable_const))).mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul (((ContinuousMap.measurable_eval t).sub hinf).max measurable_const)))

private lemma pairExpTest_le_one {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) :
    ‖pairExpTest u v t γ‖ ≤ 1 := by
  rw [pairExpTest, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hu) (le_max_right _ 0)))
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hv) (le_max_right _ 0))) (Real.exp_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma integral_exp_nnreal_pairExpTest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    {q : ℝ} (hq : 0 < q) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∫ t : ℝ≥0, ∫ ω, pairExpTest u v t ⟨fun s ↦ B s ω, hcont ω⟩ ∂P
        ∂TauCeti.Probability.nnrealExpMeasure q) =
      (√(2 * q) / (√(2 * q) + u)) * (√(2 * q) / (√(2 * q) + v)) := by
  have hP := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Φ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun s ↦ B s ω, hcont ω⟩
  have hΦ_meas : Measurable Φ :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun s _ ↦ hmeas s
  have hsm_un : StronglyMeasurable (Function.uncurry fun (t : ℝ≥0) (ω : Ω) ↦
      pairExpTest u v t (Φ ω)) := ((measurable_pairExpTest u v).comp
    (measurable_fst.prodMk (hΦ_meas.comp measurable_snd))).stronglyMeasurable
  have hsm : StronglyMeasurable (fun t : ℝ≥0 ↦ ∫ ω, pairExpTest u v t (Φ ω) ∂P) :=
    hsm_un.integral_prod_right
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    integral_map measurable_real_toNNReal.aemeasurable hsm.aestronglyMeasurable,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hq]
  simp only [smul_eq_mul]
  let f (x : ℝ) : ℝ := Real.exp (-u * max x 0); let g (y : ℝ) : ℝ := Real.exp (-v * max y 0)
  have hfb (x : ℝ) : |f x| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (le_max_right x 0)
  have hgb (y : ℝ) : |g y| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) (le_max_right y 0)
  have hfac := hB.wienerHopf_bounded_factorization_rebound hmeas hcont h0 hq
    (by fun_prop : Continuous f) (by fun_prop : Continuous g) ⟨1, hfb⟩ ⟨1, hgb⟩
  have h1 : (∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, f (-processRunningInf B t.toNNReal ω) ∂P) = √(2 * q) / (√(2 * q) + u) := by
    rw [← hB.integral_exp_neg_exp_mul_processRunningInf_eq hmeas hcont h0 hq hu]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg _ <| integral_congr_ae
      (ae_of_all _ fun ω ↦ by simp only [f, max_eq_left (neg_nonneg.mpr
        (processRunningInf_nonpos_of_zero (hcont ω) (h0 ω) t.toNNReal))]; ring_nf)
  have h2 : (∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, g (processRunningMax B t.toNNReal ω) ∂P) = √(2 * q) / (√(2 * q) + v) := by
    rw [← hB.integral_exp_neg_exp_neg_mul_processRunningMax_eq hmeas hcont h0 hq hv]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg _ <| integral_congr_ae
      (ae_of_all _ fun ω ↦ by simp only [g, max_eq_left ((h0 ω).symm.trans_le
        (le_processRunningMax_of_mem_Icc (hcont ω) ⟨bot_le, bot_le⟩))])
  rw [← h1, ← h2, ← hfac]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]; rfl

section SingleTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Joint Brownian Wiener–Hopf product law**: at an exponential time `τ ~ Exp(q)` independent of
the continuous pre-Brownian path `B`, the downside `-processRunningInf B (τ ω) ω` and rebound
`B (τ ω) ω - processRunningInf B (τ ω) ω` are measurable and jointly distributed as
`(expMeasure √(2 * q)).prod (expMeasure √(2 * q))`. -/
theorem IsPreBrownianReal.hasLaw_pair_neg_processRunningInf_sub_processRunningInf
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {q : ℝ} (hq : 0 < q)
    (hτ_law : HasLaw (fun ω ↦ (τ ω : ℝ)) (expMeasure q) P)
    (hind : IndepFun (fun ω ↦ (τ ω : ℝ))
      (fun ω ↦ (⟨fun t ↦ B t ω, hcont ω⟩ : C(ℝ≥0, ℝ))) P) :
    HasLaw (fun ω ↦ (-processRunningInf B (τ ω) ω, B (τ ω) ω - processRunningInf B (τ ω) ω))
      ((expMeasure √(2 * q)).prod (expMeasure √(2 * q))) P := by
  have hP := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hθ_pos : 0 < √(2 * q) := Real.sqrt_pos.mpr (by positivity)
  have hprobθ := isProbabilityMeasure_expMeasure hθ_pos
  have hprobq := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hq
  let Φ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ B t ω, hcont ω⟩
  have hΦ_meas : Measurable Φ :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hmeas t
  let D : Ω → ℝ := fun ω ↦ -processRunningInf B (τ ω) ω
  let R : Ω → ℝ := fun ω ↦ B (τ ω) ω - processRunningInf B (τ ω) ω
  have hinf_m := measurable_processRunningInf_pair.comp (hτ.prodMk hΦ_meas)
  have hD_m : Measurable D := hinf_m.neg
  have hR_m : Measurable R :=
    (continuous_eval_continuousMap_nnreal.measurable.comp (hτ.prodMk hΦ_meas)).sub hinf_m
  let U : Ω → Fin 2 → ℝ := fun ω i ↦ if i = 0 then D ω else R ω
  have hU_meas : Measurable U := Measurable.of_eval fun i ↦ by fin_cases i <;> assumption
  have hU_nn : ∀ ω i, 0 ≤ U ω i := fun ω i ↦ by
    fin_cases i
    · exact neg_nonneg.mpr (processRunningInf_nonpos_of_zero (hcont ω) (h0 ω) (τ ω))
    · exact sub_nonneg.mpr (processRunningInf_le_of_mem_Icc (hcont ω) ⟨bot_le, le_rfl⟩)
  have hτ_nn : HasLaw τ (TauCeti.Probability.nnrealExpMeasure q) P := by
    rw [show τ = Real.toNNReal ∘ (fun ω ↦ (τ ω : ℝ)) from by ext; simp,
      TauCeti.Probability.nnrealExpMeasure_def]
    exact (hasLaw_map measurable_real_toNNReal.aemeasurable).comp hτ_law
  have hind_nn : IndepFun τ Φ P := by
    convert hind.comp measurable_real_toNNReal measurable_id using 1 <;> [ext ω; rfl]; simp
  have hpair_law := hind_nn.hasLaw_prod hτ_nn ⟨hΦ_meas.aemeasurable, rfl⟩
  have hU_law : HasLaw U (Measure.pi fun _ : Fin 2 ↦ expMeasure √(2 * q)) P := by
    refine hasLaw_pi_of_forall_integral_prod_exp_neg_eq hU_meas hU_nn (fun _ ↦ hθ_pos) fun n ↦ ?_
    let u : ℝ := (n 0 : ℝ); let v : ℝ := (n 1 : ℝ)
    let F : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun p ↦ pairExpTest u v p.1 p.2
    have hF_m := measurable_pairExpTest u v
    have hF_eq : (fun ω ↦ ∏ i : Fin 2, Real.exp (-(n i : ℝ) * U ω i)) =
        fun ω ↦ F (τ ω, Φ ω) := by
      ext ω; rw [Fin.prod_univ_two]
      have hinf_eq : sInf ((Φ ω) '' Set.Icc 0 (τ ω)) = processRunningInf B (τ ω) ω := rfl
      have hev_eq : Φ ω (τ ω) = B (τ ω) ω := rfl
      dsimp only [U, F, pairExpTest, u, v, D, R]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [hinf_eq, hev_eq,
        max_eq_left (neg_nonneg.mpr (processRunningInf_nonpos_of_zero (hcont ω) (h0 ω) (τ ω))),
        max_eq_left (sub_nonneg.mpr (processRunningInf_le_of_mem_Icc (hcont ω) ⟨bot_le, le_rfl⟩))]
    have hPΦ : IsProbabilityMeasure (P.map Φ) :=
      ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hF_int : Integrable F ((TauCeti.Probability.nnrealExpMeasure q).prod (P.map Φ)) :=
      Integrable.of_bound hF_m.aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ pairExpTest_le_one (Nat.cast_nonneg _) (Nat.cast_nonneg _) p.1 p.2)
    rw [hF_eq]; change (∫ ω, (F ∘ fun ω ↦ (τ ω, Φ ω)) ω ∂P) = _
    rw [hpair_law.integral_comp hF_m.aestronglyMeasurable, integral_prod _ hF_int,
      Fin.prod_univ_two]
    have h_in (t : ℝ≥0) : (∫ γ, F (t, γ) ∂P.map Φ) = ∫ ω, pairExpTest u v t (Φ ω) ∂P :=
      integral_map hΦ_meas.aemeasurable
        ((hF_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    simp_rw [h_in]
    exact integral_exp_nnreal_pairExpTest hB hmeas hcont h0 hq
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hi : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i)
      (Measure.pi fun _ : Fin 2 ↦ expMeasure √(2 * q)) := (iIndepFun_iff_hasLaw_pi_pi fun i ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure √(2 * q)) i).hasLaw).mpr
    ⟨aemeasurable_id, Measure.map_id⟩
  have hprod_eq := (hi.indepFun (by decide : (0 : Fin 2) ≠ 1)).hasLaw_prod
    (measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure √(2 * q)) 0).hasLaw
    (measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure √(2 * q)) 1).hasLaw |>.map_eq
  have hcomp := (hasLaw_map
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).aemeasurable).comp hU_law
  rwa [hprod_eq] at hcomp

/-- Under `hasLaw_pair_neg_processRunningInf_sub_processRunningInf`, the downside
`-processRunningInf B (τ ω) ω` has law `expMeasure √(2 * q)`. -/
theorem IsPreBrownianReal.hasLaw_neg_processRunningInf_expMeasure (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {q : ℝ} (hq : 0 < q)
    (hτ_law : HasLaw (fun ω ↦ (τ ω : ℝ)) (expMeasure q) P)
    (hind : IndepFun (fun ω ↦ (τ ω : ℝ))
      (fun ω ↦ (⟨fun t ↦ B t ω, hcont ω⟩ : C(ℝ≥0, ℝ))) P) :
    HasLaw (fun ω ↦ -processRunningInf B (τ ω) ω) (expMeasure √(2 * q)) P := by
  have hprob := isProbabilityMeasure_expMeasure (Real.sqrt_pos.mpr (by positivity) : 0 < √(2 * q))
  have hfst := (hasLaw_map measurable_fst.aemeasurable).comp
    (hB.hasLaw_pair_neg_processRunningInf_sub_processRunningInf hmeas hcont h0 hτ hq hτ_law hind)
  rwa [Measure.map_fst_prod, measure_univ, one_smul] at hfst

/-- Under `hasLaw_pair_neg_processRunningInf_sub_processRunningInf`, the rebound
`B (τ ω) ω - processRunningInf B (τ ω) ω` has law `expMeasure √(2 * q)`. -/
theorem IsPreBrownianReal.hasLaw_sub_processRunningInf_expMeasure (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {q : ℝ} (hq : 0 < q)
    (hτ_law : HasLaw (fun ω ↦ (τ ω : ℝ)) (expMeasure q) P)
    (hind : IndepFun (fun ω ↦ (τ ω : ℝ))
      (fun ω ↦ (⟨fun t ↦ B t ω, hcont ω⟩ : C(ℝ≥0, ℝ))) P) :
    HasLaw (fun ω ↦ B (τ ω) ω - processRunningInf B (τ ω) ω) (expMeasure √(2 * q)) P := by
  have hprob := isProbabilityMeasure_expMeasure (Real.sqrt_pos.mpr (by positivity) : 0 < √(2 * q))
  have hsnd := (hasLaw_map measurable_snd.aemeasurable).comp
    (hB.hasLaw_pair_neg_processRunningInf_sub_processRunningInf hmeas hcont h0 hτ hq hτ_law hind)
  rwa [Measure.map_snd_prod, measure_univ, one_smul] at hsnd

/-- Under `hasLaw_pair_neg_processRunningInf_sub_processRunningInf`, the downside and rebound are
independent. -/
theorem IsPreBrownianReal.indepFun_neg_processRunningInf_sub_processRunningInf
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {q : ℝ} (hq : 0 < q)
    (hτ_law : HasLaw (fun ω ↦ (τ ω : ℝ)) (expMeasure q) P) (hind : IndepFun (fun ω ↦ (τ ω : ℝ))
      (fun ω ↦ (⟨fun t ↦ B t ω, hcont ω⟩ : C(ℝ≥0, ℝ))) P) :
    IndepFun (fun ω ↦ -processRunningInf B (τ ω) ω)
      (fun ω ↦ B (τ ω) ω - processRunningInf B (τ ω) ω) P :=
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  (indepFun_iff_hasLaw_prodMk_prod
    (hB.hasLaw_neg_processRunningInf_expMeasure hmeas hcont h0 hτ hq hτ_law hind)
    (hB.hasLaw_sub_processRunningInf_expMeasure hmeas hcont h0 hτ hq hτ_law hind)).mpr
    (hB.hasLaw_pair_neg_processRunningInf_sub_processRunningInf hmeas hcont h0 hτ hq hτ_law hind)

/-- Coordinate-process formulation of `hasLaw_pair_neg_processRunningInf_sub_processRunningInf`. -/
theorem IsPreBrownianReal.hasLaw_pair_neg_processRunningInf_sub_processRunningInf_of_eval
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {q : ℝ} (hq : 0 < q)
    (hτ_law : HasLaw (fun ω ↦ (τ ω : ℝ)) (expMeasure q) P)
    (hind : IndepFun (fun ω ↦ (τ ω : ℝ)) (fun ω t ↦ B t ω) P) :
    HasLaw (fun ω ↦ (-processRunningInf B (τ ω) ω, B (τ ω) ω - processRunningInf B (τ ω) ω))
      ((expMeasure √(2 * q)).prod (expMeasure √(2 * q))) P :=
  hB.hasLaw_pair_neg_processRunningInf_sub_processRunningInf hmeas hcont h0 hτ hq hτ_law
    ((indepFun_continuousMap_iff hcont).mpr hind)

end SingleTheorem

end SingleExponentialWienerHopf

/-! ### 4. Sequential Brownian Wiener–Hopf Factorization Across Independent Exponential Arrivals -/

section SequentialExponentialWienerHopf

section TermDef

variable {Ω : Type*}

/-- Alternating Wiener–Hopf sequence across arrival times `θ k = TauCeti.Probability.arrival Δ k`:
at `2 * k`, `B (θ k) - M_k`; at `2 * k + 1`, `B (θ (k + 1)) - M_k`, where
`M_k = sInf ((B · ω) '' Set.Icc (θ k) (θ (k + 1)))`. -/
def sequentialWienerHopfTerm (B : ℝ≥0 → Ω → ℝ) (Δ : ℕ → Ω → ℝ≥0) (m : ℕ) (ω : Ω) : ℝ :=
  let k := m / 2
  let θ₁ := TauCeti.Probability.arrival Δ k ω
  let θ₂ := TauCeti.Probability.arrival Δ (k + 1) ω
  let M := sInf ((fun t ↦ B t ω) '' Set.Icc θ₁ θ₂)
  if m % 2 = 0 then B θ₁ ω - M else B θ₂ ω - M

/-- Definitional unfolding of `ProbabilityTheory.sequentialWienerHopfTerm`. -/
theorem sequentialWienerHopfTerm_def (B : ℝ≥0 → Ω → ℝ) (Δ : ℕ → Ω → ℝ≥0) (m : ℕ) (ω : Ω) :
    sequentialWienerHopfTerm B Δ m ω =
      let k := m / 2
      let θ₁ := TauCeti.Probability.arrival Δ k ω
      let θ₂ := TauCeti.Probability.arrival Δ (k + 1) ω
      let M := sInf ((fun t ↦ B t ω) '' Set.Icc θ₁ θ₂)
      if m % 2 = 0 then B θ₁ ω - M else B θ₂ ω - M := rfl

/-- Evaluation of `sequentialWienerHopfTerm` at even index `2 * k`. -/
@[simp, grind =] theorem sequentialWienerHopfTerm_even (B : ℝ≥0 → Ω → ℝ) (Δ : ℕ → Ω → ℝ≥0)
    (k : ℕ) (ω : Ω) :
    sequentialWienerHopfTerm B Δ (2 * k) ω =
      B (TauCeti.Probability.arrival Δ k ω) ω -
        sInf ((fun t ↦ B t ω) '' Set.Icc (TauCeti.Probability.arrival Δ k ω)
          (TauCeti.Probability.arrival Δ (k + 1) ω)) := by
  simp [sequentialWienerHopfTerm_def]

/-- Evaluation of `sequentialWienerHopfTerm` at odd index `2 * k + 1`. -/
@[simp, grind =] theorem sequentialWienerHopfTerm_odd (B : ℝ≥0 → Ω → ℝ) (Δ : ℕ → Ω → ℝ≥0)
    (k : ℕ) (ω : Ω) :
    sequentialWienerHopfTerm B Δ (2 * k + 1) ω =
      B (TauCeti.Probability.arrival Δ (k + 1) ω) ω -
        sInf ((fun t ↦ B t ω) '' Set.Icc (TauCeti.Probability.arrival Δ k ω)
          (TauCeti.Probability.arrival Δ (k + 1) ω)) := by
  simp [sequentialWienerHopfTerm_def, Nat.add_div_of_dvd_right]

/-- `sequentialWienerHopfTerm B Δ m ω` is nonnegative whenever `B · ω` is continuous. -/
theorem sequentialWienerHopfTerm_nonneg {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (B · ω))
    (Δ : ℕ → Ω → ℝ≥0) (m : ℕ) : 0 ≤ sequentialWienerHopfTerm B Δ m ω := by
  dsimp only [sequentialWienerHopfTerm]
  have hle := TauCeti.Probability.monotone_arrival Δ ω (Nat.le_succ (m / 2))
  have hbdd : BddBelow ((fun t ↦ B t ω) '' Set.Icc (TauCeti.Probability.arrival Δ (m / 2) ω)
      (TauCeti.Probability.arrival Δ (m / 2 + 1) ω)) :=
    (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddBelow
  split_ifs
  · exact sub_nonneg.mpr (csInf_le hbdd ⟨_, ⟨le_rfl, hle⟩, rfl⟩)
  · exact sub_nonneg.mpr (csInf_le hbdd ⟨_, ⟨hle, le_rfl⟩, rfl⟩)

end TermDef

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {Δ : ℕ → Ω → ℝ≥0}

/-- Borel measurability of `sequentialWienerHopfTerm B Δ m`. -/
@[fun_prop] theorem measurable_sequentialWienerHopfTerm (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω)) (hΔ : ∀ n, Measurable (Δ n)) (m : ℕ) :
    Measurable (sequentialWienerHopfTerm B Δ m) := by
  let Φ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ B t ω, hcont ω⟩
  have hΦ : Measurable Φ :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hmeas t
  have hθ₁ := TauCeti.Probability.measurable_arrival hΔ (m / 2)
  have hθ₂ := TauCeti.Probability.measurable_arrival hΔ (m / 2 + 1)
  have hM : Measurable (fun ω ↦ sInf ((fun t ↦ B t ω) '' Set.Icc
      (TauCeti.Probability.arrival Δ (m / 2) ω) (TauCeti.Probability.arrival Δ (m / 2 + 1) ω))) :=
    (show (fun ω ↦ sInf ((fun t ↦ B t ω) '' Set.Icc (TauCeti.Probability.arrival Δ (m / 2) ω)
        (TauCeti.Probability.arrival Δ (m / 2 + 1) ω))) =
      (fun q : ℝ≥0 × ℝ≥0 × C(ℝ≥0, ℝ) ↦ sInf (q.2.2 '' Set.Icc q.1 (q.1 + q.2.1))) ∘
        fun ω ↦ (TauCeti.Probability.arrival Δ (m / 2) ω, Δ (m / 2) ω, Φ ω) from by
      ext ω; simp [Φ, TauCeti.Probability.arrival_succ]) ▸
      measurable_sInf_Icc_add_continuousMap.comp (hθ₁.prodMk ((hΔ _).prodMk hΦ))
  have hB₁ := continuous_eval_continuousMap_nnreal.measurable.comp (hθ₁.prodMk hΦ)
  have hB₂ := continuous_eval_continuousMap_nnreal.measurable.comp (hθ₂.prodMk hΦ)
  rw [show sequentialWienerHopfTerm B Δ m = _ from funext (sequentialWienerHopfTerm_def B Δ m)]
  dsimp only; split_ifs <;> [exact hB₁.sub hM; exact hB₂.sub hM]

/-- Almost surely under `Exp(q)` increments, each closed-interval minimum coincides with the
open-interval infimum `sInf ((B · ω) '' Set.Ioo (arrival Δ k ω) (arrival Δ (k + 1) ω))`. -/
theorem ae_sequentialWienerHopfTerm_Ioo (hcont : ∀ ω, Continuous (B · ω)) {q : ℝ}
    (hΔ_law : ∀ n, HasLaw (fun ω ↦ (Δ n ω : ℝ)) (expMeasure q) P) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, sInf ((fun t ↦ B t ω) ''
        Set.Ioo (TauCeti.Probability.arrival Δ k ω) (TauCeti.Probability.arrival Δ (k + 1) ω)) =
      sInf ((fun t ↦ B t ω) ''
        Set.Icc (TauCeti.Probability.arrival Δ k ω) (TauCeti.Probability.arrival Δ (k + 1) ω)) := by
  have hae : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < Δ k ω := ae_all_iff.mpr fun k ↦
    (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hΔ_law k)).mono fun _ h ↦ NNReal.coe_pos.mp h
  filter_upwards [hae] with ω hω k
  refine sInf_image_Ioo_eq_Icc_of_continuous (hcont ω) ?_
  rw [TauCeti.Probability.arrival_succ]; exact lt_add_of_pos_right _ (hω k)

private lemma iIndepFun_of_comap_le {ι : Type*} {β γ : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSpace (γ i)] {P : Measure Ω}
    {f : ∀ i, Ω → β i} {g : ∀ i, Ω → γ i} (hf : iIndepFun f P)
    (hle : ∀ i, MeasurableSpace.comap (g i) inferInstance ≤
      MeasurableSpace.comap (f i) inferInstance) : iIndepFun g P := by
  classical
  have hP := hf.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  have hex (i : ι) : ∃ t : Set (β i), MeasurableSet t ∧ (i ∈ S → f i ⁻¹' t = g i ⁻¹' s i) := by
    by_cases hi : i ∈ S
    · obtain ⟨t, ht, hteq⟩ := MeasurableSpace.measurableSet_comap.mp
        (hle i _ (MeasurableSpace.measurableSet_comap.mpr ⟨s i, hs i hi, rfl⟩))
      exact ⟨t, ht, fun _ ↦ hteq⟩
    · exact ⟨Set.univ, MeasurableSet.univ, fun h ↦ (hi h).elim⟩
  choose t ht_meas ht_eq using hex
  have hmul := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hf) S (sets := t) fun i _ ↦ ht_meas i
  rw [show (⋂ i ∈ S, g i ⁻¹' s i) = ⋂ i ∈ S, f i ⁻¹' t i by
      ext ω; simp only [mem_iInter]; exact ⟨fun h i hi ↦ ht_eq i hi ▸ h i hi,
        fun h i hi ↦ (ht_eq i hi).symm ▸ h i hi⟩,
    Finset.prod_congr rfl fun i hi ↦ congrArg P (ht_eq i hi).symm, hmul]

private lemma prod_fin_two_mul :
    ∀ (m : ℕ) (f : Fin (2 * m) → ℝ),
      ∏ i : Fin (2 * m), f i = ∏ k : Fin m, f ⟨2 * k.val, by omega⟩ * f ⟨2 * k.val + 1, by omega⟩
  | 0, _ => by simp
  | m + 1, f => by
    let e : Fin (2 * (m + 1)) ≃ Fin ((2 * m + 1) + 1) := finCongr (by omega)
    rw [Fintype.prod_equiv e f (fun j ↦ f (e.symm j)) (fun _ ↦ by simp),
      Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      show (∏ i : Fin (2 * m), f (e.symm i.castSucc.castSucc)) =
        ∏ i : Fin (2 * m), f ⟨i.val, by omega⟩ from Finset.prod_congr rfl fun _ _ ↦ rfl,
      prod_fin_two_mul m fun i ↦ f ⟨i.val, by omega⟩]
    have hlast1 : e.symm (Fin.last (2 * m)).castSucc = ⟨2 * m, by omega⟩ := rfl
    have hlast2 : e.symm (Fin.last (2 * m + 1)) = ⟨2 * m + 1, by omega⟩ := rfl
    rw [hlast1, hlast2]; simp only [Fin.val_castSucc, Fin.val_last]; ring

omit [MeasurableSpace Ω] in
private lemma arrival_eq_sum_fin {m : ℕ} (Δ : ℕ → Ω → ℝ≥0) (k : ℕ) (hk : k ≤ m) (ω : Ω) :
    TauCeti.Probability.arrival Δ k ω = ∑ j : Fin m with j.val < k, Δ j.val ω := by
  rw [TauCeti.Probability.arrival_def]
  refine (Finset.sum_nbij (fun j : Fin m ↦ j.val)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun j₁ _ j₂ _ h ↦ Fin.ext h) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)).symm
  exact ⟨⟨r, (Finset.mem_range.mp hr).trans_le hk⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩

private lemma iIndepFun_piecewiseBrownian {m : ℕ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω)) (a : Fin (m + 1) → ℝ≥0) (ha : Monotone a) :
    iIndepFun (fun (k : Fin m) (ω : Ω) ↦
      (⟨fun s ↦ B (a k.castSucc + min s (a k.succ - a k.castSucc)) ω - B (a k.castSucc) ω,
        ((hcont ω).comp (continuous_const.add (continuous_id.min continuous_const))).sub
          continuous_const⟩ : C(ℝ≥0, ℝ))) P := by
  let W (k : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ :=
    B (a k.castSucc + min s (a k.succ - a k.castSucc)) ω - B (a k.castSucc) ω
  let Ψ (k : Fin m) (ω : Ω) : C(ℝ≥0, ℝ) :=
    ⟨fun s ↦ W k s ω, ((hcont ω).comp (continuous_const.add
      (continuous_id.min continuous_const))).sub continuous_const⟩
  have hGauss : IsGaussianProcess (fun (p : (k : Fin m) × ℝ≥0) ω ↦ W p.1 p.2 ω) P := by
    classical
    refine hB.isGaussianProcess.of_isGaussianProcess fun ⟨k, s⟩ ↦ ?_
    let u := a k.castSucc + min s (a k.succ - a k.castSucc); let t := a k.castSucc
    refine ⟨{t, u},
      { toFun := fun x ↦ x ⟨u, by simp⟩ - x ⟨t, by simp⟩
        map_add' := fun _ _ ↦ by simp; abel
        map_smul' := fun _ _ ↦ by simp; ring },
      fun ω ↦ by simp [W, u, t]⟩
  have hcov : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → ∀ s₁ s₂ : ℝ≥0, cov[W k₁ s₁, W k₂ s₂; P] = 0 := by
    intro k₁ k₂ hne s₁ s₂
    have := (hB.hasLaw_eval 0).isProbabilityMeasure
    wlog hlt : k₁ < k₂ generalizing k₁ k₂ s₁ s₂
    · rw [covariance_comm]; exact this k₂ k₁ hne.symm s₂ s₁ (hne.lt_or_gt.resolve_left hlt)
    let t₁ := a k₁.castSucc; let u₁ := a k₁.castSucc + min s₁ (a k₁.succ - a k₁.castSucc)
    let t₂ := a k₂.castSucc; let u₂ := a k₂.castSucc + min s₂ (a k₂.succ - a k₂.castSucc)
    have hu₁t₂ : u₁ ≤ t₂ := (add_le_add le_rfl (min_le_right _ _)).trans
      ((add_tsub_cancel_of_le (ha (Fin.castSucc_le_succ k₁))).le.trans (ha hlt))
    dsimp only [W]
    rw [covariance_fun_sub_left, covariance_fun_sub_right, covariance_fun_sub_right,
      hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval,
      min_eq_left (hu₁t₂.trans le_self_add), min_eq_left hu₁t₂,
      min_eq_left (le_self_add.trans (hu₁t₂.trans le_self_add)),
      min_eq_left (le_self_add.trans hu₁t₂)]
    · ring
    all_goals first
      | exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
      | exact (hB.isGaussianProcess.hasGaussianLaw_fun_sub).memLp_two
  refine iIndepFun_of_comap_le (IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    hGauss (fun k s ↦ ((hmeas _).sub (hmeas _)).aemeasurable) hcov) fun k ↦ ?_
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense dense_univ,
    MeasurableSpace.comap_iSup]
  refine iSup_le fun s ↦ ?_
  rw [MeasurableSpace.comap_comp]
  have hev : (fun γ : C(ℝ≥0, ℝ) ↦ γ s.val) ∘ Ψ k =
      (fun f : ℝ≥0 → ℝ ↦ f s.val) ∘ (fun ω r ↦ W k r ω) := rfl
  rw [hev, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply s.val).comap_le

private def seqArr {m : ℕ} (d : Fin m → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  ∑ j : Fin m with j.val < k, d j

private def seqPairExp {m : ℕ} (u v : Fin m → ℝ) (d : Fin m → ℝ≥0) (γ : C(ℝ≥0, ℝ)) : ℝ :=
  ∏ k : Fin m,
    Real.exp (-u k * max (γ (seqArr d k.val) -
        sInf (γ '' Set.Icc (seqArr d k.val) (seqArr d k.val + d k))) 0) *
      Real.exp (-v k * max (γ (seqArr d k.val + d k) -
        sInf (γ '' Set.Icc (seqArr d k.val) (seqArr d k.val + d k))) 0)

private lemma measurable_seqPairExp {m : ℕ} (u v : Fin m → ℝ) :
    Measurable (fun p : (Fin m → ℝ≥0) × C(ℝ≥0, ℝ) ↦ seqPairExp u v p.1 p.2) :=
  Finset.measurable_fun_prod _ fun k _ ↦ by
    have ha_m : Measurable (fun p : (Fin m → ℝ≥0) × C(ℝ≥0, ℝ) ↦ seqArr p.1 k.val) :=
      Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst
    have hd_m : Measurable (fun p : (Fin m → ℝ≥0) × C(ℝ≥0, ℝ) ↦ p.1 k) :=
      (measurable_pi_apply k).comp measurable_fst
    have hm1 := continuous_eval_continuousMap_nnreal.measurable.comp (ha_m.prodMk measurable_snd)
    have hm2 := continuous_eval_continuousMap_nnreal.measurable.comp
      ((ha_m.add hd_m).prodMk measurable_snd)
    have hm3 := measurable_sInf_Icc_add_continuousMap.comp
      (ha_m.prodMk (hd_m.prodMk measurable_snd))
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul
      ((hm1.sub hm3).max measurable_const))).mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((hm2.sub hm3).max measurable_const)))

private lemma seqPairExp_norm_le_one {m : ℕ} {u v : Fin m → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) (d : Fin m → ℝ≥0) (γ : C(ℝ≥0, ℝ)) :
    ‖seqPairExp u v d γ‖ ≤ 1 := by
  rw [seqPairExp, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦
    mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
  refine Finset.prod_le_one₀ (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    fun k _ ↦ (mul_le_mul
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hu k)) (le_max_right _ 0)))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hv k)) (le_max_right _ 0)))
      (Real.exp_nonneg _) zero_le_one).trans_eq (mul_one 1)

omit [MeasurableSpace Ω] in
private def stoppedShiftPath (B : ℝ≥0 → Ω → ℝ) (hcont : ∀ ω, Continuous (B · ω))
    (a0 dk : ℝ≥0) (ω : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun s ↦ B (a0 + min s dk) ω - B a0 ω,
    ((hcont ω).comp (continuous_const.add (continuous_id.min continuous_const))).sub
      continuous_const⟩

private lemma integral_stopped_shift_eq {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω)) (f : C(ℝ≥0, ℝ) → ℝ) (hf : Measurable f) (a0 dk : ℝ≥0)
    (hpt : ∀ γ₁ γ₂ : C(ℝ≥0, ℝ), (∀ s ≤ dk, γ₁ s = γ₂ s) → f γ₁ = f γ₂) :
    (∫ ω, f (stoppedShiftPath B hcont a0 dk ω) ∂P) =
      ∫ ω, f ⟨fun s ↦ B s ω, hcont ω⟩ ∂P := by
  let hcont₁ : ∀ ω, Continuous (fun s ↦ B (a0 + s) ω - B a0 ω) := fun ω ↦
    ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  let Φ₁ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun s ↦ B (a0 + s) ω - B a0 ω, hcont₁ ω⟩
  let Φ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun s ↦ B s ω, hcont ω⟩
  have hΦ₁_m : Measurable Φ₁ :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun s _ ↦ (hmeas _).sub (hmeas _)
  have hΦ_m : Measurable Φ :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun s _ ↦ hmeas s
  have h1 : (∫ ω, f (stoppedShiftPath B hcont a0 dk ω) ∂P) = ∫ ω, f (Φ₁ ω) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ hpt _ (Φ₁ ω) fun s hs ↦ by
      simp only [stoppedShiftPath, Φ₁, ContinuousMap.coe_mk, min_eq_left hs])
  have h3 : (∫ γ, f γ ∂P.map Φ₁) = ∫ γ, f γ ∂P.map Φ := congrArg (fun ν ↦ ∫ γ, f γ ∂ν)
    (map_continuousMap_eq_of_isPreBrownianReal (hB.shift a0) hB hcont₁ hcont
      (fun s ↦ (hmeas _).sub (hmeas _)) hmeas)
  exact h1.trans ((integral_map hΦ₁_m.aemeasurable hf.aestronglyMeasurable).symm.trans
    (h3.trans (integral_map hΦ_m.aemeasurable hf.aestronglyMeasurable)))

omit [MeasurableSpace Ω] in
private lemma pairExpTest_eq_piece {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (B · ω))
    (u v : ℝ) (a0 dk : ℝ≥0) (γ : C(ℝ≥0, ℝ)) (hγ : ∀ s ≤ dk, γ s = B (a0 + s) ω - B a0 ω) :
    Real.exp (-u * max (B a0 ω - sInf ((fun t ↦ B t ω) '' Set.Icc a0 (a0 + dk))) 0) *
      Real.exp (-v * max (B (a0 + dk) ω - sInf ((fun t ↦ B t ω) '' Set.Icc a0 (a0 + dk))) 0) =
      pairExpTest u v dk γ := by
  have hshift := sInf_image_Icc_shift_eq_add_processRunningInf hcont (le_self_add : a0 ≤ a0 + dk)
  rw [add_tsub_cancel_left] at hshift
  have himg : γ '' Set.Icc 0 dk = (fun s ↦ B (a0 + s) ω - B a0 ω) '' Set.Icc 0 dk :=
    Set.image_congr fun s hs ↦ hγ s hs.2
  have hsub_eq : sInf (γ '' Set.Icc 0 dk) =
      sInf ((fun t ↦ B t ω) '' Set.Icc a0 (a0 + dk)) - B a0 ω := by
    rw [himg, ← processRunningInf_def]; exact eq_sub_iff_add_eq'.mpr hshift.symm
  rw [pairExpTest, hsub_eq, hγ dk le_rfl]; congr 2 <;> ring_nf

private lemma integral_prod_stopped_shift_eq {m : ℕ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω)) (a : Fin (m + 1) → ℝ≥0) (ha : Monotone a)
    (f : Fin m → C(ℝ≥0, ℝ) → ℝ) (hf : ∀ k, Measurable (f k))
    (hpt : ∀ k (γ₁ γ₂ : C(ℝ≥0, ℝ)),
      (∀ s ≤ a k.succ - a k.castSucc, γ₁ s = γ₂ s) → f k γ₁ = f k γ₂) :
    (∫ ω, ∏ k : Fin m, f k (stoppedShiftPath B hcont (a k.castSucc)
        (a k.succ - a k.castSucc) ω) ∂P) =
      ∏ k : Fin m, ∫ ω, f k ⟨fun s ↦ B s ω, hcont ω⟩ ∂P := by
  have hΨ_ind : iIndepFun (fun (k : Fin m) ω ↦ stoppedShiftPath B hcont (a k.castSucc)
      (a k.succ - a k.castSucc) ω) P :=
    iIndepFun_piecewiseBrownian hB hmeas hcont a ha
  have hΨ_m (k : Fin m) : Measurable (stoppedShiftPath B hcont (a k.castSucc)
      (a k.succ - a k.castSucc)) :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun s _ ↦ (hmeas _).sub (hmeas _)
  rw [hΨ_ind.integral_fun_prod_comp (f := f) (fun k ↦ (hΨ_m k).aemeasurable)
    fun k ↦ (hf k).aestronglyMeasurable]
  exact Finset.prod_congr rfl fun k _ ↦ integral_stopped_shift_eq hB hmeas hcont (f k) (hf k)
    (a k.castSucc) (a k.succ - a k.castSucc) (hpt k)

omit [MeasurableSpace Ω] in
private lemma seqArr_mono {m : ℕ} (d : Fin m → ℝ≥0) :
    Monotone (fun k : Fin (m + 1) ↦ seqArr d k.val) :=
  fun _ _ hij ↦ Finset.sum_le_sum_of_subset fun _ hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.trans_le hij⟩

omit [MeasurableSpace Ω] in
private lemma seqArr_succ_sub {m : ℕ} (d : Fin m → ℝ≥0) (k : Fin m) :
    seqArr d k.succ.val - seqArr d k.castSucc.val = d k := by
  have hset : Finset.univ.filter (fun j : Fin m ↦ j.val < k.val + 1) =
      insert k (Finset.univ.filter (fun j : Fin m ↦ j.val < k.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  dsimp only [seqArr]
  rw [Fin.val_succ, hset, Finset.sum_insert (by simp), Fin.val_castSucc, add_comm]
  exact add_tsub_cancel_left _ _

private lemma integral_piecewise_shift_prod_eq {m : ℕ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω)) (u v : Fin m → ℝ) (d : Fin m → ℝ≥0) :
    (∫ ω, seqPairExp u v d ⟨fun s ↦ B s ω, hcont ω⟩ ∂P) =
      ∏ k : Fin m, ∫ ω, pairExpTest (u k) (v k) (d k) ⟨fun s ↦ B s ω, hcont ω⟩ ∂P := by
  let a : Fin (m + 1) → ℝ≥0 := fun k ↦ seqArr d k.val
  have h_eq : (∫ ω, seqPairExp u v d ⟨fun s ↦ B s ω, hcont ω⟩ ∂P) = ∫ ω, ∏ k : Fin m,
      pairExpTest (u k) (v k) (d k)
        (stoppedShiftPath B hcont (a k.castSucc) (a k.succ - a k.castSucc) ω) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [seqPairExp, ContinuousMap.coe_mk]
    refine Finset.prod_congr rfl fun k _ ↦ pairExpTest_eq_piece (hcont ω) (u k) (v k)
      (seqArr d k.val) (d k) _ fun s hs ↦ ?_
    simp only [stoppedShiftPath, ContinuousMap.coe_mk, a]
    rw [seqArr_succ_sub d k, min_eq_left hs, Fin.val_castSucc]
  have h_prod := integral_prod_stopped_shift_eq hB hmeas hcont a (seqArr_mono d)
    (fun k ↦ pairExpTest (u k) (v k) (d k))
    (fun k ↦ measurable_pairExpTest_curry (u k) (v k) (d k))
    fun k γ₁ γ₂ h ↦ by
      have h' : ∀ s ≤ d k, γ₁ s = γ₂ s := fun s hs ↦ h s (hs.trans_eq (seqArr_succ_sub d k).symm)
      have himg : γ₁ '' Set.Icc 0 (d k) = γ₂ '' Set.Icc 0 (d k) :=
        Set.image_congr fun s hs ↦ h' s hs.2
      rw [pairExpTest, pairExpTest, himg, h' (d k) le_rfl]
  exact h_eq.trans h_prod

/-- **Sequential joint finite-dimensional product law**: for any `m : ℕ`, the first `2 * m` terms
of `sequentialWienerHopfTerm B Δ` have product law `Measure.pi fun _ ↦ expMeasure √(2 * q)`. -/
theorem IsPreBrownianReal.hasLaw_pi_sequentialWienerHopfTerm (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    (hΔ_meas : ∀ n, Measurable (Δ n)) (hΔ_ind : iIndepFun Δ P) {q : ℝ} (hq : 0 < q)
    (hΔ_law : ∀ n, HasLaw (fun ω ↦ (Δ n ω : ℝ)) (expMeasure q) P) (hind : IndepFun
      (fun ω n ↦ Δ n ω) (fun ω ↦ (⟨fun t ↦ B t ω, hcont ω⟩ : C(ℝ≥0, ℝ))) P) (m : ℕ) :
    HasLaw (fun ω (i : Fin (2 * m)) ↦ sequentialWienerHopfTerm B Δ i.val ω)
      (Measure.pi fun _ : Fin (2 * m) ↦ expMeasure √(2 * q)) P := by
  have hP := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hθ_pos : 0 < √(2 * q) := Real.sqrt_pos.mpr (by positivity)
  have hprobq := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hq
  let Φ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ B t ω, hcont ω⟩
  have hΦ_meas : Measurable Φ :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hmeas t
  let U : Ω → Fin (2 * m) → ℝ := fun ω i ↦ sequentialWienerHopfTerm B Δ i.val ω
  have hU_meas : Measurable U :=
    Measurable.of_eval fun i ↦ measurable_sequentialWienerHopfTerm hmeas hcont hΔ_meas i.val
  have hU_nonneg : ∀ ω i, 0 ≤ U ω i := fun ω i ↦ sequentialWienerHopfTerm_nonneg (hcont ω) Δ i.val
  refine hasLaw_pi_of_forall_integral_prod_exp_neg_eq hU_meas hU_nonneg (fun _ ↦ hθ_pos) fun n ↦ ?_
  let u (k : Fin m) : ℝ := (n ⟨2 * k.val, by omega⟩ : ℝ)
  let v (k : Fin m) : ℝ := (n ⟨2 * k.val + 1, by omega⟩ : ℝ)
  let G (p : (Fin m → ℝ≥0) × C(ℝ≥0, ℝ)) : ℝ := seqPairExp u v p.1 p.2
  have hG_meas : Measurable G := measurable_seqPairExp u v
  let Δ_fin : Ω → Fin m → ℝ≥0 := fun ω k ↦ Δ k.val ω
  have hΔ_fin_law : HasLaw Δ_fin (Measure.pi fun _ : Fin m ↦
      TauCeti.Probability.nnrealExpMeasure q) P :=
    (hΔ_ind.precomp Fin.val_injective).hasLaw_pi fun k ↦ by
      have hcomp : (fun ω ↦ Δ k.val ω) = Real.toNNReal ∘ (fun ω ↦ (Δ k.val ω : ℝ)) := by ext; simp
      change HasLaw (fun ω ↦ Δ k.val ω) (TauCeti.Probability.nnrealExpMeasure q) P
      rw [hcomp, TauCeti.Probability.nnrealExpMeasure_def]
      exact (hasLaw_map measurable_real_toNNReal.aemeasurable).comp (hΔ_law k.val)
  have hpair_law : HasLaw (fun ω ↦ (Δ_fin ω, Φ ω))
      ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.nnrealExpMeasure q).prod (P.map Φ)) P :=
    (hind.comp (Measurable.of_eval fun (k : Fin m) ↦ measurable_pi_apply k.val)
      measurable_id).hasLaw_prod hΔ_fin_law ⟨hΦ_meas.aemeasurable, rfl⟩
  have hG_eq : (fun ω ↦ ∏ i : Fin (2 * m), Real.exp (-(n i : ℝ) * U ω i)) =
      fun ω ↦ G (Δ_fin ω, Φ ω) := by
    ext ω; rw [prod_fin_two_mul]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    have ha_k : seqArr (Δ_fin ω) k.val = TauCeti.Probability.arrival Δ k.val ω :=
      (arrival_eq_sum_fin Δ k.val k.isLt.le ω).symm
    have hθ_succ : TauCeti.Probability.arrival Δ (k.val + 1) ω =
        seqArr (Δ_fin ω) k.val + Δ_fin ω k := by rw [TauCeti.Probability.arrival_succ, ha_k]
    have he1 : Φ ω (seqArr (Δ_fin ω) k.val) -
        sInf ((Φ ω) '' Set.Icc (seqArr (Δ_fin ω) k.val) (seqArr (Δ_fin ω) k.val + Δ_fin ω k)) =
        sequentialWienerHopfTerm B Δ (2 * k.val) ω := by
      rw [sequentialWienerHopfTerm_even, ← ha_k, hθ_succ]; rfl
    have he2 : Φ ω (seqArr (Δ_fin ω) k.val + Δ_fin ω k) -
        sInf ((Φ ω) '' Set.Icc (seqArr (Δ_fin ω) k.val) (seqArr (Δ_fin ω) k.val + Δ_fin ω k)) =
        sequentialWienerHopfTerm B Δ (2 * k.val + 1) ω := by
      rw [sequentialWienerHopfTerm_odd, ← ha_k, hθ_succ]; rfl
    dsimp only [U, G, seqPairExp, u, v]
    rw [he1, he2, max_eq_left (sequentialWienerHopfTerm_nonneg (hcont ω) Δ (2 * k.val)),
      max_eq_left (sequentialWienerHopfTerm_nonneg (hcont ω) Δ (2 * k.val + 1))]
  have hPΦ : IsProbabilityMeasure (P.map Φ) :=
    ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hG_int : Integrable G
      ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.nnrealExpMeasure q).prod (P.map Φ)) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦
      seqPairExp_norm_le_one (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _) p.1 p.2)
  rw [hG_eq]; change (∫ ω, (G ∘ fun ω ↦ (Δ_fin ω, Φ ω)) ω ∂P) = _
  rw [hpair_law.integral_comp hG_meas.aestronglyMeasurable, integral_prod _ hG_int]
  have h_d (d : Fin m → ℝ≥0) : (∫ γ, G (d, γ) ∂P.map Φ) =
      ∏ k : Fin m, ∫ ω, pairExpTest (u k) (v k) (d k) (Φ ω) ∂P :=
    (integral_map hΦ_meas.aemeasurable ((hG_meas.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).trans
      (integral_piecewise_shift_prod_eq hB hmeas hcont u v d)
  simp_rw [h_d]
  rw [integral_fintype_prod_eq_prod (fun k t ↦ ∫ ω, pairExpTest (u k) (v k) t (Φ ω) ∂P),
    prod_fin_two_mul]
  exact Finset.prod_congr rfl fun k _ ↦ integral_exp_nnreal_pairExpTest hB hmeas hcont h0 hq
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Sequential Brownian Wiener–Hopf independence**: across i.i.d. `Exp(q)` arrival intervals
independent of `B`, the sequence `sequentialWienerHopfTerm B Δ` is mutually independent. -/
theorem IsPreBrownianReal.iIndepFun_sequentialWienerHopfTerm (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    (hΔ_meas : ∀ n, Measurable (Δ n)) (hΔ_ind : iIndepFun Δ P) {q : ℝ} (hq : 0 < q)
    (hΔ_law : ∀ n, HasLaw (fun ω ↦ (Δ n ω : ℝ)) (expMeasure q) P) (hind : IndepFun
      (fun ω n ↦ Δ n ω) (fun ω ↦ (⟨fun t ↦ B t ω, hcont ω⟩ : C(ℝ≥0, ℝ))) P) :
    iIndepFun (sequentialWienerHopfTerm B Δ) P := by
  have hP := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hprobθ := isProbabilityMeasure_expMeasure (Real.sqrt_pos.mpr (by positivity) : 0 < √(2 * q))
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let m : ℕ := S.sup id + 1
  have hpi := hB.hasLaw_pi_sequentialWienerHopfTerm hmeas hcont h0 hΔ_meas hΔ_ind hq hΔ_law hind m
  have hfin_ind : iIndepFun (fun (i : Fin (2 * m)) ω ↦ sequentialWienerHopfTerm B Δ i.val ω) P :=
    (iIndepFun_iff_hasLaw_pi_pi fun i ↦ by
      have h1 := (hasLaw_map (measurable_pi_apply i).aemeasurable).comp hpi
      rwa [(measurePreserving_eval (fun _ : Fin (2 * m) ↦ expMeasure √(2 * q)) i).map_eq] at h1
      ).mpr hpi
  let S' : Finset (Fin (2 * m)) := S.attach.map ⟨fun x ↦ ⟨x.val, by
      have hle := Finset.le_sup (f := id) x.property; dsimp only [id_eq] at hle; omega⟩,
    fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)⟩
  have hS' := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hfin_ind) S'
    (sets := fun i ↦ sets i.val) fun i hi ↦ by
      rcases Finset.mem_map.mp hi with ⟨x, _, rfl⟩; exact hsets x.val x.property
  rw [show (⋂ i ∈ S, sequentialWienerHopfTerm B Δ i ⁻¹' sets i) =
      ⋂ i ∈ S', (fun ω ↦ sequentialWienerHopfTerm B Δ i.val ω) ⁻¹' sets i.val by
    ext ω; simp only [mem_iInter, mem_preimage, S', Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists, forall_exists_index]
    exact ⟨fun h _ x hx hfx ↦ hfx ▸ h x hx, fun h x hx ↦ h _ x hx rfl⟩,
    show ∏ i ∈ S, P (sequentialWienerHopfTerm B Δ i ⁻¹' sets i) =
      ∏ i ∈ S', P ((fun ω ↦ sequentialWienerHopfTerm B Δ i.val ω) ⁻¹' sets i.val) by
    rw [Finset.prod_map]; exact (Finset.prod_attach S _).symm, hS']

/-- **Sequential Brownian Wiener–Hopf marginal exponential law**: every term
`sequentialWienerHopfTerm B Δ m` has law `expMeasure √(2 * q)`. -/
theorem IsPreBrownianReal.hasLaw_sequentialWienerHopfTerm (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    (hΔ_meas : ∀ n, Measurable (Δ n)) (hΔ_ind : iIndepFun Δ P) {q : ℝ} (hq : 0 < q)
    (hΔ_law : ∀ n, HasLaw (fun ω ↦ (Δ n ω : ℝ)) (expMeasure q) P) (hind : IndepFun
      (fun ω n ↦ Δ n ω) (fun ω ↦ (⟨fun t ↦ B t ω, hcont ω⟩ : C(ℝ≥0, ℝ))) P) (m : ℕ) :
    HasLaw (sequentialWienerHopfTerm B Δ m) (expMeasure √(2 * q)) P := by
  have hprobθ := isProbabilityMeasure_expMeasure (Real.sqrt_pos.mpr (by positivity) : 0 < √(2 * q))
  have h1 := (hasLaw_map (measurable_pi_apply (⟨m, by omega⟩ : Fin (2 * (m + 1)))).aemeasurable
    ).comp (hB.hasLaw_pi_sequentialWienerHopfTerm hmeas hcont h0 hΔ_meas hΔ_ind hq hΔ_law hind
      (m + 1))
  rwa [Function.comp_def, (measurePreserving_eval
    (fun _ : Fin (2 * (m + 1)) ↦ expMeasure √(2 * q)) ⟨m, by omega⟩).map_eq] at h1

/-- Coordinate-process formulation of `iIndepFun_sequentialWienerHopfTerm`. -/
theorem IsPreBrownianReal.iIndepFun_sequentialWienerHopfTerm_of_eval (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    (hΔ_meas : ∀ n, Measurable (Δ n)) (hΔ_ind : iIndepFun Δ P) {q : ℝ} (hq : 0 < q)
    (hΔ_law : ∀ n, HasLaw (fun ω ↦ (Δ n ω : ℝ)) (expMeasure q) P)
    (hind : IndepFun (fun ω n ↦ Δ n ω) (fun ω t ↦ B t ω) P) :
    iIndepFun (sequentialWienerHopfTerm B Δ) P :=
  hB.iIndepFun_sequentialWienerHopfTerm hmeas hcont h0 hΔ_meas hΔ_ind hq hΔ_law
    ((indepFun_continuousMap_iff hcont).mpr hind)

end SequentialExponentialWienerHopf

/-! ### 5. Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

private lemma measurable_gluedPathMap : Measurable (fun ω : ℕ → C(unitInterval, ℝ) ↦
    (⟨fun t ↦ gluedWienerProcess t ω, continuous_gluedWienerProcess ω⟩ : C(ℝ≥0, ℝ))) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
    measurable_gluedWienerProcess t

private lemma isPreBrownianReal_glued_prod {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] : IsPreBrownianReal (fun t (p : (ℕ → C(unitInterval, ℝ)) × α) ↦
      gluedWienerProcess t p.1) (stdWienerInfinitePi.prod ν) :=
  ⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp measurePreserving_fst.hasLaw⟩

/-- **Canonical Wiener-space witness**: `gluedWienerProcess` has exponent `w ↦ w ^ 2 / 2`. -/
theorem hasLaplaceExponent_gluedWienerProcess :
    HasLaplaceExponent stdWienerInfinitePi (brownianRealExtend gluedWienerProcess)
      (fun w ↦ w ^ 2 / 2) :=
  isPreBrownianReal_gluedWienerProcess.hasLaplaceExponent
    measurable_gluedWienerProcess continuous_gluedWienerProcess gluedWienerProcess_zero

/-- **Positive exponential-horizon witness** on `stdWienerInfinitePi.prod (expMeasure 1)`. -/
theorem exists_gluedWiener_exp_wienerHopf_witness :
    let P := stdWienerInfinitePi.prod (expMeasure 1)
    let B : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) × ℝ → ℝ := fun t p ↦ gluedWienerProcess t p.1
    let τ : (ℕ → C(unitInterval, ℝ)) × ℝ → ℝ≥0 := fun p ↦ p.2.toNNReal
    Nontrivial ((ℕ → C(unitInterval, ℝ)) × ℝ) ∧ IsProbabilityMeasure P ∧
      HasLaplaceExponent P (brownianRealExtend B) (fun w ↦ w ^ 2 / 2) ∧
      HasLaw (fun p ↦ -processRunningInf B (τ p) p) (expMeasure √2) P ∧
      HasLaw (fun p ↦ B (τ p) p - processRunningInf B (τ p) p) (expMeasure √2) P ∧
      IndepFun (fun p ↦ -processRunningInf B (τ p) p)
        (fun p ↦ B (τ p) p - processRunningInf B (τ p) p) P ∧
      HasLaw (fun p ↦ (-processRunningInf B (τ p) p, B (τ p) p - processRunningInf B (τ p) p))
        ((expMeasure √2).prod (expMeasure √2)) P := by
  let P := stdWienerInfinitePi.prod (expMeasure 1)
  let B : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) × ℝ → ℝ := fun t p ↦ gluedWienerProcess t p.1
  let τ : (ℕ → C(unitInterval, ℝ)) × ℝ → ℝ≥0 := fun p ↦ p.2.toNNReal
  have hprob1 := isProbabilityMeasure_expMeasure one_pos
  have hB := isPreBrownianReal_glued_prod (expMeasure 1)
  have hmeas (t : ℝ≥0) : Measurable (B t) := (measurable_gluedWienerProcess t).comp measurable_fst
  have hcont (p : (ℕ → C(unitInterval, ℝ)) × ℝ) : Continuous (B · p) :=
    continuous_gluedWienerProcess p.1
  have h0 (p : (ℕ → C(unitInterval, ℝ)) × ℝ) : B 0 p = 0 := gluedWienerProcess_zero p.1
  have hτ_law : HasLaw (fun p ↦ (τ p : ℝ)) (expMeasure 1) P :=
    measurePreserving_snd.hasLaw.congr <| by
      filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_pos_expMeasure 1)] with p hp; exact Real.coe_toNNReal p.2 hp.le
  have hind : IndepFun (fun p ↦ (τ p : ℝ)) (fun p ↦ (⟨fun t ↦ B t p, hcont p⟩ : C(ℝ≥0, ℝ))) P :=
    (indepFun_prod measurable_gluedPathMap measurable_id).symm.comp
      measurable_real_toNNReal.coe_nnreal_real measurable_id
  have hsqrt : √(2 * (1 : ℝ)) = √2 := by rw [mul_one]
  exact ⟨inferInstance, inferInstance, hB.hasLaplaceExponent hmeas hcont h0,
    hsqrt ▸ hB.hasLaw_neg_processRunningInf_expMeasure hmeas hcont h0 measurable_snd.real_toNNReal
      one_pos hτ_law hind,
    hsqrt ▸ hB.hasLaw_sub_processRunningInf_expMeasure hmeas hcont h0 measurable_snd.real_toNNReal
      one_pos hτ_law hind,
    hB.indepFun_neg_processRunningInf_sub_processRunningInf hmeas hcont h0
      measurable_snd.real_toNNReal one_pos hτ_law hind,
    hsqrt ▸ hB.hasLaw_pair_neg_processRunningInf_sub_processRunningInf hmeas hcont h0
      measurable_snd.real_toNNReal one_pos hτ_law hind⟩

/-- **Positive sequential Wiener–Hopf witness** on
`stdWienerInfinitePi.prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)`. -/
theorem exists_gluedWiener_sequential_wienerHopf_witness :
    let P := stdWienerInfinitePi.prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
    let B : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ) → ℝ := fun t p ↦ gluedWienerProcess t p.1
    let Δ : ℕ → (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ) → ℝ≥0 := fun n p ↦ (p.2 n).toNNReal
    Nontrivial ((ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ)) ∧ IsProbabilityMeasure P ∧
      iIndepFun (sequentialWienerHopfTerm B Δ) P ∧
      ∀ m : ℕ, HasLaw (sequentialWienerHopfTerm B Δ m) (expMeasure √2) P := by
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let P := stdWienerInfinitePi.prod ν
  let B : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ) → ℝ := fun t p ↦ gluedWienerProcess t p.1
  let Δ : ℕ → (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ) → ℝ≥0 := fun n p ↦ (p.2 n).toNNReal
  have hprob1 := isProbabilityMeasure_expMeasure one_pos; have hB := isPreBrownianReal_glued_prod ν
  have hmeas (t : ℝ≥0) : Measurable (B t) := (measurable_gluedWienerProcess t).comp measurable_fst
  have hcont (p : (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ)) : Continuous (B · p) :=
    continuous_gluedWienerProcess p.1
  have h0 (p : (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ)) : B 0 p = 0 := gluedWienerProcess_zero p.1
  have hΔ_meas (n : ℕ) : Measurable (Δ n) :=
    ((measurable_pi_apply n).comp measurable_snd).real_toNNReal
  have hΔ_ind : iIndepFun Δ P := by
    let Δ₀ : ℕ → (ℕ → ℝ) → ℝ≥0 := fun n x ↦ (x n).toNNReal
    have hi₀ : iIndepFun Δ₀ ν := (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ measurable_id).comp (fun _ x ↦ x.toNNReal) fun _ ↦ measurable_real_toNNReal
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have hs_meas : MeasurableSet (⋂ i ∈ S, Δ₀ i ⁻¹' sets i) := MeasurableSet.biInter
      S.countable_toSet fun i hi ↦ ((measurable_pi_apply i).real_toNNReal) (hsets i hi)
    have hmp_snd : MeasurePreserving Prod.snd P ν := measurePreserving_snd
    rw [show (⋂ i ∈ S, Δ i ⁻¹' sets i) = Prod.snd ⁻¹' (⋂ i ∈ S, Δ₀ i ⁻¹' sets i) by
        ext p; simp [Δ, Δ₀], hmp_snd.measure_preimage hs_meas.nullMeasurableSet,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi₀) S hsets]
    exact Finset.prod_congr rfl fun i hi ↦ (hmp_snd.measure_preimage
      (show MeasurableSet (Δ₀ i ⁻¹' sets i) from
        ((measurable_pi_apply i).real_toNNReal) (hsets i hi)).nullMeasurableSet).symm
  have hΔ_law (n : ℕ) : HasLaw (fun p ↦ (Δ n p : ℝ)) (expMeasure 1) P := by
    have hmp := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure (1 : ℝ)) n).comp
      (measurePreserving_snd (μ := stdWienerInfinitePi) (ν := ν))
    exact hmp.hasLaw.congr <| by
      filter_upwards [hmp.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)]
        with p hp; exact Real.coe_toNNReal (p.2 n) hp.le
  have hind : IndepFun (fun p n ↦ Δ n p) (fun p ↦ (⟨fun t ↦ B t p, hcont p⟩ : C(ℝ≥0, ℝ))) P :=
    (indepFun_prod measurable_gluedPathMap measurable_id).symm.comp
      (Measurable.of_eval fun n ↦ (measurable_pi_apply n).real_toNNReal) measurable_id
  have hsqrt : √(2 * (1 : ℝ)) = √2 := by rw [mul_one]
  exact ⟨inferInstance, inferInstance,
    hB.iIndepFun_sequentialWienerHopfTerm hmeas hcont h0 hΔ_meas hΔ_ind one_pos hΔ_law hind,
    fun m ↦ hsqrt ▸ hB.hasLaw_sequentialWienerHopfTerm hmeas hcont h0 hΔ_meas hΔ_ind
      one_pos hΔ_law hind m⟩

/-- **Sharpness**: the zero path is not pre-Brownian under `expMeasure q` (`q > 0`). -/
theorem not_isPreBrownianReal_zero_expMeasure {q : ℝ} (hq : 0 < q) :
    ¬ IsPreBrownianReal (fun (_ : ℝ≥0) (_ : ℝ) ↦ (0 : ℝ)) (expMeasure q) := by
  intro h; have hprob := isProbabilityMeasure_expMeasure hq
  have h0 := congrArg (fun μ : Measure ℝ ↦ μ {0}) (h.hasLaw_eval 1).map_eq.symm
  rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply_of_mem (mem_singleton 0),
    (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton 0] at h0; exact zero_ne_one h0

/-- **Sharpness**: even when `τ ~ Exp(q)` (`q > 0`), the deterministic zero path has
`-processRunningInf (fun _ _ ↦ 0) (τ x) x = 0`, failing the `expMeasure √(2 * q)` law. -/
theorem not_hasLaw_neg_processRunningInf_zero_path {q : ℝ} (hq : 0 < q) :
    ¬ HasLaw (fun x : ℝ ↦ -processRunningInf (fun _ _ ↦ (0 : ℝ)) x.toNNReal x)
      (expMeasure √(2 * q)) (expMeasure q) := by
  intro h; have hprob := isProbabilityMeasure_expMeasure hq
  have hconst : (fun x : ℝ ↦ -processRunningInf (fun _ _ ↦ (0 : ℝ)) x.toNNReal x) = fun _ ↦ 0 := by
    ext x; rw [processRunningInf_def, show (fun _ : ℝ≥0 ↦ (0 : ℝ)) '' Set.Icc 0 x.toNNReal = {0}
      from by ext y; simp, csInf_singleton, neg_zero]
  have h0 := congrArg (· ({0} : Set ℝ)) (hconst ▸ h.map_eq.symm)
  rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply_of_mem (mem_singleton 0),
    (TauCeti.Probability.nullSingletonClass_expMeasure √(2 * q)).measure_singleton 0] at h0
  exact zero_ne_one h0
end Witnesses
end ProbabilityTheory
