module

public import PaperLib.Probability.PureJumpProcess.JumpChain
public import PaperLib.Probability.PureJumpProcess.MatrixDuhamel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Conditional Waiting-Time Integrals and Finite-State CTMC Semigroup Identity

Conditional waiting-time exponential integration along `ProbabilityTheory.jumpChainLaw`, the
finite-state renewal integral equation, identification with the matrix exponential semigroup
`NormedSpace.exp (t • jumpOpMatrix Δ Φ)`, and exact two-state `Bool` semigroup and absorption
witnesses.

## Main declarations

* `condExp_intervalIntegral_jumpInterval`, `setIntegral_intervalIntegral_jumpInterval`.
* `integral_jumpProcess_renewal`, `integral_jumpProcess_eq_exp_smul_mulVec`.
* `boolFlipJumpMap`, `boolFlipJumpRate`, `isMarkovGenerator_boolFlip`,
  `integral_jumpProcess_boolFlip_eq`, `boolAbsorbJumpRate`, `ae_jumpProcess_boolAbsorb_true`,
  `jumpProcess_boolAbsorb_false_prob`, `exists_not_isMarkovGenerator_jumpOpMatrix`.

## References

* Quentin Badolle, Ankit Gupta, Mustafa Khammash, *Unbiased Estimation of Second-Order Parameter
  Sensitivities for Stochastic Reaction Networks*, arXiv:2410.11471 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### 1. Conditional Waiting Integral (`lemma:for_second_part`) -/

section ConditionalWaitingIntegral
variable {S ι : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype ι]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma jumpIntervalLen_eq_min {T : ℝ≥0} {l : ℕ} {ω : ℕ → S × ℝ≥0∞}
    (hω : jumpTime ω l < (T : ℝ≥0∞)) :
    ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) - (min (jumpTime ω l) (T : ℝ≥0∞))).toReal =
      (min (ω (l + 1)).2 ((T : ℝ≥0∞) - jumpTime ω l)).toReal := by
  rw [min_eq_left hω.le, jumpTime_succ]; congr 1
  rcases le_or_gt (jumpTime ω l + (ω (l + 1)).2) (T : ℝ≥0∞) with hsum | hsum
  · rw [min_eq_left hsum, ENNReal.add_sub_cancel_left (ne_top_of_lt hω),
      min_eq_left (ENNReal.le_sub_of_add_le_left (ne_top_of_lt hω) hsum)]
  · rw [min_eq_right hsum.le, min_eq_right (tsub_le_iff_left.mpr hsum.le)]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma jumpIntervalLen_le {T : ℝ≥0} {l : ℕ} {ω : ℕ → S × ℝ≥0∞}
    (hω : jumpTime ω l < (T : ℝ≥0∞)) :
    ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) - (min (jumpTime ω l) (T : ℝ≥0∞))).toReal ≤
      (T : ℝ) - (jumpTime ω l).toReal := by
  rw [jumpIntervalLen_eq_min hω]
  have h1 := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top tsub_le_self)
    (min_le_right (ω (l + 1)).2 ((T : ℝ≥0∞) - jumpTime ω l))
  rwa [ENNReal.toReal_sub_of_le hω.le ENNReal.coe_ne_top, ENNReal.coe_toReal] at h1

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma intervalIntegral_jumpInterval_eq_Ioc {T : ℝ≥0} {l : ℕ} {g g' : ℝ → ℝ}
    (hg_ae : g =ᵐ[volume.restrict (Set.Ioc 0 (T : ℝ))] g') {ω : ℕ → S × ℝ≥0∞}
    (hω : jumpTime ω l < (T : ℝ≥0∞)) :
    ∫ s in Set.Ioc (0 : ℝ) (T : ℝ), (if s ≤ max ((T : ℝ) - (jumpTime ω l).toReal) 0 ∧
        ENNReal.ofReal s < (ω (l + 1)).2 then g' s else 0) =
      ∫ s in (0 : ℝ)..((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) -
        (min (jumpTime ω l) (T : ℝ≥0∞))).toReal, g s := by
  have hrω : max ((T : ℝ) - (jumpTime ω l).toReal) 0 = (T : ℝ) - (jumpTime ω l).toReal :=
    max_eq_left (sub_nonneg.mpr (by
      rw [← ENNReal.coe_toReal (r := T)]
      exact (ENNReal.toReal_strict_mono ENNReal.coe_ne_top hω).le))
  set δ := ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) - (min (jumpTime ω l) (T : ℝ≥0∞))).toReal
  have hδr : δ ≤ max ((T : ℝ) - (jumpTime ω l).toReal) 0 :=
    (jumpIntervalLen_le hω).trans (le_max_left _ _)
  have hδT : δ ≤ (T : ℝ) := (jumpIntervalLen_le hω).trans (sub_le_self _ ENNReal.toReal_nonneg)
  have hne : min (ω (l + 1)).2 ((T : ℝ≥0∞) - jumpTime ω l) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top ((min_le_right _ _).trans tsub_le_self)
  let Kω : Set ℝ :=
    {s | s ≤ max ((T : ℝ) - (jumpTime ω l).toReal) 0 ∧ ENNReal.ofReal s < (ω (l + 1)).2}
  have hsub1 : (Set.Ioc (0 : ℝ) (T : ℝ) ∩ Kω) \ Set.Ioc 0 δ = ∅ :=
    Set.sdiff_eq_empty.mpr fun s ⟨⟨h0, _⟩, hsr, hsW⟩ ↦ ⟨h0, by
      change s ≤ (min (jumpTime ω (l + 1)) (T : ℝ≥0∞) - min (jumpTime ω l) (T : ℝ≥0∞)).toReal
      rw [jumpIntervalLen_eq_min hω]
      refine (ENNReal.ofReal_le_iff_le_toReal hne).mp (le_min hsW.le ?_)
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top tsub_le_self),
        ENNReal.toReal_sub_of_le hω.le ENNReal.coe_ne_top, ENNReal.coe_toReal, ← hrω]
      exact ENNReal.ofReal_le_ofReal hsr⟩
  have hsub2 : Set.Ioc 0 δ \ (Set.Ioc (0 : ℝ) (T : ℝ) ∩ Kω) ⊆ Set.Ioc 0 δ \ Set.Ioo 0 δ :=
    Set.sdiff_subset_sdiff Subset.rfl fun s ⟨hs0, hsδ⟩ ↦
      ⟨⟨hs0, hsδ.le.trans hδT⟩, hsδ.le.trans hδr, by
        have hlt : ENNReal.ofReal s < ENNReal.ofReal δ :=
          (ENNReal.ofReal_lt_ofReal_iff (hs0.trans hsδ)).mpr hsδ
        have hδeq : ENNReal.ofReal δ = min (ω (l + 1)).2 ((T : ℝ≥0∞) - jumpTime ω l) := by
          dsimp only [δ]; rw [jumpIntervalLen_eq_min hω, ENNReal.ofReal_toReal hne]
        exact (hδeq ▸ hlt).trans_le (min_le_left _ _)⟩
  have hS_ae : (Set.Ioc (0 : ℝ) (T : ℝ) ∩ Kω) =ᵐ[volume] Set.Ioc 0 δ := ae_eq_set.mpr
    ⟨by rw [hsub1, measure_empty],
     measure_mono_null hsub2 (ae_eq_set.mp (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := δ))).2⟩
  have hK_meas : MeasurableSet Kω := (measurableSet_le measurable_id measurable_const).inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hind_K : (Set.Ioc (0 : ℝ) (T : ℝ)).indicator (fun s ↦
        if s ≤ max ((T : ℝ) - (jumpTime ω l).toReal) 0 ∧ ENNReal.ofReal s < (ω (l + 1)).2
          then g' s else 0) = (Set.Ioc (0 : ℝ) (T : ℝ) ∩ Kω).indicator g' := funext fun s ↦ by
    by_cases h1 : s ∈ Set.Ioc (0 : ℝ) (T : ℝ) <;> by_cases h2 : s ∈ Kω
    · have h2' : s ≤ max ((T : ℝ) - (jumpTime ω l).toReal) 0 ∧ ENNReal.ofReal s < (ω (l + 1)).2 :=
        h2
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_inter h1 h2), ite_eq_left h2']
    · have h2' : ¬ (s ≤ max ((T : ℝ) - (jumpTime ω l).toReal) 0 ∧
          ENNReal.ofReal s < (ω (l + 1)).2) := h2
      rw [Set.indicator_of_mem h1,
        Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc (0 : ℝ) (T : ℝ) ∩ Kω) ↦ h2 h.2),
        ite_eq_right h2']
    · rw [Set.indicator_of_notMem h1,
        Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc (0 : ℝ) (T : ℝ) ∩ Kω) ↦ h1 h.1)]
    · rw [Set.indicator_of_notMem h1,
        Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc (0 : ℝ) (T : ℝ) ∩ Kω) ↦ h1 h.1)]
  rw [← integral_indicator measurableSet_Ioc, hind_K,
    integral_indicator (measurableSet_Ioc.inter hK_meas), setIntegral_congr_set hS_ae,
    ← intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
  refine (intervalIntegral.integral_congr_ae ?_).symm
  rw [Set.uIoc_of_le ENNReal.toReal_nonneg, ← ae_restrict_iff' measurableSet_Ioc]
  exact hg_ae.filter_mono (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hδT) le_rfl))

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma expWeight_interval_eq_Ioc {T : ℝ≥0} {l : ℕ} {g g' : ℝ → ℝ}
    (hg_ae : g =ᵐ[volume.restrict (Set.Ioc 0 (T : ℝ))] g') (r0 : ℝ) {ω : ℕ → S × ℝ≥0∞}
    (hω : jumpTime ω l < (T : ℝ≥0∞)) :
    ∫ s in Set.Ioc (0 : ℝ) (T : ℝ),
        (if s ≤ max ((T : ℝ) - (jumpTime ω l).toReal) 0 then g' s * Real.exp (-r0 * s) else 0) =
      ∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal), g s * Real.exp (-r0 * s) := by
  have h0 : 0 ≤ (T : ℝ) - (jumpTime ω l).toReal := sub_nonneg.mpr (by
    rw [← ENNReal.coe_toReal (r := T)]
    exact (ENNReal.toReal_strict_mono ENNReal.coe_ne_top hω).le)
  have hrω : max ((T : ℝ) - (jumpTime ω l).toReal) 0 = (T : ℝ) - (jumpTime ω l).toReal :=
    max_eq_left h0
  have hrT : (T : ℝ) - (jumpTime ω l).toReal ≤ (T : ℝ) := sub_le_self _ ENNReal.toReal_nonneg
  rw [← integral_indicator measurableSet_Ioc, show (Set.Ioc (0 : ℝ) (T : ℝ)).indicator (fun s ↦
        if s ≤ max ((T : ℝ) - (jumpTime ω l).toReal) 0 then g' s * Real.exp (-r0 * s) else 0) =
      (Set.Ioc 0 ((T : ℝ) - (jumpTime ω l).toReal)).indicator (fun s ↦ g' s * Real.exp (-r0 * s))
      from funext fun s ↦ by
        rw [hrω]; by_cases hs : s ∈ Set.Ioc 0 ((T : ℝ) - (jumpTime ω l).toReal) <;>
          by_cases hsT : s ∈ Set.Ioc (0 : ℝ) (T : ℝ) <;>
          simp_all [show s ≤ (T : ℝ) - (jumpTime ω l).toReal → s ≤ (T : ℝ) from (·.trans hrT)],
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le h0]
  refine (intervalIntegral.integral_congr_ae ?_).symm
  rw [Set.uIoc_of_le h0, ← ae_restrict_iff' measurableSet_Ioc]
  exact (hg_ae.filter_mono (ae_mono (Measure.restrict_mono
    (Set.Ioc_subset_Ioc_right hrT) le_rfl))).mono fun s hs ↦ by
      show g s * Real.exp (-r0 * s) = g' s * Real.exp (-r0 * s); rw [hs]

private lemma jumpInterval_Lfun_integrable (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S)
    (T : ℝ≥0) (l : ℕ) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 (T : ℝ)) :
    Integrable (fun ω : ℕ → S × ℝ≥0∞ ↦ ∫ s in (0 : ℝ)..
      ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) - (min (jumpTime ω l) (T : ℝ≥0∞))).toReal, g s)
      (jumpChainLaw Δ Φ x₀) := by
  classical
  let δ : (ℕ → S × ℝ≥0∞) → ℝ := fun ω ↦
    ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) - (min (jumpTime ω l) (T : ℝ≥0∞))).toReal
  have hδ_le : ∀ ω, δ ω ∈ Set.Icc 0 (T : ℝ) := fun ω ↦ ⟨ENNReal.toReal_nonneg, by
    by_cases hω : jumpTime ω l < (T : ℝ≥0∞)
    · exact (jumpIntervalLen_le hω).trans (sub_le_self _ ENNReal.toReal_nonneg)
    · simp [δ, min_eq_right ((not_lt.mp hω).trans (monotone_jumpTime ω (Nat.le_succ l))),
        min_eq_right (not_lt.mp hω)]⟩
  have hmeas : Measurable fun ω ↦ ∫ s in (0 : ℝ)..δ ω, g s := by
    let P0 : Set.Icc (0 : ℝ) (T : ℝ) → ℝ := fun x ↦ ∫ s in (0 : ℝ)..(x : ℝ), g s
    have hcont0 : ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (Set.Icc (0 : ℝ) (T : ℝ)) := by
      rw [← Set.uIcc_of_le T.coe_nonneg]
      exact intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
    have hcont : Continuous (Set.IccExtend T.coe_nonneg P0) :=
      Continuous.Icc_extend' (continuousOn_iff_continuous_domRestrict.mp hcont0)
    have hδ_meas : Measurable δ :=
      (((measurable_jumpTime (l + 1)).min measurable_const).sub
        ((measurable_jumpTime l).min measurable_const)).ennreal_toReal
    exact (funext fun ω ↦ Set.IccExtend_of_mem T.coe_nonneg P0 (hδ_le ω)) ▸
      hcont.measurable.comp hδ_meas
  refine Integrable.mono' (integrable_const (∫ s in Set.Ioc (0 : ℝ) (T : ℝ), ‖g s‖))
    hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦
      (intervalIntegral.norm_integral_le_integral_norm (hδ_le ω).1).trans ?_)
  rw [intervalIntegral.integral_of_le (hδ_le ω).1]
  exact setIntegral_mono_set
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp hg).norm
    (ae_of_all _ fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right (hδ_le ω).2 h)

/-- Conditional-expectation form of `lemma:for_second_part` given `Filtration.piLE l`. -/
theorem condExp_intervalIntegral_jumpInterval (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S)
    (T : ℝ≥0) (l : ℕ) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 (T : ℝ))
    (hΦ : ∀ x, 0 ≤ totalJumpRate Φ x) :
    (jumpChainLaw Δ Φ x₀)[fun ω ↦ ∫ s in (0 : ℝ)..
        ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) - (min (jumpTime ω l) (T : ℝ≥0∞))).toReal, g s |
        Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) l] =ᵐ[jumpChainLaw Δ Φ x₀]
      {ω : ℕ → S × ℝ≥0∞ | jumpTime ω l < (T : ℝ≥0∞)}.indicator fun ω ↦
        ∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal),
          g s * Real.exp (-totalJumpRate Φ (ω l).1 * s) := by
  let P := jumpChainLaw Δ Φ x₀; let A : Set (ℕ → S × ℝ≥0∞) := {ω | jumpTime ω l < (T : ℝ≥0∞)}
  let Ff := Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞)
  let m := Ff l; let mR : MeasurableSpace ℝ := inferInstance
  let mP : MeasurableSpace (ℕ → S × ℝ≥0∞) := MeasurableSpace.pi
  have hA : MeasurableSet[m] A := measurableSet_piLE_jumpTime_lt l (T : ℝ≥0∞)
  have hAm : MeasurableSet[mP] A := Ff.le l A hA
  let Lfun : (ℕ → S × ℝ≥0∞) → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..
    ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) - (min (jumpTime ω l) (T : ℝ≥0∞))).toReal, g s
  let Rfun : (ℕ → S × ℝ≥0∞) → ℝ := A.indicator fun ω ↦
    ∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal),
      g s * Real.exp (-totalJumpRate Φ (ω l).1 * s)
  have hg_ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp hg
  let g' := hg_ioc.aestronglyMeasurable.mk g
  have hg'_sm := hg_ioc.aestronglyMeasurable.stronglyMeasurable_mk
  have hg'_ae := hg_ioc.aestronglyMeasurable.ae_eq_mk
  have hg'_int := hg_ioc.congr_fun_ae hg'_ae
  let r : (ℕ → S × ℝ≥0∞) → ℝ := fun ω ↦ max ((T : ℝ) - (jumpTime ω l).toReal) 0
  have hr_piLE : Measurable[m] r :=
    (measurable_const.sub (measurable_piLE_jumpTime l).ennreal_toReal).max measurable_const
  let I : (ℕ → S × ℝ≥0∞) → ℝ := fun ω ↦ ∫ s in Set.Ioc (0 : ℝ) (T : ℝ),
    if s ≤ r ω then g' s * Real.exp (-totalJumpRate Φ (ω l).1 * s) else 0
  have hR_eq : Rfun = A.indicator I := funext fun ω ↦ by
    by_cases hω : ω ∈ A
    · dsimp only [Rfun, I]; rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      exact (expWeight_interval_eq_Ioc hg'_ae (totalJumpRate Φ (ω l).1) hω).symm
    · simp [Rfun, hω]
  have hR_piLE : Measurable[m] Rfun := by
    have hst : Measurable[m] fun ω : ℕ → S × ℝ≥0∞ ↦ (ω l).1 :=
      measurable_fst.comp (Filtration.adapted_piLE l)
    have hI_ker : @StronglyMeasurable ((ℕ → S × ℝ≥0∞) × ℝ) ℝ _ (m.prod mR)
        fun p ↦ if p.2 ≤ r p.1 then g' p.2 * Real.exp (-totalJumpRate Φ (p.1 l).1 * p.2) else 0 :=
      StronglyMeasurable.ite (@measurableSet_le _ _ _ _ _ (m.prod mR) _ _ _ _ _
          (@measurable_snd _ _ m mR) (hr_piLE.comp (@measurable_fst _ _ m mR)))
        ((hg'_sm.measurable.comp (@measurable_snd _ _ m mR)).mul
          ((((measurable_of_countable (totalJumpRate Φ)).comp (hst.comp
            (@measurable_fst _ _ m mR))).neg.mul
              (@measurable_snd _ _ m mR)).exp)).stronglyMeasurable
        stronglyMeasurable_const
    exact hR_eq ▸ (@MeasureTheory.StronglyMeasurable.integral_prod_right' (ℕ → S × ℝ≥0∞) ℝ ℝ
      m mR (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) _ _ _ _ hI_ker).measurable.indicator hA
  have hR_int : Integrable Rfun P := Integrable.mono'
    (integrable_const (∫ s in Set.Ioc (0 : ℝ) (T : ℝ), ‖g' s‖))
    (hR_piLE.mono (Ff.le l) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [hR_eq]; by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ norm_nonneg _) hg'_int.norm ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        split_ifs
        · exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hΦ _)) hs.1.le))
        · simp
      · rw [Set.indicator_of_notMem hω, norm_zero]; exact integral_nonneg fun _ ↦ norm_nonneg _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Ff.le l)
    (jumpInterval_Lfun_integrable Δ Φ x₀ T l hg) (fun _ _ _ ↦ hR_int.integrableOn) (fun B hB _ ↦ ?_)
    hR_piLE.stronglyMeasurable.aestronglyMeasurable).symm
  have hBm : MeasurableSet[mP] B := Ff.le l B hB
  let F : (ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) → ℝ := fun p ↦
    ∫ s in Set.Ioc (0 : ℝ) (T : ℝ), if s ≤ r p.1 ∧ ENNReal.ofReal s < (p.2 1).2 then g' s else 0
  have hF_meas : @Measurable _ _ (m.prod mP) mR F := by
    let m0 := m.prod mP
    have hw1 : @Measurable (ℕ → S × ℝ≥0∞) ℝ≥0∞ mP inferInstance fun ω ↦ (ω 1).2 :=
      measurable_snd.comp (measurable_pi_apply 1)
    have hF_ker : @StronglyMeasurable (((ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞)) × ℝ) ℝ _ (m0.prod mR)
        fun q ↦ if q.2 ≤ r q.1.1 ∧ ENNReal.ofReal q.2 < (q.1.2 1).2 then g' q.2 else 0 :=
      StronglyMeasurable.ite
        ((@measurableSet_le _ _ _ _ _ (m0.prod mR) _ _ _ _ _ (@measurable_snd _ _ m0 mR)
            (hr_piLE.comp ((@measurable_fst _ _ m mP).comp (@measurable_fst _ _ m0 mR)))).inter
          (@measurableSet_lt _ _ _ _ _ (m0.prod mR) _ _ _ _ _
            ((@measurable_snd _ _ m0 mR).ennreal_ofReal)
            (hw1.comp ((@measurable_snd _ _ m mP).comp (@measurable_fst _ _ m0 mR)))))
        (hg'_sm.comp_measurable (@measurable_snd _ _ m0 mR)) stronglyMeasurable_const
    exact (@MeasureTheory.StronglyMeasurable.integral_prod_right' ((ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞))
      ℝ ℝ m0 mR (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) _ _ _ _ hF_ker).measurable
  have hF_bdd : ∀ p, |F p| ≤ ∫ s in Set.Ioc (0 : ℝ) (T : ℝ), ‖g' s‖ := fun p ↦
    (Real.norm_eq_abs _).symm ▸ (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) hg'_int.norm
      (ae_of_all _ fun s ↦ by dsimp only; split_ifs <;> simp))
  have hLHS : ∫ ω in B ∩ A, F (ω, jumpShift l ω) ∂P = ∫ ω in B, Lfun ω ∂P := by
    have hB_ind : B.indicator Lfun = (B ∩ A).indicator Lfun := funext fun ω ↦ by
      by_cases h1 : ω ∈ B <;> by_cases h2 : ω ∈ A <;> simp [h1, h2]
      have hnot : (T : ℝ≥0∞) ≤ jumpTime ω l := not_lt.mp h2
      simp [Lfun, min_eq_right (hnot.trans (monotone_jumpTime ω (Nat.le_succ l))),
        min_eq_right hnot]
    rw [← integral_indicator hBm, hB_ind, integral_indicator (hBm.inter hAm)]
    exact setIntegral_congr_fun (hBm.inter hAm) fun ω hω ↦ by
      simpa [F, r, jumpShift_succ] using intervalIntegral_jumpInterval_eq_Ioc hg'_ae hω.2
  have hRHS :
      ∫ ω in B ∩ A, (∫ ω', F (ω, ω') ∂jumpChainLaw Δ Φ (ω l).1) ∂P = ∫ ω in B, Rfun ω ∂P := by
    have hB_ind : B.indicator Rfun = (B ∩ A).indicator Rfun := funext fun ω ↦ by
      by_cases h1 : ω ∈ B <;> by_cases h2 : ω ∈ A <;> simp [Rfun, h1, h2]
    rw [← integral_indicator hBm, hB_ind, integral_indicator (hBm.inter hAm)]
    refine setIntegral_congr_fun (hBm.inter hAm) fun ω hω ↦ ?_
    let K' : (ℕ → S × ℝ≥0∞) × ℝ → ℝ := fun q ↦
      if q.2 ≤ r ω ∧ ENNReal.ofReal q.2 < (q.1 1).2 then g' q.2 else 0
    have hK'_sm : StronglyMeasurable K' := StronglyMeasurable.ite
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_lt measurable_snd.ennreal_ofReal
          (measurable_snd.comp ((measurable_pi_apply 1).comp measurable_fst))))
      (hg'_sm.comp_measurable measurable_snd) stronglyMeasurable_const
    have hK'_int : Integrable K'
        ((jumpChainLaw Δ Φ (ω l).1).prod (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) := by
      refine Integrable.mono' ((integrable_const (1 : ℝ) (μ := jumpChainLaw Δ Φ (ω l).1)).mul_prod
        hg'_int.norm) hK'_sm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      dsimp only [K']; split_ifs
      · simp only [Real.norm_eq_abs, one_mul]; exact le_rfl
      · simp
    have hpt : Set.EqOn (fun s ↦ ∫ ω', K' (ω', s) ∂jumpChainLaw Δ Φ (ω l).1)
        (fun s ↦ if s ≤ r ω then g' s * Real.exp (-totalJumpRate Φ (ω l).1 * s) else 0)
        (Set.Ioc (0 : ℝ) (T : ℝ)) := fun s hs ↦ by
      dsimp only; by_cases hsr : s ≤ r ω
      · have hm_ws : MeasurableSet {ω' : ℕ → S × ℝ≥0∞ | ENNReal.ofReal s < (ω' 1).2} :=
          measurableSet_lt measurable_const
            (measurable_snd.comp (measurable_pi_apply (X := fun _ : ℕ ↦ S × ℝ≥0∞) 1))
        rw [ite_eq_left hsr, show (fun ω' : ℕ → S × ℝ≥0∞ ↦ K' (ω', s)) =
            ({ω' : ℕ → S × ℝ≥0∞ | ENNReal.ofReal s < (ω' 1).2}).indicator (fun _ ↦ g' s) from
            funext fun ω' ↦ by simp [K', hsr, Set.indicator_apply],
          integral_indicator_const (g' s) hm_ws,
          smul_eq_mul, mul_comm, jumpChainLaw_waiting_gt_real Δ Φ (hΦ (ω l).1) hs.1.le]
      · rw [ite_eq_right hsr, show (fun ω' : ℕ → S × ℝ≥0∞ ↦ K' (ω', s)) = 0 from
          by ext ω'; simp [K', hsr], Pi.zero_def, integral_zero]
    dsimp only [F]
    rw [integral_integral_swap hK'_int, setIntegral_congr_fun measurableSet_Ioc hpt,
      expWeight_interval_eq_Ioc hg'_ae (totalJumpRate Φ (ω l).1) hω.2]
    exact (Set.indicator_of_mem (f := fun ω ↦ ∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal),
      g s * Real.exp (-totalJumpRate Φ (ω l).1 * s)) hω.2).symm
  exact (hLHS.symm.trans ((setIntegral_jumpShift_disintegration Δ Φ x₀ l (hB.inter hA)
    hF_meas hF_bdd).trans hRHS)).symm

/-- Conditional waiting-time interval integral identity (`lemma:for_second_part`) for any
interval-integrable observable `g` on `[0, T]` and bounded `Filtration.piLE l`-measurable weight
`H`, covering both positive-rate states and zero-rate absorbing states. -/
theorem setIntegral_intervalIntegral_jumpInterval (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S)
    (T : ℝ≥0) (l : ℕ) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 (T : ℝ))
    {H : (ℕ → S × ℝ≥0∞) → ℝ}
    (hHm : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) l] H)
    {M : ℝ} (hHb : ∀ ω, |H ω| ≤ M) (hΦ : ∀ x, 0 ≤ totalJumpRate Φ x) :
    ∫ ω in {ω : ℕ → S × ℝ≥0∞ | jumpTime ω l < (T : ℝ≥0∞)},
        H ω * (∫ s in (0 : ℝ)..
          ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) - (min (jumpTime ω l) (T : ℝ≥0∞))).toReal, g s)
      ∂jumpChainLaw Δ Φ x₀ =
      ∫ ω in {ω : ℕ → S × ℝ≥0∞ | jumpTime ω l < (T : ℝ≥0∞)},
        H ω * (∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal),
          g s * Real.exp (-totalJumpRate Φ (ω l).1 * s)) ∂jumpChainLaw Δ Φ x₀ := by
  let P := jumpChainLaw Δ Φ x₀; let A : Set (ℕ → S × ℝ≥0∞) := {ω | jumpTime ω l < (T : ℝ≥0∞)}
  let Ff := Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞)
  let m := Ff l
  let mP : MeasurableSpace (ℕ → S × ℝ≥0∞) := MeasurableSpace.pi
  have hAm : MeasurableSet[mP] A := Ff.le l A (measurableSet_piLE_jumpTime_lt l (T : ℝ≥0∞))
  let Lfun : (ℕ → S × ℝ≥0∞) → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..
    ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) - (min (jumpTime ω l) (T : ℝ≥0∞))).toReal, g s
  let R0 : (ℕ → S × ℝ≥0∞) → ℝ := fun ω ↦
    ∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal),
      g s * Real.exp (-totalJumpRate Φ (ω l).1 * s)
  have hL_int : Integrable Lfun P := jumpInterval_Lfun_integrable Δ Φ x₀ T l hg
  have hH_int : Integrable (fun ω ↦ H ω * Lfun ω) P := hL_int.bdd_mul
    (hHm.mono (Ff.le l) le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hHb ω))
  have hmul : P[fun ω ↦ H ω * Lfun ω | m] =ᵐ[P] fun ω ↦ H ω * A.indicator R0 ω := by
    have hc1 := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := m) (f := H) (g := Lfun)
      hHm.stronglyMeasurable hH_int hL_int
    have hc2 := condExp_intervalIntegral_jumpInterval Δ Φ x₀ T l hg hΦ
    filter_upwards [hc1, hc2] with ω h1 h2
    have h1' : P[fun ω ↦ H ω * Lfun ω | m] ω = H ω * P[Lfun | m] ω := h1
    rw [h1']; exact congrArg (H ω * ·) h2
  have hL_eq : A.indicator (fun ω ↦ H ω * Lfun ω) = fun ω ↦ H ω * Lfun ω := funext fun ω ↦ by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω]
      have hnot : (T : ℝ≥0∞) ≤ jumpTime ω l := not_lt.mp hω
      simp [Lfun, min_eq_right (hnot.trans (monotone_jumpTime ω (Nat.le_succ l))),
        min_eq_right hnot]
  have hR_eq : A.indicator (fun ω ↦ H ω * R0 ω) = fun ω ↦ H ω * A.indicator R0 ω :=
    funext fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]
  calc ∫ ω in A, H ω * Lfun ω ∂P
      = ∫ ω, A.indicator (fun ω ↦ H ω * Lfun ω) ω ∂P := (integral_indicator hAm).symm
    _ = ∫ ω, H ω * Lfun ω ∂P := by rw [hL_eq]
    _ = ∫ ω, P[fun ω ↦ H ω * Lfun ω | m] ω ∂P := (integral_condExp (Ff.le l)).symm
    _ = ∫ ω, A.indicator (fun ω ↦ H ω * R0 ω) ω ∂P := by rw [integral_congr_ae hmul, ← hR_eq]
    _ = ∫ ω in A, H ω * R0 ω ∂P := integral_indicator hAm
end ConditionalWaitingIntegral
/-! ### 2. Finite-State Renewal Equation and `exp (t • Q)` Semigroup Equality -/

section GeneratorMatrixAndSemigroup
section SemigroupEquality

private lemma jumpCountAt_shift_one {S : Type*} {ω : ℕ → S × ℝ≥0∞} {t : ℝ≥0}
    (h1 : (ω 1).2 ≤ (t : ℝ≥0∞)) :
    jumpCountAt ω t = 1 + jumpCountAt (jumpShift 1 ω) (t - (ω 1).2.toNNReal) := by
  have hsub_coe : ((t - (ω 1).2.toNNReal : ℝ≥0) : ℝ≥0∞) = (t : ℝ≥0∞) - (ω 1).2 := by
    rw [ENNReal.coe_sub, ENNReal.coe_toNNReal (lt_of_le_of_lt h1 ENNReal.coe_lt_top).ne]
  have hiff : ∀ m : ℕ, jumpTime ω (m + 2) ≤ (t : ℝ≥0∞) ↔
      jumpTime (jumpShift 1 ω) (m + 1) ≤ ((t - (ω 1).2.toNNReal : ℝ≥0) : ℝ≥0∞) := fun m ↦ by
    rw [show m + 2 = 1 + (m + 1) by omega, jumpTime_add_jumpShift,
      show jumpTime ω 1 = (ω 1).2 by simp [jumpTime_def], hsub_coe]
    exact ⟨ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.coe_ne_top h1),
      (ENNReal.le_sub_iff_add_le_left (ne_top_of_le_ne_top ENNReal.coe_ne_top h1) h1).mp⟩
  rw [jumpCountAt_def, tsum_eq_zero_add' CompleteLattice.summable,
    ite_eq_left (by simpa [jumpTime_def] using h1), jumpCountAt_def]
  exact congrArg (1 + ·) (tsum_congr fun m ↦ by simp [hiff m])

private lemma jumpProcess_shift_one {S : Type*} {ω : ℕ → S × ℝ≥0∞} {t : ℝ≥0}
    (h1 : (ω 1).2 ≤ (t : ℝ≥0∞)) (hfin : jumpCountAt ω t < ⊤) :
    jumpProcess ω t = jumpProcess (jumpShift 1 ω) (t - (ω 1).2.toNNReal) := by
  have hcnt := jumpCountAt_shift_one h1
  obtain ⟨k, hk⟩ := exists_jumpCountAt_eq_natCast (lt_of_le_of_lt le_add_self (hcnt ▸ hfin)).ne
  have hk' : jumpCountAt ω t = ((1 + k : ℕ) : ℝ≥0∞) := by rw [hcnt, hk]; push_cast; rfl
  rw [jumpProcess_def, jumpProcess_def, hk', hk, ENNReal.toNNReal_natCast, Nat.floor_natCast,
    ENNReal.toNNReal_natCast, Nat.floor_natCast, jumpShift_apply]

/-- Renewal integral equation for the finite-state CTMC semigroup
$u(t, x) = \mathbb{E}_x[f(X_t)]$. -/
theorem integral_jumpProcess_renewal {S ι : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite S] [Fintype ι] (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) (f : S → ℝ) (t : ℝ≥0) (x : S) :
    ∫ ω, f (jumpProcess ω t) ∂jumpChainLaw Δ Φ x =
      Real.exp (-totalJumpRate Φ x * (t : ℝ)) * f x +
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-totalJumpRate Φ x * s) *
          ∑ i : ι, Φ i x *
            (∫ ω, f (jumpProcess ω (t - s.toNNReal)) ∂jumpChainLaw Δ Φ (Δ i x)) := by
  cases nonempty_fintype S
  let P := jumpChainLaw Δ Φ x; let E₀ : Set (ℕ → S × ℝ≥0∞) := {ω | (t : ℝ≥0∞) < (ω 1).2}
  have hE₀ : MeasurableSet E₀ :=
    measurableSet_lt measurable_const (measurable_snd.comp (measurable_pi_apply 1))
  let M : ℝ := Finset.univ.sup' ⟨x, Finset.mem_univ x⟩ fun y ↦ |f y|
  have hfb : ∀ y : S, |f y| ≤ M := fun y ↦ Finset.le_sup' (fun z ↦ |f z|) (Finset.mem_univ y)
  have hf_int : Integrable (fun ω ↦ f (jumpProcess ω t)) P := Integrable.mono' (integrable_const M)
    ((measurable_of_countable f).comp (measurable_jumpProcess t)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hfb _))
  have hE₀_val : ∫ ω in E₀, f (jumpProcess ω t) ∂P =
      Real.exp (-totalJumpRate Φ x * (t : ℝ)) * f x := by
    have hae : ∀ᵐ ω ∂(P.restrict E₀), f (jumpProcess ω t) = f x := (ae_restrict_iff' hE₀).mpr <|
      (jumpChainLaw_ae_eval_zero Δ Φ x).mono fun ω h0 (hω : (t : ℝ≥0∞) < (ω 1).2) ↦ by
        rw [jumpProcess_eq_of_mem (l := 0) (by simp) (by simpa [jumpTime_def] using hω), h0]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul,
      show E₀ = {ω : ℕ → S × ℝ≥0∞ | ENNReal.ofReal (t : ℝ) < (ω 1).2} from
        by ext ω; simp [E₀, ENNReal.ofReal_coe_nnreal],
      jumpChainLaw_waiting_gt_real Δ Φ (totalJumpRate_nonneg (hΦ · x)) t.coe_nonneg]
  have hE₁_val : ∫ ω in E₀ᶜ, f (jumpProcess ω t) ∂P =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-totalJumpRate Φ x * s) *
        ∑ i : ι, Φ i x * (∫ ω, f (jumpProcess ω (t - s.toNNReal)) ∂jumpChainLaw Δ Φ (Δ i x)) := by
    have hE₁_eq : E₀ᶜ = {ω : ℕ → S × ℝ≥0∞ | (ω 1).2 ≤ (t : ℝ≥0∞)} := by ext; simp [E₀]
    have hE₁_piLE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) 1] E₀ᶜ :=
      hE₁_eq ▸ @measurableSet_le _ _ _ _ _ (Filtration.piLE 1) _ _ _ _ _
        (measurable_snd.comp (Filtration.adapted_piLE 1)) measurable_const
    let F : (ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) → ℝ :=
      fun p ↦ f (jumpProcess p.2 (t - (p.1 1).2.toNNReal))
    have hw1 : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) 1]
        fun ω : ℕ → S × ℝ≥0∞ ↦ (ω 1).2.toNNReal :=
      (measurable_snd.comp (Filtration.adapted_piLE 1)).ennreal_toNNReal
    have htime : @Measurable _ _
        ((Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) 1).prod MeasurableSpace.pi) inferInstance
        fun p : (ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) ↦ t - (p.1 1).2.toNNReal :=
      measurable_const.sub (hw1.comp (@measurable_fst _ _
        (Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) 1) _))
    have h2 : @Measurable _ _
        ((Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) 1).prod MeasurableSpace.pi)
        MeasurableSpace.pi fun p : (ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) ↦ p.2 :=
      @measurable_snd _ _ (Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) 1) MeasurableSpace.pi
    have hF_meas : @Measurable _ _
        ((Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) 1).prod MeasurableSpace.pi) inferInstance F :=
      (measurable_of_countable f).comp (measurable_uncurry_jumpProcess.comp (htime.prodMk h2))
    have hae_shift : ∀ᵐ ω ∂(P.restrict E₀ᶜ), f (jumpProcess ω t) = F (ω, jumpShift 1 ω) :=
      (ae_restrict_iff' hE₀.compl).mpr <| (ae_jumpCountAt_lt_top_of_finite Δ Φ x).mono
        fun ω hfin hω ↦ congrArg f (jumpProcess_shift_one (by simpa [E₀] using hω) (hfin t))
    let u : S × ℝ≥0∞ → ℝ :=
      fun q ↦ ∫ ω', f (jumpProcess ω' (t - q.2.toNNReal)) ∂jumpChainLaw Δ Φ q.1
    have hu_sm : StronglyMeasurable u := by
      let f0 : (S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) → ℝ := fun p ↦ f (jumpProcess p.2 (t - p.1.2.toNNReal))
      let K₀ := Kernel.ofFunOfCountable (jumpChainLaw Δ Φ)
      have : IsMarkovKernel K₀ :=
        ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure (jumpChainLaw Δ Φ y))⟩
      have hf0 : StronglyMeasurable f0 := ((measurable_of_countable f).comp
        (measurable_uncurry_jumpProcess.comp
          (((measurable_const.sub measurable_snd.ennreal_toNNReal).comp
            measurable_fst).prodMk measurable_snd))).stronglyMeasurable
      exact hf0.integral_kernel_prod_right' (κ := K₀.comap Prod.fst measurable_fst)
    have hu_int : Integrable u ((jumpStepKernel Δ Φ x).prod (waitingKernel Φ x)) :=
      Integrable.mono' (integrable_const M) hu_sm.aestronglyMeasurable
        (ae_of_all _ fun q ↦ by
          rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs.trans
            ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const M) (ae_of_all _ fun _ ↦ hfb _)).trans
              (by rw [integral_const, probReal_univ, one_smul])))
    have hmap_u : ∫ ω in E₀ᶜ, (∫ ω', F (ω, ω') ∂jumpChainLaw Δ Φ (ω 1).1) ∂P =
        ∫ q in Set.univ ×ˢ Set.Iic (t : ℝ≥0∞), u q
          ∂((jumpStepKernel Δ Φ x).prod (waitingKernel Φ x)) := by
      have hpre : E₀ᶜ = (fun ω : ℕ → S × ℝ≥0∞ ↦ ω 1) ⁻¹' (Set.univ ×ˢ Set.Iic (t : ℝ≥0∞)) := by
        ext; simp [E₀]
      have hLHS_eq : ∫ ω in E₀ᶜ, (∫ ω', F (ω, ω') ∂jumpChainLaw Δ Φ (ω 1).1) ∂P =
          ∫ ω in (fun ω : ℕ → S × ℝ≥0∞ ↦ ω 1) ⁻¹' (Set.univ ×ˢ Set.Iic (t : ℝ≥0∞)),
            u (ω 1) ∂P := by
        dsimp only [F, u]; rw [← hpre]
      rw [hLHS_eq, ← setIntegral_map (MeasurableSet.univ.prod measurableSet_Iic)
        (jumpChainLaw_eval_one Δ Φ x ▸ hu_sm.aestronglyMeasurable)
        (measurable_pi_apply 1).aemeasurable, jumpChainLaw_eval_one]
    have hswap : ∫ q in Set.univ ×ˢ Set.Iic (t : ℝ≥0∞), u q
          ∂((jumpStepKernel Δ Φ x).prod (waitingKernel Φ x)) =
        ∫ w in Set.Iic (t : ℝ≥0∞), ∫ y, u (y, w) ∂jumpStepKernel Δ Φ x ∂waitingKernel Φ x := by
      rw [← setIntegral_prod_swap Set.univ (Set.Iic (t : ℝ≥0∞)) u,
        setIntegral_prod (fun z : ℝ≥0∞ × S ↦ u z.swap) hu_int.swap.integrableOn]
      simp only [Measure.restrict_univ, Prod.swap_prod_mk]
    rw [integral_congr_ae hae_shift, setIntegral_jumpShift_disintegration Δ Φ x 1 hE₁_piLE hF_meas
      (fun _ ↦ hfb _), hmap_u, hswap]
    by_cases hr : 0 < totalJumpRate Φ x
    · have hinner_eq : ∀ w : ℝ≥0∞, ∫ y, u (y, w) ∂jumpStepKernel Δ Φ x =
          ∑ i : ι, (Φ i x / totalJumpRate Φ x) *
            ∫ ω, f (jumpProcess ω (t - w.toNNReal)) ∂jumpChainLaw Δ Φ (Δ i x) := fun w ↦ by
        rw [integral_jumpStepKernel (fun i ↦ hΦ i x) fun y ↦ u (y, w), ite_eq_left hr]; rfl
      simp_rw [hinner_eq]
      let g_w : ℝ≥0∞ → ℝ := fun w ↦ ∑ i : ι, (Φ i x / totalJumpRate Φ x) *
        ∫ ω, f (jumpProcess ω (t - w.toNNReal)) ∂jumpChainLaw Δ Φ (Δ i x)
      have hI_aesm : AEStronglyMeasurable g_w
          (Measure.map ((↑) ∘ Real.toNNReal) (expMeasure (totalJumpRate Φ x))) :=
        (hu_int.integral_prod_right.aestronglyMeasurable.congr (ae_of_all _ hinner_eq)).mono_measure
          (by rw [← Measure.map_map measurable_coe_nnreal_ennreal measurable_real_toNNReal,
            ← TauCeti.Probability.nnrealExpMeasure_def, ← waitingKernel_apply_pos hr])
      have hmap_w : ∫ w in Set.Iic (t : ℝ≥0∞), g_w w ∂waitingKernel Φ x =
          ∫ s in (((↑) : ℝ≥0 → ℝ≥0∞) ∘ Real.toNNReal) ⁻¹' Set.Iic (t : ℝ≥0∞),
            g_w (((↑) : ℝ≥0 → ℝ≥0∞) (Real.toNNReal s)) ∂expMeasure (totalJumpRate Φ x) := by
        rw [waitingKernel_apply_pos hr, TauCeti.Probability.nnrealExpMeasure_def,
          Measure.map_map measurable_coe_nnreal_ennreal measurable_real_toNNReal]
        exact setIntegral_map measurableSet_Iic hI_aesm
          (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal).aemeasurable
      rw [hmap_w, ← integral_indicator (measurableSet_Iic.preimage
          (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal)),
        TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
      have hIoi_ae : ∀ᵐ s ∂volume, s ∈ Set.Ioi (0 : ℝ) →
          (totalJumpRate Φ x * Real.exp (-(totalJumpRate Φ x * s))) •
            ((((↑) : ℝ≥0 → ℝ≥0∞) ∘ Real.toNNReal) ⁻¹' Set.Iic (t : ℝ≥0∞)).indicator
              (fun s ↦ g_w (((↑) : ℝ≥0 → ℝ≥0∞) (Real.toNNReal s))) s =
          (Set.Ioc 0 (t : ℝ)).indicator (fun s ↦ Real.exp (-totalJumpRate Φ x * s) * ∑ i : ι,
            Φ i x * ∫ ω, f (jumpProcess ω (t - s.toNNReal)) ∂jumpChainLaw Δ Φ (Δ i x)) s :=
        ae_of_all _ fun s hs ↦ by
          by_cases hst : s ≤ (t : ℝ)
          · have hmem : s ∈ (((↑) : ℝ≥0 → ℝ≥0∞) ∘ Real.toNNReal) ⁻¹' Set.Iic (t : ℝ≥0∞) := by
              simpa [Real.toNNReal_le_iff_le_coe] using hst
            rw [Set.indicator_of_mem hmem]; dsimp only [g_w]
            rw [smul_eq_mul, Set.indicator_of_mem (⟨hs, hst⟩ : s ∈ Set.Ioc 0 (t : ℝ)), neg_mul,
              Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have htoNN : ((((↑) : ℝ≥0 → ℝ≥0∞) (Real.toNNReal s)).toNNReal) = Real.toNNReal s :=
              rfl
            rw [htoNN]; field_simp [hr.ne']
          · have hmem : s ∉ (((↑) : ℝ≥0 → ℝ≥0∞) ∘ Real.toNNReal) ⁻¹' Set.Iic (t : ℝ≥0∞) := by
              simpa [Real.toNNReal_le_iff_le_coe] using hst
            rw [Set.indicator_of_notMem hmem, smul_zero,
              Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc 0 (t : ℝ)) ↦ hst h.2)]
      have hind_eq : (Set.Ioi (0 : ℝ)).indicator
          ((Set.Ioc 0 (t : ℝ)).indicator fun s ↦ Real.exp (-totalJumpRate Φ x * s) * ∑ i : ι,
            Φ i x * ∫ ω, f (jumpProcess ω (t - s.toNNReal)) ∂jumpChainLaw Δ Φ (Δ i x)) =
          (Set.Ioc 0 (t : ℝ)).indicator fun s ↦ Real.exp (-totalJumpRate Φ x * s) * ∑ i : ι,
            Φ i x * ∫ ω, f (jumpProcess ω (t - s.toNNReal)) ∂jumpChainLaw Δ Φ (Δ i x) := by
        ext s; by_cases hst : s ∈ Set.Ioc 0 (t : ℝ)
        · rw [Set.indicator_of_mem hst.1, Set.indicator_of_mem hst]
        · rw [Set.indicator_of_notMem hst, Set.indicator_apply]; simp [hst]
      rw [setIntegral_congr_ae measurableSet_Ioi hIoi_ae,
        ← integral_indicator measurableSet_Ioi, hind_eq,
        integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le t.coe_nonneg]
    · have hr0 : totalJumpRate Φ x = 0 := le_antisymm (not_lt.mp hr) (totalJumpRate_nonneg (hΦ · x))
      have hres : (Measure.dirac (⊤ : ℝ≥0∞)).restrict (Set.Iic (t : ℝ≥0∞)) = 0 :=
        Measure.restrict_eq_zero.mpr (by simp [Measure.dirac_apply' _ measurableSet_Iic])
      rw [waitingKernel_def, ite_eq_right (not_lt.mpr hr0.le), hres, integral_zero_measure]
      simp [(totalJumpRate_eq_zero_iff (hΦ · x)).mp hr0]
  rw [← integral_add_compl hE₀ hf_int, hE₀_val, hE₁_val]

variable {S ι : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] [DecidableEq S]
  [Fintype ι]

/-- Fundamental semigroup identity for finite-state pure-jump CTMCs:
$\mathbb{E}_{x_0}[f(X_t)] = (\exp(t Q) f)(x_0)$ where $Q = \mathrm{jumpOpMatrix}\,\Delta\,\Phi$. -/
theorem integral_jumpProcess_eq_exp_smul_mulVec (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i x, 0 ≤ Φ i x) (f : S → ℝ) (t : ℝ≥0) (x₀ : S) :
    ∫ ω, f (jumpProcess ω t) ∂jumpChainLaw Δ Φ x₀ =
      (NormedSpace.exp ((t : ℝ) • jumpOpMatrix Δ Φ) *ᵥ f) x₀ := by
  let u : ℝ → S → ℝ := fun s x ↦ ∫ ω, f (jumpProcess ω s.toNNReal) ∂jumpChainLaw Δ Φ x
  let M : ℝ := Finset.univ.sup' ⟨x₀, Finset.mem_univ x₀⟩ fun y ↦ |f y|
  have hfb : ∀ y : S, |f y| ≤ M := fun y ↦ Finset.le_sup' (fun z ↦ |f z|) (Finset.mem_univ y)
  have hu_bdd : ∀ s y, |u s y| ≤ M := fun s y ↦ abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const M)
      (ae_of_all _ fun _ ↦ hfb _)).trans (by simp))
  have hu0 : ∀ x, u 0 x = f x := fun x ↦ by
    have hae : (fun ω ↦ f (jumpProcess ω 0)) =ᵐ[jumpChainLaw Δ Φ x] fun _ ↦ f x :=
      ((jumpChainLaw_ae_eval_zero Δ Φ x).and (jumpChainLaw_ae_waiting_pos Δ Φ x)).mono
        fun ω ⟨h0, hp⟩ ↦ by
          dsimp only; rw [jumpProcess_eq_of_mem (l := 0) (by simp)
            (by simpa [jumpTime_def] using hp 0), h0]
    simpa [u] using (integral_congr_ae hae).trans (by rw [integral_const, probReal_univ, one_smul])
  have hu_int_eq : ∀ {s : ℝ} (hs : 0 ≤ s) (x : S),
      u s x = Real.exp (-totalJumpRate Φ x * s) *
        (f x + ∫ v in (0 : ℝ)..s, Real.exp (totalJumpRate Φ x * v) *
          ∑ i : ι, Φ i x * u v (Δ i x)) := fun {s} hs x ↦ by
    have hren := integral_jumpProcess_renewal Δ hΦ f s.toNNReal x
    have hcov := intervalIntegral.integral_comp_sub_left
      (fun v ↦ Real.exp (-totalJumpRate Φ x * (s - v)) * ∑ i : ι, Φ i x * u v (Δ i x)) s
      (a := 0) (b := s)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hcov
    have hsub_eq : ∫ v in (0 : ℝ)..s, Real.exp (-totalJumpRate Φ x * v) *
        ∑ i : ι, Φ i x * u (s - v) (Δ i x) =
        Real.exp (-totalJumpRate Φ x * s) *
          ∫ v in (0 : ℝ)..s, Real.exp (totalJumpRate Φ x * v) * ∑ i : ι, Φ i x * u v (Δ i x) := by
      rw [hcov, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ ↦ by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hcongr : ∫ v in (0 : ℝ)..s, Real.exp (-totalJumpRate Φ x * v) * ∑ i : ι, Φ i x *
          (∫ ω, f (jumpProcess ω (s.toNNReal - v.toNNReal)) ∂jumpChainLaw Δ Φ (Δ i x)) =
        ∫ v in (0 : ℝ)..s, Real.exp (-totalJumpRate Φ x * v) *
          ∑ i : ι, Φ i x * u (s - v) (Δ i x) :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [Set.uIcc_of_le hs] at hv
        simp_rw [u, show s.toNNReal - v.toNNReal = (s - v).toNNReal from by
          ext; rw [NNReal.coe_sub (Real.toNNReal_le_toNNReal hv.2)]
          simp [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ hv.1,
            Real.coe_toNNReal _ (sub_nonneg.mpr hv.2)]]
    rw [Real.coe_toNNReal s hs] at hren
    rw [← show u s x = ∫ ω, f (jumpProcess ω s.toNNReal) ∂jumpChainLaw Δ Φ x from rfl] at hren
    rw [hren, hcongr, hsub_eq]; ring
  have hu_cont : Continuous u := continuous_pi fun x ↦ by
    have hu_meas : ∀ y : S, Measurable (fun s : ℝ ↦ u s y) := fun y ↦
      ((measurable_of_countable f).comp (measurable_uncurry_jumpProcess.comp
        (measurable_real_toNNReal.prodMap
          measurable_id))).stronglyMeasurable.integral_prod_right'.measurable
    let h_x : ℝ → ℝ := fun v ↦ Real.exp (totalJumpRate Φ x * v) * ∑ i : ι, Φ i x * u v (Δ i x)
    have hh_int : ∀ a b : ℝ, IntervalIntegrable h_x volume a b := fun a b ↦
      IntervalIntegrable.mono_fun (intervalIntegrable_const
          (c := Real.exp (|totalJumpRate Φ x| * max |a| |b|) * (totalJumpRate Φ x * max M 0)))
        (((measurable_const.mul measurable_id).exp).mul
          (Finset.measurable_sum _ fun i _ ↦ (hu_meas (Δ i x)).const_mul _)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_uIoc).mono fun v hv ↦ by
          have hv' := Set.uIoc_subset_uIcc hv
          have hv_abs : |v| ≤ max |a| |b| := by
            rcases Set.mem_uIcc.mp hv' with ⟨_, _⟩ | ⟨_, _⟩ <;> exact abs_le.mpr
              ⟨by linarith [neg_abs_le a, neg_abs_le b, le_max_left |a| |b|, le_max_right |a| |b|],
               by linarith [le_abs_self a, le_abs_self b, le_max_left |a| |b|,
                 le_max_right |a| |b|]⟩
          dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (totalJumpRate_nonneg (hΦ · x)) (le_max_right _ _)))]
          exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv_abs (abs_nonneg _))))
            ((Finset.abs_sum_le_sum_abs _ _).trans (by
              calc ∑ i : ι, |Φ i x * u v (Δ i x)|
                  ≤ ∑ i : ι, Φ i x * max M 0 := Finset.sum_le_sum fun i _ ↦ by
                    rw [abs_mul, abs_of_nonneg (hΦ i x)]
                    exact mul_le_mul_of_nonneg_left ((hu_bdd v (Δ i x)).trans (le_max_left _ _))
                      (hΦ i x)
                _ = totalJumpRate Φ x * max M 0 := by rw [← Finset.sum_mul, totalJumpRate_apply]))
            (abs_nonneg _) (Real.exp_pos _).le)
    refine continuousOn_univ.mp ?_; rw [← Set.Iic_union_Ici (a := (0 : ℝ))]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · exact (continuousOn_const (c := f x)).congr fun s hs ↦ by
        simpa [u, Real.toNNReal_of_nonpos hs] using hu0 x
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.add (intervalIntegral.continuous_primitive hh_int 0))).continuousOn.congr
        fun s hs ↦ hu_int_eq hs x
  let q : S → S → ℝ := jumpOpMatrix Δ Φ
  let A : (S → ℝ) →L[ℝ] (S → ℝ) := jumpGeneratorCLM q
  have hA_eq : ∀ g : S → ℝ, A g = jumpOp Δ Φ g := fun g ↦ by
    rw [show A = jumpGeneratorCLM q from rfl, jumpGeneratorCLM_apply,
      ← jumpRateMatrix_mulVec, (isMarkovGenerator_jumpOpMatrix Δ hΦ).jumpRateMatrix_eq,
      jumpOpMatrix_mulVec]
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (A (u s)) (Set.Ici s) s := fun s hs ↦ by
    rw [hasDerivWithinAt_pi]; intro x
    let h_x : ℝ → ℝ := fun v ↦ Real.exp (totalJumpRate Φ x * v) * ∑ i : ι, Φ i x * u v (Δ i x)
    have hh_cont : Continuous h_x :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_finsetSum _ fun i _ ↦
        continuous_const.mul ((continuous_apply (Δ i x)).comp hu_cont))
    let G : ℝ → ℝ := fun v ↦ Real.exp (-totalJumpRate Φ x * v) * (f x + ∫ r in (0 : ℝ)..v, h_x r)
    have hexp_d : HasDerivAt (fun v ↦ Real.exp (-totalJumpRate Φ x * v))
        (-totalJumpRate Φ x * Real.exp (-totalJumpRate Φ x * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-totalJumpRate Φ x)).exp
    have hG_deriv : HasDerivAt G (A (u s) x) s := by
      refine (hexp_d.mul ((hasDerivAt_const s (f x)).add
        (hh_cont.integral_hasStrictDerivAt 0 s).hasDerivAt)).congr_deriv ?_
      rw [hA_eq, jumpOp_apply]
      calc (-totalJumpRate Φ x * Real.exp (-totalJumpRate Φ x * s)) *
              ((fun _ ↦ f x) s + ∫ r in (0 : ℝ)..s, h_x r) +
              Real.exp (-totalJumpRate Φ x * s) * (0 + h_x s)
          = -totalJumpRate Φ x * G s +
              (Real.exp (-totalJumpRate Φ x * s) * Real.exp (totalJumpRate Φ x * s)) *
                ∑ i : ι, Φ i x * u s (Δ i x) := by dsimp only [G, h_x]; ring
        _ = -totalJumpRate Φ x * u s x + ∑ i : ι, Φ i x * u s (Δ i x) := by
              have hus : u s x = Real.exp (-totalJumpRate Φ x * s) *
                  (f x + ∫ r in (0 : ℝ)..s, h_x r) := hu_int_eq hs x
              rw [show G s = u s x from hus.symm, ← Real.exp_add,
                show -totalJumpRate Φ x * s + totalJumpRate Φ x * s = 0 by ring,
                Real.exp_zero, one_mul]
        _ = ∑ i : ι, Φ i x * (u s (Δ i x) - u s x) := by
              rw [totalJumpRate_apply, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
                ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact hG_deriv.hasDerivWithinAt.congr (fun v hv ↦ hu_int_eq (hs.trans hv) x) (hu_int_eq hs x)
  have hflow := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
    hu_cont.continuousOn hderiv t.coe_nonneg
  rw [funext hu0] at hflow
  have hmat := (isMarkovGenerator_jumpOpMatrix Δ hΦ).exp_smul_mulVec_eq_jumpSemigroup (t : ℝ) f
  rw [jumpSemigroup_def (q := q)] at hmat
  simpa [u, A] using (congrFun hflow x₀).trans (congrFun hmat.symm x₀)
end SemigroupEquality
end GeneratorMatrixAndSemigroup

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma bool_semigroup_eval {Δ : Unit → Bool → Bool} {Φ : Unit → Bool → ℝ}
    (hΦ : ∀ i b, 0 ≤ Φ i b) {v : Bool → ℝ} {a : ℝ}
    (hQv : jumpGeneratorCLM (jumpOpMatrix Δ Φ : Bool → Bool → ℝ) v = a • v) (b₀ b₁ : ℝ)
    (t : ℝ≥0) :
    ∫ ω, (b₀ • (fun _ : Bool ↦ (1 : ℝ)) + b₁ • v) (jumpProcess ω t) ∂jumpChainLaw Δ Φ false =
      b₀ + b₁ * Real.exp (a * (t : ℝ)) * v false := by
  let q : Bool → Bool → ℝ := jumpOpMatrix Δ Φ
  have hexp_c : NormedSpace.exp ((t : ℝ) • jumpGeneratorCLM q) (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 :=
    ContinuousLinearMap.exp_apply_of_apply_eq_zero
      (by rw [smul_apply, jumpGeneratorCLM_const q 1, smul_zero])
  have hexp_v : NormedSpace.exp ((t : ℝ) • jumpGeneratorCLM q) v = Real.exp (a * (t : ℝ)) • v := by
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ (μ := (t : ℝ) * a)
      (by rw [smul_apply, hQv, smul_smul]), ← Real.exp_eq_exp_ℝ]; congr 2; ring
  have hmat := (isMarkovGenerator_jumpOpMatrix Δ hΦ).exp_smul_mulVec_eq_jumpSemigroup (t : ℝ)
    (b₀ • (fun _ : Bool ↦ (1 : ℝ)) + b₁ • v)
  rw [jumpSemigroup_def (q := q)] at hmat
  rw [integral_jumpProcess_eq_exp_smul_mulVec Δ hΦ _ t false, hmat,
    map_add, map_smul, map_smul, hexp_c, hexp_v]; simp [mul_assoc]

/-- Symmetric two-state flip map on `Bool`. -/
def boolFlipJumpMap (_ : Unit) (b : Bool) : Bool := !b

/-- Definitional expansion of `ProbabilityTheory.boolFlipJumpMap`. -/
lemma boolFlipJumpMap_def : boolFlipJumpMap = fun _ b ↦ !b := rfl

/-- Evaluation of `ProbabilityTheory.boolFlipJumpMap`. -/
@[simp, grind =]
lemma boolFlipJumpMap_apply (u : Unit) (b : Bool) : boolFlipJumpMap u b = !b := rfl

/-- Constant unit flip rate on `Bool`. -/
def boolFlipJumpRate (_ : Unit) (_ : Bool) : ℝ := 1

/-- Definitional expansion of `ProbabilityTheory.boolFlipJumpRate`. -/
lemma boolFlipJumpRate_def : boolFlipJumpRate = fun _ _ ↦ (1 : ℝ) := rfl

/-- Evaluation of `ProbabilityTheory.boolFlipJumpRate`. -/
@[simp, grind =]
lemma boolFlipJumpRate_apply (u : Unit) (b : Bool) : boolFlipJumpRate u b = 1 := rfl

/-- Positive generator witness: the two-state flip `jumpOpMatrix` is a Markov generator. -/
theorem isMarkovGenerator_boolFlip :
    (jumpOpMatrix boolFlipJumpMap boolFlipJumpRate).IsMarkovGenerator :=
  isMarkovGenerator_jumpOpMatrix boolFlipJumpMap fun _ _ ↦ zero_le_one

/-- Exact closed-form verification on `Bool`: the symmetric flip CTMC matches
$(1 - e^{-2t}) / 2$. -/
theorem integral_jumpProcess_boolFlip_eq (t : ℝ≥0) :
    ∫ ω, (fun b : Bool ↦ if b then (1 : ℝ) else 0) (jumpProcess ω t)
        ∂jumpChainLaw boolFlipJumpMap boolFlipJumpRate false =
      (1 - Real.exp (-2 * (t : ℝ))) / 2 := by
  let v : Bool → ℝ := fun b ↦ if b then 1 else -1
  let q : Bool → Bool → ℝ := jumpOpMatrix boolFlipJumpMap boolFlipJumpRate
  have hQv : jumpGeneratorCLM q v = (-2 : ℝ) • v := by
    rw [jumpGeneratorCLM_apply, ← jumpRateMatrix_mulVec,
      isMarkovGenerator_boolFlip.jumpRateMatrix_eq, jumpOpMatrix_mulVec]
    ext b; rw [jumpOp_apply]; cases b <;> norm_num [boolFlipJumpMap, boolFlipJumpRate, v]
  rw [show (fun b : Bool ↦ if b then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) • (fun _ : Bool ↦ (1 : ℝ)) + (1 / 2 : ℝ) • v from
        by ext b; cases b <;> norm_num [v],
    bool_semigroup_eval (Φ := boolFlipJumpRate) (fun _ _ ↦ zero_le_one) hQv (1 / 2) (1 / 2) t]
  norm_num [v]; ring

/-- Absorbing-state flip rate on `Bool`: rate `1` from `false` to `true`, rate `0` at `true`. -/
def boolAbsorbJumpRate (_ : Unit) (b : Bool) : ℝ := if b then 0 else 1

/-- Definitional expansion of `ProbabilityTheory.boolAbsorbJumpRate`. -/
lemma boolAbsorbJumpRate_def :
    boolAbsorbJumpRate = fun _ b ↦ if b then (0 : ℝ) else 1 := rfl

/-- Evaluation of `ProbabilityTheory.boolAbsorbJumpRate`. -/
@[simp, grind =]
lemma boolAbsorbJumpRate_apply (u : Unit) (b : Bool) :
    boolAbsorbJumpRate u b = if b then 0 else 1 := rfl

/-- Started at the zero-rate absorbing state `true`, the process stays at `true` forever a.s. -/
theorem ae_jumpProcess_boolAbsorb_true :
    ∀ᵐ ω ∂jumpChainLaw boolFlipJumpMap boolAbsorbJumpRate true,
      ∀ t : ℝ≥0, jumpProcess ω t = true := by
  have hwait : waitingKernel boolAbsorbJumpRate true = Measure.dirac ⊤ :=
    waitingKernel_def boolAbsorbJumpRate true ▸
      ite_eq_right (not_lt.mpr (by simp [totalJumpRate_apply, boolAbsorbJumpRate]))
  have htop : ∀ᵐ ω ∂jumpChainLaw boolFlipJumpMap boolAbsorbJumpRate true, (ω 1).2 = ⊤ := by
    have hm1 : Measurable fun ω : ℕ → Bool × ℝ≥0∞ ↦ ω 1 := measurable_pi_apply 1
    rw [ae_iff, show {ω : ℕ → Bool × ℝ≥0∞ | ¬ (ω 1).2 = ⊤} =
        (fun ω : ℕ → Bool × ℝ≥0∞ ↦ ω 1) ⁻¹' ((Set.univ : Set Bool) ×ˢ {⊤}ᶜ) from by ext; simp,
      ← Measure.map_apply hm1 (MeasurableSet.univ.prod (measurableSet_singleton ⊤).compl),
      jumpChainLaw_eval_one, Measure.prod_prod, hwait,
      Measure.dirac_apply' _ (measurableSet_singleton ⊤).compl]; simp
  filter_upwards [jumpChainLaw_ae_eval_zero boolFlipJumpMap boolAbsorbJumpRate true, htop] with
    ω h0 h1 t
  rw [jumpProcess_eq_of_mem (l := 0) (by simp) (by simp [jumpTime_def, h1]), h0]

/-- Started at `false`, the absorbing two-state CTMC reaches `true` by time `t` with probability
$1 - e^{-t}$. -/
theorem jumpProcess_boolAbsorb_false_prob (t : ℝ≥0) :
    (jumpChainLaw boolFlipJumpMap boolAbsorbJumpRate false).real
      {ω : ℕ → Bool × ℝ≥0∞ | jumpProcess ω t = true} = 1 - Real.exp (-(t : ℝ)) := by
  let v : Bool → ℝ := fun b ↦ if b then 0 else 1
  let q : Bool → Bool → ℝ := jumpOpMatrix boolFlipJumpMap boolAbsorbJumpRate
  have hΦ : ∀ i b, 0 ≤ boolAbsorbJumpRate i b :=
    fun _ b ↦ by cases b <;> norm_num [boolAbsorbJumpRate]
  have hQv : jumpGeneratorCLM q v = (-1 : ℝ) • v := by
    rw [jumpGeneratorCLM_apply, ← jumpRateMatrix_mulVec,
      (isMarkovGenerator_jumpOpMatrix boolFlipJumpMap hΦ).jumpRateMatrix_eq, jumpOpMatrix_mulVec]
    ext b; rw [jumpOp_apply]; cases b <;> norm_num [boolFlipJumpMap, boolAbsorbJumpRate, v]
  have hm_ev : MeasurableSet {ω : ℕ → Bool × ℝ≥0∞ | jumpProcess ω t = true} :=
    measurableSet_eq_fun (measurable_jumpProcess (S := Bool) t) measurable_const
  have hind : (fun ω : ℕ → Bool × ℝ≥0∞ ↦
      ((1 : ℝ) • (fun _ : Bool ↦ (1 : ℝ)) + (-1 : ℝ) • v) (jumpProcess ω t)) =
      {ω : ℕ → Bool × ℝ≥0∞ | jumpProcess ω t = true}.indicator 1 := by
    ext ω; cases h : jumpProcess ω t <;> simp [v, h]
  rw [← integral_indicator_one hm_ev, ← hind, bool_semigroup_eval hΦ hQv 1 (-1) t]
  norm_num [v]; ring

/-- Sharpness witness for generator positivity: negative rates violate `Matrix.IsMarkovGenerator`.
-/
theorem exists_not_isMarkovGenerator_jumpOpMatrix :
    ∃ Φ : Unit → Bool → ℝ, ¬ (jumpOpMatrix boolFlipJumpMap Φ).IsMarkovGenerator := by
  refine ⟨fun _ _ ↦ -1, fun h ↦ ?_⟩
  have hoff := h.offDiag (by decide : false ≠ true)
  simp [jumpOpMatrix_apply, boolFlipJumpMap] at hoff; linarith

end Witnesses

end ProbabilityTheory

end

