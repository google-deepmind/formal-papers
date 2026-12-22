module

public import PaperLib.Probability.BrownianMotion.BridgeSupremum
import PaperLib.Probability.BrownianMotion.BridgeMaxTail
import PaperLib.Probability.BrownianMotion.EuclideanStayBall
import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Brownian Bridge Argmax: Unique Maximizer and Non-Independence from the Supremum

This module develops continuous-path argmax functionals on `C(unitInterval, ℝ)`, proves
almost-sure uniqueness of the global maximizer of both `|γ|` and `γ` under the canonical
standard Brownian bridge measure `stdBrownianBridgeMeasure`, and establishes that the argmax of
`|γ|` and the uniform norm `‖γ‖` are not stochastically independent under
`stdBrownianBridgeMeasure`.

1. **Continuous-path argmax functionals (`ProbabilityTheory.continuousArgmax`,
   `ProbabilityTheory.continuousArgmaxAbs`)**: earliest global maximizer
   `sInf {t : unitInterval | γ t = sSup (Set.range γ)}` and its absolute-value counterpart
   `continuousArgmax ⟨fun t ↦ |γ t|, γ.continuous.abs⟩`, closedness and compactness of the
   maximizer sets, attainment and minimality (`continuousArgmax_spec`, `continuousArgmaxAbs_spec`),
   sublevel characterization via compact-prefix suprema, and Borel measurability
   (`measurable_continuousArgmax`, `measurable_continuousArgmaxAbs`).
2. **Almost-sure uniqueness of maximizers (`ae_unique_maximizer_abs_stdBrownianBridgeMeasure`,
   `ae_unique_maximizer_stdBrownianBridgeMeasure`)**: endpoint vanishing and strict positivity of
   `‖γ‖` and `sSup (Set.range γ)` (comparing finite dyadic marginals against
   `projectiveBridge 1 gluedWienerProcess` and using recurrence of 1D Brownian motion), followed
   by reduction of non-uniqueness to a countable rational family of disjoint subinterval equality
   events `[a, b]` vs. `[c, d]`, each proved null via an explicit orthogonal Gaussian bump
   decomposition and Fubini's theorem.
3. **Non-independence of argmax and supremum**:
   `not_indepFun_argmaxAbs_norm_stdBrownianBridgeMeasure` shows that for any
   `T : C(unitInterval, ℝ) → ℝ` agreeing `stdBrownianBridgeMeasure`-almost everywhere with
   `(continuousArgmaxAbs · : ℝ)`, `¬ IndepFun T (fun γ ↦ ‖γ‖) stdBrownianBridgeMeasure`,
   combining positive mass of `{continuousArgmaxAbs < 1 / 100}`, local-bridge sub-Gaussian upper
   bounds on `{continuousArgmaxAbs < 1 / 100 ∧ C < ‖γ‖}`, and Mills-ratio lower bounds on
   `{C < ‖γ‖}` via the midpoint marginal `γ (1 / 2)`.

## Main declarations

* `ProbabilityTheory.continuousArgmax`, `ProbabilityTheory.continuousArgmax_def`,
  `ProbabilityTheory.continuousArgmaxAbs`, `ProbabilityTheory.continuousArgmaxAbs_def`,
  `ProbabilityTheory.isClosed_argmaxSet`, `ProbabilityTheory.isCompact_argmaxSet`,
  `ProbabilityTheory.isClosed_argmaxAbsSet`, `ProbabilityTheory.isCompact_argmaxAbsSet`,
  `ProbabilityTheory.continuousArgmax_spec`, `ProbabilityTheory.continuousArgmax_le_of_eq`,
  `ProbabilityTheory.continuousArgmaxAbs_spec`, `ProbabilityTheory.continuousArgmaxAbs_le_of_eq`,
  `ProbabilityTheory.continuousArgmax_le_iff`, `ProbabilityTheory.continuousArgmaxAbs_le_iff`,
  `ProbabilityTheory.continuousArgmax_const`, `ProbabilityTheory.continuousArgmaxAbs_const`,
  `ProbabilityTheory.continuousArgmax_zero`, `ProbabilityTheory.continuousArgmaxAbs_zero`,
  `ProbabilityTheory.measurable_continuousArgmax`,
  `ProbabilityTheory.measurable_continuousArgmaxAbs`.
* `ProbabilityTheory.ae_eval_endpoints_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.ae_norm_pos_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.ae_sup_pos_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.ae_unique_maximizer_abs_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.ae_unique_maximizer_stdBrownianBridgeMeasure`.
* `ProbabilityTheory.not_indepFun_argmaxAbs_norm_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.exists_stdBrownianBridgeMeasure_argmax_witness`.

## References

* Dietmar Ferger, *On the supremum and its location of the standardized uniform empirical
  process*, arXiv:2512.17674 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Continuous Path Argmax on `C(unitInterval, ℝ)` -/

section ContinuousArgmax

/-- **Earliest global maximizer** of a continuous path `γ : C(unitInterval, ℝ)`:
`sInf {t : unitInterval | γ t = sSup (Set.range γ)}`. -/
def continuousArgmax (γ : C(unitInterval, ℝ)) : unitInterval :=
  sInf {t : unitInterval | γ t = sSup (Set.range γ)}

/-- Definitional unfolding of `continuousArgmax`. -/
theorem continuousArgmax_def (γ : C(unitInterval, ℝ)) :
    continuousArgmax γ = sInf {t : unitInterval | γ t = sSup (Set.range γ)} := rfl

/-- **Earliest global maximizer of `|γ|`** for a continuous path `γ : C(unitInterval, ℝ)`. -/
def continuousArgmaxAbs (γ : C(unitInterval, ℝ)) : unitInterval :=
  continuousArgmax ⟨fun t ↦ |γ t|, γ.continuous.abs⟩

/-- Definitional unfolding of `continuousArgmaxAbs`. -/
theorem continuousArgmaxAbs_def (γ : C(unitInterval, ℝ)) :
    continuousArgmaxAbs γ = continuousArgmax ⟨fun t ↦ |γ t|, γ.continuous.abs⟩ := rfl

private lemma sSup_range_abs_eq_norm (γ : C(unitInterval, ℝ)) :
    sSup (Set.range fun t : unitInterval ↦ |γ t|) = ‖γ‖ := by
  let S : Set ℝ := Set.range fun t : unitInterval ↦ |γ t|
  have hne : S.Nonempty := Set.range_nonempty _
  have hbdd : BddAbove S := ⟨‖γ‖, by rintro _ ⟨t, rfl⟩; exact γ.norm_coe_le_norm t⟩
  have hnn : 0 ≤ sSup S := Real.sSup_nonneg (by rintro _ ⟨t, rfl⟩; exact abs_nonneg _)
  refine le_antisymm (csSup_le hne (by rintro _ ⟨t, rfl⟩; exact γ.norm_coe_le_norm t)) ?_
  refine (ContinuousMap.norm_le γ hnn).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs]
  exact le_csSup hbdd ⟨t, rfl⟩

/-- The global maximizer set `{t : unitInterval | γ t = sSup (Set.range γ)}` is closed. -/
theorem isClosed_argmaxSet (γ : C(unitInterval, ℝ)) :
    IsClosed {t : unitInterval | γ t = sSup (Set.range γ)} :=
  isClosed_singleton.preimage γ.continuous

/-- The global maximizer set `{t : unitInterval | γ t = sSup (Set.range γ)}` is compact. -/
theorem isCompact_argmaxSet (γ : C(unitInterval, ℝ)) :
    IsCompact {t : unitInterval | γ t = sSup (Set.range γ)} :=
  (isClosed_argmaxSet γ).isCompact

/-- The absolute maximizer set `{t : unitInterval | |γ t| = ‖γ‖}` is closed. -/
theorem isClosed_argmaxAbsSet (γ : C(unitInterval, ℝ)) :
    IsClosed {t : unitInterval | |γ t| = ‖γ‖} :=
  isClosed_singleton.preimage γ.continuous.abs

/-- The absolute maximizer set `{t : unitInterval | |γ t| = ‖γ‖}` is compact. -/
theorem isCompact_argmaxAbsSet (γ : C(unitInterval, ℝ)) :
    IsCompact {t : unitInterval | |γ t| = ‖γ‖} :=
  (isClosed_argmaxAbsSet γ).isCompact

/-- Attainment: `continuousArgmax γ` attains `sSup (Set.range γ)`. -/
theorem continuousArgmax_spec (γ : C(unitInterval, ℝ)) :
    γ (continuousArgmax γ) = sSup (Set.range γ) := by
  obtain ⟨t₀, ht₀⟩ := γ.exists_apply_eq_supVal
  rw [ContinuousMap.supVal_def] at ht₀
  have hne : {t : unitInterval | γ t = sSup (Set.range γ)}.Nonempty := ⟨t₀, ht₀⟩
  exact (isGLB_sInf {t : unitInterval | γ t = sSup (Set.range γ)}).mem_of_isClosed hne
    (isClosed_argmaxSet γ)

/-- Minimality: `continuousArgmax γ` is less than or equal to every global maximizer of `γ`. -/
theorem continuousArgmax_le_of_eq {γ : C(unitInterval, ℝ)} {t : unitInterval}
    (ht : γ t = sSup (Set.range γ)) :
    continuousArgmax γ ≤ t :=
  sInf_le ht

/-- Attainment: `continuousArgmaxAbs γ` attains `‖γ‖`. -/
theorem continuousArgmaxAbs_spec (γ : C(unitInterval, ℝ)) :
    |γ (continuousArgmaxAbs γ)| = ‖γ‖ := by
  rw [continuousArgmaxAbs_def]
  have hspec := continuousArgmax_spec ⟨fun t ↦ |γ t|, γ.continuous.abs⟩
  simpa [sSup_range_abs_eq_norm γ] using hspec

/-- Minimality: `continuousArgmaxAbs γ` is less than or equal to every global maximizer of `|γ|`. -/
theorem continuousArgmaxAbs_le_of_eq {γ : C(unitInterval, ℝ)} {t : unitInterval}
    (ht : |γ t| = ‖γ‖) :
    continuousArgmaxAbs γ ≤ t := by
  rw [continuousArgmaxAbs_def]
  exact continuousArgmax_le_of_eq (by simpa [sSup_range_abs_eq_norm γ] using ht)

/-- Sublevel characterization of `continuousArgmax γ`: `continuousArgmax γ ≤ a` if and only if
`sSup (Set.range γ) ≤ sSup (γ '' Set.Icc 0 a)`. -/
theorem continuousArgmax_le_iff (γ : C(unitInterval, ℝ)) (a : unitInterval) :
    continuousArgmax γ ≤ a ↔ sSup (Set.range γ) ≤ sSup (γ '' Set.Icc 0 a) := by
  constructor
  · intro ha
    have hbdd : BddAbove (γ '' Set.Icc 0 a) :=
      (isCompact_Icc.image_of_continuousOn γ.continuous.continuousOn).bddAbove
    rw [← continuousArgmax_spec γ]
    exact le_csSup hbdd ⟨continuousArgmax γ, ⟨zero_le, ha⟩, rfl⟩
  · intro hle
    have hK : IsCompact (γ '' Set.Icc 0 a) :=
      isCompact_Icc.image_of_continuousOn γ.continuous.continuousOn
    have hne : (γ '' Set.Icc 0 a).Nonempty := (nonempty_Icc.mpr zero_le).image γ
    obtain ⟨t, ht_mem, ht_eq⟩ := hK.sSup_mem hne
    have htop : sSup (γ '' Set.Icc 0 a) ≤ sSup (Set.range γ) :=
      csSup_le hne (by
        rintro _ ⟨s, _, rfl⟩
        exact ContinuousMap.supVal_def γ ▸ γ.apply_le_supVal s)
    exact (continuousArgmax_le_of_eq (ht_eq.trans (le_antisymm htop hle))).trans ht_mem.2

/-- Sublevel characterization of `continuousArgmaxAbs γ`: `continuousArgmaxAbs γ ≤ a` if and only if
`‖γ‖ ≤ sSup ((fun t : unitInterval ↦ |γ t|) '' Set.Icc 0 a)`. -/
theorem continuousArgmaxAbs_le_iff (γ : C(unitInterval, ℝ)) (a : unitInterval) :
    continuousArgmaxAbs γ ≤ a ↔
      ‖γ‖ ≤ sSup ((fun t : unitInterval ↦ |γ t|) '' Set.Icc 0 a) := by
  rw [continuousArgmaxAbs_def, continuousArgmax_le_iff]
  simp only [ContinuousMap.coe_mk, sSup_range_abs_eq_norm γ]

/-- Earliest maximizer of a constant path on `unitInterval` is `0`. -/
@[simp, grind =]
theorem continuousArgmax_const (c : ℝ) :
    continuousArgmax (ContinuousMap.const unitInterval c) = 0 := by
  refine le_antisymm (continuousArgmax_le_of_eq ?_) zero_le
  have h1 : (ContinuousMap.const unitInterval c).supVal = c := ContinuousMap.supVal_const c
  simpa [ContinuousMap.supVal_def] using h1.symm

/-- Earliest absolute maximizer of a constant path on `unitInterval` is `0`. -/
@[simp, grind =]
theorem continuousArgmaxAbs_const (c : ℝ) :
    continuousArgmaxAbs (ContinuousMap.const unitInterval c) = 0 := by
  refine le_antisymm (continuousArgmaxAbs_le_of_eq ?_) zero_le
  refine le_antisymm ?_ ?_
  · simpa using (ContinuousMap.const unitInterval c).norm_coe_le_norm 0
  · refine (ContinuousMap.norm_le _ (abs_nonneg c)).mpr fun t ↦ ?_
    simp [Real.norm_eq_abs]

/-- Earliest maximizer of the zero path on `unitInterval` is `0`. -/
@[simp, grind =]
theorem continuousArgmax_zero :
    continuousArgmax (0 : C(unitInterval, ℝ)) = 0 := by
  simpa using continuousArgmax_const 0

/-- Earliest absolute maximizer of the zero path on `unitInterval` is `0`. -/
@[simp, grind =]
theorem continuousArgmaxAbs_zero :
    continuousArgmaxAbs (0 : C(unitInterval, ℝ)) = 0 := by
  simpa using continuousArgmaxAbs_const 0

private lemma isClosed_continuousArgmax_coe_le (x : ℝ) :
    IsClosed {γ : C(unitInterval, ℝ) | (continuousArgmax γ : ℝ) ≤ x} := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hempty : {γ : C(unitInterval, ℝ) | (continuousArgmax γ : ℝ) ≤ x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun γ hγ ↦ not_le.mpr (hx0.trans_le
          (continuousArgmax γ).property.1) hγ
    rw [hempty]
    exact isClosed_empty
  · rcases le_or_gt 1 x with hx1 | hx1
    · have huniv : {γ : C(unitInterval, ℝ) | (continuousArgmax γ : ℝ) ≤ x} = Set.univ := by
        ext γ
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact (continuousArgmax γ).property.2.trans hx1
      rw [huniv]
      exact isClosed_univ
    · let a : unitInterval := ⟨x, hx0, hx1.le⟩
      let clamp : C(unitInterval, unitInterval) :=
        ⟨fun t ↦ min t a, continuous_id.min continuous_const⟩
      let prefixSup : C(unitInterval, ℝ) → ℝ := fun γ ↦ (γ.comp clamp).supVal
      have hprefix_cont : Continuous prefixSup :=
        ContinuousMap.continuous_supVal.comp (ContinuousMap.continuous_precomp clamp)
      have hsub_eq : {γ : C(unitInterval, ℝ) | (continuousArgmax γ : ℝ) ≤ x} =
          {γ : C(unitInterval, ℝ) | γ.supVal ≤ prefixSup γ} := by
        ext γ
        have heq_img : Set.range (γ.comp clamp) = γ '' Set.Icc 0 a := by
          ext y
          simp only [mem_range, ContinuousMap.comp_apply, mem_image, mem_Icc, clamp,
            ContinuousMap.coe_mk]
          constructor
          · rintro ⟨t, rfl⟩; exact ⟨min t a, ⟨zero_le, min_le_right t a⟩, rfl⟩
          · rintro ⟨t, ht, rfl⟩; exact ⟨t, by rw [min_eq_left ht.2]⟩
        have hle_coe : ((continuousArgmax γ : ℝ) ≤ x) ↔ continuousArgmax γ ≤ a := by
          change ((continuousArgmax γ : ℝ) ≤ (a : ℝ)) ↔ continuousArgmax γ ≤ a
          exact Subtype.coe_le_coe.symm
        rw [mem_ofPred_eq, mem_ofPred_eq, hle_coe, continuousArgmax_le_iff γ a,
          ContinuousMap.supVal_def]
        dsimp only [prefixSup]
        rw [ContinuousMap.supVal_def, heq_img]
      rw [hsub_eq]
      exact isClosed_le ContinuousMap.continuous_supVal hprefix_cont

/-- `continuousArgmax` is Borel measurable on `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem measurable_continuousArgmax : Measurable continuousArgmax := by
  have hcoe : Measurable (fun γ : C(unitInterval, ℝ) ↦ (continuousArgmax γ : ℝ)) :=
    measurable_of_Iic fun x ↦ (isClosed_continuousArgmax_coe_le x).measurableSet
  exact hcoe.subtype_mk

/-- `continuousArgmaxAbs` is Borel measurable on `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem measurable_continuousArgmaxAbs : Measurable continuousArgmaxAbs := by
  let absMap : C(unitInterval, ℝ) → C(unitInterval, ℝ) :=
    fun γ ↦ ⟨fun t ↦ |γ t|, γ.continuous.abs⟩
  have habs_cont : Continuous absMap :=
    ContinuousMap.continuous_of_continuous_uncurry absMap (continuous_abs.comp continuous_eval)
  have heq : continuousArgmaxAbs = continuousArgmax ∘ absMap :=
    funext continuousArgmaxAbs_def
  rw [heq]
  exact measurable_continuousArgmax.comp habs_cont.measurable

end ContinuousArgmax

/-! ### 2. Almost-Sure Uniqueness of Maximizers under `stdBrownianBridgeMeasure` -/

section UniqueMaximizer

private def gluedBridgeMap : (ℕ → C(unitInterval, ℝ)) → C(unitInterval, ℝ) :=
  bridgeProjCLM ∘ unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess

private lemma measurable_gluedBridgeMap : Measurable gluedBridgeMap :=
  bridgeProjCLM.continuous.measurable.comp
    (measurable_unitIntervalRestrict continuous_gluedWienerProcess measurable_gluedWienerProcess)

private lemma map_gluedBridgeMap :
    stdWienerInfinitePi.map gluedBridgeMap =
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  have hlaw := hasLaw_unitIntervalRestrict_stdWienerMeasure isPreBrownianReal_gluedWienerProcess
    continuous_gluedWienerProcess
  rw [coe_stdBrownianBridgeMeasure, ← hlaw.map_eq,
    Measure.map_map bridgeProjCLM.continuous.measurable
      (measurable_unitIntervalRestrict continuous_gluedWienerProcess measurable_gluedWienerProcess)]
  rfl

private lemma gluedBridgeMap_apply (ω : ℕ → C(unitInterval, ℝ)) (t : unitInterval) :
    gluedBridgeMap ω t = brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ ω := by
  have ht_le : (⟨t.val, t.property.1⟩ : ℝ≥0) ≤ 1 :=
      NNReal.coe_le_coe.mp (show t.val ≤ 1 from t.property.2)
  have h1 : (⟨(1 : unitInterval).val, (1 : unitInterval).property.1⟩ : ℝ≥0) = 1 := by ext; simp
  simp only [gluedBridgeMap, Function.comp_apply, bridgeProjCLM_apply, unitIntervalRestrict_apply]
  rw [brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) ht_le, h1]
  simp; rfl

/-- Under `stdBrownianBridgeMeasure`, both endpoints vanish almost surely: `γ 0 = 0 ∧ γ 1 = 0`. -/
theorem ae_eval_endpoints_stdBrownianBridgeMeasure :
    ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)), γ 0 = 0 ∧ γ 1 = 0 := by
  have h0 : ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)), γ 0 = 0 := by
    have hlaw := hasLaw_eval_stdBrownianBridgeMeasure 0
    have hdir : gaussianReal 0 ⟨((0 : unitInterval) : ℝ) * (1 - ((0 : unitInterval) : ℝ)),
        mul_nonneg (0 : unitInterval).property.1 (sub_nonneg.mpr (0 : unitInterval).property.2)⟩ =
        Measure.dirac 0 := by
      calc gaussianReal 0 ⟨((0 : unitInterval) : ℝ) * (1 - ((0 : unitInterval) : ℝ)),
            mul_nonneg (0 : unitInterval).property.1 (sub_nonneg.mpr (0 : unitInterval).property.2)⟩
          = gaussianReal 0 0 := by
            congr 1; apply NNReal.coe_injective; exact (by norm_num : (0 : ℝ) * (1 - 0) = 0)
        _ = Measure.dirac 0 := gaussianReal_zero_var 0
    rw [hdir] at hlaw
    exact hlaw.ae_eq_of_dirac
  have h1 : ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)), γ 1 = 0 := by
    have hlaw := hasLaw_eval_stdBrownianBridgeMeasure 1
    have hdir : gaussianReal 0 ⟨((1 : unitInterval) : ℝ) * (1 - ((1 : unitInterval) : ℝ)),
        mul_nonneg (1 : unitInterval).property.1 (sub_nonneg.mpr (1 : unitInterval).property.2)⟩ =
        Measure.dirac 0 := by
      calc gaussianReal 0 ⟨((1 : unitInterval) : ℝ) * (1 - ((1 : unitInterval) : ℝ)),
            mul_nonneg (1 : unitInterval).property.1 (sub_nonneg.mpr (1 : unitInterval).property.2)⟩
          = gaussianReal 0 0 := by
            congr 1; apply NNReal.coe_injective; exact (by norm_num : (1 : ℝ) * (1 - 1) = 0)
        _ = Measure.dirac 0 := gaussianReal_zero_var 0
    rw [hdir] at hlaw
    exact hlaw.ae_eq_of_dirac
  exact h0.and h1

/-- Under `stdBrownianBridgeMeasure`, `0 < ‖γ‖` holds almost surely. -/
theorem ae_norm_pos_stdBrownianBridgeMeasure :
    ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)), 0 < ‖γ‖ := by
  rw [ae_iff]
  have heq : {γ : C(unitInterval, ℝ) | ¬ 0 < ‖γ‖} = {0} := by
    ext γ
    simp only [mem_ofPred_eq, not_lt, mem_singleton_iff]
    exact ⟨fun h ↦ norm_eq_zero.mp (le_antisymm h (norm_nonneg γ)), fun h ↦ by rw [h, norm_zero]⟩
  rw [heq, stdBrownianBridgeMeasure_singleton_zero]

private def dyadicPt (n k : ℕ) : unitInterval :=
  ⟨((min k (2 ^ n) : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (min_le_right k (2 ^ n))) (Nat.cast_nonneg _)⟩

private def dyadicGrid (n : ℕ) : Finset unitInterval :=
  (Finset.range (2 ^ n + 1)).image (dyadicPt n)

private lemma dyadicGrid_mono : Monotone dyadicGrid := by
  refine monotone_nat_of_le_succ fun n t ht ↦ ?_
  rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
  have hk_le : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine Finset.mem_image.mpr ⟨2 * k, Finset.mem_range.mpr (by rw [pow_succ]; omega), ?_⟩
  apply Subtype.ext
  have h1 : min (2 * k) (2 ^ (n + 1)) = 2 * k := min_eq_left (by rw [pow_succ]; omega)
  have h2 : min k (2 ^ n) = k := min_eq_left hk_le
  simp only [dyadicPt]
  rw [h1, h2]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  field_simp

private lemma exists_dyadicPt_mem_ball {t : unitInterval} {ε : ℝ} (hε : 0 < ε) :
    ∃ n k : ℕ, k ≤ 2 ^ n ∧ dist (dyadicPt n k) t < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  let k : ℕ := ⌊(t : ℝ) * ((2 ^ n : ℕ) : ℝ)⌋₊
  have hk_le : k ≤ 2 ^ n := by
    have hmul : (t : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
      mul_le_of_le_one_left hpow_pos.le t.property.2
    exact (Nat.floor_mono hmul).trans_eq (Nat.floor_natCast (2 ^ n))
  refine ⟨n, k, hk_le, ?_⟩
  have hmin : min k (2 ^ n) = k := min_eq_left hk_le
  have hlo : (k : ℝ) ≤ (t : ℝ) * ((2 ^ n : ℕ) : ℝ) :=
    Nat.floor_le (mul_nonneg t.property.1 hpow_pos.le)
  have hhi : (t : ℝ) * ((2 ^ n : ℕ) : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdist : |(dyadicPt n k : ℝ) - (t : ℝ)| < 1 / ((2 ^ n : ℕ) : ℝ) := by
    simp only [dyadicPt, hmin]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hpow_pos).mpr hlo)),
      sub_lt_iff_lt_add, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv,
      lt_div_iff₀ hpow_pos]
    linarith
  have hpow_eq : (1 / ((2 ^ n : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ n := by simp [one_div, inv_pow]
  rw [Subtype.dist_eq, Real.dist_eq]
  exact hdist.trans (hpow_eq ▸ hn)

/-- Under `stdBrownianBridgeMeasure`, `0 < sSup (Set.range γ)` holds almost surely. -/
theorem ae_sup_pos_stdBrownianBridgeMeasure :
    ∀ᵐ γ : C(unitInterval, ℝ) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      0 < sSup (Set.range γ) := by
  let E_bridge : ℕ → Set C(unitInterval, ℝ) :=
    fun n ↦ {γ : C(unitInterval, ℝ) | ∃ t ∈ dyadicGrid n, 0 < γ t}
  let E_br : ℕ → Set (ℕ → C(unitInterval, ℝ)) :=
    fun n ↦ {ω | ∃ t ∈ dyadicGrid n, 0 < brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩
        ω}
  let E_proj : ℕ → Set (ℕ → C(unitInterval, ℝ)) :=
    fun n ↦ {ω | ∃ t ∈ dyadicGrid n, 0 < projectiveBridge 1 gluedWienerProcess ⟨t.val,
        t.property.1⟩ ω}
  have hE_bridge_meas (n : ℕ) : MeasurableSet (E_bridge n) := by
    have heq : E_bridge n = ⋃ t ∈ dyadicGrid n, {γ : C(unitInterval, ℝ) | 0 < γ t} := by
      ext γ; simp [E_bridge]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun t _ ↦
      measurableSet_lt measurable_const (ContinuousMap.measurable_eval t)
  have hmeas_eq (n : ℕ) :
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) (E_bridge n) =
        stdWienerInfinitePi (E_proj n) := by
    have h1 : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) (E_bridge n) =
        stdWienerInfinitePi (E_br n) := by
      rw [← map_gluedBridgeMap, Measure.map_apply measurable_gluedBridgeMap (hE_bridge_meas n)]
      congr 1
      ext ω
      simp only [mem_preimage, E_bridge, E_br, mem_ofPred_eq, gluedBridgeMap_apply]
    rw [h1]
    let I : Finset ℝ≥0 := (dyadicGrid n).image unitInterval.toNNReal
    let U_set : Set (I → ℝ) := {y : I → ℝ | ∃ s : I, 0 < y s}
    have hU_meas : MeasurableSet U_set := by
      have heq : U_set = ⋃ s : I, {y : I → ℝ | 0 < y s} := by ext y; simp [U_set]
      rw [heq]
      exact MeasurableSet.iUnion fun s ↦ measurableSet_lt measurable_const (measurable_pi_apply s)
    have hid := identDistrib_restrict_projectiveBridge isPreBrownianReal_gluedWienerProcess
      (zero_lt_one : (0 : ℝ≥0) < 1) I
    have hpre_proj :
        (fun ω ↦ I.restrict (projectiveBridge 1 gluedWienerProcess · ω)) ⁻¹' U_set = E_proj n := by
      ext ω
      simp only [mem_preimage, U_set, E_proj, mem_ofPred_eq]
      dsimp only [Finset.restrict]
      exact ⟨fun ⟨⟨s, hs⟩, hpos⟩ ↦ by
          rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
          exact ⟨t, ht, hpos⟩,
        fun ⟨t, ht, hpos⟩ ↦ ⟨⟨unitInterval.toNNReal t, Finset.mem_image_of_mem _ ht⟩, hpos⟩⟩
    have hpre_br :
        (fun ω ↦ I.restrict (brownianBridge 1 gluedWienerProcess · ω)) ⁻¹' U_set = E_br n := by
      ext ω
      simp only [mem_preimage, U_set, E_br, mem_ofPred_eq]
      dsimp only [Finset.restrict]
      exact ⟨fun ⟨⟨s, hs⟩, hpos⟩ ↦ by
          rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
          exact ⟨t, ht, hpos⟩,
        fun ⟨t, ht, hpos⟩ ↦ ⟨⟨unitInterval.toNNReal t, Finset.mem_image_of_mem _ ht⟩, hpos⟩⟩
    rw [← hpre_proj, ← hpre_br]
    exact (hid.measure_mem_eq hU_meas).symm
  have hE_bridge_mono : Monotone E_bridge := fun m n hmn γ ⟨t, ht, hpos⟩ ↦
    ⟨t, dyadicGrid_mono hmn ht, hpos⟩
  have hE_proj_mono : Monotone E_proj := fun m n hmn ω ⟨t, ht, hpos⟩ ↦
    ⟨t, dyadicGrid_mono hmn ht, hpos⟩
  have hunion_eq :
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) (⋃ n, E_bridge n) =
        stdWienerInfinitePi (⋃ n, E_proj n) := by
    rw [hE_bridge_mono.measure_iUnion, hE_proj_mono.measure_iUnion]
    exact iSup_congr hmeas_eq
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  have hhit : stdWienerInfinitePi {ω | levelPassageTime gluedWienerProcess 1 ω < ⊤} = 1 := by
    simpa [driftedBrownian_zero_one] using
      hfilt.prob_levelPassageTime_driftedBrownian_lt_top continuous_gluedWienerProcess
        gluedWienerProcess_zero (le_rfl : (0 : ℝ) ≤ 0) one_pos
  have hsub_hit : {ω | levelPassageTime gluedWienerProcess 1 ω < ⊤} ⊆ ⋃ n, E_proj n := by
    intro ω hω
    let u : ℝ≥0 := (levelPassageTime gluedWienerProcess 1 ω).untopD 0
    have hu_eq : gluedWienerProcess u ω = 1 :=
      (levelPassageTime_spec_of_lt_top (continuous_gluedWienerProcess ω)
        (by simp [gluedWienerProcess_zero]) hω).1
    have hu_pos : 0 < (u : ℝ) := by
      by_contra hle
      have hu0 : u = 0 := le_antisymm (NNReal.coe_le_coe.mp (not_lt.mp hle)) bot_le
      rw [hu0, gluedWienerProcess_zero] at hu_eq
      norm_num at hu_eq
    let t₀ : unitInterval :=
      ⟨(u : ℝ) / (1 + (u : ℝ)), div_nonneg hu_pos.le (by positivity),
        div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have ht₀_lt_real : (t₀ : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have ht₀_lt : (⟨t₀.val, t₀.property.1⟩ : ℝ≥0) < 1 := NNReal.coe_lt_coe.mp ht₀_lt_real
    have ht₀_lt_I : t₀ < 1 := Subtype.coe_lt_coe.mp ht₀_lt_real
    have harg_t₀ : (1 : ℝ) * (t₀ : ℝ) / ((1 : ℝ) - (t₀ : ℝ)) = (u : ℝ) := by
      have hsub : (1 : ℝ) - (t₀ : ℝ) = 1 / (1 + (u : ℝ)) := by
        dsimp only [t₀]; field_simp; ring
      rw [hsub]; dsimp only [t₀]; field_simp
    let g : unitInterval → ℝ := fun s ↦
      (1 - (s : ℝ)) * gluedWienerProcess (Real.toNNReal ((s : ℝ) / (1 - (s : ℝ)))) ω
    have h_proj_g (s : unitInterval) (hs : (⟨s.val, s.property.1⟩ : ℝ≥0) < 1) :
        projectiveBridge 1 gluedWienerProcess ⟨s.val, s.property.1⟩ ω = g s := by
      let s_nn : ℝ≥0 := ⟨s.val, s.property.1⟩
      have hs' : s_nn < 1 := hs
      rw [projectiveBridge_of_lt hs']
      have harg_nn : (⟨(1 : ℝ) * (s_nn : ℝ) / ((1 : ℝ) - (s_nn : ℝ)),
          div_nonneg (mul_nonneg zero_le_one s_nn.val_nonneg)
            (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs'.le))⟩ : ℝ≥0) =
          Real.toNNReal ((s : ℝ) / (1 - (s : ℝ))) := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (div_nonneg s.property.1 (sub_nonneg.mpr s.property.2))]
        exact (by ring : (1 : ℝ) * (s : ℝ) / (1 - (s : ℝ)) = (s : ℝ) / (1 - (s : ℝ)))
      dsimp only [g]
      simp only [NNReal.coe_one, div_one]
      congr 2
    have hg_at : ContinuousAt g t₀ := by
      refine ContinuousAt.mul (continuous_const.sub continuous_subtypeVal).continuousAt ?_
      refine (continuous_gluedWienerProcess ω).continuousAt.comp
        (continuous_real_toNNReal.continuousAt.comp ?_)
      exact continuous_subtypeVal.continuousAt.div
        (continuous_const.sub continuous_subtypeVal).continuousAt
        (sub_ne_zero.mpr (ne_of_gt ht₀_lt_real))
    have hgt₀_pos : 0 < g t₀ := by
      have hnn : Real.toNNReal ((t₀ : ℝ) / (1 - (t₀ : ℝ))) = u := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (div_nonneg t₀.property.1 (sub_nonneg.mpr t₀.property.2))]
        simpa only [one_mul] using harg_t₀
      dsimp only [g]
      rw [hnn, hu_eq, mul_one, sub_pos]
      exact ht₀_lt_real
    have hnhds : Set.Iio (1 : unitInterval) ∩ {s | 0 < g s} ∈ 𝓝 t₀ :=
      Filter.inter_mem (isOpen_Iio.mem_nhds ht₀_lt_I)
        (hg_at.eventually (isOpen_Ioi.mem_nhds hgt₀_pos))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨n, k, hk_le, hdist⟩ := exists_dyadicPt_mem_ball hε
    have hmem_grid : dyadicPt n k ∈ dyadicGrid n :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩
    obtain ⟨hs_lt, hs_pos⟩ := hball (Metric.mem_ball.mpr hdist)
    have hs_lt' : (⟨(dyadicPt n k).val, (dyadicPt n k).property.1⟩ : ℝ≥0) < 1 :=
      NNReal.coe_lt_coe.mp (Subtype.coe_lt_coe.mpr hs_lt)
    exact mem_iUnion.mpr ⟨n, dyadicPt n k, hmem_grid, (h_proj_g (dyadicPt n k) hs_lt') ▸ hs_pos⟩
  have hunion_proj : stdWienerInfinitePi (⋃ n, E_proj n) = 1 :=
    le_antisymm prob_le_one (hhit ▸ measure_mono hsub_hit)
  have hunion_bridge :
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) (⋃ n, E_bridge n) = 1 :=
    hunion_eq.trans hunion_proj
  have hcompl :
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) (⋃ n, E_bridge n)ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.iUnion hE_bridge_meas) (measure_ne_top _ _), hunion_bridge,
      measure_univ, tsub_self]
  rw [ae_iff]
  refine measure_mono_null (fun γ hγ ↦ ?_) hcompl
  rw [mem_compl_iff, mem_iUnion]
  rintro ⟨n, t, -, hpos⟩
  exact hγ (hpos.trans_le (ContinuousMap.supVal_def γ ▸ γ.apply_le_supVal t))

private lemma exists_bridge_orthog_decomp {a b c d : unitInterval}
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hbc : (b : ℝ) < (c : ℝ))
    (hcd : (c : ℝ) < (d : ℝ)) :
    ∃ (R : C(unitInterval, ℝ) → C(unitInterval, ℝ)) (U : C(unitInterval, ℝ) → ℝ) (v : ℝ≥0),
      v ≠ 0 ∧ Measurable R ∧ Measurable U ∧ IndepFun R U stdBrownianBridgeMeasure ∧
      HasLaw U (gaussianReal 0 v) stdBrownianBridgeMeasure ∧
      (∀ γ, ∀ t ∈ Set.Icc a b, γ t = R γ t + U γ) ∧
      (∀ γ, ∀ t ∈ Set.Icc c d, γ t = R γ t) := by
  let P : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  have ha_ne : (a : ℝ) ≠ 0 := ha.ne'
  have hcb_pos : 0 < (c : ℝ) - (b : ℝ) := sub_pos.mpr hbc
  have hcb_ne : (c : ℝ) - (b : ℝ) ≠ 0 := hcb_pos.ne'
  let σ2 : ℝ := 1 / (a : ℝ) + 1 / ((c : ℝ) - (b : ℝ))
  have hσ2_pos : 0 < σ2 := add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hcb_pos)
  have hσ2_ne : σ2 ≠ 0 := hσ2_pos.ne'
  let ψ : C(unitInterval, ℝ) :=
    ⟨fun t ↦ min (t : ℝ) (a : ℝ) / (a : ℝ) +
        (min (t : ℝ) (b : ℝ) - min (t : ℝ) (c : ℝ)) / ((c : ℝ) - (b : ℝ)),
      ((continuous_subtypeVal.min continuous_const).div_const _).add
        (((continuous_subtypeVal.min continuous_const).sub
          (continuous_subtypeVal.min continuous_const)).div_const _)⟩
  have hψ_ab : ∀ t ∈ Set.Icc a b, ψ t = 1 := fun t ht ↦ by
    have hat : (a : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mpr ht.1
    have htb : (t : ℝ) ≤ (b : ℝ) := Subtype.coe_le_coe.mpr ht.2
    have htc : (t : ℝ) ≤ (c : ℝ) := htb.trans hbc.le
    simp only [ψ, ContinuousMap.coe_mk, min_eq_right hat, min_eq_left htb, min_eq_left htc,
      div_self ha_ne, sub_self, zero_div, add_zero]
  have hψ_cd : ∀ t ∈ Set.Icc c d, ψ t = 0 := fun t ht ↦ by
    have hct : (c : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mpr ht.1
    have hat : (a : ℝ) ≤ (t : ℝ) := hab.le.trans (hbc.le.trans hct)
    have hbt : (b : ℝ) ≤ (t : ℝ) := hbc.le.trans hct
    simp only [ψ, ContinuousMap.coe_mk, min_eq_right hat, min_eq_right hbt, min_eq_right hct,
      div_self ha_ne]
    field_simp [hcb_ne]; ring
  let ξ1 : C(unitInterval, ℝ) → ℝ := fun γ ↦ (1 / (a : ℝ)) * γ a
  let ξ2 : C(unitInterval, ℝ) → ℝ := fun γ ↦ (1 / ((c : ℝ) - (b : ℝ))) * (γ b - γ c)
  let ξ : C(unitInterval, ℝ) → ℝ := ξ1 + ξ2
  let U : C(unitInterval, ℝ) → ℝ := fun γ ↦ ξ γ / σ2
  let R : C(unitInterval, ℝ) → C(unitInterval, ℝ) := fun γ ↦ γ - U γ • ψ
  have hU_cont : Continuous U := by
    have hξ : Continuous ξ :=
      ((continuous_eval_const a).const_mul _).add
        (((continuous_eval_const b).sub (continuous_eval_const c)).const_mul _)
    exact hξ.div_const σ2
  have hR_cont : Continuous R := continuous_id.sub (hU_cont.smul continuous_const)
  have hL2 (u : unitInterval) : MemLp (fun γ : C(unitInterval, ℝ) ↦ γ u) 2 P :=
    (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval u).memLp_two
  have hξ1_L2 : MemLp ξ1 2 P := (hL2 a).const_mul _
  have hξ2_L2 : MemLp ξ2 2 P := ((hL2 b).sub (hL2 c)).const_mul _
  have hξ_L2 : MemLp ξ 2 P := hξ1_L2.add hξ2_L2
  have hcov_t_ξ (t : unitInterval) : cov[fun γ ↦ γ t, ξ; P] = ψ t := by
    rw [show ξ = ξ1 + ξ2 from rfl, covariance_add_right (hL2 t) hξ1_L2 hξ2_L2]
    change cov[fun γ ↦ γ t, fun γ ↦ (1 / (a : ℝ)) * γ a; P] +
      cov[fun γ ↦ γ t, fun γ ↦ (1 / ((c : ℝ) - (b : ℝ))) * (γ b - γ c); P] = ψ t
    rw [covariance_const_mul_right, covariance_const_mul_right,
      covariance_fun_sub_right (hL2 t) (hL2 b) (hL2 c),
      covariance_eval_stdBrownianBridgeMeasure, covariance_eval_stdBrownianBridgeMeasure,
      covariance_eval_stdBrownianBridgeMeasure]
    simp only [ψ, ContinuousMap.coe_mk]
    field_simp [ha_ne, hcb_ne]; ring
  have hvar_ξ : Var[ξ; P] = σ2 := by
    rw [← covariance_self hξ_L2.aemeasurable]
    conv_lhs => rw [show ξ = ξ1 + ξ2 from rfl]
    rw [covariance_add_left hξ1_L2 hξ2_L2 hξ_L2]
    change cov[fun γ ↦ (1 / (a : ℝ)) * γ a, ξ; P] +
      cov[fun γ ↦ (1 / ((c : ℝ) - (b : ℝ))) * (γ b - γ c), ξ; P] = σ2
    rw [covariance_const_mul_left, covariance_const_mul_left,
      covariance_fun_sub_left (hL2 b) (hL2 c) hξ_L2, hcov_t_ξ a, hcov_t_ξ b, hcov_t_ξ c,
      hψ_ab a ⟨le_rfl, hab.le⟩, hψ_ab b ⟨hab.le, le_rfl⟩, hψ_cd c ⟨le_rfl, hcd.le⟩]
    simp [σ2]
  have hU_L2 : MemLp U 2 P := by
    simpa only [U, div_eq_inv_mul] using hξ_L2.const_mul σ2⁻¹
  have hcov_t_U (t : unitInterval) : cov[fun γ ↦ γ t, U; P] = ψ t / σ2 := by
    rw [show U = fun γ ↦ σ2⁻¹ * ξ γ from funext fun γ ↦ by simp [U, div_eq_inv_mul],
      covariance_const_mul_right, hcov_t_ξ t, div_eq_inv_mul]
  have hvar_U : Var[U; P] = σ2⁻¹ := by
    rw [show U = fun γ ↦ σ2⁻¹ * ξ γ from funext fun γ ↦ by simp [U, div_eq_inv_mul],
      variance_const_mul, hvar_ξ]
    field_simp [hσ2_ne]
  have hcov_RU (t : unitInterval) : cov[fun γ ↦ R γ t, U; P] = 0 := by
    rw [show (fun γ ↦ R γ t) = fun γ ↦ γ t - ψ t * U γ from funext fun γ ↦ by simp [R, mul_comm],
      covariance_fun_sub_left (hL2 t) (hU_L2.const_mul _) hU_L2, covariance_const_mul_left,
      covariance_self hU_L2.aemeasurable, hcov_t_U t, hvar_U]
    field_simp [hσ2_ne]; ring
  let X : unitInterval → C(unitInterval, ℝ) → ℝ := fun t γ ↦ R γ t
  let Y : Unit → C(unitInterval, ℝ) → ℝ := fun _ γ ↦ U γ
  have hjoint_gp : IsGaussianProcess (Sum.elim X Y) P := by
    refine isGaussianProcess_eval_stdBrownianBridgeMeasure.of_isGaussianProcess ?_
    rintro (t | ⟨⟩)
    · let K : Finset unitInterval := {t, a, b, c}
      let L : (K → ℝ) →L[ℝ] ℝ :=
        { toFun x := x ⟨t, by simp [K]⟩ - ψ t *
            (((1 / (a : ℝ)) * x ⟨a, by simp [K]⟩ +
              (1 / ((c : ℝ) - (b : ℝ))) * (x ⟨b, by simp [K]⟩ - x ⟨c, by simp [K]⟩)) / σ2)
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      exact ⟨K, L, fun γ ↦ by
        simp only [Sum.elim_inl, X, R, U, ξ, ξ1, ξ2, Pi.add_apply, L, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk, sub_apply, smul_apply,
          smul_eq_mul]
        dsimp only [Finset.restrict]
        ring⟩
    · let K : Finset unitInterval := {a, b, c}
      let L : (K → ℝ) →L[ℝ] ℝ :=
        { toFun x := ((1 / (a : ℝ)) * x ⟨a, by simp [K]⟩ +
            (1 / ((c : ℝ) - (b : ℝ))) * (x ⟨b, by simp [K]⟩ - x ⟨c, by simp [K]⟩)) / σ2
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      exact ⟨K, L, fun γ ↦ by
        simp only [Sum.elim_inr, Y, U, ξ, ξ1, ξ2, Pi.add_apply, L, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk]
        dsimp only [Finset.restrict]⟩
  have hind_proc : IndepFun (fun γ t ↦ R γ t) (fun γ (_ : Unit) ↦ U γ) P :=
    hjoint_gp.indepFun_of_covariance_eq_zero (fun t ↦ (ContinuousMap.measurable_eval t |>.comp
      hR_cont.measurable).aemeasurable) (fun _ ↦ hU_cont.measurable.aemeasurable)
      fun t _ ↦ hcov_RU t
  have hind_RU : IndepFun R U P := by
    have hcomap_L : MeasurableSpace.comap R inferInstance ≤
        MeasurableSpace.comap (fun γ t ↦ R γ t) inferInstance := by
      have hborel : (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
          ⨆ t : unitInterval, (inferInstance : MeasurableSpace ℝ).comap (fun f ↦ f t) :=
        ContinuousMap.borel_eq_iSup_comap_eval
      rw [hborel, MeasurableSpace.comap_iSup, iSup_le_iff]
      intro t
      have heq : (fun f : C(unitInterval, ℝ) ↦ f t) ∘ R =
          (fun g : unitInterval → ℝ ↦ g t) ∘ (fun γ s ↦ R γ s) := rfl
      rw [MeasurableSpace.comap_comp, heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le
    have hcomap_R : MeasurableSpace.comap U inferInstance ≤
        MeasurableSpace.comap (fun γ (_ : Unit) ↦ U γ) inferInstance := by
      have heq : U = (fun g : Unit → ℝ ↦ g ()) ∘ (fun γ (_ : Unit) ↦ U γ) := rfl
      conv_lhs => rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply ()).comap_le
    rw [IndepFun_iff_Indep] at hind_proc ⊢
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_proc hcomap_R) hcomap_L
  let v : ℝ≥0 := ⟨σ2⁻¹, (inv_pos.mpr hσ2_pos).le⟩
  have hv_ne : v ≠ 0 := fun h ↦ (inv_pos.mpr hσ2_pos).ne' (congrArg NNReal.toReal h)
  have hU_gauss : HasGaussianLaw U P := hjoint_gp.hasGaussianLaw_eval (.inr ())
  have hU_mean : P[U] = 0 := by
    have hξ_int : P[ξ] = 0 := by
      change ∫ γ, ξ1 γ + ξ2 γ ∂P = 0
      rw [integral_add (hξ1_L2.integrable one_le_two) (hξ2_L2.integrable one_le_two)]
      change (∫ γ, (1 / (a : ℝ)) * γ a ∂P) +
        (∫ γ, (1 / ((c : ℝ) - (b : ℝ))) * (γ b - γ c) ∂P) = 0
      rw [integral_const_mul, integral_const_mul,
        integral_sub ((hL2 b).integrable one_le_two) ((hL2 c).integrable one_le_two),
        integral_eval_stdBrownianBridgeMeasure a, integral_eval_stdBrownianBridgeMeasure b,
        integral_eval_stdBrownianBridgeMeasure c]
      ring
    simp only [U, integral_div, hξ_int, zero_div]
  have hU_law : HasLaw U (gaussianReal 0 v) P := by
    refine ⟨hU_cont.measurable.aemeasurable, ?_⟩
    rw [hU_gauss.map_eq_gaussianReal, hU_mean, hvar_U]
    congr 1; exact NNReal.coe_injective (Real.coe_toNNReal _ (inv_pos.mpr hσ2_pos).le)
  refine ⟨R, U, v, hv_ne, hR_cont.measurable, hU_cont.measurable, hind_RU, hU_law, ?_, ?_⟩
  · intro γ t ht; simp [R, hψ_ab t ht]
  · intro γ t ht; simp [R, hψ_cd t ht]

private lemma continuous_sSup_Icc {u v : unitInterval} (huv : u ≤ v)
    (g : C(unitInterval, ℝ) × ℝ → unitInterval → ℝ)
    (hg : Continuous fun x : (C(unitInterval, ℝ) × ℝ) × unitInterval ↦ g x.1 x.2) :
    Continuous (fun p ↦ sSup (g p '' Set.Icc u v)) := by
  let clamp : unitInterval → unitInterval := fun t ↦ max u (min t v)
  have hclamp : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  let M : C(unitInterval, ℝ) × ℝ → C(unitInterval, ℝ) :=
    fun p ↦ ⟨fun t ↦ g p (clamp t), hg.comp (continuous_const.prodMk hclamp)⟩
  have hM : Continuous M := ContinuousMap.continuous_of_continuous_uncurry M
    (hg.comp (continuous_fst.prodMk (hclamp.comp continuous_snd)))
  refine (ContinuousMap.continuous_supVal.comp hM).congr fun p ↦ ?_
  change (M p).supVal = sSup (g p '' Set.Icc u v)
  rw [ContinuousMap.supVal_def]
  congr 1
  ext y
  simp only [mem_range, M, ContinuousMap.coe_mk, mem_image, mem_Icc]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨clamp t, ⟨le_max_left u _, max_le huv (min_le_right t v)⟩, ht⟩,
    fun ⟨t, ht, hty⟩ ↦ ⟨t, by dsimp only [clamp]; rwa [min_eq_left ht.2, max_eq_right ht.1]⟩⟩

private lemma measure_bridge_eq_sSup_Icc_zero {a b c d : unitInterval}
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hbc : (b : ℝ) < (c : ℝ))
    (hcd : (c : ℝ) < (d : ℝ)) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      {γ : C(unitInterval, ℝ) | sSup ((fun t ↦ |γ t|) '' Set.Icc a b) =
          sSup ((fun t ↦ |γ t|) '' Set.Icc c d)} = 0 ∧
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      {γ : C(unitInterval, ℝ) | sSup (γ '' Set.Icc a b) = sSup (γ '' Set.Icc c d)} = 0 := by
  let P : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  obtain ⟨R, U, v, hv_ne, hR_meas, hU_meas, hind, hU_law, h_ab, h_cd⟩ :=
    exists_bridge_orthog_decomp ha hab hbc hcd
  have hne_ab : (Set.Icc a b).Nonempty := nonempty_Icc.mpr (Subtype.coe_le_coe.mp hab.le)
  have h_prod : P.map (fun γ ↦ (R γ, U γ)) = (P.map R).prod (P.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map hR_meas.aemeasurable hU_meas.aemeasurable).mp hind
  have h_null_U := nullSingletonClass_gaussianReal (μ := 0) hv_ne
  have heval_cont : Continuous fun x : (C(unitInterval, ℝ) × ℝ) × unitInterval ↦ x.1.1 x.2 :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hadd_cont : Continuous fun x : (C(unitInterval, ℝ) × ℝ) × unitInterval ↦
      x.1.1 x.2 + x.1.2 := heval_cont.add (continuous_snd.comp continuous_fst)
  let B_abs : Set (C(unitInterval, ℝ) × ℝ) :=
    {p | sSup ((fun t ↦ |p.1 t + p.2|) '' Set.Icc a b) =
      sSup ((fun t ↦ |p.1 t|) '' Set.Icc c d)}
  let B : Set (C(unitInterval, ℝ) × ℝ) :=
    {p | sSup ((fun t ↦ p.1 t + p.2) '' Set.Icc a b) = sSup (p.1 '' Set.Icc c d)}
  have hB_abs_meas : MeasurableSet B_abs :=
    (isClosed_eq (continuous_sSup_Icc (Subtype.coe_le_coe.mp hab.le) _ hadd_cont.abs)
      (continuous_sSup_Icc (Subtype.coe_le_coe.mp hcd.le) _ heval_cont.abs)).measurableSet
  have hB_meas : MeasurableSet B :=
    (isClosed_eq (continuous_sSup_Icc (Subtype.coe_le_coe.mp hab.le) _ hadd_cont)
      (continuous_sSup_Icc (Subtype.coe_le_coe.mp hcd.le) _ heval_cont)).measurableSet
  constructor
  · have hpre : (fun γ ↦ (R γ, U γ)) ⁻¹' B_abs =
        {γ : C(unitInterval, ℝ) | sSup ((fun t ↦ |γ t|) '' Set.Icc a b) =
            sSup ((fun t ↦ |γ t|) '' Set.Icc c d)} := by
      ext γ
      have h1 : (fun t ↦ |R γ t + U γ|) '' Set.Icc a b = (fun t ↦ |γ t|) '' Set.Icc a b := by
        ext y; simp only [mem_image]; exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h_ab γ t ht ▸ h⟩,
          fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (h_ab γ t ht).symm ▸ h⟩⟩
      have h2 : (fun t ↦ |R γ t|) '' Set.Icc c d = (fun t ↦ |γ t|) '' Set.Icc c d := by
        ext y; simp only [mem_image]; exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h_cd γ t ht ▸ h⟩,
          fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (h_cd γ t ht).symm ▸ h⟩⟩
      simp only [mem_preimage, B_abs, mem_ofPred_eq, h1, h2]
    rw [← hpre, ← Measure.map_apply (hR_meas.prodMk hU_meas) hB_abs_meas, h_prod,
      Measure.prod_apply hB_abs_meas]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hB_abs_meas).aemeasurable).mpr
      (.of_forall fun r ↦ ?_)
    rw [hU_law.map_eq]
    let Apos : ℝ := sSup (r '' Set.Icc a b)
    let Aneg : ℝ := sInf (r '' Set.Icc a b)
    let M : ℝ := sSup ((fun t ↦ |r t|) '' Set.Icc c d)
    have hK : IsCompact (r '' Set.Icc a b) :=
      isCompact_Icc.image_of_continuousOn r.continuous.continuousOn
    have hne_r : (r '' Set.Icc a b).Nonempty := hne_ab.image r
    have hsub : Prod.mk r ⁻¹' B_abs ⊆ {M - Apos, -M - Aneg} := by
      intro u hu
      simp only [mem_preimage, B_abs, mem_ofPred_eq] at hu
      have heq_max : sSup ((fun t ↦ |r t + u|) '' Set.Icc a b) = max (Apos + u) (-Aneg - u) := by
        have hbdd_u : BddAbove ((fun t ↦ |r t + u|) '' Set.Icc a b) :=
          (isCompact_Icc.image_of_continuousOn
            (r.continuous.add continuous_const).abs.continuousOn).bddAbove
        refine le_antisymm (csSup_le (hne_ab.image _) ?_) (max_le ?_ ?_)
        · rintro _ ⟨t, ht, rfl⟩
          change |r t + u| ≤ max (Apos + u) (-Aneg - u)
          rcases le_or_gt 0 (r t + u) with h0 | h0
          · rw [abs_of_nonneg h0]
            exact (by linarith [le_csSup hK.bddAbove ⟨t, ht, rfl⟩] :
              r t + u ≤ Apos + u).trans (le_max_left _ _)
          · rw [abs_of_neg h0, neg_add]
            exact (sub_le_sub_right (neg_le_neg (csInf_le hK.bddBelow ⟨t, ht, rfl⟩)) u).trans
              (le_max_right _ _)
        · obtain ⟨t, ht, hteq⟩ := hK.sSup_mem hne_r
          calc Apos + u = r t + u := by rw [hteq]
            _ ≤ |r t + u| := le_abs_self _
            _ ≤ sSup ((fun t ↦ |r t + u|) '' Set.Icc a b) := le_csSup hbdd_u ⟨t, ht, rfl⟩
        · obtain ⟨t, ht, hteq⟩ := hK.sInf_mem hne_r
          calc -Aneg - u = -(r t + u) := by rw [hteq]; ring
            _ ≤ |r t + u| := neg_le_abs _
            _ ≤ sSup ((fun t ↦ |r t + u|) '' Set.Icc a b) := le_csSup hbdd_u ⟨t, ht, rfl⟩
      rw [heq_max] at hu
      rcases max_eq_iff.mp hu with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (by linarith)
      · exact Or.inr (by simp; linarith)
    rw [Set.insert_eq] at hsub
    refine measure_mono_null hsub (le_antisymm ((measure_union_le _ _).trans ?_) zero_le)
    simp
  · have hpre : (fun γ ↦ (R γ, U γ)) ⁻¹' B =
        {γ : C(unitInterval, ℝ) | sSup (γ '' Set.Icc a b) = sSup (γ '' Set.Icc c d)} := by
      ext γ
      have h1 : (fun t ↦ R γ t + U γ) '' Set.Icc a b = γ '' Set.Icc a b := by
        ext y; simp only [mem_image]; exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h_ab γ t ht ▸ h⟩,
          fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (h_ab γ t ht).symm ▸ h⟩⟩
      have h2 : R γ '' Set.Icc c d = γ '' Set.Icc c d := by
        ext y; simp only [mem_image]; exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h_cd γ t ht ▸ h⟩,
          fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (h_cd γ t ht).symm ▸ h⟩⟩
      simp only [mem_preimage, B, mem_ofPred_eq, h1, h2]
    rw [← hpre, ← Measure.map_apply (hR_meas.prodMk hU_meas) hB_meas, h_prod,
      Measure.prod_apply hB_meas]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hB_meas).aemeasurable).mpr
      (.of_forall fun r ↦ ?_)
    rw [hU_law.map_eq]
    let Apos : ℝ := sSup (r '' Set.Icc a b)
    let M : ℝ := sSup (r '' Set.Icc c d)
    have hK : IsCompact (r '' Set.Icc a b) :=
      isCompact_Icc.image_of_continuousOn r.continuous.continuousOn
    have hsub : Prod.mk r ⁻¹' B ⊆ {M - Apos} := by
      intro u hu
      simp only [mem_preimage, B, mem_ofPred_eq, mem_singleton_iff] at hu ⊢
      have heq_add : sSup ((fun t ↦ r t + u) '' Set.Icc a b) = Apos + u := by
        have hbdd_u : BddAbove ((fun t ↦ r t + u) '' Set.Icc a b) :=
          (isCompact_Icc.image_of_continuousOn
            (r.continuous.add continuous_const).continuousOn).bddAbove
        refine le_antisymm (csSup_le (hne_ab.image _) ?_) ?_
        · rintro _ ⟨t, ht, rfl⟩
          exact by linarith [le_csSup hK.bddAbove ⟨t, ht, rfl⟩]
        · obtain ⟨t, ht, hteq⟩ := hK.sSup_mem (hne_ab.image r)
          calc Apos + u = r t + u := by rw [hteq]
            _ ≤ sSup ((fun t ↦ r t + u) '' Set.Icc a b) := le_csSup hbdd_u ⟨t, ht, rfl⟩
      rw [heq_add] at hu; linarith
    exact measure_mono_null hsub (measure_singleton _)

private abbrev RatQuad : Type :=
  {q : ℚ × ℚ × ℚ × ℚ //
    0 < q.1 ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 < 1}

private def ratQuadPts (q : RatQuad) :
    unitInterval × unitInterval × unitInterval × unitInterval :=
  have h1 : (0 : ℝ) < (q.val.1 : ℝ) := by exact_mod_cast q.property.1
  have h2 : (q.val.1 : ℝ) < (q.val.2.1 : ℝ) := by exact_mod_cast q.property.2.1
  have h3 : (q.val.2.1 : ℝ) < (q.val.2.2.1 : ℝ) := by exact_mod_cast q.property.2.2.1
  have h4 : (q.val.2.2.1 : ℝ) < (q.val.2.2.2 : ℝ) := by exact_mod_cast q.property.2.2.2.1
  have h5 : (q.val.2.2.2 : ℝ) < 1 := by exact_mod_cast q.property.2.2.2.2
  (⟨q.val.1, h1.le, (h2.trans (h3.trans (h4.trans h5))).le⟩,
   ⟨q.val.2.1, (h1.trans h2).le, (h3.trans (h4.trans h5)).le⟩,
   ⟨q.val.2.2.1, (h1.trans (h2.trans h3)).le, (h4.trans h5).le⟩,
   ⟨q.val.2.2.2, (h1.trans (h2.trans (h3.trans h4))).le, h5.le⟩)

private lemma exists_ratQuad_mem_Icc_of_lt {t1 t2 : unitInterval}
    (ht1 : (0 : ℝ) < t1) (hlt : t1 < t2) (ht2 : (t2 : ℝ) < 1) :
    ∃ q : RatQuad, t1 ∈ Set.Icc (ratQuadPts q).1 (ratQuadPts q).2.1 ∧
      t2 ∈ Set.Icc (ratQuadPts q).2.2.1 (ratQuadPts q).2.2.2 := by
  obtain ⟨qa, hqa0, hqat1⟩ := exists_rat_btwn ht1
  obtain ⟨qb, hqt1b, hqbt2⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hlt)
  obtain ⟨qc, hqbc, hqct2⟩ := exists_rat_btwn hqbt2
  obtain ⟨qd, hqt2d, hqd1⟩ := exists_rat_btwn ht2
  let q : RatQuad := ⟨(qa, qb, qc, qd),
    by exact_mod_cast hqa0, by exact_mod_cast (hqat1.trans hqt1b),
    by exact_mod_cast hqbc, by exact_mod_cast (hqct2.trans hqt2d), by exact_mod_cast hqd1⟩
  exact ⟨q, ⟨Subtype.coe_le_coe.mp hqat1.le, Subtype.coe_le_coe.mp hqt1b.le⟩,
    ⟨Subtype.coe_le_coe.mp hqct2.le, Subtype.coe_le_coe.mp hqt2d.le⟩⟩

private lemma ratQuadPts_ineqs (q : RatQuad) :
    let pts := ratQuadPts q
    0 < (pts.1 : ℝ) ∧ (pts.1 : ℝ) < (pts.2.1 : ℝ) ∧ (pts.2.1 : ℝ) < (pts.2.2.1 : ℝ) ∧
      (pts.2.2.1 : ℝ) < (pts.2.2.2 : ℝ) ∧ (pts.2.2.2 : ℝ) < 1 := by
  dsimp only [ratQuadPts]
  exact ⟨by exact_mod_cast q.property.1, by exact_mod_cast q.property.2.1, by exact_mod_cast
      q.property.2.2.1,
    by exact_mod_cast q.property.2.2.2.1, by exact_mod_cast q.property.2.2.2.2⟩

/-- **Almost-sure uniqueness of the absolute maximizer** under `stdBrownianBridgeMeasure`:
for `stdBrownianBridgeMeasure`-almost every `γ`, there is a unique `t : unitInterval` with
`|γ t| = ‖γ‖`. -/
theorem ae_unique_maximizer_abs_stdBrownianBridgeMeasure :
    ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      ∃! t : unitInterval, |γ t| = ‖γ‖ := by
  have hgood : ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      (γ 0 = 0 ∧ γ 1 = 0) ∧ 0 < ‖γ‖ ∧
      ∀ q : RatQuad,
        let pts := ratQuadPts q
        sSup ((fun t ↦ |γ t|) '' Set.Icc pts.1 pts.2.1) ≠
          sSup ((fun t ↦ |γ t|) '' Set.Icc pts.2.2.1 pts.2.2.2) := by
    refine ae_eval_endpoints_stdBrownianBridgeMeasure.and
      (ae_norm_pos_stdBrownianBridgeMeasure.and (ae_all_iff.mpr fun q ↦ ?_))
    rw [ae_iff]
    have hq := ratQuadPts_ineqs q
    simpa [not_not] using (measure_bridge_eq_sSup_Icc_zero hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1).1
  filter_upwards [hgood] with γ ⟨⟨h0, h1⟩, hnorm, hdisj⟩
  refine ⟨continuousArgmaxAbs γ, continuousArgmaxAbs_spec γ, fun t ht ↦ ?_⟩
  by_contra hne
  have hpair : ∃ t1 t2 : unitInterval, t1 < t2 ∧ |γ t1| = ‖γ‖ ∧ |γ t2| = ‖γ‖ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨t, continuousArgmaxAbs γ, hlt, ht, continuousArgmaxAbs_spec γ⟩
    · exact ⟨continuousArgmaxAbs γ, t, hgt, continuousArgmaxAbs_spec γ, ht⟩
  obtain ⟨t1, t2, hlt, ht1, ht2⟩ := hpair
  have ht1_pos : (0 : ℝ) < t1 := lt_of_le_of_ne t1.property.1 fun heq ↦ by
    have ht1z : t1 = 0 := Subtype.ext heq.symm
    rw [ht1z, h0, abs_zero] at ht1; linarith
  have ht2_lt1 : (t2 : ℝ) < 1 := lt_of_le_of_ne t2.property.2 fun heq ↦ by
    have ht2o : t2 = 1 := Subtype.ext heq
    rw [ht2o, h1, abs_zero] at ht2; linarith
  obtain ⟨q, hm1, hm2⟩ := exists_ratQuad_mem_Icc_of_lt ht1_pos hlt ht2_lt1
  have hsup_eq {u v w : unitInterval} (hw : w ∈ Set.Icc u v) (hweq : |γ w| = ‖γ‖) :
      sSup ((fun s ↦ |γ s|) '' Set.Icc u v) = ‖γ‖ := by
    have hbdd : BddAbove ((fun s ↦ |γ s|) '' Set.Icc u v) :=
      (isCompact_Icc.image_of_continuousOn γ.continuous.abs.continuousOn).bddAbove
    refine le_antisymm (csSup_le ⟨|γ w|, w, hw, rfl⟩ ?_) (hweq ▸ le_csSup hbdd ⟨w, hw, rfl⟩)
    rintro _ ⟨s, _, rfl⟩; exact γ.norm_coe_le_norm s
  exact hdisj q ((hsup_eq hm1 ht1).trans (hsup_eq hm2 ht2).symm)

/-- **Almost-sure uniqueness of the global maximizer** under `stdBrownianBridgeMeasure`:
for `stdBrownianBridgeMeasure`-almost every `γ`, there is a unique `t : unitInterval` with
`γ t = sSup (Set.range γ)`. -/
theorem ae_unique_maximizer_stdBrownianBridgeMeasure :
    ∀ᵐ γ : C(unitInterval, ℝ) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      ∃! t : unitInterval, γ t = sSup (Set.range γ) := by
  have hgood : ∀ᵐ γ : C(unitInterval, ℝ) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      (γ 0 = 0 ∧ γ 1 = 0) ∧ 0 < sSup (Set.range γ) ∧
      ∀ q : RatQuad,
        let pts := ratQuadPts q
        sSup (γ '' Set.Icc pts.1 pts.2.1) ≠ sSup (γ '' Set.Icc pts.2.2.1 pts.2.2.2) := by
    refine ae_eval_endpoints_stdBrownianBridgeMeasure.and
      (ae_sup_pos_stdBrownianBridgeMeasure.and (ae_all_iff.mpr fun q ↦ ?_))
    rw [ae_iff]
    have hq := ratQuadPts_ineqs q
    simpa [not_not] using (measure_bridge_eq_sSup_Icc_zero hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1).2
  filter_upwards [hgood] with γ ⟨⟨h0, h1⟩, hsup_pos, hdisj⟩
  refine ⟨continuousArgmax γ, continuousArgmax_spec γ, fun t ht ↦ ?_⟩
  by_contra hne
  have hpair : ∃ t1 t2 : unitInterval,
      t1 < t2 ∧ γ t1 = sSup (Set.range γ) ∧ γ t2 = sSup (Set.range γ) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨t, continuousArgmax γ, hlt, ht, continuousArgmax_spec γ⟩
    · exact ⟨continuousArgmax γ, t, hgt, continuousArgmax_spec γ, ht⟩
  obtain ⟨t1, t2, hlt, ht1, ht2⟩ := hpair
  have ht1_pos : (0 : ℝ) < t1 := lt_of_le_of_ne t1.property.1 fun heq ↦ by
    have ht1z : t1 = 0 := Subtype.ext heq.symm
    rw [ht1z, h0] at ht1; linarith
  have ht2_lt1 : (t2 : ℝ) < 1 := lt_of_le_of_ne t2.property.2 fun heq ↦ by
    have ht2o : t2 = 1 := Subtype.ext heq
    rw [ht2o, h1] at ht2; linarith
  obtain ⟨q, hm1, hm2⟩ := exists_ratQuad_mem_Icc_of_lt ht1_pos hlt ht2_lt1
  have hsup_eq {u v w : unitInterval} (hw : w ∈ Set.Icc u v)
      (hweq : γ w = sSup (Set.range γ)) :
      sSup (γ '' Set.Icc u v) = sSup (Set.range γ) := by
    have hbdd : BddAbove (γ '' Set.Icc u v) :=
      (isCompact_Icc.image_of_continuousOn γ.continuous.continuousOn).bddAbove
    refine le_antisymm (csSup_le ⟨γ w, w, hw, rfl⟩ ?_) (hweq ▸ le_csSup hbdd ⟨w, hw, rfl⟩)
    rintro _ ⟨s, _, rfl⟩; exact ContinuousMap.supVal_def γ ▸ γ.apply_le_supVal s
  exact hdisj q ((hsup_eq hm1 ht1).trans (hsup_eq hm2 ht2).symm)

end UniqueMaximizer

/-! ### 3. Non-Independence of `continuousArgmaxAbs` and Uniform Norm `‖·‖` -/

section NonIndependence

private lemma measureReal_argmaxAbs_lt_delta_pos :
    0 < (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real
      {γ | (continuousArgmaxAbs γ : ℝ) < 1 / 100} := by
  let δ : ℝ≥0 := 1 / 100
  let δ2 : ℝ≥0 := 1 / 200
  let δ2_I : unitInterval := ⟨1 / 200, by norm_num⟩
  let W := gluedWienerProcess
  let P0 := stdWienerInfinitePi
  let Wsh : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun s ω ↦ W (δ + s) ω - W δ ω
  let E1 : Set (ℕ → C(unitInterval, ℝ)) := {ω | W δ2 ω ∈ Set.Icc (24 / 10) (26 / 10)}
  let E2 : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | W δ ω - W δ2 ω ∈ Set.Icc (-(26 / 10)) (-(24 / 10))}
  let E3 : Set (ℕ → C(unitInterval, ℝ)) := {ω | ∀ s : ℝ≥0, s ≤ 1 - δ → |Wsh s ω| ≤ 19 / 100}
  let E3_rat : Set (ℕ → C(unitInterval, ℝ)) :=
    ⋂ s : ratGridIcc 0 (1 - δ), {ω | |Wsh s.val ω| ≤ 19 / 100}
  have hδ2_le : δ2 ≤ δ := by rw [← NNReal.coe_le_coe]; norm_num [δ, δ2]
  have hWsh_bro : IsBrownianReal Wsh P0 := isBrownianReal_gluedWienerProcess.shift δ
  have hE3_ae : E3 =ᵐ[P0] E3_rat := hWsh_bro.ae_eq_rat_stay_Icc (1 - δ) (19 / 100)
  have hE12_indep : IndepFun (fun ω ↦ W δ ω - W δ2 ω) (W δ2) P0 := by
    have hind := isPreBrownianReal_gluedWienerProcess.indepFun_shift δ2
    have hcomp := hind.comp (measurable_pi_apply δ2)
      (measurable_pi_apply (⟨δ2, le_rfl⟩ : Set.Iic δ2))
    have hadd : δ2 + δ2 = δ := by norm_num [δ, δ2]
    simpa [Function.comp_def, W, hadd] using hcomp
  have hE12_mul : P0.real (E1 ∩ E2) = P0.real E1 * P0.real E2 := by
    have heq : E1 ∩ E2 = (fun ω ↦ W δ ω - W δ2 ω) ⁻¹' Set.Icc (-(26 / 10)) (-(24 / 10)) ∩
        W δ2 ⁻¹' Set.Icc (24 / 10) (26 / 10) := by ext ω; simp [E1, E2, and_comm]
    rw [heq, measureReal_def, hE12_indep.measure_inter_preimage_eq_mul _ _ measurableSet_Icc
      measurableSet_Icc, ENNReal.toReal_mul, mul_comm]; rfl
  have hE123_mul : P0.real ((E1 ∩ E2) ∩ E3) = P0.real (E1 ∩ E2) * P0.real E3 := by
    have : Countable (ratGridIcc 0 (1 - δ)) := (countable_ratGridIcc 0 (1 - δ)).to_subtype
    have hind := isPreBrownianReal_gluedWienerProcess.indepFun_shift δ
    let S_sh : Set (ℝ≥0 → ℝ) := ⋂ s : ratGridIcc 0 (1 - δ), {f | |f s.val| ≤ 19 / 100}
    let S_past : Set (Set.Iic δ → ℝ) :=
      (fun g ↦ g ⟨δ2, hδ2_le⟩) ⁻¹' Set.Icc (24 / 10) (26 / 10) ∩
        (fun g ↦ g ⟨δ, le_rfl⟩ - g ⟨δ2, hδ2_le⟩) ⁻¹' Set.Icc (-(26 / 10)) (-(24 / 10))
    have hS_sh_meas : MeasurableSet S_sh := MeasurableSet.iInter fun s ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply s.val)) measurable_const
    have hS_past_meas : MeasurableSet S_past := by
      have hm1 : Measurable fun g : Set.Iic δ → ℝ ↦ g ⟨δ2, hδ2_le⟩ := measurable_pi_apply _
      have hm2 : Measurable fun g : Set.Iic δ → ℝ ↦ g ⟨δ, le_rfl⟩ - g ⟨δ2, hδ2_le⟩ :=
        (measurable_pi_apply _).sub (measurable_pi_apply _)
      exact (hm1 measurableSet_Icc).inter (hm2 measurableSet_Icc)
    have hm_rat : P0.real ((E1 ∩ E2) ∩ E3_rat) = P0.real (E1 ∩ E2) * P0.real E3_rat := by
      have heq1 : E3_rat = (fun ω s ↦ W (δ + s) ω - W δ ω) ⁻¹' S_sh := by
        ext ω; simp [E3_rat, S_sh, Wsh]
      have heq2 : E1 ∩ E2 = (fun ω (t : Set.Iic δ) ↦ W t ω) ⁻¹' S_past := by
        ext ω; simp [E1, E2, S_past]
      rw [inter_comm, heq1, heq2, measureReal_def,
        hind.measure_inter_preimage_eq_mul _ _ hS_sh_meas hS_past_meas, ENNReal.toReal_mul,
        mul_comm]; rfl
    rw [measureReal_congr (ae_eq_set_inter .rfl hE3_ae),
      measureReal_congr hE3_ae, hm_rat]
  have hE1_pos : 0 < P0.real E1 := by
    have hlaw : HasLaw (W δ2) (gaussianReal 0 δ2) P0 :=
      isPreBrownianReal_gluedWienerProcess.hasLaw_eval δ2
    have hv1 : δ2 ≠ 0 := by rw [← NNReal.coe_ne_zero]; norm_num [δ2]
    have hsub1 : Real.toEReal ⁻¹' Set.Ioo ((24 / 10 : ℝ) : EReal) ((26 / 10 : ℝ) : EReal) ⊆
        Set.Icc (24 / 10 : ℝ) (26 / 10) :=
      fun _ hx ↦ ⟨(EReal.coe_lt_coe_iff.mp hx.1).le, (EReal.coe_lt_coe_iff.mp hx.2).le⟩
    rw [measureReal_def, show E1 = W δ2 ⁻¹' Set.Icc (24 / 10) (26 / 10) from rfl,
      ← Measure.map_apply (measurable_gluedWienerProcess δ2) measurableSet_Icc, hlaw.map_eq,
      ← measureReal_def]
    exact TauCeti.Probability.measureReal_gaussianReal_pos 0 hv1
      (EReal.coe_lt_coe_iff.mpr (by norm_num : (24 / 10 : ℝ) < 26 / 10)) hsub1
  have hE2_pos : 0 < P0.real E2 := by
    have hlaw : HasLaw (W δ - W δ2) (gaussianReal 0 (δ - δ2)) P0 :=
      hasLaw_sub_gluedWienerProcess hδ2_le
    have hv2 : δ - δ2 ≠ 0 := by
      rw [← NNReal.coe_ne_zero, NNReal.coe_sub hδ2_le]; norm_num [δ, δ2]
    have hsub2 : Real.toEReal ⁻¹' Set.Ioo ((-(26 / 10) : ℝ) : EReal) ((-(24 / 10) : ℝ) : EReal) ⊆
        Set.Icc (-(26 / 10) : ℝ) (-(24 / 10)) :=
      fun _ hx ↦ ⟨(EReal.coe_lt_coe_iff.mp hx.1).le, (EReal.coe_lt_coe_iff.mp hx.2).le⟩
    rw [measureReal_def, show E2 = (W δ - W δ2) ⁻¹' Set.Icc (-(26 / 10)) (-(24 / 10)) from rfl,
      ← Measure.map_apply ((measurable_gluedWienerProcess δ).sub
        (measurable_gluedWienerProcess δ2)) measurableSet_Icc, hlaw.map_eq, ← measureReal_def]
    exact TauCeti.Probability.measureReal_gaussianReal_pos 0 hv2
      (EReal.coe_lt_coe_iff.mpr (by norm_num : -(26 / 10 : ℝ) < -(24 / 10))) hsub2
  have hE3_pos : 0 < P0.real E3 :=
    hWsh_bro.probReal_stay_Icc_pos (by norm_num : (0 : ℝ) < 19 / 100) (1 - δ)
  have hpos_inter : 0 < P0.real ((E1 ∩ E2) ∩ E3) := by
    rw [hE123_mul, hE12_mul]; exact mul_pos (mul_pos hE1_pos hE2_pos) hE3_pos
  have hδ_le1 : δ ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num [δ]
  have hsub : (E1 ∩ E2) ∩ E3 ⊆
      gluedBridgeMap ⁻¹' {γ | (continuousArgmaxAbs γ : ℝ) < 1 / 100} := by
    rintro ω ⟨⟨h1, h2⟩, h3⟩
    rw [mem_preimage, mem_ofPred_eq]
    let γ := gluedBridgeMap ω
    have hWδ_abs : |W δ ω| ≤ 2 / 10 := by
      rw [abs_le]; exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    have hW1_sub : |W 1 ω - W δ ω| ≤ 19 / 100 := by
      simpa only [Wsh, add_tsub_cancel_of_le hδ_le1] using h3 (1 - δ) le_rfl
    have hW1_abs : |W 1 ω| ≤ 39 / 100 := by
      calc |W 1 ω| = |(W 1 ω - W δ ω) + W δ ω| := by ring_nf
        _ ≤ |W 1 ω - W δ ω| + |W δ ω| := abs_add_le _ _
        _ ≤ 19 / 100 + 2 / 10 := add_le_add hW1_sub hWδ_abs
        _ = 39 / 100 := by norm_num
    have hγ_half : (23 / 10 : ℝ) < |γ δ2_I| := by
      have hpt : γ δ2_I = W δ2 ω - (1 / 200 : ℝ) * W 1 ω := by
        have hle : (⟨δ2_I.val, δ2_I.property.1⟩ : ℝ≥0) ≤ 1 :=
          NNReal.coe_le_coe.mp (by change (δ2_I : ℝ) ≤ 1; norm_num [δ2_I])
        have hcoe : (⟨δ2_I.val, δ2_I.property.1⟩ : ℝ≥0) = δ2 := by ext; norm_num [δ2_I, δ2]
        rw [gluedBridgeMap_apply, brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) hle, hcoe]
        simp [W, δ2]
      have hW1_bound : (1 / 200 : ℝ) * W 1 ω ≤ (1 / 200 : ℝ) * (39 / 100) :=
        mul_le_mul_of_nonneg_left (abs_le.mp hW1_abs).2 (by norm_num)
      exact (show (23 / 10 : ℝ) < γ δ2_I by linarith [h1.1, hW1_bound]).trans_le (le_abs_self _)
    have hnorm_gt : (23 / 10 : ℝ) < ‖γ‖ := hγ_half.trans_le (γ.norm_coe_le_norm δ2_I)
    have h_tail : ∀ t : unitInterval, 1 / 100 ≤ (t : ℝ) → |γ t| < ‖γ‖ := by
      intro t ht
      let t_nn : ℝ≥0 := ⟨t.val, t.property.1⟩
      have ht_ge : δ ≤ t_nn :=
        NNReal.coe_le_coe.mp (by change (1 / 100 : ℝ) ≤ (t : ℝ); exact ht)
      have ht_le1 : t_nn ≤ 1 := NNReal.coe_le_coe.mp (show t.val ≤ 1 from t.property.2)
      have hWs : |W t_nn ω - W δ ω| ≤ 19 / 100 := by
        simpa only [Wsh, add_tsub_cancel_of_le ht_ge] using
          h3 (t_nn - δ) (tsub_le_tsub_right ht_le1 δ)
      have hWt_abs : |W t_nn ω| ≤ 39 / 100 := by
        calc |W t_nn ω| = |(W t_nn ω - W δ ω) + W δ ω| := by ring_nf
          _ ≤ |W t_nn ω - W δ ω| + |W δ ω| := abs_add_le _ _
          _ ≤ 19 / 100 + 2 / 10 := add_le_add hWs hWδ_abs
          _ = 39 / 100 := by norm_num
      have hpt : γ t = W t_nn ω - (t : ℝ) * W 1 ω := by
        rw [gluedBridgeMap_apply, brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) ht_le1]
        simp only [W, t_nn, NNReal.coe_one, div_one]; rfl
      have hγt_abs : |γ t| ≤ 78 / 100 := by
        rw [hpt]
        calc |W t_nn ω - (t : ℝ) * W 1 ω|
            ≤ |W t_nn ω| + |(t : ℝ) * W 1 ω| := abs_sub _ _
          _ = |W t_nn ω| + (t : ℝ) * |W 1 ω| := by rw [abs_mul, abs_of_nonneg t.property.1]
          _ ≤ 39 / 100 + 1 * (39 / 100) :=
              add_le_add hWt_abs (mul_le_mul t.property.2 hW1_abs (abs_nonneg _) zero_le_one)
          _ = 78 / 100 := by norm_num
      linarith
    by_contra hle
    exact (h_tail (continuousArgmaxAbs γ) (not_lt.mp hle)).ne (continuousArgmaxAbs_spec γ)
  have hev_meas : MeasurableSet {γ : C(unitInterval, ℝ) | (continuousArgmaxAbs γ : ℝ) < 1 / 100} :=
    measurableSet_lt (continuous_subtypeVal.measurable.comp measurable_continuousArgmaxAbs)
      measurable_const
  refine hpos_inter.trans_le ?_
  have hle : P0.real ((E1 ∩ E2) ∩ E3) ≤
      P0.real (gluedBridgeMap ⁻¹' {γ | (continuousArgmaxAbs γ : ℝ) < 1 / 100}) :=
    measureReal_mono hsub
  refine hle.trans_eq ?_
  dsimp only [P0]
  rw [measureReal_def, ← Measure.map_apply measurable_gluedBridgeMap hev_meas, map_gluedBridgeMap,
    ← measureReal_def]

private lemma measureReal_argmaxAbs_lt_delta_and_lt_norm_le {C : ℝ} (hC : 0 < C) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real
      {γ | (continuousArgmaxAbs γ : ℝ) < 1 / 100 ∧ C < ‖γ‖} ≤
      6 * Real.exp (-3.125 * C ^ 2) := by
  let δ : ℝ≥0 := 1 / 100
  let δ_I : unitInterval := ⟨1 / 100, by norm_num⟩
  let P0 := stdWienerInfinitePi
  let W := gluedWienerProcess
  have hmeas_ev : MeasurableSet
      {γ : C(unitInterval, ℝ) | (continuousArgmaxAbs γ : ℝ) < 1 / 100 ∧ C < ‖γ‖} :=
    (measurableSet_lt (continuous_subtypeVal.measurable.comp measurable_continuousArgmaxAbs)
      measurable_const).inter (measurableSet_lt measurable_const continuous_norm.measurable)
  rw [measureReal_def, ← map_gluedBridgeMap, Measure.map_apply measurable_gluedBridgeMap hmeas_ev,
    ← measureReal_def]
  let E_br : Set (ℕ → C(unitInterval, ℝ)) := {ω | C / 2 < bridgeRunningMaxAbs δ W ω}
  let E_pt : Set (ℕ → C(unitInterval, ℝ)) := {ω | C / 2 < |gluedBridgeMap ω δ_I|}
  have hsub : gluedBridgeMap ⁻¹'
      {γ : C(unitInterval, ℝ) | (continuousArgmaxAbs γ : ℝ) < 1 / 100 ∧ C < ‖γ‖} ⊆
      E_br ∪ E_pt := by
    rintro ω ⟨harg, hnorm⟩
    let γ := gluedBridgeMap ω
    let t := continuousArgmaxAbs γ
    have ht_spec : |γ t| = ‖γ‖ := continuousArgmaxAbs_spec γ
    let t_nn : ℝ≥0 := ⟨t.val, t.property.1⟩
    have ht_le_δ : t_nn ≤ δ := NNReal.coe_le_coe.mp (le_of_lt harg)
    have hδ_pos : 0 < δ := by rw [← NNReal.coe_pos]; norm_num [δ]
    have hδ_le1 : δ ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num [δ]
    have ht_le1 : t_nn ≤ 1 := ht_le_δ.trans hδ_le1
    have hbr_eq : brownianBridge δ W t_nn ω = γ t - ((t : ℝ) / (1 / 100 : ℝ)) * γ δ_I := by
      rw [brownianBridge_of_le hδ_pos ht_le_δ]
      have hγt : γ t = W t_nn ω - (t : ℝ) * W 1 ω := by
        rw [gluedBridgeMap_apply, brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) ht_le1]
        simp only [W, t_nn, NNReal.coe_one, div_one]; rfl
      have hγδ : γ δ_I = W δ ω - (1 / 100 : ℝ) * W 1 ω := by
        have hcoe : (⟨δ_I.val, δ_I.property.1⟩ : ℝ≥0) = δ := by ext; norm_num [δ_I, δ]
        rw [gluedBridgeMap_apply, hcoe, brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) hδ_le1]
        simp [W, δ]
      rw [hγt, hγδ]
      have hδ_coe : (δ : ℝ) = 1 / 100 := by norm_num [δ]
      change W t_nn ω - (t : ℝ) / (δ : ℝ) * W δ ω =
        W t_nn ω - (t : ℝ) * W 1 ω - (t : ℝ) / (1 / 100 : ℝ) * (W δ ω - 1 / 100 * W 1 ω)
      rw [hδ_coe]; ring
    have hle_max : |brownianBridge δ W t_nn ω| ≤ bridgeRunningMaxAbs δ W ω :=
      le_bridgeRunningMaxAbs_of_mem_Icc (continuous_gluedWienerProcess ω) ⟨bot_le, ht_le_δ⟩
    have hfrac_le : |(t : ℝ) / (1 / 100 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg t.property.1 (by norm_num))]
      linarith [show (t : ℝ) < 1 / 100 from harg]
    have hC_le : C < bridgeRunningMaxAbs δ W ω + |γ δ_I| := by
      calc C < |γ t| := ht_spec.symm ▸ hnorm
        _ = |brownianBridge δ W t_nn ω + ((t : ℝ) / (1 / 100 : ℝ)) * γ δ_I| := by
            rw [hbr_eq, sub_add_cancel]
        _ ≤ |brownianBridge δ W t_nn ω| + |((t : ℝ) / (1 / 100 : ℝ)) * γ δ_I| := abs_add_le _ _
        _ = |brownianBridge δ W t_nn ω| + |(t : ℝ) / (1 / 100 : ℝ)| * |γ δ_I| := by rw [abs_mul]
        _ ≤ bridgeRunningMaxAbs δ W ω + 1 * |γ δ_I| :=
            add_le_add hle_max (mul_le_mul_of_nonneg_right hfrac_le (abs_nonneg _))
        _ = bridgeRunningMaxAbs δ W ω + |γ δ_I| := by rw [one_mul]
    by_contra hnot
    rw [mem_union, not_or] at hnot
    simp only [E_br, E_pt, mem_ofPred_eq, not_lt] at hnot
    linarith
  have h1 : P0.real E_br ≤ 4 * Real.exp (-3.125 * C ^ 2) := by
    have htail := isPreBrownianReal_gluedWienerProcess.measureReal_lt_bridgeRunningMaxAbs_le
      (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
      continuous_gluedWienerProcess gluedWienerProcess_zero (by norm_num [δ] : 0 < δ)
      (by linarith : 0 ≤ C / 2)
    have hexp : -(C / 2) ^ 2 / (8 * (δ : ℝ)) = -3.125 * C ^ 2 := by
      have hδ_coe : (δ : ℝ) = 1 / 100 := by norm_num [δ]
      rw [hδ_coe]; ring
    simpa only [E_br, hexp] using htail
  have h2 : P0.real E_pt ≤ 2 * Real.exp (-3.125 * C ^ 2) := by
    let v : ℝ≥0 := ⟨(δ_I : ℝ) * (1 -
        (δ_I : ℝ)), mul_nonneg δ_I.property.1 (sub_nonneg.mpr δ_I.property.2)⟩
    have hv_val : (v : ℝ) = 99 / 10000 := by
      change (δ_I : ℝ) * (1 - (δ_I : ℝ)) = 99 / 10000; norm_num [δ_I]
    have hv_ne : v ≠ 0 := by rw [← NNReal.coe_ne_zero, hv_val]; norm_num
    have hlaw := hasLaw_eval_stdBrownianBridgeMeasure δ_I
    have hm_set : MeasurableSet {x : ℝ | C / 2 < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hm_pre : MeasurableSet ((fun γ : C(unitInterval, ℝ) ↦ γ δ_I) ⁻¹' {x | C / 2 < |x|}) :=
      (ContinuousMap.measurable_eval δ_I) hm_set
    have hpush : P0.real E_pt = (gaussianReal 0 v).real {x : ℝ | C / 2 < |x|} := by
      rw [show E_pt = gluedBridgeMap ⁻¹' ((fun γ : C(unitInterval, ℝ) ↦ γ δ_I) ⁻¹'
          {x : ℝ | C / 2 < |x|}) from rfl,
        measureReal_def, ← Measure.map_apply measurable_gluedBridgeMap hm_pre,
        map_gluedBridgeMap, ← Measure.map_apply (ContinuousMap.measurable_eval δ_I) hm_set,
        hlaw.map_eq, ← measureReal_def]
    rw [hpush]
    have hsplit : {x : ℝ | C / 2 < |x|} = Set.Ioi (C / 2) ∪ Set.Iio (-(C / 2)) := by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by linarith)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by linarith)
    have hsymm : (gaussianReal 0 v).real (Set.Iio (-(C / 2))) =
        (gaussianReal 0 v).real (Set.Ioi (C / 2)) := by
      have hneg_pre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (C / 2) = Set.Iio (-(C / 2)) := by
        ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [← hneg_pre, measureReal_def, ← Measure.map_apply measurable_neg measurableSet_Ioi,
        gaussianReal_map_neg, neg_zero, ← measureReal_def]
    have hQ_eq : (gaussianReal 0 v).real (Set.Ioi (C / 2)) =
        gaussianQ ((C / 2) / Real.sqrt (v : ℝ)) := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv_ne, gaussianQ_eq_cdf_neg]
      simp [neg_div]
    have hQ_le : gaussianQ ((C / 2) / Real.sqrt (v : ℝ)) ≤
        (1 / 2) * Real.exp (-((C / 2) / Real.sqrt (v : ℝ)) ^ 2 / 2) :=
      gaussianQ_le_half_mul_exp_neg_sq_div_two (div_nonneg (by linarith) (Real.sqrt_nonneg _))
    have hexp_le : Real.exp (-((C / 2) / Real.sqrt (v : ℝ)) ^ 2 / 2) ≤
        Real.exp (-3.125 * C ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hv_pos : 0 < (v : ℝ) := by rw [hv_val]; norm_num
      rw [div_pow, Real.sq_sqrt hv_pos.le, hv_val]
      nlinarith [sq_nonneg C]
    calc (gaussianReal 0 v).real {x : ℝ | C / 2 < |x|}
        ≤ (gaussianReal 0 v).real (Set.Ioi (C / 2)) +
            (gaussianReal 0 v).real (Set.Iio (-(C / 2))) := by
          rw [hsplit]; exact measureReal_union_le _ _
      _ = 2 * gaussianQ ((C / 2) / Real.sqrt (v : ℝ)) := by rw [hsymm, hQ_eq, two_mul]
      _ ≤ 2 * ((1 / 2) * Real.exp (-((C / 2) / Real.sqrt (v : ℝ)) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hQ_le zero_le_two
      _ = Real.exp (-((C / 2) / Real.sqrt (v : ℝ)) ^ 2 / 2) := by ring
      _ ≤ Real.exp (-3.125 * C ^ 2) := hexp_le
      _ ≤ 2 * Real.exp (-3.125 * C ^ 2) := by linarith [Real.exp_pos (-3.125 * C ^ 2)]
  calc P0.real (gluedBridgeMap ⁻¹'
        {γ : C(unitInterval, ℝ) | (continuousArgmaxAbs γ : ℝ) < 1 / 100 ∧ C < ‖γ‖})
      ≤ P0.real (E_br ∪ E_pt) := measureReal_mono hsub
    _ ≤ P0.real E_br + P0.real E_pt := measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-3.125 * C ^ 2) + 2 * Real.exp (-3.125 * C ^ 2) := add_le_add h1 h2
    _ = 6 * Real.exp (-3.125 * C ^ 2) := by ring

private lemma gaussianQ_two_mul_le_measureReal_lt_norm (C : ℝ) :
    gaussianQ (2 * C) ≤
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | C < ‖γ‖} := by
  let thalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let v : ℝ≥0 := ⟨(thalf : ℝ) * (1 -
      (thalf : ℝ)), mul_nonneg thalf.property.1 (sub_nonneg.mpr thalf.property.2)⟩
  have hv_val : (v : ℝ) = 1 / 4 := by
    change (thalf : ℝ) * (1 - (thalf : ℝ)) = 1 / 4; norm_num [thalf]
  have hv_ne : v ≠ 0 := by rw [← NNReal.coe_ne_zero, hv_val]; norm_num
  have hlaw := hasLaw_eval_stdBrownianBridgeMeasure thalf
  have hQ : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | C < γ thalf} =
      gaussianQ (2 * C) := by
    rw [show {γ : C(unitInterval, ℝ) | C < γ thalf} =
          (fun γ : C(unitInterval, ℝ) ↦ γ thalf) ⁻¹' Set.Ioi C from rfl,
      measureReal_def, ← Measure.map_apply (ContinuousMap.measurable_eval thalf) measurableSet_Ioi,
      hlaw.map_eq, ← measureReal_def,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv_ne C, gaussianQ_eq_cdf_neg]
    have hsqrt : Real.sqrt (v : ℝ) = 1 / 2 := by
      rw [hv_val, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; congr 1; ring
  rw [← hQ]
  refine measureReal_mono fun γ hγ ↦ ?_
  rw [mem_ofPred_eq] at hγ ⊢
  exact hγ.trans_le ((le_abs_self _).trans (γ.norm_coe_le_norm thalf))

/-- **Non-independence of absolute argmax and uniform norm under `stdBrownianBridgeMeasure`**:
for any function `T : C(unitInterval, ℝ) → ℝ` agreeing `stdBrownianBridgeMeasure`-almost everywhere
with `(continuousArgmaxAbs · : ℝ)`, `T` and `fun γ ↦ ‖γ‖` are not independent under
`stdBrownianBridgeMeasure`. -/
theorem not_indepFun_argmaxAbs_norm_stdBrownianBridgeMeasure
    {T : C(unitInterval, ℝ) → ℝ}
    (hT : ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      T γ = (continuousArgmaxAbs γ : ℝ)) :
    ¬ IndepFun T (fun γ ↦ ‖γ‖) stdBrownianBridgeMeasure := by
  intro hind
  let P : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  let p0 : ℝ := P.real {γ | (continuousArgmaxAbs γ : ℝ) < 1 / 100}
  have hp0_pos : 0 < p0 := measureReal_argmaxAbs_lt_delta_pos
  let L : ℝ := 2 * p0 / Real.sqrt (2 * Real.pi)
  have hL_pos : 0 < L := div_pos (mul_pos two_pos hp0_pos) (Real.sqrt_pos.mpr (by positivity))
  let C : ℝ := max 1 (31 / L)
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  have h31_le : 31 / L ≤ C := le_max_right _ _
  have h_ind_eq : P.real {γ | (continuousArgmaxAbs γ : ℝ) < 1 / 100 ∧ C < ‖γ‖} =
      p0 * P.real {γ | C < ‖γ‖} := by
    have hae1 : {γ : C(unitInterval, ℝ) | T γ < 1 / 100} =ᵐ[P]
        {γ | (continuousArgmaxAbs γ : ℝ) < 1 / 100} :=
      hT.mono fun γ hγ ↦ by simp [hγ]
    have hae2 : {γ : C(unitInterval, ℝ) | T γ < 1 / 100 ∧ C < ‖γ‖} =ᵐ[P]
        {γ | (continuousArgmaxAbs γ : ℝ) < 1 / 100 ∧ C < ‖γ‖} :=
      hT.mono fun γ hγ ↦ by simp [hγ]
    rw [← measureReal_congr hae2, show p0 = P.real {γ | T γ < 1 / 100} from
      (measureReal_congr hae1).symm]
    change P.real (T ⁻¹' Set.Iio (1 / 100) ∩ (fun γ ↦ ‖γ‖) ⁻¹' Set.Ioi C) =
      P.real (T ⁻¹' Set.Iio (1 / 100)) * P.real ((fun γ ↦ ‖γ‖) ⁻¹' Set.Ioi C)
    rw [measureReal_def, hind.measure_inter_preimage_eq_mul _ _ measurableSet_Iio measurableSet_Ioi,
      ENNReal.toReal_mul]; rfl
  have h_upper := measureReal_argmaxAbs_lt_delta_and_lt_norm_le hC_pos
  have h_lower := (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (2 * C)).trans_le
    (gaussianQ_two_mul_le_measureReal_lt_norm C)
  have h_comb : p0 * (2 * gaussianPDFReal 0 1 (2 * C) /
      (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C)) < 6 * Real.exp (-3.125 * C ^ 2) :=
    (mul_lt_mul_of_pos_left h_lower hp0_pos).trans_le (h_ind_eq.symm.trans_le h_upper)
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    show -((2 * C) ^ 2 / 2) = -2 * C ^ 2 by ring] at h_comb
  have h_den_pos : 0 < Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C := by positivity
  have h_den_le : Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C ≤ 5 * C := by
    have h2 : Real.sqrt ((2 * C) ^ 2 + 4) ≤ 3 * C := by
      calc Real.sqrt ((2 * C) ^ 2 + 4) ≤ Real.sqrt ((3 * C) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hC_ge1])
        _ = 3 * C := Real.sqrt_sq (by linarith)
    linarith
  have h_exp_pos : 0 < Real.exp (-2 * C ^ 2) := Real.exp_pos _
  have h_L_lt : L < 6 * (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C) * Real.exp (-1.125 * C ^ 2) := by
    have h1 : L * Real.exp (-2 * C ^ 2) / (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C) <
        (6 * (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C) * Real.exp (-1.125 * C ^ 2)) *
          Real.exp (-2 * C ^ 2) / (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C) := by
      have hlhs : L * Real.exp (-2 * C ^ 2) / (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C) =
          p0 * (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2 * C ^ 2)) /
            (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C)) := by
        simp only [L]; ring
      have heq : Real.exp (-1.125 * C ^ 2) * Real.exp (-2 * C ^ 2) =
          Real.exp (-3.125 * C ^ 2) := by
        rw [← Real.exp_add, show -1.125 * C ^ 2 + -2 * C ^ 2 = -3.125 * C ^ 2 by ring]
      have hrhs : (6 * (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C) * Real.exp (-1.125 * C ^ 2)) *
          Real.exp (-2 * C ^ 2) / (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C) =
          6 * Real.exp (-3.125 * C ^ 2) := by
        calc (6 * (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C) * Real.exp (-1.125 * C ^ 2)) *
              Real.exp (-2 * C ^ 2) / (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C)
            = 6 * (Real.exp (-1.125 * C ^ 2) * Real.exp (-2 * C ^ 2)) := by
              field_simp [h_den_pos.ne']
          _ = 6 * Real.exp (-3.125 * C ^ 2) := by rw [heq]
      rw [hlhs, hrhs]
      exact h_comb
    exact lt_of_mul_lt_mul_right ((div_lt_div_iff_of_pos_right h_den_pos).mp h1) h_exp_pos.le
  have h_exp_bound : Real.exp (-1.125 * C ^ 2) ≤ 1 / C ^ 2 := by
    have h_quad : C ^ 2 ≤ Real.exp (1.125 * C ^ 2) := by
      have h_lin := Real.add_one_le_exp (1.125 * C ^ 2)
      nlinarith [sq_nonneg C, hC_ge1]
    rw [show -1.125 * C ^ 2 = -(1.125 * C ^ 2) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h_quad
  have h_rhs_le : 6 * (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C) * Real.exp (-1.125 * C ^ 2) ≤
      30 / C := by
    calc 6 * (Real.sqrt ((2 * C) ^ 2 + 4) + 2 * C) * Real.exp (-1.125 * C ^ 2)
        ≤ 6 * (5 * C) * (1 / C ^ 2) := by gcongr
      _ = 30 / C := by field_simp [hC_pos.ne']; ring
  have h30 : 30 / C < L := by
    rw [div_lt_iff₀ hC_pos]
    have h31 : 31 ≤ L * C := (div_le_iff₀' hL_pos).mp h31_le
    linarith
  linarith

/-- **Active non-vacuity witness on `C(unitInterval, ℝ)` and `stdBrownianBridgeMeasure`**:
`C(unitInterval, ℝ)` is nontrivial, deterministic linear paths separate `continuousArgmax` from `0`,
and under `stdBrownianBridgeMeasure` both `|γ|` and `γ` attain a unique global maximizer almost
surely, `{continuousArgmaxAbs γ < 1 / 100}` has positive measure, and `continuousArgmaxAbs` is not
independent of `‖·‖`. -/
theorem exists_stdBrownianBridgeMeasure_argmax_witness :
    Nontrivial C(unitInterval, ℝ) ∧
      continuousArgmax ⟨fun t : unitInterval ↦ (t : ℝ), continuous_subtypeVal⟩ = 1 ∧
      (∀ᵐ γ : C(unitInterval, ℝ) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
        ∃! t : unitInterval, |γ t| = ‖γ‖) ∧
      (∀ᵐ γ : C(unitInterval, ℝ) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
        ∃! t : unitInterval, γ t = sSup (Set.range γ)) ∧
      0 < (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real
        {γ | (continuousArgmaxAbs γ : ℝ) < 1 / 100} ∧
      ¬ IndepFun (fun γ : C(unitInterval, ℝ) ↦ (continuousArgmaxAbs γ : ℝ))
        (fun γ ↦ ‖γ‖) stdBrownianBridgeMeasure := by
  have hnt : Nontrivial C(unitInterval, ℝ) := ⟨⟨0, 1, fun h ↦ by
    have h0 := congrArg (fun f : C(unitInterval, ℝ) ↦ f 0) h; norm_num at h0⟩⟩
  have hid_argmax :
      continuousArgmax ⟨fun t : unitInterval ↦ (t : ℝ), continuous_subtypeVal⟩ = 1 := by
    let ι : C(unitInterval, ℝ) := ⟨fun t ↦ (t : ℝ), continuous_subtypeVal⟩
    have hsup : sSup (Set.range ι) = 1 := by
      refine le_antisymm (csSup_le (Set.range_nonempty ι) ?_) ?_
      · rintro _ ⟨t, rfl⟩; exact t.property.2
      · exact le_csSup (isCompact_range ι.continuous).bddAbove ⟨1, rfl⟩
    have hspec := continuousArgmax_spec ι
    rw [hsup] at hspec
    exact Subtype.ext hspec
  exact ⟨hnt, hid_argmax, ae_unique_maximizer_abs_stdBrownianBridgeMeasure,
    ae_unique_maximizer_stdBrownianBridgeMeasure, measureReal_argmaxAbs_lt_delta_pos,
    not_indepFun_argmaxAbs_norm_stdBrownianBridgeMeasure (Eventually.of_forall fun _ ↦ rfl)⟩

end NonIndependence

end ProbabilityTheory
