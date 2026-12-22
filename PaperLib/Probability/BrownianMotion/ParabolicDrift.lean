module

public import PaperLib.Probability.BrownianMotion.Integrated
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.SignChanges
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion
public import Mathlib.Probability.CDF

import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.FoldedNormal.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Parabolic-Drift Cameron–Martin–Girsanov Bounds for Brownian Motion

This module develops path-space law invariance, the Cameron–Martin–Girsanov change of measure for
continuous and parabolic deterministic drifts on `[0, R]`, absence of atoms at `0` for continuous
drifts, almost-sure immediate negative excursions, and quantitative Cauchy–Schwarz
anti-concentration for the parabolic-drift Brownian infimum. Growth, small-ball tubes, linear-drift
survival, and the canonical parabolic survival function `p(x, λ)` are developed in
`PaperLib.Probability.BrownianMotion.ParabolicSurvival`.

## Main declarations

* `ProbabilityTheory.pathOnIcc`, `ProbabilityTheory.pathOnIcc_def`,
  `ProbabilityTheory.pathOnIcc_apply_of_continuous`,
  `ProbabilityTheory.pathOnIcc_add_of_continuous`,
  `ProbabilityTheory.IsBrownianReal.hasLaw_pathOnIcc`,
  `ProbabilityTheory.IsBrownianReal.map_pathOnIcc_eq`,
  `ProbabilityTheory.IsPreBrownianReal.map_ratPath_eq`,
  `ProbabilityTheory.IsBrownianReal.hasLaw_processRunningMax_foldedNormalMeasure`:
  path-space and rational-coordinate law invariance for Brownian motion, plus the folded-normal
  running-maximum law for arbitrary `IsBrownianReal`.
* `ProbabilityTheory.parabolicDriftEnergy`, `ProbabilityTheory.parabolicDriftEnergy_def`,
  `ProbabilityTheory.parabolicDriftEnergy_zero`,
  `ProbabilityTheory.integral_sq_sub_eq_parabolicDriftEnergy`,
  `ProbabilityTheory.parabolicDriftEnergy_nonneg`,
  `ProbabilityTheory.parabolicDriftDensity`, `ProbabilityTheory.parabolicDriftDensity_def`,
  `ProbabilityTheory.parabolicDriftDensity_pos`, `ProbabilityTheory.parabolicDriftDensity_zero`:
  exact parabolic drift energy `J_R(λ) = ∫_0^R (s - λ)² ds = R³ / 3 - λ R² + λ² R` and
  continuous-path Cameron–Martin density `exp ((R - λ) B_R - ∫_0^R B_s ds - J_R(λ) / 2)`.
* `ProbabilityTheory.IsBrownianReal.exists_cameronMartin_density`,
  `ProbabilityTheory.IsBrownianReal.integral_parabolicDriftDensity`,
  `ProbabilityTheory.IsBrownianReal.integral_sq_parabolicDriftDensity`,
  `ProbabilityTheory.IsBrownianReal.isBrownianReal_sub_parabolicDrift_withDensity`,
  `ProbabilityTheory.IsBrownianReal.cameronMartin_null_iff`:
  Cameron–Martin–Girsanov theorem and path-space null-set equivalence for continuous and parabolic
  deterministic drifts on `[0, R]`.
* `ProbabilityTheory.IsBrownianReal.measure_sInf_add_drift_eq_zero`,
  `ProbabilityTheory.IsBrownianReal.ae_exists_lt_zero_add_drift`,
  `ProbabilityTheory.IsBrownianReal.measureReal_sInf_parabolic_mem_Icc_le`:
  absence of atoms at `0` for `x ∈ ℝ`, almost-sure immediate negative excursions at `x = 0`, and
  quantitative Cauchy–Schwarz anti-concentration for the parabolic-drift infimum.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Complex ENNReal InnerProductSpace NNReal Pointwise Topology

namespace ProbabilityTheory

/-! ### 1. Path-Space and Rational-Coordinate Law Invariance -/

section PathLawHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Rescaled restriction of a process `B` to `[0, R]`, viewed as a continuous map on `[0, 1]`
(defaulting to `0` on non-continuous paths). -/
def pathOnIcc (R : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : C(unitInterval, ℝ) :=
  let := Classical.dec (Continuous (B · ω))
  if h : Continuous (B · ω) then
    ⟨fun u : unitInterval ↦ B (R * (u : ℝ).toNNReal) ω,
      h.comp (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtypeVal))⟩
  else 0

/-- Definitional expansion of `pathOnIcc`. -/
theorem pathOnIcc_def (R : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    pathOnIcc R B ω =
      let := Classical.dec (Continuous (B · ω))
      if h : Continuous (B · ω) then
        ⟨fun u : unitInterval ↦ B (R * (u : ℝ).toNNReal) ω,
          h.comp (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtypeVal))⟩
      else 0 := rfl

/-- Evaluation of `pathOnIcc` on a continuous sample path. -/
@[simp, grind =]
theorem pathOnIcc_apply_of_continuous {R : ℝ≥0} {ω : Ω} (h : Continuous (B · ω))
    (u : unitInterval) :
    pathOnIcc R B ω u = B (R * (u : ℝ).toNNReal) ω := by
  classical simp [pathOnIcc_def, h]

/-- Adding a continuous deterministic drift `g` to `B` acts on `pathOnIcc R` by adding
`u ↦ g (R * u)` on continuous paths. -/
theorem pathOnIcc_add_of_continuous {R : ℝ≥0} {g : ℝ≥0 → ℝ} (hg : Continuous g) {ω : Ω}
    (h : Continuous (B · ω)) :
    pathOnIcc R (fun t ω' ↦ B t ω' + g t) ω =
      pathOnIcc R B ω +
        ⟨fun u : unitInterval ↦ g (R * (u : ℝ).toNNReal),
          hg.comp
            (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtypeVal))⟩ := by
  ext u
  rw [pathOnIcc_apply_of_continuous (B := fun t' ω' ↦ B t' ω' + g t') (h.add hg),
    add_apply, pathOnIcc_apply_of_continuous h]
  rfl

/-- For `hB : IsBrownianReal B P` and `R > 0`, `pathOnIcc R B` has law equal to the `√R`-rescaled
standard Wiener measure on `C(unitInterval, ℝ)`. -/
theorem IsBrownianReal.hasLaw_pathOnIcc (hB : IsBrownianReal B P) {R : ℝ≥0} (hR : 0 < R) :
    HasLaw (pathOnIcc R B)
      ((stdWienerMeasure : Measure C(unitInterval, ℝ)).map (fun γ ↦ (√(R : ℝ)) • γ)) P := by
  classical
  let B' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if Continuous (B · ω) then B t ω else 0
  have hB'_ae : ∀ t, B t =ᵐ[P] B' t := fun t ↦ hB.cont.mono fun ω hω ↦ by simp [B', hω]
  have hB'_cont : ∀ ω, Continuous (B' · ω) := fun ω ↦ by
    by_cases h : Continuous (B · ω) <;> simp [B', h, continuous_const]
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ (√(R : ℝ))⁻¹ * B' (R * t) ω
  have hW_pre : IsPreBrownianReal W P := (hB.toIsPreBrownianReal.congr hB'_ae).smul hR.ne'
  have hW_cont : ∀ ω, Continuous (W · ω) := fun ω ↦
    continuous_const.mul ((hB'_cont ω).comp (continuous_const.mul continuous_id))
  have hW_law : HasLaw (unitIntervalRestrict W hW_cont)
      (stdWienerMeasure : Measure C(unitInterval, ℝ)) P :=
    ⟨hW_pre.aemeasurable_unitIntervalRestrict hW_cont,
      eq_wienerMeasure_of_isWienerMeasure
        (hW_pre.isWienerMeasure_map_unitIntervalRestrict hW_cont)⟩
  let scale : C(unitInterval, ℝ) → C(unitInterval, ℝ) := fun γ ↦ (√(R : ℝ)) • γ
  have hscale_cont : Continuous scale := continuous_const_smul (√(R : ℝ))
  have hscale_eq : scale ∘ unitIntervalRestrict W hW_cont = pathOnIcc R B := by
    ext ω u
    simp only [Function.comp_apply, scale, smul_apply, smul_eq_mul,
      unitIntervalRestrict_apply, W, B', pathOnIcc_def]
    by_cases h : Continuous (B · ω)
    · have hsq : √(R : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hR)).ne'
      have hu : (⟨u.val, u.property.1⟩ : ℝ≥0) = (u : ℝ).toNNReal := by
        ext; simp [Real.coe_toNNReal _ u.property.1]
      simp only [h, ↓reduceDIte, ↓reduceIte, ContinuousMap.coe_mk]
      rw [← mul_assoc, mul_inv_cancel₀ hsq, one_mul, hu]
    · simp [h]
  rw [← hscale_eq]
  exact ⟨hscale_cont.measurable.comp_aemeasurable hW_law.aemeasurable, by
    rw [← AEMeasurable.map_map_of_aemeasurable hscale_cont.measurable.aemeasurable
      hW_law.aemeasurable, hW_law.map_eq]⟩

/-- Any two Brownian motions have the same path law on `[0, R]` for every `R > 0`. -/
theorem IsBrownianReal.map_pathOnIcc_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hB' : IsBrownianReal B' P') {R : ℝ≥0} (hR : 0 < R) :
    P.map (pathOnIcc R B) = P'.map (pathOnIcc R B') := by
  rw [(hB.hasLaw_pathOnIcc hR).map_eq, (hB'.hasLaw_pathOnIcc hR).map_eq]

/-- Any two pre-Brownian motions have the same pushforward law on rational-indexed paths
`ℚ≥0 → ℝ`. -/
theorem IsPreBrownianReal.map_ratPath_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB : IsPreBrownianReal B P) (hB' : IsPreBrownianReal B' P') :
    P.map (fun ω (q : ℚ≥0) ↦ B (q : ℝ≥0) ω) =
      P'.map (fun ω (q : ℚ≥0) ↦ B' (q : ℝ≥0) ω) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have := (hB'.hasLaw_eval 0).isProbabilityMeasure
  have hm : AEMeasurable (fun ω (q : ℚ≥0) ↦ B (q : ℝ≥0) ω) P :=
    AEMeasurable.of_eval fun q ↦ hB.aemeasurable (q : ℝ≥0)
  have hm' : AEMeasurable (fun ω (q : ℚ≥0) ↦ B' (q : ℝ≥0) ω) P' :=
    AEMeasurable.of_eval fun q ↦ hB'.aemeasurable (q : ℝ≥0)
  have : IsProbabilityMeasure (P.map (fun ω (q : ℚ≥0) ↦ B (q : ℝ≥0) ω)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P'.map (fun ω (q : ℚ≥0) ↦ B' (q : ℝ≥0) ω)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm' MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℚ≥0 ↦ ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs ↦ ?_) (by simp)
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  classical
  let castMap : (I.image ((↑) : ℚ≥0 → ℝ≥0) → ℝ) → (I → ℝ) :=
    fun f q ↦ f ⟨(q : ℝ≥0), Finset.mem_image_of_mem _ q.property⟩
  have hcast_meas : Measurable castMap := Measurable.of_eval fun q ↦ measurable_pi_apply _
  rw [Measure.map_apply_of_aemeasurable hm hS.cylinder,
    Measure.map_apply_of_aemeasurable hm' hS.cylinder]
  change P ((fun ω ↦ (I.image ((↑) : ℚ≥0 → ℝ≥0)).restrict (B · ω)) ⁻¹' (castMap ⁻¹' S)) =
    P' ((fun ω ↦ (I.image ((↑) : ℚ≥0 → ℝ≥0)).restrict (B' · ω)) ⁻¹' (castMap ⁻¹' S))
  rw [← Measure.map_apply_of_aemeasurable (hB.hasLaw _).aemeasurable (hcast_meas hS),
    ← Measure.map_apply_of_aemeasurable (hB'.hasLaw _).aemeasurable (hcast_meas hS),
    (hB.hasLaw _).map_eq, (hB'.hasLaw _).map_eq]

private lemma continuous_pathInf :
    Continuous (fun γ : C(unitInterval, ℝ) ↦ sInf (range γ)) := by
  refine continuous_iff_continuousAt.mpr fun γ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun γ' hγ' ↦ ?_⟩
  have hbd (f : C(unitInterval, ℝ)) : BddBelow (range f) :=
    (isCompact_univ.image f.continuous).bddBelow.mono (by simp)
  have hle (f g : C(unitInterval, ℝ)) : sInf (range f) ≤ sInf (range g) + dist f g := by
    obtain ⟨u, _, hgu⟩ := (isCompact_univ.image g.continuous).sInf_mem (Set.univ_nonempty.image _)
    rw [image_univ] at hgu
    calc sInf (range f) ≤ f u := csInf_le (hbd f) ⟨u, rfl⟩
      _ ≤ g u + dist (f u) (g u) := by rw [Real.dist_eq]; linarith [le_abs_self (f u - g u)]
      _ ≤ g u + dist f g := add_le_add_right (ContinuousMap.dist_apply_le_dist u) _
      _ = sInf (range g) + dist f g := by rw [hgu]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hle γ γ', dist_comm γ' γ], by linarith [hle γ' γ]⟩

private lemma sInf_image_Icc_eq_pathOnIcc {R : ℝ≥0} (hR : 0 < R) {ω : Ω}
    (h : Continuous (B · ω)) :
    sInf ((B · ω) '' Icc 0 R) = sInf (range (pathOnIcc R B ω)) := by
  congr 1; ext y; constructor
  · rintro ⟨s, ⟨_, hsR⟩, rfl⟩
    let u : unitInterval := ⟨(s : ℝ) / R, div_nonneg s.val_nonneg R.val_nonneg,
      (div_le_one (NNReal.coe_pos.mpr hR)).mpr (NNReal.coe_le_coe.mpr hsR)⟩
    refine ⟨u, ?_⟩
    rw [pathOnIcc_apply_of_continuous h]
    congr 1; ext
    simp [u, Real.coe_toNNReal _ u.property.1, mul_div_cancel₀ _ (NNReal.coe_pos.mpr hR).ne']
  · rintro ⟨u, rfl⟩
    rw [pathOnIcc_apply_of_continuous h]
    have hu1 : (u : ℝ).toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ u.property.1]; exact u.property.2
    exact ⟨R * (u : ℝ).toNNReal, ⟨bot_le, mul_le_of_le_one_right bot_le hu1⟩, rfl⟩

private lemma sInf_add_const_image {s : Set ℝ} (hne : s.Nonempty) (hbd : BddBelow s) (x : ℝ) :
    sInf ((fun y ↦ x + y) '' s) = x + sInf s := by
  refine le_antisymm ?_ (le_csInf (hne.image _) ?_)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf s) hε)
    have hbd' : BddBelow ((fun y ↦ x + y) '' s) := by
      obtain ⟨m, hm⟩ := hbd; exact ⟨x + m, by rintro _ ⟨z, hz, rfl⟩; linarith [hm hz]⟩
    exact (csInf_le hbd' ⟨y, hy, rfl⟩).trans (by linarith)
  · rintro _ ⟨y, hy, rfl⟩; exact add_le_add_right (csInf_le hbd hy) x

private lemma neg_image_sSup_eq_neg_sInf (s : Set ℝ) : sSup (Neg.neg '' s) = -sInf s := by
  rw [show Neg.neg '' s = -s by ext; simp [Set.mem_neg], Real.sSup_neg]

private lemma processRunningMax_ae_eq_pathOnIcc (hB : IsBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) :
    processRunningMax B R =ᵐ[P]
      (fun γ : C(unitInterval, ℝ) ↦ -sInf (range (-γ))) ∘ pathOnIcc R B := by
  filter_upwards [hB.cont] with ω hω
  have hneg_cont : Continuous (fun t ↦ -B t ω) := hω.neg
  have hneg_path : pathOnIcc R (fun t ω' ↦ -B t ω') ω = -(pathOnIcc R B ω) := by
    ext u
    rw [pathOnIcc_apply_of_continuous (B := fun t ω' ↦ -B t ω') hneg_cont,
      neg_apply, pathOnIcc_apply_of_continuous hω]
  have hinf : sInf ((fun t ↦ -B t ω) '' Icc 0 R) = -sSup ((B · ω) '' Icc 0 R) := by
    rw [show (fun t ↦ -B t ω) '' Icc 0 R = -((B · ω) '' Icc 0 R) by
      ext y; simp only [mem_image, mem_Icc, Set.mem_neg]
      constructor <;> rintro ⟨t, ht, h⟩ <;> exact ⟨t, ht, by linarith⟩, Real.sInf_neg]
  rw [Function.comp_apply, processRunningMax_def, ← hneg_path,
    ← sInf_image_Icc_eq_pathOnIcc (B := fun t ω' ↦ -B t ω') hR hneg_cont, hinf, neg_neg]

/-- Any Brownian motion's running maximum on `[0, R]` (`R > 0`) has the half-normal law
`foldedNormalMeasure 0 √R`. -/
theorem IsBrownianReal.hasLaw_processRunningMax_foldedNormalMeasure (hB : IsBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) :
    HasLaw (processRunningMax B R) (TauCeti.Probability.foldedNormalMeasure 0 √(R : ℝ)) P := by
  let hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hglued_law := hfilt.hasLaw_processRunningMax_foldedNormalMeasure
    continuous_gluedWienerProcess gluedWienerProcess_zero hR
  let supF : C(unitInterval, ℝ) → ℝ := fun γ ↦ -sInf (range (-γ))
  have hsupF_meas : Measurable supF := (continuous_pathInf.comp continuous_neg |>.neg).measurable
  have hB_ae := (hB.hasLaw_pathOnIcc hR).aemeasurable
  have hG_ae := (isBrownianReal_gluedWienerProcess.hasLaw_pathOnIcc hR).aemeasurable
  have hlaw_eq : P.map (supF ∘ pathOnIcc R B) =
      TauCeti.Probability.foldedNormalMeasure 0 √(R : ℝ) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hsupF_meas.aemeasurable hB_ae,
      (hB.hasLaw_pathOnIcc hR).map_eq,
      ← (isBrownianReal_gluedWienerProcess.hasLaw_pathOnIcc hR).map_eq,
      AEMeasurable.map_map_of_aemeasurable hsupF_meas.aemeasurable hG_ae,
      ← Measure.map_congr (processRunningMax_ae_eq_pathOnIcc isBrownianReal_gluedWienerProcess hR),
      hglued_law.map_eq]
  exact (⟨hsupF_meas.comp_aemeasurable hB_ae, hlaw_eq⟩ : HasLaw _ _ P).congr
    (processRunningMax_ae_eq_pathOnIcc hB hR)

end PathLawHelpers

/-! ### 2. Gaussian `L²` Limits and Cameron–Martin Characteristic-Function Engine -/

section CameronMartinHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma isProbMap [IsProbabilityMeasure P] {α : Type*} [MeasurableSpace α]
    {f : Ω → α} (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma sum_range_mul_eq {M : Type*} [AddCommMonoid M] (n d : ℕ) (g : ℕ → M) :
    ∑ i ∈ Finset.range (n * d), g i =
      ∑ j ∈ Finset.range n, ∑ r ∈ Finset.range d, g (j * d + r) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private def dyadicGrid (R : ℝ≥0) (k j : ℕ) : ℝ≥0 := (j : ℝ≥0) * R / (2 : ℝ≥0) ^ k

private lemma dyadicGrid_mono (R : ℝ≥0) (k : ℕ) : Monotone (dyadicGrid R k) :=
  fun _ _ hab ↦ by dsimp [dyadicGrid]; gcongr

private lemma dyadicGrid_end (R : ℝ≥0) (k : ℕ) : dyadicGrid R k (2 ^ k) = R := by
  dsimp [dyadicGrid]; push_cast; exact mul_div_cancel_left₀ R (pow_ne_zero k two_ne_zero)

private lemma dyadicGrid_step_sub (R : ℝ≥0) (k j : ℕ) :
    (dyadicGrid R k (j + 1) : ℝ) - (dyadicGrid R k j : ℝ) = (R : ℝ) / (2 : ℝ) ^ k := by
  dsimp [dyadicGrid]; push_cast; ring

/-- `L²` limit of centered Gaussian random variables is centered Gaussian with variance `‖Z‖²`. -/
private lemma hasLaw_gaussianReal_of_tendsto_Lp [IsProbabilityMeasure P]
    {Z_seq : ℕ → Ω → ℝ} {Z_lp : Lp ℝ 2 P}
    (hG : ∀ n, HasGaussianLaw (Z_seq n) P) (hmean : ∀ n, ∫ ω, Z_seq n ω ∂P = 0)
    (htend : Tendsto (fun n ↦ ((hG n).memLp_two).toLp (Z_seq n)) atTop (𝓝 Z_lp)) :
    HasLaw (⇑Z_lp) (gaussianReal 0 (‖Z_lp‖ ^ 2).toNNReal) P := by
  have hZ_aemeas : AEMeasurable (⇑Z_lp) P := (Lp.aestronglyMeasurable Z_lp).aemeasurable
  have := isProbMap hZ_aemeas
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  have hae_sub : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z_seq (φ k) ω) atTop (𝓝 (⇑Z_lp ω)) := by
    filter_upwards [hφ_ae, ae_all_iff.mpr fun n ↦ MemLp.coeFn_toLp ((hG n).memLp_two)]
      with ω hω hcoe
    exact hω.congr fun k ↦ hcoe (φ k)
  have hvar_eq (n : ℕ) : Var[Z_seq n; P] = ‖((hG n).memLp_two).toLp (Z_seq n)‖ ^ 2 := by
    rw [variance_eq_integral (hG n).aemeasurable, hmean n, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    exact integral_congr_ae
      ((MemLp.coeFn_toLp ((hG n).memLp_two)).mono fun ω hω ↦ by simp [hω, sq])
  have hvar_lim : Tendsto (fun k ↦ Var[Z_seq (φ k); P]) atTop (𝓝 (‖Z_lp‖ ^ 2)) := by
    simp_rw [hvar_eq]; exact ((htend.comp hφ_mono.tendsto_atTop).norm).pow 2
  refine ⟨hZ_aemeas, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  have hchar_seq (k : ℕ) :
      charFun (P.map (Z_seq (φ k))) u =
        Complex.exp (-(Var[Z_seq (φ k); P] : ℂ) * (u : ℂ) ^ 2 / 2) := by
    have hlaw : P.map (Z_seq (φ k)) = gaussianReal 0 (Var[Z_seq (φ k); P]).toNNReal := by
      have h := (hG (φ k)).isGaussian_map.eq_gaussianReal
      have hm : (P.map (Z_seq (φ k)))[id] = 0 := by
        rw [integral_map (hG (φ k)).aemeasurable measurable_id.aestronglyMeasurable]
        exact hmean (φ k)
      have hvn : Var[id; P.map (Z_seq (φ k))] = Var[Z_seq (φ k); P] := by
        rw [variance_map measurable_id.aemeasurable (hG (φ k)).aemeasurable]; rfl
      rwa [hm, hvn] at h
    rw [hlaw, charFun_gaussianReal, show (((Var[Z_seq (φ k); P]).toNNReal : ℝ≥0) : ℂ) =
      (Var[Z_seq (φ k); P] : ℂ) by exact_mod_cast Real.coe_toNNReal _ (variance_nonneg _ _)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]; congr 1; ring
  have hchar_rhs : Tendsto (fun k ↦ charFun (P.map (Z_seq (φ k))) u) atTop
      (𝓝 (charFun (gaussianReal 0 (‖Z_lp‖ ^ 2).toNNReal) u)) := by
    simp_rw [hchar_seq]; rw [charFun_gaussianReal,
      show (((‖Z_lp‖ ^ 2).toNNReal : ℝ≥0) : ℂ) = (‖Z_lp‖ ^ 2 : ℂ) by
        exact_mod_cast Real.coe_toNNReal _ (sq_nonneg _),
      show Complex.exp ((u : ℂ) * (0 : ℝ) * Complex.I - (‖Z_lp‖ ^ 2 : ℂ) * (u : ℂ) ^ 2 / 2) =
        Complex.exp (-((‖Z_lp‖ ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2) by congr 1; push_cast; ring]
    exact ((by fun_prop : Continuous fun r : ℝ ↦
      Complex.exp (-(r : ℂ) * (u : ℂ) ^ 2 / 2)).tendsto (‖Z_lp‖ ^ 2)).comp hvar_lim
  have hchar_lhs : Tendsto (fun k ↦ charFun (P.map (Z_seq (φ k))) u) atTop
      (𝓝 (charFun (P.map (⇑Z_lp)) u)) := by
    have hc : Continuous (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) := by fun_prop
    simp_rw [charFun_apply_real, integral_map (hG _).aemeasurable hc.aestronglyMeasurable,
      integral_map hZ_aemeas hc.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hc.measurable.comp_aemeasurable (hG (φ k)).aemeasurable).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [show (u : ℂ) * (Z_seq (φ k) ω : ℂ) * Complex.I =
            ((u * Z_seq (φ k) ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
      (hae_sub.mono fun ω hω ↦ (hc.tendsto _).comp hω)
  exact tendsto_nhds_unique hchar_lhs hchar_rhs

/-- Key bivariate centered-Gaussian Cameron–Martin identity: tilting by `exp (I - E[I²]/2)`
shifts the characteristic function of `S` by `c = E[I * S]`. -/
private lemma integral_exp_mul_cexp_of_jointGaussian [IsProbabilityMeasure P]
    {I S : Ω → ℝ} (hI : MemLp I 2 P) (hS : MemLp S 2 P)
    (hcomb : ∀ a b : ℝ, HasLaw (fun ω ↦ a * I ω + b * S ω)
      (gaussianReal 0 (∫ ω, (a * I ω + b * S ω) ^ 2 ∂P).toNNReal) P) :
    ∫ ω, (exp (I ω - (∫ ω', I ω' ^ 2 ∂P) / 2) : ℂ) *
        Complex.exp (((S ω - ∫ ω', I ω' * S ω' ∂P : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp (-((∫ ω', S ω' ^ 2 ∂P : ℝ) : ℂ) / 2) := by
  set vI : ℝ := ∫ ω', I ω' ^ 2 ∂P
  set vS : ℝ := ∫ ω', S ω' ^ 2 ∂P
  set c : ℝ := ∫ ω', I ω' * S ω' ∂P
  have hvI_nn : 0 ≤ vI := integral_nonneg fun _ ↦ sq_nonneg _
  have hvS_nn : 0 ≤ vS := integral_nonneg fun _ ↦ sq_nonneg _
  have hlawI : HasLaw I (gaussianReal 0 vI.toNNReal) P := by simpa [vI] using hcomb 1 0
  have hlawS : HasLaw S (gaussianReal 0 vS.toNNReal) P := by simpa [vS] using hcomb 0 1
  rcases hvS_nn.eq_or_lt with hvS0 | hvS_pos
  · have hS0 : S =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      have h := hlawS; rw [← hvS0, Real.toNNReal_zero, gaussianReal_zero_var] at h
      exact h.ae_eq_of_dirac
    have hc0 : c = 0 := by
      change ∫ ω', I ω' * S ω' ∂P = 0
      rw [integral_congr_ae (hS0.mono fun ω hω ↦ show I ω * S ω = 0 by simp [hω]), integral_zero]
    rw [hc0, ← hvS0, integral_congr_ae (hS0.mono fun ω hω ↦ show
      (exp (I ω - vI / 2) : ℂ) * Complex.exp (((S ω - 0 : ℝ) : ℂ) * Complex.I) =
        Complex.ofRealCLM (exp (I ω - vI / 2)) by simp [hω])]
    have hsplit : (fun ω ↦ exp (I ω - vI / 2)) = fun ω ↦ exp (-(vI / 2)) * exp (1 * I ω) := by
      ext ω; rw [one_mul, ← exp_add]; ring_nf
    have hint : Integrable (fun ω ↦ exp (I ω - vI / 2)) P := by
      rw [hsplit]; exact (mgf_pos_iff.mp (mgf_gaussianReal hlawI 1 ▸ exp_pos _)).const_mul _
    rw [ContinuousLinearMap.integral_comp_comm _ hint, hsplit, integral_const_mul, ← mgf,
      mgf_gaussianReal hlawI 1]
    simp only [one_pow, mul_one, zero_add, Real.coe_toNNReal _ hvI_nn, ← exp_add]
    ring_nf; simp
  · set α : ℝ := c / vS
    let U : Ω → ℝ := fun ω ↦ I ω - α * S ω
    have hU : MemLp U 2 P := hI.sub (hS.const_mul α)
    set vU : ℝ := ∫ ω', U ω' ^ 2 ∂P
    have hvU_nn : 0 ≤ vU := integral_nonneg fun _ ↦ sq_nonneg _
    have hαvS : α * vS = c := div_mul_cancel₀ c hvS_pos.ne'
    have hIS_int : Integrable (fun ω' ↦ I ω' * S ω') P := hI.integrable_mul hS
    have hUS_orth : ∫ ω', U ω' * S ω' ∂P = 0 := by
      rw [show (fun ω' ↦ U ω' * S ω') = fun ω' ↦ I ω' * S ω' - α * S ω' ^ 2 by ext; dsimp [U]; ring,
        integral_sub hIS_int (hS.integrable_sq.const_mul α), integral_const_mul]; linarith
    have hvI_eq : vI = vU + α ^ 2 * vS := by
      have h2 : vU = vI - 2 * α * c + α ^ 2 * vS := by
        change ∫ ω', U ω' ^ 2 ∂P = _
        have hsub : Integrable (fun ω' ↦ I ω' ^ 2 - 2 * α * (I ω' * S ω')) P :=
          hI.integrable_sq.sub (hIS_int.const_mul (2 * α))
        rw [show (fun ω' ↦ U ω' ^ 2) =
              fun ω' ↦ (I ω' ^ 2 - 2 * α * (I ω' * S ω')) + α ^ 2 * S ω' ^ 2
            by ext; dsimp [U]; ring,
          integral_add hsub (hS.integrable_sq.const_mul _),
          integral_sub hI.integrable_sq (hIS_int.const_mul _),
          integral_const_mul, integral_const_mul]
      have hαc : α * c = α ^ 2 * vS := by rw [← hαvS]; ring
      linarith
    have hcomb_US (a b : ℝ) : HasLaw (fun ω ↦ a * U ω + b * S ω)
        (gaussianReal 0 (a ^ 2 * vU + b ^ 2 * vS).toNNReal) P := by
      have heq_fn : (fun ω ↦ a * U ω + b * S ω) = fun ω ↦ a * I ω + (b - a * α) * S ω := by
        ext ω; dsimp [U]; ring
      have hUS_int : Integrable (fun ω' ↦ U ω' * S ω') P := hU.integrable_mul hS
      have hsq : ∫ ω, (a * I ω + (b - a * α) * S ω) ^ 2 ∂P = a ^ 2 * vU + b ^ 2 * vS := by
        have ha : Integrable (fun ω ↦ a ^ 2 * U ω ^ 2 + 2 * a * b * (U ω * S ω)) P :=
          (hU.integrable_sq.const_mul _).add (hUS_int.const_mul _)
        rw [show (fun ω ↦ (a * I ω + (b - a * α) * S ω) ^ 2) = fun ω ↦
            (a ^ 2 * U ω ^ 2 + 2 * a * b * (U ω * S ω)) + b ^ 2 * S ω ^ 2 by
              ext; dsimp [U]; ring,
          integral_add ha (hS.integrable_sq.const_mul _),
          integral_add (hU.integrable_sq.const_mul _) (hUS_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, hUS_orth]; ring
      have h := hcomb a (b - a * α)
      rwa [← heq_fn, hsq] at h
    have hlawU : HasLaw U (gaussianReal 0 vU.toNNReal) P := by simpa using hcomb_US 1 0
    have hind : IndepFun U S P := by
      rw [ProbabilityTheory.indepFun_iff_charFun_prod hlawU.aemeasurable hlawS.aemeasurable]
      intro t
      have hm2 : AEMeasurable (fun ω ↦ WithLp.toLp 2 (U ω, S ω)) P :=
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable.comp_aemeasurable
          (hlawU.aemeasurable.prodMk hlawS.aemeasurable)
      rw [charFun_apply, integral_map hm2 (by fun_prop), hlawU.map_eq, hlawS.map_eq,
        charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
      have hinner (ω : Ω) : ⟪WithLp.toLp 2 (U ω, S ω), t⟫_ℝ = t.ofLp.1 * U ω + t.ofLp.2 * S ω := by
        simp [WithLp.prod_inner_apply, mul_comm]
      simp_rw [hinner]
      have h1 : (∫ ω, Complex.exp (((t.ofLp.1 * U ω + t.ofLp.2 * S ω : ℝ) : ℂ) * Complex.I) ∂P) =
          charFun (P.map (fun ω ↦ t.ofLp.1 * U ω + t.ofLp.2 * S ω)) 1 := by
        rw [charFun_apply_real, integral_map (hcomb_US _ _).aemeasurable (by fun_prop)]; simp
      rw [h1, (hcomb_US _ _).map_eq, charFun_gaussianReal,
        show (((t.ofLp.1 ^ 2 * vU + t.ofLp.2 ^ 2 * vS).toNNReal : ℝ≥0) : ℂ) =
          ((t.ofLp.1 ^ 2 * vU + t.ofLp.2 ^ 2 * vS : ℝ) : ℂ) by
            exact_mod_cast Real.coe_toNNReal _ (by positivity),
        show ((vU.toNNReal : ℝ≥0) : ℂ) = (vU : ℂ) by exact_mod_cast Real.coe_toNNReal _ hvU_nn,
        show ((vS.toNNReal : ℝ≥0) : ℂ) = (vS : ℂ) by exact_mod_cast Real.coe_toNNReal _ hvS_nn]
      congr 1; push_cast; ring
    let νU := gaussianReal 0 vU.toNNReal
    let νS := gaussianReal 0 vS.toNNReal
    have hjoint : HasLaw (fun ω ↦ (U ω, S ω)) (νU.prod νS) P := by
      refine ⟨hlawU.aemeasurable.prodMk hlawS.aemeasurable, ?_⟩
      rw [(indepFun_iff_map_prod_eq_prod_map_map hlawU.aemeasurable hlawS.aemeasurable).mp hind,
        hlawU.map_eq, hlawS.map_eq]
    let F : ℝ × ℝ → ℂ := fun x ↦
      ((exp (-(vI / 2)) : ℝ) : ℂ) * Complex.exp (-(c : ℂ) * Complex.I) *
        (((exp x.1 : ℝ) : ℂ) * (((exp (α * x.2) : ℝ) : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)))
    have hF_eq : (fun ω ↦ (exp (I ω - vI / 2) : ℂ) *
        Complex.exp (((S ω - c : ℝ) : ℂ) * Complex.I)) = F ∘ fun ω ↦ (U ω, S ω) := by
      ext ω; dsimp only [Function.comp_apply, F, U]
      rw [show (exp (I ω - vI / 2) : ℂ) = ((exp (-(vI / 2)) : ℝ) : ℂ) *
            ((exp (I ω - α * S ω) : ℝ) : ℂ) * ((exp (α * S ω) : ℝ) : ℂ) by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← exp_add, ← exp_add]; congr 2; ring,
        show Complex.exp (((S ω - c : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-(c : ℂ) * Complex.I) * Complex.exp ((S ω : ℂ) * Complex.I) by
            rw [← Complex.exp_add]; congr 1; push_cast; ring]
      ring
    rw [hF_eq, hjoint.integral_comp (by fun_prop : Continuous F).aestronglyMeasurable]
    simp only [F]
    rw [integral_const_mul, integral_prod_mul (f := fun u : ℝ ↦ ((exp u : ℝ) : ℂ))
      (g := fun s : ℝ ↦ ((exp (α * s) : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I))]
    have hU_int : (∫ u : ℝ, ((exp u : ℝ) : ℂ) ∂νU) = Complex.exp ((vU : ℂ) / 2) := by
      simpa [complexMGF, Complex.ofReal_exp, Real.coe_toNNReal _ hvU_nn] using
        complexMGF_id_gaussianReal (μ := 0) (v := vU.toNNReal) 1
    have hS_int : (∫ s : ℝ, ((exp (α * s) : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I) ∂νS) =
        Complex.exp (((α : ℂ) + Complex.I) ^ 2 * (vS : ℂ) / 2) := by
      have h1 := complexMGF_id_gaussianReal (μ := 0) (v := vS.toNNReal) ((α : ℂ) + Complex.I)
      have hfn : (fun s : ℝ ↦ ((exp (α * s) : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) =
          fun s : ℝ ↦ Complex.exp (((α : ℂ) + Complex.I) * (s : ℂ)) := by
        ext s
        rw [show ((exp (α * s) : ℝ) : ℂ) = Complex.exp ((α * s : ℝ) : ℂ) from
          Complex.ofReal_exp _, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hfn]; simpa [complexMGF, Real.coe_toNNReal _ hvS_nn, mul_comm] using h1
    rw [hU_int, hS_int, show ((exp (-(vI / 2)) : ℝ) : ℂ) = Complex.exp ((-(vI / 2) : ℝ) : ℂ) from
        Complex.ofReal_exp _,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hc_c : (c : ℂ) = (α : ℂ) * (vS : ℂ) := by exact_mod_cast hαvS.symm
    have hvI_c : (vI : ℂ) = (vU : ℂ) + (α : ℂ) ^ 2 * (vS : ℂ) := by exact_mod_cast hvI_eq
    push_cast; rw [hvI_c, hc_c]; ring_nf; rw [Complex.I_sq]; ring

/-- Unified Cameron–Martin engine: given an `L²` limit `I_lp` of finite linear combinations of `B`
with covariance `⟪I_lp, toL2 t⟫ = g (min t R)`, tilting `P` by `exp (I - ‖I_lp‖² / 2)` turns
`t ↦ B_t - g (min t R)` into a standard Brownian motion. -/
private lemma isBrownianReal_withDensity_of_L2_approx {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {R : ℝ≥0} {g : ℝ≥0 → ℝ} (hg : Continuous g)
    {I_lp : Lp ℝ 2 P} {I_seq : ℕ → Ω → ℝ}
    (happrox : ∀ k, ∃ (K : Finset ℝ≥0) (c : K → ℝ), I_seq k = fun ω ↦ ∑ t : K, c t * B t ω)
    (hI_tend : Tendsto (fun k ↦
      ((show MemLp (I_seq k) 2 P by
        obtain ⟨K, c, hEq⟩ := happrox k; rw [hEq]
        exact memLp_finsetSum Finset.univ fun t _ ↦
          (hB.toIsPreBrownianReal.memLp_eval t (by simp)).const_mul (c t)).toLp
        (I_seq k))) atTop (𝓝 I_lp))
    (hcov : ∀ t : ℝ≥0, ⟪I_lp, hB.toIsPreBrownianReal.toL2 t⟫_ℝ = g (min t R)) :
    let I : Ω → ℝ := (Lp.aestronglyMeasurable I_lp).mk I_lp
    let L : Ω → ℝ := fun ω ↦ exp (I ω - ‖I_lp‖ ^ 2 / 2)
    Measurable L ∧ (∀ ω, 0 < L ω) ∧ Integrable L P ∧ (∫ ω, L ω ∂P = 1) ∧
      Integrable (fun ω ↦ L ω ^ 2) P ∧ (∫ ω, L ω ^ 2 ∂P = exp (‖I_lp‖ ^ 2)) ∧
      IsBrownianReal (fun t ω ↦ B t ω - g (min t R))
        (P.withDensity (fun ω ↦ ENNReal.ofReal (L ω))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro I L
  have hI_meas : Measurable I := (Lp.aestronglyMeasurable I_lp).measurable_mk
  have hI_ae : ⇑I_lp =ᵐ[P] I := (Lp.aestronglyMeasurable I_lp).ae_eq_mk
  have hI_mem : MemLp I 2 P := (Lp.memLp I_lp).ae_eq hI_ae
  have hvI_eq : ∫ ω, I ω ^ 2 ∂P = ‖I_lp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hI_ae.mono fun ω hω ↦ by simp [hω, sq])
  have hcov_int (t : ℝ≥0) : ∫ ω, I ω * B t ω ∂P = g (min t R) := by
    rw [← hcov t, L2.inner_def]
    exact integral_congr_ae (by
      filter_upwards [hI_ae, hB.toIsPreBrownianReal.coeFn_toL2 t] with ω h1 h2
      simp [h1, h2, mul_comm])
  have hcomb : ∀ (J : Finset ℝ≥0) (u : J → ℝ) (a b : ℝ),
      HasLaw (fun ω ↦ a * I ω + b * ∑ t : J, u t * B t ω)
        (gaussianReal 0 (∫ ω, (a * I ω + b * ∑ t : J, u t * B t ω) ^ 2 ∂P).toNNReal) P := by
    intro J u a b
    let S : Ω → ℝ := fun ω ↦ ∑ t : J, u t * B t ω
    have hS_mem : MemLp S 2 P :=
      memLp_finsetSum Finset.univ fun t _ ↦
        (hB.toIsPreBrownianReal.memLp_eval t (by simp)).const_mul (u t)
    let Z_seq : ℕ → Ω → ℝ := fun k ω ↦ a * I_seq k ω + b * S ω
    let Z_lp : Lp ℝ 2 P := a • I_lp + b • hS_mem.toLp S
    have hZ_coe : ⇑Z_lp =ᵐ[P] fun ω ↦ a * I ω + b * S ω := by
      filter_upwards [Lp.coeFn_add (a • I_lp) (b • hS_mem.toLp S), Lp.coeFn_smul a I_lp,
        Lp.coeFn_smul b (hS_mem.toLp S), hI_ae, MemLp.coeFn_toLp hS_mem] with ω h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4, h5]
    have hZ_gauss (k : ℕ) : HasGaussianLaw (Z_seq k) P := by
      classical
      obtain ⟨K, c, hEq⟩ := happrox k
      let clm : ((K ∪ J : Finset ℝ≥0) → ℝ) →L[ℝ] ℝ :=
        (a • ∑ t : K, c t • ContinuousLinearMap.proj (R := ℝ)
          (⟨t.val, Finset.mem_union_left J t.property⟩ : (K ∪ J : Finset ℝ≥0))) +
        (b • ∑ t : J, u t • ContinuousLinearMap.proj (R := ℝ)
          (⟨t.val, Finset.mem_union_right K t.property⟩ : (K ∪ J : Finset ℝ≥0)))
      rw [show Z_seq k = clm ∘ (fun ω ↦ (K ∪ J).restrict (B · ω)) by
        ext ω; simp [Z_seq, S, hEq, clm, Finset.mul_sum, Finset.restrict]]
      exact (hB.isGaussianProcess.hasGaussianLaw (K ∪ J)).map clm
    have hZ_mean (k : ℕ) : ∫ ω, Z_seq k ω ∂P = 0 := by
      obtain ⟨K, c, hEq⟩ := happrox k
      have hI_int : Integrable (I_seq k) P := by
        rw [hEq]
        exact integrable_finsetSum Finset.univ fun t _ ↦ (hB.integrable_eval t).const_mul _
      have hI_m : ∫ ω, I_seq k ω ∂P = 0 := by
        rw [hEq, integral_finsetSum (s := (Finset.univ : Finset K))
          fun (t : K) _ ↦ (hB.integrable_eval t.val).const_mul (c t)]
        exact Finset.sum_eq_zero fun t _ ↦ by rw [integral_const_mul, hB.integral_eval, mul_zero]
      have hS_int : Integrable S P :=
        integrable_finsetSum (s := (Finset.univ : Finset J))
          fun (t : J) _ ↦ (hB.integrable_eval t.val).const_mul (u t)
      have hS_m : ∫ ω, S ω ∂P = 0 := by
        rw [integral_finsetSum (s := (Finset.univ : Finset J))
          fun (t : J) _ ↦ (hB.integrable_eval t.val).const_mul (u t)]
        exact Finset.sum_eq_zero fun t _ ↦ by rw [integral_const_mul, hB.integral_eval, mul_zero]
      dsimp only [Z_seq]
      rw [integral_add (hI_int.const_mul a) (hS_int.const_mul b),
        integral_const_mul, integral_const_mul, hI_m, hS_m]; ring
    have hZ_tend : Tendsto (fun k ↦ ((hZ_gauss k).memLp_two).toLp (Z_seq k)) atTop (𝓝 Z_lp) := by
      have hIk (k : ℕ) : MemLp (I_seq k) 2 P := by
        obtain ⟨K, c, hEq⟩ := happrox k; rw [hEq]
        exact memLp_finsetSum Finset.univ fun t _ ↦
          (hB.toIsPreBrownianReal.memLp_eval t (by simp)).const_mul (c t)
      have hZ_toLp (k : ℕ) : ((hZ_gauss k).memLp_two).toLp (Z_seq k) =
          a • (hIk k).toLp (I_seq k) + b • hS_mem.toLp S := by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((hZ_gauss k).memLp_two),
          Lp.coeFn_add (a • (hIk k).toLp (I_seq k)) (b • hS_mem.toLp S),
          Lp.coeFn_smul a ((hIk k).toLp (I_seq k)), Lp.coeFn_smul b (hS_mem.toLp S),
          MemLp.coeFn_toLp (hIk k), MemLp.coeFn_toLp hS_mem] with ω h1 h2 h3 h4 h5 h6
        rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, Pi.smul_apply, smul_eq_mul,
          h5, h6]
      simp_rw [hZ_toLp]; exact (hI_tend.const_smul a).add tendsto_const_nhds
    have hlaw_lp := hasLaw_gaussianReal_of_tendsto_Lp hZ_gauss hZ_mean hZ_tend
    rw [show ‖Z_lp‖ ^ 2 = ∫ ω, (a * I ω + b * S ω) ^ 2 ∂P by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hZ_coe.mono fun ω hω ↦ by simp [hω, sq])] at hlaw_lp
    exact hlaw_lp.congr hZ_coe.symm
  have hlawI : HasLaw I (gaussianReal 0 (‖I_lp‖ ^ 2).toNNReal) P := by
    simpa [hvI_eq] using hcomb ∅ (fun _ ↦ 0) 1 0
  have hmgf (c : ℝ) : Integrable (fun ω ↦ exp (c * I ω)) P ∧
      ∫ ω, exp (c * I ω) ∂P = exp (c ^ 2 * ‖I_lp‖ ^ 2 / 2) := by
    have hm := mgf_gaussianReal hlawI c
    simp only [zero_mul, zero_add, Real.coe_toNNReal _ (sq_nonneg _)] at hm
    exact ⟨mgf_pos_iff.mp (hm ▸ exp_pos _), by rw [← mgf, hm]; congr 1; ring⟩
  have hL_meas : Measurable L := (hI_meas.sub measurable_const).exp
  have hL_split : L = fun ω ↦ exp (-(‖I_lp‖ ^ 2 / 2)) * exp (1 * I ω) := by
    ext ω; dsimp [L]; rw [one_mul, ← exp_add]; ring_nf
  have hL_int : Integrable L P := hL_split ▸ (hmgf 1).1.const_mul _
  have hL_exp : ∫ ω, L ω ∂P = 1 := by
    rw [hL_split, integral_const_mul, (hmgf 1).2, ← exp_add]; ring_nf; exact exp_zero
  have hL2_split : (fun ω ↦ L ω ^ 2) = fun ω ↦ exp (-(‖I_lp‖ ^ 2)) * exp (2 * I ω) := by
    ext ω; dsimp [L]; rw [sq, ← exp_add, ← exp_add]; congr 1; ring
  have hL2_int : Integrable (fun ω ↦ L ω ^ 2) P := hL2_split ▸ (hmgf 2).1.const_mul _
  have hL2_exp : ∫ ω, L ω ^ 2 ∂P = exp (‖I_lp‖ ^ 2) := by
    rw [hL2_split, integral_const_mul, (hmgf 2).2, ← exp_add]; congr 1; ring
  let Q : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (L ω))
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hL_int (Eventually.of_forall fun _ ↦ (exp_pos _).le),
      hL_exp, ENNReal.ofReal_one]⟩
  have hQ_ac : Q ≪ P := withDensity_absolutelyContinuous _ _
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - g (min t R)
  have hX_pre : IsPreBrownianReal X Q := by
    refine ⟨fun J ↦ ?_⟩
    have hX_ae : AEMeasurable (fun ω ↦ J.restrict (X · ω)) Q :=
      AEMeasurable.of_eval fun t ↦ ((hB.aemeasurable t).mono_ac hQ_ac).sub aemeasurable_const
    refine ⟨hX_ae, ?_⟩
    rw [← (hB.hasLaw J).map_eq]
    apply (MeasurableEquiv.toLp 2 (J → ℝ)).map_measurableEquiv_injective
    have := isProbMap (P := Q) hX_ae
    have := isProbMap (P := Q.map (fun ω ↦ J.restrict (X · ω)))
      (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.aemeasurable
    have := isProbMap (P := P) (hB.hasLaw J).aemeasurable
    have := isProbMap (P := P.map (fun ω ↦ J.restrict (B · ω)))
      (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.aemeasurable
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    let S : Ω → ℝ := fun ω ↦ ∑ t : J, u t * B t ω
    have hS_mem : MemLp S 2 P :=
      memLp_finsetSum Finset.univ fun t _ ↦
        (hB.toIsPreBrownianReal.memLp_eval t (by simp)).const_mul (u t)
    have hIS : ∫ ω, I ω * S ω ∂P = ∑ t : J, u t * g (min t R) := by
      have hterm_int (t : J) : Integrable (fun ω ↦ u t * (I ω * B t.val ω)) P :=
        (hI_mem.integrable_mul
          (hB.toIsPreBrownianReal.memLp_eval t.val (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).const_mul (u t)
      rw [show (fun ω ↦ I ω * S ω) = fun ω ↦ ∑ t : J, u t * (I ω * B t.val ω) by
          ext ω; dsimp [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        integral_finsetSum (s := (Finset.univ : Finset J)) fun t _ ↦ hterm_int t]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [integral_const_mul, hcov_int t]
    have hinner_X (ω : Ω) : ⟪MeasurableEquiv.toLp 2 (J → ℝ) (J.restrict (X · ω)), u⟫_ℝ =
        S ω - ∫ ω', I ω' * S ω' ∂P := by
      rw [hIS]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        MeasurableEquiv.coe_toLp, Finset.restrict, X, S, sub_mul, Finset.sum_sub_distrib, mul_comm]
    have hinner_B (ω : Ω) : ⟪MeasurableEquiv.toLp 2 (J → ℝ) (J.restrict (B · ω)), u⟫_ℝ = S ω := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        MeasurableEquiv.coe_toLp, Finset.restrict, S, mul_comm]
    rw [charFun_apply, charFun_apply,
      integral_map (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.aemeasurable (by fun_prop),
      integral_map (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.aemeasurable (by fun_prop),
      integral_map hX_ae (by fun_prop), integral_map (hB.hasLaw J).aemeasurable (by fun_prop)]
    simp_rw [hinner_X, hinner_B]
    rw [integral_withDensity_eq_integral_toReal_smul (hL_meas.ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun ω ↦ (ENNReal.ofReal (L ω)).toReal •
          Complex.exp (((S ω - ∫ ω', I ω' * S ω' ∂P : ℝ) : ℂ) * Complex.I)) =
        fun ω ↦ (exp (I ω - (∫ ω', I ω' ^ 2 ∂P) / 2) : ℂ) *
          Complex.exp (((S ω - ∫ ω', I ω' * S ω' ∂P : ℝ) : ℂ) * Complex.I) by
        ext ω; rw [ENNReal.toReal_ofReal (exp_pos _).le, Complex.real_smul, hvI_eq],
      integral_exp_mul_cexp_of_jointGaussian hI_mem hS_mem (hcomb J (fun t ↦ u t))]
    have hlawS : HasLaw S (gaussianReal 0 (∫ ω', S ω' ^ 2 ∂P).toNNReal) P := by
      simpa [S] using hcomb J (fun t ↦ u t) 0 1
    have h1 : (∫ ω, Complex.exp ((S ω : ℂ) * Complex.I) ∂P) = charFun (P.map S) 1 := by
      rw [charFun_apply_real, integral_map hlawS.aemeasurable (by fun_prop)]; simp
    rw [h1, hlawS.map_eq, charFun_gaussianReal,
      show (((∫ ω', S ω' ^ 2 ∂P).toNNReal : ℝ≥0) : ℂ) = ((∫ ω', S ω' ^ 2 ∂P : ℝ) : ℂ) by
        exact_mod_cast Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)]
    simp; ring_nf
  refine ⟨hL_meas, fun _ ↦ exp_pos _, hL_int, hL_exp, hL2_int, hL2_exp, ⟨hX_pre, ?_⟩⟩
  filter_upwards [hQ_ac.ae_le hB.cont] with ω hω
  exact hω.sub (hg.comp (continuous_id.min continuous_const))

private lemma exists_dyadic_step_lt {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ≥0} (hR : 0 < R)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ Icc (0 : ℝ) R, ∀ y ∈ Icc (0 : ℝ) R,
      |x - y| ≤ (R : ℝ) / (2 : ℝ) ^ k → |f x - f y| ≤ η := by
  have hRR : 0 < (R : ℝ) := NNReal.coe_pos.mpr hR
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn)) η hη
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hRR) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨K, fun k hk x hx y hy hxy ↦ ?_⟩
  have hpow := pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hk
  have hlt : (R : ℝ) / (2 : ℝ) ^ k < δ := by
    rw [div_eq_mul_inv, ← inv_pow, ← one_div]
    exact (mul_lt_mul_of_pos_left (hpow.trans_lt hK) hRR).trans_eq (mul_div_cancel₀ δ hRR.ne')
  exact (hδ x hx y hy (by rw [Real.dist_eq]; exact hxy.trans_lt hlt)).le

private lemma tendsto_dyadic_step_min_integral {f : ℝ → ℝ} (hf : Continuous f) (R t : ℝ≥0) :
    Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (2 ^ k),
        f (dyadicGrid R k j : ℝ) *
          (((min (dyadicGrid R k (j + 1)) t : ℝ≥0) : ℝ) - (min (dyadicGrid R k j) t : ℝ≥0)))
      atTop (𝓝 (∫ s in (0 : ℝ)..((min t R : ℝ≥0) : ℝ), f s)) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ min t R) with h0 | hpos
  · have hmin0 : min t R = 0 := h0.symm
    have hzero (k : ℕ) : ∑ j ∈ Finset.range (2 ^ k), f (dyadicGrid R k j : ℝ) *
        (((min (dyadicGrid R k (j + 1)) t : ℝ≥0) : ℝ) - (min (dyadicGrid R k j) t : ℝ≥0)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rcases le_total t R with htR | hRt
        · simp [(min_eq_left htR).symm.trans hmin0]
        · simp [dyadicGrid, (min_eq_right hRt).symm.trans hmin0]
    simp_rw [hzero]; rw [hmin0]; simp
  · have hR_pos : 0 < R := hpos.trans_le (min_le_right _ _)
    have hRR : 0 < (R : ℝ) := NNReal.coe_pos.mpr hR_pos
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_dyadic_step_lt hf hR_pos (η := ε / (2 * R)) (by positivity)
    refine ⟨K, fun k hk ↦ ?_⟩
    let a : ℕ → ℝ := fun j ↦ ((min (dyadicGrid R k j) t : ℝ≥0) : ℝ)
    have ha0 : a 0 = 0 := by simp [a, dyadicGrid]
    have haN : a (2 ^ k) = ((min t R : ℝ≥0) : ℝ) := by simp [a, dyadicGrid_end, min_comm]
    have hsplit : (∫ s in (0 : ℝ)..((min t R : ℝ≥0) : ℝ), f s) =
        ∑ j ∈ Finset.range (2 ^ k), ∫ s in a j..a (j + 1), f s := by
      have h := (intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a)
        (n := 2 ^ k) (f := f) fun j _ ↦ hf.intervalIntegrable _ _).symm
      rwa [ha0, haN] at h
    rw [Real.dist_eq, hsplit, show (∑ j ∈ Finset.range (2 ^ k), f (dyadicGrid R k j : ℝ) *
        (((min (dyadicGrid R k (j + 1)) t : ℝ≥0) : ℝ) - (min (dyadicGrid R k j) t : ℝ≥0))) =
        ∑ j ∈ Finset.range (2 ^ k), ∫ _ in a j..a (j + 1), f (dyadicGrid R k j) from
      Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm],
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    calc ∑ j ∈ Finset.range (2 ^ k),
          |(∫ _ in a j..a (j + 1), f (dyadicGrid R k j)) - ∫ s in a j..a (j + 1), f s|
        ≤ ∑ j ∈ Finset.range (2 ^ k), (ε / (2 * R)) * (a (j + 1) - a j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjlt : j < 2 ^ k := Finset.mem_range.mp hj
          have hle : a j ≤ a (j + 1) :=
            NNReal.coe_le_coe.mpr (min_le_min_right t (dyadicGrid_mono R k (Nat.le_succ j)))
          rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
            (hf.intervalIntegrable _ _)]
          refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
          rcases hle.eq_or_lt with heq | hlt
          · simp [heq]
          have haj_eq : a j = (dyadicGrid R k j : ℝ) := by
            have hlt' : dyadicGrid R k j < t := by
              by_contra hge; push Not at hge
              have h1 : a j = (t : ℝ) := by dsimp [a]; rw [min_eq_right hge]
              have h2 : a (j + 1) = (t : ℝ) := by
                dsimp [a]; rw [min_eq_right (hge.trans (dyadicGrid_mono R k (Nat.le_succ j)))]
              linarith
            dsimp [a]; rw [min_eq_left hlt'.le]
          refine (intervalIntegral.integral_mono_on hle
            ((continuous_const.sub hf).abs.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun s hs ↦ ?_).trans_eq (by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
          have hs_le : s ≤ (dyadicGrid R k (j + 1) : ℝ) :=
            hs.2.trans (NNReal.coe_le_coe.mpr (min_le_left _ _))
          refine hK k hk (dyadicGrid R k j : ℝ) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr
              ((dyadicGrid_mono R k hjlt.le).trans_eq (dyadicGrid_end R k))⟩ s
            ⟨(NNReal.coe_nonneg _).trans hs.1, hs_le.trans (NNReal.coe_le_coe.mpr
              ((dyadicGrid_mono R k hjlt).trans_eq (dyadicGrid_end R k)))⟩ ?_
          rw [abs_of_nonpos (sub_nonpos.mpr (by linarith [hs.1, haj_eq])), neg_sub]
          linarith [hs_le, dyadicGrid_step_sub R k j]
      _ = (ε / (2 * R)) * ((min t R : ℝ≥0) : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub a, ha0, haN, sub_zero]
      _ ≤ (ε / (2 * R)) * (R : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right _ _)) (by positivity)
      _ < ε := by
          rw [show (ε / (2 * R)) * (R : ℝ) = ε / 2 by field_simp [hRR.ne']]
          exact half_lt_self hε

private lemma inner_toL2_sub_eq_zero {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ⟪hB.toL2 b - hB.toL2 a, hB.toL2 d - hB.toL2 c⟫_ℝ = 0 := by
  simp only [inner_sub_left, inner_sub_right, hB.inner_toL2]
  rw [min_eq_left (hab.trans hbc |>.trans hcd), min_eq_left (hab.trans hbc),
    min_eq_left (hbc.trans hcd), min_eq_left hbc]; ring

private lemma norm_sq_sum_smul_toL2_sub {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (c : ℕ → ℝ) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, c j • (hB.toL2 (τ (j + 1)) - hB.toL2 (τ j))‖ ^ 2 =
      ∑ j ∈ Finset.range n, c j ^ 2 * ((τ (j + 1) : ℝ) - τ j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hB.norm_toL2_sub_sq,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ j))))]
    simp; ring
  · intro i _ hij
    rw [inner_smul_left, inner_smul_right]
    rcases hij.lt_or_gt with hlt | hgt
    · rw [real_inner_comm, inner_toL2_sub_eq_zero hB (hτ (Nat.le_succ i))
        (hτ (by omega)) (hτ (Nat.le_succ j))]; simp
    · rw [inner_toL2_sub_eq_zero hB (hτ (Nat.le_succ j))
        (hτ (by omega)) (hτ (Nat.le_succ i))]; simp
  · intro hnj; exact absurd hj hnj

private lemma grid_sum_approx_and_toLp {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (τ : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) :
    let fn : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, c j * (B (τ (j + 1)) ω - B (τ j) ω)
    (∃ (K : Finset ℝ≥0) (w : K → ℝ), fn = fun ω ↦ ∑ t : K, w t * B t ω) ∧
      (∀ (hm : MemLp fn 2 P),
        hm.toLp fn = ∑ j ∈ Finset.range n, c j • (hB.toL2 (τ (j + 1)) - hB.toL2 (τ j))) := by
  classical
  intro fn; refine ⟨?_, fun hm ↦ ?_⟩
  · let K : Finset ℝ≥0 := (Finset.range n).image τ ∪ (Finset.range n).image (fun j ↦ τ (j + 1))
    let w : K → ℝ := fun t ↦
      (∑ j ∈ Finset.range n, if τ (j + 1) = t.val then c j else 0) -
        (∑ j ∈ Finset.range n, if τ j = t.val then c j else 0)
    refine ⟨K, w, funext fun ω ↦ ?_⟩
    have hsum_dir (f : ℕ → ℝ≥0) (hf : ∀ j ∈ Finset.range n, f j ∈ K) :
        ∑ t : K, (∑ j ∈ Finset.range n, if f j = t.val then c j else 0) * B t ω =
          ∑ j ∈ Finset.range n, c j * B (f j) ω := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_eq_single ⟨f j, hf j hj⟩]
      · simp
      · intro t _ hne; simp [show f j ≠ t.val from fun h ↦ hne (Subtype.ext h.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    dsimp only [fn, w]
    simp_rw [sub_mul, Finset.sum_sub_distrib,
      hsum_dir (fun j ↦ τ (j + 1)) fun j hj ↦
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj),
      hsum_dir τ fun j hj ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj),
      ← Finset.sum_sub_distrib, ← mul_sub]
  · apply Lp.ext
    have hsum : ∀ s : Finset ℕ,
        ⇑(∑ j ∈ s, c j • (hB.toL2 (τ (j + 1)) - hB.toL2 (τ j))) =ᵐ[P]
          fun ω ↦ ∑ j ∈ s, ⇑(c j • (hB.toL2 (τ (j + 1)) - hB.toL2 (τ j))) ω := by
      intro s; induction s using Finset.induction_on with
      | empty => filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω; simpa using hω
      | insert a t ha ih =>
        filter_upwards [Lp.coeFn_add (c a • (hB.toL2 (τ (a + 1)) - hB.toL2 (τ a)))
          (∑ j ∈ t, c j • (hB.toL2 (τ (j + 1)) - hB.toL2 (τ j))), ih] with ω hadd hih
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hih]
    have hterm (j : ℕ) :
        ⇑(c j • (hB.toL2 (τ (j + 1)) - hB.toL2 (τ j))) =ᵐ[P]
          fun ω ↦ c j * (B (τ (j + 1)) ω - B (τ j) ω) := by
      filter_upwards [Lp.coeFn_smul (c j) (hB.toL2 (τ (j + 1)) - hB.toL2 (τ j)),
        Lp.coeFn_sub (hB.toL2 (τ (j + 1))) (hB.toL2 (τ j)), hB.coeFn_toL2 (τ (j + 1)),
        hB.coeFn_toL2 (τ j)] with ω h1 h2 h3 h4
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4]
    filter_upwards [MemLp.coeFn_toLp hm, hsum (Finset.range n), ae_all_iff.mpr hterm]
      with ω h1 h2 h3
    rw [h1, h2]; exact Finset.sum_congr rfl fun j _ ↦ (h3 j).symm

end CameronMartinHelpers

/-! ### 3. Parabolic Drift Energy, Density, Cameron–Martin, and Anti-Concentration -/

section CameronMartinMain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Exact `L²` energy `J_R(λ) = ∫_0^R (s - λ)² ds = R³ / 3 - λ R² + λ² R` of the parabolic drift
derivative `s ↦ s - λ` on `[0, R]`. -/
def parabolicDriftEnergy (R lam : ℝ) : ℝ :=
  R ^ 3 / 3 - lam * R ^ 2 + lam ^ 2 * R

/-- Definitional expansion of `parabolicDriftEnergy`. -/
theorem parabolicDriftEnergy_def (R lam : ℝ) :
    parabolicDriftEnergy R lam = R ^ 3 / 3 - lam * R ^ 2 + lam ^ 2 * R := rfl

/-- At `R = 0`, `parabolicDriftEnergy 0 lam = 0`. -/
@[simp, grind =]
theorem parabolicDriftEnergy_zero (lam : ℝ) : parabolicDriftEnergy 0 lam = 0 := by
  simp [parabolicDriftEnergy_def]

/-- Exact integral representation `∫ s in 0..R, (s - lam)² = parabolicDriftEnergy R lam`. -/
theorem integral_sq_sub_eq_parabolicDriftEnergy (R lam : ℝ) :
    (∫ s in (0 : ℝ)..R, (s - lam) ^ 2) = parabolicDriftEnergy R lam := by
  rw [show (fun s : ℝ ↦ (s - lam) ^ 2) = fun s ↦ (s ^ 2 - (2 * lam) * s) + lam ^ 2 by ext; ring,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 - (2 * lam) * s).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ ↦ (2 * lam) * s).intervalIntegrable _ _),
    integral_pow, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul, parabolicDriftEnergy_def]; ring

/-- `parabolicDriftEnergy R lam` is nonnegative whenever `0 ≤ R`. -/
theorem parabolicDriftEnergy_nonneg {R : ℝ} (hR : 0 ≤ R) (lam : ℝ) :
    0 ≤ parabolicDriftEnergy R lam := by
  rw [← integral_sq_sub_eq_parabolicDriftEnergy]
  exact intervalIntegral.integral_nonneg hR fun _ _ ↦ sq_nonneg _

/-- Explicit continuous-path Cameron–Martin density for parabolic drift `s ↦ s² / 2 - λ s` on
`[0, R]`: `exp ((R - λ) B_R - ∫_0^R B_s ds - J_R(λ) / 2)`. -/
def parabolicDriftDensity (R : ℝ≥0) (lam : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  exp (((R : ℝ) - lam) * B R ω - integratedBrownian B R ω - parabolicDriftEnergy R lam / 2)

/-- Definitional expansion of `parabolicDriftDensity`. -/
theorem parabolicDriftDensity_def (R : ℝ≥0) (lam : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    parabolicDriftDensity R lam B ω =
      exp (((R : ℝ) - lam) * B R ω - integratedBrownian B R ω - parabolicDriftEnergy R lam / 2) :=
  rfl

/-- `parabolicDriftDensity` is strictly positive everywhere. -/
theorem parabolicDriftDensity_pos (R : ℝ≥0) (lam : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    0 < parabolicDriftDensity R lam B ω :=
  exp_pos _

/-- At horizon `R = 0`, `parabolicDriftDensity 0 lam B ω = exp (-lam * B 0 ω)`. -/
@[simp, grind =]
theorem parabolicDriftDensity_zero (lam : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    parabolicDriftDensity 0 lam B ω = exp (-lam * B 0 ω) := by
  simp [parabolicDriftDensity_def]

private lemma exists_wienerIntegralL2 (hB : IsBrownianReal B P) {f : ℝ → ℝ} (hf : Continuous f)
    (R : ℝ≥0) :
    ∃ I_lp : Lp ℝ 2 P,
      Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (2 ^ k), f (dyadicGrid R k j : ℝ) •
          (hB.toIsPreBrownianReal.toL2 (dyadicGrid R k (j + 1)) -
           hB.toIsPreBrownianReal.toL2 (dyadicGrid R k j))) atTop (𝓝 I_lp) ∧
      ‖I_lp‖ ^ 2 = ∫ s in (0 : ℝ)..(R : ℝ), f s ^ 2 ∧
      (∀ t : ℝ≥0, ⟪I_lp, hB.toIsPreBrownianReal.toL2 t⟫_ℝ =
        ∫ s in (0 : ℝ)..((min t R : ℝ≥0) : ℝ), f s) := by
  let I_lp_seq : ℕ → Lp ℝ 2 P := fun k ↦
    ∑ j ∈ Finset.range (2 ^ k), f (dyadicGrid R k j : ℝ) •
      (hB.toIsPreBrownianReal.toL2 (dyadicGrid R k (j + 1)) -
        hB.toIsPreBrownianReal.toL2 (dyadicGrid R k j))
  have hcauchy : CauchySeq I_lp_seq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ R) with rfl | hR_pos
    · exact ⟨0, fun _ _ _ _ ↦ by
        simpa [I_lp_seq, dyadicGrid] using hε⟩
    have hRR : 0 < (R : ℝ) := NNReal.coe_pos.mpr hR_pos
    obtain ⟨K, hK⟩ := exists_dyadic_step_lt hf hR_pos (η := ε / (2 * √(R : ℝ))) (by positivity)
    have hle_dist (k m : ℕ) (hKk : K ≤ k) (hkm : k ≤ m) : dist (I_lp_seq m) (I_lp_seq k) < ε := by
      let d := 2 ^ (m - k)
      have hd_pos : 0 < d := by positivity
      have hdvd : 2 ^ m = 2 ^ k * d := by rw [← pow_add, Nat.add_sub_cancel' hkm]
      have hτ_div (j : ℕ) : dyadicGrid R m (j * d) = dyadicGrid R k j := by
        dsimp [dyadicGrid, d]
        have hdvd' : (2 : ℝ≥0) ^ m = (2 : ℝ≥0) ^ k * (2 : ℝ≥0) ^ (m - k) := by exact_mod_cast hdvd
        rw [hdvd']; push_cast
        rw [mul_right_comm, mul_div_mul_right _ _ (pow_ne_zero (m - k) two_ne_zero)]
      have hdiff : I_lp_seq m - I_lp_seq k = ∑ i ∈ Finset.range (2 ^ m),
          (f (dyadicGrid R m i : ℝ) - f (dyadicGrid R k (i / d) : ℝ)) •
            (hB.toIsPreBrownianReal.toL2 (dyadicGrid R m (i + 1)) -
              hB.toIsPreBrownianReal.toL2 (dyadicGrid R m i)) := by
        have hpart (j : ℕ) :
            hB.toIsPreBrownianReal.toL2 (dyadicGrid R k (j + 1)) -
              hB.toIsPreBrownianReal.toL2 (dyadicGrid R k j) =
              ∑ r ∈ Finset.range d,
                (hB.toIsPreBrownianReal.toL2 (dyadicGrid R m (j * d + r + 1)) -
                  hB.toIsPreBrownianReal.toL2 (dyadicGrid R m (j * d + r))) := by
          have ht := Finset.sum_range_sub
            (fun r ↦ hB.toIsPreBrownianReal.toL2 (dyadicGrid R m (j * d + r))) d
          rw [add_zero, show j * d + d = (j + 1) * d by ring, hτ_div j, hτ_div (j + 1)] at ht
          simpa [add_assoc] using ht.symm
        have hsplit : I_lp_seq k = ∑ i ∈ Finset.range (2 ^ m), f (dyadicGrid R k (i / d) : ℝ) •
            (hB.toIsPreBrownianReal.toL2 (dyadicGrid R m (i + 1)) -
              hB.toIsPreBrownianReal.toL2 (dyadicGrid R m i)) := by
          rw [hdvd, sum_range_mul_eq]; dsimp only [I_lp_seq]; simp_rw [hpart, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
          rw [mul_comm j d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (Finset.mem_range.mp hr),
            add_zero, mul_comm d j]
        rw [hsplit, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (sub_smul _ _ _).symm
      rw [dist_eq_norm, hdiff]
      have hsq_le : ‖∑ i ∈ Finset.range (2 ^ m),
            (f (dyadicGrid R m i : ℝ) - f (dyadicGrid R k (i / d) : ℝ)) •
              (hB.toIsPreBrownianReal.toL2 (dyadicGrid R m (i + 1)) -
                hB.toIsPreBrownianReal.toL2 (dyadicGrid R m i))‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        rw [norm_sq_sum_smul_toL2_sub hB.toIsPreBrownianReal (dyadicGrid_mono R m)]
        simp_rw [dyadicGrid_step_sub]
        calc ∑ i ∈ Finset.range (2 ^ m),
              (f (dyadicGrid R m i : ℝ) - f (dyadicGrid R k (i / d) : ℝ)) ^ 2 *
                ((R : ℝ) / (2 : ℝ) ^ m)
            ≤ ∑ _i ∈ Finset.range (2 ^ m),
                (ε / (2 * √(R : ℝ))) ^ 2 * ((R : ℝ) / (2 : ℝ) ^ m) := by
              refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hilt : i < 2 ^ m := Finset.mem_range.mp hi
              have hdiv_lt : i / d < 2 ^ k := (Nat.div_lt_iff_lt_mul hd_pos).mpr (hdvd ▸ hilt)
              have hfd : |f (dyadicGrid R m i : ℝ) - f (dyadicGrid R k (i / d) : ℝ)| ≤
                  ε / (2 * √(R : ℝ)) := by
                refine hK k hKk (dyadicGrid R m i : ℝ) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr
                    ((dyadicGrid_mono R m hilt.le).trans_eq (dyadicGrid_end R m))⟩
                  (dyadicGrid R k (i / d) : ℝ) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr
                    ((dyadicGrid_mono R k hdiv_lt.le).trans_eq (dyadicGrid_end R k))⟩ ?_
                have hdvdR : (2 : ℝ) ^ m = (2 : ℝ) ^ k * (d : ℝ) := by exact_mod_cast hdvd
                have hrem : (i : ℝ) = (d : ℝ) * (i / d : ℕ) + (i % d : ℕ) := by
                  exact_mod_cast (Nat.div_add_mod i d).symm
                have hdiff_x : (dyadicGrid R m i : ℝ) - (dyadicGrid R k (i / d) : ℝ) =
                    ((i % d : ℕ) : ℝ) * (R : ℝ) / (2 : ℝ) ^ m := by
                  dsimp [dyadicGrid]; push_cast; rw [hrem, hdvdR]; field_simp; ring
                rw [hdiff_x, abs_of_nonneg (by positivity), hdvdR,
                  div_le_div_iff₀ (by positivity) (by positivity)]
                have hmod_le : ((i % d : ℕ) : ℝ) ≤ (d : ℝ) := by
                  exact_mod_cast (Nat.mod_lt i hd_pos).le
                nlinarith [mul_le_mul_of_nonneg_right hmod_le hRR.le,
                  pow_pos (by norm_num : (0 : ℝ) < 2) k]
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hfd 2
          _ = (ε / 2) ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
              field_simp [hRR.ne', (Real.sqrt_pos.mpr hRR).ne']; nlinarith [Real.sq_sqrt hRR.le]
      nlinarith [norm_nonneg (∑ i ∈ Finset.range (2 ^ m),
        (f (dyadicGrid R m i : ℝ) - f (dyadicGrid R k (i / d) : ℝ)) •
          (hB.toIsPreBrownianReal.toL2 (dyadicGrid R m (i + 1)) -
            hB.toIsPreBrownianReal.toL2 (dyadicGrid R m i)))]
    refine ⟨K, fun m hm k hk ↦ ?_⟩
    rcases le_total k m with hkm | hmk
    · exact hle_dist k m hk hkm
    · rw [dist_comm]; exact hle_dist m k hm hmk
  obtain ⟨I_lp, hI_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨I_lp, hI_tend, ?_, fun t ↦ ?_⟩
  · refine tendsto_nhds_unique ((hI_tend.norm).pow 2) ?_
    have hlim := tendsto_dyadic_step_min_integral (hf.pow 2) R R
    rw [min_self] at hlim
    refine hlim.congr fun k ↦ ?_
    rw [norm_sq_sum_smul_toL2_sub hB.toIsPreBrownianReal (dyadicGrid_mono R k)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < 2 ^ k := Finset.mem_range.mp hj
    rw [min_eq_left ((dyadicGrid_mono R k hjlt).trans_eq (dyadicGrid_end R k)),
      min_eq_left ((dyadicGrid_mono R k hjlt.le).trans_eq (dyadicGrid_end R k))]; rfl
  · refine tendsto_nhds_unique
      ((Continuous.tendsto (continuous_id.inner continuous_const) I_lp).comp hI_tend)
      ((tendsto_dyadic_step_min_integral hf R t).congr fun k ↦ ?_)
    dsimp only [Function.comp_apply, id_eq, I_lp_seq]; rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, conj_trivial, inner_sub_left, hB.toIsPreBrownianReal.inner_toL2,
      hB.toIsPreBrownianReal.inner_toL2]

/-- **General Cameron–Martin–Girsanov theorem for continuous deterministic drift**: for any
Brownian motion `B` under `P`, continuous `f : ℝ → ℝ`, and horizon `R : ℝ≥0`, there exists a
strictly positive measurable density `L` with `E[L] = 1` and `E[L²] = exp (∫_0^R f(s)² ds)` such
that under `P.withDensity (ENNReal.ofReal ∘ L)`, the shifted process
`t ↦ B_t - ∫_0^{min t R} f(s) ds` is a standard Brownian motion. -/
theorem IsBrownianReal.exists_cameronMartin_density (hB : IsBrownianReal B P)
    {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ≥0) :
    ∃ L : Ω → ℝ, Measurable L ∧ (∀ ω, 0 < L ω) ∧
      Integrable L P ∧ (∫ ω, L ω ∂P = 1) ∧
      Integrable (fun ω ↦ L ω ^ 2) P ∧
      (∫ ω, L ω ^ 2 ∂P = exp (∫ s in (0 : ℝ)..(R : ℝ), f s ^ 2)) ∧
      IsBrownianReal (fun t ω ↦ B t ω - ∫ s in (0 : ℝ)..((min t R : ℝ≥0) : ℝ), f s)
        (P.withDensity (fun ω ↦ ENNReal.ofReal (L ω))) := by
  obtain ⟨I_lp, hI_tend, hnorm_sq, hcov⟩ := exists_wienerIntegralL2 hB hf R
  have hg : Continuous (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0).comp
      NNReal.continuous_coe
  have hres := isBrownianReal_withDensity_of_L2_approx hB hg (I_lp := I_lp)
    (I_seq := fun k ω ↦ ∑ j ∈ Finset.range (2 ^ k),
      f (dyadicGrid R k j : ℝ) * (B (dyadicGrid R k (j + 1)) ω - B (dyadicGrid R k j) ω))
    (fun k ↦ (grid_sum_approx_and_toLp hB.toIsPreBrownianReal (dyadicGrid R k)
      (fun j ↦ f (dyadicGrid R k j : ℝ)) (2 ^ k)).1)
    (hI_tend.congr fun k ↦ ((grid_sum_approx_and_toLp hB.toIsPreBrownianReal (dyadicGrid R k)
      (fun j ↦ f (dyadicGrid R k j : ℝ)) (2 ^ k)).2 _).symm)
    hcov
  rw [hnorm_sq] at hres; exact ⟨_, hres⟩

private lemma parabolicDriftDensity_cameronMartin_core (hB : IsBrownianReal B P)
    (R : ℝ≥0) (lam : ℝ) :
    Integrable (parabolicDriftDensity R lam B) P ∧
      (∫ ω, parabolicDriftDensity R lam B ω ∂P = 1) ∧
      Integrable (fun ω ↦ parabolicDriftDensity R lam B ω ^ 2) P ∧
      (∫ ω, parabolicDriftDensity R lam B ω ^ 2 ∂P = exp (parabolicDriftEnergy R lam)) ∧
      IsBrownianReal (fun t ω ↦ B t ω - (((min t R : ℝ≥0) : ℝ) ^ 2 / 2 - lam * (min t R : ℝ≥0)))
        (P.withDensity (fun ω ↦ ENNReal.ofReal (parabolicDriftDensity R lam B ω))) := by
  let f : ℝ → ℝ := fun s ↦ s - lam
  obtain ⟨I_lp, hI_tend, hnorm_sq, hcov⟩ :=
    exists_wienerIntegralL2 hB (by fun_prop : Continuous f) R
  let J_lp : Lp ℝ 2 P := ∫ u in (0 : ℝ)..(R : ℝ), hB.toIsPreBrownianReal.toL2 u.toNNReal
  let I_parab : Lp ℝ 2 P := ((R : ℝ) - lam) • hB.toIsPreBrownianReal.toL2 R - J_lp
  have hI_eq : I_lp = I_parab := by
    have h0_lp : hB.toIsPreBrownianReal.toL2 0 = 0 := Lp.ext <| by
      filter_upwards [hB.toIsPreBrownianReal.coeFn_toL2 0, hB.eval_zero_ae_eq_zero,
        Lp.coeFn_zero ℝ 2 P] with ω h1 h2 h3; rw [h1, h2, h3]; rfl
    have hsbp (k : ℕ) :
        (∑ j ∈ Finset.range (2 ^ k), ((dyadicGrid R k j : ℝ) - lam) •
          (hB.toIsPreBrownianReal.toL2 (dyadicGrid R k (j + 1)) -
            hB.toIsPreBrownianReal.toL2 (dyadicGrid R k j))) =
        I_parab - (((R : ℝ) / (2 : ℝ) ^ k) • hB.toIsPreBrownianReal.toL2 R) -
          ∑ j ∈ Finset.range (2 ^ k),
            hB.toIsPreBrownianReal.leftRiemannError (dyadicGrid R k j)
              (dyadicGrid R k (j + 1)) := by
      have hτ0 : dyadicGrid R k 0 = 0 := by simp [dyadicGrid]
      have hsum_err := hB.toIsPreBrownianReal.sum_leftRiemannError_eq (dyadicGrid R k) (2 ^ k)
      rw [hτ0, dyadicGrid_end, NNReal.coe_zero] at hsum_err
      have htelesc := Finset.sum_range_sub (fun j ↦ ((dyadicGrid R k j : ℝ) - lam) •
        hB.toIsPreBrownianReal.toL2 (dyadicGrid R k j)) (2 ^ k)
      rw [dyadicGrid_end, hτ0, h0_lp, smul_zero, sub_zero] at htelesc
      have hshift := Finset.sum_range_sub
        (fun j ↦ ((R : ℝ) / (2 : ℝ) ^ k) • hB.toIsPreBrownianReal.toL2 (dyadicGrid R k j)) (2 ^ k)
      rw [dyadicGrid_end, hτ0, h0_lp, smul_zero, sub_zero, Finset.sum_sub_distrib] at hshift
      have hterm : (∑ j ∈ Finset.range (2 ^ k), ((dyadicGrid R k j : ℝ) - lam) •
            (hB.toIsPreBrownianReal.toL2 (dyadicGrid R k (j + 1)) -
              hB.toIsPreBrownianReal.toL2 (dyadicGrid R k j))) =
          (∑ j ∈ Finset.range (2 ^ k),
            (((dyadicGrid R k (j + 1) : ℝ) - lam) •
                hB.toIsPreBrownianReal.toL2 (dyadicGrid R k (j + 1)) -
             ((dyadicGrid R k j : ℝ) - lam) • hB.toIsPreBrownianReal.toL2 (dyadicGrid R k j))) -
          (∑ j ∈ Finset.range (2 ^ k),
            ((R : ℝ) / (2 : ℝ) ^ k) • hB.toIsPreBrownianReal.toL2 (dyadicGrid R k (j + 1))) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_sub, show ((dyadicGrid R k j : ℝ) - lam) =
          ((dyadicGrid R k (j + 1) : ℝ) - lam) - (R : ℝ) / (2 : ℝ) ^ k by
          linarith [dyadicGrid_step_sub R k j], sub_smul, sub_right_comm]
      rw [hterm, htelesc, eq_add_of_sub_eq hshift, hsum_err]
      simp_rw [dyadicGrid_step_sub]; dsimp only [I_parab, J_lp]; abel
    have hdiv : Tendsto (fun k : ℕ ↦ (R : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have hterm2 := hB.toIsPreBrownianReal.tendsto_sum_leftRiemannError_zero
      (t := dyadicGrid R) (n := fun k ↦ 2 ^ k) (δ := fun k ↦ (R : ℝ) / (2 : ℝ) ^ k)
      (fun k ↦ (dyadicGrid_mono R k).monotoneOn _) (T := R) (fun k ↦ (dyadicGrid_end R k).le)
      (fun k j _ ↦ le_of_eq (dyadicGrid_step_sub R k j)) hdiv
    refine tendsto_nhds_unique hI_tend ?_
    exact (by simpa using (tendsto_const_nhds.sub
      (hdiv.smul_const (hB.toIsPreBrownianReal.toL2 R))).sub hterm2 : Tendsto _ atTop (𝓝 I_parab)
      ).congr fun k ↦ (hsbp k).symm
  have hg_eq (t : ℝ≥0) : (∫ s in (0 : ℝ)..(t : ℝ), f s) = (t : ℝ) ^ 2 / 2 - lam * (t : ℝ) := by
    dsimp [f]
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun s : ℝ ↦ s).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
    simp; ring
  have hres := isBrownianReal_withDensity_of_L2_approx hB
    (g := fun t : ℝ≥0 ↦ (t : ℝ) ^ 2 / 2 - lam * t) (by fun_prop) (I_lp := I_lp)
    (I_seq := fun k ω ↦ ∑ j ∈ Finset.range (2 ^ k),
      f (dyadicGrid R k j : ℝ) * (B (dyadicGrid R k (j + 1)) ω - B (dyadicGrid R k j) ω))
    (fun k ↦ (grid_sum_approx_and_toLp hB.toIsPreBrownianReal (dyadicGrid R k)
      (fun j ↦ f (dyadicGrid R k j : ℝ)) (2 ^ k)).1)
    (hI_tend.congr fun k ↦ ((grid_sum_approx_and_toLp hB.toIsPreBrownianReal (dyadicGrid R k)
      (fun j ↦ f (dyadicGrid R k j : ℝ)) (2 ^ k)).2 _).symm)
    (fun t ↦ (hcov t).trans (hg_eq (min t R)))
  rw [hnorm_sq, show (∫ s in (0 : ℝ)..(R : ℝ), f s ^ 2) = parabolicDriftEnergy R lam from
    integral_sq_sub_eq_parabolicDriftEnergy R lam] at hres
  have hL_ae : (fun ω ↦ exp ((Lp.aestronglyMeasurable I_lp).mk I_lp ω -
        parabolicDriftEnergy R lam / 2)) =ᵐ[P] parabolicDriftDensity R lam B := by
    have hae_sub : ⇑I_lp =ᵐ[P] fun ω ↦ ((R : ℝ) - lam) * B R ω - integratedBrownian B R ω := by
      rw [hI_eq]
      filter_upwards [Lp.coeFn_sub (((R : ℝ) - lam) • hB.toIsPreBrownianReal.toL2 R) J_lp,
        Lp.coeFn_smul ((R : ℝ) - lam) (hB.toIsPreBrownianReal.toL2 R),
        hB.toIsPreBrownianReal.coeFn_toL2 R, hB.integratedBrownian_ae_eq_toL2_integral R]
        with ω h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
    filter_upwards [(Lp.aestronglyMeasurable I_lp).ae_eq_mk, hae_sub] with ω hmk hsub
    rw [parabolicDriftDensity_def, ← hmk, hsub]
  have hwd : P.withDensity (fun ω ↦ ENNReal.ofReal
        (exp ((Lp.aestronglyMeasurable I_lp).mk I_lp ω - parabolicDriftEnergy R lam / 2))) =
      P.withDensity (fun ω ↦ ENNReal.ofReal (parabolicDriftDensity R lam B ω)) :=
    withDensity_congr_ae (hL_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  refine ⟨hres.2.2.1.congr hL_ae, (integral_congr_ae hL_ae).symm.trans hres.2.2.2.1,
    hres.2.2.2.2.1.congr (hL_ae.mono fun _ h ↦ congrArg (· ^ 2) h),
    (integral_congr_ae (hL_ae.mono fun _ h ↦ congrArg (· ^ 2) h)).symm.trans hres.2.2.2.2.2.1, ?_⟩
  have hbm := hres.2.2.2.2.2.2; rwa [hwd] at hbm

/-- **Unit expectation of the parabolic-drift Cameron–Martin density**: `E[L(R, λ, B)] = 1`. -/
theorem IsBrownianReal.integral_parabolicDriftDensity (hB : IsBrownianReal B P)
    (R : ℝ≥0) (lam : ℝ) :
    ∫ ω, parabolicDriftDensity R lam B ω ∂P = 1 :=
  (parabolicDriftDensity_cameronMartin_core hB R lam).2.1

/-- **Exact second moment of the parabolic-drift Cameron–Martin density**:
`E[L(R, λ, B)²] = exp (parabolicDriftEnergy R lam)`. -/
theorem IsBrownianReal.integral_sq_parabolicDriftDensity (hB : IsBrownianReal B P)
    (R : ℝ≥0) (lam : ℝ) :
    ∫ ω, parabolicDriftDensity R lam B ω ^ 2 ∂P = exp (parabolicDriftEnergy R lam) :=
  (parabolicDriftDensity_cameronMartin_core hB R lam).2.2.2.1

/-- **Cameron–Martin–Girsanov theorem for parabolic drift**: under
`P.withDensity (ENNReal.ofReal ∘ parabolicDriftDensity R lam B)`, the shifted process
`t ↦ B_t - ((min t R)² / 2 - λ min t R)` is a standard Brownian motion. -/
theorem IsBrownianReal.isBrownianReal_sub_parabolicDrift_withDensity (hB : IsBrownianReal B P)
    (R : ℝ≥0) (lam : ℝ) :
    IsBrownianReal (fun t ω ↦ B t ω - (((min t R : ℝ≥0) : ℝ) ^ 2 / 2 - lam * (min t R : ℝ≥0)))
      (P.withDensity (fun ω ↦ ENNReal.ofReal (parabolicDriftDensity R lam B ω))) :=
  (parabolicDriftDensity_cameronMartin_core hB R lam).2.2.2.2

private lemma pathOnIcc_add_measure_eq_withDensity (hB : IsBrownianReal B P)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) {R : ℝ≥0} (hR : 0 < R)
    {L : Ω → ℝ} (hX_bm : IsBrownianReal (fun t ω ↦ B t ω - g (min t R))
      (P.withDensity (fun ω ↦ ENNReal.ofReal (L ω))))
    {A : Set C(unitInterval, ℝ)} (hA : MeasurableSet A) :
    P {ω | pathOnIcc R (fun t ω' ↦ B t ω' + g t) ω ∈ A} =
      (P.withDensity (fun ω ↦ ENNReal.ofReal (L ω))) {ω | pathOnIcc R B ω ∈ A} := by
  let Q : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (L ω))
  let g_map : C(unitInterval, ℝ) :=
    ⟨fun u : unitInterval ↦ g (R * (u : ℝ).toNNReal),
      hg.comp (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtypeVal))⟩
  let shift : C(unitInterval, ℝ) → C(unitInterval, ℝ) := fun γ ↦ γ + g_map
  have hshift_cont : Continuous shift := continuous_id.add continuous_const
  have hlaw_X := hX_bm.hasLaw_pathOnIcc hR
  have hlaw_B := hB.hasLaw_pathOnIcc hR
  have h1 : ({ω | pathOnIcc R (fun t ω' ↦ B t ω' + g t) ω ∈ A} : Set Ω) =ᵐ[P]
      (pathOnIcc R B ⁻¹' (shift ⁻¹' A)) :=
    hB.cont.mono fun ω hω ↦ by
      simp only [mem_ofPred_eq, mem_preimage, pathOnIcc_add_of_continuous hg hω]; exact Iff.rfl
  have h2 : ({ω | pathOnIcc R B ω ∈ A} : Set Ω) =ᵐ[Q]
      (pathOnIcc R (fun t ω' ↦ B t ω' - g (min t R)) ⁻¹' (shift ⁻¹' A)) := by
    filter_upwards [(withDensity_absolutelyContinuous P _).ae_le hB.cont] with ω hω
    have hEq : pathOnIcc R B ω = shift (pathOnIcc R (fun t ω' ↦ B t ω' - g (min t R)) ω) := by
      ext u
      have hu1 : (u : ℝ).toNNReal ≤ 1 := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ u.property.1]; exact u.property.2
      have hle : R * (u : ℝ).toNNReal ≤ R := by
        simpa using mul_le_mul_of_nonneg_left hu1 R.val_nonneg
      simp only [shift, add_apply, g_map, ContinuousMap.coe_mk,
        pathOnIcc_apply_of_continuous hω,
        pathOnIcc_apply_of_continuous (B := fun t ω' ↦ B t ω' - g (min t R))
          (hω.sub (hg.comp (continuous_id.min continuous_const))),
        min_eq_left hle, sub_add_cancel]
    simp only [mem_preimage, ← hEq]
  rw [measure_congr h1, measure_congr h2,
    ← Measure.map_apply_of_aemeasurable hlaw_B.aemeasurable (hshift_cont.measurable hA),
    ← Measure.map_apply_of_aemeasurable hlaw_X.aemeasurable (hshift_cont.measurable hA),
    hlaw_B.map_eq, hlaw_X.map_eq]

/-- **Cameron–Martin path-space null-set equivalence on `[0, R]`**: for any continuous `f : ℝ → ℝ`,
`R > 0`, and Borel measurable path event `A ⊆ C(unitInterval, ℝ)`, shifting `B` by
`g(t) = ∫_0^t f(s) ds` preserves null events. -/
theorem IsBrownianReal.cameronMartin_null_iff (hB : IsBrownianReal B P)
    {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ≥0} (hR : 0 < R)
    {A : Set C(unitInterval, ℝ)} (hA : MeasurableSet A) :
    P {ω | pathOnIcc R (fun t ω' ↦ B t ω' + ∫ s in (0 : ℝ)..(t : ℝ), f s) ω ∈ A} = 0 ↔
      P {ω | pathOnIcc R B ω ∈ A} = 0 := by
  obtain ⟨L, hL_meas, hL_pos, _, _, _, _, hX_bm⟩ := hB.exists_cameronMartin_density hf R
  have hQP := withDensity_absolutelyContinuous P (fun ω ↦ ENNReal.ofReal (L ω))
  have hPQ := withDensity_absolutelyContinuous' (μ := P) hL_meas.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun ω ↦ (ENNReal.ofReal_pos.mpr (hL_pos ω)).ne')
  have hg : Continuous (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0).comp
      NNReal.continuous_coe
  rw [pathOnIcc_add_measure_eq_withDensity hB hg hR hX_bm hA]
  exact ⟨fun hQ0 ↦ hPQ hQ0, fun hP0 ↦ hQP hP0⟩

private lemma sInf_add_drift_eq_pathOnIcc {R : ℝ≥0} (hR : 0 < R) {g : ℝ≥0 → ℝ} (hg : Continuous g)
    {ω : Ω} (hω : Continuous (B · ω)) (x : ℝ) :
    sInf ((fun s : ℝ≥0 ↦ x + B s ω + g s) '' Icc 0 R) =
      x + sInf (range (pathOnIcc R (fun t ω' ↦ B t ω' + g t) ω)) := by
  have himg : (fun s : ℝ≥0 ↦ x + B s ω + g s) '' Icc 0 R =
      (fun y ↦ x + y) '' ((fun s : ℝ≥0 ↦ B s ω + g s) '' Icc 0 R) := by
    ext y; simp [image_image, add_assoc]
  have hK : IsCompact ((fun s : ℝ≥0 ↦ B s ω + g s) '' Icc 0 R) :=
    isCompact_Icc.image_of_continuousOn (hω.add hg).continuousOn
  have hne : ((fun s : ℝ≥0 ↦ B s ω + g s) '' Icc 0 R).Nonempty :=
    (nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ R)).image _
  rw [himg, sInf_add_const_image hne hK.bddBelow,
    sInf_image_Icc_eq_pathOnIcc (B := fun t ω' ↦ B t ω' + g t) hR (hω.add hg)]

private lemma neg_sInf_pathOnIcc_eq_runningMax {R : ℝ≥0} (hR : 0 < R) {ω : Ω}
    (hω : Continuous (B · ω)) :
    -sInf (range (pathOnIcc R B ω)) = processRunningMax (fun t ω' ↦ -B t ω') R ω := by
  have himg : (fun t ↦ -B t ω) '' Icc 0 R = Neg.neg '' ((B · ω) '' Icc 0 R) := by
    ext y; simp [image_image]
  rw [← sInf_image_Icc_eq_pathOnIcc hR hω, processRunningMax_def, himg, neg_image_sSup_eq_neg_sInf]

/-- **Absence of atom at `0` under continuous drift**: for `R > 0`, `x : ℝ`, and continuous
`f : ℝ → ℝ`, the minimum `inf_{s ∈ [0, R]} (x + B_s + ∫_0^s f(u) du)` equals `0` with probability
`0`. -/
theorem IsBrownianReal.measure_sInf_add_drift_eq_zero (hB : IsBrownianReal B P)
    {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ≥0} (hR : 0 < R) (x : ℝ) :
    P {ω | sInf ((fun s : ℝ≥0 ↦ x + B s ω + ∫ u in (0 : ℝ)..(s : ℝ), f u) '' Icc 0 R) = 0} = 0 := by
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ u in (0 : ℝ)..(s : ℝ), f u
  have hg : Continuous g :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0).comp
      NNReal.continuous_coe
  let A : Set C(unitInterval, ℝ) := {γ | x + sInf (range γ) = 0}
  have hA : MeasurableSet A :=
    (isClosed_singleton.preimage (continuous_const.add continuous_pathInf)).measurableSet
  have hset_eq : {ω | sInf ((fun s : ℝ≥0 ↦ x + B s ω + g s) '' Icc 0 R) = 0} =ᵐ[P]
      {ω | pathOnIcc R (fun t ω' ↦ B t ω' + g t) ω ∈ A} :=
    hB.cont.mono fun ω hω ↦ by
      change sInf _ = 0 ↔ x + sInf _ = 0; rw [sInf_add_drift_eq_pathOnIcc hR hg hω x]
  rw [measure_congr hset_eq, hB.cameronMartin_null_iff hf hR hA]
  have hM_law := (⟨hB.toIsPreBrownianReal.neg, hB.cont.mono fun _ hω ↦ hω.neg⟩ :
    IsBrownianReal (fun t ω ↦ -B t ω) P).hasLaw_processRunningMax_foldedNormalMeasure hR
  have hset_B : {ω | pathOnIcc R B ω ∈ A} =ᵐ[P]
      processRunningMax (fun t ω' ↦ -B t ω') R ⁻¹' {x} :=
    hB.cont.mono fun ω hω ↦ by
      change x + sInf (range (pathOnIcc R B ω)) = 0 ↔
        processRunningMax (fun t ω' ↦ -B t ω') R ω = x
      rw [← neg_sInf_pathOnIcc_eq_runningMax hR hω]
      constructor <;> intro h <;> linarith
  rw [measure_congr hset_B, ← Measure.map_apply_of_aemeasurable hM_law.aemeasurable
    (measurableSet_singleton x), hM_law.map_eq,
    TauCeti.Probability.foldedNormalMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

/-- **Almost-sure immediate negative excursion under continuous drift**: for `R > 0` and
continuous `f : ℝ → ℝ`, `B_s + ∫_0^s f(u) du` attains strictly negative values on `[0, R]` almost
surely. -/
theorem IsBrownianReal.ae_exists_lt_zero_add_drift (hB : IsBrownianReal B P)
    {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ≥0} (hR : 0 < R) :
    ∀ᵐ ω ∂P, ∃ s ∈ Icc 0 R, B s ω + ∫ u in (0 : ℝ)..(s : ℝ), f u < 0 := by
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ u in (0 : ℝ)..(s : ℝ), f u
  have hg : Continuous g :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0).comp
      NNReal.continuous_coe
  let A : Set C(unitInterval, ℝ) := {γ | 0 ≤ sInf (range γ)}
  have hA : MeasurableSet A := (isClosed_Ici.preimage continuous_pathInf).measurableSet
  have hP0 : P {ω | pathOnIcc R B ω ∈ A} = 0 := by
    refine measure_mono_null (t := {ω | ¬ (Continuous (B · ω) ∧ ∃ s ∈ Icc 0 R, B s ω < 0)}) ?_ ?_
    · intro ω hω ⟨hcont, s, hs, hlt⟩
      have hinf : sInf (range (pathOnIcc R B ω)) ≤ B s ω := by
        rw [← sInf_image_Icc_eq_pathOnIcc hR hcont]
        exact csInf_le (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddBelow
          ⟨s, hs, rfl⟩
      exact hlt.not_ge (hω.trans hinf)
    · rw [ae_iff.mp (hB.cont.and (hB.toIsPreBrownianReal.ae_forall_infinite_pos_and_neg_Icc.mono
        fun ω hω ↦ by obtain ⟨s, hs, hlt⟩ := (hω R hR).2.nonempty; exact ⟨s, hs, hlt⟩))]
  have hPg0 : ∀ᵐ ω ∂P, pathOnIcc R (fun t ω' ↦ B t ω' + g t) ω ∉ A := by
    rw [ae_iff]; simpa using (hB.cameronMartin_null_iff hf hR hA).mpr hP0
  filter_upwards [hB.cont, hPg0] with ω hω hnotA
  have hlt : sInf ((fun s : ℝ≥0 ↦ B s ω + g s) '' Icc 0 R) < 0 := by
    rw [sInf_image_Icc_eq_pathOnIcc (B := fun t ω' ↦ B t ω' + g t) hR (hω.add hg)]
    exact lt_of_not_ge hnotA
  have hK : IsCompact ((fun s : ℝ≥0 ↦ B s ω + g s) '' Icc 0 R) :=
    isCompact_Icc.image_of_continuousOn (hω.add hg).continuousOn
  obtain ⟨s, hs, hs_eq⟩ := hK.sInf_mem ((nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ R)).image _)
  exact ⟨s, hs, hs_eq.trans_lt hlt⟩

/-- **Quantitative Cauchy–Schwarz anti-concentration for the parabolic-drift Brownian infimum**:
for `R > 0`, `x, λ : ℝ`, and `k ≥ 0`,
`P(inf_{s ∈ [0, R]} (x + B_s - λ s + s²/2) ∈ [-k, k])` is at most
`min 1 (exp (J_R(λ)/2) √(2 k √(2/(π R))))`. -/
theorem IsBrownianReal.measureReal_sInf_parabolic_mem_Icc_le (hB : IsBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) (x lam : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    P.real {ω | sInf ((fun s : ℝ≥0 ↦ x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2) '' Icc 0 R) ∈
        Icc (-k) k} ≤
      min 1 (exp (parabolicDriftEnergy R lam / 2) * √(2 * k * √(2 / (π * (R : ℝ))))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine le_min measureReal_le_one ?_
  let g : ℝ≥0 → ℝ := fun s ↦ (s : ℝ) ^ 2 / 2 - lam * (s : ℝ)
  have hg : Continuous g := by fun_prop
  let A : Set C(unitInterval, ℝ) := {γ | x + sInf (range γ) ∈ Icc (-k) k}
  have hA : MeasurableSet A :=
    (isClosed_Icc.preimage (continuous_const.add continuous_pathInf)).measurableSet
  have hcore := parabolicDriftDensity_cameronMartin_core hB R lam
  let L := parabolicDriftDensity R lam B
  have hset_eq :
      {ω | sInf ((fun s : ℝ≥0 ↦ x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2) '' Icc 0 R) ∈
          Icc (-k) k} =ᵐ[P] {ω | pathOnIcc R (fun t ω' ↦ B t ω' + g t) ω ∈ A} :=
    hB.cont.mono fun ω hω ↦ by
      have hfn : (fun s : ℝ≥0 ↦ x + B s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2) =
          fun s : ℝ≥0 ↦ x + B s ω + g s := funext fun s ↦ by dsimp [g]; ring
      change sInf _ ∈ Icc (-k) k ↔ x + sInf _ ∈ Icc (-k) k
      rw [hfn, sInf_add_drift_eq_pathOnIcc hR hg hω x]
  rw [measureReal_congr hset_eq, measureReal_def,
    pathOnIcc_add_measure_eq_withDensity hB hg hR hcore.2.2.2.2 hA]
  let E : Set Ω := {ω | pathOnIcc R B ω ∈ A}
  have hL_mem2 : MemLp L 2 P := (memLp_two_iff_integrable_sq hcore.1.aestronglyMeasurable).mpr
    hcore.2.2.1
  have hE_null : NullMeasurableSet E P := (hB.hasLaw_pathOnIcc hR).aemeasurable.nullMeasurable hA
  have hE_mem2 : MemLp (E.indicator (fun _ ↦ (1 : ℝ))) 2 P :=
    MemLp.of_bound
      ((((measurable_const (a := (1 : ℝ))).indicator hA).comp_aemeasurable
        (hB.hasLaw_pathOnIcc hR).aemeasurable).congr
        (Eventually.of_forall fun ω ↦ by by_cases hω : pathOnIcc R B ω ∈ A <;> simp [E, hω])
      ).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω])
  have hL_nn : ∀ ω, 0 ≤ L ω := fun ω ↦ (parabolicDriftDensity_pos R lam B ω).le
  have hQ_toReal : ((P.withDensity (fun ω ↦ ENNReal.ofReal (L ω))) E).toReal =
      ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω * L ω ∂P := by
    rw [withDensity_apply' _ E, ← lintegral_indicator₀ hE_null,
      show (fun ω ↦ E.indicator (fun ω' ↦ ENNReal.ofReal (L ω')) ω) =
        fun ω ↦ ENNReal.ofReal (E.indicator (fun _ ↦ (1 : ℝ)) ω * L ω) by
        ext ω; by_cases hω : ω ∈ E <;> simp [hω],
      ← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * L ω)
        (hE_mem2.integrable_mul hL_mem2)
        (Eventually.of_forall fun ω ↦
          mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hL_nn ω)),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦
        mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hL_nn ω))]
  rw [hQ_toReal]
  have hcs : ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω * L ω ∂P ≤
      √(∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ^ 2 ∂P) * √(∫ ω, L ω ^ 2 ∂P) := by
    have h1 : ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω * L ω ∂P =
        ⟪hE_mem2.toLp _, hL_mem2.toLp _⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (by
        filter_upwards [MemLp.coeFn_toLp hE_mem2, MemLp.coeFn_toLp hL_mem2] with ω h1 h2
        simp [h1, h2, mul_comm])
    have hnorm {f : Ω → ℝ} (hf : MemLp f 2 P) : ‖hf.toLp f‖ = √(∫ ω, f ω ^ 2 ∂P) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; exact integral_congr_ae ((MemLp.coeFn_toLp hf).mono fun ω hω ↦ by simp [hω, sq])
    rw [h1, ← hnorm hE_mem2, ← hnorm hL_mem2]; exact real_inner_le_norm _ _
  have hE_sq : ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ^ 2 ∂P = P.real E := by
    have hsq_eq : (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω ^ 2) =ᵐ[P]
        (toMeasurable P E).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hE_null.toMeasurable_ae_eq] with ω hω
      have hiff : ω ∈ toMeasurable P E ↔ ω ∈ E := by simpa using hω
      by_cases h : ω ∈ E <;> simp [h, hiff]
    rw [integral_congr_ae hsq_eq, integral_indicator_const _ (measurableSet_toMeasurable P E),
      smul_eq_mul, mul_one, measureReal_def, measure_toMeasurable, ← measureReal_def]
  have hPE_le : P.real E ≤ 2 * k * √(2 / (π * (R : ℝ))) := by
    have hM_law := (⟨hB.toIsPreBrownianReal.neg, hB.cont.mono fun _ hω ↦ hω.neg⟩ :
      IsBrownianReal (fun t ω ↦ -B t ω) P).hasLaw_processRunningMax_foldedNormalMeasure hR
    have hE_eq : E =ᵐ[P]
        processRunningMax (fun t ω' ↦ -B t ω') R ⁻¹' Icc (x - k) (x + k) :=
      hB.cont.mono fun ω hω ↦ by
        change x + sInf (range (pathOnIcc R B ω)) ∈ Icc (-k) k ↔
          processRunningMax (fun t ω' ↦ -B t ω') R ω ∈ Icc (x - k) (x + k)
        rw [← neg_sInf_pathOnIcc_eq_runningMax hR hω]
        simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [measureReal_congr hE_eq, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hM_law.aemeasurable measurableSet_Icc, hM_law.map_eq,
      TauCeti.Probability.foldedNormalMeasure_of_scale_pos
        (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hR)),
      show (√(R : ℝ) ^ 2).toNNReal = R by
        ext
        rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sq_sqrt (NNReal.coe_nonneg R)],
      Measure.map_apply continuous_abs.measurable measurableSet_Icc]
    have hsub : (|·| : ℝ → ℝ) ⁻¹' Icc (x - k) (x + k) ⊆
        Icc (x - k) (x + k) ∪ Icc (-(x + k)) (-(x - k)) := fun y hy ↦ by
      rcases le_total 0 y with h0 | h0
      · left; rwa [mem_preimage, abs_of_nonneg h0] at hy
      · right
        rw [mem_preimage, abs_of_nonpos h0] at hy
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hIcc_le (a b : ℝ) (hab : a ≤ b) :
        (gaussianReal 0 R).real (Icc a b) ≤ (b - a) * (√(2 * π * (R : ℝ)))⁻¹ := by
      rw [measureReal_def, gaussianReal_apply_eq_integral 0 hR.ne',
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
      calc ∫ t in Icc a b, gaussianPDFReal 0 R t
          ≤ ∫ _ in Icc a b, (√(2 * π * (R : ℝ)))⁻¹ :=
            setIntegral_mono_on (integrable_gaussianPDFReal 0 R).integrableOn
              (integrableOn_const (by simp)) measurableSet_Icc fun t _ ↦ by
                rw [gaussianPDFReal_def]
                exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
                  (exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity))
        _ = (b - a) * (√(2 * π * (R : ℝ)))⁻¹ := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have hRR : 0 < (R : ℝ) := NNReal.coe_pos.mpr hR
    have hsq : 2 * (√(2 * π * (R : ℝ)))⁻¹ = √(2 / (π * (R : ℝ))) := by
      rw [Real.sqrt_div (by positivity),
        show 2 * π * (R : ℝ) = 2 * (π * (R : ℝ)) by ring, Real.sqrt_mul (by norm_num),
        mul_inv, ← mul_assoc, ← div_eq_mul_inv, eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne']
      calc 2 * (√2)⁻¹ * (√(π * (R : ℝ)))⁻¹ * √(π * (R : ℝ))
          = 2 * (√2)⁻¹ := by
            rw [mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_one]
        _ = (√2 * √2) * (√2)⁻¹ := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = √2 := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', mul_one]
    calc ((gaussianReal 0 R) ((|·| : ℝ → ℝ) ⁻¹' Icc (x - k) (x + k))).toReal
        ≤ (gaussianReal 0 R).real (Icc (x - k) (x + k) ∪ Icc (-(x + k)) (-(x - k))) :=
          measureReal_mono hsub
      _ ≤ (gaussianReal 0 R).real (Icc (x - k) (x + k)) +
            (gaussianReal 0 R).real (Icc (-(x + k)) (-(x - k))) := measureReal_union_le _ _
      _ ≤ ((x + k) - (x - k)) * (√(2 * π * (R : ℝ)))⁻¹ +
            (-(x - k) - -(x + k)) * (√(2 * π * (R : ℝ)))⁻¹ :=
          add_le_add (hIcc_le _ _ (by linarith)) (hIcc_le _ _ (by linarith))
      _ = 2 * k * √(2 / (π * (R : ℝ))) := by rw [← hsq]; ring
  calc ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω * L ω ∂P
      ≤ √(P.real E) * √(exp (parabolicDriftEnergy R lam)) := by
        rw [← hE_sq, ← hcore.2.2.2.1]; exact hcs
    _ = exp (parabolicDriftEnergy R lam / 2) * √(P.real E) := by rw [mul_comm, ← Real.exp_half]
    _ ≤ exp (parabolicDriftEnergy R lam / 2) * √(2 * k * √(2 / (π * (R : ℝ)))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPE_le) (exp_pos _).le

end CameronMartinMain

end ProbabilityTheory
