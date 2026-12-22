module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ConvSemigroup
public import PaperLib.Probability.LevyProcess.RealExponentialMoments
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Cardinality

/-!
# Real Lévy Process Convolution Semigroups, Triplets, and Exponential Moments

Establishes the correspondence between real càdlàg Lévy processes, their marginal convolution
semigroups, their canonical one-dimensional unit-ball Lévy triplets, and their characteristic and
cumulant-generating functions:

1. **Convolution semigroup and triplet scaling**
   (`ProbabilityTheory.IsLevyProcess.isConvSemigroup_map`,
   `ProbabilityTheory.RealLevyTriplet.smul`, `ProbabilityTheory.realLevyExponent_smul`,
   `ProbabilityTheory.realLevyCumulant_smul`).
2. **Marginal characteristic function and law** (`ProbabilityTheory.IsLevyProcess.realLevyTriplet`,
   `ProbabilityTheory.IsLevyProcess.charFun_map_eq`,
   `ProbabilityTheory.IsLevyProcess.map_eq_realLevyMeasure_smul`).
3. **Exponential-moment and cumulant formulas**
   (`ProbabilityTheory.IsLevyProcess.integrable_exp_mul_iff`,
   `ProbabilityTheory.IsLevyProcess.cgf_eq_mul_realLevyCumulant`,
   `ProbabilityTheory.realLevyCumulant_le_of_nonpos`), including the quadratic upper bound on
   positive cumulants for spectrally negative triplets.
4. **Threshold selection** (`ProbabilityTheory.exists_pos_measure_Ici_pos_and_singleton_zero`):
   existence of an atom-free positive truncation level with positive tail mass.

## Main declarations

* `ProbabilityTheory.IsLevyProcess.isConvSemigroup_map`,
  `ProbabilityTheory.RealLevyTriplet.smul`, `ProbabilityTheory.realLevyExponent_smul`,
  `ProbabilityTheory.realLevyCumulant_smul`.
* `ProbabilityTheory.IsLevyProcess.realLevyTriplet`,
  `ProbabilityTheory.IsLevyProcess.realLevyTriplet_def`,
  `ProbabilityTheory.IsLevyProcess.charFun_map_eq`,
  `ProbabilityTheory.IsLevyProcess.map_eq_realLevyMeasure_smul`.
* `ProbabilityTheory.IsLevyProcess.integrable_exp_mul_iff`,
  `ProbabilityTheory.IsLevyProcess.cgf_eq_mul_realLevyCumulant`,
  `ProbabilityTheory.realLevyCumulant_le_of_nonpos`,
  `ProbabilityTheory.exists_pos_measure_Ici_pos_and_singleton_zero`.

## References

* Martin Minchev, *On a moment determinacy conjecture of Bertoin and Yor*, arXiv:2607.00132
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section TripletAndSemigroup

/-- The marginal distributions `(t : ℝ≥0) ↦ P.map (ξ t)` of a càdlàg Lévy process form a
convolution semigroup on `ℝ≥0`. -/
theorem IsLevyProcess.isConvSemigroup_map {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} {ξ : ℝ → Ω → E} (hξ : IsLevyProcess P ξ) :
    IsConvSemigroup (fun t : ℝ≥0 ↦ P.map (ξ (t : ℝ))) := by
  have hprob := hξ.isProbabilityMeasure
  rw [isConvSemigroup_iff]
  refine ⟨?_, fun t ↦ (Measure.isProbabilityMeasure_map_iff
      (hξ.measurable_eval t.coe_nonneg).aemeasurable).mpr hprob, fun s t ↦ ?_⟩
  · rw [NNReal.coe_zero, show ξ 0 = fun _ ↦ 0 from funext hξ.zero_apply, Measure.map_const,
      measure_univ, one_smul]
  · have hind := hξ.hasIndepIncrements.indepFun_eval_sub (show (0 : ℝ≥0) ≤ s from bot_le)
      (show s ≤ s + t from le_self_add) hξ.isLevyProcessInProb.ae_zero
    have hm1 := hξ.measurable_eval s.coe_nonneg
    have hm2 := (hξ.measurable_eval (s + t).coe_nonneg).sub hm1
    have hlaw1 : HasLaw (ξ (s : ℝ)) (P.map (ξ (s : ℝ))) P := ⟨hm1.aemeasurable, rfl⟩
    have hlaw2 : HasLaw (fun ω ↦ ξ ((s + t : ℝ≥0) : ℝ) ω - ξ (s : ℝ) ω)
        (P.map (ξ (t : ℝ))) P :=
      ⟨hm2.aemeasurable, by
        simpa [NNReal.coe_add, add_sub_cancel_left] using
          hξ.map_sub_eq s.coe_nonneg (by simp : (s : ℝ) ≤ s + t)⟩
    have hadd := (hind.hasLaw_add hlaw1 hlaw2).map_eq
    rw [show ξ (s : ℝ) + (fun ω ↦ ξ ((s + t : ℝ≥0) : ℝ) ω - ξ (s : ℝ) ω) =
      ξ ((s + t : ℝ≥0) : ℝ) from funext fun _ ↦ add_sub_cancel _ _] at hadd
    simpa [NNReal.coe_add] using hadd

/-- Scale a real Lévy triplet `τ` by `t : ℝ≥0`. -/
def RealLevyTriplet.smul (τ : RealLevyTriplet) (t : ℝ≥0) : RealLevyTriplet where
  drift := (t : ℝ) * τ.drift
  var := (t : ℝ) * τ.var
  var_nonneg := mul_nonneg t.coe_nonneg τ.var_nonneg
  levyMeasure := (t : ℝ≥0∞) • τ.levyMeasure
  isLevyMeasure := τ.isLevyMeasure.smul t

/-- Defining drift of `RealLevyTriplet.smul`. -/
@[simp, grind =] theorem RealLevyTriplet.smul_drift (τ : RealLevyTriplet) (t : ℝ≥0) :
    (τ.smul t).drift = (t : ℝ) * τ.drift := (rfl)

/-- Defining variance of `RealLevyTriplet.smul`. -/
@[simp, grind =] theorem RealLevyTriplet.smul_var (τ : RealLevyTriplet) (t : ℝ≥0) :
    (τ.smul t).var = (t : ℝ) * τ.var := (rfl)

/-- Defining Lévy measure of `RealLevyTriplet.smul`. -/
@[simp, grind =] theorem RealLevyTriplet.smul_levyMeasure (τ : RealLevyTriplet) (t : ℝ≥0) :
    (τ.smul t).levyMeasure = (t : ℝ≥0∞) • τ.levyMeasure := (rfl)

/-- Scaling a real Lévy triplet by `t : ℝ≥0` scales its characteristic exponent by `(t : ℂ)`. -/
theorem realLevyExponent_smul (τ : RealLevyTriplet) (t : ℝ≥0) (u : ℝ) :
    realLevyExponent (τ.smul t) u = (t : ℂ) * realLevyExponent τ u := by
  simp only [realLevyExponent_def, RealLevyTriplet.smul_drift, RealLevyTriplet.smul_var,
    RealLevyTriplet.smul_levyMeasure, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul]
  push_cast; ring

/-- Scaling a real Lévy triplet by `t : ℝ≥0` scales its cumulant by `(t : ℝ)`. -/
theorem realLevyCumulant_smul (τ : RealLevyTriplet) (t : ℝ≥0) (p : ℝ) :
    realLevyCumulant (τ.smul t) p = (t : ℝ) * realLevyCumulant τ p := by
  simp only [realLevyCumulant_def, RealLevyTriplet.smul_drift, RealLevyTriplet.smul_var,
    RealLevyTriplet.smul_levyMeasure, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  ring

/-- The canonical real Lévy triplet associated to the time-1 marginal of a real càdlàg Lévy
process `ξ`. -/
def IsLevyProcess.realLevyTriplet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) : RealLevyTriplet :=
  RealLevyTriplet.ofInfinitelyDivisible (hξ.isConvSemigroup_map.isInfinitelyDivisible 1)

/-- Defining equation for `IsLevyProcess.realLevyTriplet`. -/
theorem IsLevyProcess.realLevyTriplet_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) :
    hξ.realLevyTriplet =
      RealLevyTriplet.ofInfinitelyDivisible (hξ.isConvSemigroup_map.isInfinitelyDivisible 1) :=
  (rfl)

private lemma charFun_map_realEquivEuc1 (μ : Measure ℝ) (u : ℝ) :
    charFun (μ.map realEquivEuc1) (realEquivEuc1 u) = charFun μ u := by
  rw [charFun_apply, charFun_apply, integral_map realEquivEuc1.continuous.measurable.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])

private lemma norm_cexp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

/-- Characteristic function of a real càdlàg Lévy process at any time `t ≥ 0`. -/
theorem IsLevyProcess.charFun_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    charFun (P.map (ξ t)) u =
      Complex.exp ((t : ℂ) * realLevyExponent hξ.realLevyTriplet u) := by
  have hprob := hξ.isProbabilityMeasure
  let σ := hξ.realLevyTriplet
  let S := hξ.isConvSemigroup_map
  have hμ1 : P.map (ξ 1) = realLevyMeasure σ := by
    simpa [σ, IsLevyProcess.realLevyTriplet_def] using
      RealLevyTriplet.ofInfinitelyDivisible_spec (S.isInfinitelyDivisible 1)
  have hE1 : (P.map (ξ 1)).map realEquivEuc1 = levyKhintchineSemigroup σ.toLevyTriplet 1 := by
    rw [hμ1, realLevyMeasure_def, Measure.map_map realEquivEuc1.continuous.measurable
      realEquivEuc1.symm.continuous.measurable]; simp
  have hid1 : IsInfinitelyDivisible ((P.map (ξ 1)).map realEquivEuc1) :=
    hE1 ▸ isInfinitelyDivisible_levyKhintchineSemigroup σ.toLevyTriplet 1
  have hlog : hid1.logCharFun = levyKhintchineExponent σ.toLevyTriplet :=
    (hid1.logCharFun_eq (continuous_levyKhintchineExponent σ.toLevyTriplet)
      (levyKhintchineExponent_zero σ.toLevyTriplet) fun v ↦ by
        rw [hE1, charFun_levyKhintchineSemigroup]; simp).symm
  have hdyad (k m : ℕ) :
      charFun (P.map (ξ ((m : ℝ) / (2 ^ k : ℝ)))) u =
        Complex.exp ((((m : ℝ) / (2 ^ k : ℝ)) : ℂ) * realLevyExponent σ u) := by
    let δ : ℝ≥0 := (2 ^ k : ℝ≥0)⁻¹
    have hSδ := S.scale δ
    have hpow2k : ((P.map (ξ (δ : ℝ))).map realEquivEuc1).convolutionPower (2 ^ k) =
        (P.map (ξ 1)).map realEquivEuc1 := by
      have hm1 : (P.map (ξ (δ : ℝ))).convolutionPower (2 ^ k) = P.map (ξ 1) := by
        simpa [δ, mul_inv_cancel₀ (by positivity : (2 ^ k : ℝ≥0) ≠ 0)] using
          (hSδ.natCast_eq_convolutionPower (2 ^ k)).symm
      rw [← hm1]
      exact (Measure.map_convolutionPower _ realEquivEuc1.toAddMonoidHom
        realEquivEuc1.continuous.measurable (2 ^ k)).symm
    have hroot := hid1.charFun_root_eq_exp_div (n := 2 ^ k) (by positivity) hpow2k
      (realEquivEuc1 u)
    rw [charFun_map_realEquivEuc1, hlog, ← realLevyExponent_eq_levyKhintchineExponent] at hroot
    have hm : P.map (ξ (((m : ℝ) / (2 ^ k : ℝ)))) =
        (P.map (ξ (δ : ℝ))).convolutionPower m := by
      simpa [δ, div_eq_mul_inv, mul_comm] using hSδ.natCast_eq_convolutionPower m
    rw [hm, Measure.charFun_convolutionPower, hroot, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have hcont : ContinuousOn (fun s : ℝ ↦ charFun (P.map (ξ s)) u) (Ici 0) := by
    intro s hs; rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    let δ : ℝ := ε / (4 * (|u| + 1))
    have hδ : 0 < δ := by positivity
    have hreal : Tendsto (fun r ↦ (P {ω | δ < ‖ξ r ω - ξ s ω‖}).toReal) (𝓝[Ici 0] s) (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (hξ.tendsto_measure_norm_sub_gt hs hδ)
    obtain ⟨η, hη, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hreal (ε / 4) (by positivity)
    refine ⟨η, hη, fun r hr hdist ↦ ?_⟩
    have hchar (v : ℝ) (hv : 0 ≤ v) :
        charFun (P.map (ξ v)) u = ∫ ω, Complex.exp ((ξ v ω * u : ℝ) * Complex.I) ∂P := by
      rw [charFun_apply, integral_map (hξ.measurable_eval hv).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [mul_comm])
    have hint (v : ℝ) (hv : 0 ≤ v) :
        Integrable (fun ω ↦ Complex.exp ((ξ v ω * u : ℝ) * Complex.I)) P :=
      Integrable.of_bound
        ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
            continuous_const)).measurable.comp (hξ.measurable_eval hv)).aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    rw [dist_eq_norm, hchar r hr, hchar s hs, ← integral_sub (hint r hr) (hint s hs)]
    let A : Set Ω := {ω | δ < ‖ξ r ω - ξ s ω‖}
    have hAm : MeasurableSet A :=
      measurableSet_lt measurable_const (((hξ.measurable_eval hr).sub (hξ.measurable_eval hs)).norm)
    let diff : Ω → ℝ := fun ω ↦
      ‖Complex.exp ((ξ r ω * u : ℝ) * Complex.I) -
        Complex.exp ((ξ s ω * u : ℝ) * Complex.I)‖
    have hdiff_int : Integrable diff P := ((hint r hr).sub (hint s hs)).norm
    have hA_le : ∫ ω in A, diff ω ∂P ≤ 2 * (P A).toReal := by
      have hb : ∫ ω in A, diff ω ∂P ≤ ∫ _ in A, (2 : ℝ) ∂P :=
        setIntegral_mono_on hdiff_int.integrableOn (integrableOn_const (by simp)) hAm fun ω _ ↦
          (norm_sub_le _ _).trans_eq (by simp only [Complex.norm_exp_ofReal_mul_I]; norm_num)
      simpa [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm] using hb
    have hAc_le : ∫ ω in Aᶜ, diff ω ∂P ≤ ε / 4 := by
      have hb : ∫ ω in Aᶜ, diff ω ∂P ≤ ∫ _ in Aᶜ, (ε / 4 : ℝ) ∂P := by
        refine setIntegral_mono_on hdiff_int.integrableOn (integrableOn_const (by simp))
          hAm.compl fun ω hω ↦ ?_
        have hleδ : |ξ r ω - ξ s ω| ≤ δ := by simpa [A, Real.norm_eq_abs] using not_lt.mp hω
        have h1 := (norm_cexp_I_mul_sub_le (ξ r ω * u) (ξ s ω * u)).trans_eq
          (by rw [← sub_mul, abs_mul])
        have h3 : δ * (|u| + 1) = ε / 4 := by
          dsimp only [δ]; field_simp [(by positivity : |u| + 1 ≠ 0)]
        exact h1.trans ((mul_le_mul hleδ (by linarith [abs_nonneg u]) (abs_nonneg u) hδ.le).trans_eq
          h3)
      have hAc_m : (P Aᶜ).toReal ≤ 1 := by
        simpa [measureReal_def] using measureReal_mono (Set.subset_univ Aᶜ) (μ := P)
      calc ∫ ω in Aᶜ, diff ω ∂P ≤ (P Aᶜ).toReal * (ε / 4) := by
            simpa [setIntegral_const, smul_eq_mul, measureReal_def] using hb
        _ ≤ 1 * (ε / 4) := by gcongr
        _ = ε / 4 := one_mul _
    have hPA : (P A).toReal < ε / 4 := by
      simpa [A, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hball hr hdist
    calc ‖∫ ω, (Complex.exp ((ξ r ω * u : ℝ) * Complex.I) -
            Complex.exp ((ξ s ω * u : ℝ) * Complex.I)) ∂P‖
        ≤ ∫ ω, diff ω ∂P := norm_integral_le_integral_norm _
      _ = (∫ ω in A, diff ω ∂P) + ∫ ω in Aᶜ, diff ω ∂P := (integral_add_compl hAm hdiff_int).symm
      _ < ε := by linarith
  let s (k : ℕ) : ℝ := (⌊(2 : ℝ) ^ k * t⌋₊ : ℝ) / (2 : ℝ) ^ k
  have hs_le (k : ℕ) : s k ≤ t := (div_le_iff₀ (by positivity)).mpr
    ((Nat.floor_le (mul_nonneg (pow_nonneg zero_le_two k) ht)).trans_eq (mul_comm _ _))
  have hs_lt (k : ℕ) : t - ((2 : ℝ) ^ k)⁻¹ < s k := by
    have hfl := Nat.lt_floor_add_one ((2 : ℝ) ^ k * t)
    have h1 : t < s k + ((2 : ℝ) ^ k)⁻¹ := by
      rw [show s k + ((2 : ℝ) ^ k)⁻¹ = ((⌊(2 : ℝ) ^ k * t⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k by
        simp only [s, add_div, one_div]]
      exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hs_lo : Tendsto (fun k : ℕ ↦ t - ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 t) := by
    have hsub := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ t) atTop (𝓝 t)).sub
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    rw [sub_zero] at hsub
    exact hsub
  have hs_tend_nhds : Tendsto s atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hs_lo tendsto_const_nhds
      (fun k ↦ (hs_lt k).le) hs_le
  exact tendsto_nhds_unique ((hcont t ht).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tend_nhds
        (.of_forall fun k ↦ div_nonneg (Nat.cast_nonneg _) (by positivity))))
    ((((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto
      t).comp hs_tend_nhds).congr fun k ↦ by
        simpa [s] using (hdyad k ⌊(2 : ℝ) ^ k * t⌋₊).symm)

/-- The time-`t` marginal law of a real càdlàg Lévy process is `realLevyMeasure` of its scaled
triplet. -/
theorem IsLevyProcess.map_eq_realLevyMeasure_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {t : ℝ} (ht : 0 ≤ t) :
    P.map (ξ t) = realLevyMeasure (hξ.realLevyTriplet.smul t.toNNReal) := by
  have hprob := hξ.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map (ξ t)) :=
    (Measure.isProbabilityMeasure_map_iff (hξ.measurable_eval ht).aemeasurable).mpr hprob
  refine realLevyMeasure_eq_of_charFun fun u ↦ ?_
  rw [hξ.charFun_map_eq ht u, realLevyExponent_smul, Real.coe_toNNReal t ht]

/-- Exponential-moment equivalence for any positive time `t > 0` of a real càdlàg Lévy process. -/
theorem IsLevyProcess.integrable_exp_mul_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {t : ℝ} (ht : 0 < t) (q : ℝ) :
    Integrable (fun ω ↦ Real.exp (q * ξ t ω)) P ↔
      IntegrableOn (fun x : ℝ ↦ Real.exp (q * x)) {x : ℝ | 1 < |x|}
        hξ.realLevyTriplet.levyMeasure := by
  have hcont : Continuous fun x : ℝ ↦ Real.exp (q * x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hmap : Integrable (fun ω ↦ Real.exp (q * ξ t ω)) P ↔
      Integrable (fun x : ℝ ↦ Real.exp (q * x)) (P.map (ξ t)) :=
    (integrable_map_measure hcont.aestronglyMeasurable
      (hξ.measurable_eval ht.le).aemeasurable).symm
  rw [hmap, hξ.map_eq_realLevyMeasure_smul ht.le, integrable_exp_mul_realLevyMeasure_iff,
    RealLevyTriplet.smul_levyMeasure, IntegrableOn, Measure.restrict_smul]
  exact integrable_smul_measure (by simpa [ENNReal.coe_eq_zero] using ht) ENNReal.coe_ne_top

/-- Cumulant-generating function formula `cgf (ξ t) P q = t * realLevyCumulant hξ.realLevyTriplet q`
for any `t ≥ 0` whenever `exp (q * ξ 1)` is `P`-integrable. -/
theorem IsLevyProcess.cgf_eq_mul_realLevyCumulant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {t : ℝ} (ht : 0 ≤ t) {q : ℝ}
    (hq : Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P) :
    cgf (ξ t) P q = t * realLevyCumulant hξ.realLevyTriplet q := by
  have hprob := hξ.isProbabilityMeasure
  have hon : IntegrableOn (fun x : ℝ ↦ Real.exp (q * x)) {x : ℝ | 1 < |x|}
      (hξ.realLevyTriplet.smul t.toNNReal).levyMeasure := by
    rw [RealLevyTriplet.smul_levyMeasure, IntegrableOn, Measure.restrict_smul]
    exact ((hξ.integrable_exp_mul_iff zero_lt_one q).mp hq).smul_measure ENNReal.coe_ne_top
  rw [cgf, ← mgf_id_map (hξ.measurable_eval ht).aemeasurable,
    hξ.map_eq_realLevyMeasure_smul ht, ← cgf, cgf_id_realLevyMeasure _ hon,
    realLevyCumulant_smul, Real.coe_toNNReal t ht]

private lemma exp_sub_one_sub_le_half_sq {u : ℝ} (hu : u ≤ 0) :
    Real.exp u - 1 - u ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun y ↦ y ^ 2 / 2 + 1 + y - Real.exp y
  have hanti : Antitone g := by
    refine antitone_of_deriv_nonpos (by fun_prop) fun y ↦ ?_
    have hderiv : HasDerivAt g (y + 1 - Real.exp y) y := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) y y := by
        have hpow := (hasDerivAt_pow 2 y).div_const 2
        simpa [show ((2 : ℕ) : ℝ) * y ^ (2 - 1) / 2 = y by norm_num] using hpow
      exact ((h1.add_const 1).fun_add (hasDerivAt_id y)).fun_sub (Real.hasDerivAt_exp y)
    rw [hderiv.deriv]
    linarith [Real.add_one_le_exp y]
  have h0 : g 0 ≤ g u := hanti hu
  dsimp only [g] at h0
  norm_num at h0
  linarith

/-- For a spectrally negative real Lévy triplet `τ` (`τ.levyMeasure (Set.Ioi 0) = 0`), the real
Lévy cumulant admits a quadratic upper bound `realLevyCumulant τ q ≤ C * q ^ 2` for all `q ≥ 1`. -/
theorem realLevyCumulant_le_of_nonpos (τ : RealLevyTriplet)
    (hnonpos : τ.levyMeasure (Set.Ioi 0) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → realLevyCumulant τ q ≤ C * q ^ 2 := by
  let I : ℝ := ∫ x : ℝ, min (1 : ℝ) (x ^ 2) ∂τ.levyMeasure
  have hmin_int : Integrable (fun x : ℝ ↦ min (1 : ℝ) (x ^ 2)) τ.levyMeasure := by
    simpa only [Real.norm_eq_abs, sq_abs] using τ.isLevyMeasure.integrable_min_one_norm_sq
  have hI_nonneg : 0 ≤ I := integral_nonneg fun x ↦ le_min zero_le_one (sq_nonneg x)
  refine ⟨|τ.drift| + τ.var / 2 + I / 2 + 1,
      by linarith [abs_nonneg τ.drift, τ.var_nonneg, hI_nonneg], fun q hq ↦ ?_⟩
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hq_le_sq : q ≤ q ^ 2 := by nlinarith
  have hker_int : Integrable (realLevyCumulantKernel q) τ.levyMeasure :=
    integrable_realLevyCumulantKernel_of_integrableOn τ.isLevyMeasure
      (integrableOn_exp_mul_of_nonpos τ hnonpos hq0)
  have hae : ∀ᵐ x ∂τ.levyMeasure, x ≤ 0 := by
    rw [ae_iff]
    simp_rw [not_le]
    exact hnonpos
  have hint_le : ∫ x, realLevyCumulantKernel q x ∂τ.levyMeasure ≤ (I / 2) * q ^ 2 := by
    have hpt : ∀ᵐ x ∂τ.levyMeasure,
        realLevyCumulantKernel q x ≤ (1 / 2 * q ^ 2) * min (1 : ℝ) (x ^ 2) := by
      filter_upwards [hae] with x hx
      have hmin_nn : 0 ≤ min (1 : ℝ) (x ^ 2) := le_min zero_le_one (sq_nonneg x)
      by_cases hx1 : |x| ≤ 1
      · have hxsq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
        rw [realLevyCumulantKernel_def, Set.indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ 1} from hx1),
          id_eq, min_eq_right hxsq]
        exact (exp_sub_one_sub_le_half_sq (mul_nonpos_of_nonneg_of_nonpos hq0 hx)).trans_eq
          (by ring)
      · rw [realLevyCumulantKernel_def, Set.indicator_of_notMem hx1, mul_zero, sub_zero]
        have hexp : Real.exp (q * x) - 1 ≤ 0 :=
          sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq0 hx))
        exact hexp.trans (mul_nonneg (by positivity) hmin_nn)
    have hmono := integral_mono_ae hker_int (hmin_int.const_mul (1 / 2 * q ^ 2)) hpt
    rw [integral_const_mul] at hmono
    exact hmono.trans_eq (by dsimp only [I]; ring)
  have hdrift : τ.drift * q ≤ |τ.drift| * q ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self τ.drift) hq0).trans
      (mul_le_mul_of_nonneg_left hq_le_sq (abs_nonneg τ.drift))
  have hcum : realLevyCumulant τ q =
      τ.drift * q + τ.var * q ^ 2 / 2 + ∫ x, realLevyCumulantKernel q x ∂τ.levyMeasure := by
    rw [realLevyCumulant_def]
    simp_rw [realLevyCumulantKernel_def]
  rw [hcum]
  nlinarith [sq_nonneg q]

/-- If a real Lévy measure puts positive mass on `(0, ∞)`, there exists a positive threshold
`a > 0` with `0 < ν [a, ∞)` and `ν {a} = 0`. -/
theorem exists_pos_measure_Ici_pos_and_singleton_zero {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (hpos : 0 < ν (Set.Ioi 0)) :
    ∃ a : ℝ, 0 < a ∧ 0 < ν (Set.Ici a) ∧ ν {a} = 0 := by
  have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ici (((n : ℝ) + 1)⁻¹) := by
    ext x; simp only [mem_Ioi, mem_iUnion, mem_Ici]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
    exact ⟨n, by simpa [one_div] using hn.le⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < ν (Set.Ici (((n : ℝ) + 1)⁻¹)) := by
    by_contra! hall
    have hz (n : ℕ) : ν (Set.Ici (((n : ℝ) + 1)⁻¹)) = 0 := le_antisymm (hall n) bot_le
    exact (hpos.trans_le ((hunion ▸ measure_iUnion_le _).trans (by simp [hz]))).false
  let r : ℝ := ((n : ℝ) + 1)⁻¹
  have := hν.sigmaFinite
  have hcnt : {t : ℝ | 0 < ν {t}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
  have hsub : ¬ Set.Ioo (0 : ℝ) r ⊆ {t : ℝ | 0 < ν {t}} := fun hsub ↦ by
    have hco : (Set.Ioo (0 : ℝ) r).Countable := hcnt.mono hsub
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (by positivity)] at hco
    exact hco.not_gt Cardinal.aleph0_lt_continuum
  obtain ⟨a, ha_mem, ha_not⟩ := Set.not_subset.mp hsub
  exact ⟨a, ha_mem.1, hn.trans_le (measure_mono (Set.Ici_subset_Ici.mpr ha_mem.2.le)),
    le_antisymm (not_lt.mp ha_not) bot_le⟩

end TripletAndSemigroup

end ProbabilityTheory
