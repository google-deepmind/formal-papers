module

public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.InformationTheory.KullbackLeibler.ComplexGaussianChannel
import Mathlib.Probability.Independence.Integration

/-!
# Worst-Case Uncorrelated Additive Noise for Scalar Complex Gaussian Inputs

This module exposes the worst-case uncorrelated additive noise theorem for scalar circularly
symmetric proper complex Gaussian inputs in `complexAWGNCapacityNats` / `complexAWGNCapacityBits`
form: if $S \sim \mathcal{CN}(0, P)$ ($P \ge 0$) is a scalar proper complex Gaussian random variable
and $E \in L^2(\mu)$ is any complex-valued additive noise satisfying the second-moment bound
$\int \|E\|^2\,d\mu \le \sigma^2$ ($\sigma^2 > 0$) and zero cross-correlation
$\int E \overline{S}\,d\mu = 0$ (without assuming independence or Gaussianity of $E$), then for
every deterministic complex gain $g \in \mathbb{C}$,
$$I(S; g S + E) \ge \log\!\left(1 + \frac{P \|g\|^2}{\sigma^2}\right).$$
The positive-power case ($P > 0$) delegates directly to the canonical Donsker–Varadhan LMMSE
quadratic tilting development in
`PaperLib.InformationTheory.KullbackLeibler.ComplexGaussianChannel`.
We also record automatic orthogonality and exact attainment when $E \sim \mathcal{CN}(0, \sigma^2)$
is independent of $S$, together with concrete non-vacuity and strict suboptimality `example`
witnesses under standard Lean axioms.

## Main declarations

* `InformationTheory.ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated`,
  `InformationTheory.complexAWGNCapacityBits_le_div_log_two_of_uncorrelated`:
  worst-case uncorrelated additive noise lower bound in nats (`ℝ≥0∞`) and in bits (`ℝ`) for scalar
  proper complex Gaussian inputs $S \sim \mathcal{CN}(0, P)$.
* `InformationTheory.ofReal_complexAWGNCapacityNats_le_mutualInfoRV_unit_of_uncorrelated`,
  `InformationTheory.complexAWGNCapacityBits_le_div_log_two_unit_of_uncorrelated`:
  unit-power ($P = 1$) specializations for $S \sim \mathcal{CN}(0, 1)$.
* `InformationTheory.integral_mul_star_eq_zero_of_indepFun_complexGaussian1D`,
  `InformationTheory.mutualInfoRV_eq_ofReal_complexAWGNCapacityNats_of_indepFun`,
  `InformationTheory.toReal_mutualInfoRV_div_log_two_eq_complexAWGNCapacityBits_of_indepFun`:
  automatic zero cross-correlation and exact worst-case attainment by independent proper complex
  Gaussian noise $E \sim \mathcal{CN}(0, \sigma^2)$.

## References

* Bayan Al-Nahhas, Mohanad Obeed, Anas Chaaban, Md. Jahangir Hossain, *RIS-Aided Cell-Free
  Massive MIMO: Performance Analysis and Competitiveness*, arXiv:2105.02986 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ComplexOrder

namespace InformationTheory

section Helpers

private lemma integral_norm_sq_of_hasLaw_complexGaussian1D
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℂ} {v : ℝ}
    (hX : HasLaw X (complexGaussian1D 0 v) μ) (hv : 0 ≤ v) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = v := by
  have hm := integral_map hX.aemeasurable (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop)
  rw [← hm, hX.map_eq, integral_norm_sq_complexGaussian1D hv]

private lemma complexGaussian1D_singleton_eq_zero (m w : ℂ) {v : ℝ} (hv : 0 < v) :
    complexGaussian1D m v {w} = 0 := by
  rw [complexGaussian1D_eq_withDensity_pdf m hv,
    withDensity_apply _ (measurableSet_singleton w)]
  simp [Measure.restrict_eq_zero.mpr (measure_singleton w)]

end Helpers

/-! ### Worst-case uncorrelated additive noise lower bounds -/

section WorstCaseBounds

/-- **Worst-case uncorrelated additive noise theorem** (in nats, `ℝ≥0∞` form): if
$S \sim \mathcal{CN}(0, P)$ ($0 \le P$) and $E \in L^2(\mu)$ satisfies $\int \|E\|^2\,d\mu \le
\sigma^2$ ($0 < \sigma^2$) and $\int E \overline{S}\,d\mu = 0$, then for every complex channel
gain $g \in \mathbb{C}$,
$$\mathrm{ofReal}\bigl(C_{\mathrm{nat}}(g, P, \sigma^2)\bigr) \le I(S; g S + E).$$ -/
theorem ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 P) μ) (hE : MemLp E 2 μ)
    (hE_var : ∫ ω, ‖E ω‖ ^ 2 ∂μ ≤ σSq) (huncorr : ∫ ω, E ω * star (S ω) ∂μ = 0) :
    ENNReal.ofReal (complexAWGNCapacityNats g P σSq) ≤
      mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ := by
  rcases hP.eq_or_lt with rfl | hP_pos
  · simp [complexAWGNCapacityNats_zero_power]
  · have hcorr : ∫ ω, S ω * star (E ω) ∂μ = 0 := by
      have hconj : (fun ω ↦ S ω * star (E ω)) = fun ω ↦ starRingEnd ℂ (E ω * star (S ω)) := by
        funext ω
        simp [mul_comm]
      rw [hconj, integral_conj, huncorr, map_zero]
    rw [complexAWGNCapacityNats_def, mul_comm P (‖g‖ ^ 2)]
    exact ofReal_log_le_mutualInfoRV_complexGaussian_add_uncorrelated hP_pos hσ hS hE hE_var hcorr

/-- **Worst-case uncorrelated additive noise theorem** (in bits, `ℝ` form): under the hypotheses of
`ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated`, whenever
`mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ ≠ ∞`,
$$C_{\mathrm{bit}}(g, P, \sigma^2) \le \frac{I(S; g S + E)}{\log 2}.$$ -/
theorem complexAWGNCapacityBits_le_div_log_two_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 P) μ) (hE : MemLp E 2 μ)
    (hE_var : ∫ ω, ‖E ω‖ ^ 2 ∂μ ≤ σSq) (huncorr : ∫ ω, E ω * star (S ω) ∂μ = 0)
    (hfin : mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ ≠ ∞) :
    complexAWGNCapacityBits g P σSq ≤
      (mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ).toReal / Real.log 2 := by
  have hle := ENNReal.toReal_mono hfin
    (ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated g hP hσ hS hE hE_var huncorr)
  rw [ENNReal.toReal_ofReal (complexAWGNCapacityNats_nonneg hP hσ.le)] at hle
  rw [complexAWGNCapacityBits_eq_div_log_two]
  exact div_le_div_of_nonneg_right hle (Real.log_pos one_lt_two).le

/-- Unit-power ($P = 1$) specialization of
`ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated` for
$S \sim \mathcal{CN}(0, 1)$. -/
theorem ofReal_complexAWGNCapacityNats_le_mutualInfoRV_unit_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {σSq : ℝ} (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 1) μ) (hE : MemLp E 2 μ)
    (hE_var : ∫ ω, ‖E ω‖ ^ 2 ∂μ ≤ σSq) (huncorr : ∫ ω, E ω * star (S ω) ∂μ = 0) :
    ENNReal.ofReal (complexAWGNCapacityNats g 1 σSq) ≤
      mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ :=
  ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated
    g zero_le_one hσ hS hE hE_var huncorr

/-- Unit-power ($P = 1$) specialization of
`complexAWGNCapacityBits_le_div_log_two_of_uncorrelated` for
$S \sim \mathcal{CN}(0, 1)$. -/
theorem complexAWGNCapacityBits_le_div_log_two_unit_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {σSq : ℝ} (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 1) μ) (hE : MemLp E 2 μ)
    (hE_var : ∫ ω, ‖E ω‖ ^ 2 ∂μ ≤ σSq) (huncorr : ∫ ω, E ω * star (S ω) ∂μ = 0)
    (hfin : mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ ≠ ∞) :
    complexAWGNCapacityBits g 1 σSq ≤
      (mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ).toReal / Real.log 2 :=
  complexAWGNCapacityBits_le_div_log_two_of_uncorrelated
    g zero_le_one hσ hS hE hE_var huncorr hfin

end WorstCaseBounds

/-! ### Exact worst-case attainment by independent proper complex Gaussian noise -/

section IndependentAttainment

/-- A centered scalar proper complex Gaussian noise $E \sim \mathcal{CN}(0, \sigma^2)$ independent
of an almost-everywhere measurable complex random variable $S$ has zero cross-correlation
$\int E \overline{S}\,d\mu = 0$. -/
theorem integral_mul_star_eq_zero_of_indepFun_complexGaussian1D
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σSq : ℝ} {S E : Ω → ℂ} (hS : AEMeasurable S μ)
    (hE : HasLaw E (complexGaussian1D 0 σSq) μ) (hindep : S ⟂ᵢ[μ] E) :
    ∫ ω, E ω * star (S ω) ∂μ = 0 := by
  have hindep_star : E ⟂ᵢ[μ] (fun ω ↦ star (S ω)) :=
    (hindep.comp continuous_star.measurable measurable_id).symm
  have hS_meas : AEStronglyMeasurable (fun ω ↦ star (S ω)) μ :=
    (continuous_star.measurable.comp_aemeasurable hS).aestronglyMeasurable
  change (μ[E * fun ω ↦ star (S ω)]) = 0
  rw [hindep_star.integral_mul_eq_mul_integral hE.aemeasurable.aestronglyMeasurable hS_meas]
  have hE_zero : ∫ ω, E ω ∂μ = 0 := by
    have hm := integral_map hE.aemeasurable (f := fun z : ℂ ↦ z) aestronglyMeasurable_id
    rw [← hm, hE.map_eq, integral_id_complexGaussian1D]
  rw [hE_zero, zero_mul]

/-- **Exact worst-case attainment by independent proper complex Gaussian noise** (in nats): if
$S \sim \mathcal{CN}(0, P)$ ($0 \le P$) and $E \sim \mathcal{CN}(0, \sigma^2)$ ($0 < \sigma^2$)
are independent under $\mu$, then for every complex channel gain $g \in \mathbb{C}$,
$$I(S; g S + E) = \mathrm{ofReal}\bigl(C_{\mathrm{nat}}(g, P, \sigma^2)\bigr).$$ -/
theorem mutualInfoRV_eq_ofReal_complexAWGNCapacityNats_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 P) μ)
    (hE : HasLaw E (complexGaussian1D 0 σSq) μ)
    (hindep : S ⟂ᵢ[μ] E) :
    mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ =
      ENNReal.ofReal (complexAWGNCapacityNats g P σSq) := by
  rcases hP.eq_or_lt with rfl | hP_pos
  · have hS0 : S =ᵐ[μ] 0 := by
      have hnull : μ {ω | S ω ≠ 0} = 0 := by
        have hmap : μ.map S {0}ᶜ = 0 := by
          rw [hS.map_eq, complexGaussian1D_zero_var,
            Measure.dirac_apply' _ (measurableSet_singleton _).compl]
          simp
        rwa [Measure.map_apply₀ hS.aemeasurable
          (measurableSet_singleton (0 : ℂ)).compl.nullMeasurableSet] at hmap
      exact ae_iff.mpr hnull
    have hmap_eq : μ.map (fun ω ↦ (S ω, g * S ω + E ω)) = μ.map (fun ω ↦ (S ω, E ω)) := by
      refine Measure.map_congr (hS0.mono fun ω hω ↦ ?_)
      simp [hω]
    have hmi0 : mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ = 0 := by
      rw [mutualInfoRV_def, hmap_eq, ← mutualInfoRV_def,
        mutualInfoRV_eq_zero_iff_indepFun hS.aemeasurable hE.aemeasurable]
      exact hindep
    rw [hmi0, complexAWGNCapacityNats_zero_power, ENNReal.ofReal_zero]
  · rw [complexAWGNCapacityNats_def, mul_comm P (‖g‖ ^ 2)]
    exact mutualInfoRV_complexGaussian_add_indep hP_pos hσ hS hE hindep

/-- **Exact worst-case attainment by independent proper complex Gaussian noise** (in bits): if
$S \sim \mathcal{CN}(0, P)$ ($0 \le P$) and $E \sim \mathcal{CN}(0, \sigma^2)$ ($0 < \sigma^2$)
are independent under $\mu$, then
$$\frac{I(S; g S + E)}{\log 2} = C_{\mathrm{bit}}(g, P, \sigma^2).$$ -/
theorem toReal_mutualInfoRV_div_log_two_eq_complexAWGNCapacityBits_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 P) μ)
    (hE : HasLaw E (complexGaussian1D 0 σSq) μ)
    (hindep : S ⟂ᵢ[μ] E) :
    (mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ).toReal / Real.log 2 =
      complexAWGNCapacityBits g P σSq := by
  rw [mutualInfoRV_eq_ofReal_complexAWGNCapacityNats_of_indepFun g hP hσ hS hE hindep,
    ENNReal.toReal_ofReal (complexAWGNCapacityNats_nonneg hP hσ.le),
    complexAWGNCapacityBits_eq_div_log_two]

end IndependentAttainment

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/- Worst-case attainment witness at unit SNR (`g = 1, P = 1, σSq = 1`). -/
example :
    let μ := (complexGaussian1D 0 1).prod (complexGaussian1D 0 1)
    let S : ℂ × ℂ → ℂ := Prod.fst
    let E : ℂ × ℂ → ℂ := Prod.snd
    HasLaw S (complexGaussian1D 0 1) μ ∧
      MemLp E 2 μ ∧
      ∫ p, ‖E p‖ ^ 2 ∂μ = 1 ∧
      ∫ p, E p * star (S p) ∂μ = 0 ∧
      mutualInfoRV S (fun p ↦ S p + E p) μ = ENNReal.ofReal (Real.log 2) ∧
      (mutualInfoRV S (fun p ↦ S p + E p) μ).toReal / Real.log 2 = 1 := by
  intro μ S E
  have hS : HasLaw S (complexGaussian1D 0 1) μ := measurePreserving_fst.hasLaw
  have hE_law : HasLaw E (complexGaussian1D 0 1) μ := measurePreserving_snd.hasLaw
  have hindep : S ⟂ᵢ[μ] E := ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hE_L2 : MemLp E 2 μ := hE_law.memLp (memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hE_var : ∫ p, ‖E p‖ ^ 2 ∂μ = 1 :=
    integral_norm_sq_of_hasLaw_complexGaussian1D hE_law zero_le_one
  have huncorr : ∫ p, E p * star (S p) ∂μ = 0 :=
    integral_mul_star_eq_zero_of_indepFun_complexGaussian1D hS.aemeasurable hE_law hindep
  have hsum : (fun p : ℂ × ℂ ↦ S p + E p) = fun p ↦ (1 : ℂ) * S p + E p := by
    funext p
    simp
  refine ⟨hS, hE_L2, hE_var, huncorr, ?_, ?_⟩
  · rw [hsum,
      mutualInfoRV_eq_ofReal_complexAWGNCapacityNats_of_indepFun 1 zero_le_one zero_lt_one
        hS hE_law hindep,
      complexAWGNCapacityNats_def]
    norm_num
  · rw [hsum,
      toReal_mutualInfoRV_div_log_two_eq_complexAWGNCapacityBits_of_indepFun 1 zero_le_one
        zero_lt_one hS hE_law hindep,
      complexAWGNCapacityBits_one_one_one]

/- Strict inequality witness with equal second moment (dependent uncorrelated Rademacher
noise) on `Bool × ℂ` under `uniformBoolMeasure.prod (complexGaussian1D 0 1)`. -/
example :
    let μ := uniformBoolMeasure.prod (complexGaussian1D 0 1)
    let S : Bool × ℂ → ℂ := Prod.snd
    let E : Bool × ℂ → ℂ := fun p ↦ (if p.1 then (1 : ℂ) else -1) * p.2
    HasLaw S (complexGaussian1D 0 1) μ ∧
      MemLp E 2 μ ∧
      ∫ p, ‖E p‖ ^ 2 ∂μ = 1 ∧
      ∫ p, E p * star (S p) ∂μ = 0 ∧
      mutualInfoRV S (fun p ↦ S p + E p) μ = ∞ ∧
      ENNReal.ofReal (complexAWGNCapacityNats 1 1 1) <
        mutualInfoRV S (fun p ↦ S p + E p) μ := by
  intro μ S E
  have hS : HasLaw S (complexGaussian1D 0 1) μ := measurePreserving_snd.hasLaw
  have hS_L2 : MemLp S 2 μ := hS.memLp (memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hnorm_E : ∀ p : Bool × ℂ, ‖E p‖ = ‖S p‖ := by
    rintro ⟨b, z⟩
    cases b <;> simp [E, S]
  have hE_meas : Measurable E := by
    refine Measurable.mul ?_ measurable_snd
    exact Measurable.ite ((measurableSet_singleton true).preimage measurable_fst)
      measurable_const measurable_const
  have hE_L2 : MemLp E 2 μ :=
    hS_L2.norm.mono' hE_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ (hnorm_E p).le)
  have hE_var : ∫ p, ‖E p‖ ^ 2 ∂μ = 1 := by
    simp_rw [hnorm_E]
    exact integral_norm_sq_of_hasLaw_complexGaussian1D hS zero_le_one
  have huncorr : ∫ p, E p * star (S p) ∂μ = 0 := by
    have hprod_eq : (fun p : Bool × ℂ ↦ E p * star (S p)) =
        fun p ↦ (if p.1 then (1 : ℂ) else -1) * (p.2 * star p.2) := by
      funext p
      dsimp [E, S]
      ring
    rw [hprod_eq, integral_prod_mul (μ := uniformBoolMeasure) (ν := complexGaussian1D 0 1)
      (f := fun b : Bool ↦ if b then (1 : ℂ) else -1) (g := fun z : ℂ ↦ z * star z)]
    have hbool : ∫ b : Bool, (if b then (1 : ℂ) else -1) ∂uniformBoolMeasure = 0 := by
      rw [integral_fintype Integrable.of_finite]
      simp only [Fintype.sum_bool, Measure.real, uniformBoolMeasure_singleton]
      norm_num
    rw [hbool, zero_mul]
  have hMI_top : mutualInfoRV S (fun p ↦ S p + E p) μ = ∞ := by
    let Y : Bool × ℂ → ℂ := fun p ↦ S p + E p
    let ρ : Measure (ℂ × ℂ) := μ.map fun p ↦ (S p, Y p)
    have hY_meas : Measurable Y := measurable_snd.add hE_meas
    have hSY_meas : Measurable fun p : Bool × ℂ ↦ (S p, Y p) := measurable_snd.prodMk hY_meas
    have _ : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff hSY_meas.aemeasurable).mpr inferInstance
    have hfst : ρ.fst = complexGaussian1D 0 1 := by
      rw [Measure.fst_map_prodMk measurable_snd hY_meas, hS.map_eq]
    let A : Set (ℂ × ℂ) := {q : ℂ × ℂ | q.1 ≠ 0 ∧ q.2 = 2 * q.1}
    have hA_meas : MeasurableSet A := by
      have h1 : MeasurableSet {q : ℂ × ℂ | q.1 ≠ 0} :=
        (isOpen_ne.preimage continuous_fst).measurableSet
      have h2 : MeasurableSet {q : ℂ × ℂ | q.2 = 2 * q.1} :=
        (isClosed_eq continuous_snd (continuous_const.mul continuous_fst)).measurableSet
      exact h1.inter h2
    have hρA_ne : ρ A ≠ 0 := by
      rw [Measure.map_apply hSY_meas hA_meas]
      have hpre : (fun p : Bool × ℂ ↦ (S p, Y p)) ⁻¹' A =
          ({true} : Set Bool) ×ˢ ({0}ᶜ : Set ℂ) := by
        ext ⟨b, z⟩
        cases b
        · simp [A, S, Y, E]
        · simp [A, S, Y, E, two_mul]
      rw [hpre, Measure.prod_prod, uniformBoolMeasure_singleton]
      have hcompl : complexGaussian1D 0 1 ({0}ᶜ : Set ℂ) = 1 := by
        rw [prob_compl_eq_one_sub (measurableSet_singleton (0 : ℂ)),
          complexGaussian1D_singleton_eq_zero 0 0 zero_lt_one, tsub_zero]
      rw [hcompl, mul_one]
      simp
    have hprodA_zero : (ρ.fst.prod ρ.snd) A = 0 := by
      rw [Measure.prod_apply_symm hA_meas]
      have hslice : ∀ y : ℂ, ρ.fst ((fun s : ℂ ↦ (s, y)) ⁻¹' A) = 0 := fun y ↦ by
        have hsub : (fun s : ℂ ↦ (s, y)) ⁻¹' A ⊆ {y / 2} := by
          intro s hs
          simp only [A, mem_preimage, Set.mem_ofPred_eq, mem_singleton_iff] at hs ⊢
          calc
            s = (2 * s) / 2 := by ring
            _ = y / 2 := by rw [hs.2]
        refine nonpos_iff_eq_zero.mp ?_
        calc
          ρ.fst ((fun s : ℂ ↦ (s, y)) ⁻¹' A) ≤ ρ.fst {y / 2} := measure_mono hsub
          _ = 0 := by rw [hfst]; exact complexGaussian1D_singleton_eq_zero 0 (y / 2) zero_lt_one
      simp_rw [hslice]
      simp
    rw [mutualInfoRV_def, mutualInfo_def]
    exact klDiv_of_not_ac fun hac ↦ hρA_ne (hac hprodA_zero)
  refine ⟨hS, hE_L2, hE_var, huncorr, hMI_top, ?_⟩
  rw [hMI_top]
  exact ENNReal.ofReal_lt_top

/- Finite-mutual-information strict inequality witness for the real-bits lower bound at
`g = 1, P = 1, σSq = 1` with `E ~ CN(0, 1 / 3)`. -/
example :
    let μ := (complexGaussian1D 0 1).prod (complexGaussian1D 0 (1 / 3))
    let S : ℂ × ℂ → ℂ := Prod.fst
    let E : ℂ × ℂ → ℂ := Prod.snd
    HasLaw S (complexGaussian1D 0 1) μ ∧
      MemLp E 2 μ ∧
      ∫ p, ‖E p‖ ^ 2 ∂μ ≤ 1 ∧
      ∫ p, E p * star (S p) ∂μ = 0 ∧
      mutualInfoRV S (fun p ↦ S p + E p) μ ≠ ∞ ∧
      complexAWGNCapacityBits 1 1 1 <
        (mutualInfoRV S (fun p ↦ S p + E p) μ).toReal / Real.log 2 := by
  intro μ S E
  have hS : HasLaw S (complexGaussian1D 0 1) μ := measurePreserving_fst.hasLaw
  have hE_law : HasLaw E (complexGaussian1D 0 (1 / 3)) μ := measurePreserving_snd.hasLaw
  have hindep : S ⟂ᵢ[μ] E := ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hE_L2 : MemLp E 2 μ := hE_law.memLp (memLp_id_complexGaussian1D 0 (1 / 3) 2 (by simp))
  have hE_var : ∫ p, ‖E p‖ ^ 2 ∂μ ≤ 1 := by
    rw [integral_norm_sq_of_hasLaw_complexGaussian1D hE_law (by norm_num)]
    norm_num
  have huncorr : ∫ p, E p * star (S p) ∂μ = 0 :=
    integral_mul_star_eq_zero_of_indepFun_complexGaussian1D hS.aemeasurable hE_law hindep
  have hsum : (fun p : ℂ × ℂ ↦ S p + E p) = fun p ↦ (1 : ℂ) * S p + E p := by
    funext p
    simp
  have hMI : mutualInfoRV S (fun p ↦ S p + E p) μ =
      ENNReal.ofReal (complexAWGNCapacityNats 1 1 (1 / 3)) := by
    rw [hsum]
    exact mutualInfoRV_eq_ofReal_complexAWGNCapacityNats_of_indepFun 1 zero_le_one (by norm_num)
      hS hE_law hindep
  have hbits : (mutualInfoRV S (fun p ↦ S p + E p) μ).toReal / Real.log 2 = 2 := by
    rw [hsum,
      toReal_mutualInfoRV_div_log_two_eq_complexAWGNCapacityBits_of_indepFun 1 zero_le_one
        (by norm_num) hS hE_law hindep,
      complexAWGNCapacityBits_eq_div_log_two, complexAWGNCapacityNats_def]
    have hfour : (1 : ℝ) + 1 * ‖(1 : ℂ)‖ ^ 2 / (1 / 3) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hfour, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  refine ⟨hS, hE_L2, hE_var, huncorr, ?_, ?_⟩
  · rw [hMI]
    exact ENNReal.ofReal_ne_top
  · rw [complexAWGNCapacityBits_one_one_one, hbits]
    norm_num

end Witnesses

end InformationTheory
