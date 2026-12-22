module

public import PaperLib.Probability.Distributions.EnergyDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.Isometry

import PaperLib.Probability.Distributions.EnergyDistance.Fourier
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Properness, Uniqueness, and Isometry Invariance of Energy Distance and Energy Score

This module complements `PaperLib.Probability.Distributions.EnergyDistance.Basic` and
`PaperLib.Probability.Distributions.EnergyDistance.Fourier` by establishing:

1. **Isometry invariance** (`ProbabilityTheory.energyDistanceSq_map_isometry`,
   `ProbabilityTheory.energyScore_map_isometry`,
   `ProbabilityTheory.expectedEnergyScore_map_isometry`): pushing measures forward along any
   isometric map between normed spaces preserves `energyDistanceSq`, `energyScore`, and
   `expectedEnergyScore`.
2. **Definiteness and strict properness** on every finite-dimensional real inner product space `E`:
   - `ProbabilityTheory.energyDistanceSq_nonneg_of_finiteDimensional`,
     `ProbabilityTheory.energyDistanceSq_eq_zero_iff`,
     `ProbabilityTheory.energyDistanceSq_pos_of_ne`: $D^2(\mu, \nu) \ge 0$ and
     $D^2(\mu, \nu) = 0 \iff \mu = \nu$ for finite-first-moment probability measures.
   - `ProbabilityTheory.expectedEnergyScore_self_le`,
     `ProbabilityTheory.expectedEnergyScore_eq_self_iff`,
     `ProbabilityTheory.expectedEnergyScore_strict_proper`: strict properness of the multivariate
     energy score, $\mathbb{E}_\nu[\mathrm{ES}(\nu, Y)] \le \mathbb{E}_\nu[\mathrm{ES}(\mu, Y)]$
     with equality if and only if $\mu = \nu$.
   - `ProbabilityTheory.energyDistanceSq_dirac_right`, `ProbabilityTheory.energyScore_nonneg`,
     `ProbabilityTheory.energyScore_eq_zero_iff_dirac`,
     `ProbabilityTheory.energyScore_dirac_lt_of_ne`:
     $\mathrm{ES}(\mu, y) = D^2(\mu, \delta_y) \ge 0$ with equality if and only if
     $\mu = \delta_y$.
3. **Witnesses** (`ProbabilityTheory.exists_expectedEnergyScore_strict_proper_witness`,
   `ProbabilityTheory.exists_not_isProbabilityMeasure_energyScore_zero_ne_dirac`): a positive
   strict-properness witness on $\mathbb{R}^2$ and a zero-measure sharpness witness showing that the
   probability-measure assumption cannot be omitted.

## Main declarations

- `ProbabilityTheory.energyDistanceSq_map_isometry`, `ProbabilityTheory.energyScore_map_isometry`,
  `ProbabilityTheory.expectedEnergyScore_map_isometry`: isometry invariance of energy distance and
  energy score.
- `ProbabilityTheory.energyDistanceSq_nonneg_of_finiteDimensional`,
  `ProbabilityTheory.energyDistanceSq_eq_zero_iff`, `ProbabilityTheory.energyDistanceSq_pos_of_ne`:
  nonnegativity and measure separation for `energyDistanceSq` on finite-dimensional real inner
  product spaces.
- `ProbabilityTheory.expectedEnergyScore_self_le`,
  `ProbabilityTheory.expectedEnergyScore_eq_self_iff`,
  `ProbabilityTheory.expectedEnergyScore_strict_proper`: properness and strict properness of
  `expectedEnergyScore`.
- `ProbabilityTheory.energyDistanceSq_dirac_right`, `ProbabilityTheory.energyScore_nonneg`,
  `ProbabilityTheory.energyScore_eq_zero_iff_dirac`, `ProbabilityTheory.energyScore_dirac_lt_of_ne`:
  Dirac specialization and unique minimization of `energyScore`.
- `ProbabilityTheory.exists_expectedEnergyScore_strict_proper_witness`,
  `ProbabilityTheory.exists_not_isProbabilityMeasure_energyScore_zero_ne_dirac`: concrete positive
  and sharpness witnesses.

## References

- T. Gneiting and A. E. Raftery, *Strictly proper scoring rules, prediction, and estimation*,
  J. Amer. Statist. Assoc. 102 (2007), 359–378.
- G. J. Székely and M. L. Rizzo, *Energy statistics: A class of statistics based on distances*,
  J. Statist. Plann. Inference 143 (2013), 1249–1272.
* Giacomo Lorenzon, Francesco Regazzoni, *Optimal Transport Dropout for Structured Predictive
  Uncertainty*, arXiv:2609.33377 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Isometry Invariance -/

section IsometryInvariance

private lemma integral_norm_sub_prod_map_isometry {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    [SecondCountableTopology F] {f : E → F} (hf : Isometry f) (μ ν : Measure E) [SFinite ν] :
    ∫ p : F × F, ‖p.1 - p.2‖ ∂((μ.map f).prod (ν.map f)) =
      ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod ν) := by
  have hmeas : Measurable f := hf.continuous.measurable
  rw [Measure.map_prod_map μ ν hmeas hmeas,
    integral_map (f := fun p : F × F ↦ ‖p.1 - p.2‖) (hmeas.prodMap hmeas).aemeasurable
      (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  change ‖f p.1 - f p.2‖ = ‖p.1 - p.2‖
  simp only [← dist_eq_norm]
  exact hf.dist_eq p.1 p.2

/-- Isometry invariance of `ProbabilityTheory.energyDistanceSq`: pushing `s`-finite measures
`μ` and `ν` forward by an isometry `f : E → F` preserves `energyDistanceSq`. -/
theorem energyDistanceSq_map_isometry {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    [SecondCountableTopology F] {f : E → F} (hf : Isometry f) (μ ν : Measure E)
    [SFinite μ] [SFinite ν] :
    energyDistanceSq (μ.map f) (ν.map f) = energyDistanceSq μ ν := by
  simp only [energyDistanceSq_def,
    integral_norm_sub_prod_map_isometry hf μ ν,
    integral_norm_sub_prod_map_isometry hf μ μ,
    integral_norm_sub_prod_map_isometry hf ν ν]

/-- Isometry equivariance of `ProbabilityTheory.energyScore`: for an `s`-finite measure `μ` and
an isometry `f : E → F`, `energyScore (μ.map f) (f y) = energyScore μ y`. -/
theorem energyScore_map_isometry {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    [SecondCountableTopology F] {f : E → F} (hf : Isometry f) (μ : Measure E) [SFinite μ]
    (y : E) :
    energyScore (μ.map f) (f y) = energyScore μ y := by
  have hmeas : Measurable f := hf.continuous.measurable
  rw [energyScore_def, energyScore_def,
    integral_map (f := fun x : F ↦ ‖x - f y‖) hmeas.aemeasurable
      (continuous_id.sub continuous_const).norm.aestronglyMeasurable,
    integral_norm_sub_prod_map_isometry hf μ μ]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa only [dist_eq_norm] using hf.dist_eq x y

/-- Isometry invariance of `ProbabilityTheory.expectedEnergyScore`: pushing `s`-finite measures
`μ` and `ν` forward by an isometry `f : E → F` preserves `expectedEnergyScore`. -/
theorem expectedEnergyScore_map_isometry {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    [SecondCountableTopology F] {f : E → F} (hf : Isometry f) (μ ν : Measure E)
    [SFinite μ] [SFinite ν] :
    expectedEnergyScore (μ.map f) (ν.map f) = expectedEnergyScore μ ν := by
  simp only [expectedEnergyScore_def,
    integral_norm_sub_prod_map_isometry hf μ ν,
    integral_norm_sub_prod_map_isometry hf μ μ]

end IsometryInvariance

/-! ### Definiteness and Strict Properness on Finite-Dimensional Inner Product Spaces -/

section DefinitenessAndProperness

private lemma energyDistanceSq_eq_zero_iff_euclidean {d : ℕ} (hd : 1 ≤ d)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    energyDistanceSq μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hzero
    rw [energyDistanceSq_eq_fourier d hd hμ hν] at hzero
    have hvol_pos : 0 < (TauCeti.roundSphereVolume d)⁻¹ :=
      inv_pos.mpr (TauCeti.roundSphereVolume_pos d)
    have hint_zero :
        ∫ ξ : EuclideanSpace ℝ (Fin d), ‖charFun μ ξ - charFun ν ξ‖ ^ 2 / ‖ξ‖ ^ (d + 1) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hvol_pos.ne'
    have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ‖charFun μ ξ - charFun ν ξ‖ ^ 2 / ‖ξ‖ ^ (d + 1)) volume :=
      integrable_norm_charFun_sub_sq_div_norm_rpow d hd hμ hν
    have hae : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ‖charFun μ ξ - charFun ν ξ‖ ^ 2 / ‖ξ‖ ^ (d + 1)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun ξ ↦ div_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)) hint).mp hint_zero
    have hchar : charFun μ = charFun ν := by
      ext ξ
      by_cases hξ : ξ = 0
      · subst hξ
        simp [charFun_zero]
      · by_contra hne
        let U : Set (EuclideanSpace ℝ (Fin d)) :=
          {η | η ≠ 0} ∩ {η | charFun μ η ≠ charFun ν η}
        have hU_open : IsOpen U :=
          (isClosed_singleton.isOpen_compl).inter
            (isClosed_eq continuous_charFun continuous_charFun).isOpen_compl
        have hU_ne : U.Nonempty := ⟨ξ, hξ, hne⟩
        have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
        have hU_sub : U ⊆ {η : EuclideanSpace ℝ (Fin d) |
            ‖charFun μ η - charFun ν η‖ ^ 2 / ‖η‖ ^ (d + 1) ≠ 0} := by
          intro η hη
          have hnum : ‖charFun μ η - charFun ν η‖ ^ 2 ≠ 0 := by
            simp [sub_eq_zero.not.mpr hη.2]
          have hden : ‖η‖ ^ (d + 1) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hη.1)
          exact div_ne_zero hnum hden
        have hnull : volume {η : EuclideanSpace ℝ (Fin d) |
            ‖charFun μ η - charFun ν η‖ ^ 2 / ‖η‖ ^ (d + 1) ≠ 0} = 0 :=
          ae_iff.mp hae
        exact hU_pos.ne' (measure_mono_null hU_sub hnull)
    exact Measure.ext_of_charFun hchar
  · intro h
    subst h
    exact energyDistanceSq_self μ

private lemma measure_eq_of_subsingleton {E : Type*} [MeasurableSpace E] [Subsingleton E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
      rw [Subsingleton.elim y x]
      exact hx
    rw [huniv, measure_univ, measure_univ]

private lemma integrable_id_map_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
    [MeasurableSpace F] [BorelSpace E] [BorelSpace F] [SecondCountableTopology F]
    (e : E ≃ₗᵢ[ℝ] F) {μ : Measure E} (hμ : Integrable id μ) :
    Integrable id (μ.map e) := by
  have he : Measurable e := e.continuous.measurable
  rw [integrable_map_measure aestronglyMeasurable_id he.aemeasurable]
  refine hμ.norm.mono' he.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [e.norm_map]

/-- Nonnegativity of `ProbabilityTheory.energyDistanceSq` on every finite-dimensional real inner
product space for probability measures with finite first moments. -/
theorem energyDistanceSq_nonneg_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    0 ≤ energyDistanceSq μ ν := by
  rcases subsingleton_or_nontrivial E with _ | _
  · obtain rfl := measure_eq_of_subsingleton μ ν
    simp
  · let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      (stdOrthonormalBasis ℝ E).repr
    have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
    have hμ' : Integrable id (μ.map e) := integrable_id_map_linearIsometryEquiv e hμ
    have hν' : Integrable id (ν.map e) := integrable_id_map_linearIsometryEquiv e hν
    rw [← energyDistanceSq_map_isometry e.isometry μ ν]
    exact energyDistanceSq_nonneg (Module.finrank ℝ E) hd hμ' hν'

/-- **Zero characterization (identity of indiscernibles) of squared energy distance**: on any
finite-dimensional real inner product space `E`, for probability measures `μ, ν` with finite first
moments, `energyDistanceSq μ ν = 0 ↔ μ = ν`. -/
theorem energyDistanceSq_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    energyDistanceSq μ ν = 0 ↔ μ = ν := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact iff_of_true (by obtain rfl := measure_eq_of_subsingleton μ ν; simp)
      (measure_eq_of_subsingleton μ ν)
  · let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      (stdOrthonormalBasis ℝ E).repr
    have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
    have hμ' : Integrable id (μ.map e) := integrable_id_map_linearIsometryEquiv e hμ
    have hν' : Integrable id (ν.map e) := integrable_id_map_linearIsometryEquiv e hν
    rw [← energyDistanceSq_map_isometry e.isometry μ ν,
      energyDistanceSq_eq_zero_iff_euclidean hd hμ' hν']
    constructor
    · intro hmap
      exact e.toHomeomorph.toMeasurableEquiv.map_measurableEquiv_injective hmap
    · intro h
      rw [h]

/-- Distinct finite-first-moment probability measures on a finite-dimensional real inner product
space have strictly positive squared energy distance. -/
theorem energyDistanceSq_pos_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (hne : μ ≠ ν) :
    0 < energyDistanceSq μ ν :=
  lt_of_le_of_ne (energyDistanceSq_nonneg_of_finiteDimensional hμ hν)
    (Ne.symm ((energyDistanceSq_eq_zero_iff hμ hν).not.mpr hne))

/-- **Properness of the multivariate energy score**: on any finite-dimensional real inner product
space, `expectedEnergyScore ν ν ≤ expectedEnergyScore μ ν` for probability measures `μ, ν` with
finite first moments. -/
theorem expectedEnergyScore_self_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    expectedEnergyScore ν ν ≤ expectedEnergyScore μ ν := by
  have h := energyDistanceSq_nonneg_of_finiteDimensional hμ hν
  rw [energyDistanceSq_eq_expectedEnergyScore_sub] at h
  linarith

/-- Characterization of equality in properness of the multivariate energy score:
`expectedEnergyScore μ ν = expectedEnergyScore ν ν ↔ μ = ν`. -/
theorem expectedEnergyScore_eq_self_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    expectedEnergyScore μ ν = expectedEnergyScore ν ν ↔ μ = ν := by
  rw [← sub_eq_zero, ← energyDistanceSq_eq_expectedEnergyScore_sub]
  exact energyDistanceSq_eq_zero_iff hμ hν

/-- **Strict properness of the multivariate energy score**: on any finite-dimensional real inner
product space, if `μ ≠ ν` are probability measures with finite first moments, then
`expectedEnergyScore ν ν < expectedEnergyScore μ ν`. -/
theorem expectedEnergyScore_strict_proper {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (hne : μ ≠ ν) :
    expectedEnergyScore ν ν < expectedEnergyScore μ ν :=
  lt_of_le_of_ne (expectedEnergyScore_self_le hμ hν)
    (Ne.symm ((expectedEnergyScore_eq_self_iff hμ hν).not.mpr hne))

/-- Identification of the point-to-measure energy score with squared energy distance to a Dirac
mass: `energyDistanceSq μ (Measure.dirac y) = energyScore μ y` for every finite-first-moment
probability measure `μ` on a second-countable real normed space with open sets measurable. -/
theorem energyDistanceSq_dirac_right {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (y : E) :
    energyDistanceSq μ (Measure.dirac y) = energyScore μ y := by
  have hy : Integrable id (Measure.dirac y) := integrable_dirac (by simp)
  rw [energyDistanceSq_eq_expectedEnergyScore_sub,
    expectedEnergyScore_eq_integral_energyScore hμ hy,
    expectedEnergyScore_dirac, sub_self, norm_zero, sub_zero,
    integral_dirac]

/-- Nonnegativity of `ProbabilityTheory.energyScore` on every finite-dimensional real inner product
space for probability measures with finite first moments. -/
theorem energyScore_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (y : E) :
    0 ≤ energyScore μ y := by
  rw [← energyDistanceSq_dirac_right hμ y]
  exact energyDistanceSq_nonneg_of_finiteDimensional hμ (integrable_dirac (by simp))

/-- **Unique Dirac minimizer characterization of `energyScore`**: on any finite-dimensional real
inner product space, `energyScore μ y = 0 ↔ μ = Measure.dirac y` for probability measures `μ` with
finite first moment. -/
theorem energyScore_eq_zero_iff_dirac {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (y : E) :
    energyScore μ y = 0 ↔ μ = Measure.dirac y := by
  rw [← energyDistanceSq_dirac_right hμ y]
  exact energyDistanceSq_eq_zero_iff hμ (integrable_dirac (by simp))

/-- If `μ ≠ Measure.dirac y` is a finite-first-moment probability measure on a finite-dimensional
real inner product space, then `0 < energyScore μ y`. -/
theorem energyScore_dirac_lt_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {y : E} (hne : μ ≠ Measure.dirac y) :
    0 < energyScore μ y :=
  lt_of_le_of_ne (energyScore_nonneg hμ y)
    (Ne.symm ((energyScore_eq_zero_iff_dirac hμ y).not.mpr hne))

end DefinitenessAndProperness

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive strict-properness witness on `EuclideanSpace ℝ (Fin 2)`: for `μ = dirac e₀` and
`ν = dirac 0` (`e₀ = EuclideanSpace.single 0 1`), `expectedEnergyScore ν ν = 0 < 1` and
`expectedEnergyScore ν ν < expectedEnergyScore μ ν`. -/
theorem exists_expectedEnergyScore_strict_proper_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let μ : Measure E := Measure.dirac (EuclideanSpace.single 0 (1 : ℝ))
    let ν : Measure E := Measure.dirac 0
    expectedEnergyScore ν ν = 0 ∧
      expectedEnergyScore μ ν = 1 ∧
      expectedEnergyScore ν ν < expectedEnergyScore μ ν := by
  intro E μ ν
  have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : E)‖ = 1 := by
    have hsq : ‖(EuclideanSpace.single 0 (1 : ℝ) : E)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
      simp
    nlinarith [norm_nonneg (EuclideanSpace.single 0 (1 : ℝ) : E)]
  have h1 : expectedEnergyScore ν ν = 0 := by simp [ν]
  have h2 : expectedEnergyScore μ ν = 1 := by simp [μ, ν, hnorm]
  exact ⟨h1, h2, by linarith⟩

/-- Sharpness witness: dropping `[IsProbabilityMeasure μ]` breaks `energyScore_eq_zero_iff_dirac`,
since `energyScore (0 : Measure (EuclideanSpace ℝ (Fin 2))) 0 = 0` while `(0 : Measure _) ≠
Measure.dirac 0`. -/
theorem exists_not_isProbabilityMeasure_energyScore_zero_ne_dirac :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ μ : Measure E, ¬ IsProbabilityMeasure μ ∧
      energyScore μ 0 = 0 ∧ μ ≠ Measure.dirac 0 := by
  intro E
  refine ⟨0, (fun h ↦ by simpa using h.measure_univ), by simp [energyScore_def], ?_⟩
  intro h
  have h1 : (0 : Measure E) Set.univ = Measure.dirac (0 : E) Set.univ := congrArg (· Set.univ) h
  simp at h1

end Witnesses

end ProbabilityTheory
