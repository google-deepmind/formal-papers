module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.FunctionalLimit.PathSlutsky
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# The Gaussian White Noise Model on Continuous Path Space

This module constructs the canonical path-space Gaussian white noise experiment on
`C(unitInterval, ℝ)` and establishes its fundamental increment laws:

1. **Integrated drift and Gaussian white noise law
   (`PaperLib.ProbabilityTheory.antiderivUnitInterval`, `PaperLib.ProbabilityTheory.gwnLaw`)**:
   maps each regression function $f \in L^1([0, 1])$ to its continuous indefinite integral path
   $I(f)(t) = \int_0^t f(s)\,ds$ in `C(unitInterval, ℝ)` (totalized to `0` when not integrable on
   `[0, 1]`), and defines the observation law $P_{\sigma, f} = \mathrm{gwnLaw}\,\sigma\,f$ as the
   pushforward of `stdWienerMeasure` under the continuous affine shift $w \mapsto \sigma w + I(f)$.
2. **Basic identities and increment laws
   (`PaperLib.ProbabilityTheory.isProbabilityMeasure_gwnLaw`,
   `PaperLib.ProbabilityTheory.gwnLaw_zero_drift`, `PaperLib.ProbabilityTheory.gwnLaw_zero_noise`,
   `PaperLib.ProbabilityTheory.gwnLaw.hasLaw_sub_eval`)**: verifies Borel probability regularity,
   zero-drift and zero-noise specializations, drift congruence on `[0, 1]`, almost-sure vanishing
   at `0`, and exact Gaussian increment laws $\mathcal{N}(\int_s^t f, \sigma^2 (t - s))$.

## Main definitions

* `PaperLib.ProbabilityTheory.antiderivUnitInterval`: continuous indefinite integral path on
  `[0, 1]`.
* `PaperLib.ProbabilityTheory.gwnLaw`: path-space Gaussian white noise law on `C(unitInterval, ℝ)`.

## Main results

* `PaperLib.ProbabilityTheory.antiderivUnitInterval_def`,
  `PaperLib.ProbabilityTheory.antiderivUnitInterval_apply`,
  `PaperLib.ProbabilityTheory.antiderivUnitInterval_of_not_integrableOn`,
  `PaperLib.ProbabilityTheory.antiderivUnitInterval_zero`,
  `PaperLib.ProbabilityTheory.antiderivUnitInterval_apply_zero`,
  `PaperLib.ProbabilityTheory.antiderivUnitInterval_sub_apply`,
  `PaperLib.ProbabilityTheory.antiderivUnitInterval_congr`
* `PaperLib.ProbabilityTheory.gwnLaw_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_gwnLaw`,
  `PaperLib.ProbabilityTheory.gwnLaw_one_zero`,
  `PaperLib.ProbabilityTheory.gwnLaw_zero_noise`,
  `PaperLib.ProbabilityTheory.gwnLaw_congr`,
  `PaperLib.ProbabilityTheory.gwnLaw_zero_drift`,
  `PaperLib.ProbabilityTheory.gwnLaw_ae_eval_zero`,
  `PaperLib.ProbabilityTheory.gwnLaw.hasLaw_sub_eval`

## References

* R. H. Cameron and W. T. Martin, *Transformations of Wiener integrals under translations*,
  Ann. of Math. (2) **45** (1944), 386–396. DOI: `10.2307/1969276`.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2008.
  DOI: `10.1007/b13794`.
* E. Giné and R. Nickl, *Mathematical Foundations of Infinite-Dimensional Statistical Models*,
  Cambridge University Press, 2015. DOI: `10.1017/cbo9781107337862`.
* Alexis Derumigny, Johannes Schmidt-Hieber, *Lower bounds for the trade-off between bias and
  mean absolute deviation*, arXiv:2303.11706 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Integrated drift path and Gaussian white noise law -/

section Definitions

private lemma intervalIntegrable_of_integrableOn_Icc {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  exact hf.mono_set (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hs ht))

/-- The **integrated drift path** $I(f) \in C([0, 1], \mathbb{R})$ defined by
$t \mapsto \int_0^t f(s)\,ds$ whenever $f$ is Lebesgue integrable on $[0, 1]$ (totalized to `0`
when `¬ IntegrableOn f (Set.Icc 0 1) volume`). -/
def antiderivUnitInterval (f : ℝ → ℝ) : C(unitInterval, ℝ) := by
  classical
  exact if hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume then
    ⟨fun t : unitInterval ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s,
      (intervalIntegral.continuousOn_primitive_interval
        ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ hf)).comp_continuous
        continuous_subtypeVal fun t ↦ Set.Icc_subset_uIcc t.property⟩
  else 0

/-- Definitional expansion of `antiderivUnitInterval`. -/
theorem antiderivUnitInterval_def (f : ℝ → ℝ) :
    antiderivUnitInterval f =
      (by classical exact if hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume then
        ⟨fun t : unitInterval ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s,
          (intervalIntegral.continuousOn_primitive_interval
            ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ hf)).comp_continuous
            continuous_subtypeVal fun t ↦ Set.Icc_subset_uIcc t.property⟩
      else 0) := by rfl

/-- Evaluation of `antiderivUnitInterval f` at `t : unitInterval` when
`IntegrableOn f (Set.Icc 0 1) volume`. -/
@[simp, grind =]
theorem antiderivUnitInterval_apply {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (t : unitInterval) :
    antiderivUnitInterval f t = ∫ s in (0 : ℝ)..(t : ℝ), f s := by
  classical
  simp only [antiderivUnitInterval_def, hf, ↓reduceDIte]
  rfl

/-- Totalized value of `antiderivUnitInterval f` when `f` is not integrable on `[0, 1]`. -/
theorem antiderivUnitInterval_of_not_integrableOn {f : ℝ → ℝ}
    (hf : ¬ IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) :
    antiderivUnitInterval f = 0 := by
  classical
  simp only [antiderivUnitInterval_def, hf, ↓reduceDIte]

/-- At `f = 0`, `antiderivUnitInterval 0` is the zero path. -/
@[simp, grind =]
theorem antiderivUnitInterval_zero : antiderivUnitInterval 0 = 0 := by
  ext t
  rw [antiderivUnitInterval_apply (integrableOn_zero : IntegrableOn 0 (Set.Icc (0 : ℝ) 1) volume)]
  simp

/-- At `t = 0`, `antiderivUnitInterval f 0 = 0` unconditionally. -/
@[simp, grind =]
theorem antiderivUnitInterval_apply_zero (f : ℝ → ℝ) : antiderivUnitInterval f 0 = 0 := by
  by_cases hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume
  · rw [antiderivUnitInterval_apply hf]; simp
  · rw [antiderivUnitInterval_of_not_integrableOn hf]; rfl

/-- Increment of `antiderivUnitInterval f` over `[s, t]` equals `∫ u in s..t, f u` whenever
`IntegrableOn f (Set.Icc 0 1) volume`. -/
theorem antiderivUnitInterval_sub_apply {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (s t : unitInterval) :
    antiderivUnitInterval f t - antiderivUnitInterval f s = ∫ u in (s : ℝ)..(t : ℝ), f u := by
  rw [antiderivUnitInterval_apply hf, antiderivUnitInterval_apply hf]
  exact intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_of_integrableOn_Icc hf (Set.left_mem_Icc.mpr zero_le_one) t.property)
    (intervalIntegrable_of_integrableOn_Icc hf (Set.left_mem_Icc.mpr zero_le_one) s.property)

/-- Congruence of `antiderivUnitInterval` under pointwise equality on `[0, 1]`. -/
theorem antiderivUnitInterval_congr {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Icc (0 : ℝ) 1) volume) (heq : Set.EqOn f₁ f₂ (Set.Icc 0 1)) :
    antiderivUnitInterval f₁ = antiderivUnitInterval f₂ := by
  have hf₂ : IntegrableOn f₂ (Set.Icc (0 : ℝ) 1) volume :=
    hf₁.congr_fun heq measurableSet_Icc
  ext t
  rw [antiderivUnitInterval_apply hf₁, antiderivUnitInterval_apply hf₂]
  exact intervalIntegral.integral_congr
    (heq.mono ((Set.uIcc_of_le t.property.1).symm ▸ Set.Icc_subset_Icc le_rfl t.property.2))

/-- The **Gaussian white noise law** $P_{\sigma, f}$ on $C([0, 1], \mathbb{R})$ with noise
scale $\sigma \in \mathbb{R}$ and drift $f : \mathbb{R} \to \mathbb{R}$, defined as the
pushforward of standard Wiener measure `stdWienerMeasure` along $w \mapsto \sigma w + I(f)$. -/
def gwnLaw (σ : ℝ) (f : ℝ → ℝ) : Measure C(unitInterval, ℝ) :=
  (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
    (fun w : C(unitInterval, ℝ) ↦ σ • w + antiderivUnitInterval f)

/-- Definitional expansion of `gwnLaw`. -/
theorem gwnLaw_def (σ : ℝ) (f : ℝ → ℝ) :
    gwnLaw σ f =
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
        (fun w : C(unitInterval, ℝ) ↦ σ • w + antiderivUnitInterval f) := by rfl

private lemma continuous_gwnShift (σ : ℝ) (f : ℝ → ℝ) :
    Continuous (fun w : C(unitInterval, ℝ) ↦ σ • w + antiderivUnitInterval f) :=
  (continuous_const_smul σ).add continuous_const

/-- `gwnLaw σ f` is a Borel probability measure on `C(unitInterval, ℝ)`. -/
instance isProbabilityMeasure_gwnLaw (σ : ℝ) (f : ℝ → ℝ) : IsProbabilityMeasure (gwnLaw σ f) := by
  rw [gwnLaw_def]
  infer_instance

/-- At `σ = 1` and `f = 0`, `gwnLaw 1 0` is standard Wiener measure `stdWienerMeasure`. -/
@[simp, grind =]
theorem gwnLaw_one_zero : gwnLaw 1 0 = (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  rw [gwnLaw_def, antiderivUnitInterval_zero]
  simp

/-- At `σ = 0`, `gwnLaw 0 f` is the Dirac point mass at `antiderivUnitInterval f`. -/
@[simp, grind =]
theorem gwnLaw_zero_noise (f : ℝ → ℝ) : gwnLaw 0 f = Measure.dirac (antiderivUnitInterval f) := by
  rw [gwnLaw_def]
  simp only [zero_smul, zero_add, Measure.map_const, measure_univ, one_smul]

/-- Congruence of `gwnLaw` under pointwise equality of drifts on `[0, 1]`. -/
theorem gwnLaw_congr (σ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Icc (0 : ℝ) 1) volume) (heq : Set.EqOn f₁ f₂ (Set.Icc 0 1)) :
    gwnLaw σ f₁ = gwnLaw σ f₂ := by
  rw [gwnLaw_def, gwnLaw_def, antiderivUnitInterval_congr hf₁ heq]

/-- At zero drift `f = 0`, `gwnLaw σ 0` equals the variance-`σ^2` Wiener measure
`wienerMeasure ⟨σ ^ 2, sq_nonneg σ⟩`. -/
theorem gwnLaw_zero_drift (σ : ℝ) :
    gwnLaw σ 0 = (wienerMeasure ⟨σ ^ 2, sq_nonneg σ⟩ : Measure C(unitInterval, ℝ)) := by
  have hshift : (fun w : C(unitInterval, ℝ) ↦ σ • w + antiderivUnitInterval 0) = (σ • ·) := by
    ext w t; simp [antiderivUnitInterval_zero]
  rw [gwnLaw_def, hshift, coe_map_smul_wienerMeasure]
  congr 2
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_one, mul_one, Real.coe_toNNReal _ (sq_nonneg σ)]
  rfl

/-- Almost every path under `gwnLaw σ f` vanishes at `0`. -/
theorem gwnLaw_ae_eval_zero (σ : ℝ) (f : ℝ → ℝ) :
    ∀ᵐ γ ∂(gwnLaw σ f), γ 0 = 0 := by
  have hzero : MeasurableSet {γ : C(unitInterval, ℝ) | γ 0 = 0} :=
    (ContinuousMap.measurable_eval 0) (measurableSet_singleton 0)
  rw [gwnLaw_def, ae_map_iff (continuous_gwnShift σ f).measurable.aemeasurable hzero]
  filter_upwards [ae_eval_zero_wienerMeasure 1] with w hw
  simp [hw, antiderivUnitInterval_apply_zero]

/-- **Increment law of Gaussian white noise**: for `IntegrableOn f (Set.Icc 0 1) volume` and
`s ≤ t` in `unitInterval`, the increment `γ ↦ γ t - γ s` under `gwnLaw σ f` has univariate
Gaussian law `gaussianReal (∫ u in s..t, f u) ⟨σ ^ 2 * (t - s), _⟩`. -/
theorem gwnLaw.hasLaw_sub_eval {σ : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) {s t : unitInterval} (hst : s ≤ t) :
    HasLaw (fun γ : C(unitInterval, ℝ) ↦ γ t - γ s)
      (gaussianReal (∫ u in (s : ℝ)..(t : ℝ), f u)
        ⟨σ ^ 2 * ((t : ℝ) - (s : ℝ)),
          mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst))⟩)
      (gwnLaw σ f) := by
  have hW := hasLaw_sub_eval_wienerMeasure 1 hst
  have haff :
      HasLaw (fun w : C(unitInterval, ℝ) ↦ σ * (w t - w s) + ∫ u in (s : ℝ)..(t : ℝ), f u)
        (gaussianReal (∫ u in (s : ℝ)..(t : ℝ), f u)
          ⟨σ ^ 2 * ((t : ℝ) - (s : ℝ)),
            mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst))⟩)
        stdWienerMeasure := by
    have hmul := gaussianReal_const_mul hW σ
    have hadd := gaussianReal_add_const hmul (∫ u in (s : ℝ)..(t : ℝ), f u)
    refine ⟨hadd.aemeasurable, hadd.map_eq.trans ?_⟩
    rw [mul_zero, zero_add]
    congr 1
    apply NNReal.eq
    change σ ^ 2 * (1 * ((t : ℝ) - (s : ℝ))) = σ ^ 2 * ((t : ℝ) - (s : ℝ))
    ring
  have heval_sub : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ t - γ s) := by fun_prop
  refine ⟨heval_sub.aemeasurable, ?_⟩
  rw [gwnLaw_def, Measure.map_map heval_sub (continuous_gwnShift σ f).measurable]
  have hcomp :
      (fun γ : C(unitInterval, ℝ) ↦ γ t - γ s) ∘
          (fun w : C(unitInterval, ℝ) ↦ σ • w + antiderivUnitInterval f) =
        fun w : C(unitInterval, ℝ) ↦ σ * (w t - w s) + ∫ u in (s : ℝ)..(t : ℝ), f u := by
    ext w
    simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul]
    rw [← antiderivUnitInterval_sub_apply hf s t]
    ring
  rw [hcomp, haff.map_eq]

end Definitions

end PaperLib.ProbabilityTheory
