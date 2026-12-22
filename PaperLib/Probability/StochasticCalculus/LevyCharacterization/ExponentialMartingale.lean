module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Probability.ConditionalExpectation

/-!
# Complex Lévy Exponential Process and Fourier Martingale Characterization

This module develops the complex Lévy exponential process associated with a real stochastic process
and proves the path-continuity-free Fourier martingale characterization of filtered pre-Brownian
motion on arbitrary raw filtrations:

1. **Complex Lévy exponential process (`ProbabilityTheory.levyComplexExp`)**: the process
   `M_t^(θ) = exp (i θ W_t + θ² t / 2)` for `θ : ℝ`, together with its defining identity,
   pointwise evaluation, zero-frequency normalization, exact complex modulus
   `‖levyComplexExp θ W t ω‖ = Real.exp (θ² t / 2)`, strong adaptation, and Bochner integrability
   on finite measure spaces.
2. **Forward martingale property**: for any filtered pre-Brownian motion `W` relative to `ℱ` under
   `P`, `levyComplexExp θ W` is a complex `ℱ`-martingale for every `θ : ℝ`
   (`TauCeti.Probability.IsFilteredPreBrownianReal.martingale_levyComplexExp`).
3. **Characteristic-function converse and equivalences**: on any probability space and raw
   filtration `ℱ`, an `ℱ`-adapted real process `W` with `W 0 =ᵐ[P] 0` is a filtered pre-Brownian
   motion if and only if `levyComplexExp θ W` is an `ℱ`-martingale for all `θ : ℝ`, yielding both
   the inline complex exponential equivalence and the exponential-martingale criterion for
   `IsBrownianReal`.

## Main declarations

* `ProbabilityTheory.levyComplexExp`, `ProbabilityTheory.levyComplexExp_def`,
  `ProbabilityTheory.levyComplexExp_apply`, `ProbabilityTheory.levyComplexExp_zero_left`,
  `ProbabilityTheory.norm_levyComplexExp`.
* `MeasureTheory.Adapted.stronglyAdapted_levyComplexExp`,
  `MeasureTheory.Adapted.integrable_levyComplexExp`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_levyComplexExp`.
* `ProbabilityTheory.isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp`,
  `ProbabilityTheory.isFilteredPreBrownianReal_iff_forall_martingale_cexp`,
  `ProbabilityTheory.isBrownianReal_of_forall_martingale_levyComplexExp`,
  `ProbabilityTheory.exists_nontrivial_levyComplexExp_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Complex Lévy exponential process -/

namespace ProbabilityTheory

section LevyComplexExp

variable {Ω : Type*}

/-- The complex Lévy exponential process `exp (i θ W_t + θ² t / 2)` associated with a real
stochastic process `W : ℝ≥0 → Ω → ℝ` and frequency parameter `θ : ℝ`. -/
def levyComplexExp (θ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * θ * W t ω + (1 / 2 : ℂ) * θ ^ 2 * t)

/-- Definitional formula for `levyComplexExp θ W` as a `ℂ`-valued process on `ℝ≥0 × Ω`. -/
theorem levyComplexExp_def (θ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    levyComplexExp θ W =
      fun t ω ↦ Complex.exp (Complex.I * θ * W t ω + (1 / 2 : ℂ) * θ ^ 2 * t) := by
  rfl

/-- Pointwise evaluation of `levyComplexExp θ W` at time `t` and sample `ω`. -/
@[simp, grind =]
theorem levyComplexExp_apply (θ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    levyComplexExp θ W t ω =
      Complex.exp (Complex.I * θ * W t ω + (1 / 2 : ℂ) * θ ^ 2 * t) := by
  rfl

/-- At zero frequency `θ = 0`, `levyComplexExp 0 W` is identically `1`. -/
@[simp]
theorem levyComplexExp_zero_left (W : ℝ≥0 → Ω → ℝ) :
    levyComplexExp 0 W = 1 := by
  ext t ω
  simp

/-- At time `t`, the complex modulus of `levyComplexExp θ W t ω` equals the deterministic factor
`Real.exp (θ ^ 2 * t / 2)`. -/
theorem norm_levyComplexExp (θ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖levyComplexExp θ W t ω‖ = Real.exp (θ ^ 2 * (t : ℝ) / 2) := by
  rw [levyComplexExp_apply, Complex.norm_exp]
  congr 1
  simp only [mul_assoc, Complex.add_re, Complex.I_mul_re, ← Complex.ofReal_mul, Complex.ofReal_im,
    neg_zero, zero_add, ← Complex.ofReal_pow]
  have heq : (1 / 2 : ℂ) * (((θ ^ 2 * (t : ℝ) : ℝ) : ℂ)) =
      ((θ ^ 2 * (t : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.ofReal_re]

end LevyComplexExp

end ProbabilityTheory

namespace MeasureTheory.Adapted

section LevyComplexExp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- The complex Lévy exponential process of an `ℱ`-adapted real process is strongly adapted to
`ℱ`. -/
theorem stronglyAdapted_levyComplexExp (hW : Adapted ℱ W) (θ : ℝ) :
    StronglyAdapted ℱ (levyComplexExp θ W) := fun t ↦
  (Complex.continuous_exp.measurable.comp
    (((Complex.continuous_ofReal.measurable.comp (hW t)).const_mul
      (Complex.I * θ)).add_const _)).stronglyMeasurable

/-- At every time `t`, the complex Lévy exponential process of an `ℱ`-adapted real process is
Bochner integrable under any finite measure `P`. -/
theorem integrable_levyComplexExp {P : Measure Ω} [IsFiniteMeasure P]
    (hW : Adapted ℱ W) (θ : ℝ) (t : ℝ≥0) :
    Integrable (levyComplexExp θ W t) P :=
  Integrable.of_bound ((hW.stronglyAdapted_levyComplexExp θ t).mono (ℱ.le t)).aestronglyMeasurable
    (Real.exp (θ ^ 2 * (t : ℝ) / 2))
    (Eventually.of_forall fun ω ↦ (norm_levyComplexExp θ W t ω).le)

end LevyComplexExp

end MeasureTheory.Adapted

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section LevyComplexExp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- For a filtered pre-Brownian motion `W` relative to `ℱ` under `P`, the complex Lévy exponential
process `levyComplexExp θ W` is a complex `ℱ`-martingale for every `θ : ℝ`. -/
theorem martingale_levyComplexExp (hW : IsFilteredPreBrownianReal ℱ W P) (θ : ℝ) :
    Martingale (levyComplexExp θ W) ℱ P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW.adapted.stronglyAdapted_levyComplexExp θ, fun {s t} hst ↦ ?_⟩
  let D : Ω → ℝ := W t - W s
  have hDm : Measurable D := hW.adapted.measurable.sub hW.adapted.measurable
  let Y : Ω → ℂ := fun ω ↦
    Complex.exp (Complex.I * θ * D ω + (1 / 2 : ℂ) * θ ^ 2 * ((t : ℝ) - s))
  have hYm : StronglyMeasurable[.comap D inferInstance] Y :=
    (Complex.continuous_exp.measurable.comp
      (((Complex.continuous_ofReal.measurable.comp (comap_measurable D)).const_mul
        (Complex.I * θ)).add_const _)).stronglyMeasurable
  have hYbnd : ∀ ω, ‖Y ω‖ ≤ Real.exp (θ ^ 2 * ((t : ℝ) - s) / 2) := fun ω ↦ by
    dsimp only [Y]
    have heq : Complex.I * θ * D ω + (1 / 2 : ℂ) * θ ^ 2 * ((t : ℝ) - s) =
        Complex.I * ((θ * D ω : ℝ) : ℂ) + ((θ ^ 2 * ((t : ℝ) - s) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.norm_exp]; simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add, le_refl]
  have hYint : Integrable Y P :=
    Integrable.of_bound (hYm.mono hDm.comap_le).aestronglyMeasurable
      (Real.exp (θ ^ 2 * ((t : ℝ) - s) / 2)) (Eventually.of_forall hYbnd)
  have hprod : levyComplexExp θ W t = fun ω ↦ levyComplexExp θ W s ω * Y ω := by
    ext ω
    simp only [levyComplexExp_apply, Y, D, Pi.sub_apply, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
    (ℱ.le s) (hW.adapted.stronglyAdapted_levyComplexExp θ s) hYint
    (Real.exp (θ ^ 2 * (s : ℝ) / 2))
    (Eventually.of_forall fun ω ↦ (norm_levyComplexExp θ W s ω).le)
  have hindep : P[Y | ℱ s] =ᵐ[P] fun _ ↦ ∫ ω, Y ω ∂P :=
    condExp_indep_eq hDm.comap_le (ℱ.le s) hYm (hW.indep_sub hst)
  have hintY : ∫ ω, Y ω ∂P = 1 := by
    have hYeq : Y = fun ω ↦ Complex.exp ((1 / 2 : ℂ) * θ ^ 2 * ((t : ℝ) - s)) *
        Complex.exp ((θ : ℂ) * D ω * Complex.I) := by
      ext ω; simp only [Y, ← Complex.exp_add]; congr 1; ring
    rw [hYeq, integral_const_mul]
    have hcf : ∫ ω, Complex.exp ((θ : ℂ) * D ω * Complex.I) ∂P =
        charFun (gaussianReal 0 (t - s)) θ := by
      rw [← (hW.hasLaw_sub_of_le hst).map_eq, charFun_apply_real,
        integral_map hDm.aemeasurable (by fun_prop)]
    rw [hcf, charFun_gaussianReal, ← Complex.exp_add]
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, NNReal.coe_sub hst,
      Complex.ofReal_sub]
    convert Complex.exp_zero
    ring
  rw [hprod]
  filter_upwards [hpull, hindep] with ω h1 h2
  simpa [h2, hintY] using h1

end LevyComplexExp

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Characteristic-function converse and exponential-martingale equivalences -/

section PrivateHelpers

private lemma isFilteredPreBrownianReal_of_forall_martingale_levyComplexExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hadp : Adapted ℱ W) (h0 : W 0 =ᵐ[P] 0)
    (hmart : ∀ θ : ℝ, Martingale (levyComplexExp θ W) ℱ P) :
    IsFilteredPreBrownianReal ℱ W P := by
  have hmeas_key : ∀ {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A),
      (P.restrict A).map (W t - W s) = (P A) • gaussianReal 0 (t - s) := by
    intro s t hst A hA
    have hD : Measurable (W t - W s) := hadp.measurable.sub hadp.measurable
    have : IsFiniteMeasure ((P A) • gaussianReal 0 (t - s)) := ⟨by simp [smul_apply]⟩
    apply Measure.ext_of_charFun
    ext θ
    rw [charFun_apply_real, integral_map hD.aemeasurable (by fun_prop),
      charFun_apply_real, integral_smul_measure, ← charFun_apply_real, charFun_gaussianReal]
    let f : Ω → ℂ := fun ω ↦ Complex.exp (-Complex.I * θ * W s ω - (1 / 2 : ℂ) * θ ^ 2 * t)
    have hfm : StronglyMeasurable[ℱ s] f :=
      (Complex.continuous_exp.measurable.comp
        (((Complex.continuous_ofReal.measurable.comp (hadp s)).const_mul
          (-Complex.I * θ)).sub_const _)).stronglyMeasurable
    have hfb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ Real.exp (-(θ ^ 2 * (t : ℝ) / 2)) :=
      .of_forall fun ω ↦ by
        dsimp only [f]
        have heq : -Complex.I * θ * W s ω - (1 / 2 : ℂ) * θ ^ 2 * t =
            Complex.I * ((-(θ * W s ω) : ℝ) : ℂ) + ((-(θ ^ 2 * (t : ℝ) / 2) : ℝ) : ℂ) := by
          push_cast; ring
        rw [heq, Complex.norm_exp]
        simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add, le_refl]
    have hfg_eq : (fun ω ↦ Complex.exp ((θ : ℂ) * (W t - W s) ω * Complex.I)) =
        fun ω ↦ f ω * levyComplexExp θ W t ω := by
      ext ω; simp only [f, levyComplexExp_apply, Pi.sub_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
      (ℱ.le s) hfm (hadp.integrable_levyComplexExp θ t) (Real.exp (-(θ ^ 2 * (t : ℝ) / 2))) hfb
    have hcond : P[fun ω ↦ Complex.exp ((θ : ℂ) * (W t - W s) ω * Complex.I) | ℱ s] =ᵐ[P]
        fun _ ↦ Complex.exp (-(1 / 2 : ℂ) * θ ^ 2 * ((t : ℝ) - s)) := by
      rw [hfg_eq]
      filter_upwards [hpull, (hmart θ).condExp_ae_eq hst] with ω h1 h2
      dsimp only [ContinuousLinearMap.mul_apply'] at h1
      rw [h1, h2]; simp only [f, levyComplexExp_apply, ← Complex.exp_add]; congr 1; ring
    have hint_char : Integrable (fun ω ↦ Complex.exp ((θ : ℂ) * (W t - W s) ω * Complex.I)) P :=
      Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by
          rw [show (θ : ℂ) * (W t - W s) ω * Complex.I =
            (((θ * (W t - W s) ω : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I])
    rw [← setIntegral_condExp (ℱ.le s) hint_char hA,
      setIntegral_congr_ae (ℱ.le s A hA) (hcond.mono fun ω hω _ ↦ hω), setIntegral_const]
    simp only [Measure.real, NNReal.coe_sub hst, Complex.ofReal_zero, mul_zero, zero_mul,
      zero_sub, Complex.ofReal_sub]
    congr 2; ring
  have hlaw : ∀ t : ℝ≥0, HasLaw (W t) (gaussianReal 0 t) P := fun t ↦ by
    refine ⟨hadp.measurable.aemeasurable, ?_⟩
    have hsub := hmeas_key (by simp : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
    simp only [Measure.restrict_univ, measure_univ, one_smul, tsub_zero] at hsub
    have hae : (W t - W 0) =ᵐ[P] W t := h0.mono fun ω hω ↦ by simp [hω]
    exact (Measure.map_congr hae.symm).trans hsub
  refine hadp.isFilteredPreBrownianReal hlaw (fun s t hst ↦ ?_)
  · rw [Indep_iff]
    intro B' A hB' hA
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB'
    have hD : Measurable (W t - W s) := hadp.measurable.sub hadp.measurable
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ B) (hmeas_key hst hA)
    have h2 := congrArg (fun μ : Measure ℝ ↦ μ B) (hmeas_key hst MeasurableSet.univ)
    simp only [Measure.map_apply hD hB, Measure.restrict_apply (hB.preimage hD),
      Measure.restrict_univ, measure_univ, one_smul, smul_apply, smul_eq_mul] at h1 h2
    rw [h1, ← h2, mul_comm]

end PrivateHelpers

namespace ProbabilityTheory

section ExponentialMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- An `ℱ`-adapted real process `W` on a probability space `(Ω, mΩ, P)` with `W 0 =ᵐ[P] 0` is a
filtered pre-Brownian motion relative to `ℱ` if and only if `levyComplexExp θ W` is a complex
`ℱ`-martingale for every `θ : ℝ` (without requiring path continuity). -/
theorem isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp
    (hadp : Adapted ℱ W) (h0 : W 0 =ᵐ[P] 0) :
    IsFilteredPreBrownianReal ℱ W P ↔ ∀ θ : ℝ, Martingale (levyComplexExp θ W) ℱ P :=
  ⟨fun hW θ ↦ hW.martingale_levyComplexExp θ,
    isFilteredPreBrownianReal_of_forall_martingale_levyComplexExp hadp h0⟩

/-- Inline complex exponential formulation: an `ℱ`-adapted real process `W` on a probability space
`(Ω, mΩ, P)` with `W 0 =ᵐ[P] 0` is a filtered pre-Brownian motion relative to `ℱ` if and only if
`fun t ω ↦ Complex.exp (Complex.I * θ * W t ω + (1 / 2 : ℂ) * θ ^ 2 * t)` is a complex
`ℱ`-martingale for every `θ : ℝ`. -/
theorem isFilteredPreBrownianReal_iff_forall_martingale_cexp
    (hadp : Adapted ℱ W) (h0 : W 0 =ᵐ[P] 0) :
    IsFilteredPreBrownianReal ℱ W P ↔
      ∀ θ : ℝ, Martingale
        (fun t ω ↦ Complex.exp (Complex.I * θ * W t ω + (1 / 2 : ℂ) * θ ^ 2 * t)) ℱ P := by
  simp_rw [← levyComplexExp_def]
  exact isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp hadp h0

/-- **Exponential-Martingale Criterion for `IsBrownianReal`**:
any `ℱ`-adapted real process `W` on a probability space `(Ω, mΩ, P)` with `P`-almost surely
continuous paths, `W 0 =ᵐ[P] 0`, and `levyComplexExp θ W` an `ℱ`-martingale for all `θ : ℝ` is a
real Brownian motion (`IsBrownianReal W P`). -/
theorem isBrownianReal_of_forall_martingale_levyComplexExp
    (hadp : Adapted ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (h0 : W 0 =ᵐ[P] 0)
    (hmart : ∀ θ : ℝ, Martingale (levyComplexExp θ W) ℱ P) :
    IsBrownianReal W P :=
  ⟨(isFilteredPreBrownianReal_of_forall_martingale_levyComplexExp hadp h0
    hmart).toIsPreBrownianReal, hc⟩

/-- **Standalone `[Nontrivial]` witness for `levyComplexExp`**: on the nontrivial Gaussian
probability space `(ℝ, gaussianReal 0 1)` with trivial filtration `⊥`, the zero process `X = 0`
has `levyComplexExp 0 X` an `(⊥, gaussianReal 0 1)`-martingale whereas `levyComplexExp 1 X` fails
the martingale property and has modulus `Real.exp (1 / 2) ≠ 1` at time `1`. -/
theorem exists_nontrivial_levyComplexExp_witness :
    Nontrivial ℝ ∧
      Martingale (levyComplexExp 0 (0 : ℝ≥0 → ℝ → ℝ)) ⊥ (gaussianReal 0 1) ∧
      ¬ Martingale (levyComplexExp 1 (0 : ℝ≥0 → ℝ → ℝ)) ⊥ (gaussianReal 0 1) ∧
      ‖levyComplexExp 1 (0 : ℝ≥0 → ℝ → ℝ) 1 0‖ = Real.exp (1 / 2) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [levyComplexExp_zero_left]
    exact ⟨fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ (condExp_const bot_le (1 : ℂ)).eventuallyEq⟩
  · intro hmart
    have heq := hmart.setIntegral_eq (zero_le_one : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
    simp only [levyComplexExp_apply, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_add,
      NNReal.coe_one, Complex.ofReal_one, mul_one, one_pow, NNReal.coe_zero,
      setIntegral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at heq
    have hre := congrArg Complex.re heq
    simp only [Complex.exp_zero, Complex.one_re] at hre
    have hexp : Complex.exp (1 / 2 : ℂ) = ((Real.exp (1 / 2) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
    rw [hexp, Complex.ofReal_re] at hre
    linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
  · simpa using norm_levyComplexExp 1 (0 : ℝ≥0 → ℝ → ℝ) 1 0

end ExponentialMartingale

end ProbabilityTheory

end
end
