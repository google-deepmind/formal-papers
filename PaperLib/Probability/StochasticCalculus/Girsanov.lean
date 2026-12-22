module

public import PaperLib.Probability.StochasticCalculus.Novikov

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.ExponentialMartingale
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Independence.CondExp

/-!
# Girsanov's Drift Transformation Theorem for Brownian Motion

This module formalizes Girsanov's change-of-measure theorem for general locally Brownian-integrable
predictable drifts `H ∈ LocallyBrownianIntegrable ℱ P` relative to a continuous filtered Brownian
motion `(ℱ, W, P)` over any finite horizon `T : ℝ≥0`:

1. **Drift-compensated process and Girsanov measure** (`ProbabilityTheory.girsanovDrift`,
   `ProbabilityTheory.girsanovMeasure`):
   $$W^H_t(\omega) \coloneqq W_t(\omega) - \int_0^{t \wedge T} H_s(\omega)\,\mathrm{d}s,
     \qquad \mathrm{d}\mathbb{Q} \coloneqq \mathcal{E}(H \bullet W)_T\,\mathrm{d}\mathbb{P}.$$
   We establish strong `ℱ`-adaptedness, sample-path continuity, mutual absolute continuity
   `ℚ ≪ ℙ` and `ℙ ≪ ℚ`, the probability-measure property when `∫ Z_T dP = 1`, and the density
   change-of-variables identity for set integrals.
2. **Complex exponential martingale under `ℙ`**: via a four-stage approximation
   (bounded simple holdings → bounded predictable integrands → bounded quadratic variation →
   general horizon-martingale `Z_{· ∧ T}` by Pratt/Scheffé dominated convergence), we prove that
   $$M^\theta_t \coloneqq \exp\!\left(i\theta W^H_t + \tfrac{1}{2}\theta^2 t\right)
     \mathcal{E}(H \bullet W)_{t \wedge T}$$
   is a complex `(ℱ, ℙ)`-martingale for every `θ : ℝ`.
3. **Girsanov's theorem and corollaries** (`isFilteredPreBrownianReal_girsanovDrift`,
   `isBrownianReal_girsanovDrift`, `isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc`,
   `isFilteredPreBrownianReal_girsanovDrift_of_novikov`): Bayes' rule converts the `ℙ`-martingale
   property of `M^\theta` into the `ℚ`-martingale property of `levyComplexExp θ W^H` for all
   `θ : ℝ`, and the exponential-martingale Lévy characterization identifies `W^H` as a continuous
   filtered Brownian motion on `(ℱ, ℚ)`.
4. **Canonical Wiener-space witness** (`ProbabilityTheory.exists_gluedWiener_girsanov_witness`):
   for constant unit drift `H = 1` on `[0, 1]`, `W^1` is a Brownian motion under `ℚ` and fails to
   be pre-Brownian under `ℙ`, while `W` fails to be pre-Brownian under `ℚ`.

## Main declarations

* `ProbabilityTheory.girsanovDrift`
* `ProbabilityTheory.girsanovMeasure`
* `ProbabilityTheory.isProbabilityMeasure_girsanovMeasure`
* `ProbabilityTheory.girsanovMeasure_absolutelyContinuous`
* `ProbabilityTheory.absolutelyContinuous_girsanovMeasure`
* `ProbabilityTheory.setIntegral_girsanovMeasure_eq`
* `TauCeti.Probability.IsFilteredPreBrownianReal.isFilteredPreBrownianReal_girsanovDrift`
* `TauCeti.Probability.IsFilteredPreBrownianReal.isBrownianReal_girsanovDrift`
* `IsFilteredPreBrownianReal.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc`
* `TauCeti.Probability.IsFilteredPreBrownianReal.isFilteredPreBrownianReal_girsanovDrift_of_novikov`
* `ProbabilityTheory.exists_gluedWiener_girsanov_witness`

## References

* Long Li, Bruno Deremble, Noé Lahaye, Etienne Mémin, *Stochastic data-driven parameterization
  of unresolved mesoscale eddies*, arXiv:2207.12281 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Drift-compensated process and Girsanov change-of-measure API -/

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Drift-compensated process `W^H_t(ω) = W_t(ω) - ∫ s in Ioc 0 (min t T), H s ω ∂nnvolume`
associated with a process `W`, a drift `H`, and a finite horizon `T : ℝ≥0`. -/
noncomputable def girsanovDrift (W H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  W t ω - ∫ s in Ioc 0 (min t T), H s ω ∂nnvolume

/-- Definitional unfolding lemma for `ProbabilityTheory.girsanovDrift`. -/
theorem girsanovDrift_def (W H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    girsanovDrift W H T =
      fun t ω ↦ W t ω - ∫ s in Ioc 0 (min t T), H s ω ∂nnvolume := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.girsanovDrift`. -/
@[simp, grind =] theorem girsanovDrift_apply (W H : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    girsanovDrift W H T t ω = W t ω - ∫ s in Ioc 0 (min t T), H s ω ∂nnvolume := by rfl

/-- At time `0`, `girsanovDrift W H T` agrees with `W 0`. -/
@[grind =] theorem girsanovDrift_zero (W H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    girsanovDrift W H T 0 ω = W 0 ω := by
  simp [girsanovDrift_apply]

/-- For zero drift, `girsanovDrift W 0 T` equals `W`. -/
@[simp] theorem girsanovDrift_zero_drift (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    girsanovDrift W 0 T = W := by
  ext t ω; simp [girsanovDrift_apply]

private lemma isStronglyPredictable_const_one {ℱ : Filtration ℝ≥0 mΩ} :
    IsStronglyPredictable ℱ (1 : ℝ≥0 → Ω → ℝ) :=
  show StronglyMeasurable[ℱ.predictable] (Function.uncurry (1 : ℝ≥0 → Ω → ℝ)) from
    stronglyMeasurable_const

/-- Strong `ℱ`-adaptedness of `girsanovDrift W H T` when `W` is strongly adapted and `H` is
strongly predictable. -/
theorem stronglyAdapted_girsanovDrift {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : StronglyAdapted ℱ W) (hH : IsStronglyPredictable ℱ H) (T : ℝ≥0) :
    StronglyAdapted ℱ (girsanovDrift W H T) := by
  intro t
  have hcov : IsStronglyPredictable ℱ (itoCovariation H (1 : ℝ≥0 → Ω → ℝ)) :=
    isStronglyPredictable_itoCovariation hH isStronglyPredictable_const_one
  have hint : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in Ioc 0 (min t T), H s ω ∂nnvolume) := by
    have heq : (fun ω ↦ ∫ s in Ioc 0 (min t T), H s ω ∂nnvolume) =
        itoCovariation H (1 : ℝ≥0 → Ω → ℝ) (min t T) := by
      ext ω; simp [itoCovariation_apply]
    rw [heq]
    exact (hcov.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T))
  exact (hW t).sub hint

/-- Almost-sure sample-path continuity of `girsanovDrift W H T` when `W` is `P`-a.s. continuous
and `H ∈ LocallyBrownianIntegrable ℱ P`. -/
theorem ae_continuous_girsanovDrift {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W H : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ girsanovDrift W H T t ω) := by
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ S ↦ by
      rw [show (0 : ℝ) = (0 : ℝ≥0).toReal from rfl,
        Measure.comap_coe_nnreal_restrict_Ioc _ 0 S, ← timeMeasure_def]
      exact memLp_const 1⟩
  filter_upwards [hc, ae_continuous_itoCovariation hH h1_loc] with ω hWω hIω
  have hIeq (t : ℝ≥0) : ∫ s in Ioc 0 (min t T), H s ω ∂nnvolume =
      itoCovariation H (1 : ℝ≥0 → Ω → ℝ) (min t T) ω := by
    simp [itoCovariation_apply]
  change Continuous (fun t ↦ W t ω - ∫ s in Ioc 0 (min t T), H s ω ∂nnvolume)
  simp_rw [hIeq]
  exact hWω.sub (hIω.comp (continuous_id.min continuous_const))

/-- Girsanov tilted measure `dℚ = Z_T dℙ`, implemented via `Measure.withDensity`. -/
noncomputable def girsanovMeasure (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Measure Ω :=
  P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))

/-- Definitional unfolding lemma for `ProbabilityTheory.girsanovMeasure`. -/
theorem girsanovMeasure_def (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    girsanovMeasure P Z T = P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)) := by rfl

/-- Evaluation of `girsanovMeasure P Z T` on a measurable set `s`. -/
@[simp, grind =] theorem girsanovMeasure_apply (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    {s : Set Ω} (hs : MeasurableSet s) :
    girsanovMeasure P Z T s = ∫⁻ ω in s, ENNReal.ofReal (Z T ω) ∂P := by
  rw [girsanovMeasure_def, withDensity_apply _ hs]

/-- `girsanovMeasure P Z T` is always absolutely continuous with respect to `P`. -/
theorem girsanovMeasure_absolutelyContinuous (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    girsanovMeasure P Z T ≪ P :=
  withDensity_absolutelyContinuous _ _

/-- When `Z T` is `P`-a.e. measurable and `P`-a.e. strictly positive, `P` is absolutely continuous
with respect to `girsanovMeasure P Z T`. -/
theorem absolutelyContinuous_girsanovMeasure {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hZ_aem : AEMeasurable (Z T) P) (hZ_pos : ∀ᵐ ω ∂P, 0 < Z T ω) :
    P ≪ girsanovMeasure P Z T := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
  have hof : AEMeasurable (fun ω ↦ ENNReal.ofReal (Z T ω)) (P.restrict s) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hZ_aem.restrict
  rw [girsanovMeasure_apply P Z T hs, lintegral_eq_zero_iff' hof] at hQs
  have hzero : ∀ᵐ ω ∂P.restrict s, False := by
    filter_upwards [hQs, ae_restrict_of_ae hZ_pos] with ω h0 hpos
    exact (ENNReal.ofReal_pos.mpr hpos).ne' h0
  rw [ae_iff] at hzero
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hzero
  exact hzero

/-- `girsanovMeasure P Z T` is a probability measure whenever `Z T` is nonnegative `P`-a.e.,
integrable, and satisfies `∫ ω, Z T ω ∂P = 1`. -/
theorem isProbabilityMeasure_girsanovMeasure {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hZ_int : Integrable (Z T) P) (hZ_nn : 0 ≤ᵐ[P] Z T) (hZ_one : ∫ ω, Z T ω ∂P = 1) :
    IsProbabilityMeasure (girsanovMeasure P Z T) :=
  ⟨by
    rw [girsanovMeasure_apply P Z T MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ_int hZ_nn, hZ_one, ENNReal.ofReal_one]⟩

/-- Set-integral change of variables under `girsanovMeasure P Z T`. -/
theorem setIntegral_girsanovMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hZ_aem : AEMeasurable (Z T) P)
    (hZ_nn : ∀ᵐ ω ∂P, 0 ≤ Z T ω) {A : Set Ω} (hA : MeasurableSet A) (f : Ω → E) :
    ∫ ω in A, f ω ∂(girsanovMeasure P Z T) = ∫ ω in A, (Z T ω) • f ω ∂P := by
  have hof : AEMeasurable (fun ω ↦ ENNReal.ofReal (Z T ω)) (P.restrict A) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hZ_aem.restrict
  rw [girsanovMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hof
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f hA]
  refine setIntegral_congr_ae hA (hZ_nn.mono fun ω hnn _ ↦ ?_)
  rw [ENNReal.toReal_ofReal hnn]

end ProbabilityTheory

/-! ### Private helpers for the complex exponential martingale under `P` -/

section PrivateHelpers

/-- Auxiliary complex exponential process `exp (i θ (W_t - ∫_0^t H_s ds) + θ² t / 2) * Z_t`. -/
private noncomputable def girsanovComplexExp {Ω : Type*} (W H Z : ℝ≥0 → Ω → ℝ) (θ : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * θ * ((W t ω - ∫ s in Ioc 0 t, H s ω ∂nnvolume : ℝ) : ℂ) +
    (1 / 2 : ℂ) * θ ^ 2 * t) * (Z t ω : ℂ)

private lemma norm_girsanovComplexExp {Ω : Type*} {W H Z : ℝ≥0 → Ω → ℝ} {θ : ℝ} {t : ℝ≥0} {ω : Ω}
    (hZ : 0 ≤ Z t ω) :
    ‖girsanovComplexExp W H Z θ t ω‖ = Real.exp ((1 / 2) * θ ^ 2 * (t : ℝ)) * Z t ω := by
  rw [girsanovComplexExp, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hZ]
  congr 2
  simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, pow_two]

private lemma girsanovComplexExp_aestronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : LocallyBrownianIntegrable ℱ P H) (θ : ℝ)
    (t : ℝ≥0) :
    AEStronglyMeasurable (girsanovComplexExp W H (hW.stochasticExp H) θ t) P := by
  have hI : StronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 t, H s ω ∂nnvolume) := by
    have heq : (fun ω ↦ ∫ s in Ioc 0 t, H s ω ∂nnvolume) =
        itoCovariation H (1 : ℝ≥0 → Ω → ℝ) t := by ext ω; simp [itoCovariation_apply]
    rw [heq]
    exact ((isStronglyPredictable_itoCovariation hH.isStronglyPredictable
      isStronglyPredictable_const_one).stronglyAdapted t).mono (ℱ.le t)
  have hW_sm : StronglyMeasurable (W t) := ((hW.adapted t).stronglyMeasurable).mono (ℱ.le t)
  have hZ_sm : StronglyMeasurable (hW.stochasticExp H t) :=
    ((hW.isStronglyPredictable_stochasticExp hH.isStronglyPredictable).stronglyAdapted t).mono
      (ℱ.le t)
  have harg : StronglyMeasurable (fun ω ↦ Complex.I * θ * ((W t ω -
      ∫ s in Ioc 0 t, H s ω ∂nnvolume : ℝ) : ℂ) + (1 / 2 : ℂ) * θ ^ 2 * t) :=
    ((Complex.continuous_ofReal.comp_stronglyMeasurable (hW_sm.sub hI)).const_mul _).add
      stronglyMeasurable_const
  exact ((Complex.continuous_exp.comp_stronglyMeasurable harg).mul
    (Complex.continuous_ofReal.comp_stronglyMeasurable hZ_sm)).aestronglyMeasurable

/-- Uniform `L²` bound on `girsanovComplexExp` under `itoQuadVar H t ≤ B` a.s. -/
private lemma lintegral_sq_norm_girsanovComplexExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {t : ℝ≥0} {B : ℝ}
    (hQB : ∀ᵐ ω ∂P, itoQuadVar H t ω ≤ B) (θ : ℝ) :
    ∫⁻ ω, ‖girsanovComplexExp W H (hW.stochasticExp H) θ t ω‖ₑ ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal (Real.exp (θ ^ 2 * (t : ℝ) + B)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h2 := hW.memLp_stochasticExp_of_itoQuadVar_le hc hH hQB (p := 2) one_le_two
  have hZ_L2 : MemLp (hW.stochasticExp H t) 2 P := by
    simpa only [ENNReal.ofReal_ofNat] using h2.1
  have hZ_sq_le : ∫ ω, (hW.stochasticExp H t ω) ^ 2 ∂P ≤ Real.exp B := by
    have hpow : (fun ω ↦ (hW.stochasticExp H t ω) ^ 2) =
        fun ω ↦ (hW.stochasticExp H t ω) ^ (2 : ℝ) := by
      ext ω; exact (Real.rpow_natCast _ 2).symm
    rw [hpow]
    simpa only [show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num, one_mul] using h2.2
  have hpt (ω : Ω) : ‖girsanovComplexExp W H (hW.stochasticExp H) θ t ω‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (Real.exp (θ ^ 2 * (t : ℝ)) * (hW.stochasticExp H t ω) ^ 2) := by
    have hZnn : 0 ≤ hW.stochasticExp H t ω := (hW.stochasticExp_pos H t ω).le
    rw [ENNReal.rpow_two, ← eNorm_pow, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm, norm_pow, norm_girsanovComplexExp hZnn, mul_pow, ← Real.exp_natCast_mul]
    congr 1
    rw [show ((2 : ℕ) : ℝ) * (1 / 2 * θ ^ 2 * (t : ℝ)) = θ ^ 2 * (t : ℝ) by push_cast; ring]
  calc ∫⁻ ω, ‖girsanovComplexExp W H (hW.stochasticExp H) θ t ω‖ₑ ^ (2 : ℝ) ∂P
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (θ ^ 2 * (t : ℝ)) * (hW.stochasticExp H t ω) ^ 2) ∂P :=
        lintegral_congr hpt
    _ = ENNReal.ofReal (∫ ω, Real.exp (θ ^ 2 * (t : ℝ)) * (hW.stochasticExp H t ω) ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hZ_L2.integrable_sq.const_mul _)
          (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).symm
    _ ≤ ENNReal.ofReal (Real.exp (θ ^ 2 * (t : ℝ) + B)) := by
        rw [integral_const_mul, Real.exp_add]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hZ_sq_le (Real.exp_pos _).le)

/-- `L²((timeMeasure t).prod P)` convergence of predictable integrands implies convergence in
measure of their cumulative time integrals `∫ s in Ioc 0 t, H_m s ω ∂nnvolume`. -/
private lemma tendstoInMeasure_integral_Ioc_of_tendsto_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {Hm : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hHm_bi : ∀ m, BrownianIntegrable ℱ P (Hm m)) (hH_bi : BrownianIntegrable ℱ P H)
    (hL2 : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun m ω ↦ ∫ s in Ioc 0 t, Hm m s ω ∂nnvolume) atTop
      (fun ω ↦ ∫ s in Ioc 0 t, H s ω ∂nnvolume) := by
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ S ↦ by
      rw [show (0 : ℝ) = (0 : ℝ≥0).toReal from rfl,
        Measure.comap_coe_nnreal_restrict_Ioc _ 0 S, ← timeMeasure_def]; exact memLp_const 1⟩
  have hL1_prod : Tendsto (fun m ↦ eLpNorm (Function.uncurry (Hm m) - Function.uncurry H) 1
      ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hfin : ((timeMeasure t).prod P) univ ≠ ∞ := measure_ne_top _ _
    have hupper : Tendsto (fun m ↦
        eLpNorm (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure t).prod P) *
          ((timeMeasure t).prod P univ) ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (ENNReal.Tendsto.mul_const hL2 (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
      fun m ↦ ?_
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (timeMeasure t).prod P) (p := 1)
      (q := 2) (by norm_num) (((hHm_bi m).memLp_timeMeasure t).sub
        (hH_bi.memLp_timeMeasure t)).aestronglyMeasurable
    simpa only [ENNReal.toReal_one, ENNReal.toReal_ofNat] using hle
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1_prod (fun _ ↦ bot_le)
      fun m ↦ ?_)
  have hd := ((hHm_bi m).memLp_timeMeasure t).sub (hH_bi.memLp_timeMeasure t)
  have hsm_I (G : ℝ≥0 → Ω → ℝ) (hG : IsStronglyPredictable ℱ G) :
      AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 t, G s ω ∂nnvolume) P := by
    have heq : (fun ω ↦ ∫ s in Ioc 0 t, G s ω ∂nnvolume) =
        itoCovariation G (1 : ℝ≥0 → Ω → ℝ) t := by ext ω; simp [itoCovariation_apply]
    rw [heq]
    exact (((isStronglyPredictable_itoCovariation hG
      isStronglyPredictable_const_one).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm ((hsm_I (Hm m) (hHm_bi m).isStronglyPredictable).sub
      (hsm_I H hH_bi.isStronglyPredictable)),
    eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable,
    lintegral_prod_symm _ hd.aestronglyMeasurable.eNorm]
  refine lintegral_mono_ae ?_
  filter_upwards [(hHm_bi m).locallyBrownianIntegrable.ae_integrableOn_mul h1_loc,
    hH_bi.locallyBrownianIntegrable.ae_integrableOn_mul h1_loc] with ω h1 h2
  have h1' : IntegrableOn (fun s ↦ Hm m s ω) (Ioc 0 t) nnvolume := by
    simpa only [Pi.one_apply, mul_one] using h1 t
  have h2' : IntegrableOn (fun s ↦ H s ω) (Ioc 0 t) nnvolume := by
    simpa only [Pi.one_apply, mul_one] using h2 t
  rw [Pi.sub_apply, ← integral_sub h1' h2', timeMeasure_def, ← nnvolume_def]
  exact eNorm_integral_le_lintegral_eNorm _

/-- Grid containment helper for a strict sub-interval `η k < η (k + 1)` with `k < n` on the refined
grid `η j = if j ≤ n then min (max (τ j) s) t else t`. -/
private lemma refined_grid_subinterval_le {n : ℕ} {τ : ℕ → ℝ≥0} {s t : ℝ≥0}
    {k : ℕ} (hkn : k < n)
    (hlt : (if k ≤ n then min (max (τ k) s) t else t) <
      (if k + 1 ≤ n then min (max (τ (k + 1)) s) t else t)) :
    τ k ≤ (if k ≤ n then min (max (τ k) s) t else t) ∧
      (if k + 1 ≤ n then min (max (τ (k + 1)) s) t else t) ≤ τ (k + 1) := by
  have hk1 : k + 1 ≤ n := Nat.succ_le_of_lt hkn
  rw [ite_eq_left hkn.le, ite_eq_left hk1] at hlt ⊢
  have hηk_lt : min (max (τ k) s) t < t := hlt.trans_le (min_le_right _ _)
  have hηk_eq : min (max (τ k) s) t = max (τ k) s :=
    min_eq_left ((min_lt_iff.mp hηk_lt).resolve_right (lt_irrefl t)).le
  refine ⟨by rw [hηk_eq]; exact le_max_left _ _, min_le_of_left_le (max_le le_rfl ?_)⟩
  have hlt' : max (τ k) s < max (τ (k + 1)) s :=
    lt_of_not_ge fun hge ↦ hlt.not_ge (min_le_min_right t hge)
  exact le_of_not_ge fun hge ↦
    hlt'.not_ge (max_le (hge.trans (le_max_right _ _)) (le_max_right _ _))

/-- Algebraic one-step increment factorization for `girsanovComplexExp` on a simple bounded holding
over the refined grid `η j = if j ≤ n then min (max (τ j) s) t else t`. -/
private lemma girsanovComplexExp_simpleHolding_step_factor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {K : ℝ} {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (hτ_mono : MonotoneOn τ (Set.Iic n)) (hH_pred : IsStronglyPredictable ℱ (simpleHolding τ n a))
    (hH_bdd : ∀ r ω, |simpleHolding τ n a r ω| ≤ K) (θ : ℝ) {s t : ℝ≥0}
    (k : ℕ) (hk : k < n + 1) (ω : Ω) :
    let H := simpleHolding τ n a
    let Z₀ (u : ℝ≥0) (ω' : Ω) : ℝ :=
      Real.exp (simpleGains τ n a W u ω' - (1 / 2) * itoQuadVar H u ω')
    let η (j : ℕ) : ℝ≥0 := if j ≤ n then min (max (τ j) s) t else t
    let c (j : ℕ) (ω' : Ω) : ℝ := if j < n ∧ τ j ≤ η j then a j ω' else 0
    girsanovComplexExp W H Z₀ θ (η (k + 1)) ω = girsanovComplexExp W H Z₀ θ (η k) ω *
      Complex.exp (((c k ω : ℂ) + Complex.I * θ) * (W (η (k + 1)) ω - W (η k) ω : ℝ) -
        (1 / 2 : ℂ) * ((c k ω : ℂ) + Complex.I * θ) ^ 2 *
          (((η (k + 1) : ℝ) - (η k : ℝ) : ℝ) : ℂ)) := by
  intro H Z₀ η c
  have hη_mono : MonotoneOn η (Set.Iic (n + 1)) := fun i hi j hj hij ↦ by
    dsimp only [η]
    split_ifs with hi' hj'
    · exact min_le_min_right t (max_le_max_right s (hτ_mono hi' hj' hij))
    · exact min_le_right _ _
    · omega
    · exact le_rfl
  have hle : η k ≤ η (k + 1) := hη_mono (Nat.le_of_lt hk) hk (Nat.le_succ k)
  rcases eq_or_lt_of_le hle with heq | hlt
  · simp [heq]
  have hH_on (r : ℝ≥0) (hr : r ∈ Ioc (η k) (η (k + 1))) : H r ω = c k ω := by
    by_cases hkn : k < n
    · obtain ⟨hτk_le, hηk1_le⟩ := refined_grid_subinterval_le hkn hlt
      have hr_mem : r ∈ Ioc (τ k) (τ (k + 1)) := ⟨hτk_le.trans_lt hr.1, hr.2.trans hηk1_le⟩
      have hck : c k ω = a k ω := by dsimp only [c]; exact ite_eq_left ⟨hkn, hτk_le⟩
      rw [hck]; dsimp only [H]; exact simpleHolding_of_mem_Ioc hτ_mono hkn hr_mem ω
    · have hkn_eq : k = n := by omega
      have hck : c k ω = 0 := by simp [c, hkn]
      have hτn_lt : τ n < r := by
        have h1 := hr.1; dsimp only [η] at h1
        rw [hkn_eq, ite_eq_left le_rfl, min_lt_iff] at h1
        have h2 := hr.2; dsimp only [η] at h2; rw [hkn_eq, ite_eq_right (by omega)] at h2
        exact (le_max_left _ _).trans_lt (h1.resolve_right (not_lt_of_ge h2))
      rw [hck]; dsimp only [H]; rw [simpleHolding_def]
      exact sum_eq_zero fun j hj ↦ indicator_of_notMem (fun (hrj : r ∈ Ioc (τ j) (τ (j + 1))) ↦
        not_lt_of_ge (hrj.2.trans (hτ_mono (mem_range.mp hj) (Set.mem_Iic.mpr le_rfl)
          (mem_range.mp hj))) hτn_lt) _
  have hH_int (u : ℝ≥0) : IntegrableOn (fun r ↦ H r ω) (Ioc 0 u) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      ((((hH_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)) K
      (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact hH_bdd r ω)
  have hH_sq_int (u : ℝ≥0) : IntegrableOn (fun r ↦ (H r ω) ^ 2) (Ioc 0 u) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      (((((hH_pred.pow 2).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)) (K ^ 2)
      (.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd r ω) 2)
  have hdrift : (∫ r in Ioc 0 (η (k + 1)), H r ω ∂nnvolume) -
      (∫ r in Ioc 0 (η k), H r ω ∂nnvolume) = c k ω * ((η (k + 1) : ℝ) - (η k : ℝ)) := by
    rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := η k)) hle,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hH_int (η k))
        ((hH_int (η (k + 1))).mono_set (Ioc_subset_Ioc_left (zero_le (a := η k)))),
      add_sub_cancel_left, setIntegral_congr_fun measurableSet_Ioc hH_on, setIntegral_const,
      smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hle, mul_comm]
  have hqv : itoQuadVar H (η (k + 1)) ω - itoQuadVar H (η k) ω =
      (c k ω) ^ 2 * ((η (k + 1) : ℝ) - (η k : ℝ)) := by
    rw [itoQuadVar_apply, itoQuadVar_apply, ← Ioc_union_Ioc_eq_Ioc (zero_le (a := η k)) hle,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hH_sq_int (η k))
        ((hH_sq_int (η (k + 1))).mono_set (Ioc_subset_Ioc_left (zero_le (a := η k)))),
      add_sub_cancel_left,
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [hH_on r hr],
      setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub hle, mul_comm]
  have hsg : simpleGains τ n a W (η (k + 1)) ω - simpleGains τ n a W (η k) ω =
      c k ω * (W (η (k + 1)) ω - W (η k) ω) := by
    rw [simpleGains_def, simpleGains_def, ← sum_sub_distrib]
    by_cases hkn : k < n
    · obtain ⟨hτk_le, hηk1_le⟩ := refined_grid_subinterval_le hkn hlt
      rw [sum_eq_single k (fun j hj hjk ↦ ?_) (fun h ↦ absurd (mem_range.mpr hkn) h)]
      · have hck : c k ω = a k ω := by dsimp only [c]; exact ite_eq_left ⟨hkn, hτk_le⟩
        rw [hck, min_eq_right hηk1_le, min_eq_left (hτk_le.trans hle),
          min_eq_right (hle.trans hηk1_le), min_eq_left hτk_le]; ring
      · have hj_lt : j < n := mem_range.mp hj
        rcases lt_or_gt_of_ne hjk with hlt' | hgt'
        · have hj1 : τ (j + 1) ≤ η k := (hτ_mono hj_lt (Nat.le_of_lt hkn) hlt').trans hτk_le
          have hj0 : τ j ≤ η k := (hτ_mono (Nat.le_of_lt hj_lt) hj_lt (Nat.le_succ j)).trans hj1
          rw [min_eq_left (hj1.trans hle), min_eq_left (hj0.trans hle),
            min_eq_left hj1, min_eq_left hj0, sub_self]
        · have hj0 : η (k + 1) ≤ τ j := hηk1_le.trans (hτ_mono hkn (Nat.le_of_lt hj_lt) hgt')
          have hj1 : η (k + 1) ≤ τ (j + 1) :=
            hj0.trans (hτ_mono (Nat.le_of_lt hj_lt) hj_lt (Nat.le_succ j))
          rw [min_eq_right hj1, min_eq_right hj0, min_eq_right (hle.trans hj1),
            min_eq_right (hle.trans hj0), sub_self, sub_self, mul_zero, sub_self]
    · have hkn_eq : k = n := by omega
      have hck : c k ω = 0 := by simp [c, hkn]
      have hτn_le : τ n ≤ η k := by
        have h1 := hlt; dsimp only [η] at h1
        rw [hkn_eq, ite_eq_left le_rfl, ite_eq_right (by omega), min_lt_iff] at h1
        have h2 := h1.resolve_right (lt_irrefl t)
        dsimp only [η]; rw [hkn_eq, ite_eq_left le_rfl, min_eq_left h2.le]
        exact le_max_left _ _
      rw [hck, zero_mul]
      refine sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < n := mem_range.mp hj
      have hj1 : τ (j + 1) ≤ η k :=
        (hτ_mono hj_lt (Set.mem_Iic.mpr le_rfl) hj_lt).trans hτn_le
      have hj0 : τ j ≤ η k := (hτ_mono (Nat.le_of_lt hj_lt) hj_lt (Nat.le_succ j)).trans hj1
      rw [min_eq_left (hj1.trans hle), min_eq_left (hj0.trans hle),
        min_eq_left hj1, min_eq_left hj0, sub_self]
  dsimp only [girsanovComplexExp, Z₀]
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    mul_assoc, ← Complex.exp_add]
  congr 1
  have hdrift_c : ((∫ r in Ioc 0 (η (k + 1)), H r ω ∂nnvolume : ℝ) : ℂ) =
      (∫ r in Ioc 0 (η k), H r ω ∂nnvolume : ℝ) +
        (c k ω : ℂ) * (((η (k + 1) : ℝ) - (η k : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast eq_add_of_sub_eq' hdrift
  have hqv_c : (itoQuadVar H (η (k + 1)) ω : ℂ) =
      (itoQuadVar H (η k) ω : ℂ) +
        (c k ω : ℂ) ^ 2 * (((η (k + 1) : ℝ) - (η k : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast eq_add_of_sub_eq' hqv
  have hsg_c : (simpleGains τ n a W (η (k + 1)) ω : ℂ) =
      (simpleGains τ n a W (η k) ω : ℂ) +
        (c k ω : ℂ) * ((W (η (k + 1)) ω - W (η k) ω : ℝ) : ℂ) := by
    exact_mod_cast eq_add_of_sub_eq' hsg
  push_cast
  rw [hdrift_c, hqv_c, hsg_c]
  push_cast
  linear_combination (1 / 2 : ℂ) * (θ : ℂ) ^ 2 * ((η (k + 1) : ℝ) - (η k : ℝ)) * Complex.I_sq

/-- Strong `ℱ u`-measurability of `girsanovComplexExp` evaluated on the explicit `simpleGains`
stochastic exponential of a simple holding. -/
private lemma stronglyMeasurable_girsanovComplexExp_simpleGains {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (hW_sm : StronglyAdapted ℱ W) (hτ_mono : MonotoneOn τ (Set.Iic n))
    (ha_sm : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hH_pred : IsStronglyPredictable ℱ (simpleHolding τ n a)) (θ : ℝ) (u : ℝ≥0) :
    StronglyMeasurable[ℱ u] (girsanovComplexExp W (simpleHolding τ n a)
      (fun r ω ↦ Real.exp (simpleGains τ n a W r ω -
        (1 / 2) * itoQuadVar (simpleHolding τ n a) r ω)) θ u) := by
  let H := simpleHolding τ n a
  have hI : StronglyMeasurable[ℱ u] (fun ω ↦ ∫ r in Ioc 0 u, H r ω ∂nnvolume) := by
    have heq : (fun ω ↦ ∫ r in Ioc 0 u, H r ω ∂nnvolume) =
        itoCovariation H (1 : ℝ≥0 → Ω → ℝ) u := by ext ω; simp [itoCovariation_apply]
    rw [heq]
    exact (isStronglyPredictable_itoCovariation hH_pred
      isStronglyPredictable_const_one).stronglyAdapted u
  have hsg : StronglyMeasurable[ℱ u] (simpleGains τ n a W u) := by
    have heq : simpleGains τ n a W u = fun ω ↦ ∑ j ∈ range n,
        a j ω * (W (min (τ (j + 1)) u) ω - W (min (τ j) u) ω) := by
      ext ω; exact simpleGains_def τ n a W u ω
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_
    have hj_lt : j < n := mem_range.mp hj
    by_cases hle : τ j ≤ u
    · exact ((ha_sm j hj_lt).mono (ℱ.mono hle)).mul
        (((hW_sm _).mono (ℱ.mono (min_le_right _ _))).sub
          ((hW_sm _).mono (ℱ.mono (min_le_right _ _))))
    · have hgt : u ≤ τ j := (lt_of_not_ge hle).le
      have hgt1 : u ≤ τ (j + 1) :=
        hgt.trans (hτ_mono (Nat.le_of_lt hj_lt) hj_lt (Nat.le_succ j))
      have h0 : (fun ω ↦ a j ω * (W (min (τ (j + 1)) u) ω - W (min (τ j) u) ω)) = 0 := by
        ext ω; rw [min_eq_right hgt1, min_eq_right hgt, sub_self, mul_zero]; rfl
      rw [h0]; exact stronglyMeasurable_const
  have hZ₀ : StronglyMeasurable[ℱ u]
      (fun ω ↦ Real.exp (simpleGains τ n a W u ω - (1 / 2) * itoQuadVar H u ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (hsg.sub (((isStronglyPredictable_itoQuadVar hH_pred).stronglyAdapted u).const_mul _))
  have harg : StronglyMeasurable[ℱ u] (fun ω ↦ Complex.I * θ *
      ((W u ω - ∫ r in Ioc 0 u, H r ω ∂nnvolume : ℝ) : ℂ) + (1 / 2 : ℂ) * θ ^ 2 * u) :=
    ((Complex.continuous_ofReal.comp_stronglyMeasurable ((hW_sm u).sub hI)).const_mul _).add
      stronglyMeasurable_const
  exact (Complex.continuous_exp.comp_stronglyMeasurable harg).mul
    (Complex.continuous_ofReal.comp_stronglyMeasurable hZ₀)

/-- **Step 1 (Simple bounded holdings)**: for `H = simpleHolding τ n a` with `τ 0 = 0` and
bounded coefficients `|a j ω| ≤ K`, `girsanovComplexExp W H (hW.stochasticExp H) θ` satisfies the
martingale set-integral identity `∫_A M t ∂P = ∫_A M s ∂P` for all `s ≤ t` and `A ∈ ℱ s`. -/
private lemma setIntegral_girsanovComplexExp_simpleHolding {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {K : ℝ} (hK0 : 0 ≤ K) {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (hτ0 : τ 0 = 0) (hτ_mono : MonotoneOn τ (Set.Iic n))
    (ha_sm : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha_bdd : ∀ j < n, ∀ ω, |a j ω| ≤ K) (θ : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, girsanovComplexExp W (simpleHolding τ n a)
        (hW.stochasticExp (simpleHolding τ n a)) θ t ω ∂P =
      ∫ ω in A, girsanovComplexExp W (simpleHolding τ n a)
        (hW.stochasticExp (simpleHolding τ n a)) θ s ω ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := simpleHolding τ n a
  have ha_L2 (j : ℕ) (hj : j < n) : MemLp (a j) 2 P :=
    MemLp.of_bound ((ha_sm j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using ha_bdd j hj ω)
  have hH_bi : BrownianIntegrable ℱ P H := brownianIntegrable_simpleHolding ha_sm ha_L2
  have hH_bdd (r : ℝ≥0) (ω : Ω) : |H r ω| ≤ K := by
    by_cases hex : ∃ j ∈ range n, r ∈ Ioc (τ j) (τ (j + 1))
    · obtain ⟨j, hj, hrj⟩ := hex
      dsimp only [H]; rw [simpleHolding_of_mem_Ioc hτ_mono (mem_range.mp hj) hrj ω]
      exact ha_bdd j (mem_range.mp hj) ω
    · rw [show H r ω = 0 by
        dsimp only [H]; rw [simpleHolding_def]
        exact sum_eq_zero fun j hj ↦ indicator_of_notMem (fun hrj ↦ hex ⟨j, hj, hrj⟩) _,
        abs_zero]; exact hK0
  let Z₀ (u : ℝ≥0) (ω : Ω) : ℝ :=
    Real.exp (simpleGains τ n a W u ω - (1 / 2) * itoQuadVar H u ω)
  let M₀ (u : ℝ≥0) (ω : Ω) : ℂ := girsanovComplexExp W H Z₀ θ u ω
  have hZ_eq : hW.stochasticExp H ≡ᵐ[P] Z₀ := by
    filter_upwards [(hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).trans
      (hW.itoIntegral_simpleHolding_indist hc hτ_mono ha_sm ha_L2)] with ω hω u
    dsimp only [Z₀]; rw [hW.stochasticExp_apply, hω u]
  have hM_congr (u : ℝ≥0) :
      ∫ ω in A, girsanovComplexExp W H (hW.stochasticExp H) θ u ω ∂P =
        ∫ ω in A, M₀ u ω ∂P :=
    setIntegral_congr_ae (ℱ.le s A hA) (hZ_eq.mono fun ω hω _ ↦ by
      dsimp only [M₀, girsanovComplexExp]; rw [hω u])
  rw [hM_congr t, hM_congr s]
  let η (j : ℕ) : ℝ≥0 := if j ≤ n then min (max (τ j) s) t else t
  have hη_zero : η 0 = s := by simp [η, hτ0, hst]
  have hη_last : η (n + 1) = t := by simp [η]
  have hη_mono : MonotoneOn η (Set.Iic (n + 1)) := fun i hi j hj hij ↦ by
    dsimp only [η]
    split_ifs with hi' hj'
    · exact min_le_min_right t (max_le_max_right s (hτ_mono hi' hj' hij))
    · exact min_le_right _ _
    · omega
    · exact le_rfl
  let c (j : ℕ) (ω : Ω) : ℝ := if j < n ∧ τ j ≤ η j then a j ω else 0
  have hc_sm (j : ℕ) : StronglyMeasurable[ℱ (η j)] (c j) := by
    by_cases hj : j < n ∧ τ j ≤ η j
    · have : c j = a j := by ext ω; simp [c, hj]
      rw [this]; exact (ha_sm j hj.1).mono (ℱ.mono hj.2)
    · have : c j = 0 := by ext ω; simp [c, hj]
      rw [this]; exact stronglyMeasurable_const
  have hM₀_sm (u : ℝ≥0) : StronglyMeasurable[ℱ u] (M₀ u) :=
    stronglyMeasurable_girsanovComplexExp_simpleGains (fun r ↦ (hW.adapted r).stronglyMeasurable)
      hτ_mono ha_sm hH_bi.isStronglyPredictable θ u
  have hM₀_int (u : ℝ≥0) : Integrable (M₀ u) P := by
    have hqv : ∀ᵐ ω ∂P, itoQuadVar H u ω ≤ K ^ 2 * (u : ℝ) := .of_forall fun ω ↦ by
      rw [itoQuadVar_apply]
      calc ∫ r in Ioc 0 u, (H r ω) ^ 2 ∂nnvolume
          ≤ ∫ _ in Ioc 0 u, K ^ 2 ∂nnvolume :=
            setIntegral_mono_on
              (IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
                (((((hH_bi.isStronglyPredictable.pow 2).mono ℱ.predictable_le_prod).measurable.comp
                  (measurable_id.prodMk measurable_const)).aestronglyMeasurable)) (K ^ 2)
                (.of_forall fun r ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd r ω) 2))
              (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
              measurableSet_Ioc fun r _ ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd r ω) 2
        _ = K ^ 2 * (u : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
              tsub_zero, ENNReal.coe_toReal, mul_comm]
    have hL2 := lintegral_sq_norm_girsanovComplexExp_le hW hc hH_bi.locallyBrownianIntegrable hqv θ
    have hmem : MemLp (girsanovComplexExp W H (hW.stochasticExp H) θ u) 2 P := by
      rw [memLp_iff_eLpNorm_of_ne_zero (OfNat.ofNat_ne_zero 2),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
        ENNReal.ofNat_ne_top
        (girsanovComplexExp_aestronglyMeasurable hW hH_bi.locallyBrownianIntegrable θ u),
        ENNReal.toReal_ofNat]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (lt_of_le_of_lt hL2 ENNReal.ofReal_lt_top).ne
    exact (hmem.integrable one_le_two).congr (hZ_eq.mono fun ω hω ↦ by
      dsimp only [M₀, girsanovComplexExp]; rw [hω u])
  have hstep (k : ℕ) (hk : k < n + 1) :
      ∫ ω in A, M₀ (η (k + 1)) ω ∂P = ∫ ω in A, M₀ (η k) ω ∂P := by
    have hle : η k ≤ η (k + 1) := hη_mono (Nat.le_of_lt hk) hk (Nat.le_succ k)
    have hA_k : MeasurableSet[ℱ (η k)] A :=
      ℱ.mono (hη_zero ▸ hη_mono (Nat.zero_le _) (Nat.le_of_lt hk) (Nat.zero_le k)) A hA
    have hfact (ω : Ω) := girsanovComplexExp_simpleHolding_step_factor (W := W) hτ_mono
      hH_bi.isStronglyPredictable hH_bdd θ (s := s) (t := t) k hk ω
    let Δt : ℝ≥0 := η (k + 1) - η k
    let f : (ℂ × ℝ) × ℝ → ℂ := fun ((m, cval), y) ↦
      m * Complex.exp (((cval : ℂ) + Complex.I * θ) * (y : ℂ) -
        (1 / 2 : ℂ) * ((cval : ℂ) + Complex.I * θ) ^ 2 * (Δt : ℂ))
    have hf_cont : Continuous f := by unfold f; fun_prop
    have hX_meas : Measurable[ℱ (η k)] (fun ω ↦ (M₀ (η k) ω, c k ω)) :=
      (hM₀_sm (η k)).measurable.prodMk (hc_sm k).measurable
    have hY_meas : Measurable (W (η (k + 1)) - W (η k)) :=
      ((hW.adapted _).mono (ℱ.le _) le_rfl).sub ((hW.adapted _).mono (ℱ.le _) le_rfl)
    have hcomp_eq : (fun ω ↦ f ((M₀ (η k) ω, c k ω), (W (η (k + 1)) - W (η k)) ω)) =
        M₀ (η (k + 1)) := by
      ext ω; dsimp only [f, Δt, Pi.sub_apply]; rw [NNReal.coe_sub hle]; exact (hfact ω).symm
    have hcond : P[M₀ (η (k + 1)) | ℱ (η k)] =ᵐ[P] M₀ (η k) := by
      have hc1 := condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le (η k)) hX_meas hY_meas
        (hW.indep_sub hle) hf_cont.stronglyMeasurable (hcomp_eq ▸ hM₀_int (η (k + 1)))
      rw [hcomp_eq] at hc1
      refine hc1.trans (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [(hW.hasLaw_sub_of_le hle).map_eq]
      dsimp only [f]
      let z : ℂ := (c k ω : ℂ) + Complex.I * θ
      have hpull : (fun y : ℝ ↦ M₀ (η k) ω * Complex.exp (z * (y : ℂ) -
          (1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ))) =
          fun y : ℝ ↦ (M₀ (η k) ω * Complex.exp (-(1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ))) *
            Complex.exp (z * (y : ℂ)) := by
        ext y; rw [mul_assoc (M₀ (η k) ω), ← Complex.exp_add]; congr 2; ring
      rw [hpull, integral_const_mul]
      have hmgf : ∫ y : ℝ, Complex.exp (z * (y : ℂ)) ∂gaussianReal 0 Δt =
          Complex.exp ((1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ)) := by
        have h := complexMGF_id_gaussianReal (μ := 0) (v := Δt) z
        simp only [complexMGF, id_eq, Complex.ofReal_zero, mul_zero, zero_add] at h
        rw [h]; congr 1; ring
      rw [hmgf, mul_assoc, ← Complex.exp_add, show -(1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ) +
        (1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
    rw [← setIntegral_condExp (ℱ.le (η k)) (hM₀_int (η (k + 1))) hA_k]
    exact setIntegral_congr_ae (ℱ.le (η k) A hA_k) (hcond.mono fun ω hω _ ↦ hω)
  have hind (m : ℕ) (hm : m ≤ n + 1) : ∫ ω in A, M₀ (η m) ω ∂P = ∫ ω in A, M₀ s ω ∂P := by
    induction m with
    | zero => rw [hη_zero]
    | succ m ih => rw [hstep m hm, ih (Nat.le_of_succ_le hm)]
  simpa only [hη_last] using hind (n + 1) le_rfl

/-- **Step 2 & 3 unified transfer**: passes the martingale set-integral identity for
`girsanovComplexExp` along a sequence `Hm → H` in `L²((timeMeasure t).prod P)` under a uniform
quadratic-variation bound `itoQuadVar (Hm m) t ≤ B`. -/
private lemma setIntegral_girsanovComplexExp_transfer {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Hm : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} (θ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) {B : ℝ}
    (hHm_bi : ∀ m, BrownianIntegrable ℱ P (Hm m)) (hH_bi : BrownianIntegrable ℱ P H)
    (hHm_qv : ∀ m, ∀ᵐ ω ∂P, itoQuadVar (Hm m) t ω ≤ B)
    (hL2 : ∀ u : ℝ≥0, Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure u).prod P)) atTop (𝓝 0))
    (A : Set Ω)
    (heq_m : ∀ m, ∫ ω in A, girsanovComplexExp W (Hm m) (hW.stochasticExp (Hm m)) θ t ω ∂P =
      ∫ ω in A, girsanovComplexExp W (Hm m) (hW.stochasticExp (Hm m)) θ s ω ∂P) :
    ∫ ω in A, girsanovComplexExp W H (hW.stochasticExp H) θ t ω ∂P =
      ∫ ω in A, girsanovComplexExp W H (hW.stochasticExp H) θ s ω ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hI_meas (u : ℝ≥0) :
      TendstoInMeasure P (fun m ↦ hW.itoIntegral (Hm m) u) atTop (hW.itoIntegral H u) :=
    tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) <| (hL2 u).congr fun m ↦ by
      change eLpNorm (Function.uncurry (Hm m - H)) 2 _ = _
      rw [← hW.eLpNorm_itoIntegral_eq hc ((hHm_bi m).sub hH_bi) u]
      exact eLpNorm_congr_ae ((hW.itoIntegral_sub_indist hc (hHm_bi m) hH_bi).ae_eq_eval u)
  have hQ_meas (u : ℝ≥0) :
      TendstoInMeasure P (fun m ω ↦ itoQuadVar (Hm m) u ω) atTop (fun ω ↦ itoQuadVar H u ω) :=
    tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
      (fun m ↦ (hHm_bi m).memLp_timeMeasure u) (hH_bi.memLp_timeMeasure u) (hL2 u)
  have hD_meas (u : ℝ≥0) :
      TendstoInMeasure P (fun m ω ↦ ∫ r in Ioc 0 u, Hm m r ω ∂nnvolume) atTop
        (fun ω ↦ ∫ r in Ioc 0 u, H r ω ∂nnvolume) :=
    tendstoInMeasure_integral_Ioc_of_tendsto_eLpNorm hHm_bi hH_bi (hL2 u)
  obtain ⟨φ₁, hφ₁, hIt⟩ := (hI_meas t).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂, hQt⟩ := ((hQ_meas t).comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨φ₃, hφ₃, hDt⟩ :=
    (((hD_meas t).comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop).exists_seq_tendsto_ae
  let ψ₁ := φ₁ ∘ φ₂ ∘ φ₃
  have hψ₁ : StrictMono ψ₁ := hφ₁.comp (hφ₂.comp hφ₃)
  obtain ⟨φ₄, hφ₄, hIs⟩ := ((hI_meas s).comp hψ₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨φ₅, hφ₅, hQs⟩ :=
    (((hQ_meas s).comp hψ₁.tendsto_atTop).comp hφ₄.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨φ₆, hφ₆, hDs⟩ :=
    ((((hD_meas s).comp hψ₁.tendsto_atTop).comp hφ₄.tendsto_atTop).comp
      hφ₅.tendsto_atTop).exists_seq_tendsto_ae
  let ψ := ψ₁ ∘ φ₄ ∘ φ₅ ∘ φ₆
  have hM_tend (u : ℝ≥0) (hut : u ≤ t)
      (hIu : ∀ᵐ ω ∂P, Tendsto (fun k ↦ hW.itoIntegral (Hm (ψ k)) u ω) atTop
        (𝓝 (hW.itoIntegral H u ω)))
      (hQu : ∀ᵐ ω ∂P, Tendsto (fun k ↦ itoQuadVar (Hm (ψ k)) u ω) atTop
        (𝓝 (itoQuadVar H u ω)))
      (hDu : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ r in Ioc 0 u, Hm (ψ k) r ω ∂nnvolume) atTop
        (𝓝 (∫ r in Ioc 0 u, H r ω ∂nnvolume))) :
      Tendsto (fun k ↦ ∫ ω in A,
          girsanovComplexExp W (Hm (ψ k)) (hW.stochasticExp (Hm (ψ k))) θ u ω ∂P) atTop
        (𝓝 (∫ ω in A, girsanovComplexExp W H (hW.stochasticExp H) θ u ω ∂P)) := by
    have hqv_u (k : ℕ) : ∀ᵐ ω ∂P, itoQuadVar (Hm (ψ k)) u ω ≤ B := by
      filter_upwards [(hHm_bi (ψ k)).locallyBrownianIntegrable.ae_integrableOn_sq,
        hHm_qv (ψ k)] with ω hsq hle
      refine le_trans ?_ hle
      rw [itoQuadVar_apply, itoQuadVar_apply]
      exact setIntegral_mono_set (hsq t) (.of_forall fun _ ↦ sq_nonneg _)
        (.of_forall fun _ hr ↦ Ioc_subset_Ioc_right hut hr)
    have hM_ae : ∀ᵐ ω ∂P, Tendsto
        (fun k ↦ girsanovComplexExp W (Hm (ψ k)) (hW.stochasticExp (Hm (ψ k))) θ u ω) atTop
        (𝓝 (girsanovComplexExp W H (hW.stochasticExp H) θ u ω)) := by
      filter_upwards [hIu, hQu, hDu,
        (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval u,
        ae_all_iff.mpr fun k ↦
          (hW.localItoIntegral_eq_itoIntegral_indist hc (hHm_bi (ψ k))).ae_eq_eval u]
        with ω hIω hQω hDω hH_eq hHm_eq
      have hZ_tend : Tendsto (fun k ↦ hW.stochasticExp (Hm (ψ k)) u ω) atTop
          (𝓝 (hW.stochasticExp H u ω)) := by
        rw [hW.stochasticExp_apply, hH_eq]
        refine ((Real.continuous_exp.tendsto _).comp
          (hIω.sub (tendsto_const_nhds.mul hQω))).congr fun k ↦ ?_
        rw [hW.stochasticExp_apply, hHm_eq k]; rfl
      have hE_tend : Tendsto (fun k ↦ Complex.exp (Complex.I * θ *
          ((W u ω - ∫ r in Ioc 0 u, Hm (ψ k) r ω ∂nnvolume : ℝ) : ℂ) + (1 / 2 : ℂ) * θ ^ 2 * u))
          atTop (𝓝 (Complex.exp (Complex.I * θ *
            ((W u ω - ∫ r in Ioc 0 u, H r ω ∂nnvolume : ℝ) : ℂ) + (1 / 2 : ℂ) * θ ^ 2 * u))) :=
        (Complex.continuous_exp.tendsto _).comp
          (((tendsto_const_nhds.mul
            ((Complex.continuous_ofReal.tendsto _).comp
              (tendsto_const_nhds.sub hDω)))).add tendsto_const_nhds)
      exact hE_tend.mul ((Complex.continuous_ofReal.tendsto _).comp hZ_tend)
    exact (tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le (E := ℂ) one_lt_two
      ENNReal.ofReal_ne_top
      (fun k ↦ girsanovComplexExp_aestronglyMeasurable hW (hHm_bi (ψ k)).locallyBrownianIntegrable
        θ u)
      (fun k ↦ lintegral_sq_norm_girsanovComplexExp_le hW hc
        (hHm_bi (ψ k)).locallyBrownianIntegrable (hqv_u k) θ)
      hM_ae).2.2 A
  have ht_conv := hM_tend t le_rfl
    (hIt.mono fun _ h ↦ h.comp (hφ₂.comp (hφ₃.comp (hφ₄.comp (hφ₅.comp hφ₆)))).tendsto_atTop)
    (hQt.mono fun _ h ↦ h.comp (hφ₃.comp (hφ₄.comp (hφ₅.comp hφ₆))).tendsto_atTop)
    (hDt.mono fun _ h ↦ h.comp (hφ₄.comp (hφ₅.comp hφ₆)).tendsto_atTop)
  have hs_conv := hM_tend s hst
    (hIs.mono fun _ h ↦ h.comp (hφ₅.comp hφ₆).tendsto_atTop)
    (hQs.mono fun _ h ↦ h.comp hφ₆.tendsto_atTop)
    hDs
  exact tendsto_nhds_unique ht_conv (hs_conv.congr fun k ↦ (heq_m (ψ k)).symm)

/-- **Step 3 (Bounded quadratic variation)**: if `∀ u, itoQuadVar H u ≤ B` a.s., then
`∫_A girsanovComplexExp H t ∂P = ∫_A girsanovComplexExp H s ∂P` for all `s ≤ t` and `A ∈ ℱ s`. -/
private lemma setIntegral_girsanovComplexExp_of_itoQuadVar_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {B : ℝ}
    (hQB : ∀ u : ℝ≥0, ∀ᵐ ω ∂P, itoQuadVar H u ω ≤ B) (θ : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, girsanovComplexExp W H (hW.stochasticExp H) θ t ω ∂P =
      ∫ ω in A, girsanovComplexExp W H (hW.stochasticExp H) θ s ω ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbdd {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G) {K : ℝ} (hK0 : 0 ≤ K)
      (hGb : ∀ r ω, |G r ω| ≤ K) :
      ∫ ω in A, girsanovComplexExp W G (hW.stochasticExp G) θ t ω ∂P =
        ∫ ω in A, girsanovComplexExp W G (hW.stochasticExp G) θ s ω ∂P := by
    have hG_bi : BrownianIntegrable ℱ P G := ⟨hG_pred, fun _ ↦
      MemLp.of_bound (hG_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
        (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hGb p.1 p.2)⟩
    obtain ⟨n, τ, a, hτ0, hτ_mono, ha_sm, ha_bdd, herr⟩ :=
      exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := P) hG_pred hK0 hGb
    have hHm_bi (m : ℕ) : BrownianIntegrable ℱ P (simpleHolding (τ m) (n m) (a m)) :=
      brownianIntegrable_simpleHolding (P := P) (ha_sm m)
        (fun j hj ↦ MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
          (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha_bdd m j hj ω))
    have hHm_qv (m : ℕ) : ∀ᵐ ω ∂P, itoQuadVar (simpleHolding (τ m) (n m) (a m)) t ω ≤
        K ^ 2 * (t : ℝ) := by
      filter_upwards [(hHm_bi m).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hsq
      rw [itoQuadVar_apply]
      calc ∫ r in Ioc 0 t, (simpleHolding (τ m) (n m) (a m) r ω) ^ 2 ∂nnvolume
          ≤ ∫ _ in Ioc 0 t, K ^ 2 ∂nnvolume :=
            setIntegral_mono_on (hsq t)
              (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
              measurableSet_Ioc fun r _ ↦ by
                rw [← sq_abs]
                refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                by_cases hex : ∃ j ∈ range (n m), r ∈ Ioc (τ m j) (τ m (j + 1))
                · obtain ⟨j, hj, hrj⟩ := hex
                  rw [simpleHolding_of_mem_Ioc (hτ_mono m) (mem_range.mp hj) hrj ω]
                  exact ha_bdd m j (mem_range.mp hj) ω
                · rw [show simpleHolding (τ m) (n m) (a m) r ω = 0 by
                    rw [simpleHolding_def]; exact sum_eq_zero fun j hj ↦
                      indicator_of_notMem (fun hrj ↦ hex ⟨j, hj, hrj⟩) _, abs_zero]; exact hK0
        _ = K ^ 2 * (t : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
              tsub_zero, ENNReal.coe_toReal, mul_comm]
    exact setIntegral_girsanovComplexExp_transfer hW hc θ hst hHm_bi hG_bi hHm_qv herr A
      (fun m ↦ setIntegral_girsanovComplexExp_simpleHolding hW hc hK0 (hτ0 m) (hτ_mono m)
        (ha_sm m) (ha_bdd m) θ hst hA)
  obtain ⟨hH_bi, hHc_pred, hHc_bi, hHc_abs, hHc_conv⟩ :=
    brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le hH hQB
  refine setIntegral_girsanovComplexExp_transfer (B := B) hW hc θ hst hHc_bi hH_bi (fun k ↦ ?_)
    hHc_conv A (fun k ↦ hbdd (hHc_pred k) (Nat.cast_nonneg k) (fun r ω ↦ (hHc_abs k r ω).1))
  filter_upwards [hH.ae_integrableOn_sq, hQB t] with ω hsq hqB
  refine le_trans ?_ hqB; rw [itoQuadVar_apply, itoQuadVar_apply]
  exact setIntegral_mono_on ((hsq t).mono'
    ((((hHc_pred k).pow 2).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (.of_forall fun r ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (hHc_abs k r ω).2))
    (hsq t) measurableSet_Ioc fun r _ ↦ sq_le_sq.mpr (hHc_abs k r ω).2

/-- **Pratt/Scheffé generalized dominated convergence** for complex variables dominated by
nonnegative `L¹` variables with matching integrals. -/
private lemma tendsto_setIntegral_of_ae_tendsto_of_norm_le_eq_integral {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : ℕ → Ω → ℂ} {g : Ω → ℂ}
    {u : ℕ → Ω → ℝ} {v : Ω → ℝ}
    (hf_sm : ∀ n, AEStronglyMeasurable (f n) P) (hg_sm : AEStronglyMeasurable g P)
    (hu_int : ∀ n, Integrable (u n) P) (hv_int : Integrable v P)
    (hu_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ u n ω) (hv_nn : ∀ᵐ ω ∂P, 0 ≤ v ω)
    (hf_le : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ u n ω) (hg_le : ∀ᵐ ω ∂P, ‖g ω‖ ≤ v ω)
    (hf_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    (hu_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (v ω)))
    (hu_eq : ∀ n, ∫ ω, u n ω ∂P = ∫ ω, v ω ∂P) (A : Set Ω) :
    Tendsto (fun n ↦ ∫ ω in A, f n ω ∂P) atTop (𝓝 (∫ ω in A, g ω ∂P)) := by
  have hf_int (n : ℕ) : Integrable (f n) P := (hu_int n).mono' (hf_sm n) (hf_le n)
  have hg_int : Integrable g P := hv_int.mono' hg_sm hg_le
  have hdiff_int (n : ℕ) : Integrable (fun ω ↦ ‖f n ω - g ω‖) P := ((hf_int n).sub hg_int).norm
  have hdom_nn (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ u n ω + v ω - ‖f n ω - g ω‖ := by
    filter_upwards [hf_le n, hg_le] with ω h1 h2
    linarith [norm_sub_le (f n ω) (g ω)]
  have hfatou : ∫⁻ ω, ENNReal.ofReal (2 * v ω) ∂P ≤
      liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖) ∂P) atTop := by
    calc ∫⁻ ω, ENNReal.ofReal (2 * v ω) ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hf_ae, hu_ae] with ω hfω huω
          have hpt : Tendsto (fun n ↦ ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖)) atTop
              (𝓝 (ENNReal.ofReal (2 * v ω))) := by
            have h1 : Tendsto (fun n ↦ u n ω + v ω - ‖f n ω - g ω‖) atTop (𝓝 (2 * v ω)) := by
              have h2 := (huω.add (tendsto_const_nhds (x := v ω))).sub
                ((hfω.sub (tendsto_const_nhds (x := g ω))).norm)
              simpa only [sub_self, norm_zero, sub_zero, two_mul] using h2
            exact (ENNReal.continuous_ofReal.tendsto _).comp h1
          exact hpt.liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦
            ENNReal.measurable_ofReal.comp_aemeasurable
              (((hu_int n).aestronglyMeasurable.add hv_int.aestronglyMeasurable).sub
                (hdiff_int n).aestronglyMeasurable).aemeasurable
  have hreal_liminf : ∀ n, ∫⁻ ω, ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖) ∂P =
      ENNReal.ofReal (2 * ∫ ω, v ω ∂P - ∫ ω, ‖f n ω - g ω‖ ∂P) := fun n ↦ by
    have huv : Integrable (fun ω ↦ u n ω + v ω) P := (hu_int n).add hv_int
    have hdom : Integrable (fun ω ↦ u n ω + v ω - ‖f n ω - g ω‖) P := huv.sub (hdiff_int n)
    rw [← ofReal_integral_eq_lintegral_ofReal hdom (hdom_nn n),
      integral_sub huv (hdiff_int n), integral_add (hu_int n) hv_int, hu_eq n, two_mul]
  have hL1_zero : Tendsto (fun n ↦ ∫ ω, ‖f n ω - g ω‖ ∂P) atTop (𝓝 0) := by
    have hv0 : 0 ≤ ∫ ω, v ω ∂P := integral_nonneg_of_ae hv_nn
    rcases eq_or_lt_of_le hv0 with h0 | hpos
    · have hv_zero : v =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hv_nn hv_int).mp h0.symm
      have hu_zero (n : ℕ) : u n =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hu_nn n) (hu_int n)).mp ((hu_eq n).trans h0.symm)
      refine tendsto_const_nhds.congr fun n ↦ (integral_eq_zero_of_ae ?_).symm
      filter_upwards [hv_zero, hu_zero n, hf_le n, hg_le] with ω hvz huz hfn hgn
      rw [Pi.zero_apply] at hvz huz
      have h1 : f n ω = 0 := norm_le_zero_iff.mp (huz ▸ hfn)
      have h2 : g ω = 0 := norm_le_zero_iff.mp (hvz ▸ hgn)
      simp [h1, h2]
    rw [Metric.tendsto_nhds]; intro ε hε
    have hlt : ENNReal.ofReal (2 * ∫ ω, v ω ∂P - ε) < ENNReal.ofReal (2 * ∫ ω, v ω ∂P) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have h2v_eq : ∫⁻ ω, ENNReal.ofReal (2 * v ω) ∂P = ENNReal.ofReal (2 * ∫ ω, v ω ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hv_int.const_mul 2)
        (hv_nn.mono fun ω h ↦ show (0 : ℝ) ≤ 2 * v ω by linarith), integral_const_mul]
    rw [h2v_eq] at hfatou
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hfatou)] with n hn
    rw [hreal_liminf n] at hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_contra hge; push Not at hge
    exact hn.not_ge (ENNReal.ofReal_le_ofReal (by linarith))
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hL1_zero.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm, ← integral_sub (hf_int n).integrableOn hg_int.integrableOn]
  calc ‖∫ ω in A, (f n ω - g ω) ∂P‖
      ≤ ∫ ω in A, ‖f n ω - g ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖f n ω - g ω‖ ∂P :=
        setIntegral_le_integral (hdiff_int n) (.of_forall fun _ ↦ norm_nonneg _)
    _ < ε := hn

private lemma stoppedProcess_const_eq_min {Ω β : Type*} (X : ℝ≥0 → Ω → β) (T u : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) u ω = X (min u T) ω := by
  by_cases hu : u ≤ T
  · rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr hu),
      min_eq_left hu]
  · have hTu : T ≤ u := (lt_of_not_ge hu).le
    rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr hTu),
      min_eq_right hTu]; rfl

/-- **Step 4 (General horizon martingale)**: if `t ↦ hW.stochasticExp H (min t T)` is an
`(ℱ, P)`-martingale, then `levyComplexExp θ (girsanovDrift W H T) t * Z_{min t T}` satisfies the
martingale set-integral identity on `(ℱ, P)`. -/
private lemma setIntegral_levyComplexExp_girsanovDrift_mul_min {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P) (θ : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, levyComplexExp θ (girsanovDrift W H T) t ω *
        (hW.stochasticExp H (min t T) ω : ℂ) ∂P =
      ∫ ω in A, levyComplexExp θ (girsanovDrift W H T) s ω *
        (hW.stochasticExp H (min s T) ω : ℂ) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Ht (r : ℝ≥0) (ω : Ω) : ℝ := if (r : WithTop ℝ≥0) ≤ T then H r ω else 0
  have hHt : LocallyBrownianIntegrable ℱ P Ht := hH.ite_le (isStoppingTime_const ℱ T)
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ S ↦ by
      rw [show (0 : ℝ) = (0 : ℝ≥0).toReal from rfl,
        Measure.comap_coe_nnreal_restrict_Ioc _ 0 S, ← timeMeasure_def]; exact memLp_const 1⟩
  have hdrift_Ht (u : ℝ≥0) : ∀ᵐ ω ∂P,
      ∫ r in Ioc 0 u, Ht r ω ∂nnvolume = ∫ r in Ioc 0 (min u T), H r ω ∂nnvolume := by
    filter_upwards [hH.ae_integrableOn_mul h1_loc] with ω hω
    have hint_u : IntegrableOn (fun r ↦ H r ω) (Ioc 0 u) nnvolume := by
      simpa only [Pi.one_apply, mul_one] using hω u
    rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := min u T)) (min_le_left u T),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hint_u.mono_set (Ioc_subset_Ioc_right (min_le_left u T))).congr_fun
          (fun r hr ↦ by dsimp only [Ht]; exact (ite_eq_left (WithTop.coe_le_coe.mpr
            (hr.2.trans (min_le_right u T)))).symm) measurableSet_Ioc)
        ((integrableOn_zero (μ := nnvolume) (s := Ioc (min u T) u)).congr_fun
          (fun r hr ↦ by
            have hnot : ¬ (r : WithTop ℝ≥0) ≤ T := by
              intro hle
              have hrT : r ≤ T := WithTop.coe_le_coe.mp hle
              exact hr.1.not_ge (le_min hr.2 hrT)
            dsimp only [Ht]; exact (ite_eq_right hnot).symm) measurableSet_Ioc)]
    have h1 : ∫ r in Ioc 0 (min u T), Ht r ω ∂nnvolume =
        ∫ r in Ioc 0 (min u T), H r ω ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        dsimp only [Ht]; exact ite_eq_left (WithTop.coe_le_coe.mpr (hr.2.trans (min_le_right u T)))
    have h2 : ∫ r in Ioc (min u T) u, Ht r ω ∂nnvolume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        have hnot : ¬ (r : WithTop ℝ≥0) ≤ T := fun hle ↦
          hr.1.not_ge (le_min hr.2 (WithTop.coe_le_coe.mp hle))
        dsimp only [Ht]; exact ite_eq_right hnot
    rw [h1, h2, add_zero]
  have hM_eq (u : ℝ≥0) :
      girsanovComplexExp W Ht (hW.stochasticExp Ht) θ u =ᵐ[P]
        fun ω ↦ levyComplexExp θ (girsanovDrift W H T) u ω *
          (hW.stochasticExp H (min u T) ω : ℂ) := by
    filter_upwards [hdrift_Ht u,
      (hW.stoppedProcess_stochasticExp_indist hc hH (isStoppingTime_const ℱ T)).ae_eq_eval u]
      with ω hd hZ
    rw [girsanovComplexExp, levyComplexExp_apply, girsanovDrift_apply, hd, ← hZ,
      stoppedProcess_const_eq_min]
  rw [← setIntegral_congr_ae (ℱ.le s A hA) ((hM_eq t).mono fun _ h _ ↦ h),
    ← setIntegral_congr_ae (ℱ.le s A hA) ((hM_eq s).mono fun _ h _ ↦ h)]
  obtain ⟨τ, hτ_loc, _, _, hτ_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hHt
  let Hn (n : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ := if (r : WithTop ℝ≥0) ≤ τ n ω then Ht r ω else 0
  have hHn (n : ℕ) : LocallyBrownianIntegrable ℱ P (Hn n) := hHt.ite_le (hτ_loc.isStoppingTime n)
  have heq_n (n : ℕ) :
      ∫ ω in A, girsanovComplexExp W (Hn n) (hW.stochasticExp (Hn n)) θ t ω ∂P =
        ∫ ω in A, girsanovComplexExp W (Hn n) (hW.stochasticExp (Hn n)) θ s ω ∂P :=
    setIntegral_girsanovComplexExp_of_itoQuadVar_le hW hc (hHn n)
      (fun u ↦ (hτ_qv n).mono fun ω hω ↦ hω u) θ hst hA
  have hZ_int_one (u : ℝ≥0) : ∫ ω, hW.stochasticExp Ht u ω ∂P = 1 := by
    have h1 := hZ_mart.setIntegral_eq (zero_le (a := u)) MeasurableSet.univ
    simp only [setIntegral_univ, min_eq_left (zero_le (a := T))] at h1
    have h0 : ∫ ω, hW.stochasticExp H 0 ω ∂P = 1 := by
      rw [integral_congr_ae (hW.stochasticExp_zero_time_ae_eq hc hH)]; simp
    have hstop : hW.stochasticExp Ht u =ᵐ[P] fun ω ↦ hW.stochasticExp H (min u T) ω :=
      ((hW.stoppedProcess_stochasticExp_indist hc hH (isStoppingTime_const ℱ T)).ae_eq_eval u).mono
        fun ω hω ↦ by rw [← hω, stoppedProcess_const_eq_min]
    rw [integral_congr_ae hstop, ← h1, h0]
  have hZn_int_one (n : ℕ) (u : ℝ≥0) : ∫ ω, hW.stochasticExp (Hn n) u ω ∂P = 1 := by
    have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar (Hn n) u ω)) P :=
      Integrable.of_bound
        (Real.continuous_exp.comp_aestronglyMeasurable
          ((((isStronglyPredictable_itoQuadVar (hHn n).isStronglyPredictable).stronglyAdapted
            u).mono (ℱ.le u)).aestronglyMeasurable.const_mul _))
        (Real.exp ((1 / 2) * ((n : ℝ) + 1)))
        ((hτ_qv n).mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hω u) (by norm_num)))
    exact hW.integral_stochasticExp_eq_one_of_novikov hc (hHn n) hNov
  have hconv (u : ℝ≥0) :
      Tendsto (fun n ↦ ∫ ω in A,
          girsanovComplexExp W (Hn n) (hW.stochasticExp (Hn n)) θ u ω ∂P) atTop
        (𝓝 (∫ ω in A, girsanovComplexExp W Ht (hW.stochasticExp Ht) θ u ω ∂P)) := by
    let C : ℝ := Real.exp ((1 / 2) * θ ^ 2 * (u : ℝ))
    have hZ_int_u : Integrable (hW.stochasticExp Ht u) P := by
      refine (hZ_mart.integrable u).congr ?_
      filter_upwards [(hW.stoppedProcess_stochasticExp_indist hc hH
        (isStoppingTime_const ℱ T)).ae_eq_eval u] with ω hω
      rw [← stoppedProcess_const_eq_min (hW.stochasticExp H) T u ω, hω]
    have hZn_int_u (n : ℕ) : Integrable (hW.stochasticExp (Hn n) u) P :=
      (hW.memLp_stochasticExp_of_itoQuadVar_le hc (hHn n)
        ((hτ_qv n).mono fun ω hω ↦ hω u) one_le_two).1.integrable (by norm_num)
    refine tendsto_setIntegral_of_ae_tendsto_of_norm_le_eq_integral
      (u := fun n ω ↦ C * hW.stochasticExp (Hn n) u ω)
      (v := fun ω ↦ C * hW.stochasticExp Ht u ω)
      (fun n ↦ girsanovComplexExp_aestronglyMeasurable hW (hHn n) θ u)
      (girsanovComplexExp_aestronglyMeasurable hW hHt θ u)
      (fun n ↦ (hZn_int_u n).const_mul C) (hZ_int_u.const_mul C)
      (fun n ↦ .of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (hW.stochasticExp_pos _ _ _).le)
      (.of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (hW.stochasticExp_pos _ _ _).le)
      (fun n ↦ .of_forall fun ω ↦
        le_of_eq (norm_girsanovComplexExp (hW.stochasticExp_pos _ _ _).le))
      (.of_forall fun ω ↦ le_of_eq (norm_girsanovComplexExp (hW.stochasticExp_pos _ _ _).le))
      ?_ ?_
      (fun n ↦ by rw [integral_const_mul, integral_const_mul, hZn_int_one n u, hZ_int_one u]) A
    · filter_upwards [hτ_loc.tendsto_top,
        ae_all_iff.mpr fun n ↦ (hW.stoppedProcess_stochasticExp_indist hc hHt
          (hτ_loc.isStoppingTime n)).ae_eq_eval u] with ω htop hZstop
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top u))] with n hn
      have hZn : hW.stochasticExp (Hn n) u ω = hW.stochasticExp Ht u ω := by
        have h := hZstop n; rw [stoppedProcess_eq_of_le hn.le] at h; exact h.symm
      have hDn : ∫ r in Ioc 0 u, Hn n r ω ∂nnvolume = ∫ r in Ioc 0 u, Ht r ω ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
          dsimp only [Hn]
          exact ite_eq_left ((WithTop.coe_le_coe.mpr hr.2).trans hn.le)
      dsimp only [girsanovComplexExp]; rw [hZn, hDn]
    · filter_upwards [hτ_loc.tendsto_top,
        ae_all_iff.mpr fun n ↦ (hW.stoppedProcess_stochasticExp_indist hc hHt
          (hτ_loc.isStoppingTime n)).ae_eq_eval u] with ω htop hZstop
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top u))] with n hn
      have h := hZstop n; rw [stoppedProcess_eq_of_le hn.le] at h; rw [h]
  exact tendsto_nhds_unique (hconv t) ((hconv s).congr fun n ↦ (heq_n n).symm)

end PrivateHelpers

/-! ### Girsanov's Drift Transformation Theorem -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W H : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Girsanov's Theorem (filtered pre-Brownian form)**: if `Z_t = hW.stochasticExp H (min t T)` is
an `(ℱ, P)`-martingale, then under the tilted probability measure
`Q = girsanovMeasure P (hW.stochasticExp H) T`, the drift-compensated process `girsanovDrift W H T`
is a filtered pre-Brownian motion relative to `ℱ`. -/
theorem isFilteredPreBrownianReal_girsanovDrift (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P) :
    let Q := girsanovMeasure P (hW.stochasticExp H) T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ (girsanovDrift W H T) Q := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Z : ℝ≥0 → Ω → ℝ := hW.stochasticExp H
  let Q : Measure Ω := girsanovMeasure P Z T
  have hZT_int : Integrable (Z T) P := by simpa only [min_self] using hZ_mart.integrable T
  have hZT_nn : 0 ≤ᵐ[P] Z T := .of_forall fun ω ↦ (hW.stochasticExp_pos H T ω).le
  have hZT_pos : ∀ᵐ ω ∂P, 0 < Z T ω := .of_forall fun ω ↦ hW.stochasticExp_pos H T ω
  have hZT_one : ∫ ω, Z T ω ∂P = 1 := by
    have h1 := hZ_mart.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
    simp only [setIntegral_univ, min_self, min_eq_left (zero_le (a := T))] at h1
    change ∫ ω, hW.stochasticExp H T ω ∂P = 1
    rw [← h1, integral_congr_ae (hW.stochasticExp_zero_time_ae_eq hc hH)]; simp
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_girsanovMeasure hZT_int hZT_nn hZT_one
  have hQP : Q ≪ P := girsanovMeasure_absolutelyContinuous P Z T
  have hPQ : P ≪ Q :=
    absolutelyContinuous_girsanovMeasure hZT_int.aestronglyMeasurable.aemeasurable hZT_pos
  have hadp_sm : StronglyAdapted ℱ (girsanovDrift W H T) :=
    stronglyAdapted_girsanovDrift (fun t ↦ (hW.adapted t).stronglyMeasurable)
      hH.isStronglyPredictable T
  have hadp : MeasureTheory.Adapted ℱ (girsanovDrift W H T) := fun t ↦ (hadp_sm t).measurable
  have h0 : girsanovDrift W H T 0 =ᵐ[Q] 0 := hQP.ae_eq <|
    hW.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [girsanovDrift_apply, hω]
  refine ⟨hQ_prob, hQP, hPQ,
    (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp hadp h0).mpr fun θ ↦ ?_⟩
  have hlevy_sm : StronglyAdapted ℱ (levyComplexExp θ (girsanovDrift W H T)) :=
    hadp.stronglyAdapted_levyComplexExp θ
  have hlevy_int_Q (u : ℝ≥0) : Integrable (levyComplexExp θ (girsanovDrift W H T) u) Q :=
    hadp.integrable_levyComplexExp θ u
  have hbayes (u : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
      ∫ ω in A, levyComplexExp θ (girsanovDrift W H T) u ω ∂Q =
        ∫ ω in A, levyComplexExp θ (girsanovDrift W H T) u ω * (Z (min u T) ω : ℂ) ∂P := by
    rw [setIntegral_girsanovMeasure_eq hZT_int.aestronglyMeasurable.aemeasurable hZT_nn
      (ℱ.le u A hA)]
    let B : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
    have hpull := condExp_stronglyMeasurable_bilin_of_bound B (ℱ.le u) (hlevy_sm u) hZT_int
      (Real.exp (θ ^ 2 * (u : ℝ) / 2))
      (.of_forall fun ω ↦ le_of_eq (norm_levyComplexExp θ (girsanovDrift W H T) u ω))
    have hcond_Z : P[Z T | ℱ u] =ᵐ[P] Z (min u T) := by
      have hmax : min (max u T) T = T := min_eq_right (le_max_right u T)
      simpa only [hmax] using hZ_mart.condExp_ae_eq (le_max_left u T)
    have hint_prod : Integrable (fun ω ↦ Z T ω • levyComplexExp θ (girsanovDrift W H T) u ω) P :=
      (hZT_int.const_mul (Real.exp (θ ^ 2 * (u : ℝ) / 2))).mono'
        (hZT_int.aestronglyMeasurable.smul
          ((hlevy_sm u).mono (ℱ.le u)).aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW.stochasticExp_pos H T ω).le,
            norm_levyComplexExp θ (girsanovDrift W H T) u ω, mul_comm])
    rw [← setIntegral_condExp (ℱ.le u) hint_prod hA]
    refine setIntegral_congr_ae (ℱ.le u A hA) ?_
    filter_upwards [hpull, hcond_Z] with ω hp hcZ _
    dsimp only [B, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at hp
    rw [hp, hcZ, Complex.real_smul, mul_comm]
  refine ⟨hlevy_sm, fun {s t} hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hlevy_int_Q t)
    (fun A _ _ ↦ (hlevy_int_Q s).integrableOn) (fun A hA _ ↦ ?_)
    (hlevy_sm s).aestronglyMeasurable).symm
  rw [hbayes s hA, hbayes t (ℱ.mono hst A hA)]
  exact (setIntegral_levyComplexExp_girsanovDrift_mul_min hW hc hH hZ_mart θ hst hA).symm

/-- **Girsanov's Theorem (continuous Brownian motion form)**: under the hypotheses of
`isFilteredPreBrownianReal_girsanovDrift`, `girsanovDrift W H T` is a continuous real Brownian
motion (`IsBrownianReal`) under `girsanovMeasure P (hW.stochasticExp H) T`. -/
theorem isBrownianReal_girsanovDrift (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P) :
    IsBrownianReal (girsanovDrift W H T) (girsanovMeasure P (hW.stochasticExp H) T) := by
  obtain ⟨_, hQP, _, hW_Q⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc hH hZ_mart
  exact ⟨hW_Q.toIsPreBrownianReal, hQP (ae_continuous_girsanovDrift hc hH T)⟩

/-- **Girsanov's Theorem for bounded predictable drifts on `(0, T]`**: combines
`martingale_stochasticExp_of_bdd_on_Ioc` with `isFilteredPreBrownianReal_girsanovDrift`. -/
theorem isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0} {K : ℝ}
    (hbdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K) :
    let Q := girsanovMeasure P (hW.stochasticExp H) T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ (girsanovDrift W H T) Q ∧
      IsBrownianReal (girsanovDrift W H T) Q := by
  have hmart := (hW.martingale_stochasticExp_of_bdd_on_Ioc hc hH T hbdd).2.2.1
  obtain ⟨hQ, hQP, hPQ, hWQ⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc hH hmart
  exact ⟨hQ, hQP, hPQ, hWQ, hW.isBrownianReal_girsanovDrift hc hH hmart⟩

/-- **Girsanov's Theorem under Novikov's condition**: combines
`martingale_stochasticExp_min_of_novikov` with `isFilteredPreBrownianReal_girsanovDrift`. -/
theorem isFilteredPreBrownianReal_girsanovDrift_of_novikov
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H T ω)) P) :
    let Q := girsanovMeasure P (hW.stochasticExp H) T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ (girsanovDrift W H T) Q ∧
      IsBrownianReal (girsanovDrift W H T) Q := by
  have hmart := hW.martingale_stochasticExp_min_of_novikov hc hH hNov
  obtain ⟨hQ, hQP, hPQ, hWQ⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc hH hmart
  exact ⟨hQ, hQP, hPQ, hWQ, hW.isBrownianReal_girsanovDrift hc hH hmart⟩

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Canonical nontrivial Wiener-space witness -/

namespace ProbabilityTheory

/-- **Canonical `[Nontrivial]` Wiener-space witness for Girsanov's theorem**: on the canonical
glued Wiener space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with constant unit drift
`H = 1` over horizon `T = 1`, the tilted measure `Q = girsanovMeasure P (hW.stochasticExp 1) 1`
is a probability measure mutually absolutely continuous with `P`, the drift-compensated process
`W^1` is a continuous filtered Brownian motion under `(ℱ, Q)` (and NOT pre-Brownian under `P`),
and the original Brownian motion `W` is NOT pre-Brownian under `Q`. -/
theorem exists_gluedWiener_girsanov_witness :
    ∃ (mΩ : MeasurableSpace (ℕ → C(unitInterval, ℝ)))
      (P : Measure (ℕ → C(unitInterval, ℝ))) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      let Q := girsanovMeasure P (hW.stochasticExp 1) 1
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ (girsanovDrift W 1 1) Q ∧
      IsBrownianReal (girsanovDrift W 1 1) Q ∧
      ¬ IsPreBrownianReal (girsanovDrift W 1 1) P ∧
      ¬ IsPreBrownianReal W Q := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hmeas : ∀ t, StronglyMeasurable (W t) := fun t ↦
    (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hmeas
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) :=
    .of_forall fun ω ↦ continuous_gluedWienerProcess ω
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ((brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const 1⟩).locallyBrownianIntegrable
  obtain ⟨hQ_prob, hQP, hPQ, hWQ, hBQ⟩ :=
    hW.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc hc h1_loc (T := 1) (K := 1)
      (fun _ _ _ ↦ by simp)
  have hdrift1 (ω : Ω) : girsanovDrift W 1 1 1 ω = W 1 ω - 1 := by
    rw [girsanovDrift_apply, min_self]
    simp [Measure.real_def, nnvolume_Ioc]
  have hmean_zero_of_pre {μ : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X μ) :
      ∫ ω, X 1 ω ∂μ = 0 := by
    have hlaw := hX.hasLaw_eval 1
    have hmap : ∫ ω, X 1 ω ∂μ = ∫ x, x ∂Measure.map (X 1) μ :=
      (integral_map hlaw.aemeasurable aestronglyMeasurable_id).symm
    rw [hmap, hlaw.map_eq]
    simp [integral_id_gaussianReal]
  have hnot_P : ¬ IsPreBrownianReal (girsanovDrift W 1 1) P := by
    intro hP
    have hmean0 : ∫ ω, girsanovDrift W 1 1 1 ω ∂P = 0 := hmean_zero_of_pre hP
    have hW1_int : Integrable (W 1) P :=
      ((hW.hasLaw_eval 1).memLp (memLp_id_gaussianReal 1)).integrable le_rfl
    have hW1_mean : ∫ ω, W 1 ω ∂P = 0 := hmean_zero_of_pre hW.toIsPreBrownianReal
    have hmean1 : ∫ ω, girsanovDrift W 1 1 1 ω ∂P = -1 := by
      simp_rw [hdrift1]
      rw [integral_sub hW1_int (integrable_const 1), hW1_mean, integral_const]
      simp [Measure.real_def]
    linarith
  have hnot_Q : ¬ IsPreBrownianReal W (girsanovMeasure P (hW.stochasticExp 1) 1) := by
    intro hQ
    have hmean0 : ∫ ω, W 1 ω ∂(girsanovMeasure P (hW.stochasticExp 1) 1) = 0 := hmean_zero_of_pre hQ
    have hW1_Q : Integrable (girsanovDrift W 1 1 1) (girsanovMeasure P (hW.stochasticExp 1) 1) :=
      ((hWQ.hasLaw_eval 1).memLp (memLp_id_gaussianReal 1)).integrable le_rfl
    have hW1_Q_mean :
        ∫ ω, girsanovDrift W 1 1 1 ω ∂(girsanovMeasure P (hW.stochasticExp 1) 1) = 0 :=
      hmean_zero_of_pre hWQ.toIsPreBrownianReal
    have hW_eq (ω : Ω) : W 1 ω = girsanovDrift W 1 1 1 ω + 1 := by linarith [hdrift1 ω]
    have hmean1 : ∫ ω, W 1 ω ∂(girsanovMeasure P (hW.stochasticExp 1) 1) = 1 := by
      simp_rw [hW_eq]
      rw [integral_add hW1_Q (integrable_const 1), hW1_Q_mean, integral_const]
      simp [Measure.real_def]
    linarith
  exact ⟨inferInstance, P, inferInstance, ℱ, W, hW, inferInstance,
    hQ_prob, hQP, hPQ, hWQ, hBQ, hnot_P, hnot_Q⟩

end ProbabilityTheory

end
