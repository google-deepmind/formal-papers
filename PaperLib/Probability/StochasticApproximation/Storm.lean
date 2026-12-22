module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Metrizable.Basic

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp

/-!
# STORM Variance-Reduced Stochastic Approximation

Reusable probability and optimization infrastructure for momentum-based variance reduction
(STORM) in complete real inner product spaces:

1. **Independent-innovation $L^2$ pushforward, Carathéodory conditional expectation, and variance
   contraction**: square-integrability and conditional second-moment bounds for measurable functions
   of a known $m$-measurable state and an independent innovation, Carathéodory conditional
   expectation via joint strong measurability, conditional mean-square variance contraction under
   conditional expectation subtraction, and $O(1 / B)$ variance reduction for averages of pairwise
   independent $L^2$ Hilbert-space random vectors.
2. **Concave fractional-power Jensen and range Cauchy–Schwarz**: concave Jensen inequality for
   fractional powers $p \in (0, 1]$ on probability spaces via weighted AM–GM, its square-root
   specialization, and finite-range Cauchy–Schwarz for norms in normed spaces.
3. **STORM one-step conditional recursion and error telescoping**: conditional squared-norm
   contraction-plus-variance bound for $(1 - \beta) e_t + \delta_1 + \beta \delta_2$ with
   conditionally centered $L^2$ errors, together with weighted and unweighted finite-horizon error
   telescoping sums.
4. **Smooth descent-with-error telescoping and randomized uniform stopping**: pathwise
   $L$-smooth descent inequality retaining the gradient-estimator error term, product-measure and
   independent uniform randomized-stopping expectation identities, and square-root stopping
   bounds.
5. **Nontrivial positive and sharpness witnesses**: concrete fair-coin `Bool` witnesses for
   one-step STORM variance contraction, strict Jensen gap and exponent sharpness $p \le 1$, and
   failure of the conditional recursion without the centering hypothesis on $\delta_2$.

## Main declarations

* `ProbabilityTheory.memLp_two_comp_prodMk_of_indep`,
  `ProbabilityTheory.condExp_comp_prodMk_ae_eq_integral_of_caratheodory`,
  `ProbabilityTheory.condExp_norm_sq_comp_prodMk_ae_le_of_indep`,
  `ProbabilityTheory.condExp_norm_sub_condExp_sq_ae_le`,
  `ProbabilityTheory.integral_norm_avg_sub_sq_le`: independent-innovation $L^2$ pushforward,
  Carathéodory conditional expectation, and variance contraction.
* `ProbabilityTheory.integral_rpow_le_rpow_integral`,
  `ProbabilityTheory.integrable_and_integral_sqrt_le_sqrt_integral`,
  `ProbabilityTheory.sum_range_norm_le_sqrt_mul_sum_sq`: fractional-power concave Jensen
  inequality and range Cauchy–Schwarz.
* `ProbabilityTheory.condExp_storm_error_sq_le`,
  `ProbabilityTheory.integral_storm_weighted_error_sum_le`,
  `ProbabilityTheory.integral_storm_error_sum_le`: STORM one-step conditional recursion and
  telescoping error sums.
* `ProbabilityTheory.smooth_descent_with_error_sum_le`,
  `ProbabilityTheory.integral_norm_grad_uniformFinMeasure_eq`,
  `ProbabilityTheory.integral_norm_grad_stopping_eq`,
  `ProbabilityTheory.integral_norm_grad_stopping_le_inv_sqrt`,
  `ProbabilityTheory.integral_norm_grad_stopping_le`: smooth descent with estimator error and
  uniform randomized stopping.
* `ProbabilityTheory.exists_nontrivial_storm_recursion_witness`,
  `ProbabilityTheory.exists_strict_integral_rpow_lt_rpow_integral`,
  `ProbabilityTheory.not_forall_integral_rpow_le_of_one_lt`,
  `ProbabilityTheory.exists_biased_noise_violating_condExp_storm_error_sq_le`: positive and
  sharpness witnesses on `Bool`.

## References

* Wei Jiang, Sifan Yang, Yibo Wang, Lijun Zhang, *Adaptive Variance Reduction for Stochastic
  Optimization under Weaker Assumptions*, arXiv:2406.01959 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Independent-innovation L^2 pushforward, Carathéodory condExp, and variance -/

section CaratheodoryAndVariance

private lemma stronglyMeasurable_measurable_borel {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PseudoMetrizableSpace E] {f : Ω → E} (hf : StronglyMeasurable f) :
    @Measurable Ω E mΩ (borel E) f := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  exact hf.measurable

private lemma stronglyMeasurable_comap_borel {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PseudoMetrizableSpace E] {f : Ω → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable[(borel E).comap f] f := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  exact stronglyMeasurable_iff_measurable_separable.2
    ⟨Measurable.of_comap_le le_rfl, hf.isSeparable_range⟩

private lemma measurable_sub_const_borel {E : Type*} [TopologicalSpace E] [Sub E]
    [ContinuousSub E] (μ : E) :
    @Measurable E E (borel E) (borel E) (fun x : E ↦ x - μ) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  exact (continuous_id.sub continuous_const).measurable

private lemma memLp_norm_of_memLp {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [SeminormedAddCommGroup E] {f : Ω → E} {p : ℝ≥0∞} (hf : MemLp f p P) :
    MemLp (fun ω ↦ ‖f ω‖) p P :=
  (memLp_congr_eNorm hf.aestronglyMeasurable.norm hf.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ eNorm_norm _)).2 hf

/-- **Independent-innovation `L²` pushforward:** if `X` is `m`-measurable, `Z` is independent of
`m`, `φ : α → 𝓧 → E` is jointly strongly measurable, and `∫ z, ‖φ a z‖ ^ 2 ∂(P.map Z) ≤ M a`
with `0 ≤ M` and `ω ↦ M (X ω)` integrable, then `ω ↦ φ (X ω) (Z ω)` belongs to `L²(P)`. -/
theorem memLp_two_comp_prodMk_of_indep
    {Ω α 𝓧 E : Type*} {m mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α}
    {m𝓧 : MeasurableSpace 𝓧} [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Z : Ω → 𝓧} {φ : α → 𝓧 → E} {M : α → ℝ}
    (hm : m ≤ mΩ) (hX : Measurable[m] X) (hZ : Measurable Z)
    (hindep : Indep (m𝓧.comap Z) m P)
    (hφ : StronglyMeasurable (Function.uncurry φ))
    (hφ_int : ∀ a, Integrable (fun z ↦ ‖φ a z‖ ^ 2) (P.map Z))
    (hφ_bd : ∀ a, ∫ z, ‖φ a z‖ ^ 2 ∂(P.map Z) ≤ M a)
    (hM_nn : ∀ a, 0 ≤ M a) (hM_int : Integrable (fun ω ↦ M (X ω)) P) :
    MemLp (fun ω ↦ φ (X ω) (Z ω)) 2 P := by
  have hX' : Measurable X := hX.mono hm le_rfl
  have hXY : Measurable fun ω ↦ (X ω, Z ω) := hX'.prodMk hZ
  have hφ_comp : StronglyMeasurable fun ω ↦ φ (X ω) (Z ω) := hφ.comp_measurable hXY
  rw [memLp_two_iff_integrable_sq_norm hφ_comp.aestronglyMeasurable]
  refine ⟨(hφ_comp.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let g : α × 𝓧 → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (‖φ p.1 p.2‖ ^ 2)
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp (hφ.norm.pow 2).measurable
  let ψ : α → ℝ := fun a ↦ ∫ z, ‖φ a z‖ ^ 2 ∂(P.map Z)
  have hψ_meas : Measurable ψ := ((hφ.norm.pow 2).integral_prod_right').measurable
  have hprod : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod (P.map Z) := by
    have h := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
      hm hX hZ hindep (A := Set.univ) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using h
  have hle : ∫⁻ ω, ‖‖φ (X ω) (Z ω)‖ ^ 2‖ₑ ∂P ≤ ∫⁻ ω, ‖M (X ω)‖ₑ ∂P := by
    calc ∫⁻ ω, ‖‖φ (X ω) (Z ω)‖ ^ 2‖ₑ ∂P
        = ∫⁻ ω, g (X ω, Z ω) ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          exact Real.eNorm_of_nonneg (sq_nonneg _)
      _ = ∫⁻ p, g p ∂(P.map (fun ω ↦ (X ω, Z ω))) :=
          (lintegral_map hg_meas hXY).symm
      _ = ∫⁻ p, g p ∂((P.map X).prod (P.map Z)) := by rw [hprod]
      _ = ∫⁻ a, ∫⁻ z, g (a, z) ∂(P.map Z) ∂(P.map X) :=
          lintegral_prod g hg_meas.aemeasurable
      _ = ∫⁻ a, ENNReal.ofReal (ψ a) ∂(P.map X) := by
          refine lintegral_congr fun a ↦ ?_
          exact (ofReal_integral_eq_lintegral_ofReal (hφ_int a)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      _ = ∫⁻ ω, ENNReal.ofReal (ψ (X ω)) ∂P :=
          lintegral_map (ENNReal.measurable_ofReal.comp hψ_meas) hX'
      _ ≤ ∫⁻ ω, ENNReal.ofReal (M (X ω)) ∂P :=
          lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hφ_bd (X ω))
      _ = ∫⁻ ω, ‖M (X ω)‖ₑ ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          exact (Real.eNorm_of_nonneg (hM_nn (X ω))).symm
  exact hle.trans_lt hM_int.2

/-- **Carathéodory conditional expectation with an independent innovation:** if `α` is separable
metrizable with `OpensMeasurableSpace α`, `φ a z` is continuous in `a` for each `z` and strongly
measurable in `z` for each `a`, `X` is `m`-measurable, `Z` is independent of `m`, and
`ω ↦ φ (X ω) (Z ω)` is integrable, then `P[fun ω ↦ φ (X ω) (Z ω) | m]` equals
`fun ω ↦ ∫ z, φ (X ω) z ∂(P.map Z)` almost everywhere. -/
theorem condExp_comp_prodMk_ae_eq_integral_of_caratheodory
    {Ω α 𝓧 E : Type*} {m mΩ : MeasurableSpace Ω}
    [TopologicalSpace α] [MetrizableSpace α] {mα : MeasurableSpace α}
    [SecondCountableTopology α] [OpensMeasurableSpace α] {m𝓧 : MeasurableSpace 𝓧}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Z : Ω → 𝓧} {φ : α → 𝓧 → E}
    (hm : m ≤ mΩ) (hX : Measurable[m] X) (hZ : Measurable Z)
    (hindep : Indep (m𝓧.comap Z) m P)
    (hφ_cont : ∀ z, Continuous (fun a ↦ φ a z))
    (hφ_meas : ∀ a, StronglyMeasurable (φ a))
    (hint : Integrable (fun ω ↦ φ (X ω) (Z ω)) P) :
    P[fun ω ↦ φ (X ω) (Z ω) | m] =ᵐ[P] fun ω ↦ ∫ z, φ (X ω) z ∂(P.map Z) :=
  TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm hX hZ hindep
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hφ_cont hφ_meas) hint

/-- **Conditional second-moment bound with an independent innovation:** under the hypotheses of
`ProbabilityTheory.memLp_two_comp_prodMk_of_indep`, the conditional second moment of
`ω ↦ φ (X ω) (Z ω)` given `m` is bounded almost everywhere by `ω ↦ M (X ω)`. -/
theorem condExp_norm_sq_comp_prodMk_ae_le_of_indep
    {Ω α 𝓧 E : Type*} {m mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α}
    {m𝓧 : MeasurableSpace 𝓧} [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Z : Ω → 𝓧} {φ : α → 𝓧 → E} {M : α → ℝ}
    (hm : m ≤ mΩ) (hX : Measurable[m] X) (hZ : Measurable Z)
    (hindep : Indep (m𝓧.comap Z) m P)
    (hφ : StronglyMeasurable (Function.uncurry φ))
    (hφ_int : ∀ a, Integrable (fun z ↦ ‖φ a z‖ ^ 2) (P.map Z))
    (hφ_bd : ∀ a, ∫ z, ‖φ a z‖ ^ 2 ∂(P.map Z) ≤ M a)
    (hM_nn : ∀ a, 0 ≤ M a) (hM_int : Integrable (fun ω ↦ M (X ω)) P) :
    P[fun ω ↦ ‖φ (X ω) (Z ω)‖ ^ 2 | m] ≤ᵐ[P] fun ω ↦ M (X ω) := by
  have hL2 := memLp_two_comp_prodMk_of_indep hm hX hZ hindep hφ hφ_int hφ_bd hM_nn hM_int
  have hint_sq : Integrable (fun ω ↦ ‖φ (X ω) (Z ω)‖ ^ 2) P :=
    hL2.integrable_norm_pow (by norm_num)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hX hZ hindep (f := fun p : α × 𝓧 ↦ ‖φ p.1 p.2‖ ^ 2) (hφ.norm.pow 2) hint_sq
  filter_upwards [hce] with ω hω
  rw [hω]
  exact hφ_bd (X ω)

/-- **Conditional variance contraction under conditional expectation subtraction:** for any `U`
and `m`-strongly measurable `μ` in `L²(P; E)` with `P[U | m] =ᵐ[P] μ`,
`P[fun ω ↦ ‖U ω - μ ω‖ ^ 2 | m] ≤ᵐ[P] P[fun ω ↦ ‖U ω‖ ^ 2 | m]`. -/
theorem condExp_norm_sub_condExp_sq_ae_le
    {Ω E : Type*} {m mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {U μ : Ω → E}
    (hU : MemLp U 2 P) (hμ_meas : StronglyMeasurable[m] μ) (hμ_L2 : MemLp μ 2 P)
    (hμ : P[U | m] =ᵐ[P] μ) :
    P[fun ω ↦ ‖U ω - μ ω‖ ^ 2 | m] ≤ᵐ[P] P[fun ω ↦ ‖U ω‖ ^ 2 | m] := by
  let ℱ : Filtration ℕ mΩ := ⟨fun _ ↦ m, fun _ _ _ ↦ le_rfl, fun _ ↦ hm⟩
  have hY_zero : P[U - μ | ℱ 0] =ᵐ[P] 0 := by
    have hsub := condExp_sub (hU.integrable one_le_two) (hμ_L2.integrable one_le_two) m
    have hcm := condExp_of_stronglyMeasurable hm hμ_meas (hμ_L2.integrable one_le_two)
    filter_upwards [hsub, hμ] with ω hs hω
    change P[U - μ | m] ω = 0
    rw [hs, Pi.sub_apply, hω, hcm, sub_self]
  have heq := condExp_norm_add_sq_ae_eq_of_condExp_zero (ℱ := ℱ) (k := 0) (Z := U)
    hμ_meas hμ_L2 (hU.sub hμ_L2) hY_zero (Eventually.of_forall fun ω ↦ by simp)
  filter_upwards [heq] with ω hω
  simp only [Pi.add_apply] at hω
  change P[fun ω ↦ ‖(U - μ) ω‖ ^ 2 | ℱ 0] ω ≤ P[fun ω ↦ ‖U ω‖ ^ 2 | ℱ 0] ω
  linarith [sq_nonneg ‖μ ω‖]

/-- **Mini-batch variance reduction for pairwise independent Hilbert-space samples:** for `0 < B`
and pairwise independent `L²(P; E)` samples `Y : Fin B → Ω → E` with common mean `μ` and
second-moment deviations at most `σ ^ 2`, the empirical average has mean squared deviation at most
`σ ^ 2 / B`. -/
theorem integral_norm_avg_sub_sq_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [mE : MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℕ} (hB : 0 < B)
    {Y : Fin B → Ω → E} {μ : E} {σ : ℝ}
    (hY_meas : ∀ i, StronglyMeasurable (Y i))
    (hY_L2 : ∀ i, MemLp (Y i) 2 P)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂P = μ)
    (hY_indep : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) P))
    (hY_var : ∀ i, ∫ ω, ‖Y i ω - μ‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, ‖(B : ℝ)⁻¹ • ∑ i : Fin B, Y i ω - μ‖ ^ 2 ∂P ≤ σ ^ 2 / (B : ℝ) := by
  let Z : Fin B → Ω → E := fun i ω ↦ Y i ω - μ
  have hZ_sm : ∀ i, StronglyMeasurable (Z i) := fun i ↦ (hY_meas i).sub stronglyMeasurable_const
  have hZ_L2 : ∀ i, MemLp (Z i) 2 P := fun i ↦ (hY_L2 i).sub (memLp_const μ)
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i ↦ by
    simp only [Z]
    rw [integral_sub ((hY_L2 i).integrable one_le_two) (integrable_const μ),
      hY_mean i, integral_const, probReal_univ, one_smul, sub_self]
  have hmB : borel E ≤ mE := OpensMeasurableSpace.borel_le
  have hZ_meas_borel : ∀ i, @Measurable Ω E mΩ (borel E) (Z i) := fun i ↦
    stronglyMeasurable_measurable_borel (hZ_sm i)
  have h_offdiag : ∀ i j : Fin B, i ≠ j → ∫ ω, ⟪Z i ω, Z j ω⟫ ∂P = 0 := by
    intro i j hij
    let mi : MeasurableSpace Ω := (borel E).comap (Z i)
    let mj : MeasurableSpace Ω := (borel E).comap (Z j)
    have hmi : mi ≤ mΩ := @Measurable.comap_le Ω E mΩ (borel E) (Z i) (hZ_meas_borel i)
    have hmj : mj ≤ mΩ := @Measurable.comap_le Ω E mΩ (borel E) (Z j) (hZ_meas_borel j)
    have hZi_sm : StronglyMeasurable[mi] (Z i) := stronglyMeasurable_comap_borel (hZ_sm i)
    have hZj_sm : StronglyMeasurable[mj] (Z j) := stronglyMeasurable_comap_borel (hZ_sm j)
    have hsub_meas : @Measurable E E (borel E) (borel E) (fun x : E ↦ x - μ) :=
      measurable_sub_const_borel μ
    have hmi_le : mi ≤ mE.comap (Y i) := by
      have h1 : (borel E).comap (fun x : E ↦ x - μ) ≤ borel E := hsub_meas.comap_le
      have h2 : mi = ((borel E).comap (fun x : E ↦ x - μ)).comap (Y i) := by
        rw [MeasurableSpace.comap_comp]
        rfl
      rw [h2]
      exact (MeasurableSpace.comap_mono h1).trans (MeasurableSpace.comap_mono hmB)
    have hmj_le : mj ≤ mE.comap (Y j) := by
      have h1 : (borel E).comap (fun x : E ↦ x - μ) ≤ borel E := hsub_meas.comap_le
      have h2 : mj = ((borel E).comap (fun x : E ↦ x - μ)).comap (Y j) := by
        rw [MeasurableSpace.comap_comp]
        rfl
      rw [h2]
      exact (MeasurableSpace.comap_mono h1).trans (MeasurableSpace.comap_mono hmB)
    have hind_m : Indep mi mj P :=
      indep_of_indep_of_le_right (indep_of_indep_of_le_left (hY_indep hij) hmi_le) hmj_le
    have hce_Zj : P[Z j | mi] =ᵐ[P] 0 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (g := (0 : Ω → E)) hmi
        ((hZ_L2 j).integrable one_le_two) (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_)
        stronglyMeasurable_zero.aestronglyMeasurable).symm
      have hind_id : Indep mi (mj.comap id) P := by simpa [MeasurableSpace.comap_id] using hind_m
      have hid_meas : @Measurable Ω Ω mΩ mj id := measurable_id.mono hmj le_rfl
      have hset := Indep.setIntegral_eq_smul (𝓧 := Ω) (m𝓧 := mj) hmi hind_id
        hid_meas.aemeasurable hA hZj_sm.aestronglyMeasurable
      simp only [id_eq] at hset
      rw [show (fun ω ↦ (0 : Ω → E) ω) = fun _ ↦ (0 : E) from rfl, integral_zero,
        hset, hZ_mean j, smul_zero]
    have hinner_int : Integrable (fun ω ↦ ⟪Z i ω, Z j ω⟫) P :=
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hZ_L2 i) (hZ_L2 j))
    have hpull : P[fun ω ↦ ⟪Z i ω, Z j ω⟫ | mi] =ᵐ[P] fun ω ↦ ⟪Z i ω, P[Z j | mi] ω⟫ :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hZi_sm hinner_int
        ((hZ_L2 j).integrable one_le_two)
    have hce_inner : P[fun ω ↦ ⟪Z i ω, Z j ω⟫ | mi] =ᵐ[P] 0 := by
      filter_upwards [hpull, hce_Zj] with ω hp hz
      rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]
    calc ∫ ω, ⟪Z i ω, Z j ω⟫ ∂P
        = ∫ ω, P[fun ω ↦ ⟪Z i ω, Z j ω⟫ | mi] ω ∂P := (integral_condExp hmi).symm
      _ = ∫ _ω, (0 : ℝ) ∂P := integral_congr_ae hce_inner
      _ = 0 := integral_zero Ω ℝ
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have havg_eq : ∀ ω, (B : ℝ)⁻¹ • ∑ i : Fin B, Y i ω - μ = (B : ℝ)⁻¹ • ∑ i : Fin B, Z i ω := by
    intro ω
    simp only [Z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hB_ne, one_smul]
  have hnorm_eq : ∀ ω, ‖(B : ℝ)⁻¹ • ∑ i : Fin B, Y i ω - μ‖ ^ 2 =
      (B : ℝ)⁻¹ ^ 2 * ∑ i : Fin B, ∑ j : Fin B, ⟪Z i ω, Z j ω⟫ := by
    intro ω
    rw [havg_eq ω, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  have hint_ij : ∀ i j : Fin B, Integrable (fun ω ↦ ⟪Z i ω, Z j ω⟫) P := fun i j ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hZ_L2 i) (hZ_L2 j))
  calc ∫ ω, ‖(B : ℝ)⁻¹ • ∑ i : Fin B, Y i ω - μ‖ ^ 2 ∂P
      = ∫ ω, (B : ℝ)⁻¹ ^ 2 * ∑ i : Fin B, ∑ j : Fin B, ⟪Z i ω, Z j ω⟫ ∂P :=
        integral_congr_ae (Eventually.of_forall hnorm_eq)
    _ = (B : ℝ)⁻¹ ^ 2 * ∫ ω, ∑ i : Fin B, ∑ j : Fin B, ⟪Z i ω, Z j ω⟫ ∂P :=
        integral_const_mul _ _
    _ = (B : ℝ)⁻¹ ^ 2 * ∑ i : Fin B, ∫ ω, ∑ j : Fin B, ⟪Z i ω, Z j ω⟫ ∂P := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    _ = (B : ℝ)⁻¹ ^ 2 * ∑ i : Fin B, ∑ j : Fin B, ∫ ω, ⟪Z i ω, Z j ω⟫ ∂P := by
        congr 1
        refine sum_congr rfl fun i _ ↦ ?_
        exact integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j
    _ = (B : ℝ)⁻¹ ^ 2 * ∑ i : Fin B, ∫ ω, ‖Z i ω‖ ^ 2 ∂P := by
        congr 1
        refine sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp only [real_inner_self_eq_norm_sq]
        · intro j _ hji
          exact h_offdiag i j hji.symm
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    _ ≤ (B : ℝ)⁻¹ ^ 2 * ∑ _i : Fin B, σ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hY_var i) (sq_nonneg _)
    _ = σ ^ 2 / (B : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hB_ne]

end CaratheodoryAndVariance

/-! ### Concave fractional-power Jensen inequality and range Cauchy–Schwarz -/

section ConcaveJensenAndCauchySchwarz

/-- **Concave fractional-power Jensen inequality:** on a probability space, for `0 < p ≤ 1` and
`0 ≤ᵐ[P] X` with `Integrable X P`, `ω ↦ X ω ^ p` is integrable and
`∫ ω, X ω ^ p ∂P ≤ (∫ ω, X ω ∂P) ^ p`. -/
theorem integral_rpow_le_rpow_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {X : Ω → ℝ}
    (hX_nn : 0 ≤ᵐ[P] X) (hX_int : Integrable X P) :
    Integrable (fun ω ↦ X ω ^ p) P ∧ ∫ ω, X ω ^ p ∂P ≤ (∫ ω, X ω ∂P) ^ p := by
  have hXp_aesm : AEStronglyMeasurable (fun ω ↦ X ω ^ p) P :=
    (hX_int.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
  set M : ℝ := ∫ ω, X ω ∂P
  have hM_nn : 0 ≤ M := integral_nonneg_of_ae hX_nn
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hX0 : X =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hX_nn hX_int).1 hM0.symm
    have hXp0 : (fun ω ↦ X ω ^ p) =ᵐ[P] 0 := by
      filter_upwards [hX0] with ω hω
      simp [hω, Real.zero_rpow hp0.ne']
    refine ⟨(integrable_zero Ω ℝ P).congr hXp0.symm, ?_⟩
    simp only [integral_congr_ae hXp0, Pi.zero_apply, integral_zero, ← hM0, Real.zero_rpow hp0.ne',
      le_rfl]
  · have hMp_pos : 0 < M ^ p := Real.rpow_pos_of_pos hM_pos p
    let c : ℝ := p * M ^ p / M
    let d : ℝ := (1 - p) * M ^ p
    have hpt : ∀ x : ℝ, 0 ≤ x → x ^ p ≤ c * x + d := fun x hx ↦ by
      have ham := Real.geom_mean_le_arith_mean2_weighted
        hp0.le (sub_nonneg.2 hp1) (div_nonneg hx hM_pos.le) zero_le_one (add_sub_cancel p 1)
      rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hx hM_pos.le] at ham
      have hmul := mul_le_mul_of_nonneg_left ham hMp_pos.le
      rw [mul_div_cancel₀ _ hMp_pos.ne'] at hmul
      refine hmul.trans_eq ?_
      dsimp only [c, d]
      ring
    have hdom_int : Integrable (fun ω ↦ c * X ω + d) P :=
      (hX_int.const_mul c).add (integrable_const d)
    have hXp_int : Integrable (fun ω ↦ X ω ^ p) P := by
      refine hdom_int.mono' hXp_aesm ?_
      filter_upwards [hX_nn] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hω p)]
      exact hpt (X ω) hω
    refine ⟨hXp_int, ?_⟩
    have hint_le : ∫ ω, X ω ^ p ∂P ≤ ∫ ω, c * X ω + d ∂P := by
      refine integral_mono_ae hXp_int hdom_int ?_
      filter_upwards [hX_nn] with ω hω
      exact hpt (X ω) hω
    refine hint_le.trans_eq ?_
    rw [integral_add (hX_int.const_mul c) (integrable_const d), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    change c * M + d = M ^ p
    dsimp only [c, d]
    rw [div_mul_cancel₀ _ hM_pos.ne']
    ring

/-- **Concave square-root Jensen inequality:** on a probability space, if `0 ≤ᵐ[P] X` and
`Integrable X P`, then `ω ↦ Real.sqrt (X ω)` is integrable and
`∫ ω, Real.sqrt (X ω) ∂P ≤ Real.sqrt (∫ ω, X ω ∂P)`. -/
theorem integrable_and_integral_sqrt_le_sqrt_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_nn : 0 ≤ᵐ[P] X) (hX_int : Integrable X P) :
    Integrable (fun ω ↦ Real.sqrt (X ω)) P ∧
      ∫ ω, Real.sqrt (X ω) ∂P ≤ Real.sqrt (∫ ω, X ω ∂P) := by
  simpa only [Real.sqrt_eq_rpow] using
    integral_rpow_le_rpow_integral (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hX_nn hX_int

/-- **Range Cauchy–Schwarz inequality for normed vectors:** for any `v : ℕ → E` and `T : ℕ`,
`∑ t ∈ Finset.range T, ‖v t‖ ≤ Real.sqrt T * Real.sqrt (∑ t ∈ Finset.range T, ‖v t‖ ^ 2)`. -/
theorem sum_range_norm_le_sqrt_mul_sum_sq
    {E : Type*} [SeminormedAddCommGroup E] (v : ℕ → E) (T : ℕ) :
    ∑ t ∈ Finset.range T, ‖v t‖ ≤
      Real.sqrt (T : ℝ) * Real.sqrt (∑ t ∈ Finset.range T, ‖v t‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ ↦ (1 : ℝ)) (fun t ↦ ‖v t‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
  rw [← Real.sqrt_mul (Nat.cast_nonneg T)]
  exact Real.le_sqrt_of_sq_le hcs

end ConcaveJensenAndCauchySchwarz

/-! ### STORM one-step conditional recursion and error telescoping -/

section StormRecursionAndTelescoping

/-- **STORM one-step conditional squared-error recursion:** on a finite measure space, if
`0 ≤ β ≤ 1`, `e_t` is `m`-strongly measurable in `L²(P; E)`, `δ₁, δ₂ ∈ L²(P; E)` satisfy
`P[δ₁ | m] =ᵐ[P] 0` and `P[δ₂ | m] =ᵐ[P] 0`, and
`e_next =ᵐ[P] fun ω ↦ (1 - β) • e_t ω + δ₁ ω + β • δ₂ ω`, then
`P[fun ω ↦ ‖e_next ω‖ ^ 2 | m] ≤ᵐ[P] fun ω ↦ (1 - β) * ‖e_t ω‖ ^ 2 +
2 * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | m] ω + 2 * β ^ 2 * P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | m] ω`. -/
theorem condExp_storm_error_sq_le
    {Ω E : Type*} {m mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {e_t δ₁ δ₂ e_next : Ω → E}
    (he_t_meas : StronglyMeasurable[m] e_t) (he_t_L2 : MemLp e_t 2 P)
    (hδ₁_L2 : MemLp δ₁ 2 P) (hδ₂_L2 : MemLp δ₂ 2 P)
    (hδ₁_zero : P[δ₁ | m] =ᵐ[P] 0) (hδ₂_zero : P[δ₂ | m] =ᵐ[P] 0)
    (hstep : e_next =ᵐ[P] fun ω ↦ (1 - β) • e_t ω + δ₁ ω + β • δ₂ ω) :
    P[fun ω ↦ ‖e_next ω‖ ^ 2 | m] ≤ᵐ[P]
      fun ω ↦ (1 - β) * ‖e_t ω‖ ^ 2 +
        2 * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | m] ω + 2 * β ^ 2 * P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | m] ω := by
  let ℱ : Filtration ℕ mΩ := ⟨fun _ ↦ m, fun _ _ _ ↦ le_rfl, fun _ ↦ hm⟩
  let X : Ω → E := fun ω ↦ (1 - β) • e_t ω
  let Y : Ω → E := fun ω ↦ δ₁ ω + β • δ₂ ω
  have hX_meas : StronglyMeasurable[ℱ 0] X := he_t_meas.const_smul (1 - β)
  have hX_L2 : MemLp X 2 P := he_t_L2.const_smul (1 - β)
  have hY_L2 : MemLp Y 2 P := hδ₁_L2.add (hδ₂_L2.const_smul β)
  have hY_zero : P[Y | ℱ 0] =ᵐ[P] 0 := by
    have hadd := condExp_add (hδ₁_L2.integrable one_le_two)
      ((hδ₂_L2.const_smul β).integrable one_le_two) m
    have hsm := condExp_smul (μ := P) β δ₂ m
    filter_upwards [hadd, hsm, hδ₁_zero, hδ₂_zero] with ω ha hs h1 h2
    change P[δ₁ + β • δ₂ | m] ω = 0
    rw [ha, Pi.add_apply, h1, Pi.zero_apply, zero_add]
    change P[β • δ₂ | m] ω = 0
    rw [hs, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  have hZ : e_next =ᵐ[P] X + Y := by
    filter_upwards [hstep] with ω hω
    simpa [X, Y, add_assoc] using hω
  have hpyth := condExp_norm_add_sq_ae_eq_of_condExp_zero
    hX_meas hX_L2 hY_L2 hY_zero hZ
  have hY_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY_L2.integrable_norm_pow (by norm_num)
  have hδ₁_sq_int : Integrable (fun ω ↦ ‖δ₁ ω‖ ^ 2) P := hδ₁_L2.integrable_norm_pow (by norm_num)
  have hδ₂_sq_int : Integrable (fun ω ↦ ‖δ₂ ω‖ ^ 2) P := hδ₂_L2.integrable_norm_pow (by norm_num)
  have hdom_int : Integrable (fun ω ↦ 2 * ‖δ₁ ω‖ ^ 2 + 2 * β ^ 2 * ‖δ₂ ω‖ ^ 2) P :=
    (hδ₁_sq_int.const_mul 2).add (hδ₂_sq_int.const_mul (2 * β ^ 2))
  have hY_pt : ∀ ω, ‖Y ω‖ ^ 2 ≤ 2 * ‖δ₁ ω‖ ^ 2 + 2 * β ^ 2 * ‖δ₂ ω‖ ^ 2 := fun ω ↦ by
    have htri : ‖δ₁ ω + β • δ₂ ω‖ ≤ ‖δ₁ ω‖ + β * ‖δ₂ ω‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg hβ0]
    have hsq : ‖δ₁ ω + β • δ₂ ω‖ ^ 2 ≤ (‖δ₁ ω‖ + β * ‖δ₂ ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖δ₁ ω‖ - β * ‖δ₂ ω‖)]
  have hcond_Y : P[fun ω ↦ ‖Y ω‖ ^ 2 | m] ≤ᵐ[P]
      fun ω ↦ 2 * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | m] ω + 2 * β ^ 2 * P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | m] ω := by
    have hmono := condExp_mono hY_sq_int hdom_int (Eventually.of_forall hY_pt) (m := m)
    have hadd := condExp_add (hδ₁_sq_int.const_mul 2) (hδ₂_sq_int.const_mul (2 * β ^ 2)) m
    have hsm1 := condExp_smul (μ := P) (2 : ℝ) (fun ω ↦ ‖δ₁ ω‖ ^ 2) m
    have hsm2 := condExp_smul (μ := P) (2 * β ^ 2) (fun ω ↦ ‖δ₂ ω‖ ^ 2) m
    filter_upwards [hmono, hadd, hsm1, hsm2] with ω hmω ha hs1 hs2
    refine hmω.trans_eq ?_
    have ha' : P[fun ω ↦ 2 * ‖δ₁ ω‖ ^ 2 + 2 * β ^ 2 * ‖δ₂ ω‖ ^ 2 | m] ω =
        P[fun ω ↦ 2 * ‖δ₁ ω‖ ^ 2 | m] ω + P[fun ω ↦ 2 * β ^ 2 * ‖δ₂ ω‖ ^ 2 | m] ω := ha
    rw [ha']
    change P[(2 : ℝ) • fun ω ↦ ‖δ₁ ω‖ ^ 2 | m] ω +
        P[(2 * β ^ 2) • fun ω ↦ ‖δ₂ ω‖ ^ 2 | m] ω = _
    rw [hs1, hs2]
    simp [smul_eq_mul]
  filter_upwards [hpyth, hcond_Y] with ω heq hYω
  simp only [Pi.add_apply] at heq
  have hX_le : ‖X ω‖ ^ 2 ≤ (1 - β) * ‖e_t ω‖ ^ 2 := by
    have h1β_nn : 0 ≤ 1 - β := sub_nonneg.2 hβ1
    have h1β_le : 1 - β ≤ 1 := sub_le_self 1 hβ0
    rw [show ‖X ω‖ ^ 2 = (1 - β) ^ 2 * ‖e_t ω‖ ^ 2 by
      simp [X, norm_smul, Real.norm_of_nonneg h1β_nn, mul_pow]]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  change P[fun ω ↦ ‖e_next ω‖ ^ 2 | ℱ 0] ω ≤ _
  rw [heq]
  linarith

/-- **Weighted STORM finite-horizon error telescoping bound:** for `0 < β` and samplewise
nonincreasing nonnegative weights `η t ω` satisfying the expected one-step contraction
`∫ ω, η t ω * ‖e (t + 1) ω‖ ^ 2 ∂P ≤ (1 - β) * ∫ ω, η t ω * ‖e t ω‖ ^ 2 ∂P + 2 * A t +
2 * β ^ 2 * B t` for `t < T`,
`∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖e t ω‖ ^ 2 ∂P ≤ β⁻¹ * ∫ ω, η 0 ω * ‖e 0 ω‖ ^ 2 ∂P +
∑ t ∈ Finset.range T, (2 * β⁻¹ * A t + 2 * β * B t)`. -/
theorem integral_storm_weighted_error_sum_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E]
    {P : Measure Ω} {β : ℝ} (hβ0 : 0 < β)
    {T : ℕ} {η : ℕ → Ω → ℝ} {e : ℕ → Ω → E} {A B : ℕ → ℝ}
    (hη0_nn : ∀ᵐ ω ∂P, 0 ≤ η 0 ω)
    (hη_nn : ∀ t < T, ∀ᵐ ω ∂P, 0 ≤ η t ω)
    (hη_anti : ∀ t, t + 1 < T → ∀ᵐ ω ∂P, η (t + 1) ω ≤ η t ω)
    (hint_curr : ∀ t < T, Integrable (fun ω ↦ η t ω * ‖e t ω‖ ^ 2) P)
    (hint_next : ∀ t < T, Integrable (fun ω ↦ η t ω * ‖e (t + 1) ω‖ ^ 2) P)
    (hstep : ∀ t < T, ∫ ω, η t ω * ‖e (t + 1) ω‖ ^ 2 ∂P ≤
      (1 - β) * ∫ ω, η t ω * ‖e t ω‖ ^ 2 ∂P + 2 * A t + 2 * β ^ 2 * B t) :
    ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖e t ω‖ ^ 2 ∂P ≤
      β⁻¹ * ∫ ω, η 0 ω * ‖e 0 ω‖ ^ 2 ∂P +
        ∑ t ∈ Finset.range T, (2 * β⁻¹ * A t + 2 * β * B t) := by
  let E_fn : ℕ → ℝ := fun t ↦ ∫ ω, η t ω * ‖e t ω‖ ^ 2 ∂P
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    have hE0_nn : 0 ≤ E_fn 0 := integral_nonneg_of_ae <| by
      filter_upwards [hη0_nn] with ω hω
      exact mul_nonneg hω (sq_nonneg _)
    exact mul_nonneg (inv_nonneg.2 hβ0.le) hE0_nn
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
    have hstep_inner : ∀ t < N, β * E_fn t ≤ (E_fn t - E_fn (t + 1)) +
        (2 * A t + 2 * β ^ 2 * B t) := by
      intro t ht
      have ht_succ : t < N + 1 := by omega
      have ht1_succ : t + 1 < N + 1 := by omega
      have hmono : E_fn (t + 1) ≤ ∫ ω, η t ω * ‖e (t + 1) ω‖ ^ 2 ∂P := by
        refine integral_mono_ae (hint_curr (t + 1) ht1_succ) (hint_next t ht_succ) ?_
        filter_upwards [hη_anti t ht1_succ] with ω hω
        exact mul_le_mul_of_nonneg_right hω (sq_nonneg _)
      have hst := hstep t ht_succ
      dsimp only [E_fn] at hmono ⊢
      linarith
    have hlast : β * E_fn N ≤ E_fn N + (2 * A N + 2 * β ^ 2 * B N) := by
      have hnn : 0 ≤ ∫ ω, η N ω * ‖e (N + 1) ω‖ ^ 2 ∂P := integral_nonneg_of_ae <| by
        filter_upwards [hη_nn N (Nat.lt_succ_self N)] with ω hω
        exact mul_nonneg hω (sq_nonneg _)
      have hst := hstep N (Nat.lt_succ_self N)
      dsimp only [E_fn]
      linarith
    have hsum_inner : ∑ t ∈ Finset.range N, β * E_fn t ≤
        (E_fn 0 - E_fn N) + ∑ t ∈ Finset.range N, (2 * A t + 2 * β ^ 2 * B t) := by
      calc ∑ t ∈ Finset.range N, β * E_fn t
          ≤ ∑ t ∈ Finset.range N, ((E_fn t - E_fn (t + 1)) + (2 * A t + 2 * β ^ 2 * B t)) :=
            Finset.sum_le_sum fun t ht ↦ hstep_inner t (Finset.mem_range.mp ht)
        _ = (∑ t ∈ Finset.range N, (E_fn t - E_fn (t + 1))) +
              ∑ t ∈ Finset.range N, (2 * A t + 2 * β ^ 2 * B t) := Finset.sum_add_distrib
        _ = (E_fn 0 - E_fn N) + ∑ t ∈ Finset.range N, (2 * A t + 2 * β ^ 2 * B t) := by
            rw [Finset.sum_range_sub' E_fn N]
    have hsum_all : β * ∑ t ∈ Finset.range (N + 1), E_fn t ≤
        E_fn 0 + ∑ t ∈ Finset.range (N + 1), (2 * A t + 2 * β ^ 2 * B t) := by
      rw [Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.2 hβ0.le)
    rw [inv_mul_cancel_left₀ hβ0.ne', mul_add, Finset.mul_sum] at hmul
    refine hmul.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    field_simp [hβ0.ne']

/-- **Unweighted STORM finite-horizon error telescoping bound:** specialization of
`ProbabilityTheory.integral_storm_weighted_error_sum_le` to unit weights `η ≡ 1` when
`e t ∈ L²(P; E)` for all `t ≤ T`. -/
theorem integral_storm_error_sum_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E]
    {P : Measure Ω} {β : ℝ} (hβ0 : 0 < β)
    {T : ℕ} {e : ℕ → Ω → E} {A B : ℕ → ℝ}
    (he_L2 : ∀ t ≤ T, MemLp (e t) 2 P)
    (hstep : ∀ t < T, ∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂P ≤
      (1 - β) * ∫ ω, ‖e t ω‖ ^ 2 ∂P + 2 * A t + 2 * β ^ 2 * B t) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂P ≤
      β⁻¹ * ∫ ω, ‖e 0 ω‖ ^ 2 ∂P +
        ∑ t ∈ Finset.range T, (2 * β⁻¹ * A t + 2 * β * B t) := by
  have hres := integral_storm_weighted_error_sum_le hβ0 (T := T) (η := fun _ _ ↦ (1 : ℝ))
    (e := e) (A := A) (B := B)
    (Eventually.of_forall fun _ ↦ zero_le_one)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ zero_le_one)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun t ht ↦ by
      simpa only [one_mul] using (memLp_norm_of_memLp (he_L2 t ht.le)).integrable_sq)
    (fun t ht ↦ by
      simpa only [one_mul] using (memLp_norm_of_memLp (he_L2 (t + 1) ht)).integrable_sq)
    (fun t ht ↦ by simpa only [one_mul] using hstep t ht)
  simpa only [one_mul] using hres

end StormRecursionAndTelescoping

/-! ### Smooth descent-with-error telescoping and randomized uniform stopping -/

section SmoothDescentAndStopping

/-- **Pathwise $L$-smooth descent with estimator error:** for `TauCeti.HasLipschitzGrad L f gradf`,
`x (t + 1) = x t - η t • v t` with `0 ≤ η t` for `t < T`, and global lower bound `f_star ≤ f y`,
`∑ t < T, η t * ‖v t‖ ^ 2 ≤ 2 * (f (x 0) - f_star) + ∑ t < T, η t * ‖gradf (x t) - v t‖ ^ 2 +
L * ∑ t < T, (η t) ^ 2 * ‖v t‖ ^ 2`. -/
theorem smooth_descent_with_error_sum_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L f_star : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {T : ℕ} {x v : ℕ → E} {η : ℕ → ℝ}
    (hstep : ∀ t < T, x (t + 1) = x t - η t • v t)
    (hη : ∀ t < T, 0 ≤ η t) (hf_min : ∀ y, f_star ≤ f y) :
    ∑ t ∈ Finset.range T, η t * ‖v t‖ ^ 2 ≤
      2 * (f (x 0) - f_star) +
        ∑ t ∈ Finset.range T, η t * ‖gradf (x t) - v t‖ ^ 2 +
        L * ∑ t ∈ Finset.range T, (η t) ^ 2 * ‖v t‖ ^ 2 := by
  have hterm : ∀ t < T, η t * ‖v t‖ ^ 2 ≤
      2 * (f (x t) - f (x (t + 1))) + η t * ‖gradf (x t) - v t‖ ^ 2 +
        L * ((η t) ^ 2 * ‖v t‖ ^ 2) := by
    intro t ht
    have hdesc := hf.apply_le_add_inner_add_div_norm_sq (x t) (x (t + 1))
    rw [hstep t ht, sub_sub_cancel_left] at hdesc
    have h_inner : ⟪gradf (x t), -(η t • v t)⟫ = -η t * ⟪gradf (x t), v t⟫ := by
      rw [inner_neg_right, real_inner_smul_right, neg_mul]
    have h_norm : ‖-(η t • v t)‖ ^ 2 = (η t) ^ 2 * ‖v t‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (hη t ht), mul_pow]
    have h_diff_sq : ‖gradf (x t) - v t‖ ^ 2 =
        ‖gradf (x t)‖ ^ 2 - 2 * ⟪gradf (x t), v t⟫ + ‖v t‖ ^ 2 :=
      norm_sub_sq_real _ _
    have h_lin : -2 * ⟪gradf (x t), v t⟫ ≤ ‖gradf (x t) - v t‖ ^ 2 - ‖v t‖ ^ 2 := by
      linarith [sq_nonneg ‖gradf (x t)‖]
    have hmul := mul_le_mul_of_nonneg_left h_lin (hη t ht)
    rw [h_inner, h_norm] at hdesc
    rw [hstep t ht]
    linarith [show 2 * (-η t * ⟪gradf (x t), v t⟫) = η t * (-2 * ⟪gradf (x t), v t⟫) by ring]
  have hsum : ∑ t ∈ Finset.range T, η t * ‖v t‖ ^ 2 ≤
      ∑ t ∈ Finset.range T, (2 * (f (x t) - f (x (t + 1))) +
        η t * ‖gradf (x t) - v t‖ ^ 2 + L * ((η t) ^ 2 * ‖v t‖ ^ 2)) :=
    Finset.sum_le_sum fun t ht ↦ hterm t (Finset.mem_range.mp ht)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun t ↦ f (x t)) T] at hsum
  linarith [hf_min (x T)]

/-- **Product-measure uniform gradient-norm expectation identity:** for `1 ≤ T` and integrable
`ω ↦ ‖gradf (x t ω)‖` (`t < T`), integrating `‖gradf (x p.2 p.1)‖` against
`P.prod (uniformFinMeasure T hT)` equals `(T : ℝ)⁻¹ * ∑ t < T, ∫ ω, ‖gradf (x t ω)‖ ∂P`. -/
theorem integral_norm_grad_uniformFinMeasure_eq
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {gradf : E → E} {x : ℕ → Ω → E}
    {T : ℕ} (hT : 1 ≤ T) (hint : ∀ t < T, Integrable (fun ω ↦ ‖gradf (x t ω)‖) P) :
    ∫ p, ‖gradf (x p.2 p.1)‖ ∂(P.prod (uniformFinMeasure T hT)) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradf (x t ω)‖ ∂P :=
  integral_prod_uniformFinMeasure hT hint

/-- **Independent uniform randomized-stopping gradient-norm identity:** if `τ : Ω → Fin T` is
uniform (`P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹`) and independent of `ω ↦ ‖gradf (x k ω)‖`
for each `k : Fin T`, then
`∫ ω, ‖gradf (x (τ ω) ω)‖ ∂P = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradf (x t ω)‖ ∂P`. -/
theorem integral_norm_grad_stopping_eq
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {gradf : E → E} {x : ℕ → Ω → E}
    {T : ℕ} {τ : Ω → Fin T} (hτ : Measurable τ)
    (hτ_law : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹)
    (hint : ∀ t < T, Integrable (fun ω ↦ ‖gradf (x t ω)‖) P)
    (hind : ∀ k : Fin T, IndepFun τ (fun ω ↦ ‖gradf (x k ω)‖) P) :
    ∫ ω, ‖gradf (x (τ ω) ω)‖ ∂P =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradf (x t ω)‖ ∂P := by
  have hstop := integral_stopping_eq_weighted_avg (V := fun t ω ↦ ‖gradf (x t ω)‖)
    (p := fun _ ↦ (T : ℝ)⁻¹) hτ (fun _ _ ↦ by positivity) hτ_law hint hind
  rw [hstop, ← Finset.mul_sum]

/-- **Expected `ℓ²`-sum gradient-norm bound at an independent uniform stopping time:** for `1 ≤ T`
and an independent uniform stopping index `τ : Ω → Fin T`,
`∫ ω, ‖gradf (x (τ ω) ω)‖ ∂P ≤ (Real.sqrt T)⁻¹ * ∫ ω, Real.sqrt (∑ t < T, ‖gradf (x t ω)‖ ^ 2) ∂P`.
-/
theorem integral_norm_grad_stopping_le_inv_sqrt
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {gradf : E → E} {x : ℕ → Ω → E}
    {T : ℕ} (hT : 1 ≤ T) {τ : Ω → Fin T} (hτ : Measurable τ)
    (hτ_law : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹)
    (hint : ∀ t < T, Integrable (fun ω ↦ ‖gradf (x t ω)‖) P)
    (hsqrt_int : Integrable (fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T, ‖gradf (x t ω)‖ ^ 2)) P)
    (hind : ∀ k : Fin T, IndepFun τ (fun ω ↦ ‖gradf (x k ω)‖) P) :
    ∫ ω, ‖gradf (x (τ ω) ω)‖ ∂P ≤
      (Real.sqrt (T : ℝ))⁻¹ * ∫ ω, Real.sqrt (∑ t ∈ Finset.range T, ‖gradf (x t ω)‖ ^ 2) ∂P := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ‖gradf (x t ω)‖) P :=
    integrable_finsetSum (Finset.range T) fun t ht ↦ hint t (Finset.mem_range.mp ht)
  rw [integral_norm_grad_stopping_eq hτ hτ_law hint hind,
    ← integral_finsetSum (Finset.range T) fun t ht ↦ hint t (Finset.mem_range.mp ht)]
  have hmono : ∫ ω, ∑ t ∈ Finset.range T, ‖gradf (x t ω)‖ ∂P ≤
      ∫ ω, Real.sqrt (T : ℝ) * Real.sqrt (∑ t ∈ Finset.range T, ‖gradf (x t ω)‖ ^ 2) ∂P :=
    integral_mono hsum_int (hsqrt_int.const_mul _) fun ω ↦
      sum_range_norm_le_sqrt_mul_sum_sq (fun t ↦ gradf (x t ω)) T
  rw [integral_const_mul] at hmono
  calc (T : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range T, ‖gradf (x t ω)‖ ∂P
      ≤ (T : ℝ)⁻¹ *
          (Real.sqrt (T : ℝ) * ∫ ω, Real.sqrt (∑ t ∈ Finset.range T, ‖gradf (x t ω)‖ ^ 2) ∂P) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (Real.sqrt (T : ℝ))⁻¹ *
          ∫ ω, Real.sqrt (∑ t ∈ Finset.range T, ‖gradf (x t ω)‖ ^ 2) ∂P := by
        rw [← mul_assoc]
        congr 1
        field_simp [hT_pos.ne', hsqrt_pos.ne']
        rw [Real.sq_sqrt hT_pos.le]

/-- **Mean-square gradient bound at an independent uniform stopping time:** on a probability
space, for `1 ≤ T`, `ω ↦ gradf (x t ω)` in `L²(P; E)` (`t < T`), and an independent uniform
stopping index `τ : Ω → Fin T`,
`∫ ω, ‖gradf (x (τ ω) ω)‖ ∂P ≤ Real.sqrt ((T : ℝ)⁻¹ * ∑ t < T, ∫ ω, ‖gradf (x t ω)‖ ^ 2 ∂P)`. -/
theorem integral_norm_grad_stopping_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {gradf : E → E} {x : ℕ → Ω → E}
    {T : ℕ} (hT : 1 ≤ T) (hL2 : ∀ t < T, MemLp (fun ω ↦ gradf (x t ω)) 2 P)
    {τ : Ω → Fin T} (hτ : Measurable τ)
    (hτ_law : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹)
    (hind : ∀ k : Fin T, IndepFun τ (fun ω ↦ ‖gradf (x k ω)‖) P) :
    ∫ ω, ‖gradf (x (τ ω) ω)‖ ∂P ≤
      Real.sqrt ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradf (x t ω)‖ ^ 2 ∂P) := by
  have hint : ∀ t < T, Integrable (fun ω ↦ ‖gradf (x t ω)‖) P := fun t ht ↦
    (memLp_norm_of_memLp (hL2 t ht)).integrable one_le_two
  have hsq_int : ∀ t < T, Integrable (fun ω ↦ ‖gradf (x t ω)‖ ^ 2) P := fun t ht ↦
    (memLp_norm_of_memLp (hL2 t ht)).integrable_sq
  have hsum_sq_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ‖gradf (x t ω)‖ ^ 2) P :=
    integrable_finsetSum (Finset.range T) fun t ht ↦ hsq_int t (Finset.mem_range.mp ht)
  obtain ⟨hsqrt_int, hjen⟩ := integrable_and_integral_sqrt_le_sqrt_integral
    (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_sq_int
  have hstep1 := integral_norm_grad_stopping_le_inv_sqrt hT hτ hτ_law hint hsqrt_int hind
  have hstep2 := mul_le_mul_of_nonneg_left hjen (inv_nonneg.2 (Real.sqrt_nonneg (T : ℝ)))
  refine hstep1.trans (hstep2.trans_eq ?_)
  rw [integral_finsetSum (Finset.range T) fun t ht ↦ hsq_int t (Finset.mem_range.mp ht),
    ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]

end SmoothDescentAndStopping

/-! ### Nontrivial positive and sharpness witnesses -/

section Witnesses

private noncomputable def stormFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_stormFairCoinMeasure :
    IsProbabilityMeasure stormFairCoinMeasure where
  measure_univ := by simp [stormFairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_stormFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂stormFairCoinMeasure = (f true + f false) / 2 := by
  have hinv : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure hinv
  have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure hinv
  rw [stormFairCoinMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma condExp_bot_stormFairCoin (f : Bool → ℝ) :
    stormFairCoinMeasure[f | ⊥] = fun _ ↦ (f true + f false) / 2 := by
  have hprob := isProbabilityMeasure_stormFairCoinMeasure
  rw [condExp_bot' (f := f)]
  ext _
  simp only [integral_stormFairCoinMeasure, measureReal_def, hprob.measure_univ,
    ENNReal.toReal_one, inv_one, one_smul]

/-- **Positive one-step STORM recursion witness:** on the fair-coin probability space `Bool` with
`m = ⊥` and `β = 1 / 2`, nontrivial Rademacher increments `δ₁` and `δ₂` satisfy every hypothesis
of `ProbabilityTheory.condExp_storm_error_sq_le` with strict contraction `5 < 6`. -/
theorem exists_nontrivial_storm_recursion_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (m : MeasurableSpace Bool),
      m ≤ (inferInstance : MeasurableSpace Bool) ∧
      ∃ (β : ℝ) (e_t δ₁ δ₂ e_next : Bool → ℝ),
        0 ≤ β ∧ β ≤ 1 ∧
        StronglyMeasurable[m] e_t ∧ MemLp e_t 2 P ∧ MemLp δ₁ 2 P ∧ MemLp δ₂ 2 P ∧
        P[δ₁ | m] =ᵐ[P] 0 ∧ P[δ₂ | m] =ᵐ[P] 0 ∧
        (e_next =ᵐ[P] fun b ↦ (1 - β) • e_t b + δ₁ b + β • δ₂ b) ∧
        ∫ b, ‖δ₁ b‖ ^ 2 ∂P = 1 ∧ ∫ b, ‖δ₂ b‖ ^ 2 ∂P = 4 ∧
        (P[fun b ↦ ‖e_next b‖ ^ 2 | m] ≤ᵐ[P]
          fun b ↦ (1 - β) * ‖e_t b‖ ^ 2 +
            2 * P[fun b ↦ ‖δ₁ b‖ ^ 2 | m] b + 2 * β ^ 2 * P[fun b ↦ ‖δ₂ b‖ ^ 2 | m] b) ∧
        ∫ b, ‖e_next b‖ ^ 2 ∂P <
          ∫ b, ((1 - β) * ‖e_t b‖ ^ 2 +
            2 * P[fun b ↦ ‖δ₁ b‖ ^ 2 | m] b + 2 * β ^ 2 * P[fun b ↦ ‖δ₂ b‖ ^ 2 | m] b) ∂P := by
  have hprob := isProbabilityMeasure_stormFairCoinMeasure
  let e_t : Bool → ℝ := fun _ ↦ 2
  let δ₁ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let δ₂ : Bool → ℝ := fun b ↦ if b then 2 else -2
  let e_next : Bool → ℝ := fun b ↦ (1 - (1 / 2 : ℝ)) • e_t b + δ₁ b + (1 / 2 : ℝ) • δ₂ b
  have he_t_L2 : MemLp e_t 2 stormFairCoinMeasure := memLp_const (2 : ℝ)
  have hδ₁_L2 : MemLp δ₁ 2 stormFairCoinMeasure :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun b ↦ by cases b <;> norm_num [δ₁])
  have hδ₂_L2 : MemLp δ₂ 2 stormFairCoinMeasure :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 2
      (Eventually.of_forall fun b ↦ by cases b <;> norm_num [δ₂])
  have hδ₁_zero : stormFairCoinMeasure[δ₁ | ⊥] =ᵐ[stormFairCoinMeasure] 0 := by
    rw [condExp_bot_stormFairCoin]
    exact Eventually.of_forall fun _ ↦ by norm_num [δ₁]
  have hδ₂_zero : stormFairCoinMeasure[δ₂ | ⊥] =ᵐ[stormFairCoinMeasure] 0 := by
    rw [condExp_bot_stormFairCoin]
    exact Eventually.of_forall fun _ ↦ by norm_num [δ₂]
  refine ⟨stormFairCoinMeasure, hprob, ⊥, bot_le, 1 / 2, e_t, δ₁, δ₂, e_next,
    by norm_num, by norm_num, stronglyMeasurable_const, he_t_L2, hδ₁_L2, hδ₂_L2,
    hδ₁_zero, hδ₂_zero, Eventually.of_forall (fun _ ↦ rfl), ?_, ?_, ?_, ?_⟩
  · simp only [δ₁, Real.norm_eq_abs, sq_abs, integral_stormFairCoinMeasure]
    norm_num
  · simp only [δ₂, Real.norm_eq_abs, sq_abs, integral_stormFairCoinMeasure]
    norm_num
  · exact condExp_storm_error_sq_le bot_le (by norm_num) (by norm_num) stronglyMeasurable_const
      he_t_L2 hδ₁_L2 hδ₂_L2 hδ₁_zero hδ₂_zero (Eventually.of_forall fun _ ↦ rfl)
  · simp only [e_next, e_t, δ₁, δ₂, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      condExp_bot_stormFairCoin, integral_stormFairCoinMeasure]
    norm_num

/-- **Strict Jensen gap witness:** on the fair-coin probability space `Bool` with `X b = 1` or
`9`, `∫ b, X b ^ (1 / 2 : ℝ) ∂P < (∫ b, X b ∂P) ^ (1 / 2 : ℝ)` (`2 < √5`). -/
theorem exists_strict_integral_rpow_lt_rpow_integral :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X : Bool → ℝ),
      0 ≤ᵐ[P] X ∧ Integrable X P ∧
      ∫ b, X b ^ (1 / 2 : ℝ) ∂P < (∫ b, X b ∂P) ^ (1 / 2 : ℝ) := by
  have hprob := isProbabilityMeasure_stormFairCoinMeasure
  let X : Bool → ℝ := fun b ↦ if b then 1 else 9
  refine ⟨stormFairCoinMeasure, hprob, X,
    Eventually.of_forall (fun b ↦ by cases b <;> norm_num [X]), .of_finite, ?_⟩
  have hlhs : ∫ b, X b ^ (1 / 2 : ℝ) ∂stormFairCoinMeasure = 2 := by
    rw [integral_stormFairCoinMeasure]
    simp only [X, ↓reduceIte, Bool.false_eq_true, ← Real.sqrt_eq_rpow, Real.sqrt_one]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hrhs : (∫ b, X b ∂stormFairCoinMeasure) ^ (1 / 2 : ℝ) = Real.sqrt 5 := by
    rw [integral_stormFairCoinMeasure, ← Real.sqrt_eq_rpow]
    norm_num [X]
  rw [hlhs, hrhs]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- **Exponent sharpness witness (`p > 1` fails):**
`ProbabilityTheory.integral_rpow_le_rpow_integral` cannot hold for exponents `p > 1` (witnessed
at `p = 2` on the fair-coin probability space `Bool` with `X b = 1` or `3`, where
`∫ X ^ 2 = 5 > 4 = (∫ X) ^ 2`). -/
theorem not_forall_integral_rpow_le_of_one_lt :
    ¬ (∀ (P : Measure Bool) [IsProbabilityMeasure P] (p : ℝ) (_ : 0 < p) (X : Bool → ℝ),
      0 ≤ᵐ[P] X → Integrable X P → ∫ b, X b ^ p ∂P ≤ (∫ b, X b ∂P) ^ p) := by
  intro h
  have hprob := isProbabilityMeasure_stormFairCoinMeasure
  let X : Bool → ℝ := fun b ↦ if b then 1 else 3
  have h2 := h stormFairCoinMeasure 2 (by norm_num) X
    (Eventually.of_forall fun b ↦ by cases b <;> norm_num [X]) .of_finite
  simp only [Real.rpow_two, integral_stormFairCoinMeasure, X] at h2
  norm_num at h2

/-- **Biased-noise sharpness witness:** dropping `P[δ₂ | m] =ᵐ[P] 0` invalidates
`ProbabilityTheory.condExp_storm_error_sq_le` (witnessed on `Bool` with `β = 1 / 4`, `e_t = 2`,
`δ₁ = 0`, and `δ₂ = 2`, where `LHS = 4 > 7 / 2 = RHS`). -/
theorem exists_biased_noise_violating_condExp_storm_error_sq_le :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (m : MeasurableSpace Bool),
      m ≤ (inferInstance : MeasurableSpace Bool) ∧
      ∃ (β : ℝ) (e_t δ₁ δ₂ e_next : Bool → ℝ),
        0 ≤ β ∧ β ≤ 1 ∧
        StronglyMeasurable[m] e_t ∧ MemLp e_t 2 P ∧ MemLp δ₁ 2 P ∧ MemLp δ₂ 2 P ∧
        P[δ₁ | m] =ᵐ[P] 0 ∧
        (e_next =ᵐ[P] fun b ↦ (1 - β) • e_t b + δ₁ b + β • δ₂ b) ∧
        ¬ (P[fun b ↦ ‖e_next b‖ ^ 2 | m] ≤ᵐ[P]
          fun b ↦ (1 - β) * ‖e_t b‖ ^ 2 +
            2 * P[fun b ↦ ‖δ₁ b‖ ^ 2 | m] b + 2 * β ^ 2 * P[fun b ↦ ‖δ₂ b‖ ^ 2 | m] b) := by
  have hprob := isProbabilityMeasure_stormFairCoinMeasure
  let e_t : Bool → ℝ := fun _ ↦ 2
  let δ₁ : Bool → ℝ := fun _ ↦ 0
  let δ₂ : Bool → ℝ := fun _ ↦ 2
  let e_next : Bool → ℝ := fun b ↦ (1 - (1 / 4 : ℝ)) • e_t b + δ₁ b + (1 / 4 : ℝ) • δ₂ b
  refine ⟨stormFairCoinMeasure, hprob, ⊥, bot_le, 1 / 4, e_t, δ₁, δ₂, e_next,
    by norm_num, by norm_num, stronglyMeasurable_const, memLp_const (2 : ℝ), memLp_const (0 : ℝ),
    memLp_const (2 : ℝ), ?_, Eventually.of_forall (fun _ ↦ rfl), fun hle ↦ ?_⟩
  · change stormFairCoinMeasure[(0 : Bool → ℝ) | ⊥] =ᵐ[stormFairCoinMeasure] 0
    rw [condExp_zero]
  · rw [condExp_bot_stormFairCoin, condExp_bot_stormFairCoin, condExp_bot_stormFairCoin] at hle
    obtain ⟨b, hb⟩ := hle.exists
    simp only [e_next, e_t, δ₁, δ₂, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hb
    norm_num at hb

end Witnesses

end ProbabilityTheory
