module

public import PaperLib.Probability.Distributions.ConjugateDisintegration
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gamma.Poisson

/-!
# Lukacs' Gamma--Beta Product, Multiplicative--Additive Transitions, and Scaled Gamma--Poisson Bayes

Boundary-extended Gamma and Beta laws, Lukacs' Gamma--Beta product characterization, the
multiplicative--additive Gamma--Beta Markov transition kernel, and rate-scaled Gamma--Poisson
conjugate disintegration:

1. **Boundary-extended Gamma and Beta laws** (`ProbabilityTheory.gammaLaw`,
   `ProbabilityTheory.betaLaw`): extensions of `gammaMeasure a r` to $a = 0$ ($\delta_0$) and
   `betaMeasure a b` to $b = 0$ ($\delta_1$) and $a = 0, b \ne 0$ ($\delta_0$), with `_def`,
   `@[simp]`, probability, support, $L^2$, mean, second-moment, variance, convolution, and scaling
   APIs.
2. **Lukacs' Gamma--Beta product and multiplicative--additive state transition**:
   `map_mul_prod_gammaMeasure_betaMeasure`, `IndepFun.hasLaw_mul_gammaMeasure_betaMeasure`,
   `IndepFun.hasLaw_mul_gammaLaw_betaLaw`, `IndepFun.hasLaw_div_add_gammaLaw`, and the Markov
   transition kernel `ProbabilityTheory.gammaBetaTransitionKernel` with its Gamma pushforward and
   affine conditional expectation.
3. **Scaled Gamma--Poisson conjugacy and Negative Binomial predictive disintegration**:
   `ProbabilityTheory.scaledPoissonKernel` and `ProbabilityTheory.scaledGammaPoissonKernel`,
   Negative Binomial predictive mixture `bind_gammaMeasure_scaledPoissonKernel`, joint Bayes
   reversal `map_swap_compProd_gammaMeasure_scaledPoissonKernel`, and posterior conditional
   distribution theorems `hasCondDistrib_posterior_of_scaledPoisson`,
   `condDistrib_ae_eq_scaledGammaPoissonKernel`, and
   `condDistrib_apply_eq_scaledGammaPoissonKernel`.

## Main declarations

- `ProbabilityTheory.gammaLaw`, `ProbabilityTheory.gammaLaw_def`,
  `ProbabilityTheory.gammaLaw_zero_left`, `ProbabilityTheory.gammaLaw_of_pos`,
  `ProbabilityTheory.isProbabilityMeasure_gammaLaw`, `ProbabilityTheory.ae_nonneg_gammaLaw`,
  `ProbabilityTheory.integral_id_gammaLaw`, `ProbabilityTheory.integral_sq_gammaLaw`,
  `ProbabilityTheory.variance_id_gammaLaw`, `ProbabilityTheory.memLp_id_gammaLaw`,
  `ProbabilityTheory.gammaLaw_conv_gammaLaw`, `ProbabilityTheory.gammaLaw_map_const_mul`.
- `ProbabilityTheory.betaLaw`, `ProbabilityTheory.betaLaw_def`,
  `ProbabilityTheory.betaLaw_zero_right`, `ProbabilityTheory.betaLaw_zero_left`,
  `ProbabilityTheory.betaLaw_of_pos`, `ProbabilityTheory.isProbabilityMeasure_betaLaw`,
  `ProbabilityTheory.ae_mem_Icc_betaLaw`, `ProbabilityTheory.integral_id_betaLaw`,
  `ProbabilityTheory.variance_id_betaLaw`, `ProbabilityTheory.memLp_id_betaLaw`.
- `ProbabilityTheory.map_mul_prod_gammaMeasure_betaMeasure`,
  `ProbabilityTheory.IndepFun.hasLaw_mul_gammaMeasure_betaMeasure`,
  `ProbabilityTheory.IndepFun.hasLaw_mul_gammaLaw_betaLaw`,
  `ProbabilityTheory.map_mul_prod_gammaLaw_betaLaw`,
  `ProbabilityTheory.IndepFun.hasLaw_div_add_gammaLaw`,
  `ProbabilityTheory.gammaBetaTransitionKernel`, `ProbabilityTheory.gammaBetaTransitionKernel_def`,
  `ProbabilityTheory.gammaBetaTransitionKernel_apply`,
  `ProbabilityTheory.isMarkovKernel_gammaBetaTransitionKernel`,
  `ProbabilityTheory.bind_gammaLaw_gammaBetaTransitionKernel`,
  `ProbabilityTheory.integral_id_gammaBetaTransitionKernel`.
- `ProbabilityTheory.scaledPoissonKernel`, `ProbabilityTheory.scaledPoissonKernel_def`,
  `ProbabilityTheory.scaledPoissonKernel_apply`,
  `ProbabilityTheory.instIsMarkovKernelScaledPoissonKernel`,
  `ProbabilityTheory.scaledGammaPoissonKernel`, `ProbabilityTheory.scaledGammaPoissonKernel_def`,
  `ProbabilityTheory.scaledGammaPoissonKernel_apply`,
  `ProbabilityTheory.isMarkovKernel_scaledGammaPoissonKernel`,
  `ProbabilityTheory.bind_gammaMeasure_scaledPoissonKernel`,
  `ProbabilityTheory.map_swap_compProd_gammaMeasure_scaledPoissonKernel`,
  `ProbabilityTheory.hasCondDistrib_posterior_of_scaledPoisson`,
  `ProbabilityTheory.condDistrib_ae_eq_scaledGammaPoissonKernel`,
  `ProbabilityTheory.condDistrib_apply_eq_scaledGammaPoissonKernel`.

## References

* Jae Youn Ahn, Himchan Jeong, Yang Lu, Mario V. Wüthrich, *A Classification of
  Observation-Driven State-Space Count Models for Panel Data*, arXiv:2308.16058 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

private lemma sigmaFinite_betaMeasure (a b : ℝ) : SigmaFinite (betaMeasure a b) := by
  rw [betaMeasure]
  exact SigmaFinite.withDensity_of_ne_top' fun x ↦ by
    rw [betaPDF_eq]; exact ENNReal.ofReal_ne_top

private lemma eq_of_ae_eq_of_singleton_ne_zero {K α : Type*} [MeasurableSpace K]
    {μ : Measure K} {f g : K → α} (hae : f =ᵐ[μ] g) {k : K} (hk : μ {k} ≠ 0) : f k = g k := by
  by_contra hne
  exact hk (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae))

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  simp

private lemma indepFun_prodMk_of_indepFun_prodMk {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXYZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P) :
    IndepFun (fun ω ↦ (X ω, Y ω)) Z P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY) hZ]
  apply MeasurableEquiv.prodAssoc.measurableEmbedding.map_injective
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) ((hX.prodMk hY).prodMk hZ)]
  have h1 : P.map (fun ω ↦ (X ω, (Y ω, Z ω))) = (P.map X).prod ((P.map Y).prod (P.map Z)) := by
    rw [hXYZ.map_prod_eq_prod_map_map hX (hY.prodMk hZ), hYZ.map_prod_eq_prod_map_map hY hZ]
  have h2 : (P.map (fun ω ↦ (X ω, Y ω))).prod (P.map Z) =
      ((P.map X).prod (P.map Y)).prod (P.map Z) := by
    rw [(hXYZ.comp measurable_id measurable_fst).map_prod_eq_prod_map_map hX hY]
  rw [h2, Measure.prodAssoc_prod]
  exact h1

/-! ### Boundary-extended Gamma and Beta laws -/

section BoundaryLaws

/-- Boundary-extended Gamma distribution on $\mathbb{R}$ with shape $a$ and rate $r$:
returns $\delta_0$ when $a = 0$ and `gammaMeasure a r` otherwise. -/
noncomputable def gammaLaw (a r : ℝ) : Measure ℝ :=
  if a = 0 then Measure.dirac 0 else gammaMeasure a r

/-- Definitional measure equality for `ProbabilityTheory.gammaLaw`. -/
theorem gammaLaw_def (a r : ℝ) :
    gammaLaw a r = if a = 0 then Measure.dirac 0 else gammaMeasure a r := rfl

/-- At shape $a = 0$, `ProbabilityTheory.gammaLaw` is the Dirac mass at $0$. -/
@[simp, grind =]
theorem gammaLaw_zero_left (r : ℝ) : gammaLaw 0 r = Measure.dirac 0 := by simp [gammaLaw_def]

/-- At strictly positive shape $a > 0$, `ProbabilityTheory.gammaLaw` coincides with
`gammaMeasure a r`. -/
@[simp]
theorem gammaLaw_of_pos {a r : ℝ} (ha : 0 < a) : gammaLaw a r = gammaMeasure a r := by
  rw [gammaLaw_def, ite_eq_right ha.ne']

private lemma gammaLaw_of_ne_zero {a r : ℝ} (ha : a ≠ 0) : gammaLaw a r = gammaMeasure a r := by
  rw [gammaLaw_def, ite_eq_right ha]

/-- `gammaLaw a r` is $\sigma$-finite for all real parameters $a, r$. -/
instance instSigmaFiniteGammaLaw (a r : ℝ) : SigmaFinite (gammaLaw a r) := by
  by_cases ha : a = 0
  · subst ha; rw [gammaLaw_zero_left]; infer_instance
  · rw [gammaLaw_of_ne_zero ha]; infer_instance

/-- For $a \ge 0$ and $r > 0$, `gammaLaw a r` is a probability measure. -/
theorem isProbabilityMeasure_gammaLaw {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    IsProbabilityMeasure (gammaLaw a r) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [gammaLaw_zero_left]; infer_instance
  · rw [gammaLaw_of_pos ha]; exact isProbabilityMeasure_gammaMeasure ha hr

/-- `gammaLaw a r` is concentrated almost everywhere on $[0, \infty)$ for all
$a, r \in \mathbb{R}$. -/
theorem ae_nonneg_gammaLaw (a r : ℝ) : ∀ᵐ x ∂gammaLaw a r, 0 ≤ x := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [gammaLaw_of_ne_zero ha]
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x hx using hx.le

/-- For $a \ge 0$ and $r > 0$, the identity function belongs to $L^2(\mathrm{gammaLaw}\, a\, r)$. -/
theorem memLp_id_gammaLaw {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) : MemLp id 2 (gammaLaw a r) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [gammaLaw_zero_left]; exact memLp_dirac eNorm_lt_top
  · rw [gammaLaw_of_pos ha]; exact TauCeti.Probability.memLp_id_gammaMeasure ha hr

/-- For $a \ge 0$ and $r > 0$, the identity function is integrable under `gammaLaw a r`. -/
theorem integrable_id_gammaLaw {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    Integrable id (gammaLaw a r) := by
  let _ := isProbabilityMeasure_gammaLaw ha hr
  exact (memLp_id_gammaLaw ha hr).integrable one_le_two

/-- The mean of `gammaLaw a r` is $a / r$ for $a \ge 0$ and $r > 0$. -/
@[simp]
theorem integral_id_gammaLaw {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    ∫ x, x ∂gammaLaw a r = a / r := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  · rw [gammaLaw_of_pos ha]; exact TauCeti.Probability.integral_id_gammaMeasure ha hr

/-- The second raw moment of `gammaLaw a r` is $a(a + 1) / r^2$ for $a \ge 0$ and $r > 0$. -/
@[simp high]
theorem integral_sq_gammaLaw {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    ∫ x, x ^ 2 ∂gammaLaw a r = a * (a + 1) / r ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  · rw [gammaLaw_of_pos ha]; exact TauCeti.Probability.integral_sq_gammaMeasure ha hr

/-- The variance of `gammaLaw a r` is $a / r^2$ for $a \ge 0$ and $r > 0$. -/
@[simp]
theorem variance_id_gammaLaw {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    variance id (gammaLaw a r) = a / r ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  · rw [gammaLaw_of_pos ha]; exact TauCeti.Probability.variance_id_gammaMeasure ha hr

/-- Convolution of two `gammaLaw` distributions with a common positive rate $r > 0$ and
nonnegative shapes $a, b \ge 0$ adds the shapes. -/
@[simp]
theorem gammaLaw_conv_gammaLaw {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) :
    gammaLaw a r ∗ gammaLaw b r = gammaLaw (a + b) r := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [gammaLaw_zero_left, Measure.dirac_zero_conv, zero_add]
  rcases hb.eq_or_lt with rfl | hb
  · rw [gammaLaw_zero_left, Measure.conv_dirac_zero, add_zero]
  rw [gammaLaw_of_pos ha, gammaLaw_of_pos hb, gammaLaw_of_pos (add_pos ha hb)]
  exact TauCeti.Probability.gammaMeasure_conv_gammaMeasure ha hb hr

/-- Scaling `gammaLaw a r` on the left by $c > 0$ divides its rate by $c$. -/
@[simp]
theorem gammaLaw_map_const_mul {a r c : ℝ} (hc : 0 < c) :
    (gammaLaw a r).map (c * ·) = gammaLaw a (r / c) := by
  by_cases ha : a = 0
  · subst ha
    rw [gammaLaw_zero_left, gammaLaw_zero_left, Measure.map_dirac' (by fun_prop), mul_zero]
  · rw [gammaLaw_of_ne_zero ha, gammaLaw_of_ne_zero ha]
    exact TauCeti.Probability.gammaMeasure_map_const_mul hc

/-- Dividing `gammaLaw a r` by $c > 0$ multiplies its rate by $c$. -/
theorem gammaLaw_map_div_const {a r c : ℝ} (hc : 0 < c) :
    (gammaLaw a r).map (· / c) = gammaLaw a (c * r) := by
  have hdiv : (fun x : ℝ ↦ x / c) = (fun x : ℝ ↦ c⁻¹ * x) := by ext x; rw [div_eq_inv_mul]
  rw [hdiv, gammaLaw_map_const_mul (inv_pos.mpr hc), div_inv_eq_mul, mul_comm]

/-- Boundary-extended Beta distribution on $\mathbb{R}$ with shapes $a, b$:
returns $\delta_1$ when $b = 0$, $\delta_0$ when $a = 0$ and $b \ne 0$, and `betaMeasure a b`
otherwise. -/
noncomputable def betaLaw (a b : ℝ) : Measure ℝ :=
  if b = 0 then Measure.dirac 1 else if a = 0 then Measure.dirac 0 else betaMeasure a b

/-- Definitional measure equality for `ProbabilityTheory.betaLaw`. -/
theorem betaLaw_def (a b : ℝ) :
    betaLaw a b =
      if b = 0 then Measure.dirac 1 else if a = 0 then Measure.dirac 0 else betaMeasure a b := rfl

/-- At second shape $b = 0$, `ProbabilityTheory.betaLaw` is the Dirac mass at $1$. -/
@[simp, grind =]
theorem betaLaw_zero_right (a : ℝ) : betaLaw a 0 = Measure.dirac 1 := by simp [betaLaw_def]

/-- At first shape $a = 0$ and nonzero second shape $b \ne 0$, `ProbabilityTheory.betaLaw` is the
Dirac mass at $0$. -/
@[simp]
theorem betaLaw_zero_left {b : ℝ} (hb : b ≠ 0) : betaLaw 0 b = Measure.dirac 0 := by
  rw [betaLaw_def, ite_eq_right hb, ite_eq_left rfl]

/-- At strictly positive shapes $a > 0$ and $b > 0$, `ProbabilityTheory.betaLaw` coincides with
`betaMeasure a b`. -/
@[simp]
theorem betaLaw_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : betaLaw a b = betaMeasure a b := by
  rw [betaLaw_def, ite_eq_right hb.ne', ite_eq_right ha.ne']

/-- `betaLaw a b` is $\sigma$-finite for all real parameters $a, b$. -/
instance instSigmaFiniteBetaLaw (a b : ℝ) : SigmaFinite (betaLaw a b) := by
  by_cases hb : b = 0
  · subst hb; rw [betaLaw_zero_right]; infer_instance
  · by_cases ha : a = 0
    · subst ha; rw [betaLaw_zero_left hb]; infer_instance
    · rw [betaLaw_def, ite_eq_right hb, ite_eq_right ha]; exact sigmaFinite_betaMeasure a b

/-- For $a \ge 0$, $b \ge 0$, and $a + b > 0$, `betaLaw a b` is a probability measure. -/
theorem isProbabilityMeasure_betaLaw {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    IsProbabilityMeasure (betaLaw a b) := by
  rcases hb.eq_or_lt with rfl | hb
  · rw [betaLaw_zero_right]; infer_instance
  rcases ha.eq_or_lt with rfl | ha
  · rw [betaLaw_zero_left hb.ne']; infer_instance
  rw [betaLaw_of_pos ha hb]; exact isProbabilityMeasureBeta ha hb

/-- `betaLaw a b` is concentrated almost everywhere on $[0, 1]$ for all $a, b \in \mathbb{R}$. -/
theorem ae_mem_Icc_betaLaw (a b : ℝ) : ∀ᵐ x ∂betaLaw a b, x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hb : b = 0
  · subst hb; simp
  · by_cases ha : a = 0
    · subst ha; simp [hb]
    · rw [betaLaw_def, ite_eq_right hb, ite_eq_right ha]
      exact TauCeti.Probability.ae_mem_Icc_betaMeasure a b

/-- For $a \ge 0$, $b \ge 0$, and $a + b > 0$, the identity function belongs to
$L^2(\mathrm{betaLaw}\, a\, b)$. -/
theorem memLp_id_betaLaw {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    MemLp id 2 (betaLaw a b) := by
  let _ := isProbabilityMeasure_betaLaw ha hb hab
  exact memLp_of_bounded (ae_mem_Icc_betaLaw a b) measurable_id.aestronglyMeasurable 2

/-- For $a \ge 0$, $b \ge 0$, and $a + b > 0$, the identity function is integrable under
`betaLaw a b`. -/
theorem integrable_id_betaLaw {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    Integrable id (betaLaw a b) := by
  let _ := isProbabilityMeasure_betaLaw ha hb hab
  exact (memLp_id_betaLaw ha hb hab).integrable one_le_two

/-- The mean of `betaLaw a b` is $a / (a + b)$ for $a \ge 0$, $b \ge 0$, and $a + b > 0$. -/
@[simp]
theorem integral_id_betaLaw {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    ∫ x, x ∂betaLaw a b = a / (a + b) := by
  rcases hb.eq_or_lt with rfl | hb
  · have ha_ne : a ≠ 0 := by linarith
    simp [div_self ha_ne]
  rcases ha.eq_or_lt with rfl | ha
  · simp [hb.ne']
  rw [betaLaw_of_pos ha hb]; exact TauCeti.Probability.integral_id_betaMeasure ha hb

/-- The variance of `betaLaw a b` is $ab / ((a + b)^2 (a + b + 1))$ for $a \ge 0$, $b \ge 0$,
and $a + b > 0$. -/
@[simp]
theorem variance_id_betaLaw {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    variance id (betaLaw a b) = a * b / ((a + b) ^ 2 * (a + b + 1)) := by
  rcases hb.eq_or_lt with rfl | hb
  · simp
  rcases ha.eq_or_lt with rfl | ha
  · simp [hb.ne']
  rw [betaLaw_of_pos ha hb]; exact TauCeti.Probability.variance_id_betaMeasure ha hb

end BoundaryLaws

/-! ### Lukacs' Gamma--Beta product and multiplicative--additive state transition -/

section LukacsProductAndTransition

/-- **Lukacs' Gamma--Beta product identity**: for $a > 0$, $r > 0$, and $q \in (0, 1)$, the
product of independent $\mathrm{Gamma}(a, r)$ and $\mathrm{Beta}(qa, (1 - q)a)$ variables has
law $\mathrm{Gamma}(qa, r)$. -/
theorem map_mul_prod_gammaMeasure_betaMeasure {a r q : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hq0 : 0 < q) (hq1 : q < 1) :
    ((gammaMeasure a r).prod (betaMeasure (q * a) ((1 - q) * a))).map (fun z ↦ z.1 * z.2) =
      gammaMeasure (q * a) r := by
  have hqa : 0 < q * a := mul_pos hq0 ha
  have h1qa : 0 < (1 - q) * a := mul_pos (sub_pos.mpr hq1) ha
  let _ := isProbabilityMeasure_gammaMeasure hqa hr
  let _ := isProbabilityMeasure_gammaMeasure h1qa hr
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  let _ := isProbabilityMeasureBeta hqa h1qa
  let μ := (gammaMeasure (q * a) r).prod (gammaMeasure ((1 - q) * a) r)
  have hsum : q * a + (1 - q) * a = a := by ring
  have hdivadd : μ.map (fun z : ℝ × ℝ ↦ (z.1 / (z.1 + z.2), z.1 + z.2)) =
      (betaMeasure (q * a) ((1 - q) * a)).prod (gammaMeasure a r) := by
    simpa only [hsum] using TauCeti.Probability.map_div_add_prod_gammaMeasure hqa h1qa hr
  have hswap : μ.map (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1 / (z.1 + z.2))) =
      (gammaMeasure a r).prod (betaMeasure (q * a) ((1 - q) * a)) := by
    have hs := congrArg (Measure.map Prod.swap) hdivadd
    rwa [Measure.map_map measurable_swap (by fun_prop), Measure.prod_swap] at hs
  rw [← hswap, Measure.map_map (by fun_prop) (by fun_prop)]
  calc
    μ.map ((fun z : ℝ × ℝ ↦ z.1 * z.2) ∘ fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1 / (z.1 + z.2)))
        = μ.map Prod.fst := by
      refine Measure.map_congr ?_
      filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
        (a := q * a) (r := r) (b := (1 - q) * a) (s := r)] with z hz
      exact mul_div_cancel₀ z.1 (add_pos hz.1 hz.2).ne'
    _ = gammaMeasure (q * a) r := by simp [μ]

/-- Random-variable form of Lukacs' Gamma--Beta product identity for `gammaMeasure` and
`betaMeasure`. -/
theorem IndepFun.hasLaw_mul_gammaMeasure_betaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Θ B : Ω → ℝ} {a r q : ℝ}
    (hIndep : IndepFun Θ B P) (hΘ : HasLaw Θ (gammaMeasure a r) P)
    (hB : HasLaw B (betaMeasure (q * a) ((1 - q) * a)) P)
    (ha : 0 < a) (hr : 0 < r) (hq0 : 0 < q) (hq1 : q < 1) :
    HasLaw (fun ω ↦ Θ ω * B ω) (gammaMeasure (q * a) r) P := by
  let _ := sigmaFinite_betaMeasure (q * a) ((1 - q) * a)
  have hmul := hIndep.hasLaw_fun_mul hΘ hB
  rwa [Measure.mconv, map_mul_prod_gammaMeasure_betaMeasure ha hr hq0 hq1] at hmul

/-- Boundary-extended Lukacs Gamma--Beta product identity for `gammaLaw` and `betaLaw` across
$a \ge 0$, $r > 0$, and $q \in [0, 1]$. -/
theorem IndepFun.hasLaw_mul_gammaLaw_betaLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Θ B : Ω → ℝ} {a r q : ℝ}
    (hIndep : IndepFun Θ B P) (hΘ : HasLaw Θ (gammaLaw a r) P)
    (hB : HasLaw B (betaLaw (q * a) ((1 - q) * a)) P)
    (ha : 0 ≤ a) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    HasLaw (fun ω ↦ Θ ω * B ω) (gammaLaw (q * a) r) P := by
  let _ := isProbabilityMeasure_gammaLaw ha hr
  let _ : IsProbabilityMeasure P := hΘ.isProbabilityMeasure
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hΘ0 : Θ =ᵐ[P] fun _ ↦ 0 := (gammaLaw_zero_left r ▸ hΘ).ae_eq_of_dirac
    rw [mul_zero, gammaLaw_zero_left]
    exact hasLaw_dirac_of_ae_eq (by filter_upwards [hΘ0] with ω hω; simp [hω])
  rcases hq0.eq_or_lt with rfl | hq0_pos
  · have hB0 : B =ᵐ[P] fun _ ↦ 0 := by
      rw [zero_mul, sub_zero, one_mul, betaLaw_zero_left ha_pos.ne'] at hB
      exact hB.ae_eq_of_dirac
    rw [zero_mul, gammaLaw_zero_left]
    exact hasLaw_dirac_of_ae_eq (by filter_upwards [hB0] with ω hω; simp [hω])
  rcases hq1.eq_or_lt with rfl | hq1_lt
  · have hB1 : B =ᵐ[P] fun _ ↦ 1 := by
      rw [one_mul, sub_self, zero_mul, betaLaw_zero_right] at hB
      exact hB.ae_eq_of_dirac
    rw [one_mul]
    exact hΘ.congr (by filter_upwards [hB1] with ω hω; simp [hω])
  rw [gammaLaw_of_pos ha_pos] at hΘ
  rw [betaLaw_of_pos (mul_pos hq0_pos ha_pos) (mul_pos (sub_pos.mpr hq1_lt) ha_pos)] at hB
  rw [gammaLaw_of_pos (mul_pos hq0_pos ha_pos)]
  exact hIndep.hasLaw_mul_gammaMeasure_betaMeasure hΘ hB ha_pos hr hq0_pos hq1_lt

private lemma isProbabilityMeasure_betaLaw_thinning {qStar a : ℝ}
    (ha : 0 ≤ a) (hq0 : 0 ≤ qStar) (hq1 : qStar ≤ 1) :
    IsProbabilityMeasure (betaLaw (qStar * a) ((1 - qStar) * a)) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [mul_zero, mul_zero, betaLaw_zero_right]; infer_instance
  · exact isProbabilityMeasure_betaLaw (mul_nonneg hq0 ha_pos.le)
      (mul_nonneg (sub_nonneg.mpr hq1) ha_pos.le) (by ring_nf; exact ha_pos)

/-- Measure-pushforward form of the boundary-extended Lukacs Gamma--Beta product identity. -/
theorem map_mul_prod_gammaLaw_betaLaw {a r q : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((gammaLaw a r).prod (betaLaw (q * a) ((1 - q) * a))).map (fun z ↦ z.1 * z.2) =
      gammaLaw (q * a) r := by
  let _ := isProbabilityMeasure_gammaLaw ha hr
  let _ := isProbabilityMeasure_betaLaw_thinning ha hq0 hq1
  exact ((indepFun_fst_snd_prod _ _).hasLaw_mul_gammaLaw_betaLaw
    measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw ha hr hq0 hq1).map_eq

/-- **Multiplicative--additive Gamma--Beta transition law**: for mutually independent
$\Theta \sim \mathrm{gammaLaw}\, a\, r$,
$B \sim \mathrm{betaLaw}\, (q^\ast a)\, ((1 - q^\ast) a)$, and
$\eta \sim \mathrm{gammaLaw}\, ((q^{\ast\ast} - q^\ast) r)\, (q^{\ast\ast} r)$ with
$a \ge 0$, $r > 0$, $0 \le q^\ast \le q^{\ast\ast} \le 1$, and $q^{\ast\ast} > 0$, the variable
$\Theta B / q^{\ast\ast} + \eta$ has law
$\mathrm{gammaLaw}\, (q^\ast a + (q^{\ast\ast} - q^\ast) r)\, (q^{\ast\ast} r)$. -/
theorem IndepFun.hasLaw_div_add_gammaLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Θ B η : Ω → ℝ}
    {a r qStar qStarStar : ℝ}
    (hIndep1 : IndepFun Θ (fun ω ↦ (B ω, η ω)) P) (hIndep2 : IndepFun B η P)
    (hΘ : HasLaw Θ (gammaLaw a r) P)
    (hB : HasLaw B (betaLaw (qStar * a) ((1 - qStar) * a)) P)
    (hη : HasLaw η (gammaLaw ((qStarStar - qStar) * r) (qStarStar * r)) P)
    (ha : 0 ≤ a) (hr : 0 < r) (hq1 : 0 ≤ qStar) (hq12 : qStar ≤ qStarStar)
    (hq2 : qStarStar ≤ 1) (hq2_pos : 0 < qStarStar) :
    HasLaw (fun ω ↦ Θ ω * B ω / qStarStar + η ω)
      (gammaLaw (qStar * a + (qStarStar - qStar) * r) (qStarStar * r)) P := by
  let _ := isProbabilityMeasure_gammaLaw ha hr
  let _ : IsProbabilityMeasure P := hΘ.isProbabilityMeasure
  have hMul : HasLaw (fun ω ↦ Θ ω * B ω) (gammaLaw (qStar * a) r) P :=
    (hIndep1.comp measurable_id measurable_fst).hasLaw_mul_gammaLaw_betaLaw
      hΘ hB ha hr hq1 (hq12.trans hq2)
  have hDivLaw : HasLaw (fun x : ℝ ↦ x / qStarStar)
      (gammaLaw (qStar * a) (qStarStar * r)) (gammaLaw (qStar * a) r) :=
    ⟨by fun_prop, gammaLaw_map_div_const hq2_pos⟩
  have hDiv : HasLaw (fun ω ↦ Θ ω * B ω / qStarStar) (gammaLaw (qStar * a) (qStarStar * r)) P := by
    simpa only [Function.comp_def] using hDivLaw.fun_comp hMul
  have hPairIndep := indepFun_prodMk_of_indepFun_prodMk
    hΘ.aemeasurable hB.aemeasurable hη.aemeasurable hIndep1 hIndep2
  have hDivIndep : IndepFun (fun ω ↦ Θ ω * B ω / qStarStar) η P := by
    simpa only [Function.comp_def, id_eq] using
      hPairIndep.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2 / qStarStar)
        measurable_id
  have hSum := hDivIndep.hasLaw_fun_add hDiv hη
  rwa [gammaLaw_conv_gammaLaw (mul_nonneg hq1 ha) (mul_nonneg (sub_nonneg.mpr hq12) hr.le)
    (mul_pos hq2_pos hr)] at hSum

/-- Multiplicative--additive Gamma--Beta Markov transition kernel $\kappa_{\mathrm{GB}}(q^\ast,
q^{\ast\ast}, a, r) \colon \mathbb{R} \leadsto \mathbb{R}$ mapping $\theta$ to the law of
$\theta B / q^{\ast\ast} + \eta$ where $B \sim \mathrm{betaLaw}(q^\ast a, (1 - q^\ast) a)$ and
$\eta \sim \mathrm{gammaLaw}((q^{\ast\ast} - q^\ast) r, q^{\ast\ast} r)$ are independent. -/
noncomputable def gammaBetaTransitionKernel (qStar qStarStar a r : ℝ) : Kernel ℝ ℝ where
  toFun θ :=
    ((betaLaw (qStar * a) ((1 - qStar) * a)).prod
      (gammaLaw ((qStarStar - qStar) * r) (qStarStar * r))).map
      (fun p ↦ θ * p.1 / qStarStar + p.2)
  measurable' := by
    let μ := (betaLaw (qStar * a) ((1 - qStar) * a)).prod
      (gammaLaw ((qStarStar - qStar) * r) (qStarStar * r))
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun θ : ℝ ↦ μ.map (fun p : ℝ × ℝ ↦ θ * p.1 / qStarStar + p.2) s) =
        fun θ : ℝ ↦ ∫⁻ p : ℝ × ℝ, s.indicator 1 (θ * p.1 / qStarStar + p.2) ∂μ := by
      ext θ
      have hg : Measurable (fun p : ℝ × ℝ ↦ θ * p.1 / qStarStar + p.2) := by fun_prop
      rw [Measure.map_apply hg hs, ← lintegral_indicator_one (hg hs)]; rfl
    rw [hfun]
    exact ((measurable_const.indicator hs).comp
      (by fun_prop : Measurable fun q : ℝ × (ℝ × ℝ) ↦
        q.1 * q.2.1 / qStarStar + q.2.2)).lintegral_prod_right'

/-- Definitional kernel equality for `ProbabilityTheory.gammaBetaTransitionKernel`. -/
theorem gammaBetaTransitionKernel_def (qStar qStarStar a r : ℝ) :
    gammaBetaTransitionKernel qStar qStarStar a r =
      ⟨fun θ ↦ ((betaLaw (qStar * a) ((1 - qStar) * a)).prod
        (gammaLaw ((qStarStar - qStar) * r) (qStarStar * r))).map
        (fun p : ℝ × ℝ ↦ θ * p.1 / qStarStar + p.2),
        (gammaBetaTransitionKernel qStar qStarStar a r).measurable'⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gammaBetaTransitionKernel` at $\theta \in
\mathbb{R}$. -/
@[simp, grind =]
theorem gammaBetaTransitionKernel_apply (qStar qStarStar a r θ : ℝ) :
    gammaBetaTransitionKernel qStar qStarStar a r θ =
      ((betaLaw (qStar * a) ((1 - qStar) * a)).prod
        (gammaLaw ((qStarStar - qStar) * r) (qStarStar * r))).map
        (fun p ↦ θ * p.1 / qStarStar + p.2) := rfl

/-- For $a \ge 0$, $r > 0$, $0 \le q^\ast \le q^{\ast\ast} \le 1$, and $q^{\ast\ast} > 0$,
`gammaBetaTransitionKernel qStar qStarStar a r` is a Markov kernel. -/
theorem isMarkovKernel_gammaBetaTransitionKernel {qStar qStarStar a r : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hq1 : 0 ≤ qStar) (hq12 : qStar ≤ qStarStar)
    (hq2 : qStarStar ≤ 1) (hq2_pos : 0 < qStarStar) :
    IsMarkovKernel (gammaBetaTransitionKernel qStar qStarStar a r) where
  isProbabilityMeasure θ := by
    rw [gammaBetaTransitionKernel_apply]
    let _ := isProbabilityMeasure_betaLaw_thinning ha hq1 (hq12.trans hq2)
    let _ := isProbabilityMeasure_gammaLaw (mul_nonneg (sub_nonneg.mpr hq12) hr.le)
      (mul_pos hq2_pos hr)
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Pushing `gammaLaw a r` forward through `gammaBetaTransitionKernel qStar qStarStar a r` yields
`gammaLaw (qStar * a + (qStarStar - qStar) * r) (qStarStar * r)`. -/
theorem bind_gammaLaw_gammaBetaTransitionKernel {qStar qStarStar a r : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hq1 : 0 ≤ qStar) (hq12 : qStar ≤ qStarStar)
    (hq2 : qStarStar ≤ 1) (hq2_pos : 0 < qStarStar) :
    (gammaLaw a r).bind (gammaBetaTransitionKernel qStar qStarStar a r) =
      gammaLaw (qStar * a + (qStarStar - qStar) * r) (qStarStar * r) := by
  let μ := gammaLaw a r
  let ν₁ := betaLaw (qStar * a) ((1 - qStar) * a)
  let ν₂ := gammaLaw ((qStarStar - qStar) * r) (qStarStar * r)
  let _ := isProbabilityMeasure_gammaLaw ha hr
  let _ := isProbabilityMeasure_betaLaw_thinning ha hq1 (hq12.trans hq2)
  let _ := isProbabilityMeasure_gammaLaw (mul_nonneg (sub_nonneg.mpr hq12) hr.le)
    (mul_pos hq2_pos hr)
  let P := μ.prod (ν₁.prod ν₂)
  have hB : HasLaw (fun ω : ℝ × (ℝ × ℝ) ↦ ω.2.1) ν₁ P :=
    (measurePreserving_fst.comp measurePreserving_snd).hasLaw
  have hη : HasLaw (fun ω : ℝ × (ℝ × ℝ) ↦ ω.2.2) ν₂ P :=
    (measurePreserving_snd.comp measurePreserving_snd).hasLaw
  have hIndep2 : IndepFun (fun ω : ℝ × (ℝ × ℝ) ↦ ω.2.1) (fun ω ↦ ω.2.2) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), hB.map_eq, hη.map_eq]
    simp [P]
  have hLaw := (indepFun_fst_snd_prod μ (ν₁.prod ν₂)).hasLaw_div_add_gammaLaw
    hIndep2 measurePreserving_fst.hasLaw hB hη ha hr hq1 hq12 hq2 hq2_pos
  rw [← hLaw.map_eq]
  ext s hs
  let f : ℝ × (ℝ × ℝ) → ℝ := fun ω ↦ ω.1 * ω.2.1 / qStarStar + ω.2.2
  have hf : Measurable f := by fun_prop
  have hind : (f ⁻¹' s).indicator (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) =
      fun ω ↦ s.indicator (1 : ℝ → ℝ≥0∞) (f ω) := rfl
  rw [Measure.bind_apply hs (gammaBetaTransitionKernel qStar qStarStar a r).aemeasurable,
    Measure.map_apply hf hs, ← lintegral_indicator_one (hf hs), hind]
  dsimp only [P]
  rw [lintegral_prod (fun ω : ℝ × (ℝ × ℝ) ↦ s.indicator (1 : ℝ → ℝ≥0∞) (f ω))
    ((measurable_const.indicator hs).comp hf).aemeasurable]
  refine lintegral_congr fun θ ↦ ?_
  have hg : Measurable (fun p : ℝ × ℝ ↦ θ * p.1 / qStarStar + p.2) := by fun_prop
  rw [gammaBetaTransitionKernel_apply, Measure.map_apply hg hs, ← lintegral_indicator_one (hg hs)]
  rfl

/-- Conditional expectation under `gammaBetaTransitionKernel qStar qStarStar a r θ` for $a > 0$,
$r > 0$, $0 \le q^\ast \le q^{\ast\ast} \le 1$, and $q^{\ast\ast} > 0$:
$\int x\, d\kappa_{\mathrm{GB}}(\theta)(x) = (q^\ast / q^{\ast\ast}) \theta + (1 - q^\ast /
q^{\ast\ast})$. -/
theorem integral_id_gammaBetaTransitionKernel {qStar qStarStar a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hq1 : 0 ≤ qStar) (hq12 : qStar ≤ qStarStar)
    (hq2 : qStarStar ≤ 1) (hq2_pos : 0 < qStarStar) (θ : ℝ) :
    ∫ x, x ∂gammaBetaTransitionKernel qStar qStarStar a r θ =
      qStar / qStarStar * θ + (1 - qStar / qStarStar) := by
  let ν₁ := betaLaw (qStar * a) ((1 - qStar) * a)
  let ν₂ := gammaLaw ((qStarStar - qStar) * r) (qStarStar * r)
  have hab : 0 < qStar * a + (1 - qStar) * a := by ring_nf; exact ha
  let _ := isProbabilityMeasure_betaLaw (mul_nonneg hq1 ha.le)
    (mul_nonneg (sub_nonneg.mpr (hq12.trans hq2)) ha.le) hab
  let _ := isProbabilityMeasure_gammaLaw (mul_nonneg (sub_nonneg.mpr hq12) hr.le)
    (mul_pos hq2_pos hr)
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (ν₁.prod ν₂) :=
    (integrable_id_betaLaw (mul_nonneg hq1 ha.le)
      (mul_nonneg (sub_nonneg.mpr (hq12.trans hq2)) ha.le) hab).comp_fst (ν := ν₂)
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (ν₁.prod ν₂) :=
    (integrable_id_gammaLaw (mul_nonneg (sub_nonneg.mpr hq12) hr.le)
      (mul_pos hq2_pos hr)).comp_snd (μ := ν₁)
  have hfst : ∫ p : ℝ × ℝ, p.1 ∂(ν₁.prod ν₂) = ∫ x, x ∂ν₁ := by
    rw [← integral_map measurable_fst.aemeasurable measurable_id'.aestronglyMeasurable]; simp
  have hsnd : ∫ p : ℝ × ℝ, p.2 ∂(ν₁.prod ν₂) = ∫ x, x ∂ν₂ := by
    rw [← integral_map measurable_snd.aemeasurable measurable_id'.aestronglyMeasurable]; simp
  rw [gammaBetaTransitionKernel_apply,
    integral_map (by fun_prop) measurable_id'.aestronglyMeasurable,
    integral_add ((hint1.const_mul θ).div_const qStarStar) hint2,
    integral_div, integral_const_mul, hfst, hsnd,
    integral_id_betaLaw (mul_nonneg hq1 ha.le)
      (mul_nonneg (sub_nonneg.mpr (hq12.trans hq2)) ha.le) hab,
    integral_id_gammaLaw (mul_nonneg (sub_nonneg.mpr hq12) hr.le) (mul_pos hq2_pos hr)]
  have hsum : qStar * a + (1 - qStar) * a = a := by ring
  rw [hsum]
  field_simp [ha.ne', hr.ne', hq2_pos.ne']

end LukacsProductAndTransition

/-! ### Scaled Gamma--Poisson conjugacy and Negative Binomial predictive disintegration -/

section ScaledGammaPoisson

/-- Rate-scaled clamped Poisson likelihood kernel $\kappa_{\mathrm{Pois}, \lambda} \colon
\mathbb{R} \leadsto \mathbb{N}$ mapping $\theta$ to $\mathrm{Pois}(\max(\lambda \theta, 0))$. -/
noncomputable def scaledPoissonKernel (lam : ℝ) : Kernel ℝ ℕ :=
  clampedPoissonKernel.comap (fun θ ↦ lam * θ) (measurable_const_mul lam)

/-- Definitional kernel equality for `ProbabilityTheory.scaledPoissonKernel`. -/
theorem scaledPoissonKernel_def (lam : ℝ) :
    scaledPoissonKernel lam =
      clampedPoissonKernel.comap (fun θ ↦ lam * θ) (measurable_const_mul lam) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.scaledPoissonKernel` at $\theta \in \mathbb{R}$. -/
@[simp, grind =]
theorem scaledPoissonKernel_apply (lam θ : ℝ) :
    scaledPoissonKernel lam θ = clampedPoissonKernel (lam * θ) := rfl

/-- `scaledPoissonKernel lam` is a Markov kernel for every $\lambda \in \mathbb{R}$. -/
instance instIsMarkovKernelScaledPoissonKernel (lam : ℝ) :
    IsMarkovKernel (scaledPoissonKernel lam) where
  isProbabilityMeasure θ := by rw [scaledPoissonKernel_apply]; infer_instance

/-- Rate-scaled Gamma--Poisson conjugate posterior kernel
$\kappa^\ast_{\mathrm{GP}, a, r, \lambda} \colon \mathbb{N} \leadsto \mathbb{R}$ mapping
$k \in \mathbb{N}$ to $\mathrm{Gamma}(a + k, r + \lambda)$. -/
noncomputable def scaledGammaPoissonKernel (a r lam : ℝ) : Kernel ℕ ℝ where
  toFun k := gammaMeasure (a + k) (r + lam)
  measurable' := Measurable.of_discrete

/-- Definitional kernel equality for `ProbabilityTheory.scaledGammaPoissonKernel`. -/
theorem scaledGammaPoissonKernel_def (a r lam : ℝ) :
    scaledGammaPoissonKernel a r lam =
      ⟨fun k ↦ gammaMeasure (a + k) (r + lam), Measurable.of_discrete⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.scaledGammaPoissonKernel` at count $k \in
\mathbb{N}$. -/
@[simp, grind =]
theorem scaledGammaPoissonKernel_apply (a r lam : ℝ) (k : ℕ) :
    scaledGammaPoissonKernel a r lam k = gammaMeasure (a + k) (r + lam) := rfl

/-- For shape $a > 0$, rate $r > 0$, and scale $\lambda > 0$,
`scaledGammaPoissonKernel a r lam` is a Markov kernel. -/
theorem isMarkovKernel_scaledGammaPoissonKernel {a r lam : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hlam : 0 < lam) :
    IsMarkovKernel (scaledGammaPoissonKernel a r lam) where
  isProbabilityMeasure k := by
    rw [scaledGammaPoissonKernel_apply]
    exact isProbabilityMeasure_gammaMeasure
      (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)) (add_pos hr hlam)

/-- Mixing `scaledPoissonKernel lam` against `gammaMeasure a r` ($a, r, \lambda > 0$) yields
$\mathrm{NB}(a, r / (r + \lambda))$. -/
theorem bind_gammaMeasure_scaledPoissonKernel {a r lam : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hlam : 0 < lam) :
    (gammaMeasure a r).bind (scaledPoissonKernel lam) =
      TauCeti.Probability.negativeBinomialMeasure a (r / (r + lam)) := by
  have hcongr : ∀ θ : ℝ, scaledPoissonKernel lam θ =
      poissonMeasure (lam.toNNReal * θ.toNNReal) := fun θ ↦ by
    rw [scaledPoissonKernel_apply, clampedPoissonKernel_apply, Real.toNNReal_mul hlam.le]
  rw [Measure.bind_congr_right (Eventually.of_forall hcongr),
    TauCeti.Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal ha hr lam.toNNReal,
    Real.coe_toNNReal lam hlam.le]

/-- Second marginal of $\mathrm{Gamma}(a, r) \otimes \kappa_{\mathrm{Pois}, \lambda}$
($a, r, \lambda > 0$). -/
theorem snd_compProd_gammaMeasure_scaledPoissonKernel {a r lam : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hlam : 0 < lam) :
    (gammaMeasure a r ⊗ₘ scaledPoissonKernel lam).snd =
      TauCeti.Probability.negativeBinomialMeasure a (r / (r + lam)) := by
  rw [Measure.snd_compProd, bind_gammaMeasure_scaledPoissonKernel ha hr hlam]

/-- Exact joint Bayes reversal for rate-scaled Gamma--Poisson observations ($a, r, \lambda > 0$):
$(\mathrm{Gamma}(a, r) \otimes \kappa_{\mathrm{Pois}, \lambda}).\mathrm{map}\,\mathrm{Prod.swap} =
\mathrm{NB}(a, r / (r + \lambda)) \otimes \kappa^\ast_{\mathrm{GP}, a, r, \lambda}$. -/
theorem map_swap_compProd_gammaMeasure_scaledPoissonKernel {a r lam : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hlam : 0 < lam) :
    (gammaMeasure a r ⊗ₘ scaledPoissonKernel lam).map Prod.swap =
      TauCeti.Probability.negativeBinomialMeasure a (r / (r + lam)) ⊗ₘ
        scaledGammaPoissonKernel a r lam := by
  have hrlam : 0 < r / lam := div_pos hr hlam
  have hp : 0 < r / (r + lam) := div_pos hr (add_pos hr hlam)
  have hp1 : r / (r + lam) ≤ 1 := (div_le_one (add_pos hr hlam)).mpr (by linarith)
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  let _ := isProbabilityMeasure_gammaMeasure ha hrlam
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure ha.le hp hp1
  let _ := isMarkovKernel_gammaPoissonPosteriorKernel ha hrlam
  let _ := isMarkovKernel_scaledGammaPoissonKernel ha hr hlam
  have hpush : (gammaMeasure a r ⊗ₘ scaledPoissonKernel lam).map
      (Prod.map (fun θ : ℝ ↦ lam * θ) (id : ℕ → ℕ)) =
      gammaMeasure a (r / lam) ⊗ₘ clampedPoissonKernel := by
    rw [← TauCeti.Probability.gammaMeasure_map_const_mul hlam]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply hs,
      Measure.compProd_apply (by measurability),
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_const_mul lam)]
    rfl
  have hrev0 := map_swap_compProd_gammaMeasure_clampedPoissonKernel ha hrlam
  have hrate1 : (r / lam) / (r / lam + 1) = r / (r + lam) := by field_simp [hlam.ne']
  rw [hrate1] at hrev0
  have hswap1 : ((gammaMeasure a r ⊗ₘ scaledPoissonKernel lam).map Prod.swap).map
      (Prod.map (id : ℕ → ℕ) (fun θ : ℝ ↦ lam * θ)) =
      TauCeti.Probability.negativeBinomialMeasure a (r / (r + lam)) ⊗ₘ
        gammaPoissonPosteriorKernel a (r / lam) := by
    rw [Measure.map_map (by fun_prop) measurable_swap]
    have hcomp : Prod.map (id : ℕ → ℕ) (fun θ : ℝ ↦ lam * θ) ∘ Prod.swap =
        Prod.swap ∘ Prod.map (fun θ : ℝ ↦ lam * θ) (id : ℕ → ℕ) := rfl
    rw [hcomp, ← Measure.map_map measurable_swap (by fun_prop), hpush, hrev0]
  have hinv := congrArg (Measure.map (Prod.map (id : ℕ → ℕ) (fun u : ℝ ↦ lam⁻¹ * u))) hswap1
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hinv
  have hid : Prod.map (id : ℕ → ℕ) (fun u : ℝ ↦ lam⁻¹ * u) ∘
      Prod.map (id : ℕ → ℕ) (fun θ : ℝ ↦ lam * θ) = id := by
    ext ⟨k, θ⟩ <;> simp [hlam.ne']
  rw [hid, Measure.map_id, ← Measure.compProd_map (measurable_const_mul lam⁻¹)] at hinv
  refine hinv.trans ?_
  congr 1
  ext k s hs
  rw [Kernel.map_apply' _ (measurable_const_mul lam⁻¹) k hs,
    ← Measure.map_apply (measurable_const_mul lam⁻¹) hs, gammaPoissonPosteriorKernel_apply,
    TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.mpr hlam),
    scaledGammaPoissonKernel_apply]
  have hrate2 : (r / lam + 1) / lam⁻¹ = r + lam := by field_simp [hlam.ne']
  rw [hrate2]

/-- Posterior and predictive marginal laws for a Gamma prior $\Theta \sim \mathrm{Gamma}(a, r)$
and rate-scaled Poisson observation $Y \mid \Theta = \theta \sim \mathrm{Pois}(\lambda \theta)$
($a, r, \lambda > 0$):
$\Theta \mid Y \sim \kappa^\ast_{\mathrm{GP}, a, r, \lambda}$ and
$Y \sim \mathrm{NB}(a, r / (r + \lambda))$. -/
theorem hasCondDistrib_posterior_of_scaledPoisson
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Θ : Ω → ℝ} {Y : Ω → ℕ}
    {a r lam : ℝ} (ha : 0 < a) (hr : 0 < r) (hlam : 0 < lam)
    (hΘ : HasLaw Θ (gammaMeasure a r) P)
    (hY : HasCondDistrib Y Θ (scaledPoissonKernel lam) P) :
    HasCondDistrib Θ Y (scaledGammaPoissonKernel a r lam) P ∧
      HasLaw Y (TauCeti.Probability.negativeBinomialMeasure a (r / (r + lam))) P := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  let _ : IsProbabilityMeasure P := hΘ.isProbabilityMeasure
  let _ := isMarkovKernel_scaledGammaPoissonKernel ha hr hlam
  have hJoint := hΘ.prodMk_of_hasCondDistrib hY
  have hMapY : P.map Y = TauCeti.Probability.negativeBinomialMeasure a (r / (r + lam)) := by
    rw [← Measure.snd_map_prodMk₀ hΘ.aemeasurable hY.aemeasurable_snd, hJoint.map_eq,
      snd_compProd_gammaMeasure_scaledPoissonKernel ha hr hlam]
  refine ⟨⟨hY.aemeasurable_snd.prodMk hΘ.aemeasurable, ?_⟩, ⟨hY.aemeasurable_snd, hMapY⟩⟩
  calc
    P.map (fun ω ↦ (Y ω, Θ ω))
        = (P.map (fun ω ↦ (Θ ω, Y ω))).map Prod.swap := by
          rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
            (hΘ.aemeasurable.prodMk hY.aemeasurable_snd)]; rfl
    _ = (gammaMeasure a r ⊗ₘ scaledPoissonKernel lam).map Prod.swap := by rw [hJoint.map_eq]
    _ = TauCeti.Probability.negativeBinomialMeasure a (r / (r + lam)) ⊗ₘ
          scaledGammaPoissonKernel a r lam :=
        map_swap_compProd_gammaMeasure_scaledPoissonKernel ha hr hlam
    _ = P.map Y ⊗ₘ scaledGammaPoissonKernel a r lam := by rw [hMapY]

/-- Regular conditional posterior disintegration for rate-scaled Gamma--Poisson observations:
`condDistrib Θ Y P` agrees $\mathrm{NB}(a, r / (r + \lambda))$-almost everywhere with
`scaledGammaPoissonKernel a r lam`. -/
theorem condDistrib_ae_eq_scaledGammaPoissonKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Θ : Ω → ℝ} {Y : Ω → ℕ} {a r lam : ℝ} (ha : 0 < a) (hr : 0 < r) (hlam : 0 < lam)
    (hΘ : HasLaw Θ (gammaMeasure a r) P)
    (hY : HasCondDistrib Y Θ (scaledPoissonKernel lam) P) :
    condDistrib Θ Y P =ᵐ[TauCeti.Probability.negativeBinomialMeasure a (r / (r + lam))]
      scaledGammaPoissonKernel a r lam := by
  let _ := isMarkovKernel_scaledGammaPoissonKernel ha hr hlam
  obtain ⟨hPost, hLawY⟩ := hasCondDistrib_posterior_of_scaledPoisson ha hr hlam hΘ hY
  have hae := condDistrib_ae_eq_of_measure_eq_compProd
    hY.aemeasurable_snd hΘ.aemeasurable hPost.map_eq
  rwa [hLawY.map_eq] at hae

/-- Pointwise regular conditional posterior for rate-scaled Gamma--Poisson observations:
for every $k \in \mathbb{N}$, `condDistrib Θ Y P k = gammaMeasure (a + k) (r + lam)`. -/
theorem condDistrib_apply_eq_scaledGammaPoissonKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Θ : Ω → ℝ} {Y : Ω → ℕ} {a r lam : ℝ} (ha : 0 < a) (hr : 0 < r) (hlam : 0 < lam)
    (hΘ : HasLaw Θ (gammaMeasure a r) P)
    (hY : HasCondDistrib Y Θ (scaledPoissonKernel lam) P) (k : ℕ) :
    condDistrib Θ Y P k = gammaMeasure (a + k) (r + lam) := by
  have hae := condDistrib_ae_eq_scaledGammaPoissonKernel ha hr hlam hΘ hY
  have hp : 0 < r / (r + lam) := div_pos hr (add_pos hr hlam)
  have hp1 : r / (r + lam) < 1 := (div_lt_one (add_pos hr hlam)).mpr (by linarith)
  have hne : TauCeti.Probability.negativeBinomialMeasure a (r / (r + lam)) {k} ≠ 0 :=
    (TauCeti.Probability.negativeBinomialMeasure_singleton_ne_zero_iff ha.le hp hp1.le k).mpr
      (Or.inr ⟨ha, hp1⟩)
  have hpt := eq_of_ae_eq_of_singleton_ne_zero hae hne
  rwa [scaledGammaPoissonKernel_apply] at hpt

/-- Posterior mean under `scaledGammaPoissonKernel a r lam k` for $a, r, \lambda > 0$. -/
theorem integral_id_scaledGammaPoissonKernel {a r lam : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hlam : 0 < lam) (k : ℕ) :
    ∫ θ, θ ∂scaledGammaPoissonKernel a r lam k = (a + k) / (r + lam) := by
  rw [scaledGammaPoissonKernel_apply]
  exact TauCeti.Probability.integral_id_gammaMeasure
    (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)) (add_pos hr hlam)

/-- Posterior variance under `scaledGammaPoissonKernel a r lam k` for $a, r, \lambda > 0$. -/
theorem variance_id_scaledGammaPoissonKernel {a r lam : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hlam : 0 < lam) (k : ℕ) :
    variance id (scaledGammaPoissonKernel a r lam k) = (a + k) / (r + lam) ^ 2 := by
  rw [scaledGammaPoissonKernel_apply]
  exact TauCeti.Probability.variance_id_gammaMeasure
    (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)) (add_pos hr hlam)

/-- Predictive mean of the real cast of $\mathrm{NB}(a, r / (r + \lambda))$ for $a, r, \lambda > 0$
is $a \lambda / r$. -/
theorem integral_id_map_cast_negativeBinomialMeasure_div_add {a r lam : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hlam : 0 < lam) :
    ∫ x, x ∂((TauCeti.Probability.negativeBinomialMeasure a (r / (r + lam))).map
        (Nat.cast : ℕ → ℝ)) = a * lam / r := by
  have hp : 0 < r / (r + lam) := div_pos hr (add_pos hr hlam)
  have hp1 : r / (r + lam) ≤ 1 := (div_le_one (add_pos hr hlam)).mpr (by linarith)
  rw [TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure ha.le hp hp1]
  have hrlam : r + lam ≠ 0 := (add_pos hr hlam).ne'
  field_simp [hr.ne', hrlam]
  ring

/-- Predictive variance of the real cast of $\mathrm{NB}(a, r / (r + \lambda))$ for
$a, r, \lambda > 0$ is $a \lambda (r + \lambda) / r^2$. -/
theorem variance_id_map_cast_negativeBinomialMeasure_div_add {a r lam : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hlam : 0 < lam) :
    variance id ((TauCeti.Probability.negativeBinomialMeasure a (r / (r + lam))).map
        (Nat.cast : ℕ → ℝ)) = a * lam * (r + lam) / r ^ 2 := by
  have hp : 0 < r / (r + lam) := div_pos hr (add_pos hr hlam)
  have hp1 : r / (r + lam) ≤ 1 := (div_le_one (add_pos hr hlam)).mpr (by linarith)
  rw [TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure ha.le hp hp1]
  have hrlam : r + lam ≠ 0 := (add_pos hr hlam).ne'
  field_simp [hr.ne', hrlam]
  ring

end ScaledGammaPoisson

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on $\mathbb{R}$ and $\mathbb{N}$ verifying joint inhabitation
of the Lukacs product, multiplicative--additive Gamma--Beta transition kernel, boundary laws,
and rate-scaled Gamma--Poisson disintegration on nontrivial parameters
$(a, r, q^\ast, q^{\ast\ast}, \lambda) = (2, 3, 1/3, 2/3, 5)$. -/
theorem gammaBetaThinning_witness :
    IsProbabilityMeasure (gammaLaw 2 3) ∧
      IsProbabilityMeasure (betaLaw ((1 / 3 : ℝ) * 2) ((1 - 1 / 3 : ℝ) * 2)) ∧
      IsMarkovKernel (gammaBetaTransitionKernel (1 / 3) (2 / 3) 2 3) ∧
      (gammaLaw 2 3).bind (gammaBetaTransitionKernel (1 / 3) (2 / 3) 2 3) =
        gammaLaw (5 / 3) 2 ∧
      (gammaLaw 0 3).bind (gammaBetaTransitionKernel 0 (1 / 2) 0 3) =
        gammaLaw (3 / 2) (3 / 2) ∧
      (∫ x, x ∂gammaBetaTransitionKernel (1 / 3) (2 / 3) 2 3 4 = 5 / 2) ∧
      (∫ θ, θ ∂scaledGammaPoissonKernel 2 3 5 6 = 1) ∧
      (∫ x, x ∂((TauCeti.Probability.negativeBinomialMeasure 2 ((3 : ℝ) / (3 + 5))).map
        (Nat.cast : ℕ → ℝ)) = 10 / 3) := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hr : (0 : ℝ) < 3 := by norm_num
  have hq1 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hq12 : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
  have hq2 : (2 / 3 : ℝ) ≤ 1 := by norm_num
  have hq2p : (0 : ℝ) < 2 / 3 := by norm_num
  have hlam : (0 : ℝ) < 5 := by norm_num
  refine ⟨isProbabilityMeasure_gammaLaw ha.le hr,
    isProbabilityMeasure_betaLaw (by norm_num) (by norm_num) (by norm_num),
    isMarkovKernel_gammaBetaTransitionKernel ha.le hr hq1 hq12 hq2 hq2p, ?_, ?_, ?_, ?_, ?_⟩
  · have hbind := bind_gammaLaw_gammaBetaTransitionKernel ha.le hr hq1 hq12 hq2 hq2p
    convert hbind using 2 <;> norm_num
  · have hbind0 := bind_gammaLaw_gammaBetaTransitionKernel (a := 0) (r := 3)
      (qStar := 0) (qStarStar := 1 / 2) le_rfl hr le_rfl (by norm_num) (by norm_num) (by norm_num)
    convert hbind0 using 2 <;> norm_num
  · rw [integral_id_gammaBetaTransitionKernel ha hr hq1 hq12 hq2 hq2p 4]; norm_num
  · rw [integral_id_scaledGammaPoissonKernel ha hr hlam 6]; norm_num
  · rw [integral_id_map_cast_negativeBinomialMeasure_div_add ha hr hlam]; norm_num

end Witnesses

end ProbabilityTheory
