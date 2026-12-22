/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Affine
public import TauCeti.Probability.Distributions.Exponential.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Quantile
public import TauCeti.Probability.Quantile.Map

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Quantile Averages, Hodges–Lehmann Quantile Means, and Parametric Congruence

This module develops asymmetric $\gamma$-quantile averages, symmetric $k$-tuple Hodges–Lehmann
quantile-mean functionals, uniform derivative-sign consistency across trimming levels, and
parametric $\gamma$-congruence and $\gamma$-$U$-congruence for families of Borel probability
measures on `ℝ`:

1. **Asymmetric quantile averages (`PaperLib.ProbabilityTheory.quantileAverage`)**:
   $\mathrm{QA}(\mu; \varepsilon, \gamma) := (\mu.\mathrm{quantile}(\gamma \varepsilon) +
   \mu.\mathrm{quantile}(1 - \varepsilon)) / 2$, symmetric $\gamma = 1$ specialization, boundary
   evaluations at $\varepsilon = 0$ and $\varepsilon = 1 / (1 + \gamma)$, positive affine
   equivariance on $(0, 1 / (1 + \gamma)]$ and at $\varepsilon = 0$, and nonnegativity for laws
   supported on $[0, \infty)$.
2. **Uniform derivative sign and parametric congruence
   (`PaperLib.ProbabilityTheory.HasConstantDerivSignOn`,
   `PaperLib.ProbabilityTheory.IsGammaCongruentAt`, `PaperLib.ProbabilityTheory.IsCongruentAt`)**:
   uniform derivative-sign consistency of $(\varepsilon, \alpha) \mapsto
   \mathrm{QA}(\mu_\alpha; \varepsilon, \gamma)$ across $\varepsilon \in [0, 1 / (1 + \gamma)]$,
   monotonicity in the index set, neighborhood invariance, and refutation criteria from opposite
   derivative signs.
3. **Symmetric $k$-tuple Hodges–Lehmann quantile means and $U$-congruence
   (`PaperLib.ProbabilityTheory.symmKTupleMeanLaw`, `PaperLib.ProbabilityTheory.quantileHLMean`,
   `PaperLib.ProbabilityTheory.IsGammaUCongruentAt`,
   `PaperLib.ProbabilityTheory.IsUCongruentAt`)**:
   the $k$-tuple sample-mean law $\bar{\mu}^{(k)}$, affine equivariance, preservation of
   nonnegative support, and implication from $\gamma$-$U$-congruence to $\gamma$-congruence at
   $k = 1$.
4. **Symmetry congruence (`PaperLib.ProbabilityTheory.isCongruentAt_of_symmetric`,
   `PaperLib.ProbabilityTheory.isUCongruentAt_of_symmetric`)**:
   reflection identities $Q_\mu(u) + Q_\mu^+(1 - u) = 2c$ and $Q_\mu(u) + Q_\mu(1 - u) = 2c$,
   constancy $\mathrm{QA}(\mu; \varepsilon, 1) = c$ and $\mathrm{QHLM}(\mu; k, \varepsilon, 1) = c$
   across $\varepsilon \in (0, 1 / 2]$, inheritance of reflection symmetry and strict CDF
   monotonicity by $\bar{\mu}^{(k)}$, and congruence and $U$-congruence of reflection-symmetric
   families.
5. **Positive-definite location-scale congruence
   (`PaperLib.ProbabilityTheory.isGammaCongruentAt_locationScale_shift`,
   `PaperLib.ProbabilityTheory.isGammaCongruentAt_locationScale_scale`)** and **concrete
   benchmarks**:
   location and scale $\gamma$-congruence and $\gamma$-$U$-congruence on the full interval
   $[0, 1 / (1 + \gamma)]$, positive witnesses on `gaussianReal` and scaled `expMeasure 1`, and a
   sharpness counterexample `(expMeasure 1).map (fun x ↦ s * (x - 1))` refuting congruence at
   $s = 1$ when nonnegative support is dropped.

## Main declarations

* `PaperLib.ProbabilityTheory.quantileAverage`,
  `PaperLib.ProbabilityTheory.quantileAverage_def`,
  `PaperLib.ProbabilityTheory.quantileAverage_apply`,
  `PaperLib.ProbabilityTheory.quantileAverage_one`,
  `PaperLib.ProbabilityTheory.quantileAverage_map_affine_pos`,
  `PaperLib.ProbabilityTheory.quantileAverage_nonneg_of_measure_Iio_zero`.
* `PaperLib.ProbabilityTheory.HasConstantDerivSignOn`,
  `PaperLib.ProbabilityTheory.IsGammaCongruentAt`,
  `PaperLib.ProbabilityTheory.IsCongruentAt`,
  `PaperLib.ProbabilityTheory.IsGammaCongruentOn`,
  `PaperLib.ProbabilityTheory.IsCongruentOn`.
* `PaperLib.ProbabilityTheory.symmKTupleMeanLaw`,
  `PaperLib.ProbabilityTheory.quantileHLMean`,
  `PaperLib.ProbabilityTheory.IsGammaUCongruentAt`,
  `PaperLib.ProbabilityTheory.IsUCongruentAt`,
  `PaperLib.ProbabilityTheory.IsGammaUCongruentOn`,
  `PaperLib.ProbabilityTheory.IsUCongruentOn`.
* `PaperLib.ProbabilityTheory.quantile_add_upperQuantile_eq_of_map_reflect`,
  `PaperLib.ProbabilityTheory.quantile_add_quantile_eq_of_map_reflect`,
  `PaperLib.ProbabilityTheory.quantileAverage_eq_of_symmetric`,
  `PaperLib.ProbabilityTheory.symmKTupleMeanLaw_map_reflect`,
  `PaperLib.ProbabilityTheory.strictMono_cdf_symmKTupleMeanLaw`,
  `PaperLib.ProbabilityTheory.isCongruentAt_of_symmetric`,
  `PaperLib.ProbabilityTheory.isUCongruentAt_of_symmetric`.
* `PaperLib.ProbabilityTheory.isGammaCongruentAt_locationScale_shift`,
  `PaperLib.ProbabilityTheory.isGammaCongruentAt_locationScale_scale`,
  `PaperLib.ProbabilityTheory.isGammaUCongruentAt_locationScale_shift`,
  `PaperLib.ProbabilityTheory.isGammaUCongruentAt_locationScale_scale`.
* `PaperLib.ProbabilityTheory.isCongruentAt_gaussianReal_mean`,
  `PaperLib.ProbabilityTheory.isUCongruentAt_gaussianReal_mean`,
  `PaperLib.ProbabilityTheory.isCongruentAt_gaussianReal_var`,
  `PaperLib.ProbabilityTheory.isUCongruentAt_gaussianReal_var`,
  `PaperLib.ProbabilityTheory.isGammaCongruentAt_expMeasure_scale`,
  `PaperLib.ProbabilityTheory.not_isCongruentAt_shiftedExpMeasure_scale`.

## References

* Li Tuobang, *Robust estimations from distribution structures: II. Central Moments*,
  arXiv:2403.14570 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Asymmetric Quantile Averages and Affine Equivariance -/

section QuantileAverage

/-- The **$\gamma$-asymmetric quantile average** of a real Borel measure `μ` at breakdown level
`ε : ℝ` and asymmetry weight `γ : ℝ`, defined as the midpoint
`(μ.quantile (γ * ε) + μ.quantile (1 - ε)) / 2`. -/
def quantileAverage (μ : Measure ℝ) (ε γ : ℝ) : ℝ :=
  (μ.quantile (γ * ε) + μ.quantile (1 - ε)) / 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.quantileAverage`. -/
theorem quantileAverage_def (μ : Measure ℝ) (ε γ : ℝ) :
    quantileAverage μ ε γ = (μ.quantile (γ * ε) + μ.quantile (1 - ε)) / 2 := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.quantileAverage`. -/
theorem quantileAverage_apply (μ : Measure ℝ) (ε γ : ℝ) :
    quantileAverage μ ε γ = (μ.quantile (γ * ε) + μ.quantile (1 - ε)) / 2 := (rfl)

/-- At `γ = 1`, `quantileAverage μ ε 1` is the symmetric interquantile midpoint
`(μ.quantile ε + μ.quantile (1 - ε)) / 2`. -/
theorem quantileAverage_one (μ : Measure ℝ) (ε : ℝ) :
    quantileAverage μ ε 1 = (μ.quantile ε + μ.quantile (1 - ε)) / 2 := by
  rw [quantileAverage_def, one_mul]

/-- The zero measure has quantile average `0` at every breakdown level and weight. -/
@[simp, grind =]
theorem quantileAverage_zero_measure (ε γ : ℝ) : quantileAverage 0 ε γ = 0 := by
  simp [quantileAverage_def]

/-- At the boundary level `ε = 0`, `quantileAverage μ 0 γ` reduces to `μ.quantile 1 / 2`. -/
theorem quantileAverage_zero_left (μ : Measure ℝ) (γ : ℝ) :
    quantileAverage μ 0 γ = μ.quantile 1 / 2 := by
  rw [quantileAverage_def, mul_zero, sub_zero, Measure.quantile_of_nonpos μ le_rfl, zero_add]

/-- If `cdf μ x < 1` for all `x : ℝ`, then `μ.quantile 1 = 0`. -/
theorem quantile_one_of_cdf_lt_one {μ : Measure ℝ} (hμ : ∀ x, cdf μ x < 1) :
    μ.quantile 1 = 0 := by
  have hempty : {x : ℝ | 1 ≤ cdf μ x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ (hμ x).not_ge hx
  rw [Measure.quantile_def, hempty, Real.sInf_empty]

/-- If `cdf μ x < 1` for all `x : ℝ`, then `quantileAverage μ 0 γ = 0`. -/
theorem quantileAverage_zero_left_of_cdf_lt_one {μ : Measure ℝ}
    (hμ : ∀ x, cdf μ x < 1) (γ : ℝ) :
    quantileAverage μ 0 γ = 0 := by
  rw [quantileAverage_zero_left, quantile_one_of_cdf_lt_one hμ, zero_div]

/-- At the upper trimming endpoint `ε = 1 / (1 + γ)` for `-1 < γ`, the two quantile levels
coalesce to `γ / (1 + γ)`. -/
theorem quantileAverage_right_endpoint (μ : Measure ℝ) {γ : ℝ} (hγ : -1 < γ) :
    quantileAverage μ (1 / (1 + γ)) γ = μ.quantile (γ / (1 + γ)) := by
  have hpos : (1 + γ : ℝ) ≠ 0 := by linarith
  have h1 : γ * (1 / (1 + γ)) = γ / (1 + γ) := mul_one_div γ (1 + γ)
  have h2 : 1 - 1 / (1 + γ) = γ / (1 + γ) := by field_simp; ring
  rw [quantileAverage_def, h1, h2]
  ring

/-- At `ε = 2⁻¹` and `γ = 1`, the symmetric quantile average equals the lower median
`μ.quantile 2⁻¹`. -/
@[simp, grind =]
theorem quantileAverage_half_one (μ : Measure ℝ) :
    quantileAverage μ 2⁻¹ 1 = μ.quantile 2⁻¹ := by
  rw [quantileAverage_one]
  norm_num

/-- For `0 < γ` and `ε ∈ (0, 1 / (1 + γ)]`, the lower quantile level `γ * ε` lies in `(0, 1)`. -/
theorem gamma_mul_mem_Ioo_of_mem_Ioc {ε γ : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Ioc 0 (1 / (1 + γ))) : γ * ε ∈ Ioo 0 1 := by
  have h1γ : 0 < 1 + γ := by linarith
  have hle : ε * (1 + γ) ≤ 1 := (le_div_iff₀ h1γ).mp hε.2
  exact ⟨mul_pos hγ hε.1, by nlinarith [hε.1]⟩

/-- For `0 < γ` and `ε ∈ (0, 1 / (1 + γ)]`, the upper quantile level `1 - ε` lies in `(0, 1)`. -/
theorem one_sub_mem_Ioo_of_mem_Ioc {ε γ : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Ioc 0 (1 / (1 + γ))) : 1 - ε ∈ Ioo 0 1 := by
  have h1γ : 0 < 1 + γ := by linarith
  have hle : ε * (1 + γ) ≤ 1 := (le_div_iff₀ h1γ).mp hε.2
  have hγε : 0 < γ * ε := mul_pos hγ hε.1
  exact ⟨by nlinarith, by linarith [hε.1]⟩

/-- On `(0, 1 / (1 + γ)]` with `0 < γ`, the quantile average of `Measure.dirac a` is `a`. -/
@[grind =]
theorem quantileAverage_dirac (a : ℝ) {ε γ : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Ioc 0 (1 / (1 + γ))) :
    quantileAverage (Measure.dirac a) ε γ = a := by
  have h1 := gamma_mul_mem_Ioo_of_mem_Ioc hγ hε
  have h2 := one_sub_mem_Ioo_of_mem_Ioc hγ hε
  rw [quantileAverage_def, Measure.quantile_dirac a h1.1 h1.2.le,
    Measure.quantile_dirac a h2.1 h2.2.le]
  ring

/-- Positive affine equivariance of `quantileAverage` whenever both levels `γ * ε` and `1 - ε`
lie in `(0, 1)`. -/
theorem quantileAverage_map_affine_pos_of_mem_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b ε γ : ℝ} (hb : 0 < b) (h1 : γ * ε ∈ Ioo 0 1) (h2 : 1 - ε ∈ Ioo 0 1) :
    quantileAverage (μ.map fun x ↦ a + b * x) ε γ = a + b * quantileAverage μ ε γ := by
  rw [quantileAverage_def, quantileAverage_def,
    TauCeti.Probability.quantile_map_affine_pos hb h1.1 h1.2,
    TauCeti.Probability.quantile_map_affine_pos hb h2.1 h2.2]
  ring

/-- **Positive affine equivariance of `quantileAverage`.** For `0 < b`, `0 < γ`, and
`ε ∈ (0, 1 / (1 + γ)]`, pushing a probability measure `μ` forward by `x ↦ a + b * x` transforms
its `γ`-quantile average by `x ↦ a + b * x`. -/
theorem quantileAverage_map_affine_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b ε γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hε : ε ∈ Ioc 0 (1 / (1 + γ))) :
    quantileAverage (μ.map fun x ↦ a + b * x) ε γ = a + b * quantileAverage μ ε γ :=
  quantileAverage_map_affine_pos_of_mem_Ioo hb
    (gamma_mul_mem_Ioo_of_mem_Ioc hγ hε) (one_sub_mem_Ioo_of_mem_Ioc hγ hε)

/-- At level `1`, a positive affine pushforward of `μ` has quantile `a + b * μ.quantile 1` when
`{y | 1 ≤ cdf μ y}` is nonempty. -/
private lemma quantile_one_map_affine_pos_of_nonempty {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hb : 0 < b) (hne : {y : ℝ | 1 ≤ cdf μ y}.Nonempty) :
    (μ.map fun x ↦ a + b * x).quantile 1 = a + b * μ.quantile 1 := by
  rw [Measure.quantile_def, Measure.quantile_def]
  have hset : {x : ℝ | 1 ≤ cdf (μ.map fun y ↦ a + b * y) x} =
      (fun y ↦ a + b * y) '' {y : ℝ | 1 ≤ cdf μ y} := by
    ext x
    simp only [mem_ofPred_eq, TauCeti.Probability.cdf_map_affine_of_pos hb, mem_image]
    refine ⟨fun hx ↦ ⟨(x - a) / b, hx, by field_simp; ring⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    simpa [hb.ne'] using hy
  rw [hset]
  obtain ⟨m₀, hm₀⟩ := Measure.bddBelow_setOf_le_cdf μ zero_lt_one
  have hbdd_img : BddBelow ((fun y ↦ a + b * y) '' {y : ℝ | 1 ≤ cdf μ y}) := by
    refine ⟨a + b * m₀, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    linarith [mul_le_mul_of_nonneg_left (hm₀ hy) hb.le]
  refine le_antisymm ?_ ?_
  · have hle : ∀ y ∈ {y : ℝ | 1 ≤ cdf μ y},
        sInf ((fun z ↦ a + b * z) '' {z : ℝ | 1 ≤ cdf μ z}) ≤ a + b * y :=
      fun y hy ↦ csInf_le hbdd_img ⟨y, hy, rfl⟩
    have hle' : (sInf ((fun z ↦ a + b * z) '' {z : ℝ | 1 ≤ cdf μ z}) - a) / b ≤
        sInf {y : ℝ | 1 ≤ cdf μ y} :=
      le_csInf hne fun y hy ↦ (div_le_iff₀ hb).mpr (by linarith [hle y hy])
    linarith [(div_le_iff₀ hb).mp hle']
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact add_le_add_right (mul_le_mul_of_nonneg_left (csInf_le ⟨m₀, hm₀⟩ hy) hb.le) a

/-- At level `1`, a positive affine pushforward of `μ` has quantile `0` when
`{y | 1 ≤ cdf μ y}` is empty. -/
private lemma quantile_one_map_affine_pos_of_not_nonempty {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hb : 0 < b) (hne : ¬ {y : ℝ | 1 ≤ cdf μ y}.Nonempty) :
    (μ.map fun x ↦ a + b * x).quantile 1 = 0 := by
  apply quantile_one_of_cdf_lt_one
  intro x
  rw [TauCeti.Probability.cdf_map_affine_of_pos hb]
  by_contra! hge
  exact hne ⟨(x - a) / b, hge⟩

/-- Every quantile value `μ.quantile u` (`u : ℝ`) is nonnegative when `μ` is a probability measure
assigning zero mass to `(-∞, 0)`. -/
theorem quantile_nonneg_of_measure_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (u : ℝ) : 0 ≤ μ.quantile u := by
  rcases le_or_gt u 0 with hu0 | hu0
  · simp [Measure.quantile_of_nonpos μ hu0]
  rcases lt_trichotomy u 1 with hu1 | rfl | hu1
  · have hae : ∀ᵐ x ∂μ, x ∈ Ici (0 : ℝ) := by
      have hset : {x : ℝ | ¬ x ∈ Ici (0 : ℝ)} = Iio 0 := by ext x; simp
      rw [ae_iff, hset]
      exact hμ
    exact ordConnected_Ici.quantile_mem hae hu0 hu1
  · by_cases hne : {x : ℝ | 1 ≤ cdf μ x}.Nonempty
    · rw [Measure.quantile_def]
      refine le_csInf hne fun x hx ↦ ?_
      by_contra! hneg
      have hcdf0 : cdf μ x = 0 := by
        rw [cdf_eq_real, measureReal_def]
        have hzero : μ (Iic x) = 0 :=
          measure_mono_null (fun y hy ↦ lt_of_le_of_lt hy hneg) hμ
        simp [hzero]
      linarith [mem_ofPred_eq.mp hx]
    · rw [Measure.quantile_def, not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
  · simp [Measure.quantile_of_one_lt μ hu1]

/-- Every quantile average `quantileAverage μ ε γ` is nonnegative when `μ` is a probability
measure assigning zero mass to `(-∞, 0)`. -/
theorem quantileAverage_nonneg_of_measure_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (ε γ : ℝ) : 0 ≤ quantileAverage μ ε γ := by
  rw [quantileAverage_def]
  linarith [quantile_nonneg_of_measure_Iio_zero hμ (γ * ε),
    quantile_nonneg_of_measure_Iio_zero hμ (1 - ε)]

end QuantileAverage

/-! ### 2. Uniform Derivative-Sign Consistency and Parametric Congruence -/

section CongruenceDefs

/-- **Uniform derivative-sign consistency** of a two-variable real function `f : ℝ → ℝ → ℝ` across
an index set `S ⊆ ℝ` at a parameter point `α₀ : ℝ`: either every existing derivative of
`α ↦ f s α` at `α₀` across `s ∈ S` is nonnegative, or every such derivative is nonpositive. -/
def HasConstantDerivSignOn (f : ℝ → ℝ → ℝ) (S : Set ℝ) (α₀ : ℝ) : Prop :=
  (∀ s ∈ S, ∀ d : ℝ, HasDerivAt (fun α ↦ f s α) d α₀ → 0 ≤ d) ∨
    (∀ s ∈ S, ∀ d : ℝ, HasDerivAt (fun α ↦ f s α) d α₀ → d ≤ 0)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.HasConstantDerivSignOn`. -/
theorem hasConstantDerivSignOn_def (f : ℝ → ℝ → ℝ) (S : Set ℝ) (α₀ : ℝ) :
    HasConstantDerivSignOn f S α₀ =
      ((∀ s ∈ S, ∀ d : ℝ, HasDerivAt (fun α ↦ f s α) d α₀ → 0 ≤ d) ∨
        (∀ s ∈ S, ∀ d : ℝ, HasDerivAt (fun α ↦ f s α) d α₀ → d ≤ 0)) := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.HasConstantDerivSignOn`. -/
@[grind =]
theorem hasConstantDerivSignOn_iff {f : ℝ → ℝ → ℝ} {S : Set ℝ} {α₀ : ℝ} :
    HasConstantDerivSignOn f S α₀ ↔
      (∀ s ∈ S, ∀ d : ℝ, HasDerivAt (fun α ↦ f s α) d α₀ → 0 ≤ d) ∨
        (∀ s ∈ S, ∀ d : ℝ, HasDerivAt (fun α ↦ f s α) d α₀ → d ≤ 0) := Iff.rfl

/-- Uniform derivative-sign consistency is downward-closed with respect to the index set `S`. -/
theorem HasConstantDerivSignOn.mono {f : ℝ → ℝ → ℝ} {S T : Set ℝ} {α₀ : ℝ}
    (h : HasConstantDerivSignOn f T α₀) (hST : S ⊆ T) :
    HasConstantDerivSignOn f S α₀ :=
  h.imp (fun hpos s hs ↦ hpos s (hST hs)) (fun hneg s hs ↦ hneg s (hST hs))

/-- Uniform derivative-sign consistency holds trivially on the empty index set. -/
theorem hasConstantDerivSignOn_empty (f : ℝ → ℝ → ℝ) (α₀ : ℝ) :
    HasConstantDerivSignOn f ∅ α₀ :=
  Or.inl fun _ hs ↦ False.elim hs

/-- On any singleton `{s₀}`, `HasConstantDerivSignOn f {s₀} α₀` holds by uniqueness of the
derivative when differentiable and vacuously otherwise. -/
theorem hasConstantDerivSignOn_singleton (f : ℝ → ℝ → ℝ) (s₀ α₀ : ℝ) :
    HasConstantDerivSignOn f {s₀} α₀ := by
  by_cases hex : ∃ d₀ : ℝ, HasDerivAt (fun α ↦ f s₀ α) d₀ α₀
  · obtain ⟨d₀, hd₀⟩ := hex
    rcases le_total 0 d₀ with hpos | hneg
    · refine Or.inl fun s hs d hd ↦ ?_
      rw [mem_singleton_iff] at hs
      subst hs
      exact hd.unique hd₀ ▸ hpos
    · refine Or.inr fun s hs d hd ↦ ?_
      rw [mem_singleton_iff] at hs
      subst hs
      exact hd.unique hd₀ ▸ hneg
  · push Not at hex
    exact Or.inl fun s hs d hd ↦ False.elim (hex d (mem_singleton_iff.mp hs ▸ hd))

/-- Uniform derivative-sign consistency is preserved when `α ↦ f s α` agrees with `α ↦ g s α`
eventually near `α₀` for every `s ∈ S`. -/
theorem HasConstantDerivSignOn.congr_nhds {f g : ℝ → ℝ → ℝ} {S : Set ℝ} {α₀ : ℝ}
    (h : HasConstantDerivSignOn f S α₀)
    (hfg : ∀ s ∈ S, (fun α ↦ f s α) =ᶠ[𝓝 α₀] (fun α ↦ g s α)) :
    HasConstantDerivSignOn g S α₀ :=
  h.imp
    (fun hpos s hs d hd ↦ hpos s hs d (hd.congr_of_eventuallyEq (hfg s hs)))
    (fun hneg s hs d hd ↦ hneg s hs d (hd.congr_of_eventuallyEq (hfg s hs)))

/-- Existence of a strictly positive derivative at `s₁ ∈ S` and a strictly negative derivative at
`s₂ ∈ S` refutes `HasConstantDerivSignOn f S α₀`. -/
theorem not_hasConstantDerivSignOn_of_pos_of_neg {f : ℝ → ℝ → ℝ} {S : Set ℝ}
    {α₀ s₁ s₂ d₁ d₂ : ℝ} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    (hd₁ : HasDerivAt (fun α ↦ f s₁ α) d₁ α₀) (hd₂ : HasDerivAt (fun α ↦ f s₂ α) d₂ α₀)
    (hpos : 0 < d₁) (hneg : d₂ < 0) :
    ¬ HasConstantDerivSignOn f S α₀ := by
  rintro (hge | hle)
  · linarith [hge s₂ hs₂ d₂ hd₂]
  · linarith [hle s₁ hs₁ d₁ hd₁]

/-- A one-parameter family `fam : ℝ → Measure ℝ` of real Borel measures is **$\gamma$-congruent at
`α₀`** if `(ε, α) ↦ quantileAverage (fam α) ε γ` has uniform derivative sign across the breakdown
interval `[0, 1 / (1 + γ)]` at `α₀`. -/
def IsGammaCongruentAt (fam : ℝ → Measure ℝ) (α₀ γ : ℝ) : Prop :=
  HasConstantDerivSignOn (fun ε α ↦ quantileAverage (fam α) ε γ) (Icc 0 (1 / (1 + γ))) α₀

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsGammaCongruentAt`. -/
theorem isGammaCongruentAt_def (fam : ℝ → Measure ℝ) (α₀ γ : ℝ) :
    IsGammaCongruentAt fam α₀ γ =
      HasConstantDerivSignOn (fun ε α ↦ quantileAverage (fam α) ε γ)
        (Icc 0 (1 / (1 + γ))) α₀ := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.IsGammaCongruentAt`. -/
@[simp, grind =]
theorem isGammaCongruentAt_iff {fam : ℝ → Measure ℝ} {α₀ γ : ℝ} :
    IsGammaCongruentAt fam α₀ γ ↔
      HasConstantDerivSignOn (fun ε α ↦ quantileAverage (fam α) ε γ)
        (Icc 0 (1 / (1 + γ))) α₀ := Iff.rfl

/-- Local eventual equality `fam₁ =ᶠ[𝓝 α₀] fam₂` preserves `IsGammaCongruentAt` at `α₀`. -/
theorem IsGammaCongruentAt.congr_nhds {fam₁ fam₂ : ℝ → Measure ℝ} {α₀ γ : ℝ}
    (h : IsGammaCongruentAt fam₁ α₀ γ) (heq : fam₁ =ᶠ[𝓝 α₀] fam₂) :
    IsGammaCongruentAt fam₂ α₀ γ :=
  HasConstantDerivSignOn.congr_nhds h fun ε _ ↦
    heq.mono fun _ hα ↦ congrArg (fun μ ↦ quantileAverage μ ε γ) hα

/-- A one-parameter family `fam : ℝ → Measure ℝ` is **congruent at `α₀`** if it is `1`-congruent
at `α₀`, i.e., its symmetric quantile averages have uniform derivative sign across `[0, 1 / 2]`
at `α₀`. -/
def IsCongruentAt (fam : ℝ → Measure ℝ) (α₀ : ℝ) : Prop :=
  IsGammaCongruentAt fam α₀ 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsCongruentAt`. -/
theorem isCongruentAt_def (fam : ℝ → Measure ℝ) (α₀ : ℝ) :
    IsCongruentAt fam α₀ = IsGammaCongruentAt fam α₀ 1 := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.IsCongruentAt` as `IsGammaCongruentAt`
at `γ = 1`. -/
@[simp, grind =]
theorem isCongruentAt_iff {fam : ℝ → Measure ℝ} {α₀ : ℝ} :
    IsCongruentAt fam α₀ ↔ IsGammaCongruentAt fam α₀ 1 := Iff.rfl

/-- Local eventual equality `fam₁ =ᶠ[𝓝 α₀] fam₂` preserves `IsCongruentAt` at `α₀`. -/
theorem IsCongruentAt.congr_nhds {fam₁ fam₂ : ℝ → Measure ℝ} {α₀ : ℝ}
    (h : IsCongruentAt fam₁ α₀) (heq : fam₁ =ᶠ[𝓝 α₀] fam₂) :
    IsCongruentAt fam₂ α₀ :=
  IsGammaCongruentAt.congr_nhds h heq

/-- A family `fam : ℝ → Measure ℝ` is **$\gamma$-congruent on `A ⊆ ℝ`** if it is
$\gamma$-congruent at every parameter point `α₀ ∈ A`. -/
def IsGammaCongruentOn (fam : ℝ → Measure ℝ) (A : Set ℝ) (γ : ℝ) : Prop :=
  ∀ α₀ ∈ A, IsGammaCongruentAt fam α₀ γ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsGammaCongruentOn`. -/
theorem isGammaCongruentOn_def (fam : ℝ → Measure ℝ) (A : Set ℝ) (γ : ℝ) :
    IsGammaCongruentOn fam A γ = ∀ α₀ ∈ A, IsGammaCongruentAt fam α₀ γ := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.IsGammaCongruentOn`. -/
@[grind =]
theorem isGammaCongruentOn_iff {fam : ℝ → Measure ℝ} {A : Set ℝ} {γ : ℝ} :
    IsGammaCongruentOn fam A γ ↔ ∀ α₀ ∈ A, IsGammaCongruentAt fam α₀ γ := Iff.rfl

/-- A family `fam : ℝ → Measure ℝ` is **congruent on `A ⊆ ℝ`** if it is `1`-congruent on `A`. -/
def IsCongruentOn (fam : ℝ → Measure ℝ) (A : Set ℝ) : Prop :=
  IsGammaCongruentOn fam A 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsCongruentOn`. -/
theorem isCongruentOn_def (fam : ℝ → Measure ℝ) (A : Set ℝ) :
    IsCongruentOn fam A = IsGammaCongruentOn fam A 1 := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.IsCongruentOn`. -/
@[simp, grind =]
theorem isCongruentOn_iff {fam : ℝ → Measure ℝ} {A : Set ℝ} :
    IsCongruentOn fam A ↔ IsGammaCongruentOn fam A 1 := Iff.rfl

end CongruenceDefs

/-! ### 3. Symmetric $k$-Tuple Hodges–Lehmann Quantile Means and $U$-Congruence -/

section HodgesLehmannMean

/-- The **symmetric $k$-tuple sample-mean law** $\bar{\mu}^{(k)}$ of a Borel measure `μ` on `ℝ`:
the pushforward of the $k$-fold product measure `Measure.pi (fun _ : Fin k ↦ μ)` along the tuple
average `x ↦ (∑ i : Fin k, x i) / k`. -/
def symmKTupleMeanLaw (μ : Measure ℝ) (k : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin k ↦ μ).map (fun x ↦ (∑ i : Fin k, x i) / (k : ℝ))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.symmKTupleMeanLaw`. -/
theorem symmKTupleMeanLaw_def (μ : Measure ℝ) (k : ℕ) :
    symmKTupleMeanLaw μ k =
      (Measure.pi fun _ : Fin k ↦ μ).map (fun x ↦ (∑ i : Fin k, x i) / (k : ℝ)) := (rfl)

/-- For a probability measure `μ`, every symmetric $k$-tuple sample-mean law
`symmKTupleMeanLaw μ k` is a probability measure. -/
instance isProbabilityMeasure_symmKTupleMeanLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) : IsProbabilityMeasure (symmKTupleMeanLaw μ k) := by
  rw [symmKTupleMeanLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- At `k = 0`, `symmKTupleMeanLaw μ 0` of a probability measure `μ` is `Measure.dirac 0`. -/
@[simp, grind =]
theorem symmKTupleMeanLaw_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    symmKTupleMeanLaw μ 0 = Measure.dirac 0 := by
  rw [symmKTupleMeanLaw_def]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, div_zero]
  rw [Measure.map_const, measure_univ, one_smul]

/-- At `k = 1`, `symmKTupleMeanLaw μ 1` recovers the original probability measure `μ`. -/
@[simp, grind =]
theorem symmKTupleMeanLaw_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    symmKTupleMeanLaw μ 1 = μ := by
  rw [symmKTupleMeanLaw_def]
  have hfun : (fun x : Fin 1 → ℝ ↦ (∑ i : Fin 1, x i) / ((1 : ℕ) : ℝ)) =
      Function.eval (0 : Fin 1) := by
    ext x
    simp
  rw [hfun]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).map_eq

/-- **Affine equivariance of `symmKTupleMeanLaw`.** For `1 ≤ k` and a probability measure `μ`,
pushing `μ` forward along `x ↦ a + b * x` commutes with forming the $k$-tuple sample-mean law. -/
theorem symmKTupleMeanLaw_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] {k : ℕ}
    (hk : 1 ≤ k) (a b : ℝ) :
    symmKTupleMeanLaw (μ.map fun x ↦ a + b * x) k =
      (symmKTupleMeanLaw μ k).map (fun x ↦ a + b * x) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  rw [symmKTupleMeanLaw_def, symmKTupleMeanLaw_def,
    ← Measure.pi_map_pi (fun _ : Fin k ↦ (by fun_prop : AEMeasurable (fun x ↦ a + b * x) μ)),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp only [Function.comp_apply, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- If `μ (Iio 0) = 0`, then `(symmKTupleMeanLaw μ k) (Iio 0) = 0` for every `k : ℕ`. -/
theorem symmKTupleMeanLaw_measure_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (k : ℕ) :
    (symmKTupleMeanLaw μ k) (Iio 0) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [symmKTupleMeanLaw_def, Measure.map_apply (by fun_prop) measurableSet_Iio]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsub : (fun x : Fin k → ℝ ↦ (∑ i : Fin k, x i) / (k : ℝ)) ⁻¹' Iio 0 ⊆
        ⋃ i : Fin k, Function.eval i ⁻¹' Iio (0 : ℝ) := by
      intro x hx
      simp only [mem_preimage, mem_Iio, div_neg_iff] at hx
      have hsum : ∑ i : Fin k, x i < 0 := by
        rcases hx with ⟨_, hbad⟩ | ⟨hneg, _⟩
        · linarith
        · exact hneg
      by_contra hnone
      simp only [mem_iUnion, mem_preimage, mem_Iio, not_exists, not_lt] at hnone
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hnone i]
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μ) i).measure_preimage
      measurableSet_Iio.nullMeasurableSet]
    exact hμ

/-- The **symmetric $k$-tuple Hodges–Lehmann quantile-mean functional**
$\mathrm{QHLM}(\mu; k, \varepsilon, \gamma) :=
\mathrm{QA}(\bar{\mu}^{(k)}; \varepsilon, \gamma)$. -/
def quantileHLMean (μ : Measure ℝ) (k : ℕ) (ε γ : ℝ) : ℝ :=
  quantileAverage (symmKTupleMeanLaw μ k) ε γ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.quantileHLMean`. -/
theorem quantileHLMean_def (μ : Measure ℝ) (k : ℕ) (ε γ : ℝ) :
    quantileHLMean μ k ε γ = quantileAverage (symmKTupleMeanLaw μ k) ε γ := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.quantileHLMean`. -/
theorem quantileHLMean_apply (μ : Measure ℝ) (k : ℕ) (ε γ : ℝ) :
    quantileHLMean μ k ε γ = quantileAverage (symmKTupleMeanLaw μ k) ε γ := (rfl)

/-- At `k = 1`, `quantileHLMean μ 1 ε γ` agrees with `quantileAverage μ ε γ` for any
probability measure `μ`. -/
@[simp, grind =]
theorem quantileHLMean_one_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε γ : ℝ) :
    quantileHLMean μ 1 ε γ = quantileAverage μ ε γ := by
  rw [quantileHLMean_def, symmKTupleMeanLaw_one]

/-- Positive affine equivariance of `quantileHLMean` for `1 ≤ k`, `0 < b`, `0 < γ`, and
`ε ∈ (0, 1 / (1 + γ)]`. -/
theorem quantileHLMean_map_affine_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k) {a b ε γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hε : ε ∈ Ioc 0 (1 / (1 + γ))) :
    quantileHLMean (μ.map fun x ↦ a + b * x) k ε γ = a + b * quantileHLMean μ k ε γ := by
  rw [quantileHLMean_def, symmKTupleMeanLaw_map_affine hk,
    quantileAverage_map_affine_pos hb hγ hε, quantileHLMean_def]

/-- A family `fam : ℝ → Measure ℝ` is **$\gamma$-$U$-congruent at `α₀`** if its Hodges–Lehmann
$k$-tuple quantile-mean functionals `quantileHLMean (fam α) k ε γ` share a single uniform
derivative sign at `α₀` across all tuple sizes `k ≥ 1` and breakdown levels
`ε ∈ [0, 1 / (1 + γ)]`. -/
def IsGammaUCongruentAt (fam : ℝ → Measure ℝ) (α₀ γ : ℝ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ ε ∈ Icc 0 (1 / (1 + γ)), ∀ d : ℝ,
      HasDerivAt (fun α ↦ quantileHLMean (fam α) k ε γ) d α₀ → 0 ≤ d) ∨
    (∀ k : ℕ, 1 ≤ k → ∀ ε ∈ Icc 0 (1 / (1 + γ)), ∀ d : ℝ,
      HasDerivAt (fun α ↦ quantileHLMean (fam α) k ε γ) d α₀ → d ≤ 0)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsGammaUCongruentAt`. -/
theorem isGammaUCongruentAt_def (fam : ℝ → Measure ℝ) (α₀ γ : ℝ) :
    IsGammaUCongruentAt fam α₀ γ =
      ((∀ k : ℕ, 1 ≤ k → ∀ ε ∈ Icc 0 (1 / (1 + γ)), ∀ d : ℝ,
          HasDerivAt (fun α ↦ quantileHLMean (fam α) k ε γ) d α₀ → 0 ≤ d) ∨
        (∀ k : ℕ, 1 ≤ k → ∀ ε ∈ Icc 0 (1 / (1 + γ)), ∀ d : ℝ,
          HasDerivAt (fun α ↦ quantileHLMean (fam α) k ε γ) d α₀ → d ≤ 0)) := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.IsGammaUCongruentAt`. -/
@[grind =]
theorem isGammaUCongruentAt_iff {fam : ℝ → Measure ℝ} {α₀ γ : ℝ} :
    IsGammaUCongruentAt fam α₀ γ ↔
      (∀ k : ℕ, 1 ≤ k → ∀ ε ∈ Icc 0 (1 / (1 + γ)), ∀ d : ℝ,
          HasDerivAt (fun α ↦ quantileHLMean (fam α) k ε γ) d α₀ → 0 ≤ d) ∨
        (∀ k : ℕ, 1 ≤ k → ∀ ε ∈ Icc 0 (1 / (1 + γ)), ∀ d : ℝ,
          HasDerivAt (fun α ↦ quantileHLMean (fam α) k ε γ) d α₀ → d ≤ 0) := Iff.rfl

/-- Local eventual equality `fam₁ =ᶠ[𝓝 α₀] fam₂` preserves `IsGammaUCongruentAt` at `α₀`. -/
theorem IsGammaUCongruentAt.congr_nhds {fam₁ fam₂ : ℝ → Measure ℝ} {α₀ γ : ℝ}
    (h : IsGammaUCongruentAt fam₁ α₀ γ) (heq : fam₁ =ᶠ[𝓝 α₀] fam₂) :
    IsGammaUCongruentAt fam₂ α₀ γ :=
  h.imp
    (fun hpos k hk ε hε d hd ↦ hpos k hk ε hε d
      (hd.congr_of_eventuallyEq (heq.mono fun _ hα ↦
        congrArg (fun μ ↦ quantileHLMean μ k ε γ) hα)))
    (fun hneg k hk ε hε d hd ↦ hneg k hk ε hε d
      (hd.congr_of_eventuallyEq (heq.mono fun _ hα ↦
        congrArg (fun μ ↦ quantileHLMean μ k ε γ) hα)))

/-- If `fam` is $\gamma$-$U$-congruent at `α₀`, then for each `k ≥ 1` the $k$-tuple mean family
`α ↦ symmKTupleMeanLaw (fam α) k` is $\gamma$-congruent at `α₀`. -/
theorem IsGammaUCongruentAt.isGammaCongruentAt_symmKTupleMeanLaw
    {fam : ℝ → Measure ℝ} {α₀ γ : ℝ} (h : IsGammaUCongruentAt fam α₀ γ)
    {k : ℕ} (hk : 1 ≤ k) :
    IsGammaCongruentAt (fun α ↦ symmKTupleMeanLaw (fam α) k) α₀ γ :=
  h.imp (fun hpos ↦ hpos k hk) (fun hneg ↦ hneg k hk)

/-- Specializing to `k = 1`, $\gamma$-$U$-congruence of a family of probability measures at `α₀`
implies $\gamma$-congruence at `α₀`. -/
theorem IsGammaUCongruentAt.isGammaCongruentAt {fam : ℝ → Measure ℝ}
    [∀ α, IsProbabilityMeasure (fam α)] {α₀ γ : ℝ} (h : IsGammaUCongruentAt fam α₀ γ) :
    IsGammaCongruentAt fam α₀ γ := by
  have hk1 := h.isGammaCongruentAt_symmKTupleMeanLaw le_rfl
  simpa only [symmKTupleMeanLaw_one] using hk1

/-- A family `fam : ℝ → Measure ℝ` is **$U$-congruent at `α₀`** if it is `1`-$U$-congruent at
`α₀`. -/
def IsUCongruentAt (fam : ℝ → Measure ℝ) (α₀ : ℝ) : Prop :=
  IsGammaUCongruentAt fam α₀ 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsUCongruentAt`. -/
theorem isUCongruentAt_def (fam : ℝ → Measure ℝ) (α₀ : ℝ) :
    IsUCongruentAt fam α₀ = IsGammaUCongruentAt fam α₀ 1 := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.IsUCongruentAt`. -/
@[simp, grind =]
theorem isUCongruentAt_iff {fam : ℝ → Measure ℝ} {α₀ : ℝ} :
    IsUCongruentAt fam α₀ ↔ IsGammaUCongruentAt fam α₀ 1 := Iff.rfl

/-- Local eventual equality `fam₁ =ᶠ[𝓝 α₀] fam₂` preserves `IsUCongruentAt` at `α₀`. -/
theorem IsUCongruentAt.congr_nhds {fam₁ fam₂ : ℝ → Measure ℝ} {α₀ : ℝ}
    (h : IsUCongruentAt fam₁ α₀) (heq : fam₁ =ᶠ[𝓝 α₀] fam₂) :
    IsUCongruentAt fam₂ α₀ :=
  IsGammaUCongruentAt.congr_nhds h heq

/-- $U$-congruence of a family of probability measures at `α₀` implies congruence at `α₀`. -/
theorem IsUCongruentAt.isCongruentAt {fam : ℝ → Measure ℝ}
    [∀ α, IsProbabilityMeasure (fam α)] {α₀ : ℝ} (h : IsUCongruentAt fam α₀) :
    IsCongruentAt fam α₀ :=
  IsGammaUCongruentAt.isGammaCongruentAt h

/-- A family `fam : ℝ → Measure ℝ` is **$\gamma$-$U$-congruent on `A ⊆ ℝ`** if it is
$\gamma$-$U$-congruent at every `α₀ ∈ A`. -/
def IsGammaUCongruentOn (fam : ℝ → Measure ℝ) (A : Set ℝ) (γ : ℝ) : Prop :=
  ∀ α₀ ∈ A, IsGammaUCongruentAt fam α₀ γ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsGammaUCongruentOn`. -/
theorem isGammaUCongruentOn_def (fam : ℝ → Measure ℝ) (A : Set ℝ) (γ : ℝ) :
    IsGammaUCongruentOn fam A γ = ∀ α₀ ∈ A, IsGammaUCongruentAt fam α₀ γ := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.IsGammaUCongruentOn`. -/
@[grind =]
theorem isGammaUCongruentOn_iff {fam : ℝ → Measure ℝ} {A : Set ℝ} {γ : ℝ} :
    IsGammaUCongruentOn fam A γ ↔ ∀ α₀ ∈ A, IsGammaUCongruentAt fam α₀ γ := Iff.rfl

/-- A family `fam : ℝ → Measure ℝ` is **$U$-congruent on `A ⊆ ℝ`** if it is `1`-$U$-congruent on
`A`. -/
def IsUCongruentOn (fam : ℝ → Measure ℝ) (A : Set ℝ) : Prop :=
  IsGammaUCongruentOn fam A 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsUCongruentOn`. -/
theorem isUCongruentOn_def (fam : ℝ → Measure ℝ) (A : Set ℝ) :
    IsUCongruentOn fam A = IsGammaUCongruentOn fam A 1 := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.IsUCongruentOn`. -/
@[simp, grind =]
theorem isUCongruentOn_iff {fam : ℝ → Measure ℝ} {A : Set ℝ} :
    IsUCongruentOn fam A ↔ IsGammaUCongruentOn fam A 1 := Iff.rfl

end HodgesLehmannMean

/-! ### 4. Reflection Symmetry, Hodges–Lehmann Inheritance, and Symmetry Congruence -/

section SymmetryCongruence

/-- **Reflection identity between lower and upper quantiles.** If a probability measure `μ` is
invariant under reflection `x ↦ 2 * c - x` about `c`, then `μ.quantile u + μ.upperQuantile (1 - u)
= 2 * c` for every interior level `u ∈ (0, 1)`. -/
theorem quantile_add_upperQuantile_eq_of_map_reflect {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c u : ℝ} (hμ : μ.map (fun x ↦ 2 * c - x) = μ) (hu : u ∈ Ioo 0 1) :
    μ.quantile u + μ.upperQuantile (1 - u) = 2 * c := by
  have hanti : Antitone (fun x : ℝ ↦ 2 * c - x) := fun _ _ hxy ↦ sub_le_sub_left hxy (2 * c)
  have hq : (μ.map (fun x ↦ 2 * c - x)).quantile u = 2 * c - μ.upperQuantile (1 - u) :=
    Measure.quantile_map_of_antitone hanti (by fun_prop) hu.1 hu.2
  rw [hμ] at hq
  linarith

/-- **Reflection identity for lower quantiles.** If a probability measure `μ` is invariant under
`x ↦ 2 * c - x` and `μ.upperQuantile (1 - u) = μ.quantile (1 - u)` at `u ∈ (0, 1)`, then
`μ.quantile u + μ.quantile (1 - u) = 2 * c`. -/
theorem quantile_add_quantile_eq_of_map_reflect {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c u : ℝ} (hμ : μ.map (fun x ↦ 2 * c - x) = μ)
    (hq : μ.upperQuantile (1 - u) = μ.quantile (1 - u)) (hu : u ∈ Ioo 0 1) :
    μ.quantile u + μ.quantile (1 - u) = 2 * c := by
  rw [← hq]
  exact quantile_add_upperQuantile_eq_of_map_reflect hμ hu

/-- If `cdf μ` is strictly increasing where its values lie in `(0, 1)`, then the upper and lower
quantiles of `μ` agree at every interior level `u ∈ (0, 1)`. -/
theorem upperQuantile_eq_quantile_of_strictMonoOn_cdf {μ : Measure ℝ}
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    μ.upperQuantile u = μ.quantile u := by
  have hcont : ContinuousAt μ.quantile u :=
    (Measure.continuousOn_quantile μ hmono).continuousAt (Ioo_mem_nhds hu.1 hu.2)
  exact Measure.upperQuantile_eq_quantile_of_continuousWithinAt μ hcont.continuousWithinAt

/-- If `cdf μ` is strictly increasing on all of `ℝ`, then `μ.upperQuantile u = μ.quantile u` for
every `u ∈ (0, 1)`. -/
theorem upperQuantile_eq_quantile_of_strictMono_cdf {μ : Measure ℝ}
    (hmono : StrictMono (cdf μ)) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    μ.upperQuantile u = μ.quantile u :=
  upperQuantile_eq_quantile_of_strictMonoOn_cdf (hmono.strictMonoOn _) hu

/-- **Constancy of symmetric quantile averages under reflection symmetry.** If a probability
measure `μ` is invariant under `x ↦ 2 * c - x` and `μ.upperQuantile u = μ.quantile u` on `(0, 1)`,
then `quantileAverage μ ε 1 = c` for every `ε ∈ (0, 1 / 2]`. -/
theorem quantileAverage_eq_of_symmetric {μ : Measure ℝ} [IsProbabilityMeasure μ] {c ε : ℝ}
    (hμ : μ.map (fun x ↦ 2 * c - x) = μ)
    (hq : ∀ u ∈ Ioo 0 1, μ.upperQuantile u = μ.quantile u)
    (hε : ε ∈ Ioc 0 (1 / 2)) :
    quantileAverage μ ε 1 = c := by
  have hε_Ioo : ε ∈ Ioo 0 1 := ⟨hε.1, by linarith [hε.2]⟩
  have h1ε_Ioo : 1 - ε ∈ Ioo 0 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  rw [quantileAverage_one,
    quantile_add_quantile_eq_of_map_reflect hμ (hq (1 - ε) h1ε_Ioo) hε_Ioo]
  ring

/-- **Reflection symmetry inheritance for `symmKTupleMeanLaw`.** If `μ` is a probability measure
invariant under `x ↦ 2 * c - x` and `1 ≤ k`, then `symmKTupleMeanLaw μ k` is also invariant under
`x ↦ 2 * c - x`. -/
theorem symmKTupleMeanLaw_map_reflect {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hμ : μ.map (fun x ↦ 2 * c - x) = μ) :
    (symmKTupleMeanLaw μ k).map (fun x ↦ 2 * c - x) = symmKTupleMeanLaw μ k := by
  have hrefl : (fun x : ℝ ↦ 2 * c - x) = fun x ↦ 2 * c + (-1) * x := by
    ext x; ring
  rw [hrefl, ← symmKTupleMeanLaw_map_affine hk (2 * c) (-1), ← hrefl, hμ]

/-- **Strict CDF monotonicity inheritance for `symmKTupleMeanLaw`.** If `μ` is a probability
measure with `StrictMono (cdf μ)` and `1 ≤ k`, then `cdf (symmKTupleMeanLaw μ k)` is strictly
increasing on `ℝ`. -/
theorem strictMono_cdf_symmKTupleMeanLaw {μ : Measure ℝ} [IsProbabilityMeasure μ] {k : ℕ}
    (hk : 1 ≤ k) (hmono : StrictMono (cdf μ)) :
    StrictMono (cdf (symmKTupleMeanLaw μ k)) := by
  intro a b hab
  have hcdf_lt : cdf μ a < cdf μ b := hmono hab
  have hIoc_pos : 0 < μ (Ioc a b) := by
    by_contra! hzero
    have hzero' : μ (Ioc a b) = 0 := nonpos_iff_eq_zero.mp hzero
    have hle : μ (Iic b) ≤ μ (Iic a) := by
      calc μ (Iic b) = μ (Iic a ∪ Ioc a b) := by rw [Iic_union_Ioc_eq_Iic hab.le]
        _ ≤ μ (Iic a) + μ (Ioc a b) := measure_union_le _ _
        _ = μ (Iic a) := by rw [hzero', add_zero]
    have hreal_le : cdf μ b ≤ cdf μ a := by
      rw [cdf_eq_real, cdf_eq_real]
      exact ENNReal.toReal_mono (measure_ne_top _ _) hle
    exact hcdf_lt.not_ge hreal_le
  set ν := symmKTupleMeanLaw μ k
  have hk_ne : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hk_ne⟩, Finset.mem_univ _⟩
  have hcube : (Set.pi univ fun _ : Fin k ↦ Ioc a b) ⊆
      (fun x : Fin k → ℝ ↦ (∑ i : Fin k, x i) / (k : ℝ)) ⁻¹' Ioc a b := by
    intro x hx
    simp only [mem_univ_pi, mem_Ioc] at hx
    simp only [mem_preimage, mem_Ioc, lt_div_iff₀ hk_pos, div_le_iff₀ hk_pos]
    have hlt_sum : ∑ _i : Fin k, a < ∑ i : Fin k, x i :=
      Finset.sum_lt_sum_of_nonempty hne_fin fun i _ ↦ (hx i).1
    have hle_sum : ∑ i : Fin k, x i ≤ ∑ _i : Fin k, b :=
      Finset.sum_le_sum fun i _ ↦ (hx i).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt_sum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_sum
    exact ⟨by linarith, by linarith⟩
  have hνIoc_pos : 0 < ν (Ioc a b) := by
    dsimp only [ν]
    rw [symmKTupleMeanLaw_def, Measure.map_apply (by fun_prop) measurableSet_Ioc]
    calc 0 < μ (Ioc a b) ^ k := pos_iff_ne_zero.mpr (pow_ne_zero k hIoc_pos.ne')
      _ = (Measure.pi fun _ : Fin k ↦ μ) (Set.pi univ fun _ : Fin k ↦ Ioc a b) := by
          rw [Measure.pi_pi]; simp
      _ ≤ (Measure.pi fun _ : Fin k ↦ μ)
          ((fun x : Fin k → ℝ ↦ (∑ i : Fin k, x i) / (k : ℝ)) ⁻¹' Ioc a b) :=
          measure_mono hcube
  have hreal_pos : 0 < ν.real (Ioc a b) :=
    ENNReal.toReal_pos hνIoc_pos.ne' (measure_ne_top _ _)
  have hdisj : Disjoint (Iic a) (Ioc a b) :=
    disjoint_left.mpr fun _ hxa hxb ↦ hxb.1.not_ge hxa
  have hsplit : cdf ν b = cdf ν a + ν.real (Ioc a b) := by
    rw [cdf_eq_real, cdf_eq_real, ← Iic_union_Ioc_eq_Iic hab.le,
      measureReal_union hdisj measurableSet_Ioc]
  linarith

/-- **Constancy of symmetric Hodges–Lehmann quantile means.** For a probability measure `μ`
invariant under `x ↦ 2 * c - x` with `StrictMono (cdf μ)` and `1 ≤ k`,
`quantileHLMean μ k ε 1 = c` for every `ε ∈ (0, 1 / 2]`. -/
theorem quantileHLMean_eq_of_symmetric {μ : Measure ℝ} [IsProbabilityMeasure μ] {c ε : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hμ : μ.map (fun x ↦ 2 * c - x) = μ)
    (hmono : StrictMono (cdf μ)) (hε : ε ∈ Ioc 0 (1 / 2)) :
    quantileHLMean μ k ε 1 = c :=
  quantileAverage_eq_of_symmetric (symmKTupleMeanLaw_map_reflect hk hμ)
    (fun _ hu ↦ upperQuantile_eq_quantile_of_strictMono_cdf
      (strictMono_cdf_symmKTupleMeanLaw hk hmono) hu) hε

/-- On the half-open breakdown interval `(0, 1 / 2]`, any reflection-symmetric family whose upper
and lower interior quantiles coincide has uniform derivative sign at every `α₀ : ℝ` (including
families with bounded support). -/
theorem hasConstantDerivSignOn_quantileAverage_Ioc_of_symmetric {fam : ℝ → Measure ℝ}
    {c : ℝ → ℝ} [∀ α, IsProbabilityMeasure (fam α)]
    (hsym : ∀ α, (fam α).map (fun x ↦ 2 * c α - x) = fam α)
    (hq : ∀ α, ∀ u ∈ Ioo 0 1, (fam α).upperQuantile u = (fam α).quantile u)
    (α₀ : ℝ) :
    HasConstantDerivSignOn (fun ε α ↦ quantileAverage (fam α) ε 1) (Ioc 0 (1 / 2)) α₀ := by
  by_cases hex : ∃ d₀ : ℝ, HasDerivAt c d₀ α₀
  · obtain ⟨d₀, hd₀⟩ := hex
    rcases le_total 0 d₀ with hpos | hneg
    · refine Or.inl fun ε hε d hd ↦ ?_
      have hfun : (fun α ↦ quantileAverage (fam α) ε 1) = c :=
        funext fun α ↦ quantileAverage_eq_of_symmetric (hsym α) (hq α) hε
      rw [hfun] at hd
      exact hd.unique hd₀ ▸ hpos
    · refine Or.inr fun ε hε d hd ↦ ?_
      have hfun : (fun α ↦ quantileAverage (fam α) ε 1) = c :=
        funext fun α ↦ quantileAverage_eq_of_symmetric (hsym α) (hq α) hε
      rw [hfun] at hd
      exact hd.unique hd₀ ▸ hneg
  · push Not at hex
    refine Or.inl fun ε hε d hd ↦ ?_
    have hfun : (fun α ↦ quantileAverage (fam α) ε 1) = c :=
      funext fun α ↦ quantileAverage_eq_of_symmetric (hsym α) (hq α) hε
    rw [hfun] at hd
    exact False.elim (hex d hd)

/-- **Symmetry congruence under unbounded upper support.** If each `fam α` is reflection-symmetric
about `c α`, has `upperQuantile = quantile` on `(0, 1)`, and satisfies `cdf (fam α) x < 1` for all
`x : ℝ`, then `fam` is congruent at every `α₀ : ℝ` on the full interval `[0, 1 / 2]`. -/
theorem isCongruentAt_of_symmetric_of_cdf_lt_one {fam : ℝ → Measure ℝ} {c : ℝ → ℝ}
    [∀ α, IsProbabilityMeasure (fam α)]
    (hsym : ∀ α, (fam α).map (fun x ↦ 2 * c α - x) = fam α)
    (hq : ∀ α, ∀ u ∈ Ioo 0 1, (fam α).upperQuantile u = (fam α).quantile u)
    (htop : ∀ α x, cdf (fam α) x < 1) (α₀ : ℝ) :
    IsCongruentAt fam α₀ := by
  have hzero : (fun α ↦ quantileAverage (fam α) 0 1) = fun _ ↦ 0 :=
    funext fun α ↦ quantileAverage_zero_left_of_cdf_lt_one (htop α) 1
  have hIcc_eq : Icc (0 : ℝ) (1 / (1 + 1)) = Icc 0 (1 / 2) := by norm_num
  rw [isCongruentAt_iff, isGammaCongruentAt_iff, hIcc_eq, hasConstantDerivSignOn_iff]
  rcases hasConstantDerivSignOn_quantileAverage_Ioc_of_symmetric hsym hq α₀ with hpos | hneg
  · refine Or.inl fun ε hε d hd ↦ ?_
    rcases eq_or_lt_of_le hε.1 with rfl | hε0
    · rw [hzero] at hd
      exact hd.unique (hasDerivAt_const α₀ 0) ▸ le_rfl
    · exact hpos ε ⟨hε0, hε.2⟩ d hd
  · refine Or.inr fun ε hε d hd ↦ ?_
    rcases eq_or_lt_of_le hε.1 with rfl | hε0
    · rw [hzero] at hd
      exact hd.unique (hasDerivAt_const α₀ 0) ▸ le_rfl
    · exact hneg ε ⟨hε0, hε.2⟩ d hd

/-- **Symmetry congruence.** Any family of Borel probability measures `fam` reflection-symmetric
about `c α` with `StrictMono (cdf (fam α))` is congruent at every parameter point `α₀ : ℝ`. -/
theorem isCongruentAt_of_symmetric {fam : ℝ → Measure ℝ} {c : ℝ → ℝ}
    [∀ α, IsProbabilityMeasure (fam α)]
    (hsym : ∀ α, (fam α).map (fun x ↦ 2 * c α - x) = fam α)
    (hmono : ∀ α, StrictMono (cdf (fam α))) (α₀ : ℝ) :
    IsCongruentAt fam α₀ :=
  isCongruentAt_of_symmetric_of_cdf_lt_one hsym
    (fun α _ hu ↦ upperQuantile_eq_quantile_of_strictMono_cdf (hmono α) hu)
    (fun α x ↦ (hmono α (lt_add_one x)).trans_le (cdf_le_one (fam α) (x + 1))) α₀

/-- **Symmetry $U$-congruence.** Any family of Borel probability measures `fam`
reflection-symmetric about `c α` with `StrictMono (cdf (fam α))` is $U$-congruent at every
parameter point `α₀ : ℝ`. -/
theorem isUCongruentAt_of_symmetric {fam : ℝ → Measure ℝ} {c : ℝ → ℝ}
    [∀ α, IsProbabilityMeasure (fam α)]
    (hsym : ∀ α, (fam α).map (fun x ↦ 2 * c α - x) = fam α)
    (hmono : ∀ α, StrictMono (cdf (fam α))) (α₀ : ℝ) :
    IsUCongruentAt fam α₀ := by
  rw [isUCongruentAt_iff, isGammaUCongruentAt_iff]
  have hIcc_eq : Icc (0 : ℝ) (1 / (1 + 1)) = Icc 0 (1 / 2) := by norm_num
  rw [hIcc_eq]
  have hzero : ∀ k : ℕ, 1 ≤ k → (fun α ↦ quantileHLMean (fam α) k 0 1) = fun _ ↦ 0 := by
    intro k hk
    ext α
    have hsm := strictMono_cdf_symmKTupleMeanLaw hk (hmono α)
    exact quantileAverage_zero_left_of_cdf_lt_one
      (fun x ↦ (hsm (lt_add_one x)).trans_le (cdf_le_one _ (x + 1))) 1
  by_cases hex : ∃ d₀ : ℝ, HasDerivAt c d₀ α₀
  · obtain ⟨d₀, hd₀⟩ := hex
    rcases le_total 0 d₀ with hpos | hneg
    · refine Or.inl fun k hk ε hε d hd ↦ ?_
      rcases eq_or_lt_of_le hε.1 with rfl | hε0
      · rw [hzero k hk] at hd
        exact hd.unique (hasDerivAt_const α₀ 0) ▸ le_rfl
      · have hfun : (fun α ↦ quantileHLMean (fam α) k ε 1) = c :=
          funext fun α ↦ quantileHLMean_eq_of_symmetric hk (hsym α) (hmono α) ⟨hε0, hε.2⟩
        rw [hfun] at hd
        exact hd.unique hd₀ ▸ hpos
    · refine Or.inr fun k hk ε hε d hd ↦ ?_
      rcases eq_or_lt_of_le hε.1 with rfl | hε0
      · rw [hzero k hk] at hd
        exact hd.unique (hasDerivAt_const α₀ 0) ▸ le_rfl
      · have hfun : (fun α ↦ quantileHLMean (fam α) k ε 1) = c :=
          funext fun α ↦ quantileHLMean_eq_of_symmetric hk (hsym α) (hmono α) ⟨hε0, hε.2⟩
        rw [hfun] at hd
        exact hd.unique hd₀ ▸ hneg
  · push Not at hex
    refine Or.inl fun k hk ε hε d hd ↦ ?_
    rcases eq_or_lt_of_le hε.1 with rfl | hε0
    · rw [hzero k hk] at hd
      exact hd.unique (hasDerivAt_const α₀ 0) ▸ le_rfl
    · have hfun : (fun α ↦ quantileHLMean (fam α) k ε 1) = c :=
        funext fun α ↦ quantileHLMean_eq_of_symmetric hk (hsym α) (hmono α) ⟨hε0, hε.2⟩
      rw [hfun] at hd
      exact False.elim (hex d hd)

end SymmetryCongruence

/-! ### 5. Positive-Definite Location-Scale Congruence and $U$-Congruence -/

section LocationScaleCongruence

/-- Every derivative of `m ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) ε γ` at `m₀` is
nonnegative for any probability measure `ν`, `0 < s`, `0 < γ`, and `ε ∈ [0, 1 / (1 + γ)]`. -/
private lemma deriv_nonneg_locationScale_shift (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (m₀ : ℝ) :
    ∀ ε ∈ Icc 0 (1 / (1 + γ)), ∀ d : ℝ,
      HasDerivAt (fun m ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) ε γ) d m₀ → 0 ≤ d := by
  intro ε hε d hd
  rcases eq_or_lt_of_le hε.1 with rfl | hε0
  · by_cases hne : {y : ℝ | 1 ≤ cdf ν y}.Nonempty
    · have hfun : (fun m ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) 0 γ) =
          fun m ↦ (m + s * ν.quantile 1) / 2 := by
        ext m
        rw [quantileAverage_zero_left, quantile_one_map_affine_pos_of_nonempty hs hne]
      rw [hfun] at hd
      have hd₀ : HasDerivAt (fun m ↦ (m + s * ν.quantile 1) / 2) (1 / 2) m₀ :=
        ((hasDerivAt_id m₀).add_const (s * ν.quantile 1)).div_const 2
      have heq := hd.unique hd₀
      linarith
    · have hfun : (fun m ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) 0 γ) = fun _ ↦ 0 := by
        ext m
        rw [quantileAverage_zero_left, quantile_one_map_affine_pos_of_not_nonempty hs hne,
          zero_div]
      rw [hfun] at hd
      exact hd.unique (hasDerivAt_const m₀ 0) ▸ le_rfl
  · have hfun : (fun m ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) ε γ) =
        fun m ↦ m + s * quantileAverage ν ε γ :=
      funext fun m ↦ quantileAverage_map_affine_pos hs hγ ⟨hε0, hε.2⟩
    rw [hfun] at hd
    have hd₀ : HasDerivAt (fun m ↦ m + s * quantileAverage ν ε γ) 1 m₀ :=
      (hasDerivAt_id m₀).add_const (s * quantileAverage ν ε γ)
    have heq := hd.unique hd₀
    linarith

/-- **Location-shift $\gamma$-congruence.** For any Borel probability measure `ν`, fixed positive
scale `0 < s`, and `0 < γ`, the location family `m ↦ ν.map (fun x ↦ m + s * x)` is
$\gamma$-congruent at every `m₀ : ℝ`. -/
theorem isGammaCongruentAt_locationScale_shift (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (m₀ : ℝ) :
    IsGammaCongruentAt (fun m ↦ ν.map (fun x ↦ m + s * x)) m₀ γ :=
  Or.inl (deriv_nonneg_locationScale_shift ν hs hγ m₀)

/-- **Location-shift $\gamma$-congruence on `Set.univ`.** -/
theorem isGammaCongruentOn_locationScale_shift (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) :
    IsGammaCongruentOn (fun m ↦ ν.map (fun x ↦ m + s * x)) univ γ :=
  fun m₀ _ ↦ isGammaCongruentAt_locationScale_shift ν hs hγ m₀

/-- **Location-shift $\gamma$-$U$-congruence.** For any Borel probability measure `ν`, `0 < s`,
and `0 < γ`, the location family `m ↦ ν.map (fun x ↦ m + s * x)` is $\gamma$-$U$-congruent at
every `m₀ : ℝ`. -/
theorem isGammaUCongruentAt_locationScale_shift (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (m₀ : ℝ) :
    IsGammaUCongruentAt (fun m ↦ ν.map (fun x ↦ m + s * x)) m₀ γ := by
  refine Or.inl fun k hk ε hε d hd ↦ ?_
  have hfun : (fun m ↦ quantileHLMean (ν.map (fun x ↦ m + s * x)) k ε γ) =
      fun m ↦ quantileAverage ((symmKTupleMeanLaw ν k).map (fun x ↦ m + s * x)) ε γ :=
    funext fun m ↦ by rw [quantileHLMean_def, symmKTupleMeanLaw_map_affine hk]
  rw [hfun] at hd
  exact deriv_nonneg_locationScale_shift (symmKTupleMeanLaw ν k) hs hγ m₀ ε hε d hd

/-- Every derivative of `s ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) ε γ` at `s₀ > 0` is
nonnegative when `ν` is a probability measure with `ν (Iio 0) = 0` and `0 < γ`. -/
private lemma deriv_nonneg_locationScale_scale {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (m : ℝ) {s₀ γ : ℝ} (hs₀ : 0 < s₀) (hγ : 0 < γ) :
    ∀ ε ∈ Icc 0 (1 / (1 + γ)), ∀ d : ℝ,
      HasDerivAt (fun s ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) ε γ) d s₀ → 0 ≤ d := by
  intro ε hε d hd
  have hnhds : Ioi (0 : ℝ) ∈ 𝓝 s₀ := Ioi_mem_nhds hs₀
  rcases eq_or_lt_of_le hε.1 with rfl | hε0
  · by_cases hne : {y : ℝ | 1 ≤ cdf ν y}.Nonempty
    · have hev : (fun s ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) 0 γ) =ᶠ[𝓝 s₀]
          fun s ↦ (m + ν.quantile 1 * s) / 2 := by
        filter_upwards [hnhds] with s hs
        rw [quantileAverage_zero_left, quantile_one_map_affine_pos_of_nonempty hs hne, mul_comm]
      have hd₀ : HasDerivAt (fun s ↦ (m + ν.quantile 1 * s) / 2) (ν.quantile 1 / 2) s₀ := by
        simpa [mul_one] using
          (((hasDerivAt_id s₀).const_mul (ν.quantile 1)).const_add m).div_const 2
      have heq := (hd.congr_of_eventuallyEq hev.symm).unique hd₀
      have hq_nonneg := quantile_nonneg_of_measure_Iio_zero hν 1
      linarith
    · have hev : (fun s ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) 0 γ) =ᶠ[𝓝 s₀]
          fun _ ↦ 0 := by
        filter_upwards [hnhds] with s hs
        rw [quantileAverage_zero_left, quantile_one_map_affine_pos_of_not_nonempty hs hne,
          zero_div]
      have heq := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s₀ 0)
      linarith
  · have hev : (fun s ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) ε γ) =ᶠ[𝓝 s₀]
        fun s ↦ m + quantileAverage ν ε γ * s := by
      filter_upwards [hnhds] with s hs
      rw [quantileAverage_map_affine_pos hs hγ ⟨hε0, hε.2⟩, mul_comm]
    have hd₀ : HasDerivAt (fun s ↦ m + quantileAverage ν ε γ * s)
        (quantileAverage ν ε γ) s₀ := by
      simpa [mul_one] using ((hasDerivAt_id s₀).const_mul (quantileAverage ν ε γ)).const_add m
    have heq := (hd.congr_of_eventuallyEq hev.symm).unique hd₀
    exact heq ▸ quantileAverage_nonneg_of_measure_Iio_zero hν ε γ

/-- **Positive-definite location-scale $\gamma$-congruence in scale.** For any Borel probability
measure `ν` supported on `[0, ∞)` (`ν (Iio 0) = 0`), fixed location `m : ℝ`, positive scale
`0 < s₀`, and `0 < γ`, the scale family `s ↦ ν.map (fun x ↦ m + s * x)` is $\gamma$-congruent at
`s₀`. -/
theorem isGammaCongruentAt_locationScale_scale {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (m : ℝ) {s₀ γ : ℝ} (hs₀ : 0 < s₀) (hγ : 0 < γ) :
    IsGammaCongruentAt (fun s ↦ ν.map (fun x ↦ m + s * x)) s₀ γ :=
  Or.inl (deriv_nonneg_locationScale_scale hν m hs₀ hγ)

/-- **Positive-definite location-scale $\gamma$-congruence on `(0, ∞)`.** -/
theorem isGammaCongruentOn_locationScale_scale {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (m : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsGammaCongruentOn (fun s ↦ ν.map (fun x ↦ m + s * x)) (Ioi 0) γ :=
  fun _ hs₀ ↦ isGammaCongruentAt_locationScale_scale hν m hs₀ hγ

/-- **Positive-definite location-scale $\gamma$-$U$-congruence in scale.** For any Borel
probability measure `ν` with `ν (Iio 0) = 0`, fixed `m : ℝ`, `0 < s₀`, and `0 < γ`, the scale
family `s ↦ ν.map (fun x ↦ m + s * x)` is $\gamma$-$U$-congruent at `s₀`. -/
theorem isGammaUCongruentAt_locationScale_scale {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (m : ℝ) {s₀ γ : ℝ} (hs₀ : 0 < s₀) (hγ : 0 < γ) :
    IsGammaUCongruentAt (fun s ↦ ν.map (fun x ↦ m + s * x)) s₀ γ := by
  refine Or.inl fun k hk ε hε d hd ↦ ?_
  have hfun : (fun s ↦ quantileHLMean (ν.map (fun x ↦ m + s * x)) k ε γ) =
      fun s ↦ quantileAverage ((symmKTupleMeanLaw ν k).map (fun x ↦ m + s * x)) ε γ :=
    funext fun s ↦ by rw [quantileHLMean_def, symmKTupleMeanLaw_map_affine hk]
  rw [hfun] at hd
  exact deriv_nonneg_locationScale_scale (symmKTupleMeanLaw_measure_Iio_zero hν k) m hs₀ hγ
    ε hε d hd

end LocationScaleCongruence

/-! ### 6. Concrete Positive Witnesses and Sharpness Counterexample -/

section ConcreteWitnesses

/-- Every real Gaussian measure `gaussianReal m v` (including `v = 0`) is invariant under
reflection `x ↦ 2 * m - x` about its mean `m`. -/
theorem gaussianReal_map_reflect (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).map (fun x ↦ 2 * m - x) = gaussianReal m v := by
  have hrefl : (fun x : ℝ ↦ 2 * m - x) = fun x ↦ 2 * m + (-1) * x := by ext x; ring
  rw [hrefl, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  have hmean : 2 * m + -1 * m = m := by ring
  have hvar : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg (-1)) * v = v := by
    apply NNReal.coe_injective
    simp
  rw [hmean, hvar]

/-- **Gaussian mean $U$-congruence.** For every variance `v : ℝ≥0` (including the Dirac boundary
`v = 0`) and every `m₀ : ℝ`, the location family `m ↦ gaussianReal m v` is $U$-congruent at
`m₀`. -/
theorem isUCongruentAt_gaussianReal_mean (v : ℝ≥0) (m₀ : ℝ) :
    IsUCongruentAt (fun m ↦ gaussianReal m v) m₀ := by
  by_cases hv : v = 0
  · subst hv
    have hshift : (fun m : ℝ ↦ gaussianReal m 0) =
        fun m ↦ (gaussianReal 0 0).map (fun x ↦ m + 1 * x) := by
      ext m : 1
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      simp
    rw [hshift]
    exact isGammaUCongruentAt_locationScale_shift (gaussianReal 0 0) one_pos one_pos m₀
  · exact isUCongruentAt_of_symmetric (fun m ↦ gaussianReal_map_reflect m v)
      (fun m ↦ TauCeti.Probability.strictMono_cdf_gaussianReal m hv) m₀

/-- **Gaussian mean congruence.** For every variance `v : ℝ≥0` and every `m₀ : ℝ`, the location
family `m ↦ gaussianReal m v` is congruent at `m₀`. -/
theorem isCongruentAt_gaussianReal_mean (v : ℝ≥0) (m₀ : ℝ) :
    IsCongruentAt (fun m ↦ gaussianReal m v) m₀ :=
  (isUCongruentAt_gaussianReal_mean v m₀).isCongruentAt

/-- **Gaussian variance $U$-congruence.** For every mean `m : ℝ` and positive variance `0 < v₀`,
the variance family `v ↦ gaussianReal m v.toNNReal` is $U$-congruent at `v₀`. -/
theorem isUCongruentAt_gaussianReal_var (m : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    IsUCongruentAt (fun v : ℝ ↦ gaussianReal m v.toNNReal) v₀ := by
  let posVar (v : ℝ) : ℝ≥0 := (max v (v₀ / 2)).toNNReal
  have hpos : ∀ v : ℝ, posVar v ≠ 0 := fun v ↦
    (Real.toNNReal_pos.mpr (lt_of_lt_of_le (half_pos hv₀) (le_max_right v (v₀ / 2)))).ne'
  have hbase : IsUCongruentAt (fun v : ℝ ↦ gaussianReal m (posVar v)) v₀ :=
    isUCongruentAt_of_symmetric
      (c := fun _ ↦ m)
      (fun _ ↦ gaussianReal_map_reflect m _)
      (fun v ↦ TauCeti.Probability.strictMono_cdf_gaussianReal m (hpos v))
      v₀
  refine hbase.congr_nhds ?_
  filter_upwards [Ioi_mem_nhds (half_lt_self hv₀)] with v hv
  have hmax : max v (v₀ / 2) = v := max_eq_left (mem_Ioi.mp hv).le
  simp [posVar, hmax]

/-- **Gaussian variance congruence.** For every mean `m : ℝ` and positive variance `0 < v₀`, the
variance family `v ↦ gaussianReal m v.toNNReal` is congruent at `v₀`. -/
theorem isCongruentAt_gaussianReal_var (m : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    IsCongruentAt (fun v : ℝ ↦ gaussianReal m v.toNNReal) v₀ :=
  (isUCongruentAt_gaussianReal_var m hv₀).isCongruentAt

/-- The unit-rate exponential measure `expMeasure 1` assigns zero mass to `(-∞, 0)`. -/
theorem expMeasure_one_Iio_zero : (expMeasure 1) (Iio 0) = 0 := by
  have hae := TauCeti.Probability.ae_pos_expMeasure 1
  rw [ae_iff] at hae
  exact measure_mono_null (fun _ hx ↦ not_lt.mpr (mem_Iio.mp hx).le) hae

/-- **Scaled exponential $\gamma$-$U$-congruence.** For every `m : ℝ`, `0 < s₀`, and `0 < γ`, the
location-scale exponential family `s ↦ (expMeasure 1).map (fun x ↦ m + s * x)` is
$\gamma$-$U$-congruent at `s₀`. -/
theorem isGammaUCongruentAt_expMeasure_locationScale (m : ℝ) {s₀ γ : ℝ} (hs₀ : 0 < s₀)
    (hγ : 0 < γ) :
    IsGammaUCongruentAt (fun s ↦ (expMeasure 1).map (fun x ↦ m + s * x)) s₀ γ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact isGammaUCongruentAt_locationScale_scale expMeasure_one_Iio_zero m hs₀ hγ

/-- **Scaled exponential $\gamma$-congruence.** For every `0 < s₀` and `0 < γ`, the scaled
exponential family `s ↦ (expMeasure 1).map (fun x ↦ s * x)` is $\gamma$-congruent at `s₀`. -/
theorem isGammaCongruentAt_expMeasure_scale {s₀ γ : ℝ} (hs₀ : 0 < s₀) (hγ : 0 < γ) :
    IsGammaCongruentAt (fun s ↦ (expMeasure 1).map (fun x ↦ s * x)) s₀ γ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h := isGammaCongruentAt_locationScale_scale expMeasure_one_Iio_zero 0 hs₀ hγ
  simpa only [zero_add] using h

/-- Explicit quantile-average formula for the centered scaled exponential family
`(expMeasure 1).map (fun x ↦ s * (x - 1))` at positive scale `0 < s` and interior level
`ε ∈ (0, 1 / 2]`. -/
theorem quantileAverage_shiftedExpMeasure_scale {s ε : ℝ} (hs : 0 < s)
    (hε : ε ∈ Ioc 0 (1 / 2)) :
    quantileAverage ((expMeasure 1).map (fun x ↦ s * (x - 1))) ε 1 =
      s * (-Real.log (ε * (1 - ε)) / 2 - 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hε_pos : 0 < ε := hε.1
  have h1ε_pos : 0 < 1 - ε := by linarith [hε.2]
  have hε_Ioo : ε ∈ Ioo 0 1 := ⟨hε_pos, by linarith [hε.2]⟩
  have h1ε_Ioo : 1 - ε ∈ Ioo 0 1 := ⟨h1ε_pos, by linarith [hε.1]⟩
  have haff : (fun x : ℝ ↦ s * (x - 1)) = fun x ↦ -s + s * x := by ext x; ring
  have hε_Ioc : ε ∈ Ioc 0 (1 / (1 + 1)) := ⟨hε.1, by linarith [hε.2]⟩
  rw [haff, quantileAverage_map_affine_pos hs one_pos hε_Ioc, quantileAverage_one,
    TauCeti.Probability.quantile_expMeasure one_pos hε_Ioo,
    TauCeti.Probability.quantile_expMeasure one_pos h1ε_Ioo]
  have hsub : 1 - (1 - ε) = ε := by ring
  rw [hsub, div_one, div_one]
  have hlog : Real.log (ε * (1 - ε)) = Real.log ε + Real.log (1 - ε) :=
    Real.log_mul hε_pos.ne' h1ε_pos.ne'
  rw [hlog]
  ring

/-- **Sharpness counterexample for scale congruence without nonnegative support.** The centered
exponential scale family `s ↦ (expMeasure 1).map (fun x ↦ s * (x - 1))` is *not* congruent at
`s = 1`: its median (`ε = 1 / 2`) has strictly negative scale derivative `log 2 - 1 < 0`, whereas
its tail quantile average at `ε = exp (-3)` has strictly positive scale derivative. -/
theorem not_isCongruentAt_shiftedExpMeasure_scale :
    ¬ IsCongruentAt (fun s ↦ (expMeasure 1).map (fun x ↦ s * (x - 1))) 1 := by
  rw [isCongruentAt_iff, isGammaCongruentAt_iff]
  have hnhds : Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds one_pos
  let f : ℝ → ℝ → ℝ :=
    fun ε s ↦ quantileAverage ((expMeasure 1).map (fun x ↦ s * (x - 1))) ε 1
  have hderiv : ∀ ε ∈ Ioc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ f ε s) (-Real.log (ε * (1 - ε)) / 2 - 1) 1 := by
    intro ε hε
    have hev : (fun s ↦ f ε s) =ᶠ[𝓝 (1 : ℝ)]
        fun s ↦ (-Real.log (ε * (1 - ε)) / 2 - 1) * s := by
      filter_upwards [hnhds] with s hs
      dsimp only [f]
      rw [quantileAverage_shiftedExpMeasure_scale hs hε, mul_comm]
    have hd₀ : HasDerivAt (fun s ↦ (-Real.log (ε * (1 - ε)) / 2 - 1) * s)
        (-Real.log (ε * (1 - ε)) / 2 - 1) 1 := by
      simpa [mul_one] using (hasDerivAt_id (1 : ℝ)).const_mul (-Real.log (ε * (1 - ε)) / 2 - 1)
    exact hd₀.congr_of_eventuallyEq hev
  -- Tail level `ε₁ = exp (-3) ∈ (0, 1 / 2]` has strictly positive derivative at `s = 1`.
  let ε₁ : ℝ := Real.exp (-3)
  have h2_lt_exp3 : (2 : ℝ) < Real.exp 3 := by
    have h4 : (3 : ℝ) + 1 < Real.exp 3 := Real.add_one_lt_exp (by norm_num)
    linarith
  have hε₁_pos : 0 < ε₁ := Real.exp_pos (-3)
  have hε₁_lt_half : ε₁ < 1 / 2 := by
    rw [show ε₁ = (Real.exp 3)⁻¹ from Real.exp_neg 3, one_div]
    exact inv_strictAnti₀ (by norm_num) h2_lt_exp3
  have hε₁_Ioc : ε₁ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hε₁_pos, hε₁_lt_half.le⟩
  have hε₁_mem : ε₁ ∈ Icc (0 : ℝ) (1 / (1 + 1)) := ⟨hε₁_pos.le, by linarith⟩
  have hprod_pos : 0 < ε₁ * (1 - ε₁) := mul_pos hε₁_pos (by linarith)
  have hprod_lt : ε₁ * (1 - ε₁) < ε₁ := mul_lt_of_lt_one_right hε₁_pos (by linarith)
  have hlog_lt : Real.log (ε₁ * (1 - ε₁)) < -3 := by
    calc Real.log (ε₁ * (1 - ε₁)) < Real.log ε₁ := Real.log_lt_log hprod_pos hprod_lt
      _ = -3 := Real.log_exp (-3)
  have hd₁_pos : 0 < -Real.log (ε₁ * (1 - ε₁)) / 2 - 1 := by linarith
  -- Median level `ε₂ = 1 / 2 ∈ (0, 1 / 2]` has strictly negative derivative `log 2 - 1 < 0`.
  let ε₂ : ℝ := 1 / 2
  have hε₂_Ioc : ε₂ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hε₂_mem : ε₂ ∈ Icc (0 : ℝ) (1 / (1 + 1)) := ⟨by norm_num, by norm_num⟩
  have h2_lt_exp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hlog2_lt_one : Real.log 2 < 1 := by
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2_lt_exp1
      _ = 1 := Real.log_exp 1
  have hlog_quarter : -Real.log (ε₂ * (1 - ε₂)) / 2 - 1 = Real.log 2 - 1 := by
    have hq : ε₂ * (1 - ε₂) = (2 : ℝ)⁻¹ ^ 2 := by norm_num [ε₂]
    rw [hq, Real.log_pow, Real.log_inv]
    push_cast
    ring
  have hd₂_neg : -Real.log (ε₂ * (1 - ε₂)) / 2 - 1 < 0 := by linarith
  exact not_hasConstantDerivSignOn_of_pos_of_neg hε₁_mem hε₂_mem
    (hderiv ε₁ hε₁_Ioc) (hderiv ε₂ hε₂_Ioc) hd₁_pos hd₂_neg

/-- The centered exponential scale family `s ↦ (expMeasure 1).map (fun x ↦ s * (x - 1))` is also
not $U$-congruent at `s = 1`. -/
theorem not_isUCongruentAt_shiftedExpMeasure_scale :
    ¬ IsUCongruentAt (fun s ↦ (expMeasure 1).map (fun x ↦ s * (x - 1))) 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ (s : ℝ) : IsProbabilityMeasure ((expMeasure 1).map (fun x ↦ s * (x - 1))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact fun hU ↦ not_isCongruentAt_shiftedExpMeasure_scale hU.isCongruentAt

end ConcreteWitnesses

end PaperLib.ProbabilityTheory
