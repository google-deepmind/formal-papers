module

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.InformationTheory.Entropy.GaussianChannel
import PaperLib.InformationTheory.FisherInformation.StamInequality
import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Unconditional Univariate Shannon--Stam Entropy Power Inequality

This module removes the Stein location-score smoothness assumption from the univariate
Shannon--Stam Entropy Power Inequality, introduces the totalized measure-level entropy power
`InformationTheory.measureEntropyPower` on Borel measures on `ℝ`, extends the Entropy Power
Inequality to finite linear combinations of mutually independent square-integrable real random
variables (together with base-`2` logarithmic lower bounds), and establishes closed-form
`L^p` integrability, differential entropy, and entropy-power formulas for
`TauCeti.Probability.uniformMeasure` together with Gaussian equality and non-Gaussian strictness
witnesses, all under standard Lean axioms.

## Main declarations

- `InformationTheory.variance_id_pos_of_diffEntropy_ne_bot`,
  `InformationTheory.klDiv_gaussianReal_variance_ne_top_of_diffEntropy_ne_bot`,
  `InformationTheory.tendsto_toReal_diffEntropy_conv_gaussianReal`:
  unconditional variance positivity, finite Gaussian KL divergence, and right-continuity of
  Gaussian-smoothed differential entropy as noise variance tends to `0⁺` for any square-integrable
  probability measure with `diffEntropy P ≠ ⊥`.
- `InformationTheory.diffEntropy_le_conv_right`,
  `InformationTheory.diffEntropy_le_conv_left`,
  `InformationTheory.diffEntropy_conv_ne_bot_right`,
  `InformationTheory.diffEntropy_conv_ne_bot_left`:
  conditioning monotonicity `diffEntropy ν ≤ diffEntropy (μ ∗ ν)` and
  `diffEntropy μ ≤ diffEntropy (μ ∗ ν)` for square-integrable probability measures on `ℝ`.
- `InformationTheory.linear_diffEntropy_le_conv`,
  `InformationTheory.exp_two_mul_diffEntropy_add_le_conv`,
  `InformationTheory.rpow_two_diffEntropy_div_log_two_add_le_conv`:
  unconditional linearized, natural-base, and base-`2` univariate Shannon--Stam Entropy Power
  Inequalities.
- `InformationTheory.measureEntropyPower`,
  `InformationTheory.measureEntropyPower_gaussianReal`,
  `InformationTheory.measureEntropyPower_le_two_pi_exp_one_mul_variance`,
  `InformationTheory.measureEntropyPower_eq_two_pi_exp_one_mul_variance_iff`,
  `InformationTheory.measureEntropyPower_map_affine`,
  `InformationTheory.measureEntropyPower_add_le_conv`:
  totalized measure-level entropy power, Gaussian maximum-entropy bound and rigidity, exact
  quadratic scaling under all affine maps (including `a = 0`), and unconditional convolution
  superadditivity without `diffEntropy ≠ ⊥` hypotheses.
- `InformationTheory.sum_measureEntropyPower_le_map_sum`,
  `InformationTheory.sum_mul_sq_measureEntropyPower_le_map_sum`,
  `InformationTheory.diffEntropy_map_sum_ne_bot_and_ne_top`,
  `InformationTheory.logb_two_sum_mul_sq_measureEntropyPower_le_map_sum`,
  `InformationTheory.sum_mul_sq_add_measureEntropyPower_le`,
  `InformationTheory.logb_two_sum_mul_sq_add_measureEntropyPower_le`:
  finite weighted-sum Entropy Power Inequalities and base-`2` differential entropy lower bounds
  for mutually independent square-integrable real random variables.
- `InformationTheory.memLp_id_uniformMeasure`,
  `InformationTheory.diffEntropy_uniformMeasure`,
  `InformationTheory.measureEntropyPower_uniformMeasure`,
  `InformationTheory.measureEntropyPower_conv_gaussianReal_eq`,
  `InformationTheory.measureEntropyPower_conv_gaussianReal_zero_one_eq`,
  `InformationTheory.measureEntropyPower_uniformMeasure_neg_one_one_lt`:
  uniform interval `L^p` integrability, closed-form differential entropy and entropy power on
  `TauCeti.Probability.uniformMeasure`, Gaussian convolution equality witness, and strict
  sub-Gaussian entropy-power witness on `(-1, 1]`.

## References

* Son T. Duong, Thanh V. Pham, Chuyen T. Nguyen, Anh T. Pham, *Energy-Efficient Precoding
  Designs for Multi-User Visible Light Communication Systems with Confidential Messages*,
  arXiv:2309.15483 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Unconditional Gaussian smoothing right-continuity and convolution monotonicity -/

/-- Any square-integrable probability measure `P` on `ℝ` with `diffEntropy P ≠ ⊥` has strictly
positive variance `0 < Var[id; P]`. -/
theorem variance_id_pos_of_diffEntropy_ne_bot {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) (hbot : diffEntropy P ≠ ⊥) : 0 < Var[id; P] :=
  (variance_nonneg id P).lt_of_ne' fun h0 ↦ hbot (diffEntropy_of_variance_id_eq_zero h2 h0)

/-- Any square-integrable probability measure `P` on `ℝ` with `diffEntropy P ≠ ⊥` has finite
Kullback--Leibler divergence relative to the moment-matched Gaussian law
`gaussianReal (∫ x, x ∂P) (Var[id; P]).toNNReal`. -/
theorem klDiv_gaussianReal_variance_ne_top_of_diffEntropy_ne_bot {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) (hbot : diffEntropy P ≠ ⊥) :
    klDiv P (gaussianReal (∫ x, x ∂P) (Var[id; P]).toNNReal) ≠ ∞ := by
  have hvar : 0 < Var[id; P] := variance_id_pos_of_diffEntropy_ne_bot h2 hbot
  have hid := diffEntropy_eq_gaussian_sub_klDiv h2 hvar
  intro htop
  rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hid
  exact hbot hid

private lemma tendsto_klDiv_conv_gaussianReal_nhdsGT {P : Measure ℝ} [IsProbabilityMeasure P]
    (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun ε : ℝ ↦
        klDiv (P ∗ gaussianReal 0 ε.toNNReal) (gaussianReal m (v + ε).toNNReal))
      (𝓝[>] 0) (𝓝 (klDiv P (gaussianReal m v.toNNReal))) := by
  have hpair := (tendsto_conv_gaussianReal_nhdsWithin_zero P).prodMk_nhds
    (tendsto_gaussianReal_add_nhdsWithin_zero m hv)
  have hlsc := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (α := ℝ)
  have hdp : ∀ᶠ ε : ℝ in 𝓝[>] 0, klDiv (P ∗ gaussianReal 0 ε.toNNReal)
      (gaussianReal m (v + ε).toNNReal) ≤ klDiv P (gaussianReal m v.toNNReal) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [show gaussianReal m (v + ε).toNNReal =
        gaussianReal m v.toNNReal ∗ gaussianReal 0 ε.toNNReal
      by rw [gaussianReal_conv_gaussianReal, add_zero, Real.toNNReal_add hv hε.le]]
    exact (klDiv_map_le _ _ measurable_add).trans_eq
      (by rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left])
  exact tendsto_order.mpr ⟨fun a ha ↦ hpair.eventually (hlsc.lowerSemicontinuousAt _ a ha),
    fun b hb ↦ hdp.mono fun _ hε ↦ hε.trans_lt hb⟩

private lemma tendsto_half_log_const_add (c b : ℝ) (hc : c ≠ 0) :
    Tendsto (fun u : ℝ ↦ 2⁻¹ * Real.log (c + b * u)) (𝓝[>] 0) (𝓝 (2⁻¹ * Real.log c)) := by
  have hcont : ContinuousAt (fun u : ℝ ↦ 2⁻¹ * Real.log (c + b * u)) 0 := by
    have hne : (c + b * 0 : ℝ) ≠ 0 := by simpa using hc
    fun_prop (disch := exact hne)
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Unconditional right-continuity of Gaussian-smoothed differential entropy at `0⁺`**:
for any square-integrable probability measure `P` on `ℝ` with `diffEntropy P ≠ ⊥`,
`(diffEntropy (P ∗ gaussianReal 0 ε.toNNReal)).toReal → (diffEntropy P).toReal` as `ε → 0⁺`. -/
theorem tendsto_toReal_diffEntropy_conv_gaussianReal {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) (hbot : diffEntropy P ≠ ⊥) :
    Tendsto (fun ε : ℝ ↦ (diffEntropy (P ∗ gaussianReal 0 ε.toNNReal)).toReal)
      (𝓝[>] 0) (𝓝 (diffEntropy P).toReal) := by
  set m := ∫ x, x ∂P
  set σ2 := Var[id; P]
  have hσ2_pos : 0 < σ2 := variance_id_pos_of_diffEntropy_ne_bot h2 hbot
  have hkl_ne := klDiv_gaussianReal_variance_ne_top_of_diffEntropy_ne_bot h2 hbot
  have htend_kl := (ENNReal.continuousAt_toReal hkl_ne).tendsto.comp
    (tendsto_klDiv_conv_gaussianReal_nhdsGT m hσ2_pos.le)
  have htend_log : Tendsto (fun ε : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ2 + ε)))
      (𝓝[>] 0) (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ2))) := by
    simpa [mul_add] using tendsto_half_log_const_add (2 * Real.pi * Real.exp 1 * σ2)
      (2 * Real.pi * Real.exp 1) (by positivity)
  have hid := diffEntropy_eq_gaussian_sub_klDiv h2 hσ2_pos
  rw [← EReal.coe_ennreal_toReal hkl_ne, ← EReal.coe_sub] at hid
  rw [hid, EReal.toReal_coe]
  refine (htend_log.sub htend_kl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
    (toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2 hε).symm

/-- **Convolution monotonicity of differential entropy (right summand)**: for square-integrable
probability measures `μ, ν` on `ℝ`, `diffEntropy ν ≤ diffEntropy (μ ∗ ν)`. -/
theorem diffEntropy_le_conv_right {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    diffEntropy ν ≤ diffEntropy (μ ∗ ν) := by
  rcases eq_or_ne (diffEntropy ν) ⊥ with hbot | hν_bot
  · rw [hbot]; exact bot_le
  have hν_top : diffEntropy ν ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hν2
  have hμν2 : MemLp id 2 (μ ∗ ν) := memLp_id_two_conv hμ2 hν2
  have hμν_top : diffEntropy (μ ∗ ν) ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hμν2
  let κ : Kernel ℝ ℝ := (Kernel.id ×ₖ Kernel.const ℝ ν).map fun p : ℝ × ℝ ↦ p.1 + p.2
  have hκ_mk : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ measurable_add
  have hκ_apply (x : ℝ) : κ x = ν.map (fun y ↦ y + x) := by
    rw [Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.id_apply,
      Kernel.const_apply, Measure.dirac_prod,
      Measure.map_map measurable_add measurable_prodMk_left]
    congr 1; ext y; exact add_comm x y
  have hκ_comp : κ ∘ₘ μ = μ ∗ ν := by
    dsimp only [κ]
    rw [← Measure.map_comp μ _ measurable_add, ← Measure.compProd_eq_comp_prod,
      Measure.compProd_const]
    rfl
  set γ := gaussianReal 0 1
  let g : ℝ → ℝ := fun x ↦ -(diffEntropy ν).toReal +
    2⁻¹ * (∫ y, (x + y) ^ 2 ∂ν) + 2⁻¹ * Real.log (2 * Real.pi)
  have hkl_x (x : ℝ) : klDiv (κ x) γ = ENNReal.ofReal (g x) ∧ 0 ≤ g x := by
    have hkx2 : MemLp id 2 (κ x) := by
      rw [hκ_apply x,
        memLp_map_measure_iff aestronglyMeasurable_id (measurable_add_const x).aemeasurable]
      exact hν2.add (memLp_const x)
    have hbr := klDiv_gaussianReal_eq_neg_diffEntropy_add hkx2 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    simp only [sub_zero, NNReal.coe_one, mul_one] at hbr
    have hent_x : diffEntropy (κ x) = ((diffEntropy ν).toReal : EReal) := by
      rw [hκ_apply x, diffEntropy_map_add_const, EReal.coe_toReal hν_top hν_bot]
    have hsq_x : ∫ z, z ^ 2 ∂(κ x) = ∫ y, (x + y) ^ 2 ∂ν := by
      rw [hκ_apply x, integral_map (measurable_add_const x).aemeasurable
        (continuous_pow 2).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [add_comm])
    rw [hent_x, hsq_x, ← EReal.coe_neg, ← EReal.coe_add] at hbr
    have hfin : klDiv (κ x) γ ≠ ∞ := fun ht ↦ by
      rw [ht, EReal.coe_ennreal_top] at hbr; exact EReal.top_ne_coe _ hbr
    rw [← EReal.coe_ennreal_toReal hfin, EReal.coe_eq_coe_iff] at hbr
    have hbr' : (klDiv (κ x) γ).toReal = g x := by dsimp only [g]; linarith
    exact ⟨by rw [← ENNReal.ofReal_toReal hfin, hbr'], hbr' ▸ ENNReal.toReal_nonneg⟩
  have hsum_sq : Integrable (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 2) (μ.prod ν) := by
    have hsq_conv : Integrable (fun z : ℝ ↦ z ^ 2) (μ ∗ ν) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp hμν2
    rwa [Measure.conv, integrable_map_measure
      (continuous_pow 2).aestronglyMeasurable measurable_add.aemeasurable] at hsq_conv
  have hmid : Integrable (fun x ↦ ∫ y, (x + y) ^ 2 ∂ν) μ := hsum_sq.integral_prod_left
  have hg_int : Integrable g μ :=
    ((integrable_const _).add (hmid.const_mul 2⁻¹)).add (integrable_const _)
  have hg_integral : ∫ x, g x ∂μ = -(diffEntropy ν).toReal +
      2⁻¹ * (∫ z, z ^ 2 ∂(μ ∗ ν)) + 2⁻¹ * Real.log (2 * Real.pi) := by
    have hi12 := integral_add (f := fun _ : ℝ ↦ -(diffEntropy ν).toReal)
      (g := fun x : ℝ ↦ 2⁻¹ * ∫ y, (x + y) ^ 2 ∂ν) (integrable_const _) (hmid.const_mul 2⁻¹)
    have hi123 := integral_add
      (f := fun x : ℝ ↦ -(diffEntropy ν).toReal + 2⁻¹ * ∫ y, (x + y) ^ 2 ∂ν)
      (g := fun _ : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi))
      ((integrable_const _).add (hmid.const_mul 2⁻¹)) (integrable_const _)
    dsimp only [g] at hi12 hi123 ⊢
    rw [hi123, hi12, integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_const_mul, ← integral_prod _ hsum_sq, Measure.conv,
      integral_map measurable_add.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  have hchain := channelMutualInfo_add_klDiv_comp μ κ γ
  have hkl_le : klDiv (μ ∗ ν) γ ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
    have hle1 : klDiv (μ ∗ ν) γ ≤ ∫⁻ x, klDiv (κ x) γ ∂μ := by
      rw [← hκ_comp]; exact le_add_self.trans_eq hchain
    refine hle1.trans_eq ?_
    rw [lintegral_congr fun x ↦ (hkl_x x).1,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun x ↦ (hkl_x x).2)]
  have hkl_fin : klDiv (μ ∗ ν) γ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hbr_conv := klDiv_gaussianReal_eq_neg_diffEntropy_add hμν2 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  simp only [sub_zero, NNReal.coe_one, mul_one] at hbr_conv
  have hμν_bot : diffEntropy (μ ∗ ν) ≠ ⊥ := fun hb ↦ by
    rw [hb, EReal.neg_bot, EReal.top_add_coe] at hbr_conv
    exact hkl_fin (EReal.coe_ennreal_eq_top_iff.mp hbr_conv)
  rw [← EReal.coe_toReal hμν_top hμν_bot, ← EReal.coe_neg, ← EReal.coe_add,
    ← EReal.coe_ennreal_toReal hkl_fin, EReal.coe_eq_coe_iff] at hbr_conv
  have htoReal_le : (klDiv (μ ∗ ν) γ).toReal ≤ ∫ x, g x ∂μ :=
    ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun x ↦ (hkl_x x).2) hkl_le
  rw [hg_integral] at htoReal_le
  rw [← EReal.coe_toReal hν_top hν_bot, ← EReal.coe_toReal hμν_top hμν_bot, EReal.coe_le_coe_iff]
  linarith

/-- **Convolution monotonicity of differential entropy (left summand)**: for square-integrable
probability measures `μ, ν` on `ℝ`, `diffEntropy μ ≤ diffEntropy (μ ∗ ν)`. -/
theorem diffEntropy_le_conv_left {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    diffEntropy μ ≤ diffEntropy (μ ∗ ν) :=
  Measure.conv_comm μ ν ▸ diffEntropy_le_conv_right hν2 hμ2

/-- Convolving on the left with any square-integrable probability measure preserves
`diffEntropy ≠ ⊥`. -/
theorem diffEntropy_conv_ne_bot_right {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hν_bot : diffEntropy ν ≠ ⊥) : diffEntropy (μ ∗ ν) ≠ ⊥ :=
  fun hb ↦ hν_bot (eq_bot_mono (diffEntropy_le_conv_right hμ2 hν2) hb)

/-- Convolving on the right with any square-integrable probability measure preserves
`diffEntropy ≠ ⊥`. -/
theorem diffEntropy_conv_ne_bot_left {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμ_bot : diffEntropy μ ≠ ⊥) : diffEntropy (μ ∗ ν) ≠ ⊥ :=
  fun hb ↦ hμ_bot (eq_bot_mono (diffEntropy_le_conv_left hμ2 hν2) hb)

/-! ### Unconditional 2-fold 1D Shannon--Stam Entropy Power Inequality -/

private lemma conv_gaussianReal_split_aux (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht : 0 < t) :
    (μ ∗ gaussianReal 0 (a * t).toNNReal) ∗ (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal) =
      (μ ∗ ν) ∗ gaussianReal 0 t.toNNReal := by
  set G₁ := gaussianReal 0 (a * t).toNNReal
  set G₂ := gaussianReal 0 ((1 - a) * t).toNNReal
  calc (μ ∗ G₁) ∗ (ν ∗ G₂)
      = μ ∗ (G₁ ∗ (ν ∗ G₂)) := Measure.conv_assoc μ G₁ (ν ∗ G₂)
    _ = μ ∗ ((G₁ ∗ ν) ∗ G₂) := by rw [← Measure.conv_assoc G₁ ν G₂]
    _ = μ ∗ ((ν ∗ G₁) ∗ G₂) := by rw [Measure.conv_comm G₁ ν]
    _ = μ ∗ (ν ∗ (G₁ ∗ G₂)) := by rw [Measure.conv_assoc ν G₁ G₂]
    _ = (μ ∗ ν) ∗ (G₁ ∗ G₂) := (Measure.conv_assoc μ ν (G₁ ∗ G₂)).symm
    _ = (μ ∗ ν) ∗ gaussianReal 0 t.toNNReal := by
        dsimp only [G₁, G₂]
        rw [gaussianReal_conv_gaussianReal, add_zero,
          ← Real.toNNReal_add (mul_pos ha0 ht).le (mul_pos (sub_pos.mpr ha1) ht).le,
          show a * t + (1 - a) * t = t by ring]

private lemma tendsto_klDiv_conv_gaussianReal_scaled_atTop {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ (klDiv (P ∗ gaussianReal 0 (c * t).toNNReal)
        (gaussianReal (∫ x, x ∂P) (Var[id; P] + c * t).toNNReal)).toReal)
      atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun t : ℝ ↦ Var[id; P] / (2 * c * t))
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hct : 0 < c * t := mul_pos hc ht
    have hkl := ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (variance_nonneg id P) (by positivity)) (klDiv_conv_gaussianReal_add_le h2 hct)
    rwa [show 2 * (c * t) = 2 * c * t by ring] at hkl
  · rw [show (fun t : ℝ ↦ Var[id; P] / (2 * c * t)) =
        fun t ↦ (Var[id; P] / (2 * c)) * t⁻¹ from funext fun _ ↦ by ring]
    simpa using tendsto_inv_atTop_zero.const_mul (Var[id; P] / (2 * c))

private lemma tendsto_log_div_add_const_atTop (V c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.log (V / t + c)) atTop (𝓝 (Real.log c)) := by
  have h1 : Tendsto (fun t : ℝ ↦ V / t + c) atTop (𝓝 c) := by
    rw [show (fun t : ℝ ↦ V / t + c) = fun t ↦ V * t⁻¹ + c from funext fun _ ↦ by ring]
    simpa using (tendsto_inv_atTop_zero.const_mul V).add_const c
  exact (Real.continuousAt_log hc.ne').tendsto.comp h1

/-- **Unconditional Linearized Univariate Shannon--Stam Entropy Power Inequality**: for any
square-integrable probability measures `μ, ν` on `ℝ` with `diffEntropy μ ≠ ⊥` and
`diffEntropy ν ≠ ⊥`, and every weight `a ∈ (0, 1)`,
`a * (diffEntropy μ).toReal + (1 - a) * (diffEntropy ν).toReal -
  2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a)) ≤ (diffEntropy (μ ∗ ν)).toReal`. -/
theorem linear_diffEntropy_le_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμ_bot : diffEntropy μ ≠ ⊥) (hν_bot : diffEntropy ν ≠ ⊥)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    a * (diffEntropy μ).toReal + (1 - a) * (diffEntropy ν).toReal -
        2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a)) ≤
      (diffEntropy (μ ∗ ν)).toReal := by
  have hb0 : 0 < 1 - a := sub_pos.mpr ha1
  have hμν2 : MemLp id 2 (μ ∗ ν) := memLp_id_two_conv hμ2 hν2
  have hμν_bot : diffEntropy (μ ∗ ν) ≠ ⊥ := diffEntropy_conv_ne_bot_left hμ2 hν2 hμ_bot
  let φ : ℝ → ℝ := fun t ↦
    (diffEntropy ((μ ∗ ν) ∗ gaussianReal 0 t.toNNReal)).toReal -
      a * (diffEntropy (μ ∗ gaussianReal 0 (a * t).toNNReal)).toReal -
      (1 - a) * (diffEntropy (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal)).toReal
  have hderiv (t : ℝ) (ht : 0 < t) : HasDerivAt φ
      (2⁻¹ * ((locationFisherInfo ((μ ∗ ν) ∗ gaussianReal 0 t.toNNReal)).toReal -
        a ^ 2 * (locationFisherInfo (μ ∗ gaussianReal 0 (a * t).toNNReal)).toReal -
        (1 - a) ^ 2 * (locationFisherInfo (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal)).toReal))
      t := by
    have hdR := hasDerivAt_toReal_diffEntropy_conv_gaussianReal hμν2 ht
    have hdP := ((hasDerivAt_toReal_diffEntropy_conv_gaussianReal hμ2 (mul_pos ha0 ht)).comp t
      (by simpa using (hasDerivAt_id t).const_mul a)).const_mul a
    have hdQ := ((hasDerivAt_toReal_diffEntropy_conv_gaussianReal hν2 (mul_pos hb0 ht)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (1 - a))).const_mul (1 - a)
    exact ((hdR.sub hdP).sub hdQ).congr_deriv (by ring)
  have hanti : AntitoneOn φ (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t (ht : 0 < t) ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hderiv t (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht0 : 0 < t := by rwa [interior_Ioi] at ht
    rw [(hderiv t ht0).deriv]
    have hat : (a * t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos ha0 ht0)).ne'
    have hbt : ((1 - a) * t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos hb0 ht0)).ne'
    have hP := hasLocationScore_gaussianSmoothedScore μ hat
    have hQ := hasLocationScore_gaussianSmoothedScore ν hbt
    have hid := hP.toReal_locationFisherInfo_conv_add_integral_sq hQ
      (hP.conv (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal)) a
    have hsq : 0 ≤ ∫ p, (a * gaussianSmoothedScore μ hat p.1 +
        (1 - a) * gaussianSmoothedScore ν hbt p.2 -
        convLocationScore hP (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal) (p.1 + p.2)) ^ 2
        ∂((μ ∗ gaussianReal 0 (a * t).toNNReal).prod
          (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hle : (locationFisherInfo ((μ ∗ gaussianReal 0 (a * t).toNNReal) ∗
        (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal))).toReal ≤
        a ^ 2 * (locationFisherInfo (μ ∗ gaussianReal 0 (a * t).toNNReal)).toReal +
        (1 - a) ^ 2 *
          (locationFisherInfo (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal)).toReal := by
      linarith
    rw [conv_gaussianReal_split_aux μ ν ha0 ha1 ht0] at hle
    linarith
  have hlim_top :
      Tendsto φ atTop (𝓝 (-(2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a))))) := by
    set Vμν := Var[id; μ ∗ ν]
    set Vμ := Var[id; μ]
    set Vν := Var[id; ν]
    have hVμν_nn : 0 ≤ Vμν := variance_nonneg id (μ ∗ ν)
    have hVμ_nn : 0 ≤ Vμ := variance_nonneg id μ
    have hVν_nn : 0 ≤ Vν := variance_nonneg id ν
    have hlog_lim : Tendsto (fun t : ℝ ↦ 2⁻¹ * (Real.log (Vμν / t + 1) -
        a * Real.log (Vμ / t + a) - (1 - a) * Real.log (Vν / t + (1 - a)))) atTop
        (𝓝 (-(2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a))))) := by
      have h := (((tendsto_log_div_add_const_atTop Vμν 1 one_pos).sub
        ((tendsto_log_div_add_const_atTop Vμ a ha0).const_mul a)).sub
        ((tendsto_log_div_add_const_atTop Vν (1 - a) hb0).const_mul (1 - a))).const_mul (2⁻¹ : ℝ)
      rwa [Real.log_one, show 2⁻¹ * (0 - a * Real.log a - (1 - a) * Real.log (1 - a)) =
        -(2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a))) by ring] at h
    have hklR : Tendsto (fun t : ℝ ↦ (klDiv ((μ ∗ ν) ∗ gaussianReal 0 t.toNNReal)
        (gaussianReal (∫ x, x ∂(μ ∗ ν)) (Vμν + t).toNNReal)).toReal) atTop (𝓝 0) := by
      simpa [one_mul] using tendsto_klDiv_conv_gaussianReal_scaled_atTop hμν2 one_pos
    have hklP := (tendsto_klDiv_conv_gaussianReal_scaled_atTop hμ2 ha0).const_mul a
    have hklQ := (tendsto_klDiv_conv_gaussianReal_scaled_atTop hν2 hb0).const_mul (1 - a)
    have htot := ((hlog_lim.sub hklR).add hklP).add hklQ
    simp only [mul_zero, sub_zero, add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hc_pos : 0 < 2 * π * Real.exp 1 * t := by positivity
    have hR := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv hμν2 ht
    have hP := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv hμ2 (mul_pos ha0 ht)
    have hQ := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv hν2 (mul_pos hb0 ht)
    have hL1 : Real.log (2 * π * Real.exp 1 * (Vμν + t)) =
        Real.log (2 * π * Real.exp 1 * t) + Real.log (Vμν / t + 1) := by
      rw [← Real.log_mul hc_pos.ne' (by positivity)]; congr 1; field_simp [ht.ne']
    have hL2 : Real.log (2 * π * Real.exp 1 * (Vμ + a * t)) =
        Real.log (2 * π * Real.exp 1 * t) + Real.log (Vμ / t + a) := by
      rw [← Real.log_mul hc_pos.ne' (by positivity)]; congr 1; field_simp [ht.ne']
    have hL3 : Real.log (2 * π * Real.exp 1 * (Vν + (1 - a) * t)) =
        Real.log (2 * π * Real.exp 1 * t) + Real.log (Vν / t + (1 - a)) := by
      rw [← Real.log_mul hc_pos.ne' (by positivity)]; congr 1; field_simp [ht.ne']
    dsimp only [φ]; rw [hR, hP, hQ, hL1, hL2, hL3]; ring
  have hlow (ε : ℝ) (hε : 0 < ε) :
      -(2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a))) ≤ φ ε :=
    le_of_tendsto hlim_top ((eventually_ge_atTop ε).mono fun T hT ↦
      hanti hε (hε.trans_le hT) hT)
  have hscale (c : ℝ) (hc : 0 < c) : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_const_mul c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ mul_pos hc ht)
  have hlim_zero : Tendsto φ (𝓝[>] 0)
      (𝓝 ((diffEntropy (μ ∗ ν)).toReal - a * (diffEntropy μ).toReal -
        (1 - a) * (diffEntropy ν).toReal)) :=
    ((tendsto_toReal_diffEntropy_conv_gaussianReal hμν2 hμν_bot).sub
      (((tendsto_toReal_diffEntropy_conv_gaussianReal hμ2 hμ_bot).comp
        (hscale a ha0)).const_mul a)).sub
      (((tendsto_toReal_diffEntropy_conv_gaussianReal hν2 hν_bot).comp
        (hscale (1 - a) hb0)).const_mul (1 - a))
  have hfin := ge_of_tendsto hlim_zero (eventually_nhdsWithin_of_forall hlow)
  linarith

/-- **Unconditional Univariate Shannon--Stam Entropy Power Inequality**: for any square-integrable
probability measures `μ, ν` on `ℝ` with `diffEntropy μ ≠ ⊥` and `diffEntropy ν ≠ ⊥`,
`Real.exp (2 * (diffEntropy μ).toReal) + Real.exp (2 * (diffEntropy ν).toReal) ≤
  Real.exp (2 * (diffEntropy (μ ∗ ν)).toReal)`. -/
theorem exp_two_mul_diffEntropy_add_le_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμ_bot : diffEntropy μ ≠ ⊥) (hν_bot : diffEntropy ν ≠ ⊥) :
    Real.exp (2 * (diffEntropy μ).toReal) + Real.exp (2 * (diffEntropy ν).toReal) ≤
      Real.exp (2 * (diffEntropy (μ ∗ ν)).toReal) := by
  set Nμ : ℝ := Real.exp (2 * (diffEntropy μ).toReal)
  set Nν : ℝ := Real.exp (2 * (diffEntropy ν).toReal)
  have hNμ : 0 < Nμ := Real.exp_pos _
  have hNν : 0 < Nν := Real.exp_pos _
  have hsum : 0 < Nμ + Nν := add_pos hNμ hNν
  set a : ℝ := Nμ / (Nμ + Nν)
  have ha0 : 0 < a := div_pos hNμ hsum
  have ha1 : a < 1 := (div_lt_one hsum).mpr (by linarith)
  have h1a : 1 - a = Nν / (Nμ + Nν) := by dsimp only [a]; field_simp [hsum.ne']; ring
  have hlin := linear_diffEntropy_le_conv hμ2 hν2 hμ_bot hν_bot ha0 ha1
  have hloga : Real.log a = 2 * (diffEntropy μ).toReal - Real.log (Nμ + Nν) := by
    dsimp only [a]; rw [Real.log_div hNμ.ne' hsum.ne', Real.log_exp]
  have hlog1a : Real.log (1 - a) = 2 * (diffEntropy ν).toReal - Real.log (Nμ + Nν) := by
    rw [h1a, Real.log_div hNν.ne' hsum.ne', Real.log_exp]
  rw [hloga, hlog1a] at hlin
  have hlog_le : Real.log (Nμ + Nν) ≤ 2 * (diffEntropy (μ ∗ ν)).toReal := by linarith
  exact (Real.exp_log hsum).symm.trans_le (Real.exp_le_exp.mpr hlog_le)

private lemma two_rpow_two_mul_div_log_two (x : ℝ) :
    (2 : ℝ) ^ (2 * (x / Real.log 2)) = Real.exp (2 * x) := by
  rw [Real.rpow_def_of_pos zero_lt_two]
  congr 1
  field_simp [(Real.log_pos one_lt_two).ne']

/-- **Base-`2` Univariate Shannon--Stam Entropy Power Inequality**: for any square-integrable
probability measures `μ, ν` on `ℝ` with `diffEntropy μ ≠ ⊥` and `diffEntropy ν ≠ ⊥`,
`(2 : ℝ) ^ (2 * ((diffEntropy μ).toReal / Real.log 2)) +
  (2 : ℝ) ^ (2 * ((diffEntropy ν).toReal / Real.log 2)) ≤
  (2 : ℝ) ^ (2 * ((diffEntropy (μ ∗ ν)).toReal / Real.log 2))`. -/
theorem rpow_two_diffEntropy_div_log_two_add_le_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμ_bot : diffEntropy μ ≠ ⊥) (hν_bot : diffEntropy ν ≠ ⊥) :
    (2 : ℝ) ^ (2 * ((diffEntropy μ).toReal / Real.log 2)) +
        (2 : ℝ) ^ (2 * ((diffEntropy ν).toReal / Real.log 2)) ≤
      (2 : ℝ) ^ (2 * ((diffEntropy (μ ∗ ν)).toReal / Real.log 2)) := by
  simp only [two_rpow_two_mul_div_log_two]
  exact exp_two_mul_diffEntropy_add_le_conv hμ2 hν2 hμ_bot hν_bot

/-! ### Measure-level entropy power and finite linear-combination EPI -/

/-- Totalized *entropy power* (up to the conventional `2πe` factor, i.e., `exp(2 h(μ))`) of a
Borel measure `μ` on `ℝ`: equals `Real.exp (2 * (diffEntropy μ).toReal)` when `diffEntropy μ`
is finite (`≠ ⊥` and `≠ ⊤`), and `0` when `diffEntropy μ = ⊥` or `diffEntropy μ = ⊤`. -/
noncomputable def measureEntropyPower (μ : Measure ℝ) : ℝ :=
  if diffEntropy μ = ⊥ ∨ diffEntropy μ = ⊤ then 0 else Real.exp (2 * (diffEntropy μ).toReal)

theorem measureEntropyPower_def (μ : Measure ℝ) : measureEntropyPower μ =
    if diffEntropy μ = ⊥ ∨ diffEntropy μ = ⊤ then 0 else Real.exp (2 * (diffEntropy μ).toReal) :=
  by rfl

theorem measureEntropyPower_of_eq_bot {μ : Measure ℝ} (hb : diffEntropy μ = ⊥) :
    measureEntropyPower μ = 0 := by
  rw [measureEntropyPower_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hb) h]

theorem measureEntropyPower_of_eq_top {μ : Measure ℝ} (ht : diffEntropy μ = ⊤) :
    measureEntropyPower μ = 0 := by
  rw [measureEntropyPower_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ht) h]

theorem measureEntropyPower_of_ne_bot_ne_top {μ : Measure ℝ} (hb : diffEntropy μ ≠ ⊥)
    (ht : diffEntropy μ ≠ ⊤) :
    measureEntropyPower μ = Real.exp (2 * (diffEntropy μ).toReal) := by
  rw [measureEntropyPower_def, ite_eq_right_iff.mpr]
  rintro (h | h); exacts [absurd h hb, absurd h ht]

@[simp, grind =] theorem measureEntropyPower_zero : measureEntropyPower 0 = 1 := by
  simp [measureEntropyPower_def]

@[simp, grind =] theorem measureEntropyPower_dirac (x : ℝ) :
    measureEntropyPower (Measure.dirac x) = 0 := by simp [measureEntropyPower_def]

/-- `measureEntropyPower μ` is nonnegative for every Borel measure `μ` on `ℝ`. -/
theorem measureEntropyPower_nonneg (μ : Measure ℝ) : 0 ≤ measureEntropyPower μ := by
  rw [measureEntropyPower_def]; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]

theorem measureEntropyPower_eq_zero_iff {μ : Measure ℝ} :
    measureEntropyPower μ = 0 ↔ diffEntropy μ = ⊥ ∨ diffEntropy μ = ⊤ := by
  rw [measureEntropyPower_def]; split_ifs with h
  exacts [iff_of_true rfl h, iff_of_false (Real.exp_ne_zero _) h]

/-- `measureEntropyPower μ` is strictly positive if and only if `diffEntropy μ` is finite. -/
theorem measureEntropyPower_pos_iff {μ : Measure ℝ} :
    0 < measureEntropyPower μ ↔ diffEntropy μ ≠ ⊥ ∧ diffEntropy μ ≠ ⊤ := by
  rw [(measureEntropyPower_nonneg μ).lt_iff_ne', ne_eq, measureEntropyPower_eq_zero_iff, not_or]

theorem log_measureEntropyPower {μ : Measure ℝ} (hb : diffEntropy μ ≠ ⊥)
    (ht : diffEntropy μ ≠ ⊤) :
    Real.log (measureEntropyPower μ) = 2 * (diffEntropy μ).toReal := by
  rw [measureEntropyPower_of_ne_bot_ne_top hb ht, Real.log_exp]

theorem logb_two_measureEntropyPower {μ : Measure ℝ} (hb : diffEntropy μ ≠ ⊥)
    (ht : diffEntropy μ ≠ ⊤) :
    2⁻¹ * Real.logb 2 (measureEntropyPower μ) = (diffEntropy μ).toReal / Real.log 2 := by
  rw [Real.logb, log_measureEntropyPower hb ht]; ring

theorem measureEntropyPower_eq_rpow_two_div_log_two {μ : Measure ℝ} (hb : diffEntropy μ ≠ ⊥)
    (ht : diffEntropy μ ≠ ⊤) :
    measureEntropyPower μ = (2 : ℝ) ^ (2 * ((diffEntropy μ).toReal / Real.log 2)) := by
  rw [measureEntropyPower_of_ne_bot_ne_top hb ht, two_rpow_two_mul_div_log_two]

/-- Closed-form entropy power of `gaussianReal m v` for all `v : ℝ≥0` (including `v = 0`). -/
@[simp, grind =] theorem measureEntropyPower_gaussianReal (m : ℝ) (v : ℝ≥0) :
    measureEntropyPower (gaussianReal m v) = 2 * Real.pi * Real.exp 1 * (v : ℝ) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hent := diffEntropy_gaussianReal m hv
    rw [measureEntropyPower_of_ne_bot_ne_top (hent ▸ EReal.coe_ne_bot _)
      (hent ▸ EReal.coe_ne_top _), hent, EReal.toReal_coe,
      show 2 * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ))) =
        Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) by ring, Real.exp_log (by positivity)]

/-- **Gaussian maximum-entropy bound in entropy-power form**: for every square-integrable
probability measure `P` on `ℝ`, `measureEntropyPower P ≤ 2 * π * e * Var[id; P]`. -/
theorem measureEntropyPower_le_two_pi_exp_one_mul_variance {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) :
    measureEntropyPower P ≤ 2 * Real.pi * Real.exp 1 * Var[id; P] := by
  rcases eq_or_ne (diffEntropy P) ⊥ with hb | hbot
  · rw [measureEntropyPower_of_eq_bot hb]; have := variance_nonneg id P; positivity
  · have htop : diffEntropy P ≠ ⊤ := diffEntropy_ne_top_of_memLp_two h2
    have hvar : 0 < Var[id; P] := variance_id_pos_of_diffEntropy_ne_bot h2 hbot
    have hle := diffEntropy_le_of_variance_le h2 hvar le_rfl
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hle
    rw [measureEntropyPower_of_ne_bot_ne_top hbot htop,
      ← Real.exp_log (by positivity : 0 < 2 * Real.pi * Real.exp 1 * Var[id; P])]
    exact Real.exp_le_exp.mpr (by linarith)

/-- **Gaussian rigidity for `measureEntropyPower`**: among square-integrable probability measures
`P` on `ℝ`, equality `measureEntropyPower P = 2 * π * e * Var[id; P]` holds if and only if
`P = gaussianReal (∫ x, x ∂P) (Var[id; P]).toNNReal` (including the degenerate `Var = 0` case). -/
theorem measureEntropyPower_eq_two_pi_exp_one_mul_variance_iff {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) :
    measureEntropyPower P = 2 * Real.pi * Real.exp 1 * Var[id; P] ↔
      P = gaussianReal (∫ x, x ∂P) (Var[id; P]).toNNReal := by
  rcases (variance_nonneg id P).eq_or_lt with hvar0 | hvar_pos
  · have hdir := eq_dirac_of_variance_id_eq_zero h2 hvar0.symm
    rw [← hvar0, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var]
    exact ⟨fun _ ↦ hdir, fun _ ↦ by rw [hdir, measureEntropyPower_dirac]⟩
  · refine ⟨fun heq ↦ ?_, fun hP ↦ ?_⟩
    · obtain ⟨hbot, htop⟩ := measureEntropyPower_pos_iff.mp (by rw [heq]; positivity)
      rw [measureEntropyPower_of_ne_bot_ne_top hbot htop] at heq
      have hlog := congrArg Real.log heq; rw [Real.log_exp] at hlog
      have hent : diffEntropy P =
          ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; P]) : ℝ) : EReal) := by
        rw [← EReal.coe_toReal htop hbot, EReal.coe_eq_coe_iff]; linarith
      exact (diffEntropy_eq_iff_gaussianReal h2 hvar_pos le_rfl).mp hent
    · conv_lhs => rw [hP]
      rw [measureEntropyPower_gaussianReal, Real.coe_toNNReal _ hvar_pos.le]

/-- **Exact quadratic scaling of `measureEntropyPower` under all affine maps**: for every
probability measure `μ` on `ℝ` and all `a, b : ℝ` (including `a = 0`),
`measureEntropyPower (μ.map fun x ↦ a * x + b) = a ^ 2 * measureEntropyPower μ`. -/
theorem measureEntropyPower_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] (a b : ℝ) :
    measureEntropyPower (μ.map fun x ↦ a * x + b) = a ^ 2 * measureEntropyPower μ := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hconst : (fun x : ℝ ↦ (0 : ℝ) * x + b) = fun _ ↦ b := funext fun _ ↦ by ring
    rw [hconst, Measure.map_const, measure_univ, one_smul, measureEntropyPower_dirac, sq,
      zero_mul, zero_mul]
  · have haff := diffEntropy_map_affine (μ := μ) ha b
    rcases eq_or_ne (diffEntropy μ) ⊥ with hb_bot | hb_nbot
    · rw [hb_bot, EReal.bot_add] at haff
      rw [measureEntropyPower_of_eq_bot haff, measureEntropyPower_of_eq_bot hb_bot, mul_zero]
    rcases eq_or_ne (diffEntropy μ) ⊤ with ht_top | ht_ntop
    · rw [ht_top, EReal.top_add_coe] at haff
      rw [measureEntropyPower_of_eq_top haff, measureEntropyPower_of_eq_top ht_top, mul_zero]
    rw [← EReal.coe_toReal ht_ntop hb_nbot, ← EReal.coe_add] at haff
    rw [measureEntropyPower_of_ne_bot_ne_top (haff ▸ EReal.coe_ne_bot _)
      (haff ▸ EReal.coe_ne_top _), measureEntropyPower_of_ne_bot_ne_top hb_nbot ht_ntop, haff,
      EReal.toReal_coe, mul_add, Real.exp_add, mul_comm (Real.exp _),
      show (2 : ℝ) * Real.log |a| = (2 : ℕ) * Real.log |a| by norm_num,
      exp_natCast_mul, Real.exp_log (abs_pos.mpr ha), sq_abs]

@[simp] theorem measureEntropyPower_map_add_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (b : ℝ) : measureEntropyPower (μ.map fun x ↦ x + b) = measureEntropyPower μ := by
  simpa using measureEntropyPower_map_affine (μ := μ) 1 b

theorem measureEntropyPower_map_const_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] (a : ℝ) :
    measureEntropyPower (μ.map fun x ↦ a * x) = a ^ 2 * measureEntropyPower μ := by
  simpa using measureEntropyPower_map_affine (μ := μ) a 0

@[simp, grind =] theorem measureEntropyPower_map_neg {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    measureEntropyPower (μ.map fun x ↦ -x) = measureEntropyPower μ := by
  simpa using measureEntropyPower_map_const_mul (μ := μ) (-1)

/-- **Unconditional convolution superadditivity of `measureEntropyPower`**: for ANY
square-integrable probability measures `μ, ν` on `ℝ` (even when `diffEntropy` is `⊥`),
`measureEntropyPower μ + measureEntropyPower ν ≤ measureEntropyPower (μ ∗ ν)`. -/
theorem measureEntropyPower_add_le_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    measureEntropyPower μ + measureEntropyPower ν ≤ measureEntropyPower (μ ∗ ν) := by
  have hμ_top : diffEntropy μ ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hμ2
  have hν_top : diffEntropy ν ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hν2
  have hμν2 : MemLp id 2 (μ ∗ ν) := memLp_id_two_conv hμ2 hν2
  have hμν_top : diffEntropy (μ ∗ ν) ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hμν2
  rcases eq_or_ne (diffEntropy μ) ⊥ with hμ_bot | hμ_nbot
  · rw [measureEntropyPower_of_eq_bot hμ_bot, zero_add]
    rcases eq_or_ne (diffEntropy ν) ⊥ with hν_bot | hν_nbot
    · rw [measureEntropyPower_of_eq_bot hν_bot]; exact measureEntropyPower_nonneg _
    · have hμν_nbot := diffEntropy_conv_ne_bot_right hμ2 hν2 hν_nbot
      have hle := diffEntropy_le_conv_right hμ2 hν2
      rw [← EReal.coe_toReal hν_top hν_nbot, ← EReal.coe_toReal hμν_top hμν_nbot,
        EReal.coe_le_coe_iff] at hle
      rw [measureEntropyPower_of_ne_bot_ne_top hν_nbot hν_top,
        measureEntropyPower_of_ne_bot_ne_top hμν_nbot hμν_top]
      exact Real.exp_le_exp.mpr (by linarith)
  · rcases eq_or_ne (diffEntropy ν) ⊥ with hν_bot | hν_nbot
    · rw [measureEntropyPower_of_eq_bot hν_bot, add_zero]
      have hμν_nbot := diffEntropy_conv_ne_bot_left hμ2 hν2 hμ_nbot
      have hle := diffEntropy_le_conv_left hμ2 hν2
      rw [← EReal.coe_toReal hμ_top hμ_nbot, ← EReal.coe_toReal hμν_top hμν_nbot,
        EReal.coe_le_coe_iff] at hle
      rw [measureEntropyPower_of_ne_bot_ne_top hμ_nbot hμ_top,
        measureEntropyPower_of_ne_bot_ne_top hμν_nbot hμν_top]
      exact Real.exp_le_exp.mpr (by linarith)
    · have hμν_nbot := diffEntropy_conv_ne_bot_left hμ2 hν2 hμ_nbot
      rw [measureEntropyPower_of_ne_bot_ne_top hμ_nbot hμ_top,
        measureEntropyPower_of_ne_bot_ne_top hν_nbot hν_top,
        measureEntropyPower_of_ne_bot_ne_top hμν_nbot hμν_top]
      exact exp_two_mul_diffEntropy_add_le_conv hμ2 hν2 hμ_nbot hν_nbot

private lemma map_add_eq_conv_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hUV : IndepFun U V P) (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) : P.map (fun ω ↦ U ω + V ω) = (P.map U) ∗ (P.map V) := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hU hV).mp hUV
  rw [Measure.conv, ← hprod,
    AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hU.prodMk hV)]
  rfl

private lemma memLp_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hsplit : (fun ω ↦ ∑ i ∈ insert a s', f i ω) = fun ω ↦ f a ω + ∑ i ∈ s', f i ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsplit]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Finite-sum Entropy Power Inequality**: for any family `X : ι → Ω → ℝ` of mutually
independent real random variables that are square-integrable on `s : Finset ι`,
`∑ i ∈ s, measureEntropyPower (P.map (X i)) ≤
  measureEntropyPower (P.map (fun ω ↦ ∑ i ∈ s, X i ω))`. -/
theorem sum_measureEntropyPower_le_map_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (h_mem : ∀ i ∈ s, MemLp (X i) 2 P) :
    ∑ i ∈ s, measureEntropyPower (P.map (X i)) ≤
      measureEntropyPower (P.map (fun ω ↦ ∑ i ∈ s, X i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s' ha ih =>
    have h_mem_a : MemLp (X a) 2 P := h_mem a (Finset.mem_insert_self a s')
    have h_mem_s' : ∀ i ∈ s', MemLp (X i) 2 P :=
      fun i hi ↦ h_mem i (Finset.mem_insert_of_mem hi)
    have h_mem_sum' : MemLp (fun ω ↦ ∑ i ∈ s', X i ω) 2 P := memLp_finset_sum_real s' h_mem_s'
    let t : Finset ι := insert a s'
    let a' : t := ⟨a, Finset.mem_insert_self a s'⟩
    let S' : Finset t := Finset.univ.erase a'
    have hsum_eq : (∑ j ∈ S', t.restrict X j) = fun ω ↦ ∑ i ∈ s', X i ω := by
      ext ω
      rw [Finset.sum_apply]
      have h1 := Finset.add_sum_erase (Finset.univ : Finset t) (fun j : t ↦ X j.val ω)
        (Finset.mem_univ a')
      rw [Finset.sum_coe_sort t (fun i ↦ X i ω), Finset.sum_insert ha] at h1
      exact add_left_cancel h1
    have hind_pair : IndepFun (X a) (fun ω ↦ ∑ i ∈ s', X i ω) P := by
      have h0 := (h_indep.restrict t).indepFun_finsetSum_of_notMem₀
        (fun j ↦ (h_mem j.val j.property).aemeasurable) (Finset.notMem_erase a' Finset.univ)
      rw [hsum_eq] at h0
      exact h0.symm
    have hmap_conv : P.map (fun ω ↦ ∑ i ∈ insert a s', X i ω) =
        (P.map (X a)) ∗ (P.map (fun ω ↦ ∑ i ∈ s', X i ω)) := by
      have hsplit : (fun ω ↦ ∑ i ∈ insert a s', X i ω) =
          fun ω ↦ X a ω + ∑ i ∈ s', X i ω := funext fun ω ↦ Finset.sum_insert ha
      rw [hsplit]
      exact map_add_eq_conv_of_indepFun hind_pair h_mem_a.aemeasurable h_mem_sum'.aemeasurable
    have hprob_a : IsProbabilityMeasure (P.map (X a)) :=
      (Measure.isProbabilityMeasure_map_iff h_mem_a.aemeasurable).mpr inferInstance
    have hprob_sum' : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i ∈ s', X i ω)) :=
      (Measure.isProbabilityMeasure_map_iff h_mem_sum'.aemeasurable).mpr inferInstance
    have hXa2 : MemLp id 2 (P.map (X a)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id h_mem_a.aemeasurable).mpr h_mem_a
    have hsum2 : MemLp id 2 (P.map (fun ω ↦ ∑ i ∈ s', X i ω)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id h_mem_sum'.aemeasurable).mpr h_mem_sum'
    rw [Finset.sum_insert ha, hmap_conv]
    calc measureEntropyPower (P.map (X a)) + ∑ i ∈ s', measureEntropyPower (P.map (X i))
        ≤ measureEntropyPower (P.map (X a)) +
            measureEntropyPower (P.map (fun ω ↦ ∑ i ∈ s', X i ω)) := by
          gcongr; exact ih h_mem_s'
      _ ≤ measureEntropyPower ((P.map (X a)) ∗ (P.map (fun ω ↦ ∑ i ∈ s', X i ω))) :=
          measureEntropyPower_add_le_conv hXa2 hsum2

/-- **Weighted finite-sum Entropy Power Inequality**: for mutually independent real random
variables `X : ι → Ω → ℝ` that are square-integrable on `s : Finset ι` and real weights
`α : ι → ℝ`,
`∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i)) ≤
  measureEntropyPower (P.map (fun ω ↦ ∑ i ∈ s, α i * X i ω))`. -/
theorem sum_mul_sq_measureEntropyPower_le_map_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_mem : ∀ i ∈ s, MemLp (X i) 2 P) (α : ι → ℝ) :
    ∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i)) ≤
      measureEntropyPower (P.map (fun ω ↦ ∑ i ∈ s, α i * X i ω)) := by
  have hind_α : iIndepFun (fun i ω ↦ α i * X i ω) P :=
    Kernel.iIndepFun.comp h_indep (fun i x ↦ α i * x) (fun i ↦ measurable_const_mul (α i))
  have hmem_α : ∀ i ∈ s, MemLp (fun ω ↦ α i * X i ω) 2 P :=
    fun i hi ↦ (h_mem i hi).const_mul (α i)
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans_le
    (sum_measureEntropyPower_le_map_sum s hind_α hmem_α)
  have hprob_i : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (h_mem i hi).aemeasurable).mpr inferInstance
  rw [← measureEntropyPower_map_const_mul (α i),
    AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (α i)).aemeasurable
      (h_mem i hi).aemeasurable]
  rfl

/-- If at least one active summand `i₀ ∈ s` (`α i₀ ≠ 0`) has `diffEntropy (P.map (X i₀)) ≠ ⊥`,
then `P.map (fun ω ↦ ∑ i ∈ s, α i * X i ω)` has finite differential entropy (`≠ ⊥` and `≠ ⊤`). -/
theorem diffEntropy_map_sum_ne_bot_and_ne_top {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (h_mem : ∀ i ∈ s, MemLp (X i) 2 P) (α : ι → ℝ)
    (h_act : ∃ i₀ ∈ s, α i₀ ≠ 0 ∧ diffEntropy (P.map (X i₀)) ≠ ⊥) :
    diffEntropy (P.map (fun ω ↦ ∑ i ∈ s, α i * X i ω)) ≠ ⊥ ∧
      diffEntropy (P.map (fun ω ↦ ∑ i ∈ s, α i * X i ω)) ≠ ⊤ := by
  obtain ⟨i₀, hi₀, hα₀, hbot₀⟩ := h_act
  have hprob_i₀ : IsProbabilityMeasure (P.map (X i₀)) :=
    (Measure.isProbabilityMeasure_map_iff (h_mem i₀ hi₀).aemeasurable).mpr inferInstance
  have hXi₀2 : MemLp id 2 (P.map (X i₀)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (h_mem i₀ hi₀).aemeasurable).mpr (h_mem i₀ hi₀)
  have htop₀ : diffEntropy (P.map (X i₀)) ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hXi₀2
  have hterm_pos : 0 < (α i₀) ^ 2 * measureEntropyPower (P.map (X i₀)) :=
    mul_pos (sq_pos_of_ne_zero hα₀) (measureEntropyPower_pos_iff.mpr ⟨hbot₀, htop₀⟩)
  have hle_sum : (α i₀) ^ 2 * measureEntropyPower (P.map (X i₀)) ≤
      ∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i)) :=
    Finset.single_le_sum (f := fun i ↦ (α i) ^ 2 * measureEntropyPower (P.map (X i)))
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (measureEntropyPower_nonneg _)) hi₀
  exact measureEntropyPower_pos_iff.mp
    ((hterm_pos.trans_le hle_sum).trans_le (sum_mul_sq_measureEntropyPower_le_map_sum s h_indep
      h_mem α))

/-- **Base-`2` logarithmic Entropy Power Inequality for weighted finite sums**: when at least one
`i₀ ∈ s` has `α i₀ ≠ 0` and `diffEntropy (P.map (X i₀)) ≠ ⊥`,
`2⁻¹ * Real.logb 2 (∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i))) ≤
  (diffEntropy (P.map (fun ω ↦ ∑ i ∈ s, α i * X i ω))).toReal / Real.log 2`. -/
theorem logb_two_sum_mul_sq_measureEntropyPower_le_map_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_mem : ∀ i ∈ s, MemLp (X i) 2 P) (α : ι → ℝ)
    (h_act : ∃ i₀ ∈ s, α i₀ ≠ 0 ∧ diffEntropy (P.map (X i₀)) ≠ ⊥) :
    2⁻¹ * Real.logb 2 (∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i))) ≤
      (diffEntropy (P.map (fun ω ↦ ∑ i ∈ s, α i * X i ω))).toReal / Real.log 2 := by
  obtain ⟨hbot_sum, htop_sum⟩ := diffEntropy_map_sum_ne_bot_and_ne_top s h_indep h_mem α h_act
  obtain ⟨i₀, hi₀, hα₀, hbot₀⟩ := h_act
  have hprob_i₀ : IsProbabilityMeasure (P.map (X i₀)) :=
    (Measure.isProbabilityMeasure_map_iff (h_mem i₀ hi₀).aemeasurable).mpr inferInstance
  have hXi₀2 : MemLp id 2 (P.map (X i₀)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (h_mem i₀ hi₀).aemeasurable).mpr (h_mem i₀ hi₀)
  have hle_sum : (α i₀) ^ 2 * measureEntropyPower (P.map (X i₀)) ≤
      ∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i)) :=
    Finset.single_le_sum (f := fun i ↦ (α i) ^ 2 * measureEntropyPower (P.map (X i)))
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (measureEntropyPower_nonneg _)) hi₀
  have hsum_pos : 0 < ∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i)) :=
    (mul_pos (sq_pos_of_ne_zero hα₀) (measureEntropyPower_pos_iff.mpr
      ⟨hbot₀, diffEntropy_ne_top_of_memLp_two hXi₀2⟩)).trans_le hle_sum
  rw [← logb_two_measureEntropyPower hbot_sum htop_sum]
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two hsum_pos
    (sum_mul_sq_measureEntropyPower_le_map_sum s h_indep h_mem α)) (by positivity)

/-- **Weighted finite-sum plus independent noise Entropy Power Inequality**: for mutually
independent `X : ι → Ω → ℝ` square-integrable on `s` and an independent square-integrable
noise `Z : Ω → ℝ` (`IndepFun (fun ω ↦ ∑ i ∈ s, α i * X i ω) Z P`),
`(∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i))) + measureEntropyPower (P.map Z) ≤
  measureEntropyPower (P.map (fun ω ↦ (∑ i ∈ s, α i * X i ω) + Z ω))`. -/
theorem sum_mul_sq_add_measureEntropyPower_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ} {Z : Ω → ℝ}
    (h_indep : iIndepFun X P) (h_mem : ∀ i ∈ s, MemLp (X i) 2 P) (α : ι → ℝ)
    (hZ2 : MemLp Z 2 P) (hZ_indep : IndepFun (fun ω ↦ ∑ i ∈ s, α i * X i ω) Z P) :
    (∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i))) + measureEntropyPower (P.map Z) ≤
      measureEntropyPower (P.map (fun ω ↦ (∑ i ∈ s, α i * X i ω) + Z ω)) := by
  have hS_mem : MemLp (fun ω ↦ ∑ i ∈ s, α i * X i ω) 2 P :=
    memLp_finset_sum_real s fun i hi ↦ (h_mem i hi).const_mul (α i)
  have hprob_S : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i ∈ s, α i * X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hS_mem.aemeasurable).mpr inferInstance
  have hprob_Z : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ2.aemeasurable).mpr inferInstance
  have hS2 : MemLp id 2 (P.map (fun ω ↦ ∑ i ∈ s, α i * X i ω)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hS_mem.aemeasurable).mpr hS_mem
  have hZm2 : MemLp id 2 (P.map Z) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hZ2.aemeasurable).mpr hZ2
  rw [map_add_eq_conv_of_indepFun hZ_indep hS_mem.aemeasurable hZ2.aemeasurable]
  calc (∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i))) + measureEntropyPower (P.map Z)
      ≤ measureEntropyPower (P.map (fun ω ↦ ∑ i ∈ s, α i * X i ω)) +
          measureEntropyPower (P.map Z) := by
        gcongr; exact sum_mul_sq_measureEntropyPower_le_map_sum s h_indep h_mem α
    _ ≤ measureEntropyPower ((P.map (fun ω ↦ ∑ i ∈ s, α i * X i ω)) ∗ (P.map Z)) :=
        measureEntropyPower_add_le_conv hS2 hZm2

/-- **Base-`2` logarithmic Entropy Power Inequality for weighted finite sums with independent
noise**: when `diffEntropy (P.map Z) ≠ ⊥` (holding for ALL weights `α : ι → ℝ`, even `α ≡ 0`),
`diffEntropy (P.map (fun ω ↦ (∑ i ∈ s, α i * X i ω) + Z ω))` is finite and
`2⁻¹ * Real.logb 2 ((∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i))) +
    measureEntropyPower (P.map Z)) ≤
  (diffEntropy (P.map (fun ω ↦ (∑ i ∈ s, α i * X i ω) + Z ω))).toReal / Real.log 2`. -/
theorem logb_two_sum_mul_sq_add_measureEntropyPower_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ} {Z : Ω → ℝ}
    (h_indep : iIndepFun X P) (h_mem : ∀ i ∈ s, MemLp (X i) 2 P) (α : ι → ℝ)
    (hZ2 : MemLp Z 2 P) (hZ_bot : diffEntropy (P.map Z) ≠ ⊥)
    (hZ_indep : IndepFun (fun ω ↦ ∑ i ∈ s, α i * X i ω) Z P) :
    diffEntropy (P.map (fun ω ↦ (∑ i ∈ s, α i * X i ω) + Z ω)) ≠ ⊥ ∧
      diffEntropy (P.map (fun ω ↦ (∑ i ∈ s, α i * X i ω) + Z ω)) ≠ ⊤ ∧
      2⁻¹ * Real.logb 2 ((∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i))) +
          measureEntropyPower (P.map Z)) ≤
        (diffEntropy (P.map (fun ω ↦ (∑ i ∈ s, α i * X i ω) + Z ω))).toReal / Real.log 2 := by
  have hprob_Z : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ2.aemeasurable).mpr inferInstance
  have hZm2 : MemLp id 2 (P.map Z) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hZ2.aemeasurable).mpr hZ2
  have hZ_pos : 0 < measureEntropyPower (P.map Z) :=
    measureEntropyPower_pos_iff.mpr ⟨hZ_bot, diffEntropy_ne_top_of_memLp_two hZm2⟩
  have hsum_nn : 0 ≤ ∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i)) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (measureEntropyPower_nonneg _)
  have hlhs_pos :
      0 < (∑ i ∈ s, (α i) ^ 2 * measureEntropyPower (P.map (X i))) +
        measureEntropyPower (P.map Z) :=
    add_pos_of_nonneg_of_pos hsum_nn hZ_pos
  have hepi := sum_mul_sq_add_measureEntropyPower_le s h_indep h_mem α hZ2 hZ_indep
  obtain ⟨hbot_Y, htop_Y⟩ := measureEntropyPower_pos_iff.mp (hlhs_pos.trans_le hepi)
  refine ⟨hbot_Y, htop_Y, ?_⟩
  rw [← logb_two_measureEntropyPower hbot_Y htop_Y]
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two hlhs_pos hepi)
    (by positivity)

/-! ### Uniform interval integrability, entropy power, and sharpness / non-vacuity witnesses -/

/-- Every `L^p` moment (`p : ℝ≥0∞`, including `p = ∞`) of `TauCeti.Probability.uniformMeasure a b`
is finite for all `a, b : ℝ`. -/
theorem memLp_id_uniformMeasure {a b : ℝ} (p : ℝ≥0∞) :
    MemLp id p (TauCeti.Probability.uniformMeasure a b) := by
  have htop : MemLp id ⊤ (TauCeti.Probability.uniformMeasure a b) := by
    refine memLp_top_of_bound aestronglyMeasurable_id (max |a| |b|) ?_
    exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ by
      rw [id_eq, Real.norm_eq_abs, abs_le]
      exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hx.1.le),
        hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  exact htop.mono_exponent le_top

/-- **Closed-form differential entropy of `TauCeti.Probability.uniformMeasure a b`** (`a < b`):
`diffEntropy (TauCeti.Probability.uniformMeasure a b) = Real.log (b - a)`. -/
theorem diffEntropy_uniformMeasure {a b : ℝ} (hab : a < b) :
    diffEntropy (TauCeti.Probability.uniformMeasure a b) = (Real.log (b - a) : EReal) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hac : TauCeti.Probability.uniformMeasure a b ≪ (volume : Measure ℝ) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hrn : (fun x : ℝ ↦
      (((TauCeti.Probability.uniformMeasure a b).rnDeriv volume x).toReal *
        Real.log (((TauCeti.Probability.uniformMeasure a b).rnDeriv volume x).toReal))) =ᵐ[volume]
      (Set.Ioc a b).indicator (fun _ ↦ -(b - a)⁻¹ * Real.log (b - a)) := by
    refine (TauCeti.Probability.rnDeriv_uniformMeasure (a := a) (b := b)).mono fun x hx ↦ ?_
    dsimp only at hx ⊢
    rw [hx, TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
    by_cases hmem : x ∈ Set.Ioc a b
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hmem, Set.indicator_of_mem hmem,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hba.le), Real.log_inv, mul_neg, neg_mul]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hmem, Set.indicator_of_notMem hmem]
      simp
  have hint_ind : Integrable
      ((Set.Ioc a b).indicator (fun _ : ℝ ↦ -(b - a)⁻¹ * Real.log (b - a))) volume :=
    (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      |>.integrable_indicator measurableSet_Ioc
  rw [diffEntropy_def, relDiffEntropy_of_integrable hac (hint_ind.congr hrn.symm),
    integral_congr_ae hrn, integral_indicator measurableSet_Ioc, setIntegral_const,
    Real.volume_real_Ioc_of_le hab.le, smul_eq_mul]
  congr 1
  field_simp [hba.ne']

/-- **Closed-form entropy power of `TauCeti.Probability.uniformMeasure a b`** (`a < b`):
`measureEntropyPower (TauCeti.Probability.uniformMeasure a b) = (b - a) ^ 2`. -/
theorem measureEntropyPower_uniformMeasure {a b : ℝ} (hab : a < b) :
    measureEntropyPower (TauCeti.Probability.uniformMeasure a b) = (b - a) ^ 2 := by
  have hent := diffEntropy_uniformMeasure hab
  rw [measureEntropyPower_of_ne_bot_ne_top (hent ▸ EReal.coe_ne_bot _)
    (hent ▸ EReal.coe_ne_top _), hent, EReal.toReal_coe,
    show (2 : ℝ) * Real.log (b - a) = (2 : ℕ) * Real.log (b - a) by norm_num,
    exp_natCast_mul, Real.exp_log (sub_pos.mpr hab)]

/-- **Gaussian equality witness in the Entropy Power Inequality**: for all means `m₁, m₂ : ℝ` and
variances `v₁, v₂ : ℝ≥0`,
`measureEntropyPower (gaussianReal m₁ v₁ ∗ gaussianReal m₂ v₂) =
  measureEntropyPower (gaussianReal m₁ v₁) + measureEntropyPower (gaussianReal m₂ v₂)`. -/
theorem measureEntropyPower_conv_gaussianReal_eq (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    measureEntropyPower (gaussianReal m₁ v₁ ∗ gaussianReal m₂ v₂) =
      measureEntropyPower (gaussianReal m₁ v₁) + measureEntropyPower (gaussianReal m₂ v₂) := by
  rw [gaussianReal_conv_gaussianReal, measureEntropyPower_gaussianReal,
    measureEntropyPower_gaussianReal, measureEntropyPower_gaussianReal, NNReal.coe_add]
  ring

/-- Standard-normal specialization:
`measureEntropyPower (gaussianReal 0 1 ∗ gaussianReal 0 1) =
  measureEntropyPower (gaussianReal 0 1) + measureEntropyPower (gaussianReal 0 1)`. -/
theorem measureEntropyPower_conv_gaussianReal_zero_one_eq :
    measureEntropyPower (gaussianReal 0 1 ∗ gaussianReal 0 1) =
      measureEntropyPower (gaussianReal 0 1) + measureEntropyPower (gaussianReal 0 1) :=
  measureEntropyPower_conv_gaussianReal_eq 0 0 1 1

/-- **Non-Gaussian strictness witness on `(-1, 1]`** (which lacks a Stein location score because
its indicator density jumps at `±1`, yet satisfies all hypotheses of the unconditional EPI):
`measureEntropyPower (TauCeti.Probability.uniformMeasure (-1) 1) = 4 < 2 * π * e * (1 / 3) =
  2 * π * e * Var[id; TauCeti.Probability.uniformMeasure (-1) 1]`. -/
theorem measureEntropyPower_uniformMeasure_neg_one_one_lt :
    measureEntropyPower (TauCeti.Probability.uniformMeasure (-1) 1) <
      2 * Real.pi * Real.exp 1 * Var[id; TauCeti.Probability.uniformMeasure (-1) 1] := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  rw [measureEntropyPower_uniformMeasure hab, TauCeti.Probability.variance_id_uniformMeasure hab.le]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hmul : (12 : ℝ) < 2 * Real.pi * Real.exp 1 := by
    calc (12 : ℝ) = (2 * 3) * 2 := by norm_num
      _ < (2 * Real.pi) * Real.exp 1 :=
        mul_lt_mul'' (by linarith) he (by positivity) (by positivity)
  linarith

end InformationTheory
