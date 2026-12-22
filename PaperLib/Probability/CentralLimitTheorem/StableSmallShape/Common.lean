module

public import PaperLib.Probability.CentralLimitTheorem.StableAttraction

import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Affine

/-!
# Stable Domain of Normal Attraction ($\alpha \in (0, 1]$): Limit Laws and Shared Tail Helpers

This module defines the truncated first moment `ProbabilityTheory.truncatedMean`, Nolan's $S_0$
location `ProbabilityTheory.stableAttrOneLoc`, and the $\alpha = 1$ stable attractor
`ProbabilityTheory.stableAttrOneMeasure`, proves their basic characteristic-function identities
together with the $\alpha \in (0, 1)$ `stableAttrMeasure` formulas, and supplies shared tail
calculus and compact-cutoff bounded Fubini helpers in `ProbabilityTheory.SmallShape`.

## Main declarations

* `ProbabilityTheory.stableAttrScale_coe_of_pos_of_lt_one`,
  `ProbabilityTheory.stableAttrScale_pos_of_lt_one`,
  `ProbabilityTheory.stableAttrScale_rpow_of_lt_one`,
  `ProbabilityTheory.isProbabilityMeasure_stableAttrMeasure_of_lt_one`,
  `ProbabilityTheory.stableS1Location_stableAttrMeasure_of_lt_one`,
  `ProbabilityTheory.charFun_stableAttrMeasure_of_lt_one`: limit law API for $\alpha \in (0, 1)$.
* `ProbabilityTheory.truncatedMean`, `ProbabilityTheory.truncatedMean_def`,
  `ProbabilityTheory.truncatedMean_nonneg`, `ProbabilityTheory.stableAttrScale_one_coe_of_pos`,
  `ProbabilityTheory.stableAttrScale_one_pos`, `ProbabilityTheory.stableAttrOneLoc`,
  `ProbabilityTheory.stableAttrOneLoc_def`, `ProbabilityTheory.stableAttrOneMeasure`,
  `ProbabilityTheory.stableAttrOneMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_stableAttrOneMeasure`,
  `ProbabilityTheory.stableS1Location_stableAttrOneMeasure`,
  `ProbabilityTheory.charFun_stableAttrOneMeasure`: truncated mean and $\alpha = 1$ stable law.
* `ProbabilityTheory.SmallShape`: shared tail-measure (`map_neg_real_Ici`, `map_neg_real_Iic`,
  `map_neg_real_Ioi`), scaled Fubini, dominated-convergence, and characteristic-function helpers
  used for $\alpha \in (0, 1)$ and $\alpha = 1$.

## References

* Mindaugas Bloznelis, Joona Karjalainen, Lasse Leskelä, *Normal and stable approximation to
  subgraph counts in superpositions of Bernoulli random graphs*, arXiv:2107.02683 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Limit Stable Laws for Small Shapes $\alpha \in (0, 1]$ -/

/-- Exact value of `(stableAttrScale α c : ℝ)` for $\alpha \in (0, 1)$ and $c > 0$. -/
theorem stableAttrScale_coe_of_pos_of_lt_one {α c : ℝ} (hα : α ∈ Ioo 0 1) (hc : 0 < c) :
    (stableAttrScale α c : ℝ) =
      (c / (2 * TauCeti.Probability.stableTailConstant α)) ^ (1 / α) := by
  have hstc := TauCeti.Probability.stableTailConstant_pos ⟨hα.1, by linarith [hα.2]⟩
  rw [stableAttrScale_def, Real.coe_toNNReal]; positivity

/-- For $\alpha \in (0, 1)$ and $c > 0$, `stableAttrScale α c` is strictly positive. -/
theorem stableAttrScale_pos_of_lt_one {α c : ℝ} (hα : α ∈ Ioo 0 1) (hc : 0 < c) :
    0 < stableAttrScale α c := by
  have hstc := TauCeti.Probability.stableTailConstant_pos ⟨hα.1, by linarith [hα.2]⟩
  rw [← NNReal.coe_pos, stableAttrScale_coe_of_pos_of_lt_one hα hc]; positivity

/-- The $\alpha$-th power of `stableAttrScale α c` equals
$c / (2 \cdot \mathrm{stableTailConstant}(\alpha))$ for $\alpha \in (0, 1)$ and $c > 0$. -/
theorem stableAttrScale_rpow_of_lt_one {α c : ℝ} (hα : α ∈ Ioo 0 1) (hc : 0 < c) :
    (stableAttrScale α c : ℝ) ^ α = c / (2 * TauCeti.Probability.stableTailConstant α) := by
  have hstc := TauCeti.Probability.stableTailConstant_pos ⟨hα.1, by linarith [hα.2]⟩
  rw [stableAttrScale_coe_of_pos_of_lt_one hα hc, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hα.1.ne', Real.rpow_one]

/-- For $\alpha \in (0, 1)$ and $|\beta| \le 1$, `stableAttrMeasure α β c` is a probability
measure. -/
theorem isProbabilityMeasure_stableAttrMeasure_of_lt_one {α β : ℝ} (hα : α ∈ Ioo 0 1)
    (hβ : |β| ≤ 1) (c : ℝ) : IsProbabilityMeasure (stableAttrMeasure α β c) := by
  rw [stableAttrMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα.1, by linarith [hα.2]⟩ hβ _ _

/-- The $S_1$ location of `stableAttrMeasure α β c` is zero for $\alpha \in (0, 1)$. -/
@[simp]
theorem stableS1Location_stableAttrMeasure_of_lt_one {α : ℝ} (hα : α ∈ Ioo 0 1) (β c : ℝ) :
    TauCeti.Probability.stableS1Location α β (stableAttrScale α c) (stableAttrLoc α β c) = 0 := by
  rw [TauCeti.Probability.stableS1Location_of_ne_one hα.2.ne, stableAttrLoc_def]; ring

/-- Exact characteristic function of `stableAttrMeasure α β c` for $\alpha \in (0, 1)$ and
$|\beta| \le 1$. -/
theorem charFun_stableAttrMeasure_of_lt_one {α β c : ℝ} (hα : α ∈ Ioo 0 1) (hβ : |β| ≤ 1)
    (t : ℝ) :
    charFun (stableAttrMeasure α β c) t =
      Complex.exp (-((((stableAttrScale α c : ℝ) ^ α * |t| ^ α : ℝ) : ℂ) *
        (1 - ((β * Real.sign t * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I))) := by
  rw [stableAttrMeasure_def,
    TauCeti.Probability.charFun_stableMeasure ⟨hα.1, by linarith [hα.2]⟩ hβ,
    TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα.2.ne
      hα.1.ne',
    stableS1Location_stableAttrMeasure_of_lt_one hα, zero_mul, zero_add]
  congr 1
  rw [abs_mul, NNReal.abs_eq, Real.mul_rpow (stableAttrScale_nonneg α c) (abs_nonneg t)]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Truncated first moment
$\mathrm{truncatedMean}(\mu, R) = \int_{\{|x| \le R\}} x\,\mathrm{d}\mu(x)$
used to center partial sums in the $\alpha = 1$ domain of attraction. -/
def truncatedMean (μ : Measure ℝ) (R : ℝ) : ℝ :=
  ∫ x in {x : ℝ | |x| ≤ R}, x ∂μ

/-- Definitional expansion of `ProbabilityTheory.truncatedMean`. -/
theorem truncatedMean_def (μ : Measure ℝ) (R : ℝ) :
    truncatedMean μ R = ∫ x in {x : ℝ | |x| ≤ R}, x ∂μ := (rfl)

/-- The truncated first moment is nonnegative whenever the identity is $\mu$-a.e. nonnegative. -/
theorem truncatedMean_nonneg {μ : Measure ℝ} (hnn : 0 ≤ᵐ[μ] id) (R : ℝ) : 0 ≤ truncatedMean μ R :=
  integral_nonneg_of_ae (ae_restrict_of_ae hnn)

/-- At shape $\alpha = 1$ and $c > 0$, `(stableAttrScale 1 c : ℝ) = c * π / 2`. -/
theorem stableAttrScale_one_coe_of_pos {c : ℝ} (hc : 0 < c) :
    (stableAttrScale 1 c : ℝ) = c * Real.pi / 2 := by
  have hstc : TauCeti.Probability.stableTailConstant 1 = 1 / Real.pi := by
    rw [TauCeti.Probability.stableTailConstant_def, Real.Gamma_one, mul_one,
      Real.sin_pi_div_two, one_mul, one_div]
  rw [stableAttrScale_def, hstc, div_one, Real.rpow_one, Real.coe_toNNReal _ (by positivity)]
  field_simp [Real.pi_ne_zero]

/-- At shape $\alpha = 1$ and $c > 0$, `stableAttrScale 1 c` is strictly positive. -/
theorem stableAttrScale_one_pos {c : ℝ} (hc : 0 < c) : 0 < stableAttrScale 1 c := by
  rw [← NNReal.coe_pos, stableAttrScale_one_coe_of_pos hc]; positivity

/-- Nolan $S_0$ location yielding $S_1$ location `l` for shape $\alpha = 1$, skewness $\beta$,
and scale `stableAttrScale 1 c`. -/
def stableAttrOneLoc (β c l : ℝ) : ℝ :=
  l + (2 / Real.pi) * β * (stableAttrScale 1 c : ℝ) * Real.log (stableAttrScale 1 c : ℝ)

/-- Definitional expansion of `ProbabilityTheory.stableAttrOneLoc`. -/
theorem stableAttrOneLoc_def (β c l : ℝ) :
    stableAttrOneLoc β c l =
      l + (2 / Real.pi) * β * (stableAttrScale 1 c : ℝ) * Real.log (stableAttrScale 1 c : ℝ) :=
  (rfl)

/-- The $\alpha = 1$ stable probability measure in Nolan's $S_0$ parameterization with skewness
$\beta$, scale `stableAttrScale 1 c`, and $S_1$ location `l`. -/
def stableAttrOneMeasure (β c l : ℝ) : Measure ℝ :=
  TauCeti.Probability.stableMeasure 1 β (stableAttrScale 1 c) (stableAttrOneLoc β c l)

/-- Definitional expansion of `ProbabilityTheory.stableAttrOneMeasure`. -/
theorem stableAttrOneMeasure_def (β c l : ℝ) :
    stableAttrOneMeasure β c l =
      TauCeti.Probability.stableMeasure 1 β (stableAttrScale 1 c) (stableAttrOneLoc β c l) :=
  (rfl)

/-- For $|\beta| \le 1$, `stableAttrOneMeasure β c l` is a Borel probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_stableAttrOneMeasure {β : ℝ} (hβ : |β| ≤ 1) (c l : ℝ) :
    IsProbabilityMeasure (stableAttrOneMeasure β c l) := by
  rw [stableAttrOneMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨one_pos, one_le_two⟩ hβ _ _

/-- The $S_1$ location of `stableAttrOneMeasure β c l` equals `l` (and for $0 < c$, the scale
`stableAttrScale 1 c` is strictly positive). -/
@[simp]
theorem stableS1Location_stableAttrOneMeasure (β c l : ℝ) :
    TauCeti.Probability.stableS1Location 1 β (stableAttrScale 1 c)
      (stableAttrOneLoc β c l) = l := by
  rw [TauCeti.Probability.stableS1Location_one, stableAttrOneLoc_def]; ring

/-- Exact characteristic function of `stableAttrOneMeasure β c l` for $|\beta| \le 1$. -/
theorem charFun_stableAttrOneMeasure {β : ℝ} (hβ : |β| ≤ 1) (c l t : ℝ) :
    charFun (stableAttrOneMeasure β c l) t =
      Complex.exp (-(((stableAttrScale 1 c : ℝ) * |t| : ℝ) : ℂ) +
        ((l * t - (2 / Real.pi) * β * (stableAttrScale 1 c : ℝ) * t *
          Real.log |t| : ℝ) : ℂ) * Complex.I) := by
  rw [stableAttrOneMeasure_def,
    TauCeti.Probability.charFun_stableMeasure ⟨one_pos, one_le_two⟩ hβ,
    TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_one,
    stableS1Location_stableAttrOneMeasure]
  congr 1
  rw [abs_mul, NNReal.abs_eq]

/-! ### Shared Tail Calculus and Compact-Cutoff Bounded Fubini Helpers -/

section SharedHelpers

namespace SmallShape

/-- Negation pushes forward a probability measure on `ℝ` to a probability measure. -/
theorem isProbabilityMeasure_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (fun x ↦ -x)) :=
  (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance

/-- Right closed tail of the reflected measure equals left closed tail of `μ`. -/
theorem map_neg_real_Ici (μ : Measure ℝ) (y : ℝ) :
    (μ.map (fun x ↦ -x)).real (Ici y) = μ.real (Iic (-y)) := by
  rw [map_measureReal_apply measurable_neg measurableSet_Ici]; congr 1; ext x; simp

/-- Left closed tail of the reflected measure equals right closed tail of `μ`. -/
theorem map_neg_real_Iic (μ : Measure ℝ) (y : ℝ) :
    (μ.map (fun x ↦ -x)).real (Iic (-y)) = μ.real (Ici y) := by
  rw [map_measureReal_apply measurable_neg measurableSet_Iic]; congr 1; ext x; simp

/-- Right open tail of the reflected measure equals left open tail of `μ`. -/
theorem map_neg_real_Ioi (μ : Measure ℝ) (y : ℝ) :
    (μ.map (fun x ↦ -x)).real (Ioi y) = μ.real (Iio (-y)) := by
  rw [map_measureReal_apply measurable_neg measurableSet_Ioi]; congr 1; ext x; simp

private lemma integrable_cexp_mul_I (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((u * x : ℝ) * Complex.I)) μ :=
  Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I (u * x)).le)

/-- Real part of `charFun μ u` as the cosine integral. -/
theorem charFun_re_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    (charFun μ u).re = ∫ x : ℝ, Real.cos (u * x) ∂μ := by
  rw [charFun_apply_real]
  simp_rw [show ∀ x : ℝ, Complex.exp (↑u * ↑x * Complex.I) =
    Complex.exp ((u * x : ℝ) * Complex.I) from fun x ↦ by push_cast; rfl]
  rw [← RCLike.re_to_complex, ← integral_re (integrable_cexp_mul_I μ u)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp [Complex.exp_mul_I, -Complex.ofReal_mul, Complex.cos_ofReal_re])

/-- Imaginary part of `charFun μ u` as the sine integral. -/
theorem charFun_im_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    (charFun μ u).im = ∫ x : ℝ, Real.sin (u * x) ∂μ := by
  rw [charFun_apply_real]
  simp_rw [show ∀ x : ℝ, Complex.exp (↑u * ↑x * Complex.I) =
    Complex.exp ((u * x : ℝ) * Complex.I) from fun x ↦ by push_cast; rfl]
  rw [← RCLike.im_to_complex, ← integral_im (integrable_cexp_mul_I μ u)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp [Complex.exp_mul_I, -Complex.ofReal_mul, Complex.sin_ofReal_re])

/-- Power-law tail convergence on `[y, ∞)` transfers to open intervals `(y, ∞)`. -/
theorem tendsto_rpow_mul_Ioi_of_Ici {μ : Measure ℝ} [IsFiniteMeasure μ] {α L : ℝ}
    (h : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 L)) :
    Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ioi y)) atTop (𝓝 L) := by
  have hscale : ∀ c : ℝ, 1 < c →
      Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici (c * y))) atTop (𝓝 (L / c ^ α)) := fun c hc ↦ by
    have hc0 : 0 < c := zero_lt_one.trans hc
    refine ((h.comp (tendsto_id.const_mul_atTop hc0)).div_const (c ^ α)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    simp only [Function.comp_apply, id_eq]
    rw [Real.mul_rpow hc0.le hy, mul_assoc,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hc0 α).ne']
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hC : Tendsto (fun c : ℝ ↦ L / c ^ α) (𝓝[>] 1) (𝓝 L) := by
      have hcont : ContinuousAt (fun c : ℝ ↦ L / c ^ α) 1 :=
        continuousAt_const.div (continuousAt_rpow_const (1 : ℝ) α (by simp)) (by simp)
      simpa only [Real.one_rpow, div_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c := self_mem_nhdsWithin
    obtain ⟨c, hc1, hca⟩ := (h1.and (hC.eventually (lt_mem_nhds ha))).exists
    filter_upwards [(hscale c hc1).eventually (lt_mem_nhds hca),
      eventually_gt_atTop (0 : ℝ)] with y hy hy0
    have hmono : μ.real (Ici (c * y)) ≤ μ.real (Ioi y) :=
      measureReal_mono fun z (hz : c * y ≤ z) ↦ lt_of_lt_of_le (lt_mul_of_one_lt_left hy0 hc1) hz
    exact hy.trans_le (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hy0.le α))
  · filter_upwards [h.eventually (gt_mem_nhds hb), eventually_ge_atTop (0 : ℝ)] with y hy hy0
    exact (mul_le_mul_of_nonneg_left (measureReal_mono Ioi_subset_Ici_self)
      (Real.rpow_nonneg hy0 α)).trans_lt hy

/-- Global upper bound `y^α μ(S y) ≤ K` on `(0, ∞)` from convergence at infinity. -/
theorem exists_rpow_mul_le_of_tendsto {μ : Measure ℝ} [IsProbabilityMeasure μ] {α L : ℝ}
    {S : ℝ → Set ℝ} (hα : 0 < α)
    (h : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (S y)) atTop (𝓝 L)) :
    ∃ K > 0, ∀ y > 0, y ^ α * μ.real (S y) ≤ K := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (lt_add_one L)))
  let R₀ : ℝ := max R 1
  let K : ℝ := max (max (L + 1) (R₀ ^ α)) 1
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y hy ↦ ?_⟩
  by_cases hyR : R₀ ≤ y
  · exact (hR y ((le_max_left R 1).trans hyR)).le.trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · push Not at hyR
    have hle1 : μ.real (S y) ≤ 1 := by
      rw [← probReal_univ (μ := μ)]; exact measureReal_mono (subset_univ _)
    calc y ^ α * μ.real (S y) ≤ y ^ α * 1 :=
          mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg hy.le α)
      _ ≤ R₀ ^ α := by rw [mul_one]; exact Real.rpow_le_rpow hy.le hyR.le hα.le
      _ ≤ K := (le_max_right _ _).trans (le_max_left _ _)

/-- Bounded Fubini identity on `[0, ∞) × (0, M)` without any finite-mean assumption on `μ`. -/
theorem setIntegral_Ici_min_eq_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g h : ℝ → ℝ} {M C : ℝ} (hM : 0 < M) (hg_cont : Continuous g) (hg_bd : ∀ y, |g y| ≤ C)
    (hprim : ∀ a, 0 ≤ a → ∫ y in (0 : ℝ)..a, g y = h a) :
    ∫ x in Ici (0 : ℝ), h (min x M) ∂μ = ∫ y in Ioo (0 : ℝ) M, g y * μ.real (Ioi y) := by
  let f : ℝ → ℝ → ℝ := fun x y ↦ if y < x then g y else 0
  have hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((μ.restrict (Ici 0)).prod (volume.restrict (Ioo 0 M))) :=
    (hg_cont.comp continuous_snd).measurable.aestronglyMeasurable.piecewise
      (measurableSet_lt measurable_snd measurable_fst).nullMeasurableSet aestronglyMeasurable_const
  have _ : IsFiniteMeasure (μ.restrict (Ici (0 : ℝ))) := inferInstance
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) M)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hf_int : Integrable (Function.uncurry f)
      ((μ.restrict (Ici 0)).prod (volume.restrict (Ioo 0 M))) :=
    Integrable.of_bound hf_meas (max C 0) (ae_of_all _ fun p ↦ by
      dsimp only [Function.uncurry, f, Real.norm_eq_abs]
      split_ifs
      · exact (hg_bd p.2).trans (le_max_left C 0)
      · rw [abs_zero]; exact le_max_right C 0)
  have hinner_x : ∀ x ∈ Ici (0 : ℝ), ∫ y in Ioo (0 : ℝ) M, f x y = h (min x M) := by
    intro x (hx : 0 ≤ x)
    have hmin_nn : 0 ≤ min x M := le_min hx hM.le
    have hIoo_eq : Ioo (0 : ℝ) M ∩ Iio x = Ioo 0 (min x M) := by
      ext y; simp only [mem_inter_iff, mem_Ioo, mem_Iio, lt_min_iff]; tauto
    rw [← hprim (min x M) hmin_nn, intervalIntegral.integral_of_le hmin_nn,
      integral_Ioc_eq_integral_Ioo, ← hIoo_eq,
      show (fun y ↦ f x y) = (Iio x).indicator g by ext y; simp [f, Set.indicator],
      setIntegral_indicator measurableSet_Iio]
  have hinner_y : ∀ y ∈ Ioo (0 : ℝ) M,
      ∫ x in Ici (0 : ℝ), f x y ∂μ = g y * μ.real (Ioi y) := fun y hy ↦ by
    rw [show (fun x ↦ f x y) = (Ioi y).indicator (fun _ ↦ g y) by ext x; simp [f, Set.indicator],
      setIntegral_indicator measurableSet_Ioi,
      show Ici (0 : ℝ) ∩ Ioi y = Ioi y from inter_eq_right.mpr fun z hz ↦ hy.1.le.trans hz.le,
      setIntegral_const, smul_eq_mul, mul_comm]
  rw [← setIntegral_congr_fun measurableSet_Ici hinner_x, integral_integral_swap hf_int]
  exact setIntegral_congr_fun measurableSet_Ioo hinner_y

/-- Change of variables `w = u y` on `(0, R / u)`. -/
theorem integral_Ioo_scale_eq {κ τ : ℝ → ℝ} {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    ∫ y in Ioo (0 : ℝ) (R / u), u * κ (u * y) * τ y =
      ∫ w in Ioo (0 : ℝ) R, κ w * τ (w / u) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (div_pos hR hu).le,
    ← intervalIntegral.integral_of_le hR.le]
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := R / u)
    (fun w ↦ κ w * τ (w / u)) hu.ne'
  rw [mul_zero, mul_div_cancel₀ R hu.ne', smul_eq_mul] at hcomp
  have h_eq : ∫ y in (0 : ℝ)..R / u, u * κ (u * y) * τ y =
      u * ∫ y in (0 : ℝ)..R / u, κ (u * y) * τ (u * y / u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      rw [mul_div_cancel_left₀ y hu.ne']; ring
  rw [h_eq, hcomp, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]

/-- Split a real-line integral at `0` using reflection pushforward when `f 0 = 0`. -/
theorem integral_split_neg_refl {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_int : Integrable f μ) (hf0 : f 0 = 0) :
    ∫ x : ℝ, f x ∂μ =
      (∫ x in Ici (0 : ℝ), f x ∂μ) + ∫ x in Ici (0 : ℝ), f (-x) ∂(μ.map (fun y ↦ -y)) := by
  have hsplit := integral_add_compl (s := Ici (0 : ℝ)) measurableSet_Ici hf_int
  rw [compl_Ici] at hsplit
  have hneg : ∫ x in Iio (0 : ℝ), f x ∂μ =
      ∫ x in Ici (0 : ℝ), f (-x) ∂(μ.map (fun y ↦ -y)) := by
    have hmap := setIntegral_map_equiv (MeasurableEquiv.neg ℝ) (fun x ↦ f (-x)) (Ici 0) (μ := μ)
    change ∫ x in Ici (0 : ℝ), f (-x) ∂(μ.map (fun y ↦ -y)) =
      ∫ y in (fun y : ℝ ↦ -y) ⁻¹' Ici 0, f (- -y) ∂μ at hmap
    simp_rw [neg_neg] at hmap
    rw [hmap, show (fun y : ℝ ↦ -y) ⁻¹' Ici 0 = Iio (0 : ℝ) ∪ {0} by
        ext x; simp [le_iff_lt_or_eq],
      setIntegral_union (by simp) (measurableSet_singleton 0)
        (hf_int.integrableOn.mono_set Iio_subset_Iic_self) (integrableOn_singleton (by simp))]
    simp [hf0]
  rw [← hsplit, hneg]

/-- Dominated convergence for scaled tail integrals on bounded intervals `(a, b)`. -/
theorem tendsto_integral_Ioo_scaled_tail_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α c K₁ K₂ a b : ℝ} (_hα : 0 < α) (ha : 0 ≤ a) (_hab : a ≤ b)
    (hR_open : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ioi y)) atTop (𝓝 c))
    (hL_open : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iio (-y))) atTop (𝓝 0))
    (hbdR : ∀ y > 0, y ^ α * μ.real (Ioi y) ≤ K₁)
    (hbdL : ∀ y > 0, y ^ α * μ.real (Iio (-y)) ≤ K₂)
    {κ B : ℝ → ℝ} (hκ_cont : Continuous κ) (hB_int : IntegrableOn B (Ioo a b))
    (hB_dom : ∀ w ∈ Ioo a b, (K₁ + K₂) * |w ^ (-α) * κ w| ≤ B w) {σ : ℝ} (hσ : |σ| = 1) :
    Tendsto (fun u : ℝ ↦ (∫ w in Ioo a b, κ w *
        (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u))))) / u ^ α)
      (𝓝[>] 0) (𝓝 (c * ∫ w in Ioo a b, w ^ (-α) * κ w)) := by
  have hmeas_R : ∀ u : ℝ, Measurable (fun w : ℝ ↦ μ.real (Ioi (w / u))) := fun u ↦
    (Antitone.measurable fun _ _ hxy ↦ measureReal_mono (Ioi_subset_Ioi hxy)).comp
      (measurable_id.div_const u)
  have hmeas_L : ∀ u : ℝ, Measurable (fun w : ℝ ↦ μ.real (Iio (-(w / u)))) := fun u ↦
    (Antitone.measurable fun _ _ hxy ↦
      measureReal_mono (Iio_subset_Iio (neg_le_neg hxy))).comp (measurable_id.div_const u)
  let F : ℝ → ℝ → ℝ := fun u w ↦
    κ w * ((w / u) ^ α * (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u))))) * w ^ (-α)
  have hdom : Tendsto (fun u : ℝ ↦ ∫ w in Ioo a b, F u w) (𝓝[>] 0)
      (𝓝 (∫ w in Ioo a b, c * (w ^ (-α) * κ w))) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
    · filter_upwards [self_mem_nhdsWithin] with u _
      exact ((hκ_cont.measurable.mul (((measurable_id.div_const u).pow_const α).mul
        ((hmeas_R u).add ((hmeas_L u).const_mul σ)))).mul
        (measurable_id.pow_const (-α))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have hw0 : 0 < w := lt_of_le_of_lt ha hw.1
      have hwu : 0 < w / u := div_pos hw0 hu
      have htail_le : |(w / u) ^ α * (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u))))| ≤
          K₁ + K₂ := by
        rw [mul_add, ← mul_assoc, mul_comm ((w / u) ^ α) σ, mul_assoc]
        calc |(w / u) ^ α * μ.real (Ioi (w / u)) + σ * ((w / u) ^ α * μ.real (Iio (-(w / u))))|
            ≤ |(w / u) ^ α * μ.real (Ioi (w / u))| +
                |σ * ((w / u) ^ α * μ.real (Iio (-(w / u))))| := abs_add_le _ _
          _ = (w / u) ^ α * μ.real (Ioi (w / u)) + (w / u) ^ α * μ.real (Iio (-(w / u))) := by
              rw [abs_mul σ, hσ, one_mul,
                abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hwu.le α) measureReal_nonneg),
                abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hwu.le α) measureReal_nonneg)]
          _ ≤ K₁ + K₂ := add_le_add (hbdR _ hwu) (hbdL _ hwu)
      rw [Real.norm_eq_abs]
      calc |F u w| = |κ w| *
            |(w / u) ^ α * (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u))))| * w ^ (-α) := by
            simp only [F, abs_mul, abs_of_nonneg (Real.rpow_nonneg hw0.le (-α))]
        _ ≤ |κ w| * (K₁ + K₂) * w ^ (-α) := by gcongr
        _ = (K₁ + K₂) * |w ^ (-α) * κ w| := by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw0.le (-α))]; ring
        _ ≤ B w := hB_dom w hw
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have hw0 : 0 < w := lt_of_le_of_lt ha hw.1
      have hsum := (hR_open.add (hL_open.const_mul σ)).comp
        (show Tendsto (fun u : ℝ ↦ w / u) (𝓝[>] 0) atTop by
          simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hw0)
      rw [mul_zero, add_zero] at hsum
      have htail_lim := hsum.congr fun u ↦ show _ = (w / u) ^ α *
        (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u)))) by dsimp only [Function.comp_def]; ring
      simpa only [F, show κ w * c * w ^ (-α) = c * (w ^ (-α) * κ w) by ring] using
        ((tendsto_const_nhds (x := κ w)).mul htail_lim).mul_const (w ^ (-α))
  rw [integral_const_mul] at hdom; refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  have hw0 : 0 < w := lt_of_le_of_lt ha hw.1
  dsimp only [F]
  rw [show κ w * ((w / u) ^ α * (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u))))) * w ^ (-α) =
      κ w * (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u)))) * ((w / u) ^ α * w ^ (-α)) by ring,
    Real.div_rpow hw0.le hu.le, div_mul_eq_mul_div, ← Real.rpow_add hw0, add_neg_cancel,
    Real.rpow_zero, one_div, ← div_eq_mul_inv]

/-- Combine fixed-cutoff DCT convergence `f R u → L R` (`u → 0⁺`), uniform tail bound
`|g u - f R u| ≤ B R` with `B R → 0`, and `L R → L` (`R → ∞`) into `g u → L` (`u → 0⁺`). -/
theorem tendsto_of_cutoff_approx {g L : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {B : ℝ → ℝ} {L₀ : ℝ}
    (hf_lim : ∀ R ≥ 1, Tendsto (f R) (𝓝[>] 0) (𝓝 (L R)))
    (herr : ∀ R ≥ 1, ∀ u > 0, |g u - f R u| ≤ B R)
    (hB : Tendsto B atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 L₀)) :
    Tendsto g (𝓝[>] 0) (𝓝 L₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hB.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    (hL.eventually (Metric.ball_mem_nhds L₀ (by positivity : 0 < ε / 3)))
  let R : ℝ := max 1 (max R₁ R₂)
  have hR_ge1 : 1 ≤ R := le_max_left 1 _
  have hBR : B R < ε / 3 := hR₁ R ((le_max_left _ _).trans (le_max_right 1 _))
  have hLR : |L R - L₀| < ε / 3 := by
    simpa [Real.dist_eq] using hR₂ R ((le_max_right _ _).trans (le_max_right 1 _))
  filter_upwards [(hf_lim R hR_ge1).eventually
      (Metric.ball_mem_nhds (L R) (by positivity : 0 < ε / 3)),
    self_mem_nhdsWithin] with u hu hu0
  have hfu : |f R u - L R| < ε / 3 := by simpa [Real.dist_eq] using hu
  have hgu : |g u - f R u| < ε / 3 := (herr R hR_ge1 u hu0).trans_lt hBR
  rw [Real.dist_eq]
  calc |g u - L₀| = |(g u - f R u) + (f R u - L R) + (L R - L₀)| := by ring_nf
    _ ≤ |g u - f R u| + |f R u - L R| + |L R - L₀| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Limit `(z n)^n → exp w` from `n * (z n - 1) → w`. -/
theorem tendsto_pow_exp_of_tendsto_mul_sub_one {z : ℕ → ℂ} {w : ℂ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℂ) * (z n - 1)) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ ↦ z n ^ n) atTop (𝓝 (Complex.exp w)) := by
  have hz_sub : Tendsto (fun n : ℕ ↦ z n - 1) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹) atTop (𝓝 0) :=
      ((Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ by simp
    have hmul := hinv.mul h; rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℂ) ≠ 0)]
  have hz_norm : Tendsto (fun n : ℕ ↦ ‖z n - 1‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hz_sub.norm
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℂ) * Complex.log (z n)) atTop (𝓝 w) := by
    have hdiff : Tendsto (fun n : ℕ ↦ (n : ℂ) * (Complex.log (z n) - (z n - 1))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using h.norm.mul hz_norm))
      filter_upwards [hz_norm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
      have hlog_bd :=
        Complex.norm_log_one_add_sub_self_le (z := z n - 1) (lt_trans hn (by norm_num))
      rw [show 1 + (z n - 1) = z n by ring] at hlog_bd
      have hinv2 : (1 - ‖z n - 1‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      calc ‖(n : ℂ) * (Complex.log (z n) - (z n - 1))‖
          = ‖(n : ℂ)‖ * ‖Complex.log (z n) - (z n - 1)‖ := norm_mul _ _
        _ ≤ ‖(n : ℂ)‖ * (‖z n - 1‖ ^ 2 * (1 - ‖z n - 1‖)⁻¹ / 2) := by gcongr
        _ ≤ ‖(n : ℂ)‖ * (‖z n - 1‖ ^ 2 * 2 / 2) := by gcongr
        _ = ‖(n : ℂ) * (z n - 1)‖ * ‖z n - 1‖ := by rw [norm_mul]; ring
    simpa only [zero_add] using (hdiff.add h).congr fun n ↦ by ring
  refine (Complex.continuous_exp.tendsto w |>.comp hlog).congr' ?_
  filter_upwards [hz_norm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
  have hzne : z n ≠ 0 := by intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hn; linarith
  change Complex.exp ((n : ℂ) * Complex.log (z n)) = z n ^ n
  rw [Complex.exp_natCast_mul, Complex.exp_log hzne]

/-- Characteristic function of `a * (∑_{k < n} X_k - b)` for i.i.d. random variables. -/
theorem charFun_iid_affine_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) μ P) (a b t : ℝ) (n : ℕ) :
    charFun (P.map (fun ω ↦ a * (∑ k ∈ Finset.range n, X k ω - b))) t =
      Complex.exp (-((a * b * t : ℝ) : ℂ) * Complex.I) * charFun μ (a * t) ^ n := by
  have hmap_comp : P.map (fun ω ↦ a * (∑ k ∈ Finset.range n, X k ω - b)) =
      (P.map (fun ω ↦ ∑ k ∈ Finset.range n, X k ω)).map (fun x ↦ (-a * b) + a * x) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable)]
    congr 1; ext ω; simp only [Function.comp_apply]; ring
  rw [hmap_comp, TauCeti.Probability.charFun_map_affine]
  congr 1
  · congr 1; push_cast; ring
  · rw [show (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) = fun ω ↦ ∑ k : Fin n, X k.val ω from
      funext fun ω ↦ (Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) n).symm,
      congr_fun ((hIndep.precomp Fin.val_injective).charFun_map_fun_sum_eq_prod
        (fun k : Fin n ↦ (hLaw k.val).aemeasurable)) (a * t)]
    simp only [Finset.prod_apply, (hLaw _).map_eq, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- Bounded measurable function times a right tail is integrable on bounded intervals. -/
theorem integrableOn_tail_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) (a b : ℝ) (u : ℝ) :
    IntegrableOn (fun w : ℝ ↦ f w * μ.real (Ioi (w / u))) (Ioo a b) :=
  IntegrableOn.of_bound measure_Ioo_lt_top
    (hf.mul ((Antitone.measurable fun _ _ hxy ↦ measureReal_mono (Ioi_subset_Ioi hxy)).comp
      (measurable_id.div_const u))).aestronglyMeasurable
    (max C 0) (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      have hμ : μ.real (Ioi (w / u)) ≤ 1 := by
        rw [← probReal_univ (μ := μ)]; exact measureReal_mono (subset_univ _)
      exact (mul_le_mul (hC w) hμ measureReal_nonneg (le_trans (abs_nonneg _) (hC w))).trans
        (by rw [mul_one]; exact le_max_left C 0))

/-- Uniform `2 * ν(M, ∞)` bound for compact-cutoff integral errors on `[0, ∞)`. -/
theorem abs_setIntegral_Ici_sub_le_two_mul_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g₁ g₂ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg₁ : IntegrableOn g₁ (Ici 0) ν) (hg₂ : IntegrableOn g₂ (Ici 0) ν)
    (heq : ∀ x, 0 ≤ x → x ≤ M → g₁ x = g₂ x)
    (hbd : ∀ x, M < x → |g₁ x - g₂ x| ≤ 2) :
    |∫ x in Ici (0 : ℝ), (g₁ x - g₂ x) ∂ν| ≤ 2 * ν.real (Ioi M) := by
  have hle_ind : ∫ x in Ici (0 : ℝ), ‖g₁ x - g₂ x‖ ∂ν ≤
      ∫ x in Ici (0 : ℝ), (Ioi M).indicator (fun _ ↦ (2 : ℝ)) x ∂ν := by
    refine setIntegral_mono_on (hg₁.sub hg₂).norm
      (((integrable_const (2 : ℝ)).indicator measurableSet_Ioi).integrableOn)
      measurableSet_Ici fun x (hx0 : 0 ≤ x) ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hx : M < x
    · rw [Set.indicator_of_mem hx]; exact hbd x hx
    · rw [Set.indicator_of_notMem hx, heq x hx0 (not_lt.mp hx), sub_self, abs_zero]
  have hind_eq : ∫ x in Ici (0 : ℝ), (Ioi M).indicator (fun _ ↦ (2 : ℝ)) x ∂ν =
      2 * ν.real (Ioi M) := by
    rw [setIntegral_indicator measurableSet_Ioi,
      show Ici (0 : ℝ) ∩ Ioi M = Ioi M from inter_eq_right.mpr fun _ hz ↦ hM.trans hz.le,
      setIntegral_const, smul_eq_mul, mul_comm]
  exact (norm_integral_le_integral_norm _).trans (hle_ind.trans_eq hind_eq)

/-- Shared real-part small-frequency expansion `(Re(charFun μ u - 1)) / u^α → L₀` (`u → 0⁺`)
valid uniformly for all `α ∈ Ioc 0 1`. -/
theorem tendsto_charFun_re_sub_one_div_rpow_nhdsGT_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {α c L₀ : ℝ} (hα : α ∈ Ioc 0 1)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    (hL : Tendsto (fun R : ℝ ↦ -(c * ∫ w in Ioo (0 : ℝ) R, w ^ (-α) * Real.sin w))
      atTop (𝓝 L₀)) :
    Tendsto (fun u : ℝ ↦ ((charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)).re) (𝓝[>] 0) (𝓝 L₀) := by
  have _ := isProbabilityMeasure_map_neg μ
  have hR_open := tendsto_rpow_mul_Ioi_of_Ici hRight
  have hL_open : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iio (-y))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_Ioi_of_Ici (hLeft.congr fun y ↦ by rw [← map_neg_real_Ici])).congr fun y ↦ by
      rw [map_neg_real_Ioi]
  obtain ⟨K₁, _, hbdR⟩ := exists_rpow_mul_le_of_tendsto (S := Ioi) hα.1 hR_open
  obtain ⟨K₂, _, hbdL⟩ := exists_rpow_mul_le_of_tendsto (S := fun y ↦ Iio (-y)) hα.1 hL_open
  let g_re : ℝ → ℝ := fun u ↦ ((charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)).re
  let f_re : ℝ → ℝ → ℝ := fun R u ↦
    -(∫ w in Ioo (0 : ℝ) R, Real.sin w * (μ.real (Ioi (w / u)) + μ.real (Iio (-(w / u))))) / u ^ α
  have hf_lim : ∀ R ≥ 1, Tendsto (f_re R) (𝓝[>] 0)
      (𝓝 (-(c * ∫ w in Ioo (0 : ℝ) R, w ^ (-α) * Real.sin w))) := fun R hR ↦ by
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hB_int : IntegrableOn (fun w : ℝ ↦ (K₁ + K₂) * w ^ (1 - α)) (Ioo 0 R) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hR0).2 (by linarith [hα.2])).const_mul _
    have hlim := (tendsto_integral_Ioo_scaled_tail_mul (a := 0) (b := R) hα.1 le_rfl hR0.le
      hR_open hL_open hbdR hbdL Real.continuous_sin hB_int (fun w hw ↦ by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw.1.le (-α))]
        have hsinw : w ^ (-α) * |Real.sin w| ≤ w ^ (1 - α) := by
          calc w ^ (-α) * |Real.sin w|
              ≤ w ^ (-α) * |w| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs
                  (Real.rpow_nonneg hw.1.le (-α))
            _ = w ^ (-α) * w ^ (1 : ℝ) := by rw [abs_of_pos hw.1, Real.rpow_one]
            _ = w ^ (1 - α) := by rw [← Real.rpow_add hw.1, show -α + 1 = 1 - α by ring]
        exact mul_le_mul_of_nonneg_left hsinw (by positivity)) (σ := 1) (by norm_num)).neg
    simpa only [f_re, one_mul, neg_div] using hlim
  have herr : ∀ R ≥ 1, ∀ u > 0, |g_re u - f_re R u| ≤ 2 * (K₁ + K₂) * R ^ (-α) := by
    intro R hR u hu
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hM : 0 < R / u := div_pos hR0 hu
    have hcos_int : Integrable (fun x : ℝ ↦ Real.cos (u * x)) μ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (u * x))
    have h1cos_int : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        Integrable (fun x : ℝ ↦ 1 - Real.cos (u * x)) ν := fun ν _ ↦
      Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.neg_one_le_cos (u * x), Real.cos_le_one (u * x)])
    have hmin_int : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        Integrable (fun x : ℝ ↦ 1 - Real.cos (u * min x (R / u))) ν := fun ν _ ↦
      Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.neg_one_le_cos (u * min x (R / u)),
          Real.cos_le_one (u * min x (R / u))])
    have hprim : ∀ a, 0 ≤ a → ∫ y in (0 : ℝ)..a, u * Real.sin (u * y) = 1 - Real.cos (u * a) :=
      fun a _ ↦ by
        have hd : ∀ y ∈ uIcc (0 : ℝ) a,
            HasDerivAt (fun t : ℝ ↦ -Real.cos (u * t)) (u * Real.sin (u * y)) y := fun y _ ↦ by
          convert (((hasDerivAt_id' y).const_mul u).cos).fun_neg using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul
          (continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 a)]
        simp; ring
    have hbd_sin : ∀ y : ℝ, |u * Real.sin (u * y)| ≤ u := fun y ↦ by
      rw [abs_mul, abs_of_pos hu]
      exact mul_le_of_le_one_right hu.le (Real.abs_sin_le_one _)
    have hfub (ν : Measure ℝ) [IsProbabilityMeasure ν] :=
      setIntegral_Ici_min_eq_Ioo (μ := ν) (g := fun y ↦ u * Real.sin (u * y))
        (h := fun a ↦ 1 - Real.cos (u * a)) (C := u) hM (by fun_prop) hbd_sin hprim
    have hsplit_full := integral_split_neg_refl (h1cos_int μ) (by simp)
    have hf_eq : f_re R u = -((∫ x in Ici (0 : ℝ), (1 - Real.cos (u * min x (R / u))) ∂μ) +
        ∫ x in Ici (0 : ℝ), (1 - Real.cos (u * min x (R / u))) ∂(μ.map (fun x ↦ -x))) /
        u ^ α := by
      have hm (ν : Measure ℝ) [IsProbabilityMeasure ν] := integrableOn_tail_mul
        (f := fun y ↦ u * Real.sin (u * y))
        (continuous_const.mul (continuous_sin.comp (continuous_const.mul continuous_id))).measurable
        u hbd_sin 0 (R / u) 1 (μ := ν)
      simp only [div_one] at hm
      rw [hfub μ, hfub (μ.map (fun x ↦ -x)), ← integral_add (hm μ) (hm (μ.map (fun x ↦ -x)))]
      have heq_Ioo : ∫ y in Ioo (0 : ℝ) (R / u), (u * Real.sin (u * y) * μ.real (Ioi y) +
          u * Real.sin (u * y) * (μ.map (fun x ↦ -x)).real (Ioi y)) =
          ∫ w in Ioo (0 : ℝ) R, Real.sin w *
            (μ.real (Ioi (w / u)) + μ.real (Iio (-(w / u)))) := by
        rw [← integral_Ioo_scale_eq (κ := Real.sin)
          (τ := fun y ↦ μ.real (Ioi y) + μ.real (Iio (-y))) hR0 hu]
        exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by rw [map_neg_real_Ioi]; ring
      rw [heq_Ioo]
    have hdiff_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] :
        |∫ x in Ici (0 : ℝ), ((1 - Real.cos (u * x)) -
          (1 - Real.cos (u * min x (R / u)))) ∂ν| ≤ 2 * ν.real (Ioi (R / u)) :=
      abs_setIntegral_Ici_sub_le_two_mul_tail hM.le (h1cos_int ν).integrableOn
        (hmin_int ν).integrableOn (fun x _ hx ↦ by rw [min_eq_left hx]) (fun x hx ↦ by
          rw [min_eq_right hx.le, abs_le]
          constructor <;> linarith [Real.neg_one_le_cos (u * x), Real.cos_le_one (u * x),
            Real.neg_one_le_cos (u * (R / u)), Real.cos_le_one (u * (R / u))])
    have hgre : g_re u = -(∫ x : ℝ, (1 - Real.cos (u * x)) ∂μ) / u ^ α := by
      dsimp only [g_re]
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re, charFun_re_eq,
        show (∫ x : ℝ, Real.cos (u * x) ∂μ) - 1 = -∫ x : ℝ, (1 - Real.cos (u * x)) ∂μ by
          rw [integral_sub (integrable_const 1) hcos_int, integral_const, probReal_univ,
            smul_eq_mul, mul_one]; ring]
    rw [hgre, hf_eq, hsplit_full, div_sub_div_same, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hu α), div_le_iff₀ (Real.rpow_pos_of_pos hu α)]
    have hbd1 := hdiff_tail μ
    have hbd2 := hdiff_tail (μ.map (fun x ↦ -x))
    rw [map_neg_real_Ioi] at hbd2
    have hdiff_eq : (-(∫ x in Ici (0 : ℝ), (1 - Real.cos (u * x)) ∂μ +
        ∫ x in Ici (0 : ℝ), (1 - Real.cos (u * (-x))) ∂(μ.map (fun x ↦ -x))) -
        -(∫ x in Ici (0 : ℝ), (1 - Real.cos (u * min x (R / u))) ∂μ +
        ∫ x in Ici (0 : ℝ), (1 - Real.cos (u * min x (R / u))) ∂(μ.map (fun x ↦ -x)))) =
        -((∫ x in Ici (0 : ℝ), ((1 - Real.cos (u * x)) -
            (1 - Real.cos (u * min x (R / u)))) ∂μ) +
          ∫ x in Ici (0 : ℝ), ((1 - Real.cos (u * x)) -
            (1 - Real.cos (u * min x (R / u)))) ∂(μ.map (fun x ↦ -x))) := by
      simp only [mul_neg, Real.cos_neg]
      rw [integral_sub (h1cos_int μ).integrableOn (hmin_int μ).integrableOn,
        integral_sub (h1cos_int (μ.map (fun x ↦ -x))).integrableOn
          (hmin_int (μ.map (fun x ↦ -x))).integrableOn]; ring
    rw [hdiff_eq, abs_neg]
    have hR1 : μ.real (Ioi (R / u)) ≤ K₁ * (R / u) ^ (-α) := by
      have h1 := hbdR (R / u) hM
      rwa [Real.rpow_neg hM.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hM α), mul_comm]
    have hR2 : μ.real (Iio (-(R / u))) ≤ K₂ * (R / u) ^ (-α) := by
      have h1 := hbdL (R / u) hM
      rwa [Real.rpow_neg hM.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hM α), mul_comm]
    calc |∫ x in Ici (0 : ℝ), ((1 - Real.cos (u * x)) - (1 - Real.cos (u * min x (R / u)))) ∂μ +
          ∫ x in Ici (0 : ℝ), ((1 - Real.cos (u * x)) -
            (1 - Real.cos (u * min x (R / u)))) ∂(μ.map (fun x ↦ -x))|
        ≤ 2 * μ.real (Ioi (R / u)) + 2 * μ.real (Iio (-(R / u))) :=
          (abs_add_le _ _).trans (add_le_add hbd1 hbd2)
      _ ≤ 2 * (K₁ * (R / u) ^ (-α)) + 2 * (K₂ * (R / u) ^ (-α)) := by gcongr
      _ = 2 * (K₁ + K₂) * R ^ (-α) * u ^ α := by
          rw [Real.div_rpow hR0.le hu.le, Real.rpow_neg hR0.le, Real.rpow_neg hu.le]
          field_simp [(Real.rpow_pos_of_pos hR0 α).ne', (Real.rpow_pos_of_pos hu α).ne']
  exact tendsto_of_cutoff_approx hf_lim herr
    (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα.1).const_mul (2 * (K₁ + K₂))) hL


end SmallShape

end SharedHelpers

end ProbabilityTheory
