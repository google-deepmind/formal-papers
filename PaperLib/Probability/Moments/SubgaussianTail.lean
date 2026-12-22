module

public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Moments.SubExponential

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Two-Sided Centered Sub-Gaussian Tails, Moments, MGFs, and Norm Concentration

This module develops the probability theory connecting explicit two-sided sub-Gaussian tail bounds
(`ProbabilityTheory.HasCenteredSubgaussianTail`) to second and fourth moments, sub-Gaussian and
squared sub-exponential moment-generating functions, and finite-dimensional Euclidean norm
concentration:

1. **Centered sub-Gaussian tail predicate (`ProbabilityTheory.HasCenteredSubgaussianTail`)**:
   `0 < C`, `0 < σ`, `AEStronglyMeasurable X μ`, `∫ ω, X ω ∂μ = 0`, and two-sided real-valued
   tail decay `μ.real {ω | t < ±X ω} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2))` for all `t > 0`,
   with algebraic closure (`.neg`, `.const_mul`, `.mono`, `.congr_ae`), positive-threshold weak
   exceedance (`.measureReal_abs_ge_le` guarded by `0 < t` and `[IsFiniteMeasure μ]`), and
   layer-cake integrability (`.integrable`).
2. **Scalar 2nd and 4th moments via layer-cake**:
   `HasCenteredSubgaussianTail.integrable_sq`, `HasCenteredSubgaussianTail.integral_sq_le`
   (`≤ 4 * C * σ ^ 2`), `HasCenteredSubgaussianTail.memLp_four`,
   `HasCenteredSubgaussianTail.integrable_pow_four`, and
   `HasCenteredSubgaussianTail.integral_pow_four_le` (`≤ 32 * C * σ ^ 4`).
3. **Scalar tail to MGF and squared sub-exponential MGF**:
   extending the $\psi_2$-Orlicz tail bridge to positive thresholds (`t > 0`, valid for all
   `C > 0`), deriving `HasCenteredSubgaussianTail.hasSubgaussianMGF` with explicit variance proxy
   `18 * (1 + 2 * C) * (2 * σ ^ 2)` and `HasCenteredSubgaussianTail.hasSubexponentialMGF_sq` with
   parameter `3 * (√(1 + 2 * C) * √2 * σ) ^ 2`.
4. **Vector extensions via directional tails (`EuclideanSpace ℝ (Fin d)`)**:
   `isSubgaussianVec_of_directional_tail`, `integral_norm_sq_le_of_directional_tail`,
   `integral_norm_pow_four_le_of_directional_tail`, and $\varepsilon$-net norm concentration keeping
   the prefactor `C` outside the exponent (`measureReal_norm_gt_le_of_isCover_sphere`,
   `measureReal_norm_gt_le_euclideanSpace`, `measureReal_norm_gt_le_euclideanSpace_one`).
5. **Constructive positive and negative witnesses**:
   standard Gaussian (`gaussianReal 0 1`) with `(C, σ) = (1 / 2, 1)`, Dirac at `1`, and a nonzero
   constant witness.

## Main declarations

- `ProbabilityTheory.HasCenteredSubgaussianTail`,
  `ProbabilityTheory.hasCenteredSubgaussianTail_def`,
  `ProbabilityTheory.hasCenteredSubgaussianTail_iff`,
  `ProbabilityTheory.HasCenteredSubgaussianTail.neg`,
  `ProbabilityTheory.HasCenteredSubgaussianTail.const_mul`,
  `ProbabilityTheory.HasCenteredSubgaussianTail.mono`,
  `ProbabilityTheory.HasCenteredSubgaussianTail.integrable`,
  `ProbabilityTheory.HasCenteredSubgaussianTail.measureReal_abs_gt_le`,
  `ProbabilityTheory.HasCenteredSubgaussianTail.measureReal_abs_ge_le`,
  `ProbabilityTheory.HasSubgaussianMGF.hasCenteredSubgaussianTail`.
- `ProbabilityTheory.HasCenteredSubgaussianTail.integrable_sq`,
  `ProbabilityTheory.HasCenteredSubgaussianTail.integral_sq_le`,
  `ProbabilityTheory.HasCenteredSubgaussianTail.memLp_four`,
  `ProbabilityTheory.HasCenteredSubgaussianTail.integrable_pow_four`,
  `ProbabilityTheory.HasCenteredSubgaussianTail.integral_pow_four_le`.
- `ProbabilityTheory.eLuxemburgNorm_expPowerYoung_two_le_of_pos_tail`,
  `ProbabilityTheory.hasSubexponentialMGF_of_nonneg_eLuxemburgNorm_expPowerYoung_one`,
  `ProbabilityTheory.HasCenteredSubgaussianTail.hasSubgaussianMGF`,
  `ProbabilityTheory.HasCenteredSubgaussianTail.hasSubexponentialMGF_sq`.
- `ProbabilityTheory.isSubgaussianVec_of_directional_tail`,
  `ProbabilityTheory.integral_norm_sq_le_of_directional_tail`,
  `ProbabilityTheory.integral_norm_pow_four_le_of_directional_tail`,
  `ProbabilityTheory.measureReal_norm_gt_le_of_isCover_sphere`,
  `ProbabilityTheory.measureReal_norm_gt_le_euclideanSpace`,
  `ProbabilityTheory.measureReal_norm_gt_le_euclideanSpace_one`.
- `ProbabilityTheory.hasCenteredSubgaussianTail_id_gaussianReal_zero_one`,
  `ProbabilityTheory.not_hasCenteredSubgaussianTail_dirac_one`,
  `ProbabilityTheory.not_hasCenteredSubgaussianTail_const_of_ne_zero`.

## References

* Abhinav Chakraborty, Subha Maity, *The Statistical Cost of Adaptation in Multi-Source Transfer
  Learning*, arXiv:2605.09471 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Centered Sub-Gaussian Tail Predicate and Basic API -/

section TailPredicate

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real random variable $X : \Omega \to \mathbb{R}$ has **centered sub-Gaussian tails** with
prefactor $C > 0$ and scale $\sigma > 0$ under $\mu$ if it is $\mu$-a.e. strongly measurable,
centered ($\int X\,d\mu = 0$), and satisfies
$\mu^{\mathrm{real}}\{X > t\} \le C e^{-t^2/(2\sigma^2)}$ and
$\mu^{\mathrm{real}}\{-X > t\} \le C e^{-t^2/(2\sigma^2)}$ for all $t > 0$. -/
def HasCenteredSubgaussianTail (X : Ω → ℝ) (C σ : ℝ) (μ : Measure Ω := by volume_tac) : Prop :=
  0 < C ∧ 0 < σ ∧ AEStronglyMeasurable X μ ∧ (∫ ω, X ω ∂μ = 0) ∧
    ∀ t : ℝ, 0 < t →
      μ.real {ω | t < X ω} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) ∧
      μ.real {ω | t < -X ω} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2))

/-- Definitional expansion of `ProbabilityTheory.HasCenteredSubgaussianTail`. -/
lemma hasCenteredSubgaussianTail_def (X : Ω → ℝ) (C σ : ℝ) (μ : Measure Ω) :
    HasCenteredSubgaussianTail X C σ μ =
      (0 < C ∧ 0 < σ ∧ AEStronglyMeasurable X μ ∧ (∫ ω, X ω ∂μ = 0) ∧
        ∀ t : ℝ, 0 < t →
          μ.real {ω | t < X ω} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) ∧
          μ.real {ω | t < -X ω} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := rfl

/-- Logical equivalence characterizing `ProbabilityTheory.HasCenteredSubgaussianTail`. -/
@[simp, grind =]
theorem hasCenteredSubgaussianTail_iff (X : Ω → ℝ) (C σ : ℝ) (μ : Measure Ω) :
    HasCenteredSubgaussianTail X C σ μ ↔
      0 < C ∧ 0 < σ ∧ AEStronglyMeasurable X μ ∧ (∫ ω, X ω ∂μ = 0) ∧
        ∀ t : ℝ, 0 < t →
          μ.real {ω | t < X ω} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) ∧
          μ.real {ω | t < -X ω} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := Iff.rfl

namespace HasCenteredSubgaussianTail

variable {X Y : Ω → ℝ} {C σ : ℝ} {μ : Measure Ω}

/-- Positivity of the tail prefactor $C$ in `HasCenteredSubgaussianTail X C σ μ`. -/
theorem pos_const (h : HasCenteredSubgaussianTail X C σ μ) : 0 < C := h.1

/-- Positivity of the tail scale $\sigma$ in `HasCenteredSubgaussianTail X C σ μ`. -/
theorem pos_scale (h : HasCenteredSubgaussianTail X C σ μ) : 0 < σ := h.2.1

/-- Almost-everywhere strong measurability extracted from `HasCenteredSubgaussianTail`. -/
theorem aestronglyMeasurable (h : HasCenteredSubgaussianTail X C σ μ) :
    AEStronglyMeasurable X μ := h.2.2.1

/-- Almost-everywhere measurability extracted from `HasCenteredSubgaussianTail`. -/
theorem aemeasurable (h : HasCenteredSubgaussianTail X C σ μ) : AEMeasurable X μ :=
  h.aestronglyMeasurable.aemeasurable

/-- Vanishing expectation extracted from `HasCenteredSubgaussianTail`. -/
theorem integral_eq_zero (h : HasCenteredSubgaussianTail X C σ μ) : ∫ ω, X ω ∂μ = 0 := h.2.2.2.1

/-- Upper-tail probability bound $\mu^{\mathrm{real}}\{X > t\} \le C e^{-t^2/(2\sigma^2)}$
for $t > 0$. -/
theorem measureReal_gt_le (h : HasCenteredSubgaussianTail X C σ μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < X ω} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := (h.2.2.2.2 t ht).1

/-- Lower-tail probability bound $\mu^{\mathrm{real}}\{-X > t\} \le C e^{-t^2/(2\sigma^2)}$
for $t > 0$. -/
theorem measureReal_neg_gt_le (h : HasCenteredSubgaussianTail X C σ μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < -X ω} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := (h.2.2.2.2 t ht).2

/-- Negation preserves `HasCenteredSubgaussianTail`. -/
theorem neg (h : HasCenteredSubgaussianTail X C σ μ) : HasCenteredSubgaussianTail (-X) C σ μ := by
  refine ⟨h.pos_const, h.pos_scale, h.aestronglyMeasurable.neg, ?_, fun t ht ↦ ?_⟩
  · change ∫ ω, -X ω ∂μ = 0
    rw [MeasureTheory.integral_neg, h.integral_eq_zero, neg_zero]
  · exact ⟨by simpa [Pi.neg_apply] using h.measureReal_neg_gt_le ht,
      by simpa [Pi.neg_apply, neg_neg] using h.measureReal_gt_le ht⟩

/-- Nonzero scalar multiplication scales the scale parameter $\sigma$ to $|c| \sigma$. -/
theorem const_mul (h : HasCenteredSubgaussianTail X C σ μ) {c : ℝ} (hc : c ≠ 0) :
    HasCenteredSubgaussianTail (fun ω ↦ c * X ω) C (|c| * σ) μ := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  refine ⟨h.pos_const, mul_pos hc_pos h.pos_scale, h.aestronglyMeasurable.const_mul c, ?_,
    fun t ht ↦ ?_⟩
  · rw [MeasureTheory.integral_const_mul, h.integral_eq_zero, mul_zero]
  · have htc : 0 < t / |c| := div_pos ht hc_pos
    have hexp : -(t / |c|) ^ 2 / (2 * σ ^ 2) = -t ^ 2 / (2 * (|c| * σ) ^ 2) := by
      rw [div_pow, sq_abs, mul_pow, sq_abs]; field_simp [hc, h.pos_scale.ne']
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos'
    · have h1 : {ω | t < c * X ω} = {ω | t / |c| < -X ω} := by
        ext ω; simp only [Set.mem_ofPred_eq]; rw [div_lt_iff₀ hc_pos, abs_of_neg hc_neg]
        exact ⟨fun hlt ↦ by linarith [show (-X ω) * (-c) = c * X ω by ring],
          fun hlt ↦ by linarith [show (-X ω) * (-c) = c * X ω by ring]⟩
      have h2 : {ω | t < -(c * X ω)} = {ω | t / |c| < X ω} := by
        ext ω; simp only [Set.mem_ofPred_eq]; rw [div_lt_iff₀ hc_pos, abs_of_neg hc_neg]
        exact ⟨fun hlt ↦ by linarith [show X ω * (-c) = -(c * X ω) by ring],
          fun hlt ↦ by linarith [show X ω * (-c) = -(c * X ω) by ring]⟩
      rw [h1, h2, ← hexp]; exact ⟨h.measureReal_neg_gt_le htc, h.measureReal_gt_le htc⟩
    · have h1 : {ω | t < c * X ω} = {ω | t / |c| < X ω} := by
        ext ω; simp only [Set.mem_ofPred_eq]; rw [div_lt_iff₀ hc_pos, abs_of_pos hc_pos', mul_comm]
      have h2 : {ω | t < -(c * X ω)} = {ω | t / |c| < -X ω} := by
        ext ω; simp only [Set.mem_ofPred_eq]; rw [div_lt_iff₀ hc_pos, abs_of_pos hc_pos']
        exact ⟨fun hlt ↦ by linarith [show (-X ω) * c = -(c * X ω) by ring],
          fun hlt ↦ by linarith [show (-X ω) * c = -(c * X ω) by ring]⟩
      rw [h1, h2, ← hexp]; exact ⟨h.measureReal_gt_le htc, h.measureReal_neg_gt_le htc⟩

/-- Monotonicity of `HasCenteredSubgaussianTail` in the prefactor $C$ and scale $\sigma$. -/
theorem mono (h : HasCenteredSubgaussianTail X C σ μ) {C' σ' : ℝ}
    (hC : C ≤ C') (hσ : σ ≤ σ') : HasCenteredSubgaussianTail X C' σ' μ := by
  have hC' : 0 < C' := h.pos_const.trans_le hC
  have hσ' : 0 < σ' := h.pos_scale.trans_le hσ
  have hσ_pos := h.pos_scale
  refine ⟨hC', hσ', h.aestronglyMeasurable, h.integral_eq_zero, fun t ht ↦ ?_⟩
  have hexp : Real.exp (-t ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-t ^ 2 / (2 * σ' ^ 2)) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ_pos.le hσ 2) zero_le_two)
  have hmul : C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) ≤ C' * Real.exp (-t ^ 2 / (2 * σ' ^ 2)) :=
    mul_le_mul hC hexp (Real.exp_nonneg _) hC'.le
  exact ⟨(h.measureReal_gt_le ht).trans hmul, (h.measureReal_neg_gt_le ht).trans hmul⟩

/-- Almost-everywhere equality invariance for `HasCenteredSubgaussianTail`. -/
theorem congr_ae (h : HasCenteredSubgaussianTail X C σ μ) (hXY : X =ᵐ[μ] Y) :
    HasCenteredSubgaussianTail Y C σ μ := by
  refine ⟨h.pos_const, h.pos_scale, h.aestronglyMeasurable.congr hXY, ?_, fun t ht ↦ ?_⟩
  · rw [← MeasureTheory.integral_congr_ae hXY, h.integral_eq_zero]
  · have hm1 : μ.real {ω | t < Y ω} = μ.real {ω | t < X ω} :=
      measureReal_congr (hXY.symm.mono fun _ hω ↦ by simp only [Set.mem_ofPred_eq, hω])
    have hm2 : μ.real {ω | t < -Y ω} = μ.real {ω | t < -X ω} :=
      measureReal_congr (hXY.symm.mono fun _ hω ↦ by simp only [Set.mem_ofPred_eq, hω])
    rw [hm1, hm2]; exact ⟨h.measureReal_gt_le ht, h.measureReal_neg_gt_le ht⟩

/-- Two-sided strict-exceedance tail bound: for every $t > 0$,
$\mu^{\mathrm{real}}\{|X| > t\} \le 2 C e^{-t^2 / (2\sigma^2)}$. -/
theorem measureReal_abs_gt_le (h : HasCenteredSubgaussianTail X C σ μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < |X ω|} ≤ 2 * C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  have hset : {ω | t < |X ω|} = {ω | t < X ω} ∪ {ω | t < -X ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs]
  rw [hset]
  calc
    μ.real ({ω | t < X ω} ∪ {ω | t < -X ω})
        ≤ μ.real {ω | t < X ω} + μ.real {ω | t < -X ω} := measureReal_union_le _ _
    _ ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) + C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
          add_le_add (h.measureReal_gt_le ht) (h.measureReal_neg_gt_le ht)
    _ = 2 * C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by ring

/-- One-sided weak-exceedance tail bound on a finite measure space ($t > 0$):
$\mu^{\mathrm{real}}\{X \ge t\} \le C e^{-t^2 / (2\sigma^2)}$. -/
theorem measureReal_ge_le [IsFiniteMeasure μ] (h : HasCenteredSubgaussianTail X C σ μ)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ X ω} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  let s : ℕ → ℝ := fun n ↦ t * (1 - 1 / ((n : ℝ) + 2))
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ mul_pos ht
    (sub_pos.mpr ((one_div_lt_one_div_of_lt one_pos (by linarith)).trans_eq one_div_one))
  have hs_lt : ∀ n : ℕ, s n < t := fun n ↦ mul_lt_of_lt_one_right ht (sub_lt_self 1 (by positivity))
  have hle : ∀ n : ℕ, μ.real {ω | t ≤ X ω} ≤ C * Real.exp (-(s n) ^ 2 / (2 * σ ^ 2)) :=
    fun n ↦ (measureReal_mono (fun _ hω ↦ (hs_lt n).trans_le hω)).trans
      (h.measureReal_gt_le (hs_pos n))
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hs_tend : Tendsto s atTop (𝓝 t) := by
    rw [← mul_one t, ← sub_zero (1 : ℝ)]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
  exact ge_of_tendsto (tendsto_const_nhds.mul
    (Real.continuous_exp.continuousAt.tendsto.comp
      (((hs_tend.pow 2).neg).div_const (2 * σ ^ 2))))
    (Eventually.of_forall hle)

/-- Two-sided weak-exceedance tail bound on a finite measure space: for every $t > 0$,
$\mu^{\mathrm{real}}\{|X| \ge t\} \le 2 C e^{-t^2 / (2\sigma^2)}$. Notice the strict positivity
guard $0 < t$: at $t = 0$, $\mu^{\mathrm{real}}(\Omega)$ can exceed $2 C$ when $C < 1/2$. -/
theorem measureReal_abs_ge_le [IsFiniteMeasure μ] (h : HasCenteredSubgaussianTail X C σ μ)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := fun _ hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs] at hω ⊢; exact hω
  calc
    μ.real {ω | t ≤ |X ω|}
        ≤ μ.real ({ω | t ≤ X ω} ∪ {ω | t ≤ -X ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ X ω} + μ.real {ω | t ≤ -X ω} := measureReal_union_le _ _
    _ ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) + C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
          add_le_add (h.measureReal_ge_le ht) (h.neg.measureReal_ge_le ht)
    _ = 2 * C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by ring

/-- Layer-cake integrability: on a finite measure space, `HasCenteredSubgaussianTail X C σ μ`
implies `Integrable X μ`. -/
theorem integrable [IsFiniteMeasure μ] (h : HasCenteredSubgaussianTail X C σ μ) :
    Integrable X μ := by
  refine ⟨h.aestronglyMeasurable, ?_⟩
  have hlint : ∫⁻ ω, ‖X ω‖ₑ ∂μ = ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < |X ω|} := by
    rw [show (∫⁻ ω, ‖X ω‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal |X ω| ∂μ from
      lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal_abs (X ω)]
    exact lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun ω ↦ abs_nonneg (X ω))
      h.aestronglyMeasurable.norm.aemeasurable
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos h.pos_scale
  let K₀ : ℝ := 2 * C * Real.exp (1 / (2 * σ ^ 2))
  have hmono :
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < |X ω|} ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (K₀ * Real.exp (-(σ ^ 2)⁻¹ * t)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    refine (ENNReal.ofReal_le_ofReal (h.measureReal_abs_gt_le (Set.mem_Ioi.mp ht))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hexp_arg : -t ^ 2 / (2 * σ ^ 2) ≤ 1 / (2 * σ ^ 2) + -(σ ^ 2)⁻¹ * t := by
      have hnum : -t ^ 2 ≤ 1 - 2 * t := by linarith [sq_nonneg (t - 1)]
      calc
        -t ^ 2 / (2 * σ ^ 2) ≤ (1 - 2 * t) / (2 * σ ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        _ = 1 / (2 * σ ^ 2) + -(σ ^ 2)⁻¹ * t := by field_simp [hσ2.ne']; ring
    calc
      2 * C * Real.exp (-t ^ 2 / (2 * σ ^ 2))
          ≤ 2 * C * Real.exp (1 / (2 * σ ^ 2) + -(σ ^ 2)⁻¹ * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg)
              (mul_nonneg zero_le_two h.pos_const.le)
      _ = K₀ * Real.exp (-(σ ^ 2)⁻¹ * t) := by dsimp only [K₀]; rw [Real.exp_add]; ring
  have hint_exp :
      IntegrableOn (fun t : ℝ ↦ K₀ * Real.exp (-(σ ^ 2)⁻¹ * t)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (inv_pos.mpr hσ2)).const_mul K₀
  rw [hasFiniteIntegral_def, hlint]
  refine hmono.trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h.pos_const.le) (Real.exp_nonneg _))
        (Real.exp_nonneg _))]
  exact ENNReal.ofReal_lt_top

end HasCenteredSubgaussianTail

/-- Constructor from a two-sided absolute-value tail bound on a finite measure space. -/
theorem hasCenteredSubgaussianTail_of_abs_gt_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (hX : AEStronglyMeasurable X μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (htail : ∀ t : ℝ, 0 < t → μ.real {ω | t < |X ω|} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :
    HasCenteredSubgaussianTail X C σ μ := by
  refine ⟨hC, hσ, hX, hmean, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact (measureReal_mono fun ω hω ↦
      (Set.mem_ofPred_eq.mp hω).trans_le (le_abs_self (X ω))).trans (htail t ht)
  · exact (measureReal_mono fun ω hω ↦
      (Set.mem_ofPred_eq.mp hω).trans_le (neg_le_abs (X ω))).trans (htail t ht)

/-- Bridge from Mathlib's `HasSubgaussianMGF` (with positive variance proxy $c > 0$) to
`HasCenteredSubgaussianTail X 1 (√c) μ`. -/
theorem HasSubgaussianMGF.hasCenteredSubgaussianTail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) (hc : 0 < c) :
    HasCenteredSubgaussianTail X 1 (√(c : ℝ)) μ := by
  have hc' : (0 : ℝ) < c := mod_cast hc
  refine ⟨zero_lt_one, Real.sqrt_pos.mpr hc', h.aestronglyMeasurable, h.integral_eq_zero,
    fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [one_mul, Real.sq_sqrt hc'.le]
    exact (measureReal_mono fun _ hω ↦ (Set.mem_ofPred_eq.mp hω).le).trans
      (h.measure_ge_le_of_pos hc ht.le)
  · rw [one_mul, Real.sq_sqrt hc'.le]
    exact (measureReal_mono fun _ hω ↦ (Set.mem_ofPred_eq.mp hω).le).trans
      (h.neg.measure_ge_le_of_pos hc ht.le)

end TailPredicate

/-! ### 2. Scalar Second and Fourth Moments via Layer-Cake -/

section ScalarMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {C σ : ℝ}

private lemma lintegral_abs_rpow_le_of_tail [IsFiniteMeasure μ]
    (h : HasCenteredSubgaussianTail X C σ μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ ≤
      ENNReal.ofReal (2 * C * p) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (p - 1) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (ae_of_all _ fun ω ↦ abs_nonneg (X ω)) h.aestronglyMeasurable.norm.aemeasurable hp]
  have hmono :
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < |X ω|} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (2 * C) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (p - 1) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
    have hm : AEMeasurable
        (fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 1) * Real.exp (-t ^ 2 / (2 * σ ^ 2))))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_id.pow_const (p - 1)).mul
          (Real.continuous_exp.measurable.comp
            ((measurable_id.pow_const 2).neg.div_const (2 * σ ^ 2))))).aemeasurable
    rw [← lintegral_const_mul'' (ENNReal.ofReal (2 * C)) hm]
    refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
    have hC0 : 0 ≤ C := h.pos_const.le
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    refine (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (h.measureReal_abs_gt_le (Set.mem_Ioi.mp ht))) zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  calc
    ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < |X ω|} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * (ENNReal.ofReal (2 * C) *
            ∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (p - 1) * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) :=
          mul_le_mul_of_nonneg_left hmono zero_le
    _ = ENNReal.ofReal (2 * C * p) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (p - 1) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_comm p (2 * C)]

private lemma integral_Ioi_mul_exp_neg_div_sq {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t ^ 2 / (2 * σ ^ 2))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t ^ 2 / (2 * σ ^ 2)) = σ ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ -σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt F (t * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * σ ^ 2)) (-t / σ ^ 2) t :=
      (((hasDerivAt_pow 2 t).neg).div_const (2 * σ ^ 2)).congr_deriv
        (by simp only [Nat.add_one_sub_one, pow_one]; field_simp [hσ.ne']; ring)
    exact (h1.exp.const_mul (-σ ^ 2)).congr_deriv (by field_simp [hσ.ne'])
  have htend_arg : Tendsto (fun t : ℝ ↦ -t ^ 2 / (2 * σ ^ 2)) atTop atBot := by
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2 / (2 * σ ^ 2)) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    exact (tendsto_neg_atTop_atBot.comp hsq).congr fun t ↦ by dsimp; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (Real.tendsto_exp_atBot.comp htend_arg).const_mul (-σ ^ 2)
  have hint : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t ^ 2 / (2 * σ ^ 2))) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg
      ((Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _)).const_mul
        _).continuousWithinAt
      (fun t _ ↦ hderiv t)
      (fun t ht ↦ mul_nonneg (Set.mem_Ioi.mp ht).le (Real.exp_nonneg _)) htend
  refine ⟨hint, (integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint htend).trans ?_⟩
  simp [F]

private lemma integral_Ioi_pow_three_mul_exp_neg_div_sq {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t ^ 3 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) = 2 * σ ^ 4 := by
  let G : ℝ → ℝ := fun t ↦ -(t ^ 2 + 2 * σ ^ 2) * σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt G (t ^ 3 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 + 2 * σ ^ 2) * σ ^ 2) (-2 * t * σ ^ 2) t :=
      ((((hasDerivAt_pow 2 t).add_const (2 * σ ^ 2)).neg).mul_const (σ ^ 2)).congr_deriv
        (by simp only [Nat.add_one_sub_one, pow_one]; ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * σ ^ 2)))
        ((-t / σ ^ 2) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t :=
      ((((hasDerivAt_pow 2 t).neg).div_const (2 * σ ^ 2)).exp).congr_deriv
        (by simp only [Pi.neg_apply, Nat.add_one_sub_one, pow_one]; field_simp [hσ.ne']; ring)
    exact (h1.mul h2).congr_deriv (by field_simp [hσ.ne']; ring)
  have htend : Tendsto G atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ t ^ 2 / (2 * σ ^ 2)) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    have h1 : Tendsto (fun t : ℝ ↦ (t ^ 2 / (2 * σ ^ 2)) ^ 1 *
        Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp harg
    have h0 : Tendsto (fun t : ℝ ↦ (t ^ 2 / (2 * σ ^ 2)) ^ 0 *
        Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp harg
    have hcomb := (h1.const_mul (-2 * σ ^ 4)).add (h0.const_mul (-2 * σ ^ 4))
    rw [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun t ↦ ?_
    dsimp only [G]; rw [pow_one, pow_zero, one_mul, neg_div]; field_simp [hσ.ne']; ring
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg
      ((((continuous_pow 2).add continuous_const).neg.mul continuous_const).mul
        (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _))).continuousWithinAt
      (fun t _ ↦ hderiv t)
      (fun t ht ↦ mul_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le 3) (Real.exp_nonneg _)) htend
  refine ⟨hint, (integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint htend).trans ?_⟩
  simp [G]; ring

private lemma lintegral_sq_le_of_tail [IsFiniteMeasure μ]
    (h : HasCenteredSubgaussianTail X C σ μ) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ ≤ ENNReal.ofReal (4 * C * σ ^ 2) := by
  have heq : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ = ∫⁻ ω, ENNReal.ofReal (|X ω| ^ (2 : ℝ)) ∂μ :=
    lintegral_congr fun ω ↦ by rw [Real.rpow_two, sq_abs]
  rw [heq]
  refine (lintegral_abs_rpow_le_of_tail h zero_lt_two).trans ?_
  obtain ⟨hint, hval⟩ := integral_Ioi_mul_exp_neg_div_sq h.pos_scale
  have hrhs :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ ((2 : ℝ) - 1) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
        ENNReal.ofReal (σ ^ 2) := by
    have hcongr :
        ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ ((2 : ℝ) - 1) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        simp [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg (Set.mem_Ioi.mp ht).le (Real.exp_nonneg _)), hval]
  rw [hrhs, ← ENNReal.ofReal_mul (by have := h.pos_const; positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma lintegral_pow_four_le_of_tail [IsFiniteMeasure μ]
    (h : HasCenteredSubgaussianTail X C σ μ) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ ≤ ENNReal.ofReal (16 * C * σ ^ 4) := by
  have heq : ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ = ∫⁻ ω, ENNReal.ofReal (|X ω| ^ (4 : ℝ)) ∂μ :=
    lintegral_congr fun ω ↦ by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, (by decide : Even 4).pow_abs]
  rw [heq]
  refine (lintegral_abs_rpow_le_of_tail h (by norm_num)).trans ?_
  obtain ⟨hint, hval⟩ := integral_Ioi_pow_three_mul_exp_neg_div_sq h.pos_scale
  have hrhs :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ ((4 : ℝ) - 1) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
        ENNReal.ofReal (2 * σ ^ 4) := by
    have hcongr :
        ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ ((4 : ℝ) - 1) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ 3 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le 3) (Real.exp_nonneg _)), hval]
  rw [hrhs, ← ENNReal.ofReal_mul (by have := h.pos_const; positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

namespace HasCenteredSubgaussianTail

/-- On a finite measure space, `HasCenteredSubgaussianTail X C σ μ` implies square-integrability
`Integrable (fun ω ↦ X ω ^ 2) μ`. -/
theorem integrable_sq [IsFiniteMeasure μ] (h : HasCenteredSubgaussianTail X C σ μ) :
    Integrable (fun ω ↦ X ω ^ 2) μ :=
  (lintegral_ofReal_ne_top_iff_integrable
    ((continuous_pow 2).comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ sq_nonneg (X ω))).mp
    ((lintegral_sq_le_of_tail h).trans_lt ENNReal.ofReal_lt_top).ne

/-- Second-moment upper bound via layer-cake on a finite measure space:
$\int X^2\,d\mu \le 4 C \sigma^2$. -/
theorem integral_sq_le [IsFiniteMeasure μ] (h : HasCenteredSubgaussianTail X C σ μ) :
    ∫ ω, X ω ^ 2 ∂μ ≤ 4 * C * σ ^ 2 := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_sq_le_of_tail h)
  rw [← ofReal_integral_eq_lintegral_ofReal h.integrable_sq (ae_of_all _ fun ω ↦ sq_nonneg (X ω)),
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ sq_nonneg (X ω)),
    ENNReal.toReal_ofReal (by have := h.pos_const; have := h.pos_scale; positivity)] at hle
  exact hle

/-- On a finite measure space, `HasCenteredSubgaussianTail X C σ μ` implies `MemLp X 4 μ`. -/
theorem memLp_four [IsFiniteMeasure μ] (h : HasCenteredSubgaussianTail X C σ μ) :
    MemLp X 4 μ := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) h.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have heq : ∫⁻ ω, ‖X ω‖ₑ ^ (4 : ℝ) ∂μ = ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ :=
    lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, (by decide : Even 4).pow_abs]
  rw [heq]
  exact (lintegral_pow_four_le_of_tail h).trans_lt ENNReal.ofReal_lt_top

/-- On a finite measure space, `HasCenteredSubgaussianTail X C σ μ` implies
`Integrable (fun ω ↦ X ω ^ 4) μ`. -/
theorem integrable_pow_four [IsFiniteMeasure μ] (h : HasCenteredSubgaussianTail X C σ μ) :
    Integrable (fun ω ↦ X ω ^ 4) μ :=
  (lintegral_ofReal_ne_top_iff_integrable
    ((continuous_pow 4).comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ (by decide : Even 4).pow_nonneg (X ω))).mp
    ((lintegral_pow_four_le_of_tail h).trans_lt ENNReal.ofReal_lt_top).ne

/-- Fourth-moment upper bound via layer-cake on a finite measure space:
$\int X^4\,d\mu \le 32 C \sigma^4$. -/
theorem integral_pow_four_le [IsFiniteMeasure μ] (h : HasCenteredSubgaussianTail X C σ μ) :
    ∫ ω, X ω ^ 4 ∂μ ≤ 32 * C * σ ^ 4 := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_pow_four_le_of_tail h)
  rw [← ofReal_integral_eq_lintegral_ofReal h.integrable_pow_four
      (ae_of_all _ fun ω ↦ (by decide : Even 4).pow_nonneg (X ω)),
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ (by decide : Even 4).pow_nonneg (X ω)),
    ENNReal.toReal_ofReal (by have := h.pos_const; have := h.pos_scale; positivity)] at hle
  have h16 : 16 * C * σ ^ 4 ≤ 32 * C * σ ^ 4 := by
    have hCσ : 0 ≤ C * σ ^ 4 := mul_nonneg h.pos_const.le (pow_nonneg h.pos_scale.le 4)
    linarith
  exact hle.trans h16

end HasCenteredSubgaussianTail

end ScalarMoments

/-! ### 3. Scalar Tail to Sub-Gaussian MGF and Squared Sub-Exponential MGF -/

section TailToMGF

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrableOn_Ioi_two_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ (2 * a * t) * Real.exp (-(a * t ^ 2))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (2 * a * t) * Real.exp (-(a * t ^ 2)) = 1 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ -Real.exp (-(a * x ^ 2)))
      ((2 * a * t) * Real.exp (-(a * t ^ 2))) t := fun t ↦
    (((hasDerivAt_pow 2 t).const_mul a).neg.exp.neg).congr_deriv (by norm_num; ring)
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-(a * x ^ 2))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop ha (tendsto_pow_atTop two_ne_zero))).neg
  have hint : IntegrableOn (fun t : ℝ ↦ (2 * a * t) * Real.exp (-(a * t ^ 2))) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg
      (((Real.continuous_exp.comp
        ((continuous_const.mul (continuous_pow 2)).neg)).neg).continuousWithinAt)
      (fun t _ ↦ hderiv t)
      (fun t ht ↦ mul_nonneg (by positivity [Set.mem_Ioi.mp ht]) (Real.exp_nonneg _)) htend
  exact ⟨hint, by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint htend⟩

/-- Positive-threshold strengthening of `eLuxemburgNorm_expPowerYoung_two_le_of_tail`: a tail
bound $\mu(\|X\| \ge t) \le K \exp(-(t/s)^2)$ for all $t > 0$ ($K, s > 0$) implies
$\|X\|_{\psi_2, \mu}^{\mathrm{ext}} \le \sqrt{1 + K}\,s$ without requiring $K \ge 1$ at $t = 0$. -/
theorem eLuxemburgNorm_expPowerYoung_two_le_of_pos_tail {E : Type*} [SeminormedAddCommGroup E]
    {X : Ω → E} {μ : Measure Ω} (hX : AEStronglyMeasurable X μ) {K s : ℝ}
    (hK : 0 < K) (hs : 0 < s)
    (htail : ∀ t : ℝ, 0 < t →
      μ {ω | t ≤ ‖X ω‖} ≤ ENNReal.ofReal (K * Real.exp (-((t / s) ^ 2)))) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≤ ENNReal.ofReal (√(1 + K) * s) := by
  have hc_pos : 0 < √(1 + K) * s := mul_pos (Real.sqrt_pos.mpr (by linarith)) hs
  set c : ℝ≥0 := Real.toNNReal (√(1 + K) * s)
  have hc_coe : (c : ℝ) = √(1 + K) * s := Real.coe_toNNReal _ hc_pos.le
  have hc_nn_pos : 0 < c := Real.toNNReal_pos.mpr hc_pos
  have hc_sq : (c : ℝ) ^ 2 = (1 + K) * s ^ 2 := by
    rw [hc_coe, mul_pow, Real.sq_sqrt (by linarith)]
  rw [← hc_coe, ENNReal.ofReal_coe_nnreal,
    MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung one_le_two) hX
      hc_nn_pos]
  let g : ℝ → ℝ := fun t ↦ (2 * t / (c : ℝ) ^ 2) * Real.exp ((t / (c : ℝ)) ^ 2)
  have hg_cont : Continuous g :=
    ((continuous_const.mul continuous_id |>.div_const _).mul
      (Real.continuous_exp.comp ((continuous_id.div_const _).pow 2)))
  have hftc : ∀ u : ℝ, ∫ t in (0 : ℝ)..u, g t = Real.exp ((u / (c : ℝ)) ^ 2) - 1 := fun u ↦ by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun y : ℝ ↦ Real.exp ((y / (c : ℝ)) ^ 2)) (g x) x := fun x _ ↦
      ((((hasDerivAt_id x).div_const (c : ℝ)).pow 2).exp).congr_deriv (by
        dsimp only [g]; norm_num; ring)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.intervalIntegrable 0 u)
  have hlc := lintegral_comp_eq_lintegral_meas_le_mul μ (f := fun ω ↦ ‖X ω‖)
    (ae_of_all _ fun ω ↦ norm_nonneg (X ω)) hX.norm.aemeasurable
    (fun u _ ↦ hg_cont.intervalIntegrable 0 u)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have ht0 : 0 < t := Set.mem_Ioi.mp ht; dsimp only [g]; positivity)
  have hlhs : ∫⁻ ω, expPowerYoung 2 (‖X ω‖₊ / c) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..‖X ω‖, g t) ∂μ :=
    lintegral_congr fun ω ↦ by
      rw [hftc, expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.rpow_two]
  rw [hlhs, hlc]
  set a : ℝ := K / (c : ℝ) ^ 2
  have ha_pos : 0 < a := div_pos hK (sq_pos_of_pos (NNReal.coe_pos.mpr hc_nn_pos))
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      μ {ω | t ≤ ‖X ω‖} * ENNReal.ofReal (g t) ≤
        ENNReal.ofReal ((2 * a * t) * Real.exp (-(a * t ^ 2))) := fun t ht ↦ by
    have hmul : μ {ω | t ≤ ‖X ω‖} * ENNReal.ofReal (g t) ≤
        ENNReal.ofReal (K * Real.exp (-((t / s) ^ 2))) * ENNReal.ofReal (g t) :=
      mul_le_mul_of_nonneg_right (htail t (Set.mem_Ioi.mp ht)) zero_le
    refine hmul.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [g, a]
    have hcs : (t / (c : ℝ)) ^ 2 - (t / s) ^ 2 = -(K / (c : ℝ) ^ 2 * t ^ 2) := by
      have hc0 : (c : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hc_nn_pos).ne'
      have h1K : (1 + K) ≠ 0 := by linarith
      rw [div_pow, div_pow, hc_sq]; field_simp [hc0, hs.ne', h1K]; ring
    calc
      K * Real.exp (-((t / s) ^ 2)) * ((2 * t / (c : ℝ) ^ 2) * Real.exp ((t / (c : ℝ)) ^ 2))
          = (2 * (K / (c : ℝ) ^ 2) * t) *
              (Real.exp (-((t / s) ^ 2)) * Real.exp ((t / (c : ℝ)) ^ 2)) := by ring
      _ = (2 * (K / (c : ℝ) ^ 2) * t) * Real.exp ((t / (c : ℝ)) ^ 2 - (t / s) ^ 2) := by
            rw [← Real.exp_add]; congr 2; ring
      _ = (2 * (K / (c : ℝ) ^ 2) * t) * Real.exp (-(K / (c : ℝ) ^ 2 * t ^ 2)) := by rw [hcs]
  refine (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)).trans ?_
  obtain ⟨hint_pos, hval_pos⟩ := integrableOn_Ioi_two_mul_exp_neg_sq ha_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hint_pos
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (by positivity [Set.mem_Ioi.mp ht]) (Real.exp_nonneg _)),
    hval_pos, ENNReal.ofReal_one]

/-- Extended $\psi_2$-Orlicz norm bound for a variable satisfying `HasCenteredSubgaussianTail` on
a finite measure space: $\|X\|_{\psi_2, \mu}^{\mathrm{ext}} \le \sqrt{1 + 2 C}\sqrt{2}\sigma$. -/
theorem HasCenteredSubgaussianTail.eLuxemburgNorm_expPowerYoung_two_le {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {C σ : ℝ} (h : HasCenteredSubgaussianTail X C σ μ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≤
      ENNReal.ofReal (√(1 + 2 * C) * √2 * σ) := by
  have htail : ∀ t : ℝ, 0 < t →
      μ {ω | t ≤ ‖X ω‖} ≤ ENNReal.ofReal (2 * C * Real.exp (-((t / (√2 * σ)) ^ 2))) :=
    fun t ht ↦ by
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      refine (ENNReal.ofReal_le_ofReal (h.measureReal_abs_ge_le ht)).trans_eq ?_
      congr 2; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, neg_div]
  exact (eLuxemburgNorm_expPowerYoung_two_le_of_pos_tail h.aestronglyMeasurable
    (mul_pos two_pos h.pos_const) (mul_pos (Real.sqrt_pos.mpr zero_lt_two) h.pos_scale)
    htail).trans_eq (by rw [mul_assoc])

private lemma lintegral_exp_div_sq_le_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {s : ℝ} (hs : 0 < s) (hX : AEStronglyMeasurable X μ)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≤ ENNReal.ofReal s) :
    Integrable (fun ω ↦ Real.exp ((X ω / s) ^ 2)) μ ∧
      ∫ ω, Real.exp ((X ω / s) ^ 2) ∂μ ≤ 2 := by
  set c : ℝ≥0 := Real.toNNReal s
  have hc_coe : (c : ℝ) = s := Real.coe_toNNReal s hs.le
  have hint1 : ∫⁻ ω, expPowerYoung 2 (‖X ω‖₊ / c) ∂μ ≤ 1 :=
    (MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung one_le_two) hX
      (Real.toNNReal_pos.mpr hs)).mp (by rwa [← ENNReal.ofReal_coe_nnreal, hc_coe])
  have hadd : (∫⁻ ω, expPowerYoung 2 (‖X ω‖₊ / c) ∂μ) + ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω / s) ^ 2)) ∂μ := by
    rw [← lintegral_add_right _ measurable_const]
    refine lintegral_congr fun ω ↦ ?_
    have hge1 : 1 ≤ Real.exp ((X ω / s) ^ 2) := Real.one_le_exp (sq_nonneg _)
    rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hc_coe,
      Real.rpow_two, div_pow, sq_abs, ← div_pow,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hge1) zero_le_one, sub_add_cancel]
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω / s) ^ 2)) ∂μ ≤ 2 := by
    rw [← hadd, show (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ) = 1 by simp]
    exact (add_le_add_left hint1 1).trans_eq one_add_one_eq_two
  have hint : Integrable (fun ω ↦ Real.exp ((X ω / s) ^ 2)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (Real.continuous_exp.comp_aestronglyMeasurable
        (((continuous_id.div_const s).pow 2).comp_aestronglyMeasurable hX))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp
      (hlint.trans_lt ENNReal.ofNat_lt_top).ne
  have hreal := ENNReal.toReal_mono ENNReal.ofNat_ne_top
    ((ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).trans_le hlint)
  exact ⟨hint, by rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _),
    ENNReal.toReal_ofNat] at hreal⟩

private lemma nonneg_on_Ici_of_deriv {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t ≥ 0, 0 ≤ f' t) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ f y :=
  hf0.trans (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t).deriv]; exact hf' t (interior_Ici (a := (0 : ℝ)) ▸ ht).le)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy)

private lemma exp_sub_one_sub_le_half_sq_mul_exp_abs_local (y : ℝ) :
    Real.exp y - 1 - y ≤ (1 / 2) * y ^ 2 * Real.exp |y| := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    let g : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 2 * Real.exp t - (Real.exp t - 1 - t)
    let g' : ℝ → ℝ := fun t ↦ (t + (1 / 2) * t ^ 2 - 1) * Real.exp t + 1
    have hgd' : ∀ z : ℝ, HasDerivAt g' ((2 * z + (1 / 2) * z ^ 2) * Real.exp z) z := fun z ↦
      have h1 : HasDerivAt (fun w : ℝ ↦ w + (1 / 2) * w ^ 2 - 1) (1 + z) z :=
        (((hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ))).sub_const
          1).congr_deriv (by simp only [Nat.add_one_sub_one, pow_one]; ring)
      ((h1.mul (Real.hasDerivAt_exp z)).add_const 1).congr_deriv (by ring)
    have hg'_nn : ∀ t ≥ 0, 0 ≤ g' t := fun t ht ↦
      nonneg_on_Ici_of_deriv (by norm_num [g']) hgd' (fun z hz ↦ by positivity) ht
    have hg_nn : 0 ≤ g y := nonneg_on_Ici_of_deriv (by norm_num [g])
      (fun z ↦ by
        have h1 : HasDerivAt (fun w : ℝ ↦ (1 / 2) * w ^ 2 * Real.exp w)
            ((z + (1 / 2) * z ^ 2) * Real.exp z) z :=
          (((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_exp z)).congr_deriv
            (by simp only [Nat.add_one_sub_one, pow_one]; ring)
        exact (h1.sub (((Real.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id z))).congr_deriv
          (by dsimp only [g']; ring))
      hg'_nn hy
    dsimp only [g] at hg_nn; linarith
  · set x : ℝ := -y
    have hx : 0 ≤ x := by linarith
    rw [abs_of_neg hy, show y ^ 2 = x ^ 2 by dsimp only [x]; ring]
    have hk_nn : 0 ≤ (1 / 2) * x ^ 2 - (Real.exp (-x) - 1 + x) :=
      nonneg_on_Ici_of_deriv (f' := fun z ↦ z + Real.exp (-z) - 1) (by norm_num)
        (fun z ↦ (((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).sub
          ((((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).sub_const 1).add
            (hasDerivAt_id z))).congr_deriv
          (by simp only [Nat.add_one_sub_one, pow_one]; ring))
        (fun z _ ↦ by linarith [Real.add_one_le_exp (-z)]) hx
    have h1 : Real.exp y - 1 - y ≤ (1 / 2) * x ^ 2 := by
      dsimp only [x] at hk_nn; rw [show -(-y) = y by ring] at hk_nn; linarith
    exact h1.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hx))

/-- **Scalar centered sub-Gaussian tail to sub-Gaussian MGF**: on a probability space,
`HasCenteredSubgaussianTail X C σ μ` implies `HasSubgaussianMGF X v μ` with explicit variance
proxy $v = 18 (1 + 2 C) (2 \sigma^2)$. -/
theorem HasCenteredSubgaussianTail.hasSubgaussianMGF {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {C σ : ℝ} (h : HasCenteredSubgaussianTail X C σ μ) :
    HasSubgaussianMGF X
      ⟨18 * (1 + 2 * C) * (2 * σ ^ 2),
        mul_nonneg (mul_nonneg (by norm_num) (by linarith [h.pos_const]))
          (mul_nonneg zero_le_two (sq_nonneg σ))⟩ μ := by
  let s : ℝ := √(1 + 2 * C) * √2 * σ
  have hs_pos : 0 < s := by have := h.pos_const; have := h.pos_scale; positivity
  have hs_sq : s ^ 2 = (1 + 2 * C) * (2 * σ ^ 2) := by
    dsimp only [s]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [h.pos_const]), Real.sq_sqrt zero_le_two]
    ring
  obtain ⟨hint_sq, hval_sq⟩ := lintegral_exp_div_sq_le_two hs_pos h.aestronglyMeasurable
    h.eLuxemburgNorm_expPowerYoung_two_le
  have hint_exp : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) μ := fun t ↦
    (hint_sq.const_mul (Real.exp ((t * s) ^ 2 / 4))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (h.aestronglyMeasurable.const_mul t))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq : 0 ≤ (X ω / s - t * s / 2) ^ 2 := sq_nonneg _
        have hmul : t * X ω = (t * s) * (X ω / s) := by field_simp [hs_pos.ne']
        nlinarith)
  refine ⟨hint_exp, fun t ↦ ?_⟩
  change mgf X μ t ≤ Real.exp
    ((⟨18 * (1 + 2 * C) * (2 * σ ^ 2),
      mul_nonneg (mul_nonneg (by norm_num) (by linarith [h.pos_const]))
        (mul_nonneg zero_le_two (sq_nonneg σ))⟩ : ℝ≥0) * t ^ 2 / 2)
  rw [show ((⟨18 * (1 + 2 * C) * (2 * σ ^ 2),
      mul_nonneg (mul_nonneg (by norm_num) (by linarith [h.pos_const]))
        (mul_nonneg zero_le_two (sq_nonneg σ))⟩ : ℝ≥0) : ℝ) * t ^ 2 / 2 =
      9 * s ^ 2 * t ^ 2 by rw [hs_sq]; ring]
  by_cases ht : |t| ≤ 1 / (4 * s)
  · have hts : |t| * s ≤ 1 / 4 := by
      calc |t| * s ≤ (1 / (4 * s)) * s := mul_le_mul_of_nonneg_right ht hs_pos.le
        _ = 1 / 4 := by field_simp [hs_pos.ne']
    have hpt : ∀ ω, Real.exp (t * X ω) - 1 - t * X ω ≤
        Real.exp (1 / 32) * (t * s) ^ 2 * Real.exp ((X ω / s) ^ 2) := fun ω ↦ by
      set u : ℝ := |X ω| / s
      have hu_nn : 0 ≤ u := div_nonneg (abs_nonneg _) hs_pos.le
      have htx_abs : |t * X ω| = (|t| * s) * u := by
        rw [abs_mul]; dsimp only [u]; field_simp [hs_pos.ne']
      have htx_sq : (t * X ω) ^ 2 = (t * s) ^ 2 * u ^ 2 := by
        rw [← sq_abs (t * X ω), htx_abs, mul_pow, mul_pow, sq_abs]; ring
      have hu4 : |t * X ω| ≤ u / 4 := by
        rw [htx_abs]; exact (mul_le_mul_of_nonneg_right hts hu_nn).trans_eq (by ring)
      have hu2 : u ^ 2 ≤ 2 * Real.exp (u ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (u ^ 2 / 2)]
      have hexp_u4 : Real.exp (u / 4) ≤ Real.exp (1 / 32) * Real.exp (u ^ 2 / 2) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; nlinarith [sq_nonneg (u - 1 / 4)]
      have husq : u ^ 2 = (X ω / s) ^ 2 := by dsimp only [u]; rw [div_pow, div_pow, sq_abs]
      have hexp_sq : Real.exp (u ^ 2 / 2) * Real.exp (u ^ 2 / 2) = Real.exp ((X ω / s) ^ 2) := by
        rw [← Real.exp_add, husq]; congr 1; ring
      calc
        Real.exp (t * X ω) - 1 - t * X ω
            ≤ (1 / 2) * (t * X ω) ^ 2 * Real.exp |t * X ω| :=
              exp_sub_one_sub_le_half_sq_mul_exp_abs_local (t * X ω)
        _ = (1 / 2) * (t * s) ^ 2 * (u ^ 2 * Real.exp |t * X ω|) := by rw [htx_sq]; ring
        _ ≤ (1 / 2) * (t * s) ^ 2 * (u ^ 2 * Real.exp (u / 4)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu4) (sq_nonneg u)) (by positivity)
        _ ≤ (1 / 2) * (t * s) ^ 2 *
              ((2 * Real.exp (u ^ 2 / 2)) * (Real.exp (1 / 32) * Real.exp (u ^ 2 / 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hu2 hexp_u4 (Real.exp_nonneg _) (by positivity)) (by positivity)
        _ = Real.exp (1 / 32) * (t * s) ^ 2 * (Real.exp (u ^ 2 / 2) * Real.exp (u ^ 2 / 2)) := by
              ring
        _ = Real.exp (1 / 32) * (t * s) ^ 2 * Real.exp ((X ω / s) ^ 2) := by rw [hexp_sq]
    have hint_1 : Integrable (fun ω ↦ Real.exp (t * X ω) - 1) μ :=
      (hint_exp t).sub (integrable_const 1)
    have hint_lhs : Integrable (fun ω ↦ Real.exp (t * X ω) - 1 - t * X ω) μ :=
      hint_1.sub (h.integrable.const_mul t)
    have hmono := integral_mono hint_lhs (hint_sq.const_mul (Real.exp (1 / 32) * (t * s) ^ 2)) hpt
    have hlhs : ∫ ω, (Real.exp (t * X ω) - 1 - t * X ω) ∂μ = mgf X μ t - 1 := by
      simp only [mgf]
      rw [integral_sub hint_1 (h.integrable.const_mul t),
        integral_sub (hint_exp t) (integrable_const 1), integral_const_mul, integral_const,
        probReal_univ, h.integral_eq_zero, mul_zero, sub_zero, smul_eq_mul, mul_one]
    rw [hlhs, integral_const_mul] at hmono
    have hexp_132 : Real.exp (1 / 32 : ℝ) ≤ 3 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans Real.exp_one_lt_three.le
    have hmgf_le : mgf X μ t ≤ 1 + 9 * s ^ 2 * t ^ 2 := by
      have h1 : Real.exp (1 / 32 : ℝ) * (t * s) ^ 2 * ∫ ω, Real.exp ((X ω / s) ^ 2) ∂μ ≤
          3 * (t * s) ^ 2 * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hexp_132 (sq_nonneg _)) hval_sq
          (integral_nonneg fun _ ↦ Real.exp_nonneg _) (by positivity)
      nlinarith [sq_nonneg (t * s)]
    exact hmgf_le.trans (by linarith [Real.add_one_le_exp (9 * s ^ 2 * t ^ 2)])
  · push Not at ht
    have hts : 1 / 4 < |t| * s := by
      calc 1 / 4 = (1 / (4 * s)) * s := by field_simp [hs_pos.ne']
        _ < |t| * s := mul_lt_mul_of_pos_right ht hs_pos
    have hst2 : 1 / 16 < s ^ 2 * t ^ 2 := by
      have hsq := pow_lt_pow_left₀ hts (by positivity) two_ne_zero
      rw [mul_pow, sq_abs] at hsq; linarith
    let f : Ω → ℝ := fun ω ↦ Real.exp ((X ω / s) ^ 2 / 2)
    have hf_meas : AEStronglyMeasurable f μ :=
      Real.continuous_exp.comp_aestronglyMeasurable
        ((((continuous_id.div_const s).pow 2).div_const 2).comp_aestronglyMeasurable
          h.aestronglyMeasurable)
    have hf_sq : (fun ω ↦ f ω ^ 2) = fun ω ↦ Real.exp ((X ω / s) ^ 2) := by
      ext ω; dsimp only [f]; rw [← exp_natCast_mul]; congr 1; ring
    have hf_memLp : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf_meas).mpr (hf_sq ▸ hint_sq)
    have hf_int_sq : (∫ ω, f ω ∂μ) ^ 2 ≤ 2 := by
      have hvar := variance_nonneg f μ
      rw [variance_eq_sub hf_memLp] at hvar
      simp only [Pi.pow_apply, hf_sq] at hvar
      linarith
    have hf_int_le : ∫ ω, f ω ∂μ ≤ √2 := by
      rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
      exact Real.sqrt_le_sqrt hf_int_sq
    have hpt : ∀ ω, Real.exp (t * X ω) ≤ Real.exp ((t * s) ^ 2 / 2) * f ω := fun ω ↦ by
      dsimp only [f]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (X ω / s - t * s) ^ 2 := sq_nonneg _
      have hmul : t * X ω = (t * s) * (X ω / s) := by field_simp [hs_pos.ne']
      nlinarith
    have hmgf_le : mgf X μ t ≤ Real.exp ((t * s) ^ 2 / 2) * √2 := by
      calc
        mgf X μ t = ∫ ω, Real.exp (t * X ω) ∂μ := rfl
        _ ≤ ∫ ω, Real.exp ((t * s) ^ 2 / 2) * f ω ∂μ :=
              integral_mono (hint_exp t) ((hf_memLp.integrable one_le_two).const_mul _) hpt
        _ = Real.exp ((t * s) ^ 2 / 2) * ∫ ω, f ω ∂μ := integral_const_mul _ _
        _ ≤ Real.exp ((t * s) ^ 2 / 2) * √2 :=
              mul_le_mul_of_nonneg_left hf_int_le (Real.exp_nonneg _)
    have hsqrt2 : √2 ≤ Real.exp (17 / 32 : ℝ) := by
      have h1 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      exact h1.trans ((by norm_num : (3 / 2 : ℝ) ≤ 1 + 17 / 32).trans
        (by linarith [Real.add_one_le_exp (17 / 32 : ℝ)]))
    calc
      mgf X μ t ≤ Real.exp ((t * s) ^ 2 / 2) * √2 := hmgf_le
      _ ≤ Real.exp ((t * s) ^ 2 / 2) * Real.exp ((17 / 2) * s ^ 2 * t ^ 2) :=
            mul_le_mul_of_nonneg_left
              (hsqrt2.trans (Real.exp_le_exp.mpr (by linarith))) (Real.exp_nonneg _)
      _ = Real.exp (9 * s ^ 2 * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring

/-- **Nonnegative $\psi_1$-Orlicz to sub-exponential MGF bridge**: on a probability space, if
$Y \ge 0$ $\mu$-a.e. and $\|Y\|_{\psi_1, \mu}^{\mathrm{ext}} \le K$ ($K > 0$), then $Y$ satisfies
`TauCeti.Probability.HasSubexponentialMGF Y (3 * K) μ`. -/
theorem hasSubexponentialMGF_of_nonneg_eLuxemburgNorm_expPowerYoung_one
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hY : AEStronglyMeasurable Y μ) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) Y μ ≤ ENNReal.ofReal K) :
    TauCeti.Probability.HasSubexponentialMGF Y (3 * K) μ := by
  set c : ℝ≥0 := Real.toNNReal K
  have hc_coe : (c : ℝ) = K := Real.coe_toNNReal K hK.le
  have hint1 : ∫⁻ ω, expPowerYoung 1 (‖Y ω‖₊ / c) ∂μ ≤ 1 :=
    (MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung le_rfl) hY
      (Real.toNNReal_pos.mpr hK)).mp (by rwa [← ENNReal.ofReal_coe_nnreal, hc_coe])
  have hadd : (∫⁻ ω, expPowerYoung 1 (‖Y ω‖₊ / c) ∂μ) + ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (|Y ω| / K)) ∂μ := by
    rw [← lintegral_add_right _ measurable_const]
    refine lintegral_congr fun ω ↦ ?_
    have hge1 : 1 ≤ Real.exp (|Y ω| / K) := Real.one_le_exp (div_nonneg (abs_nonneg _) hK.le)
    rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hc_coe, Real.rpow_one,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hge1) zero_le_one, sub_add_cancel]
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (|Y ω| / K)) ∂μ ≤ 2 := by
    rw [← hadd, show (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ) = 1 by simp]
    exact (add_le_add_left hint1 1).trans_eq one_add_one_eq_two
  have hint_exp : Integrable (fun ω ↦ Real.exp (|Y ω| / K)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((continuous_abs.div_const K).comp_aestronglyMeasurable hY))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp
      (hlint.trans_lt ENNReal.ofNat_lt_top).ne
  have hval_exp : ∫ ω, Real.exp (|Y ω| / K) ∂μ ≤ 2 := by
    have hreal := ENNReal.toReal_mono ENNReal.ofNat_ne_top
      ((ofReal_integral_eq_lintegral_ofReal hint_exp
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).trans_le hlint)
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _),
      ENNReal.toReal_ofNat] at hreal
  have hY_int : Integrable Y μ :=
    (hint_exp.const_mul K).mono' hY (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact ((div_le_iff₀ hK).mp (by linarith [Real.add_one_le_exp (|Y ω| / K)])).trans_eq
        (mul_comm _ _))
  set m : ℝ := ∫ ω, Y ω ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg_of_ae hY_nn
  set m₀ : ℝ := m / K
  have hm₀_nn : 0 ≤ m₀ := div_nonneg hm_nn hK.le
  have hval_exp_Y : ∫ ω, Real.exp (Y ω / K) ∂μ ≤ 2 := by
    have hae : (fun ω ↦ Real.exp (Y ω / K)) =ᵐ[μ] fun ω ↦ Real.exp (|Y ω| / K) :=
      hY_nn.mono fun ω hω ↦ by dsimp only; rw [abs_of_nonneg hω]
    rw [integral_congr_ae hae]
    exact hval_exp
  have hint_exp_Y : Integrable (fun ω ↦ Real.exp (Y ω / K)) μ :=
    hint_exp.congr (hY_nn.mono fun ω hω ↦ by dsimp only; rw [abs_of_nonneg hω])
  have hm₀_le_one : m₀ ≤ 1 := by
    have hpt1 : ∀ ω, 1 + (Y ω / K - m₀) ≤ Real.exp (-m₀) * Real.exp (Y ω / K) := fun ω ↦ by
      rw [← Real.exp_add, show -m₀ + Y ω / K = Y ω / K - m₀ by ring]
      linarith [Real.add_one_le_exp (Y ω / K - m₀)]
    have hint1' : Integrable (fun ω ↦ 1 + (Y ω / K - m₀)) μ :=
      (integrable_const 1).add ((hY_int.div_const K).sub (integrable_const m₀))
    have hmono := integral_mono hint1' (hint_exp_Y.const_mul (Real.exp (-m₀))) hpt1
    have hlhs : ∫ ω, (1 + (Y ω / K - m₀)) ∂μ = 1 := by
      have hint_sub : Integrable (fun ω ↦ Y ω / K - m₀) μ :=
        (hY_int.div_const K).sub (integrable_const m₀)
      rw [integral_add (integrable_const 1) hint_sub,
        integral_sub (hY_int.div_const K) (integrable_const m₀), integral_div, integral_const,
        integral_const, probReal_univ]; simp [m, m₀]
    rw [hlhs, integral_const_mul] at hmono
    have h1 : 1 ≤ Real.exp (-m₀) * 2 :=
      hmono.trans (mul_le_mul_of_nonneg_left hval_exp_Y (Real.exp_nonneg _))
    have hexp_le2 : Real.exp m₀ ≤ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m₀).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
    exact Real.exp_le_exp.mp (hexp_le2.trans (by linarith [Real.add_one_lt_exp one_ne_zero]))
  have h3K : 0 < 3 * K := by positivity
  have hint_t : ∀ t : ℝ, |t| ≤ (3 * K)⁻¹ → Integrable (fun ω ↦ Real.exp (t * (Y ω - m))) μ :=
    fun t ht ↦ by
      have hr13 : |t| * K ≤ 1 / 3 := by
        have := (mul_le_mul_of_nonneg_right ht h3K.le).trans_eq (inv_mul_cancel₀ h3K.ne')
        linarith
      refine (hint_exp.const_mul (Real.exp (m / (3 * K)))).mono'
        (Real.continuous_exp.comp_aestronglyMeasurable
          ((hY.sub aestronglyMeasurable_const).const_mul t)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      have hsub : |Y ω - m| ≤ |Y ω| + m := by
        simpa [abs_of_nonneg hm_nn] using abs_sub (Y ω) m
      have h1 : |t| * |Y ω - m| ≤ (|t| * K) * (|Y ω| / K + m₀) := by
        rw [mul_add]; dsimp only [m₀]; field_simp [hK.ne']
        exact mul_le_mul_of_nonneg_left hsub (abs_nonneg t)
      have h2 : (|t| * K) * (|Y ω| / K + m₀) ≤ (1 / 3) * (|Y ω| / K + m₀) :=
        mul_le_mul_of_nonneg_right hr13 (by positivity)
      have h3 : (1 / 3) * (|Y ω| / K + m₀) ≤ m / (3 * K) + |Y ω| / K := by
        have : m₀ / 3 = m / (3 * K) := by dsimp only [m₀]; ring
        linarith [div_nonneg (abs_nonneg (Y ω)) hK.le]
      exact h1.trans (h2.trans h3)
  refine ⟨h3K, hY_int, hint_t, fun t ht ↦ ?_⟩
  set r : ℝ := |t| * K
  have hr13 : r ≤ 1 / 3 := by
    have := (mul_le_mul_of_nonneg_right ht h3K.le).trans_eq (inv_mul_cancel₀ h3K.ne')
    dsimp only [r]; linarith
  have hpt_ae : ∀ᵐ ω ∂μ, Real.exp (t * (Y ω - m)) - 1 - t * (Y ω - m) ≤
      (9 / 2) * r ^ 2 * Real.exp (|Y ω| / K) := by
    filter_upwards [hY_nn] with ω hω
    set u : ℝ := |Y ω| / K
    have hu_eq : u = Y ω / K := by dsimp only [u]; rw [abs_of_nonneg hω]
    have hdiff_eq : |t * (Y ω - m)| = r * |u - m₀| := by
      rw [abs_mul, hu_eq]; dsimp only [r, m₀]; rw [← sub_div, abs_div, abs_of_pos hK]
      field_simp [hK.ne']
    have hsq_eq : (t * (Y ω - m)) ^ 2 = r ^ 2 * (u - m₀) ^ 2 := by
      rw [← sq_abs (t * (Y ω - m)), hdiff_eq, mul_pow, sq_abs]
    have hcore : (u - m₀) ^ 2 * Real.exp ((1 / 3) * |u - m₀|) ≤ 9 * Real.exp u := by
      by_cases hum : u ≤ m₀
      · have hdiff_le : |u - m₀| ≤ 1 := by
          rw [abs_of_nonpos (sub_nonpos.mpr hum)]; linarith [div_nonneg hω hK.le, hu_eq]
        have hsq_le : (u - m₀) ^ 2 ≤ 1 := by nlinarith [div_nonneg hω hK.le, hu_eq]
        have hexp_le : Real.exp ((1 / 3) * |u - m₀|) ≤ 3 :=
          (Real.exp_le_exp.mpr (by linarith)).trans Real.exp_one_lt_three.le
        have hexp_u : 1 ≤ Real.exp u := Real.one_le_exp (div_nonneg (abs_nonneg _) hK.le)
        nlinarith
      · push Not at hum
        have hdiff_nn : 0 ≤ u - m₀ := sub_nonneg.mpr hum.le
        have hsq_le : (u - m₀) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hdiff_nn (by linarith) 2
        have hexp_le : Real.exp ((1 / 3) * |u - m₀|) ≤ Real.exp ((1 / 3) * u) := by
          rw [abs_of_nonneg hdiff_nn]; exact Real.exp_le_exp.mpr (by linarith)
        have hu_exp : u ^ 2 * Real.exp ((1 / 3) * u) ≤ 9 * Real.exp u := by
          have hsq : ((1 / 3) * u) ^ 2 ≤ (Real.exp ((1 / 3) * u)) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp ((1 / 3) * u)]) 2
          have hexp2 : (Real.exp ((1 / 3) * u)) ^ 2 = Real.exp ((2 / 3) * u) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          have hu2 : u ^ 2 ≤ 9 * Real.exp ((2 / 3) * u) := by rw [hexp2] at hsq; linarith
          exact (mul_le_mul_of_nonneg_right hu2 (Real.exp_nonneg _)).trans_eq (by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
        exact (mul_le_mul hsq_le hexp_le (Real.exp_nonneg _) (sq_nonneg _)).trans hu_exp
    calc
      Real.exp (t * (Y ω - m)) - 1 - t * (Y ω - m)
          ≤ (1 / 2) * (t * (Y ω - m)) ^ 2 * Real.exp |t * (Y ω - m)| :=
            exp_sub_one_sub_le_half_sq_mul_exp_abs_local (t * (Y ω - m))
      _ = (1 / 2) * r ^ 2 * ((u - m₀) ^ 2 * Real.exp (r * |u - m₀|)) := by
            rw [hsq_eq, hdiff_eq]; ring
      _ ≤ (1 / 2) * r ^ 2 * ((u - m₀) ^ 2 * Real.exp ((1 / 3) * |u - m₀|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr13 (abs_nonneg _)))
                (sq_nonneg _)) (by positivity)
      _ ≤ (1 / 2) * r ^ 2 * (9 * Real.exp u) := mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = (9 / 2) * r ^ 2 * Real.exp (|Y ω| / K) := by ring
  have hs1 : Integrable (fun ω ↦ Real.exp (t * (Y ω - m)) - 1) μ :=
    (hint_t t ht).sub (integrable_const 1)
  have hint_sub : Integrable (fun ω ↦ t * (Y ω - m)) μ :=
    (hY_int.sub (integrable_const m)).const_mul t
  have hint_lhs : Integrable (fun ω ↦ Real.exp (t * (Y ω - m)) - 1 - t * (Y ω - m)) μ :=
    hs1.sub hint_sub
  have hmono := integral_mono_ae hint_lhs (hint_exp.const_mul ((9 / 2) * r ^ 2)) hpt_ae
  have hmean_sub : ∫ ω, t * (Y ω - m) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hY_int (integrable_const m), integral_const,
      probReal_univ]; simp [m]
  have hlhs : ∫ ω, (Real.exp (t * (Y ω - m)) - 1 - t * (Y ω - m)) ∂μ =
      mgf (fun ω ↦ Y ω - m) μ t - 1 := by
    simp only [mgf]
    rw [integral_sub hs1 hint_sub, hmean_sub, sub_zero,
      integral_sub (hint_t t ht) (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      mul_one]
  rw [hlhs, integral_const_mul] at hmono
  have hr_sq : 9 * r ^ 2 = (3 * K) ^ 2 * t ^ 2 := by dsimp only [r]; rw [mul_pow, sq_abs]; ring
  change mgf (fun ω ↦ Y ω - m) μ t ≤ Real.exp ((3 * K) ^ 2 * t ^ 2)
  have hmgf_le : mgf (fun ω ↦ Y ω - m) μ t ≤ 1 + (3 * K) ^ 2 * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hval_exp (by positivity : 0 ≤ (9 / 2) * r ^ 2)
    linarith
  exact hmgf_le.trans (by linarith [Real.add_one_le_exp ((3 * K) ^ 2 * t ^ 2)])

/-- **Scalar centered sub-Gaussian tail to squared sub-exponential MGF**: on a probability space,
`HasCenteredSubgaussianTail X C σ μ` implies `X ^ 2` satisfies
`TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ X ω ^ 2) (3 * (√(1 + 2 * C) * √2 * σ) ^ 2) μ`. -/
theorem HasCenteredSubgaussianTail.hasSubexponentialMGF_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {C σ : ℝ} (h : HasCenteredSubgaussianTail X C σ μ) :
    TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ X ω ^ 2)
      (3 * (√(1 + 2 * C) * √2 * σ) ^ 2) μ := by
  let s : ℝ := √(1 + 2 * C) * √2 * σ
  have hs_pos : 0 < s := by have := h.pos_const; have := h.pos_scale; positivity
  have hnorm_sq :
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ X ω ^ 2) μ ≤
        ENNReal.ofReal (s ^ 2) := by
    rw [show (fun ω ↦ X ω ^ 2) = fun ω ↦ X ω * X ω from funext fun ω ↦ sq (X ω)]
    calc
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ X ω * X ω) μ
          ≤ MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ *
              MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ :=
            eLuxemburgNorm_expPowerYoung_one_mul_le h.aestronglyMeasurable h.aestronglyMeasurable
      _ ≤ ENNReal.ofReal s * ENNReal.ofReal s :=
            mul_le_mul' h.eLuxemburgNorm_expPowerYoung_two_le
              h.eLuxemburgNorm_expPowerYoung_two_le
      _ = ENNReal.ofReal (s ^ 2) := by rw [← ENNReal.ofReal_mul hs_pos.le, sq]
  exact hasSubexponentialMGF_of_nonneg_eLuxemburgNorm_expPowerYoung_one (sq_pos_of_pos hs_pos)
    ((continuous_pow 2).comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ sq_nonneg (X ω)) hnorm_sq

end TailToMGF

/-! ### 4. Vector Extensions via Directional Sub-Gaussian Tails -/

section VectorExtensions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extracting `HasCenteredSubgaussianTail` along any unit vector $a$ ($\|a\| = 1$) from
uniform directional sub-Gaussian tails (applied to both $a$ and $-a$). -/
theorem hasCenteredSubgaussianTail_inner_of_directional_tail {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} {Z : Ω → E} {C σ : ℝ}
    (hZ : AEStronglyMeasurable Z μ) (hC : 0 < C) (hσ : 0 < σ)
    (hdir : ∀ a : E, ‖a‖ = 1 → (∫ ω, ⟪a, Z ω⟫_ℝ ∂μ = 0) ∧
      ∀ t : ℝ, 0 < t → μ.real {ω | t < ⟪a, Z ω⟫_ℝ} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
    {a : E} (ha : ‖a‖ = 1) :
    HasCenteredSubgaussianTail (fun ω ↦ ⟪a, Z ω⟫_ℝ) C σ μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪a, Z ω⟫_ℝ) μ :=
    (continuous_const.inner continuous_id).comp_aestronglyMeasurable hZ
  have hneg_norm : ‖-a‖ = 1 := by simpa only [norm_neg] using ha
  refine ⟨hC, hσ, hmeas, (hdir a ha).1, fun t ht ↦ ⟨(hdir a ha).2 t ht, ?_⟩⟩
  simpa only [inner_neg_left] using (hdir (-a) hneg_norm).2 t ht

/-- **Directional tail to sub-Gaussian random vector**: if $Z : \Omega \to E$ has uniform
centered directional sub-Gaussian tails along unit vectors, then $Z$ is sub-Gaussian with
variance proxy $18 (1 + 2 C) (2 \sigma^2)$. -/
theorem isSubgaussianVec_of_directional_tail {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → E} {C σ : ℝ}
    (hZ : AEStronglyMeasurable Z μ) (hC : 0 < C) (hσ : 0 < σ)
    (hdir : ∀ a : E, ‖a‖ = 1 → (∫ ω, ⟪a, Z ω⟫_ℝ ∂μ = 0) ∧
      ∀ t : ℝ, 0 < t → μ.real {ω | t < ⟪a, Z ω⟫_ℝ} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :
    IsSubgaussianVec Z
      ⟨18 * (1 + 2 * C) * (2 * σ ^ 2),
        mul_nonneg (mul_nonneg (by norm_num) (by linarith))
          (mul_nonneg zero_le_two (sq_nonneg σ))⟩ μ := by
  let v : ℝ≥0 := ⟨18 * (1 + 2 * C) * (2 * σ ^ 2),
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg zero_le_two (sq_nonneg σ))⟩
  change IsSubgaussianVec Z v μ
  rw [isSubgaussianVec_iff_forall_norm_le_one]
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0
    simpa only [inner_zero_left] using (HasSubgaussianMGF.fun_zero (Ω := Ω) (μ := μ)).mono zero_le
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let a : E := ‖u‖⁻¹ • u
    have ha : ‖a‖ = 1 := by
      dsimp only [a]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
    have hconst :=
      (hasCenteredSubgaussianTail_inner_of_directional_tail hZ hC hσ hdir ha).hasSubgaussianMGF
        |>.const_mul ‖u‖
    have hr2_le : NNReal.mk (‖u‖ ^ 2) (sq_nonneg ‖u‖) * v ≤ v := by
      have hsq1 : NNReal.mk (‖u‖ ^ 2) (sq_nonneg ‖u‖) ≤ 1 := by
        change ‖u‖ ^ 2 ≤ 1; nlinarith [norm_nonneg u]
      simpa using mul_le_mul_of_nonneg_right hsq1 zero_le
    refine (hconst.mono hr2_le).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [a]
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma norm_sq_eq_fin_sum {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ^ 2 = ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), z⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_single_left, conj_trivial, one_mul]

private lemma norm_pow_four_le_fin_sum {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ^ 4 ≤ (d : ℝ) * ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), z⟫_ℝ ^ 4 := by
  rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, norm_sq_eq_fin_sum]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun i ↦ ⟪EuclideanSpace.single i (1 : ℝ), z⟫_ℝ ^ 2)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  exact hcs.trans_eq (congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring))

/-- Euclidean norm-square integrability under directional sub-Gaussian tails on a finite measure
space. -/
theorem integrable_norm_sq_of_directional_tail {d : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} {C σ : ℝ} (hZ : AEStronglyMeasurable Z μ)
    (hC : 0 < C) (hσ : 0 < σ)
    (hdir : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → (∫ ω, ⟪a, Z ω⟫_ℝ ∂μ = 0) ∧
      ∀ t : ℝ, 0 < t → μ.real {ω | t < ⟪a, Z ω⟫_ℝ} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := by
  rw [show (fun ω ↦ ‖Z ω‖ ^ 2) = fun ω ↦ ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), Z ω⟫_ℝ ^ 2
    from funext fun ω ↦ norm_sq_eq_fin_sum (Z ω)]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (hasCenteredSubgaussianTail_inner_of_directional_tail hZ hC hσ hdir
      (EuclideanSpace.orthonormal_single.1 i)).integrable_sq

/-- Second-moment Euclidean norm bound under directional sub-Gaussian tails:
$\int \|Z\|_2^2\,d\mu \le 4 C d \sigma^2$. -/
theorem integral_norm_sq_le_of_directional_tail {d : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} {C σ : ℝ} (hZ : AEStronglyMeasurable Z μ)
    (hC : 0 < C) (hσ : 0 < σ)
    (hdir : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → (∫ ω, ⟪a, Z ω⟫_ℝ ∂μ = 0) ∧
      ∀ t : ℝ, 0 < t → μ.real {ω | t < ⟪a, Z ω⟫_ℝ} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :
    ∫ ω, ‖Z ω‖ ^ 2 ∂μ ≤ 4 * C * d * σ ^ 2 := by
  rw [show (fun ω ↦ ‖Z ω‖ ^ 2) = fun ω ↦ ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), Z ω⟫_ℝ ^ 2
    from funext fun ω ↦ norm_sq_eq_fin_sum (Z ω),
    integral_finsetSum Finset.univ fun i _ ↦
      (hasCenteredSubgaussianTail_inner_of_directional_tail hZ hC hσ hdir
        (EuclideanSpace.orthonormal_single.1 i)).integrable_sq]
  calc
    ∑ i : Fin d, ∫ ω, ⟪EuclideanSpace.single i (1 : ℝ), Z ω⟫_ℝ ^ 2 ∂μ
        ≤ ∑ _i : Fin d, 4 * C * σ ^ 2 := Finset.sum_le_sum fun i _ ↦
          (hasCenteredSubgaussianTail_inner_of_directional_tail hZ hC hσ hdir
            (EuclideanSpace.orthonormal_single.1 i)).integral_sq_le
    _ = 4 * C * d * σ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Fourth-power Euclidean norm integrability under directional sub-Gaussian tails on a finite
measure space. -/
theorem integrable_norm_pow_four_of_directional_tail {d : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} {C σ : ℝ} (hZ : AEStronglyMeasurable Z μ)
    (hC : 0 < C) (hσ : 0 < σ)
    (hdir : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → (∫ ω, ⟪a, Z ω⟫_ℝ ∂μ = 0) ∧
      ∀ t : ℝ, 0 < t → μ.real {ω | t < ⟪a, Z ω⟫_ℝ} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 4) μ :=
  ((integrable_finsetSum Finset.univ fun i _ ↦
    (hasCenteredSubgaussianTail_inner_of_directional_tail hZ hC hσ hdir
      (EuclideanSpace.orthonormal_single.1 i)).integrable_pow_four).const_mul (d : ℝ)).mono'
    ((continuous_norm.pow 4).comp_aestronglyMeasurable hZ)
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      exact norm_pow_four_le_fin_sum (Z ω))

/-- Fourth-moment Euclidean norm bound under directional sub-Gaussian tails:
$\int \|Z\|_2^4\,d\mu \le 32 C d^2 \sigma^4$. -/
theorem integral_norm_pow_four_le_of_directional_tail {d : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} {C σ : ℝ} (hZ : AEStronglyMeasurable Z μ)
    (hC : 0 < C) (hσ : 0 < σ)
    (hdir : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → (∫ ω, ⟪a, Z ω⟫_ℝ ∂μ = 0) ∧
      ∀ t : ℝ, 0 < t → μ.real {ω | t < ⟪a, Z ω⟫_ℝ} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :
    ∫ ω, ‖Z ω‖ ^ 4 ∂μ ≤ 32 * C * (d : ℝ) ^ 2 * σ ^ 4 := by
  have hint_rhs : Integrable (fun ω ↦ (d : ℝ) * ∑ i : Fin d,
      ⟪EuclideanSpace.single i (1 : ℝ), Z ω⟫_ℝ ^ 4) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (hasCenteredSubgaussianTail_inner_of_directional_tail hZ hC hσ hdir
        (EuclideanSpace.orthonormal_single.1 i)).integrable_pow_four).const_mul (d : ℝ)
  calc
    ∫ ω, ‖Z ω‖ ^ 4 ∂μ
        ≤ ∫ ω, (d : ℝ) * ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), Z ω⟫_ℝ ^ 4 ∂μ :=
          integral_mono (integrable_norm_pow_four_of_directional_tail hZ hC hσ hdir) hint_rhs
            (fun ω ↦ norm_pow_four_le_fin_sum (Z ω))
    _ = (d : ℝ) * ∑ i : Fin d, ∫ ω, ⟪EuclideanSpace.single i (1 : ℝ), Z ω⟫_ℝ ^ 4 ∂μ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
            (hasCenteredSubgaussianTail_inner_of_directional_tail hZ hC hσ hdir
              (EuclideanSpace.orthonormal_single.1 i)).integrable_pow_four]
    _ ≤ (d : ℝ) * ∑ _i : Fin d, 32 * C * σ ^ 4 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            (hasCenteredSubgaussianTail_inner_of_directional_tail hZ hC hσ hdir
              (EuclideanSpace.orthonormal_single.1 i)).integral_pow_four_le) (Nat.cast_nonneg d)
    _ = 32 * C * (d : ℝ) ^ 2 * σ ^ 4 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Sphere-net norm concentration keeping $C$ outside the exponent**: if $N \subseteq
\overline{B}_E(0, 1)$ is a nonempty finite $\varepsilon$-cover of $S_E(0, 1)$ with
$0 \le \varepsilon < 1$ and $Z : \Omega \to E$ satisfies directional upper tail bounds with
$(C, \sigma)$, then for every $t > 0$,
$\mu^{\mathrm{real}}\{\|Z\| > t\} \le |N| C \exp(-(1 - \varepsilon)^2 t^2 / (2 \sigma^2))$. -/
theorem measureReal_norm_gt_le_of_isCover_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → E} {C σ : ℝ}
    (hC : 0 ≤ C)
    (htail : ∀ a : E, ‖a‖ = 1 → ∀ t : ℝ, 0 < t →
      μ.real {ω | t < ⟪a, Z ω⟫_ℝ} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
    {N : Finset E} (hN : N.Nonempty) (hNsub : (N : Set E) ⊆ Metric.closedBall 0 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcover : Metric.IsCover (⟨ε, hε0⟩ : ℝ≥0) (Metric.sphere (0 : E) 1) (N : Set E))
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < ‖Z ω‖} ≤
      (N.card : ℝ) * C * Real.exp (-(1 - ε) ^ 2 * t ^ 2 / (2 * σ ^ 2)) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hsub : {ω | t < ‖Z ω‖} ⊆ ⋃ u ∈ N, {ω | (1 - ε) * t < ⟪u, Z ω⟫_ℝ} := by
    intro ω hω
    have hlt : (1 - ε) * t < (1 - ε) * ‖Z ω‖ := mul_lt_mul_of_pos_left hω h1ε
    have hsup := one_sub_mul_norm_le_sup'_inner_of_isCover_sphere hN hcover (Z ω)
    obtain ⟨u, hu, hlt_u⟩ :=
      (Finset.lt_sup'_iff (H := hN) (f := fun u ↦ ⟪u, Z ω⟫_ℝ)).mp (hlt.trans_le hsup)
    exact Set.mem_biUnion hu hlt_u
  have hterm : ∀ u ∈ N,
      μ.real {ω | (1 - ε) * t < ⟪u, Z ω⟫_ℝ} ≤
        C * Real.exp (-(1 - ε) ^ 2 * t ^ 2 / (2 * σ ^ 2)) := by
    intro u hu
    have hu_le1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp (hNsub (Finset.mem_coe.mpr hu))
    by_cases hu0 : u = 0
    · subst hu0
      have hempty : {ω | (1 - ε) * t < ⟪(0 : E), Z ω⟫_ℝ} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, inner_zero_left, Set.mem_empty_iff_false, iff_false,
          not_lt]
        exact (mul_pos h1ε ht).le
      rw [hempty, measureReal_empty]; exact mul_nonneg hC (Real.exp_nonneg _)
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let a : E := ‖u‖⁻¹ • u
      have ha : ‖a‖ = 1 := by
        dsimp only [a]
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hu_pos.le, inv_mul_cancel₀ hu_pos.ne']
      have hset_u : {ω | (1 - ε) * t < ⟪u, Z ω⟫_ℝ} ⊆ {ω | (1 - ε) * t < ⟪a, Z ω⟫_ℝ} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hpos_val : 0 < (1 - ε) * t := mul_pos h1ε ht
        have hu_eq : ⟪u, Z ω⟫_ℝ = ‖u‖ * ⟪a, Z ω⟫_ℝ := by
          dsimp only [a]
          rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
        rw [hu_eq] at hω
        have h_le : (1 - ε) * t ≤ ‖u‖⁻¹ * ((1 - ε) * t) := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right ((one_le_inv₀ hu_pos).mpr hu_le1) hpos_val.le
        exact h_le.trans_lt ((inv_mul_lt_iff₀ hu_pos).mpr hω)
      refine (measureReal_mono hset_u).trans
        ((htail a ha ((1 - ε) * t) (mul_pos h1ε ht)).trans_eq ?_)
      congr 2; ring
  calc
    μ.real {ω | t < ‖Z ω‖}
        ≤ μ.real (⋃ u ∈ N, {ω | (1 - ε) * t < ⟪u, Z ω⟫_ℝ}) :=
          measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ u ∈ N, μ.real {ω | (1 - ε) * t < ⟪u, Z ω⟫_ℝ} := measureReal_biUnion_finset_le N _
    _ ≤ ∑ _u ∈ N, C * Real.exp (-(1 - ε) ^ 2 * t ^ 2 / (2 * σ ^ 2)) :=
          Finset.sum_le_sum fun u hu ↦ hterm u hu
    _ = (N.card : ℝ) * C * Real.exp (-(1 - ε) ^ 2 * t ^ 2 / (2 * σ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Euclidean volumetric norm concentration keeping $C$ outside the exponent**: for $1 \le d$,
$0 < \varepsilon < 1$, and $t > 0$,
$\mu^{\mathrm{real}}\{\|Z\|_2 > t\} \le
  C (1 + 2/\varepsilon)^d \exp(-(1 - \varepsilon)^2 t^2 / (2 \sigma^2))$. -/
theorem measureReal_norm_gt_le_euclideanSpace {d : ℕ} (hd : 1 ≤ d) {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → EuclideanSpace ℝ (Fin d)} {C σ : ℝ} (hC : 0 < C)
    (htail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t : ℝ, 0 < t →
      μ.real {ω | t < ⟪a, Z ω⟫_ℝ} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < ‖Z ω‖} ≤
      C * (1 + 2 / ε) ^ d * Real.exp (-(1 - ε) ^ 2 * t ^ 2 / (2 * σ ^ 2)) := by
  have hη : (⟨ε, hε0.le⟩ : ℝ≥0) ≠ 0 := ne_of_gt (show (0 : ℝ≥0) < ⟨ε, hε0.le⟩ from hε0)
  obtain ⟨N, hN_sphere, hcover, hcard⟩ :=
    exists_finset_isCover_sphere_euclideanSpace d hη
  have he₀_mem : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp
  have hbound := measureReal_norm_gt_le_of_isCover_sphere hC.le htail
    (Finset.coe_nonempty.mp (hcover.nonempty ⟨_, he₀_mem⟩))
    (hN_sphere.trans Metric.sphere_subset_closedBall) hε0.le hε1 hcover ht
  refine hbound.trans ?_
  calc
    (N.card : ℝ) * C * Real.exp (-(1 - ε) ^ 2 * t ^ 2 / (2 * σ ^ 2))
        ≤ (1 + 2 / ε) ^ d * C * Real.exp (-(1 - ε) ^ 2 * t ^ 2 / (2 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hC.le) (Real.exp_nonneg _)
    _ = C * (1 + 2 / ε) ^ d * Real.exp (-(1 - ε) ^ 2 * t ^ 2 / (2 * σ ^ 2)) := by ring

/-- **One-dimensional sharp Euclidean norm tail bound**: for $d = 1$ and $t > 0$,
$\mu^{\mathrm{real}}\{\|Z\|_2 > t\} \le 2 C \exp(-t^2 / (2 \sigma^2))$. -/
theorem measureReal_norm_gt_le_euclideanSpace_one {μ : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin 1)} {C σ : ℝ}
    (htail : ∀ a : EuclideanSpace ℝ (Fin 1), ‖a‖ = 1 → ∀ t : ℝ, 0 < t →
      μ.real {ω | t < ⟪a, Z ω⟫_ℝ} ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < ‖Z ω‖} ≤ 2 * C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hne₀ : ‖-e₀‖ = 1 := by simpa only [norm_neg] using he₀
  have hnorm_eq : ∀ ω, ‖Z ω‖ = |⟪e₀, Z ω⟫_ℝ| := fun ω ↦ by
    have hsq : ‖Z ω‖ ^ 2 = |⟪e₀, Z ω⟫_ℝ| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [e₀, EuclideanSpace.inner_single_left]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  have hsub : {ω | t < ‖Z ω‖} = {ω | t < ⟪e₀, Z ω⟫_ℝ} ∪ {ω | t < ⟪-e₀, Z ω⟫_ℝ} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, hnorm_eq ω, lt_abs, inner_neg_left]
  rw [hsub]
  calc
    μ.real ({ω | t < ⟪e₀, Z ω⟫_ℝ} ∪ {ω | t < ⟪-e₀, Z ω⟫_ℝ})
        ≤ μ.real {ω | t < ⟪e₀, Z ω⟫_ℝ} + μ.real {ω | t < ⟪-e₀, Z ω⟫_ℝ} :=
          measureReal_union_le _ _
    _ ≤ C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) + C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
          add_le_add (htail e₀ he₀ t ht) (htail (-e₀) hne₀ t ht)
    _ = 2 * C * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by ring

end VectorExtensions

/-! ### 5. Constructive Positive and Negative Witnesses -/

section Witnesses

/-- **Positive standard Gaussian witness**: under `gaussianReal 0 1`, the identity random variable
satisfies `HasCenteredSubgaussianTail id (1 / 2) 1 (gaussianReal 0 1)`. -/
theorem hasCenteredSubgaussianTail_id_gaussianReal_zero_one :
    HasCenteredSubgaussianTail id (1 / 2) 1 (gaussianReal 0 1) := by
  refine ⟨by norm_num, zero_lt_one, aestronglyMeasurable_id, integral_id_gaussianReal,
    fun t ht ↦ ?_⟩
  have hupper : (gaussianReal 0 1).real {x : ℝ | t < x} ≤
      (1 / 2 : ℝ) * Real.exp (-t ^ 2 / (2 * (1 : ℝ) ^ 2)) := by
    have hset : {x : ℝ | t < x} = Set.Ioi t := rfl
    rw [hset, ← gaussianQ_eq_measureReal_Ioi t]
    simpa only [one_pow, mul_one] using gaussianQ_le_half_mul_exp_neg_sq_div_two ht.le
  have hlower : (gaussianReal 0 1).real {x : ℝ | t < -x} ≤
      (1 / 2 : ℝ) * Real.exp (-t ^ 2 / (2 * (1 : ℝ) ^ 2)) := by
    have hsym : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
    have heq : (gaussianReal 0 1).real {x : ℝ | t < -x} = (gaussianReal 0 1).real (Set.Ioi t) := by
      conv_rhs => rw [← hsym, map_measureReal_apply measurable_neg measurableSet_Ioi]
      rfl
    rw [heq, ← gaussianQ_eq_measureReal_Ioi t]
    simpa only [one_pow, mul_one] using gaussianQ_le_half_mul_exp_neg_sq_div_two ht.le
  exact ⟨hupper, hlower⟩

/-- **Negative shifted-Dirac witness**: under the Dirac measure at `1 : ℝ`, `id` fails
`HasCenteredSubgaussianTail id C σ (Measure.dirac 1)` for every `C, σ : ℝ` because its mean is
`1 ≠ 0`. -/
theorem not_hasCenteredSubgaussianTail_dirac_one (C σ : ℝ) :
    ¬ HasCenteredSubgaussianTail id C σ (Measure.dirac (1 : ℝ)) := by
  intro h; have h0 := h.integral_eq_zero; simp at h0

/-- **Negative nonzero-constant witness**: on any probability space, a nonzero constant function
fails `HasCenteredSubgaussianTail` for every `C, σ : ℝ`. -/
theorem not_hasCenteredSubgaussianTail_const_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : ℝ} (ha : a ≠ 0) (C σ : ℝ) :
    ¬ HasCenteredSubgaussianTail (fun _ : Ω ↦ a) C σ μ := by
  intro h; have h0 := h.integral_eq_zero
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h0; exact ha h0

end Witnesses

end ProbabilityTheory

end
