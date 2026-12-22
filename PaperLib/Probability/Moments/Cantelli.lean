module

public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# One-Sided Cantelli Bounds, Extremal Two-Point Laws, and Higher-Order Paley–Zygmund Inequalities

This module develops one-sided variance concentration bounds, explicit two-point extremal
attainment laws, general $L^p$ Paley–Zygmund lower tail bounds, and fourth-moment
$L^1$–$L^2$–$L^4$ interpolation and anti-concentration inequalities on probability spaces:

- Cantelli's one-sided Chebyshev inequality for $L^2$ random variables without any extra
  measurability assumption beyond `MemLp X 2 μ`: division-free product bounds on both upper and
  lower excursions `{ω | t ≤ X ω - μ[X]}` and `{ω | t ≤ μ[X] - X ω}` for `0 ≤ t`, one-sided ratio
  upper bounds `variance X μ / (variance X μ + t ^ 2)` and complementary strict lower-tail bounds
  `t ^ 2 / (variance X μ + t ^ 2) ≤ μ.real {ω | -t < X ω - μ[X]}` for `0 < t`, and centered
  (`μ[X] = 0`) specializations in terms of the second raw moment `∫ ω, X ω ^ 2 ∂μ`.
- Explicit two-point Bernoulli attainment of Cantelli's bound on `Fin 2` via
  `ProbabilityTheory.cantelliExtremalProb`, `ProbabilityTheory.cantelliExtremalUnitProb`,
  `ProbabilityTheory.cantelliExtremalFinTwoMeasure`, and `ProbabilityTheory.cantelliExtremalVar`,
  showing that for every `0 < σ` and `0 < t` the centered variable taking values `t` with
  probability `σ ^ 2 / (σ ^ 2 + t ^ 2)` and `-(σ ^ 2 / t)` with probability
  `t ^ 2 / (σ ^ 2 + t ^ 2)` has mean `0`, variance `σ ^ 2`, and upper excursion probability equal
  to `σ ^ 2 / (σ ^ 2 + t ^ 2)`.
- Higher-order Hölder $L^p$ Paley–Zygmund lower tail inequalities (`1 < p`) for measurable
  `μ`-almost everywhere nonnegative `Z ∈ L^p(μ)` and threshold parameter `0 ≤ θ ≤ 1`, in both
  division-free product form (on strict and weak superlevel sets) and positivity-guarded ratio form
  under `0 < ∫ ω, Z ω ^ p ∂μ` or `0 < ∫ ω, Z ω ∂μ`.
- Fourth-moment $L^1$–$L^2$–$L^4$ log-convexity interpolation
  `(∫ ω, X ω ^ 2 ∂μ) ^ 3 ≤ (∫ ω, |X ω| ∂μ) ^ 2 * ∫ ω, X ω ^ 4 ∂μ` (Berger's first-moment lower
  bound `(∫ ω, X ω ^ 2 ∂μ) ^ (3 / 2) / (∫ ω, X ω ^ 4 ∂μ) ^ (1 / 2) ≤ ∫ ω, |X ω| ∂μ`) and
  fourth-moment Paley–Zygmund anti-concentration for `X ∈ L^4(μ)`, together with exact equality
  attainment on `TauCeti.Probability.rademacherMeasure`.

## Main declarations

- `ProbabilityTheory.add_sq_mul_measureReal_sub_integral_ge_le_variance`,
  `ProbabilityTheory.add_sq_mul_measureReal_integral_sub_ge_le_variance`,
  `ProbabilityTheory.measureReal_integral_sub_ge_le_variance_div`,
  `ProbabilityTheory.div_le_measureReal_sub_integral_gt_neg`,
  `ProbabilityTheory.add_sq_mul_measureReal_ge_le_integral_sq_of_integral_eq_zero`,
  `ProbabilityTheory.add_sq_mul_measureReal_neg_ge_le_integral_sq_of_integral_eq_zero`,
  `ProbabilityTheory.measureReal_ge_le_integral_sq_div_of_integral_eq_zero`,
  `ProbabilityTheory.measureReal_neg_ge_le_integral_sq_div_of_integral_eq_zero`,
  `ProbabilityTheory.div_le_measureReal_gt_neg_of_integral_eq_zero`: Cantelli's one-sided Chebyshev
  inequalities and centered specializations.
- `ProbabilityTheory.cantelliExtremalProb`,
  `ProbabilityTheory.cantelliExtremalUnitProb`,
  `ProbabilityTheory.cantelliExtremalFinTwoMeasure`,
  `ProbabilityTheory.cantelliExtremalVar`,
  `ProbabilityTheory.integral_cantelliExtremalVar`,
  `ProbabilityTheory.variance_cantelliExtremalVar`,
  `ProbabilityTheory.measureReal_cantelliExtremalVar_ge`,
  `ProbabilityTheory.exists_cantelli_extremal_attainment`: extremal two-point Bernoulli attainment
  of Cantelli's upper tail bound on `Fin 2`.
- `ProbabilityTheory.rpow_one_sub_mul_integral_le_measureReal_gt_rpow_mul_integral_rpow`,
  `ProbabilityTheory.rpow_mul_one_sub_integral_le_measureReal_gt_rpow_mul_integral_rpow`,
  `ProbabilityTheory.rpow_one_sub_mul_integral_le_measureReal_ge_rpow_mul_integral_rpow`,
  `ProbabilityTheory.rpow_mul_one_sub_integral_le_measureReal_ge_rpow_mul_integral_rpow`,
  `ProbabilityTheory.paley_zygmund_rpow_gt_of_integral_rpow_pos`,
  `ProbabilityTheory.paley_zygmund_rpow_ge_of_integral_rpow_pos`,
  `ProbabilityTheory.paley_zygmund_rpow_gt_of_integral_pos`,
  `ProbabilityTheory.paley_zygmund_rpow_ge_of_integral_pos`: general $L^p$ (`1 < p`) Paley–Zygmund
  product and ratio lower tail bounds.
- `ProbabilityTheory.pow_three_integral_sq_le_sq_integral_abs_mul_integral_pow_four`,
  `ProbabilityTheory.rpow_integral_sq_div_rpow_integral_pow_four_le_integral_abs`,
  `ProbabilityTheory.rpow_integral_sq_div_le_integral_abs_of_integral_sq_pos`,
  `ProbabilityTheory.sq_one_sub_mul_sq_integral_sq_le_measureReal_sq_gt_mul_integral_pow_four`,
  `ProbabilityTheory.sq_one_sub_mul_sq_integral_sq_le_measureReal_sq_ge_mul_integral_pow_four`,
  `ProbabilityTheory.paley_zygmund_pow_four_gt_of_integral_pow_four_pos`,
  `ProbabilityTheory.paley_zygmund_pow_four_ge_of_integral_pow_four_pos`,
  `ProbabilityTheory.paley_zygmund_pow_four_gt_of_integral_sq_pos`,
  `ProbabilityTheory.paley_zygmund_pow_four_ge_of_integral_sq_pos`,
  `ProbabilityTheory.pow_three_integral_sq_eq_rademacherMeasure`,
  `ProbabilityTheory.paley_zygmund_pow_four_rademacherMeasure_eq_one`: fourth-moment
  $L^1$–$L^2$–$L^4$ interpolation, anti-concentration, and Rademacher sharpness witnesses.

## References

* Marcelo Campos, Matthew Jenssen, Marcus Michelen, Julian Sahasrabudhe, *The least singular
  value of a random symmetric matrix*, arXiv:2203.06141 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Cantelli's one-sided Chebyshev inequality -/

section Cantelli

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Cantelli's one-sided Chebyshev inequality** (division-free upper-excursion product form): for
any random variable `X ∈ L^2(μ)` on a probability space and any threshold `0 ≤ t`,
`(variance X μ + t ^ 2) * μ.real {ω | t ≤ X ω - μ[X]} ≤ variance X μ`. -/
theorem add_sq_mul_measureReal_sub_integral_ge_le_variance {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {t : ℝ} (ht : 0 ≤ t) :
    (variance X μ + t ^ 2) * μ.real {ω | t ≤ X ω - μ[X]} ≤ variance X μ := by
  let Y : Ω → ℝ := fun ω ↦ X ω - μ[X]
  have hY_Lp : MemLp Y 2 μ := hX.sub (memLp_const μ[X])
  have hY_int : Integrable Y μ := hY_Lp.integrable one_le_two
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ := hY_Lp.integrable_sq
  have hY_mean : ∫ ω, Y ω ∂μ = 0 := by
    simp [Y, integral_sub (hX.integrable one_le_two) (integrable_const _)]
  have hY2_eq : ∫ ω, Y ω ^ 2 ∂μ = variance X μ := (variance_eq_integral hX.aemeasurable).symm
  have h_shift (u : ℝ) (hu : 0 ≤ u) :
      (t + u) ^ 2 * μ.real {ω | t ≤ Y ω} ≤ variance X μ + u ^ 2 := by
    have h_sub : {ω | t ≤ Y ω} ⊆ {ω | (t + u) ^ 2 ≤ (Y ω + u) ^ 2} := by
      intro ω (hω : t ≤ Y ω)
      change (t + u) ^ 2 ≤ (Y ω + u) ^ 2
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h_int_shift : Integrable (fun ω ↦ (Y ω + u) ^ 2) μ :=
      (hY_Lp.add (memLp_const u)).integrable_sq
    have h_markov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Eventually.of_forall fun ω ↦ sq_nonneg (Y ω + u)) h_int_shift ((t + u) ^ 2)
    have h_meas_le : (t + u) ^ 2 * μ.real {ω | t ≤ Y ω} ≤
        (t + u) ^ 2 * μ.real {ω | (t + u) ^ 2 ≤ (Y ω + u) ^ 2} :=
      mul_le_mul_of_nonneg_left (measureReal_mono h_sub (measure_ne_top μ _)) (sq_nonneg _)
    have h_expand : ∫ ω, (Y ω + u) ^ 2 ∂μ = variance X μ + u ^ 2 := by
      have h12 : Integrable (fun ω ↦ Y ω ^ 2 + 2 * u * Y ω) μ :=
        Integrable.add hY2_int (hY_int.const_mul (2 * u))
      have heq : (fun ω ↦ (Y ω + u) ^ 2) = fun ω ↦ (Y ω ^ 2 + 2 * u * Y ω) + u ^ 2 := by
        ext ω
        ring
      rw [heq, integral_add h12 (integrable_const _),
        integral_add hY2_int (hY_int.const_mul (2 * u)), integral_const_mul, integral_const,
        probReal_univ, one_smul, hY_mean, hY2_eq]
      ring
    linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hprob : μ.real {ω | 0 ≤ Y ω} ≤ 1 := by
      have hle := measureReal_mono (subset_univ {ω | 0 ≤ Y ω}) (measure_ne_top μ univ)
      rwa [probReal_univ] at hle
    calc
      (variance X μ + 0 ^ 2) * μ.real {ω | 0 ≤ X ω - μ[X]}
          = variance X μ * μ.real {ω | 0 ≤ Y ω} := by simp [Y]
      _ ≤ variance X μ * 1 := mul_le_mul_of_nonneg_left hprob (variance_nonneg X μ)
      _ = variance X μ := mul_one _
  · have hu : 0 ≤ variance X μ / t := div_nonneg (variance_nonneg X μ) ht_pos.le
    have h1 := h_shift (variance X μ / t) hu
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have h2 : (variance X μ + t ^ 2) ^ 2 * μ.real {ω | t ≤ Y ω} ≤
        variance X μ * (variance X μ + t ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
      have hlhs : t ^ 2 * ((t + variance X μ / t) ^ 2 * μ.real {ω | t ≤ Y ω}) =
          (variance X μ + t ^ 2) ^ 2 * μ.real {ω | t ≤ Y ω} := by
        field_simp [ht_ne]
        ring
      have hrhs : t ^ 2 * (variance X μ + (variance X μ / t) ^ 2) =
          variance X μ * (variance X μ + t ^ 2) := by
        field_simp [ht_ne]
        ring
      linarith
    have hpos : 0 < variance X μ + t ^ 2 :=
      add_pos_of_nonneg_of_pos (variance_nonneg X μ) (sq_pos_of_pos ht_pos)
    have hcancel : (variance X μ + t ^ 2) *
        ((variance X μ + t ^ 2) * μ.real {ω | t ≤ Y ω}) ≤
        (variance X μ + t ^ 2) * variance X μ := by
      linarith
    exact le_of_mul_le_mul_left hcancel hpos

/-- **Cantelli's one-sided Chebyshev inequality** (division-free lower-excursion product form): for
any random variable `X ∈ L^2(μ)` on a probability space and any threshold `0 ≤ t`,
`(variance X μ + t ^ 2) * μ.real {ω | t ≤ μ[X] - X ω} ≤ variance X μ`. -/
theorem add_sq_mul_measureReal_integral_sub_ge_le_variance {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {t : ℝ} (ht : 0 ≤ t) :
    (variance X μ + t ^ 2) * μ.real {ω | t ≤ μ[X] - X ω} ≤ variance X μ := by
  have hneg := add_sq_mul_measureReal_sub_integral_ge_le_variance hX.neg ht
  have hset : {ω | t ≤ (-X) ω - μ[-X]} = {ω | t ≤ μ[X] - X ω} := by
    ext ω
    simp only [Pi.neg_apply, integral_neg, sub_neg_eq_add, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rwa [variance_neg, hset] at hneg

/-- **Cantelli's one-sided Chebyshev inequality** (lower-excursion ratio form): for `X ∈ L^2(μ)` on
a probability space and `0 < t`,
`μ.real {ω | t ≤ μ[X] - X ω} ≤ variance X μ / (variance X μ + t ^ 2)`. -/
theorem measureReal_integral_sub_ge_le_variance_div {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ μ[X] - X ω} ≤ variance X μ / (variance X μ + t ^ 2) := by
  have hpos : 0 < variance X μ + t ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg X μ) (sq_pos_of_pos ht)
  rw [le_div_iff₀ hpos, mul_comm]
  exact add_sq_mul_measureReal_integral_sub_ge_le_variance hX ht.le

/-- **Cantelli's complementary lower-tail inequality**: for `X ∈ L^2(μ)` on a probability space and
`0 < t`, `t ^ 2 / (variance X μ + t ^ 2) ≤ μ.real {ω | -t < X ω - μ[X]}`. -/
theorem div_le_measureReal_sub_integral_gt_neg {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {t : ℝ} (ht : 0 < t) :
    t ^ 2 / (variance X μ + t ^ 2) ≤ μ.real {ω | -t < X ω - μ[X]} := by
  have hpos : 0 < variance X μ + t ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg X μ) (sq_pos_of_pos ht)
  have hlow := measureReal_integral_sub_ge_le_variance_div hX ht
  have hnull : NullMeasurableSet {ω | t ≤ μ[X] - X ω} μ :=
    (aemeasurable_const.sub hX.aemeasurable).nullMeasurable measurableSet_Ici
  have hcompl : {ω | -t < X ω - μ[X]} = {ω | t ≤ μ[X] - X ω}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    constructor <;> intro h <;> linarith
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull]
  have h_id : 1 - variance X μ / (variance X μ + t ^ 2) = t ^ 2 / (variance X μ + t ^ 2) := by
    field_simp [hpos.ne']
    ring
  linarith

/-- Centered Cantelli division-free upper-tail bound: if `X ∈ L^2(μ)` satisfies `μ[X] = 0` and
`0 ≤ t`, then `((∫ ω, X ω ^ 2 ∂μ) + t ^ 2) * μ.real {ω | t ≤ X ω} ≤ ∫ ω, X ω ^ 2 ∂μ`. -/
theorem add_sq_mul_measureReal_ge_le_integral_sq_of_integral_eq_zero {X : Ω → ℝ}
    (hX : MemLp X 2 μ) (hmean : μ[X] = 0) {t : ℝ} (ht : 0 ≤ t) :
    ((∫ ω, X ω ^ 2 ∂μ) + t ^ 2) * μ.real {ω | t ≤ X ω} ≤ ∫ ω, X ω ^ 2 ∂μ := by
  have h := add_sq_mul_measureReal_sub_integral_ge_le_variance hX ht
  rwa [variance_of_integral_eq_zero hX.aemeasurable hmean, hmean,
    show {ω | t ≤ X ω - 0} = {ω | t ≤ X ω} by simp] at h

/-- Centered Cantelli division-free lower-tail bound: if `X ∈ L^2(μ)` satisfies `μ[X] = 0` and
`0 ≤ t`, then `((∫ ω, X ω ^ 2 ∂μ) + t ^ 2) * μ.real {ω | t ≤ -X ω} ≤ ∫ ω, X ω ^ 2 ∂μ`. -/
theorem add_sq_mul_measureReal_neg_ge_le_integral_sq_of_integral_eq_zero {X : Ω → ℝ}
    (hX : MemLp X 2 μ) (hmean : μ[X] = 0) {t : ℝ} (ht : 0 ≤ t) :
    ((∫ ω, X ω ^ 2 ∂μ) + t ^ 2) * μ.real {ω | t ≤ -X ω} ≤ ∫ ω, X ω ^ 2 ∂μ := by
  have h := add_sq_mul_measureReal_integral_sub_ge_le_variance hX ht
  rwa [variance_of_integral_eq_zero hX.aemeasurable hmean, hmean,
    show {ω | t ≤ 0 - X ω} = {ω | t ≤ -X ω} by simp] at h

/-- Centered Cantelli ratio upper-tail bound: if `X ∈ L^2(μ)` satisfies `μ[X] = 0` and `0 < t`,
then `μ.real {ω | t ≤ X ω} ≤ (∫ ω, X ω ^ 2 ∂μ) / ((∫ ω, X ω ^ 2 ∂μ) + t ^ 2)`. -/
theorem measureReal_ge_le_integral_sq_div_of_integral_eq_zero {X : Ω → ℝ}
    (hX : MemLp X 2 μ) (hmean : μ[X] = 0) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ X ω} ≤ (∫ ω, X ω ^ 2 ∂μ) / ((∫ ω, X ω ^ 2 ∂μ) + t ^ 2) := by
  have hpos : 0 < (∫ ω, X ω ^ 2 ∂μ) + t ^ 2 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun ω ↦ sq_nonneg (X ω)) (sq_pos_of_pos ht)
  rw [le_div_iff₀ hpos, mul_comm]
  exact add_sq_mul_measureReal_ge_le_integral_sq_of_integral_eq_zero hX hmean ht.le

/-- Centered Cantelli ratio lower-tail bound: if `X ∈ L^2(μ)` satisfies `μ[X] = 0` and `0 < t`,
then `μ.real {ω | t ≤ -X ω} ≤ (∫ ω, X ω ^ 2 ∂μ) / ((∫ ω, X ω ^ 2 ∂μ) + t ^ 2)`. -/
theorem measureReal_neg_ge_le_integral_sq_div_of_integral_eq_zero {X : Ω → ℝ}
    (hX : MemLp X 2 μ) (hmean : μ[X] = 0) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ -X ω} ≤ (∫ ω, X ω ^ 2 ∂μ) / ((∫ ω, X ω ^ 2 ∂μ) + t ^ 2) := by
  have h := measureReal_integral_sub_ge_le_variance_div hX ht
  rwa [variance_of_integral_eq_zero hX.aemeasurable hmean, hmean,
    show {ω | t ≤ 0 - X ω} = {ω | t ≤ -X ω} by simp] at h

/-- Centered Cantelli complementary lower-tail bound: if `X ∈ L^2(μ)` satisfies `μ[X] = 0` and
`0 < t`, then `t ^ 2 / ((∫ ω, X ω ^ 2 ∂μ) + t ^ 2) ≤ μ.real {ω | -t < X ω}`. -/
theorem div_le_measureReal_gt_neg_of_integral_eq_zero {X : Ω → ℝ}
    (hX : MemLp X 2 μ) (hmean : μ[X] = 0) {t : ℝ} (ht : 0 < t) :
    t ^ 2 / ((∫ ω, X ω ^ 2 ∂μ) + t ^ 2) ≤ μ.real {ω | -t < X ω} := by
  have h := div_le_measureReal_sub_integral_gt_neg hX ht
  rwa [variance_of_integral_eq_zero hX.aemeasurable hmean, hmean,
    show {ω | -t < X ω - 0} = {ω | -t < X ω} by simp] at h

end Cantelli

/-! ### Extremal two-point attainment of Cantelli's bound -/

section CantelliSharpness

/-- The two-point Cantelli extremal probability weight `σ ^ 2 / (σ ^ 2 + t ^ 2)`. -/
noncomputable def cantelliExtremalProb (σ t : ℝ) : ℝ :=
  σ ^ 2 / (σ ^ 2 + t ^ 2)

/-- Definitional unfolding of `cantelliExtremalProb` as `σ ^ 2 / (σ ^ 2 + t ^ 2)`. -/
theorem cantelliExtremalProb_def (σ t : ℝ) :
    cantelliExtremalProb σ t = σ ^ 2 / (σ ^ 2 + t ^ 2) := rfl

/-- At `σ = 0`, the Cantelli extremal probability weight `cantelliExtremalProb 0 t` vanishes. -/
@[simp, grind =]
theorem cantelliExtremalProb_zero_left (t : ℝ) : cantelliExtremalProb 0 t = 0 := by
  simp [cantelliExtremalProb_def]

/-- The Cantelli extremal probability weight is even in its standard deviation parameter `σ`. -/
@[simp, grind =]
theorem cantelliExtremalProb_neg_left (σ t : ℝ) :
    cantelliExtremalProb (-σ) t = cantelliExtremalProb σ t := by
  simp [cantelliExtremalProb_def]

/-- The Cantelli extremal probability weight is even in its deviation threshold `t`. -/
@[simp, grind =]
theorem cantelliExtremalProb_neg_right (σ t : ℝ) :
    cantelliExtremalProb σ (-t) = cantelliExtremalProb σ t := by
  simp [cantelliExtremalProb_def]

/-- The Cantelli extremal probability weight is nonnegative for all `σ, t : ℝ`. -/
theorem cantelliExtremalProb_nonneg (σ t : ℝ) : 0 ≤ cantelliExtremalProb σ t :=
  div_nonneg (sq_nonneg σ) (add_nonneg (sq_nonneg σ) (sq_nonneg t))

/-- The Cantelli extremal probability weight is at most `1` for all `σ, t : ℝ`. -/
theorem cantelliExtremalProb_le_one (σ t : ℝ) : cantelliExtremalProb σ t ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg t)) (add_nonneg (sq_nonneg σ) (sq_nonneg t))

/-- Whenever `0 < σ`, the Cantelli extremal probability weight is strictly positive. -/
theorem cantelliExtremalProb_pos {σ t : ℝ} (hσ : 0 < σ) : 0 < cantelliExtremalProb σ t :=
  div_pos (sq_pos_of_pos hσ) (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (sq_nonneg t))

/-- Whenever `0 < t`, the Cantelli extremal probability weight is strictly less than `1`. -/
theorem cantelliExtremalProb_lt_one {σ t : ℝ} (ht : 0 < t) : cantelliExtremalProb σ t < 1 := by
  have hden : 0 < σ ^ 2 + t ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_pos ht)
  rw [cantelliExtremalProb_def, div_lt_one hden]
  linarith [sq_pos_of_pos ht]

/-- Complementary weight identity `1 - σ ^ 2 / (σ ^ 2 + t ^ 2) = t ^ 2 / (σ ^ 2 + t ^ 2)` whenever
`σ ^ 2 + t ^ 2 ≠ 0`. -/
theorem one_sub_cantelliExtremalProb {σ t : ℝ} (h : σ ^ 2 + t ^ 2 ≠ 0) :
    1 - cantelliExtremalProb σ t = t ^ 2 / (σ ^ 2 + t ^ 2) := by
  rw [cantelliExtremalProb_def]
  field_simp [h]
  ring

/-- The Cantelli extremal probability weight bundled in `unitInterval`. -/
noncomputable def cantelliExtremalUnitProb (σ t : ℝ) : unitInterval :=
  ⟨cantelliExtremalProb σ t, cantelliExtremalProb_nonneg σ t, cantelliExtremalProb_le_one σ t⟩

/-- Definitional unfolding of `cantelliExtremalUnitProb` as a `unitInterval` element. -/
theorem cantelliExtremalUnitProb_def (σ t : ℝ) :
    cantelliExtremalUnitProb σ t =
      ⟨cantelliExtremalProb σ t, cantelliExtremalProb_nonneg σ t,
        cantelliExtremalProb_le_one σ t⟩ := rfl

/-- Real coercion of `cantelliExtremalUnitProb σ t` equals `cantelliExtremalProb σ t`. -/
@[simp, grind =]
theorem coe_cantelliExtremalUnitProb (σ t : ℝ) :
    ((cantelliExtremalUnitProb σ t : unitInterval) : ℝ) = cantelliExtremalProb σ t := rfl

/-- The two-point Bernoulli probability measure on `Fin 2` assigning mass
`σ ^ 2 / (σ ^ 2 + t ^ 2)` to `1` and `1 - σ ^ 2 / (σ ^ 2 + t ^ 2)` to `0`. -/
noncomputable def cantelliExtremalFinTwoMeasure (σ t : ℝ) : Measure (Fin 2) :=
  bernoulliMeasure (1 : Fin 2) (0 : Fin 2) (cantelliExtremalUnitProb σ t)

/-- Definitional unfolding of `cantelliExtremalFinTwoMeasure` in terms of `bernoulliMeasure`. -/
theorem cantelliExtremalFinTwoMeasure_def (σ t : ℝ) :
    cantelliExtremalFinTwoMeasure σ t =
      bernoulliMeasure (1 : Fin 2) (0 : Fin 2) (cantelliExtremalUnitProb σ t) := rfl

/-- `cantelliExtremalFinTwoMeasure σ t` is a probability measure on `Fin 2`. -/
scoped instance instIsProbabilityMeasureCantelliExtremalFinTwoMeasure (σ t : ℝ) :
    IsProbabilityMeasure (cantelliExtremalFinTwoMeasure σ t) := by
  rw [cantelliExtremalFinTwoMeasure_def]
  infer_instance

/-- The real mass assigned to `{1}` by `cantelliExtremalFinTwoMeasure σ t` equals
`cantelliExtremalProb σ t`. -/
@[simp, grind =]
theorem cantelliExtremalFinTwoMeasure_real_singleton_one (σ t : ℝ) :
    (cantelliExtremalFinTwoMeasure σ t).real {(1 : Fin 2)} = cantelliExtremalProb σ t := by
  rw [cantelliExtremalFinTwoMeasure_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton 1)
      (mem_singleton 1) (by decide),
    coe_cantelliExtremalUnitProb]

/-- The real mass assigned to `{0}` by `cantelliExtremalFinTwoMeasure σ t` equals
`1 - cantelliExtremalProb σ t`. -/
@[simp, grind =]
theorem cantelliExtremalFinTwoMeasure_real_singleton_zero (σ t : ℝ) :
    (cantelliExtremalFinTwoMeasure σ t).real {(0 : Fin 2)} = 1 - cantelliExtremalProb σ t := by
  rw [cantelliExtremalFinTwoMeasure_def,
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton 0)
      (by decide) (mem_singleton 0),
    coe_cantelliExtremalUnitProb]

/-- The two-point Cantelli extremal random variable on `Fin 2` taking value `t` at `1` and
`-(σ ^ 2 / t)` at `0`. -/
noncomputable def cantelliExtremalVar (σ t : ℝ) (ω : Fin 2) : ℝ :=
  if ω = 1 then t else -(σ ^ 2 / t)

/-- Definitional unfolding of `cantelliExtremalVar`. -/
theorem cantelliExtremalVar_def (σ t : ℝ) (ω : Fin 2) :
    cantelliExtremalVar σ t ω = if ω = 1 then t else -(σ ^ 2 / t) := rfl

/-- Evaluation of `cantelliExtremalVar σ t` at `0 : Fin 2` gives `-(σ ^ 2 / t)`. -/
@[simp, grind =]
theorem cantelliExtremalVar_zero (σ t : ℝ) :
    cantelliExtremalVar σ t 0 = -(σ ^ 2 / t) := by
  simp [cantelliExtremalVar_def]

/-- Evaluation of `cantelliExtremalVar σ t` at `1 : Fin 2` gives `t`. -/
@[simp, grind =]
theorem cantelliExtremalVar_one (σ t : ℝ) :
    cantelliExtremalVar σ t 1 = t := by
  simp [cantelliExtremalVar_def]

/-- `cantelliExtremalVar σ t` is measurable on `Fin 2`. -/
theorem measurable_cantelliExtremalVar (σ t : ℝ) :
    Measurable (cantelliExtremalVar σ t) :=
  Measurable.of_discrete

/-- `cantelliExtremalVar σ t` belongs to `L^p` for every `p : ℝ≥0∞` under
`cantelliExtremalFinTwoMeasure σ t`. -/
theorem memLp_cantelliExtremalVar (σ t : ℝ) (p : ℝ≥0∞) :
    MemLp (cantelliExtremalVar σ t) p (cantelliExtremalFinTwoMeasure σ t) :=
  MemLp.of_discrete

/-- `cantelliExtremalVar σ t` is integrable under `cantelliExtremalFinTwoMeasure σ t`. -/
theorem integrable_cantelliExtremalVar (σ t : ℝ) :
    Integrable (cantelliExtremalVar σ t) (cantelliExtremalFinTwoMeasure σ t) := by
  rw [cantelliExtremalFinTwoMeasure_def]
  exact integrable_bernoulliMeasure _ _ _ _

/-- For every `t ≠ 0`, the two-point Cantelli extremal random variable is centered:
`∫ ω, cantelliExtremalVar σ t ω ∂cantelliExtremalFinTwoMeasure σ t = 0`. -/
theorem integral_cantelliExtremalVar {σ t : ℝ} (ht : t ≠ 0) :
    ∫ ω, cantelliExtremalVar σ t ω ∂cantelliExtremalFinTwoMeasure σ t = 0 := by
  have hden : σ ^ 2 + t ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_ne_zero ht)).ne'
  rw [cantelliExtremalFinTwoMeasure_def, integral_bernoulliMeasure]
  simp only [coe_cantelliExtremalUnitProb, cantelliExtremalVar_one, cantelliExtremalVar_zero,
    smul_eq_mul, cantelliExtremalProb_def]
  field_simp [ht, hden]
  ring

/-- For every `t ≠ 0`, the variance of `cantelliExtremalVar σ t` under
`cantelliExtremalFinTwoMeasure σ t` equals `σ ^ 2`. -/
theorem variance_cantelliExtremalVar {σ t : ℝ} (ht : t ≠ 0) :
    variance (cantelliExtremalVar σ t) (cantelliExtremalFinTwoMeasure σ t) = σ ^ 2 := by
  have hden : σ ^ 2 + t ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_ne_zero ht)).ne'
  rw [variance_of_integral_eq_zero (measurable_cantelliExtremalVar σ t).aemeasurable
    (integral_cantelliExtremalVar ht), cantelliExtremalFinTwoMeasure_def, integral_bernoulliMeasure]
  simp only [coe_cantelliExtremalUnitProb, cantelliExtremalVar_one, cantelliExtremalVar_zero,
    smul_eq_mul, cantelliExtremalProb_def]
  field_simp [ht, hden]
  ring

/-- For `0 < t`, the upper excursion event `{ω | t ≤ cantelliExtremalVar σ t ω}` is the singleton
`{1}`. -/
theorem setOf_ge_cantelliExtremalVar {σ t : ℝ} (ht : 0 < t) :
    {ω : Fin 2 | t ≤ cantelliExtremalVar σ t ω} = {(1 : Fin 2)} := by
  ext ω
  fin_cases ω
  · simp only [Fin.zero_eta, mem_ofPred_eq, cantelliExtremalVar_zero, mem_singleton_iff,
      Fin.zero_eq_one_iff, Nat.reduceEqDiff, iff_false, not_le]
    have hnn : 0 ≤ σ ^ 2 / t := div_nonneg (sq_nonneg σ) ht.le
    linarith
  · simp [cantelliExtremalVar_one]

/-- **Extremal two-point attainment of Cantelli's bound**: for `0 < t`, the probability that
`cantelliExtremalVar σ t` meets or exceeds `t` under `cantelliExtremalFinTwoMeasure σ t` equals
`σ ^ 2 / (σ ^ 2 + t ^ 2)`. -/
theorem measureReal_cantelliExtremalVar_ge {σ t : ℝ} (ht : 0 < t) :
    (cantelliExtremalFinTwoMeasure σ t).real {ω | t ≤ cantelliExtremalVar σ t ω} =
      σ ^ 2 / (σ ^ 2 + t ^ 2) := by
  rw [setOf_ge_cantelliExtremalVar ht, cantelliExtremalFinTwoMeasure_real_singleton_one,
    cantelliExtremalProb_def]

/-- Existential sharpness theorem for Cantelli's inequality on the nontrivial two-point space
`Fin 2`: for every `0 < σ` and `0 < t`, there exist a probability measure `ν` on `Fin 2` assigning
strictly positive mass in `(0, 1)` to both atoms and a random variable `X ∈ L^2(ν)` with mean `0`,
variance `σ ^ 2`, and `ν.real {ω | t ≤ X ω} = σ ^ 2 / (σ ^ 2 + t ^ 2)`. -/
theorem exists_cantelli_extremal_attainment {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    ∃ (ν : Measure (Fin 2)) (X : Fin 2 → ℝ),
      IsProbabilityMeasure ν ∧
      0 < ν.real {(1 : Fin 2)} ∧ ν.real {(1 : Fin 2)} < 1 ∧
      MemLp X 2 ν ∧ ∫ ω, X ω ∂ν = 0 ∧ variance X ν = σ ^ 2 ∧
      ν.real {ω | t ≤ X ω} = σ ^ 2 / (σ ^ 2 + t ^ 2) := by
  refine ⟨cantelliExtremalFinTwoMeasure σ t, cantelliExtremalVar σ t, inferInstance, ?_, ?_,
    memLp_cantelliExtremalVar σ t 2, integral_cantelliExtremalVar ht.ne',
    variance_cantelliExtremalVar ht.ne', measureReal_cantelliExtremalVar_ge ht⟩
  · rw [cantelliExtremalFinTwoMeasure_real_singleton_one]
    exact cantelliExtremalProb_pos hσ
  · rw [cantelliExtremalFinTwoMeasure_real_singleton_one]
    exact cantelliExtremalProb_lt_one ht

end CantelliSharpness

/-! ### Higher-order Hölder $L^p$ Paley–Zygmund lower tail bounds -/

section HolderPaleyZygmund

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **General $L^p$ Paley–Zygmund inequality** (`1 < p`, strict superlevel factored product form):
for measurable `Z : Ω → ℝ` with `0 ≤ᵐ[μ] Z`, `Z ∈ L^p(μ)`, and `0 ≤ θ ≤ 1`, `(1 - θ) ^ p *
(∫ ω, Z ω ∂μ) ^ p ≤ μ.real {ω | θ * ∫ ω', Z ω' ∂μ < Z ω} ^ (p - 1) * ∫ ω, Z ω ^ p ∂μ`. -/
theorem rpow_one_sub_mul_integral_le_measureReal_gt_rpow_mul_integral_rpow {p : ℝ} (hp : 1 < p)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nn : 0 ≤ᵐ[μ] Z)
    (hZp : MemLp Z (ENNReal.ofReal p) μ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ p * (∫ ω, Z ω ∂μ) ^ p ≤
      μ.real {ω | θ * ∫ ω', Z ω' ∂μ < Z ω} ^ (p - 1) * ∫ ω, Z ω ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hZ1 : Integrable Z μ := by
    rw [← memLp_one_iff_integrable]
    exact hZp.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp.le)
  let m : ℝ := ∫ ω, Z ω ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg_of_ae hZ_nn
  let E : Set Ω := {ω | θ * m < Z ω}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hZ_meas
  have h_decomp : (1 - θ) * m ≤ ∫ ω, E.indicator Z ω ∂μ := by
    have h_ae : Z ≤ᵐ[μ] fun ω ↦ E.indicator Z ω + θ * m :=
      Eventually.of_forall fun ω ↦ by
        by_cases hmem : ω ∈ E
        · simp only [indicator_of_mem hmem, le_add_iff_nonneg_right]
          exact mul_nonneg hθ0 hm_nn
        · have hle : Z ω ≤ θ * m := not_lt.mp hmem
          simpa [indicator_of_notMem hmem] using hle
    have h_int_le : ∫ ω, Z ω ∂μ ≤ ∫ ω, E.indicator Z ω + θ * m ∂μ :=
      integral_mono_ae hZ1 (Integrable.add (hZ1.indicator hE_meas) (integrable_const _)) h_ae
    rw [integral_add (hZ1.indicator hE_meas) (integrable_const _), integral_const,
      probReal_univ, one_smul] at h_int_le
    linarith [show ∫ ω, Z ω ∂μ = m from rfl]
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    dsimp [q]
    field_simp [hp0.ne', hp1]
    ring
  have hq0 : 0 < q := div_pos hp0 (sub_pos.mpr hp)
  have h1_Lp : MemLp (E.indicator fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal q) μ :=
    memLp_indicator_const (ENNReal.ofReal q) hE_meas.nullMeasurableSet 1
      (Or.inr (measure_ne_top μ E))
  have h_prod_eq : ∫ ω, E.indicator Z ω ∂μ = ∫ ω, Z ω * E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hmem : ω ∈ E <;> simp [hmem]
  have h_holder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq hZ_nn
    (Eventually.of_forall fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω) hZp h1_Lp
  have h_ind_q : ∫ ω, (E.indicator (fun _ ↦ (1 : ℝ)) ω) ^ q ∂μ = μ.real E := by
    have heq : (fun ω ↦ (E.indicator (fun _ ↦ (1 : ℝ)) ω) ^ q) =
        E.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hmem : ω ∈ E
      · simp [hmem]
      · simp [hmem, Real.zero_rpow hq0.ne']
    rw [heq, integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
  rw [← h_prod_eq, h_ind_q] at h_holder
  have h_lhs_nn : 0 ≤ (1 - θ) * m := mul_nonneg (sub_nonneg.mpr hθ1) hm_nn
  have h_step := h_decomp.trans h_holder
  have h_rpow := Real.rpow_le_rpow h_lhs_nn h_step hp0.le
  have h_zp_nn : 0 ≤ ∫ ω, Z ω ^ p ∂μ :=
    integral_nonneg_of_ae (hZ_nn.mono fun ω hω ↦ Real.rpow_nonneg hω p)
  have h_rhs_eq : (((∫ ω, Z ω ^ p ∂μ) ^ (1 / p) * μ.real E ^ (1 / q)) ^ p) =
      μ.real E ^ (p - 1) * ∫ ω, Z ω ^ p ∂μ := by
    rw [Real.mul_rpow (Real.rpow_nonneg h_zp_nn _) (Real.rpow_nonneg measureReal_nonneg _),
      ← Real.rpow_mul h_zp_nn, ← Real.rpow_mul measureReal_nonneg]
    have h1 : 1 / p * p = 1 := one_div_mul_cancel hp0.ne'
    have h2 : 1 / q * p = p - 1 := by
      dsimp [q]
      have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
      field_simp [hp0.ne', hp1]
    rw [h1, h2, Real.rpow_one, mul_comm]
  rw [Real.mul_rpow (sub_nonneg.mpr hθ1) hm_nn, h_rhs_eq] at h_rpow
  exact h_rpow

/-- **General $L^p$ Paley–Zygmund inequality** (`1 < p`, strict superlevel combined-base form):
`((1 - θ) * ∫ ω, Z ω ∂μ) ^ p ≤
  μ.real {ω | θ * ∫ ω', Z ω' ∂μ < Z ω} ^ (p - 1) * ∫ ω, Z ω ^ p ∂μ`. -/
theorem rpow_mul_one_sub_integral_le_measureReal_gt_rpow_mul_integral_rpow {p : ℝ} (hp : 1 < p)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nn : 0 ≤ᵐ[μ] Z)
    (hZp : MemLp Z (ENNReal.ofReal p) μ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((1 - θ) * ∫ ω, Z ω ∂μ) ^ p ≤
      μ.real {ω | θ * ∫ ω', Z ω' ∂μ < Z ω} ^ (p - 1) * ∫ ω, Z ω ^ p ∂μ := by
  rw [Real.mul_rpow (sub_nonneg.mpr hθ1) (integral_nonneg_of_ae hZ_nn)]
  exact rpow_one_sub_mul_integral_le_measureReal_gt_rpow_mul_integral_rpow
    hp hZ_meas hZ_nn hZp hθ0 hθ1

/-- **General $L^p$ Paley–Zygmund inequality** (`1 < p`, weak superlevel factored product form):
`(1 - θ) ^ p * (∫ ω, Z ω ∂μ) ^ p ≤
  μ.real {ω | θ * ∫ ω', Z ω' ∂μ ≤ Z ω} ^ (p - 1) * ∫ ω, Z ω ^ p ∂μ`. -/
theorem rpow_one_sub_mul_integral_le_measureReal_ge_rpow_mul_integral_rpow {p : ℝ} (hp : 1 < p)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nn : 0 ≤ᵐ[μ] Z)
    (hZp : MemLp Z (ENNReal.ofReal p) μ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ p * (∫ ω, Z ω ∂μ) ^ p ≤
      μ.real {ω | θ * ∫ ω', Z ω' ∂μ ≤ Z ω} ^ (p - 1) * ∫ ω, Z ω ^ p ∂μ := by
  refine (rpow_one_sub_mul_integral_le_measureReal_gt_rpow_mul_integral_rpow
    hp hZ_meas hZ_nn hZp hθ0 hθ1).trans ?_
  refine mul_le_mul_of_nonneg_right ?_
    (integral_nonneg_of_ae (hZ_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p))
  exact Real.rpow_le_rpow measureReal_nonneg
    (measureReal_mono (fun _ (h : _ < _) ↦ le_of_lt h) (measure_ne_top μ _))
    (sub_nonneg.mpr hp.le)

/-- **General $L^p$ Paley–Zygmund inequality** (`1 < p`, weak superlevel combined-base form):
`((1 - θ) * ∫ ω, Z ω ∂μ) ^ p ≤
  μ.real {ω | θ * ∫ ω', Z ω' ∂μ ≤ Z ω} ^ (p - 1) * ∫ ω, Z ω ^ p ∂μ`. -/
theorem rpow_mul_one_sub_integral_le_measureReal_ge_rpow_mul_integral_rpow {p : ℝ} (hp : 1 < p)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nn : 0 ≤ᵐ[μ] Z)
    (hZp : MemLp Z (ENNReal.ofReal p) μ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((1 - θ) * ∫ ω, Z ω ∂μ) ^ p ≤
      μ.real {ω | θ * ∫ ω', Z ω' ∂μ ≤ Z ω} ^ (p - 1) * ∫ ω, Z ω ^ p ∂μ := by
  rw [Real.mul_rpow (sub_nonneg.mpr hθ1) (integral_nonneg_of_ae hZ_nn)]
  exact rpow_one_sub_mul_integral_le_measureReal_ge_rpow_mul_integral_rpow
    hp hZ_meas hZ_nn hZp hθ0 hθ1

/-- **Ratio form of the strict $L^p$ Paley–Zygmund inequality** (`1 < p`, `0 ≤ θ ≤ 1`), explicitly
guarded by `0 < ∫ ω, Z ω ^ p ∂μ`. -/
theorem paley_zygmund_rpow_gt_of_integral_rpow_pos {p : ℝ} (hp : 1 < p) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_nn : 0 ≤ᵐ[μ] Z) (hZp : MemLp Z (ENNReal.ofReal p) μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hpos : 0 < ∫ ω, Z ω ^ p ∂μ) :
    (((1 - θ) ^ p * (∫ ω, Z ω ∂μ) ^ p) / ∫ ω, Z ω ^ p ∂μ) ^ (1 / (p - 1)) ≤
      μ.real {ω | θ * ∫ ω', Z ω' ∂μ < Z ω} := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have h_div : ((1 - θ) ^ p * (∫ ω, Z ω ∂μ) ^ p) / ∫ ω, Z ω ^ p ∂μ ≤
      μ.real {ω | θ * ∫ ω', Z ω' ∂μ < Z ω} ^ (p - 1) := by
    rw [div_le_iff₀ hpos]
    exact rpow_one_sub_mul_integral_le_measureReal_gt_rpow_mul_integral_rpow
      hp hZ_meas hZ_nn hZp hθ0 hθ1
  have h_lhs_nn : 0 ≤ ((1 - θ) ^ p * (∫ ω, Z ω ∂μ) ^ p) / ∫ ω, Z ω ^ p ∂μ :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hθ1) p)
      (Real.rpow_nonneg (integral_nonneg_of_ae hZ_nn) p)) hpos.le
  have h_pow := Real.rpow_le_rpow h_lhs_nn h_div (one_div_nonneg.mpr hp1_pos.le)
  rwa [← Real.rpow_mul measureReal_nonneg, mul_one_div_cancel hp1_pos.ne',
    Real.rpow_one] at h_pow

/-- **Ratio form of the weak $L^p$ Paley–Zygmund inequality** (`1 < p`, `0 ≤ θ ≤ 1`), explicitly
guarded by `0 < ∫ ω, Z ω ^ p ∂μ`. -/
theorem paley_zygmund_rpow_ge_of_integral_rpow_pos {p : ℝ} (hp : 1 < p) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_nn : 0 ≤ᵐ[μ] Z) (hZp : MemLp Z (ENNReal.ofReal p) μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hpos : 0 < ∫ ω, Z ω ^ p ∂μ) :
    (((1 - θ) ^ p * (∫ ω, Z ω ∂μ) ^ p) / ∫ ω, Z ω ^ p ∂μ) ^ (1 / (p - 1)) ≤
      μ.real {ω | θ * ∫ ω', Z ω' ∂μ ≤ Z ω} :=
  (paley_zygmund_rpow_gt_of_integral_rpow_pos hp hZ_meas hZ_nn hZp hθ0 hθ1 hpos).trans
    (measureReal_mono (fun _ (h : _ < _) ↦ le_of_lt h) (measure_ne_top μ _))

/-- **Ratio form of the strict $L^p$ Paley–Zygmund inequality** (`1 < p`, `0 ≤ θ ≤ 1`), guarded by
positivity of the first moment `0 < ∫ ω, Z ω ∂μ`. -/
theorem paley_zygmund_rpow_gt_of_integral_pos {p : ℝ} (hp : 1 < p) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_nn : 0 ≤ᵐ[μ] Z) (hZp : MemLp Z (ENNReal.ofReal p) μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hpos : 0 < ∫ ω, Z ω ∂μ) :
    (((1 - θ) ^ p * (∫ ω, Z ω ∂μ) ^ p) / ∫ ω, Z ω ^ p ∂μ) ^ (1 / (p - 1)) ≤
      μ.real {ω | θ * ∫ ω', Z ω' ∂μ < Z ω} := by
  have h0 := rpow_one_sub_mul_integral_le_measureReal_gt_rpow_mul_integral_rpow
    hp hZ_meas hZ_nn hZp le_rfl zero_le_one
  simp only [sub_zero, Real.one_rpow, one_mul, zero_mul] at h0
  have h_rpow_pos : 0 < (∫ ω, Z ω ∂μ) ^ p := Real.rpow_pos_of_pos hpos p
  have h_meas_rpow_nn : 0 ≤ μ.real {ω | 0 < Z ω} ^ (p - 1) :=
    Real.rpow_nonneg measureReal_nonneg (p - 1)
  have h_zp_pos : 0 < ∫ ω, Z ω ^ p ∂μ :=
    pos_of_mul_pos_right (h_rpow_pos.trans_le h0) h_meas_rpow_nn
  exact paley_zygmund_rpow_gt_of_integral_rpow_pos hp hZ_meas hZ_nn hZp hθ0 hθ1 h_zp_pos

/-- **Ratio form of the weak $L^p$ Paley–Zygmund inequality** (`1 < p`, `0 ≤ θ ≤ 1`), guarded by
positivity of the first moment `0 < ∫ ω, Z ω ∂μ`. -/
theorem paley_zygmund_rpow_ge_of_integral_pos {p : ℝ} (hp : 1 < p) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_nn : 0 ≤ᵐ[μ] Z) (hZp : MemLp Z (ENNReal.ofReal p) μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hpos : 0 < ∫ ω, Z ω ∂μ) :
    (((1 - θ) ^ p * (∫ ω, Z ω ∂μ) ^ p) / ∫ ω, Z ω ^ p ∂μ) ^ (1 / (p - 1)) ≤
      μ.real {ω | θ * ∫ ω', Z ω' ∂μ ≤ Z ω} :=
  (paley_zygmund_rpow_gt_of_integral_pos hp hZ_meas hZ_nn hZp hθ0 hθ1 hpos).trans
    (measureReal_mono (fun _ (h : _ < _) ↦ le_of_lt h) (measure_ne_top μ _))

end HolderPaleyZygmund

/-! ### Fourth-moment $L^1$–$L^2$–$L^4$ interpolation and anti-concentration -/

section FourthMoment

private lemma memLp_two_sq_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX4 : MemLp X 4 μ) :
    MemLp (fun ω ↦ X ω ^ 2) (ENNReal.ofReal 2) μ := by
  have h1 := hX4.norm_rpow_div (q := ENNReal.ofReal 2) (Or.inl (by norm_num)) ENNReal.ofReal_ne_top
  have h_exp : (4 : ℝ≥0∞) / ENNReal.ofReal 2 = ENNReal.ofReal 2 := by
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [h4, ← ENNReal.ofReal_div_of_pos two_pos]
    norm_num
  have h_toReal : (ENNReal.ofReal 2).toReal = 2 := ENNReal.toReal_ofReal zero_le_two
  have h_fun : (fun ω ↦ ‖X ω‖ ^ (2 : ℝ)) = fun ω ↦ X ω ^ 2 := by
    ext ω
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rwa [h_exp, h_toReal, h_fun] at h1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Fourth-moment $L^1$–$L^2$–$L^4$ log-convexity interpolation**: for any `X ∈ L^4(μ)` on a
probability space,
`(∫ ω, X ω ^ 2 ∂μ) ^ 3 ≤ (∫ ω, |X ω| ∂μ) ^ 2 * ∫ ω, X ω ^ 4 ∂μ`. -/
theorem pow_three_integral_sq_le_sq_integral_abs_mul_integral_pow_four {X : Ω → ℝ}
    (hX4 : MemLp X 4 μ) :
    (∫ ω, X ω ^ 2 ∂μ) ^ 3 ≤ (∫ ω, |X ω| ∂μ) ^ 2 * ∫ ω, X ω ^ 4 ∂μ := by
  let f : Ω → ℝ := fun ω ↦ |X ω| ^ ((2 : ℝ) / 3)
  let g : Ω → ℝ := fun ω ↦ |X ω| ^ ((4 : ℝ) / 3)
  have hpq : ((3 : ℝ) / 2).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]
    constructor <;> norm_num
  have hf_nn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hg_nn : 0 ≤ᵐ[μ] g := Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hX1 : MemLp X 1 μ := hX4.mono_exponent (by norm_num)
  have hf_Lp : MemLp f (ENNReal.ofReal (3 / 2)) μ := by
    have h1 := hX1.norm_rpow_div (q := ENNReal.ofReal (2 / 3)) (Or.inl one_ne_zero)
      ENNReal.ofReal_ne_top
    have h_exp : (1 : ℝ≥0∞) / ENNReal.ofReal (2 / 3) = ENNReal.ofReal (3 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by positivity)]
      norm_num
    have h_toReal : (ENNReal.ofReal (2 / 3)).toReal = 2 / 3 :=
      ENNReal.toReal_ofReal (by positivity)
    simpa [f, Real.norm_eq_abs, h_exp, h_toReal] using h1
  have hg_Lp : MemLp g (ENNReal.ofReal 3) μ := by
    have h1 := hX4.norm_rpow_div (q := ENNReal.ofReal (4 / 3)) (Or.inl (by norm_num))
      ENNReal.ofReal_ne_top
    have h_exp : (4 : ℝ≥0∞) / ENNReal.ofReal (4 / 3) = ENNReal.ofReal 3 := by
      have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [h4, ← ENNReal.ofReal_div_of_pos (by positivity)]
      norm_num
    have h_toReal : (ENNReal.ofReal (4 / 3)).toReal = 4 / 3 :=
      ENNReal.toReal_ofReal (by positivity)
    simpa [g, Real.norm_eq_abs, h_exp, h_toReal] using h1
  have h_holder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq hf_nn hg_nn hf_Lp hg_Lp
  have h_fg : (fun ω ↦ f ω * g ω) = fun ω ↦ X ω ^ 2 := by
    ext ω
    dsimp [f, g]
    rw [← Real.rpow_add' (abs_nonneg (X ω)) (by norm_num)]
    norm_num [sq_abs]
  have h_fp : (fun ω ↦ f ω ^ ((3 : ℝ) / 2)) = fun ω ↦ |X ω| := by
    ext ω
    dsimp [f]
    rw [← Real.rpow_mul (abs_nonneg (X ω))]
    norm_num
  have h_gq : (fun ω ↦ g ω ^ (3 : ℝ)) = fun ω ↦ X ω ^ 4 := by
    ext ω
    dsimp [g]
    rw [← Real.rpow_mul (abs_nonneg (X ω))]
    have h4 : (4 : ℝ) / 3 * 3 = (4 : ℕ) := by norm_num
    rw [h4, Real.rpow_natCast]
    have habs4 : |X ω| ^ 4 = (|X ω| ^ 2) ^ 2 := by ring
    rw [habs4, sq_abs]
    ring
  rw [h_fg, h_fp, h_gq] at h_holder
  have h_lhs_nn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (X ω)
  have h_abs_nn : 0 ≤ ∫ ω, |X ω| ∂μ := integral_nonneg fun ω ↦ abs_nonneg (X ω)
  have h_x4_nn : 0 ≤ ∫ ω, X ω ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  have h_cube := pow_le_pow_left₀ h_lhs_nn h_holder 3
  have h_rhs_cube :
      (((∫ ω, |X ω| ∂μ) ^ (1 / ((3 : ℝ) / 2)) * (∫ ω, X ω ^ 4 ∂μ) ^ (1 / (3 : ℝ))) ^ 3) =
        (∫ ω, |X ω| ∂μ) ^ 2 * ∫ ω, X ω ^ 4 ∂μ := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((∫ ω, X ω ^ 4 ∂μ) ^ _),
      ← Real.rpow_mul h_abs_nn, ← Real.rpow_mul h_x4_nn]
    have e1 : 1 / ((3 : ℝ) / 2) * (3 : ℕ) = (2 : ℕ) := by norm_num
    have e2 : 1 / (3 : ℝ) * (3 : ℕ) = 1 := by norm_num
    rw [e1, e2, Real.rpow_natCast, Real.rpow_one]
  rwa [h_rhs_cube] at h_cube

/-- **Berger's fourth-moment $L^1$ lower bound** (guarded by `0 < ∫ ω, X ω ^ 4 ∂μ`): for
`X ∈ L^4(μ)` on a probability space with `0 < ∫ ω, X ω ^ 4 ∂μ`,
`(∫ ω, X ω ^ 2 ∂μ) ^ ((3 : ℝ) / 2) / (∫ ω, X ω ^ 4 ∂μ) ^ ((1 : ℝ) / 2) ≤ ∫ ω, |X ω| ∂μ`. -/
theorem rpow_integral_sq_div_rpow_integral_pow_four_le_integral_abs {X : Ω → ℝ}
    (hX4 : MemLp X 4 μ) (hpos : 0 < ∫ ω, X ω ^ 4 ∂μ) :
    (∫ ω, X ω ^ 2 ∂μ) ^ ((3 : ℝ) / 2) / (∫ ω, X ω ^ 4 ∂μ) ^ ((1 : ℝ) / 2) ≤
      ∫ ω, |X ω| ∂μ := by
  have h_x2_nn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (X ω)
  have h_abs_nn : 0 ≤ ∫ ω, |X ω| ∂μ := integral_nonneg fun ω ↦ abs_nonneg (X ω)
  have h_den_pos : 0 < (∫ ω, X ω ^ 4 ∂μ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hpos _
  rw [div_le_iff₀ h_den_pos]
  have h_cube := pow_three_integral_sq_le_sq_integral_abs_mul_integral_pow_four hX4
  have h_root := Real.rpow_le_rpow (pow_nonneg h_x2_nn 3) h_cube (by positivity : (0 : ℝ) ≤ 1 / 2)
  have hlhs : ((∫ ω, X ω ^ 2 ∂μ) ^ 3) ^ ((1 : ℝ) / 2) = (∫ ω, X ω ^ 2 ∂μ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (∫ ω, X ω ^ 2 ∂μ) 3, ← Real.rpow_mul h_x2_nn]
    norm_num
  have hrhs : ((∫ ω, |X ω| ∂μ) ^ 2 * ∫ ω, X ω ^ 4 ∂μ) ^ ((1 : ℝ) / 2) =
      (∫ ω, |X ω| ∂μ) * (∫ ω, X ω ^ 4 ∂μ) ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow (sq_nonneg _) hpos.le, ← Real.rpow_natCast (∫ ω, |X ω| ∂μ) 2,
      ← Real.rpow_mul h_abs_nn]
    norm_num
  rwa [hlhs, hrhs] at h_root

/-- **Berger's fourth-moment $L^1$ lower bound** guarded by `0 < ∫ ω, X ω ^ 2 ∂μ`: positivity of the
second moment automatically forces `0 < ∫ ω, X ω ^ 4 ∂μ`. -/
theorem rpow_integral_sq_div_le_integral_abs_of_integral_sq_pos
    {X : Ω → ℝ} (hX4 : MemLp X 4 μ) (hpos : 0 < ∫ ω, X ω ^ 2 ∂μ) :
    (∫ ω, X ω ^ 2 ∂μ) ^ ((3 : ℝ) / 2) / (∫ ω, X ω ^ 4 ∂μ) ^ ((1 : ℝ) / 2) ≤
      ∫ ω, |X ω| ∂μ := by
  have h_cube := pow_three_integral_sq_le_sq_integral_abs_mul_integral_pow_four hX4
  have h_x4_pos : 0 < ∫ ω, X ω ^ 4 ∂μ :=
    pos_of_mul_pos_right ((pow_pos hpos 3).trans_le h_cube) (sq_nonneg _)
  exact rpow_integral_sq_div_rpow_integral_pow_four_le_integral_abs hX4 h_x4_pos

/-- **Fourth-moment Paley–Zygmund anti-concentration inequality** (strict superlevel product form):
for measurable `X : Ω → ℝ` with `X ∈ L^4(μ)` and `0 ≤ θ ≤ 1`, `(1 - θ) ^ 2 *
(∫ ω, X ω ^ 2 ∂μ) ^ 2 ≤ μ.real {ω | θ * ∫ ω', X ω' ^ 2 ∂μ < X ω ^ 2} * ∫ ω, X ω ^ 4 ∂μ`. -/
theorem sq_one_sub_mul_sq_integral_sq_le_measureReal_sq_gt_mul_integral_pow_four {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX4 : MemLp X 4 μ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 ≤
      μ.real {ω | θ * ∫ ω', X ω' ^ 2 ∂μ < X ω ^ 2} * ∫ ω, X ω ^ 4 ∂μ := by
  have h := rpow_one_sub_mul_integral_le_measureReal_gt_rpow_mul_integral_rpow
    one_lt_two (hX_meas.pow_const 2) (Eventually.of_forall fun ω ↦ sq_nonneg (X ω))
    (memLp_two_sq_of_memLp_four hX4) hθ0 hθ1
  have h_pow4 : (fun ω ↦ (X ω ^ 2) ^ (2 : ℝ)) = fun ω ↦ X ω ^ 4 := by
    ext ω
    rw [Real.rpow_two]
    ring
  have h_sub : (2 : ℝ) - 1 = 1 := by norm_num
  rw [Real.rpow_two, Real.rpow_two, h_sub, Real.rpow_one, h_pow4] at h
  exact h

/-- **Fourth-moment Paley–Zygmund anti-concentration inequality** (weak superlevel product form):
for measurable `X : Ω → ℝ` with `X ∈ L^4(μ)` and `0 ≤ θ ≤ 1`, `(1 - θ) ^ 2 *
(∫ ω, X ω ^ 2 ∂μ) ^ 2 ≤ μ.real {ω | θ * ∫ ω', X ω' ^ 2 ∂μ ≤ X ω ^ 2} * ∫ ω, X ω ^ 4 ∂μ`. -/
theorem sq_one_sub_mul_sq_integral_sq_le_measureReal_sq_ge_mul_integral_pow_four {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX4 : MemLp X 4 μ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 ≤
      μ.real {ω | θ * ∫ ω', X ω' ^ 2 ∂μ ≤ X ω ^ 2} * ∫ ω, X ω ^ 4 ∂μ :=
  (sq_one_sub_mul_sq_integral_sq_le_measureReal_sq_gt_mul_integral_pow_four
    hX_meas hX4 hθ0 hθ1).trans
    (mul_le_mul_of_nonneg_right
      (measureReal_mono (fun _ (h : _ < _) ↦ le_of_lt h) (measure_ne_top μ _))
      (integral_nonneg fun _ ↦ by positivity))

/-- Ratio form of the strict fourth-moment anti-concentration inequality, guarded by
`0 < ∫ ω, X ω ^ 4 ∂μ`. -/
theorem paley_zygmund_pow_four_gt_of_integral_pow_four_pos {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX4 : MemLp X 4 μ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpos : 0 < ∫ ω, X ω ^ 4 ∂μ) :
    (1 - θ) ^ 2 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 / ∫ ω, X ω ^ 4 ∂μ ≤
      μ.real {ω | θ * ∫ ω', X ω' ^ 2 ∂μ < X ω ^ 2} := by
  rw [div_le_iff₀ hpos]
  exact sq_one_sub_mul_sq_integral_sq_le_measureReal_sq_gt_mul_integral_pow_four
    hX_meas hX4 hθ0 hθ1

/-- Ratio form of the weak fourth-moment anti-concentration inequality, guarded by
`0 < ∫ ω, X ω ^ 4 ∂μ`. -/
theorem paley_zygmund_pow_four_ge_of_integral_pow_four_pos {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX4 : MemLp X 4 μ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpos : 0 < ∫ ω, X ω ^ 4 ∂μ) :
    (1 - θ) ^ 2 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 / ∫ ω, X ω ^ 4 ∂μ ≤
      μ.real {ω | θ * ∫ ω', X ω' ^ 2 ∂μ ≤ X ω ^ 2} :=
  (paley_zygmund_pow_four_gt_of_integral_pow_four_pos hX_meas hX4 hθ0 hθ1 hpos).trans
    (measureReal_mono (fun _ (h : _ < _) ↦ le_of_lt h) (measure_ne_top μ _))

/-- Ratio form of the strict fourth-moment anti-concentration inequality, guarded by
`0 < ∫ ω, X ω ^ 2 ∂μ`. -/
theorem paley_zygmund_pow_four_gt_of_integral_sq_pos {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX4 : MemLp X 4 μ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpos : 0 < ∫ ω, X ω ^ 2 ∂μ) :
    (1 - θ) ^ 2 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 / ∫ ω, X ω ^ 4 ∂μ ≤
      μ.real {ω | θ * ∫ ω', X ω' ^ 2 ∂μ < X ω ^ 2} := by
  have h_cube := pow_three_integral_sq_le_sq_integral_abs_mul_integral_pow_four hX4
  have h_x4_pos : 0 < ∫ ω, X ω ^ 4 ∂μ :=
    pos_of_mul_pos_right ((pow_pos hpos 3).trans_le h_cube) (sq_nonneg _)
  exact paley_zygmund_pow_four_gt_of_integral_pow_four_pos hX_meas hX4 hθ0 hθ1 h_x4_pos

/-- Ratio form of the weak fourth-moment anti-concentration inequality, guarded by
`0 < ∫ ω, X ω ^ 2 ∂μ`. -/
theorem paley_zygmund_pow_four_ge_of_integral_sq_pos {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX4 : MemLp X 4 μ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpos : 0 < ∫ ω, X ω ^ 2 ∂μ) :
    (1 - θ) ^ 2 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 / ∫ ω, X ω ^ 4 ∂μ ≤
      μ.real {ω | θ * ∫ ω', X ω' ^ 2 ∂μ ≤ X ω ^ 2} :=
  (paley_zygmund_pow_four_gt_of_integral_sq_pos hX_meas hX4 hθ0 hθ1 hpos).trans
    (measureReal_mono (fun _ (h : _ < _) ↦ le_of_lt h) (measure_ne_top μ _))

end FourthMoment

/-! ### Rademacher sharpness and non-vacuity witnesses -/

section RademacherSharpness

/-- Rademacher sharpness witness for Berger's fourth-moment $L^1$–$L^2$–$L^4$ interpolation: under
`TauCeti.Probability.rademacherMeasure`, the coordinate variable `x ↦ x` has `|x| = 1`, `x ^ 2 = 1`,
and `x ^ 4 = 1` on `{-1, 1}`, attaining exact equality `1 ^ 3 = 1 ^ 2 * 1 = 1` with strictly
positive fourth moment. -/
theorem pow_three_integral_sq_eq_rademacherMeasure :
    (∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure) = 1 ∧
      (∫ x : ℝ, |x| ∂TauCeti.Probability.rademacherMeasure) = 1 ∧
      (∫ x : ℝ, x ^ 4 ∂TauCeti.Probability.rademacherMeasure) = 1 ∧
      (∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure) ^ 3 =
        (∫ x : ℝ, |x| ∂TauCeti.Probability.rademacherMeasure) ^ 2 *
          ∫ x : ℝ, x ^ 4 ∂TauCeti.Probability.rademacherMeasure := by
  have h2 : Even (2 : ℕ) := by decide
  have h4 : Even (4 : ℕ) := by decide
  rw [TauCeti.Probability.integral_pow_rademacherMeasure 2,
    TauCeti.Probability.integral_pow_rademacherMeasure 4,
    TauCeti.Probability.integral_rademacherMeasure]
  simp only [h2, h4, ↓reduceIte, smul_eq_mul]
  norm_num

/-- Rademacher sharpness witness for fourth-moment Paley–Zygmund anti-concentration: for every
`θ < 1`, the strict superlevel event `{x : ℝ | θ * ∫ y, y ^ 2 ∂rademacherMeasure < x ^ 2}` has
Rademacher probability `1`, attaining `(1 - θ) ^ 2 = 1` at `θ = 0`. -/
theorem paley_zygmund_pow_four_rademacherMeasure_eq_one {θ : ℝ} (hθ : θ < 1) :
    TauCeti.Probability.rademacherMeasure.real
      {x : ℝ | θ * (∫ y : ℝ, y ^ 2 ∂TauCeti.Probability.rademacherMeasure) < x ^ 2} = 1 := by
  have h2 : Even (2 : ℕ) := by decide
  rw [TauCeti.Probability.integral_pow_rademacherMeasure 2]
  simp only [h2, ↓reduceIte, mul_one]
  have h_mem_neg : (-1 : ℝ) ∈ {x : ℝ | θ < x ^ 2} := by
    simp only [mem_ofPred_eq]
    linarith
  have h_mem_pos : (1 : ℝ) ∈ {x : ℝ | θ < x ^ 2} := by
    simp only [mem_ofPred_eq]
    linarith
  have h_le_one : TauCeti.Probability.rademacherMeasure.real {x : ℝ | θ < x ^ 2} ≤ 1 := by
    have hle := measureReal_mono (subset_univ {x : ℝ | θ < x ^ 2})
      (measure_ne_top TauCeti.Probability.rademacherMeasure univ)
    rwa [probReal_univ] at hle
  have h_ge_one : 1 ≤ TauCeti.Probability.rademacherMeasure.real {x : ℝ | θ < x ^ 2} := by
    have hsub : ({(-1 : ℝ)} ∪ {(1 : ℝ)} : Set ℝ) ⊆ {x : ℝ | θ < x ^ 2} := by
      intro x hx
      rcases hx with rfl | rfl
      · exact h_mem_neg
      · exact h_mem_pos
    have hdisj : Disjoint ({(-1 : ℝ)} : Set ℝ) {(1 : ℝ)} :=
      disjoint_singleton.mpr (by norm_num)
    have hpair :
        TauCeti.Probability.rademacherMeasure.real ({(-1 : ℝ)} ∪ {(1 : ℝ)} : Set ℝ) = 1 := by
      rw [measureReal_union hdisj (measurableSet_singleton 1), measureReal_def, measureReal_def,
        TauCeti.Probability.rademacherMeasure_singleton,
        TauCeti.Probability.rademacherMeasure_singleton]
      norm_num
    rw [← hpair]
    exact measureReal_mono hsub (measure_ne_top _ _)
  exact le_antisymm h_le_one h_ge_one

end RademacherSharpness

end ProbabilityTheory
