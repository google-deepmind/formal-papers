module

public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Cantelli's One-Sided Concentration Inequality and Extremal Two-Point Laws

This module develops the shifted quadratic expectation identity for square-integrable real random
variables on probability spaces, Cantelli's sharp one-sided upper- and lower-tail concentration
inequalities in both division-free product form (`0 ≤ t`) and strictly guarded ratio form
(`0 < t`), strict domination of Cantelli's ratio over the two-sided Chebyshev ratio whenever
`0 < variance X μ`, the sign-free Cantelli–Paley–Zygmund fractional-mean lower and upper tail
bounds, and explicit two-point Bernoulli extremality attaining Cantelli's bound for every positive
variance `v > 0` and threshold `t > 0`:

- **Shifted quadratic expectation identity**: for any `X ∈ L²(μ)` on a probability space and any
  real shift `u : ℝ`, `(X - μ[X] + u)²` is integrable with expectation `variance X μ + u ^ 2`, and
  `(X - c)²` has expectation `variance X μ + (μ[X] - c) ^ 2`.
- **Cantelli's one-sided inequality** without any explicit measurability hypothesis beyond
  `MemLp X 2 μ` (passing internally to `hX.aemeasurable.mk X`): shifted quadratic upper-tail bound
  for `0 ≤ t + u`, division-free product bounds for `0 ≤ t`, ratio bounds for `0 < t`, strict
  improvement over Chebyshev's `variance X μ / t ^ 2` when `0 < variance X μ`, and sign-free
  Cantelli–Paley–Zygmund fractional-mean bounds.
- **Two-point Bernoulli extremality**: `cantelliExtremalWeight v t` and
  `cantelliExtremalMeasure v t` place mass `v / (v + t ^ 2)` at `t` and mass `t ^ 2 / (v + t ^ 2)`
  at `-v / t`, yielding a centered `L²` identity variable on `ℝ` (`[Nontrivial ℝ]`) of variance `v`
  whose upper tail `{x | t ≤ x}` equals `v / (v + t ^ 2)` on the nose.

## Main declarations

- `ProbabilityTheory.integrable_sub_integral_add_sq`,
  `ProbabilityTheory.integral_sub_integral_add_sq`,
  `ProbabilityTheory.integrable_sub_const_sq`,
  `ProbabilityTheory.integral_sub_const_sq`: integrability and variance-plus-bias formulas for
  shifted quadratic deviations.
- `ProbabilityTheory.sq_add_mul_measureReal_sub_integral_ge_le`,
  `ProbabilityTheory.variance_add_sq_mul_measureReal_sub_integral_ge_le`,
  `ProbabilityTheory.variance_add_sq_mul_measureReal_sub_integral_le_neg_le`,
  `ProbabilityTheory.variance_add_sq_mul_measureReal_integral_add_le`,
  `ProbabilityTheory.variance_add_sq_mul_measureReal_le_integral_sub_le`: shifted quadratic and
  product-form Cantelli tail bounds.
- `ProbabilityTheory.variance_add_sq_pos`,
  `ProbabilityTheory.measureReal_sub_integral_ge_le_variance_div`,
  `ProbabilityTheory.measureReal_sub_integral_le_neg_le_variance_div`,
  `ProbabilityTheory.measureReal_integral_add_le_variance_div`,
  `ProbabilityTheory.measureReal_le_integral_sub_le_variance_div`,
  `ProbabilityTheory.variance_div_add_sq_lt_variance_div_sq`,
  `ProbabilityTheory.measureReal_sub_integral_ge_lt_variance_div_sq`,
  `ProbabilityTheory.measureReal_sub_integral_le_neg_lt_variance_div_sq`: ratio-form Cantelli tail
  bounds and strict domination over Chebyshev's bound.
- `ProbabilityTheory.variance_add_sq_mul_measureReal_le_mul_integral_le`,
  `ProbabilityTheory.measureReal_le_mul_integral_le_variance_div`,
  `ProbabilityTheory.cantelli_paley_zygmund_gt`,
  `ProbabilityTheory.cantelli_paley_zygmund_ge`,
  `ProbabilityTheory.paley_zygmund_ratio_le_cantelli_ratio`: fractional-mean lower-tail upper
  bounds and Cantelli–Paley–Zygmund upper-tail lower bounds.
- `ProbabilityTheory.cantelliExtremalWeight`,
  `ProbabilityTheory.cantelliExtremalMeasure`,
  `ProbabilityTheory.memLp_id_cantelliExtremalMeasure`,
  `ProbabilityTheory.integral_id_cantelliExtremalMeasure`,
  `ProbabilityTheory.variance_id_cantelliExtremalMeasure`,
  `ProbabilityTheory.cantelliExtremalMeasure_real_Ici`,
  `ProbabilityTheory.cantelliExtremalMeasure_real_sub_integral_ge_eq`,
  `ProbabilityTheory.exists_nontrivial_cantelli_sharp`: two-point extremal Bernoulli construction
  and sharpness of Cantelli's inequality on `ℝ`.

## References

* Nikhil Bansal, Ohad Feldheim, *The Power of Two Choices in Graphical Allocation*,
  arXiv:2106.06051 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal unitInterval

namespace ProbabilityTheory

/-! ### Shifted quadratic expectation identity -/

section ShiftedSecondMoment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- On a probability space, if `X` belongs to `L²(μ)`, then for every real shift `u` the shifted
centered square `ω ↦ (X ω - μ[X] + u) ^ 2` is integrable. -/
theorem integrable_sub_integral_add_sq (hX : MemLp X 2 μ) (u : ℝ) :
    Integrable (fun ω ↦ (X ω - μ[X] + u) ^ 2) μ := by
  simpa only [Pi.add_apply, Pi.sub_apply] using
    ((hX.sub (memLp_const μ[X])).add (memLp_const u)).integrable_sq

/-- **Shifted quadratic expectation identity**: on a probability space, for every `X ∈ L²(μ)` and
every real shift `u`, the expectation of `(X - μ[X] + u) ^ 2` equals `variance X μ + u ^ 2`. -/
theorem integral_sub_integral_add_sq (hX : MemLp X 2 μ) (u : ℝ) :
    ∫ ω, (X ω - μ[X] + u) ^ 2 ∂μ = variance X μ + u ^ 2 := by
  set m : ℝ := μ[X]
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hYm : MemLp (fun ω ↦ X ω - m) 2 μ := by
    have hsub := hX.sub (memLp_const m)
    rwa [Pi.sub_def] at hsub
  have hYi : Integrable (fun ω ↦ X ω - m) μ := hYm.integrable one_le_two
  have hY2 : Integrable (fun ω ↦ (X ω - m) ^ 2) μ := hYm.integrable_sq
  have hexp : (fun ω ↦ (X ω - m + u) ^ 2) =
      fun ω ↦ (X ω - m) ^ 2 + (2 * u * (X ω - m) + u ^ 2) := by
    ext ω
    ring
  have hlin : Integrable (fun ω ↦ 2 * u * (X ω - m) + u ^ 2) μ :=
    (hYi.const_mul (2 * u)).add (integrable_const (u ^ 2))
  rw [hexp, integral_add hY2 hlin, integral_add (hYi.const_mul (2 * u)) (integrable_const (u ^ 2)),
    integral_const_mul, integral_sub hXi (integrable_const m), integral_const, integral_const,
    ← variance_eq_integral hX.aemeasurable]
  simp only [probReal_univ, smul_eq_mul, one_mul, m]
  ring

/-- On a probability space, if `X` belongs to `L²(μ)`, then `ω ↦ (X ω - c) ^ 2` is integrable for
every constant `c : ℝ`. -/
theorem integrable_sub_const_sq (hX : MemLp X 2 μ) (c : ℝ) :
    Integrable (fun ω ↦ (X ω - c) ^ 2) μ := by
  simpa only [Pi.sub_apply] using (hX.sub (memLp_const c)).integrable_sq

/-- Bias–variance decomposition on a probability space: for `X ∈ L²(μ)` and any `c : ℝ`, the
expected squared deviation around `c` equals `variance X μ + (μ[X] - c) ^ 2`. -/
theorem integral_sub_const_sq (hX : MemLp X 2 μ) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂μ = variance X μ + (μ[X] - c) ^ 2 := by
  have hrewrite : (fun ω ↦ (X ω - c) ^ 2) = fun ω ↦ (X ω - μ[X] + (μ[X] - c)) ^ 2 := by
    ext ω
    ring
  rw [hrewrite]
  exact integral_sub_integral_add_sq hX (μ[X] - c)

end ShiftedSecondMoment

/-! ### Cantelli's one-sided concentration inequality -/

section CantelliInequality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Strict positivity of the Cantelli denominator `variance X μ + t ^ 2` whenever `0 < t`. -/
theorem variance_add_sq_pos (X : Ω → ℝ) (μ : Measure Ω) {t : ℝ} (ht : 0 < t) :
    0 < variance X μ + t ^ 2 :=
  add_pos_of_nonneg_of_pos (variance_nonneg X μ) (sq_pos_of_pos ht)

/-- Strict improvement of Cantelli's ratio over Chebyshev's ratio whenever `0 < variance X μ` and
`0 < t`. -/
theorem variance_div_add_sq_lt_variance_div_sq {X : Ω → ℝ} (hvar : 0 < variance X μ) {t : ℝ}
    (ht : 0 < t) :
    variance X μ / (variance X μ + t ^ 2) < variance X μ / t ^ 2 :=
  div_lt_div_of_pos_left hvar (sq_pos_of_pos ht) (lt_add_of_pos_left (t ^ 2) hvar)

section ProbabilitySpace

variable [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- Shifted quadratic upper-tail inequality: for any `X ∈ L²(μ)` on a probability space and any
`t, u : ℝ` satisfying `0 ≤ t + u`, one has
`(t + u) ^ 2 * μ.real {ω | t ≤ X ω - μ[X]} ≤ variance X μ + u ^ 2`. -/
theorem sq_add_mul_measureReal_sub_integral_ge_le (hX : MemLp X 2 μ) {t u : ℝ}
    (htu : 0 ≤ t + u) :
    (t + u) ^ 2 * μ.real {ω | t ≤ X ω - μ[X]} ≤ variance X μ + u ^ 2 := by
  let Y : Ω → ℝ := hX.aemeasurable.mk X
  have hYm : Measurable Y := hX.aemeasurable.measurable_mk
  have hXY : X =ᵐ[μ] Y := hX.aemeasurable.ae_eq_mk
  have hY_Lp : MemLp Y 2 μ := hX.ae_eq hXY
  have hm : μ[X] = μ[Y] := integral_congr_ae hXY
  have hvar : variance X μ = variance Y μ := variance_congr hXY
  set E : Set Ω := {ω | t ≤ Y ω - μ[Y]}
  have hEm : MeasurableSet E := measurableSet_le measurable_const (hYm.sub measurable_const)
  have hset : ({ω | t ≤ X ω - μ[X]} : Set Ω) =ᵐ[μ] E := by
    filter_upwards [hXY] with ω hω
    simp only [Set.mem_ofPred_eq, E, hω, hm]
  have hmeas_eq : μ.real {ω | t ≤ X ω - μ[X]} = μ.real E := by
    rw [measureReal_def, measure_congr hset, ← measureReal_def]
  have hpt : ∀ ω, E.indicator (fun _ ↦ (t + u) ^ 2) ω ≤ (Y ω - μ[Y] + u) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ E
    · simp only [hω, Set.indicator_of_mem]
      have hge : t ≤ Y ω - μ[Y] := hω
      exact pow_le_pow_left₀ htu (by linarith) 2
    · simp only [hω, not_false_eq_true, Set.indicator_of_notMem]
      exact sq_nonneg _
  have hint_ind : Integrable (E.indicator fun _ ↦ (t + u) ^ 2) μ :=
    (integrable_const ((t + u) ^ 2)).indicator hEm
  have hint_le := integral_mono hint_ind (integrable_sub_integral_add_sq hY_Lp u) hpt
  rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm,
    integral_sub_integral_add_sq hY_Lp u, ← hmeas_eq, ← hvar] at hint_le
  exact hint_le

/-- **Cantelli's one-sided upper-tail inequality (product form)**: for every `X ∈ L²(μ)` on a
probability space and every `t ≥ 0`,
`(variance X μ + t ^ 2) * μ.real {ω | t ≤ X ω - μ[X]} ≤ variance X μ`. -/
theorem variance_add_sq_mul_measureReal_sub_integral_ge_le (hX : MemLp X 2 μ) {t : ℝ}
    (ht : 0 ≤ t) :
    (variance X μ + t ^ 2) * μ.real {ω | t ≤ X ω - μ[X]} ≤ variance X μ := by
  set v : ℝ := variance X μ
  have hv : 0 ≤ v := variance_nonneg X μ
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact mul_le_of_le_one_right hv ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  · set u : ℝ := v / t
    have hu : 0 ≤ u := div_nonneg hv ht_pos.le
    have hstep := sq_add_mul_measureReal_sub_integral_ge_le hX (t := t) (u := u) (by linarith)
    have hpos : 0 < (v + t ^ 2) / t ^ 2 :=
      div_pos (variance_add_sq_pos X μ ht_pos) (sq_pos_of_pos ht_pos)
    have hL : (t + u) ^ 2 * μ.real {ω | t ≤ X ω - μ[X]} =
        ((v + t ^ 2) / t ^ 2) * ((v + t ^ 2) * μ.real {ω | t ≤ X ω - μ[X]}) := by
      simp only [u]
      field_simp [ht_pos.ne']
      ring
    have hR : v + u ^ 2 = ((v + t ^ 2) / t ^ 2) * v := by
      simp only [u]
      field_simp [ht_pos.ne']
      ring
    rw [hL, hR] at hstep
    exact le_of_mul_le_mul_left hstep hpos

/-- **Cantelli's one-sided lower-tail inequality (product form)**: for every `X ∈ L²(μ)` on a
probability space and every `t ≥ 0`,
`(variance X μ + t ^ 2) * μ.real {ω | X ω - μ[X] ≤ -t} ≤ variance X μ`. -/
theorem variance_add_sq_mul_measureReal_sub_integral_le_neg_le (hX : MemLp X 2 μ) {t : ℝ}
    (ht : 0 ≤ t) :
    (variance X μ + t ^ 2) * μ.real {ω | X ω - μ[X] ≤ -t} ≤ variance X μ := by
  have hneg := variance_add_sq_mul_measureReal_sub_integral_ge_le (X := fun ω ↦ -X ω) hX.neg ht
  have hset : {ω | t ≤ -X ω - μ[fun ω' ↦ -X ω']} = {ω | X ω - μ[X] ≤ -t} := by
    rw [integral_neg]
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  simpa only [variance_fun_neg, hset] using hneg

/-- Uncentered upper-tail Cantelli product bound: for `X ∈ L²(μ)` on a probability space and
`0 ≤ t`, `(variance X μ + t ^ 2) * μ.real {ω | μ[X] + t ≤ X ω} ≤ variance X μ`. -/
theorem variance_add_sq_mul_measureReal_integral_add_le (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 ≤ t) :
    (variance X μ + t ^ 2) * μ.real {ω | μ[X] + t ≤ X ω} ≤ variance X μ := by
  have hset : {ω | μ[X] + t ≤ X ω} = {ω | t ≤ X ω - μ[X]} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact variance_add_sq_mul_measureReal_sub_integral_ge_le hX ht

/-- Uncentered lower-tail Cantelli product bound: for `X ∈ L²(μ)` on a probability space and
`0 ≤ t`, `(variance X μ + t ^ 2) * μ.real {ω | X ω ≤ μ[X] - t} ≤ variance X μ`. -/
theorem variance_add_sq_mul_measureReal_le_integral_sub_le (hX : MemLp X 2 μ) {t : ℝ}
    (ht : 0 ≤ t) :
    (variance X μ + t ^ 2) * μ.real {ω | X ω ≤ μ[X] - t} ≤ variance X μ := by
  have hset : {ω | X ω ≤ μ[X] - t} = {ω | X ω - μ[X] ≤ -t} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact variance_add_sq_mul_measureReal_sub_integral_le_neg_le hX ht

/-- **Cantelli's one-sided upper-tail inequality (ratio form)**: for every `X ∈ L²(μ)` on a
probability space and every `t > 0`,
`μ.real {ω | t ≤ X ω - μ[X]} ≤ variance X μ / (variance X μ + t ^ 2)`. -/
theorem measureReal_sub_integral_ge_le_variance_div (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ X ω - μ[X]} ≤ variance X μ / (variance X μ + t ^ 2) := by
  rw [le_div_iff₀' (variance_add_sq_pos X μ ht)]
  exact variance_add_sq_mul_measureReal_sub_integral_ge_le hX ht.le

/-- **Cantelli's one-sided lower-tail inequality (ratio form)**: for every `X ∈ L²(μ)` on a
probability space and every `t > 0`,
`μ.real {ω | X ω - μ[X] ≤ -t} ≤ variance X μ / (variance X μ + t ^ 2)`. -/
theorem measureReal_sub_integral_le_neg_le_variance_div (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | X ω - μ[X] ≤ -t} ≤ variance X μ / (variance X μ + t ^ 2) := by
  rw [le_div_iff₀' (variance_add_sq_pos X μ ht)]
  exact variance_add_sq_mul_measureReal_sub_integral_le_neg_le hX ht.le

/-- Uncentered upper-tail Cantelli ratio bound: for `X ∈ L²(μ)` on a probability space and
`t > 0`, `μ.real {ω | μ[X] + t ≤ X ω} ≤ variance X μ / (variance X μ + t ^ 2)`. -/
theorem measureReal_integral_add_le_variance_div (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | μ[X] + t ≤ X ω} ≤ variance X μ / (variance X μ + t ^ 2) := by
  rw [le_div_iff₀' (variance_add_sq_pos X μ ht)]
  exact variance_add_sq_mul_measureReal_integral_add_le hX ht.le

/-- Uncentered lower-tail Cantelli ratio bound: for `X ∈ L²(μ)` on a probability space and
`t > 0`, `μ.real {ω | X ω ≤ μ[X] - t} ≤ variance X μ / (variance X μ + t ^ 2)`. -/
theorem measureReal_le_integral_sub_le_variance_div (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | X ω ≤ μ[X] - t} ≤ variance X μ / (variance X μ + t ^ 2) := by
  rw [le_div_iff₀' (variance_add_sq_pos X μ ht)]
  exact variance_add_sq_mul_measureReal_le_integral_sub_le hX ht.le

/-- Whenever `0 < variance X μ` and `0 < t`, the upper-tail probability of `X - μ[X]` is strictly
smaller than Chebyshev's ratio `variance X μ / t ^ 2`. -/
theorem measureReal_sub_integral_ge_lt_variance_div_sq (hX : MemLp X 2 μ)
    (hvar : 0 < variance X μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ X ω - μ[X]} < variance X μ / t ^ 2 :=
  (measureReal_sub_integral_ge_le_variance_div hX ht).trans_lt
    (variance_div_add_sq_lt_variance_div_sq hvar ht)

/-- Whenever `0 < variance X μ` and `0 < t`, the lower-tail probability of `X - μ[X]` is strictly
smaller than Chebyshev's ratio `variance X μ / t ^ 2`. -/
theorem measureReal_sub_integral_le_neg_lt_variance_div_sq (hX : MemLp X 2 μ)
    (hvar : 0 < variance X μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | X ω - μ[X] ≤ -t} < variance X μ / t ^ 2 :=
  (measureReal_sub_integral_le_neg_le_variance_div hX ht).trans_lt
    (variance_div_add_sq_lt_variance_div_sq hvar ht)

/-- Fractional-mean lower-tail upper bound (product form): if `X ∈ L²(μ)` on a probability space
has nonnegative expectation `0 ≤ μ[X]` and `θ ≤ 1`, then
`(variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2) * μ.real {ω | X ω ≤ θ * μ[X]} ≤ variance X μ`. -/
theorem variance_add_sq_mul_measureReal_le_mul_integral_le (hX : MemLp X 2 μ) (hm : 0 ≤ μ[X])
    {θ : ℝ} (hθ : θ ≤ 1) :
    (variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2) * μ.real {ω | X ω ≤ θ * μ[X]} ≤ variance X μ := by
  have ht : 0 ≤ (1 - θ) * μ[X] := mul_nonneg (sub_nonneg.mpr hθ) hm
  have hstep := variance_add_sq_mul_measureReal_sub_integral_le_neg_le hX ht
  have hset : {ω | X ω - μ[X] ≤ -((1 - θ) * μ[X])} = {ω | X ω ≤ θ * μ[X]} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rwa [mul_pow, hset] at hstep

/-- Fractional-mean lower-tail upper bound (ratio form): if `X ∈ L²(μ)` on a probability space has
strictly positive expectation `0 < μ[X]` and `θ < 1`, then
`μ.real {ω | X ω ≤ θ * μ[X]} ≤ variance X μ / (variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2)`. -/
theorem measureReal_le_mul_integral_le_variance_div (hX : MemLp X 2 μ) (hm : 0 < μ[X]) {θ : ℝ}
    (hθ : θ < 1) :
    μ.real {ω | X ω ≤ θ * μ[X]} ≤ variance X μ / (variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2) := by
  have hden : 0 < variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg X μ)
      (mul_pos (sq_pos_of_pos (sub_pos.mpr hθ)) (sq_pos_of_pos hm))
  rw [le_div_iff₀' hden]
  exact variance_add_sq_mul_measureReal_le_mul_integral_le hX hm.le hθ.le

/-- **Cantelli–Paley–Zygmund upper-tail lower bound**: for any `X ∈ L²(μ)` on a probability space
with `0 < μ[X]` and any `θ < 1` (requiring no nonnegativity assumption on `X`),
`(1 - θ) ^ 2 * μ[X] ^ 2 / (variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2) ≤
  μ.real {ω | θ * μ[X] < X ω}`. -/
theorem cantelli_paley_zygmund_gt (hX : MemLp X 2 μ) (hm : 0 < μ[X]) {θ : ℝ} (hθ : θ < 1) :
    (1 - θ) ^ 2 * μ[X] ^ 2 / (variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2) ≤
      μ.real {ω | θ * μ[X] < X ω} := by
  let Y : Ω → ℝ := hX.aemeasurable.mk X
  have hYm : Measurable Y := hX.aemeasurable.measurable_mk
  have hXY : X =ᵐ[μ] Y := hX.aemeasurable.ae_eq_mk
  have hmY : μ[X] = μ[Y] := integral_congr_ae hXY
  set S : Set Ω := {ω | Y ω ≤ θ * μ[Y]}
  have hSm : MeasurableSet S := measurableSet_le hYm measurable_const
  have hS_eq : μ.real {ω | X ω ≤ θ * μ[X]} = μ.real S := by
    have hset : ({ω | X ω ≤ θ * μ[X]} : Set Ω) =ᵐ[μ] S := by
      filter_upwards [hXY] with ω hω
      simp only [Set.mem_ofPred_eq, S, hω, hmY]
    rw [measureReal_def, measure_congr hset, ← measureReal_def]
  have hSc_eq : μ.real {ω | θ * μ[X] < X ω} = μ.real Sᶜ := by
    have hset : ({ω | θ * μ[X] < X ω} : Set Ω) =ᵐ[μ] Sᶜ := by
      filter_upwards [hXY] with ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, S, not_le, hω, hmY]
    rw [measureReal_def, measure_congr hset, ← measureReal_def]
  have hcompl : μ.real {ω | θ * μ[X] < X ω} = 1 - μ.real {ω | X ω ≤ θ * μ[X]} := by
    rw [hSc_eq, hS_eq, probReal_compl_eq_one_sub hSm]
  have hlow := measureReal_le_mul_integral_le_variance_div hX hm hθ
  have hden : 0 < variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg X μ)
      (mul_pos (sq_pos_of_pos (sub_pos.mpr hθ)) (sq_pos_of_pos hm))
  have h1sub : 1 - variance X μ / (variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2) =
      (1 - θ) ^ 2 * μ[X] ^ 2 / (variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2) := by
    field_simp [hden.ne']
    ring
  linarith

/-- Weak-threshold Cantelli–Paley–Zygmund lower bound: for any `X ∈ L²(μ)` on a probability space
with `0 < μ[X]` and any `θ < 1`,
`(1 - θ) ^ 2 * μ[X] ^ 2 / (variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2) ≤
  μ.real {ω | θ * μ[X] ≤ X ω}`. -/
theorem cantelli_paley_zygmund_ge (hX : MemLp X 2 μ) (hm : 0 < μ[X]) {θ : ℝ} (hθ : θ < 1) :
    (1 - θ) ^ 2 * μ[X] ^ 2 / (variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2) ≤
      μ.real {ω | θ * μ[X] ≤ X ω} :=
  (cantelli_paley_zygmund_gt hX hm hθ).trans
    (measureReal_mono fun _ (hω : θ * μ[X] < X _) ↦ le_of_lt hω)

/-- For `X ∈ L²(μ)` on a probability space with `0 < μ[X]` and `0 ≤ θ < 1`, the
Cantelli–Paley–Zygmund lower-bound ratio dominates the classical second-moment Paley–Zygmund ratio
`(1 - θ) ^ 2 * μ[X] ^ 2 / ∫ ω, X ω ^ 2 ∂μ`. -/
theorem paley_zygmund_ratio_le_cantelli_ratio (hX : MemLp X 2 μ) (hm : 0 < μ[X]) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (1 - θ) ^ 2 * μ[X] ^ 2 / (∫ ω, X ω ^ 2 ∂μ) ≤
      (1 - θ) ^ 2 * μ[X] ^ 2 / (variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2) := by
  have hvar_eq : variance X μ + μ[X] ^ 2 = ∫ ω, X ω ^ 2 ∂μ := by
    have hsub := variance_eq_sub hX
    change variance X μ = (∫ ω, X ω ^ 2 ∂μ) - μ[X] ^ 2 at hsub
    linarith
  have hden : 0 < variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg X μ)
      (mul_pos (sq_pos_of_pos (sub_pos.mpr hθ1)) (sq_pos_of_pos hm))
  have htheta_sq : (1 - θ) ^ 2 ≤ 1 := by
    nlinarith
  have hden_le : variance X μ + (1 - θ) ^ 2 * μ[X] ^ 2 ≤ ∫ ω, X ω ^ 2 ∂μ := by
    rw [← hvar_eq]
    nlinarith [sq_nonneg μ[X]]
  exact div_le_div_of_nonneg_left (by positivity) hden hden_le

end ProbabilitySpace

end CantelliInequality

/-! ### Two-point extremality and non-vacuity of Cantelli's inequality -/

section CantelliExtremality

/-- Extremal Bernoulli weight `max v 0 / (max v 0 + t ^ 2) ∈ [0, 1]` attaining Cantelli's
upper-tail bound for variance `v` and threshold `t`. -/
noncomputable def cantelliExtremalWeight (v t : ℝ) : unitInterval :=
  ⟨max v 0 / (max v 0 + t ^ 2),
    ⟨div_nonneg (le_max_right v 0) (add_nonneg (le_max_right v 0) (sq_nonneg t)),
      div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg t))
        (add_nonneg (le_max_right v 0) (sq_nonneg t))⟩⟩

/-- Definitional unfolding of `cantelliExtremalWeight` as a `unitInterval` element. -/
theorem cantelliExtremalWeight_def (v t : ℝ) :
    cantelliExtremalWeight v t =
      ⟨max v 0 / (max v 0 + t ^ 2),
        ⟨div_nonneg (le_max_right v 0) (add_nonneg (le_max_right v 0) (sq_nonneg t)),
          div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg t))
            (add_nonneg (le_max_right v 0) (sq_nonneg t))⟩⟩ := by
  rfl

/-- Real coercion of `cantelliExtremalWeight v t` in terms of `max v 0`. -/
theorem coe_cantelliExtremalWeight_eq_max (v t : ℝ) :
    (cantelliExtremalWeight v t : ℝ) = max v 0 / (max v 0 + t ^ 2) := by
  rfl

/-- For `0 ≤ v`, `cantelliExtremalWeight v t` coerces to `v / (v + t ^ 2)`. -/
@[simp, grind =]
theorem coe_cantelliExtremalWeight {v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    (cantelliExtremalWeight v t : ℝ) = v / (v + t ^ 2) := by
  rw [coe_cantelliExtremalWeight_eq_max, max_eq_left hv]

/-- At zero variance `v = 0`, the Cantelli extremal weight `cantelliExtremalWeight 0 t` vanishes. -/
@[simp, grind =]
theorem cantelliExtremalWeight_zero_left (t : ℝ) : cantelliExtremalWeight 0 t = 0 := by
  ext
  simp

/-- Complementary weight `1 - cantelliExtremalWeight v t = t ^ 2 / (v + t ^ 2)` whenever `0 ≤ v`
and `0 < v ∨ 0 < t` (so `v + t ^ 2 > 0`). -/
theorem one_sub_coe_cantelliExtremalWeight_of_pos_or_pos {v t : ℝ} (hv : 0 ≤ v)
    (hvt : 0 < v ∨ 0 < t) :
    1 - (cantelliExtremalWeight v t : ℝ) = t ^ 2 / (v + t ^ 2) := by
  have hden : 0 < v + t ^ 2 := by
    rcases hvt with hv_pos | ht_pos
    · exact add_pos_of_pos_of_nonneg hv_pos (sq_nonneg t)
    · exact add_pos_of_nonneg_of_pos hv (sq_pos_of_pos ht_pos)
  rw [coe_cantelliExtremalWeight hv t]
  field_simp [hden.ne']
  ring

/-- Complementary weight `1 - cantelliExtremalWeight v t = t ^ 2 / (v + t ^ 2)` for `0 ≤ v` and
`0 < t`. -/
theorem one_sub_coe_cantelliExtremalWeight {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    1 - (cantelliExtremalWeight v t : ℝ) = t ^ 2 / (v + t ^ 2) :=
  one_sub_coe_cantelliExtremalWeight_of_pos_or_pos hv (Or.inr ht)

/-- For `0 < v` and `0 < t`, `cantelliExtremalWeight v t` is strictly positive. -/
theorem cantelliExtremalWeight_pos {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    0 < (cantelliExtremalWeight v t : ℝ) := by
  rw [coe_cantelliExtremalWeight hv.le t]
  exact div_pos hv (add_pos hv (sq_pos_of_pos ht))

/-- For `0 ≤ v` and `0 < t`, `cantelliExtremalWeight v t` is strictly less than `1`. -/
theorem cantelliExtremalWeight_lt_one {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    (cantelliExtremalWeight v t : ℝ) < 1 := by
  rw [coe_cantelliExtremalWeight hv t, div_lt_one (add_pos_of_nonneg_of_pos hv (sq_pos_of_pos ht))]
  linarith [sq_pos_of_pos ht]

/-- Two-point probability measure on `ℝ` placing mass `cantelliExtremalWeight v t` at `t` and
complementary mass at `-v / t`, attaining Cantelli's one-sided concentration bound for `0 < v` and
`0 < t`. -/
noncomputable def cantelliExtremalMeasure (v t : ℝ) : Measure ℝ :=
  bernoulliMeasure t (-v / t) (cantelliExtremalWeight v t)

/-- Definitional unfolding of `cantelliExtremalMeasure` in terms of `bernoulliMeasure`. -/
theorem cantelliExtremalMeasure_def (v t : ℝ) :
    cantelliExtremalMeasure v t = bernoulliMeasure t (-v / t) (cantelliExtremalWeight v t) := by
  rfl

/-- `cantelliExtremalMeasure v t` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCantelliExtremalMeasure (v t : ℝ) :
    IsProbabilityMeasure (cantelliExtremalMeasure v t) := by
  rw [cantelliExtremalMeasure_def]
  infer_instance

/-- Every function into a normed group is integrable with respect to the finitely supported measure
`cantelliExtremalMeasure v t`. -/
theorem integrable_cantelliExtremalMeasure {E : Type*} [NormedAddCommGroup E] (v t : ℝ)
    (f : ℝ → E) :
    Integrable f (cantelliExtremalMeasure v t) := by
  rw [cantelliExtremalMeasure_def]
  exact integrable_bernoulliMeasure t (-v / t) (cantelliExtremalWeight v t) f

/-- Explicit two-point integration formula under `cantelliExtremalMeasure v t`. -/
theorem integral_cantelliExtremalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v t : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂cantelliExtremalMeasure v t =
      (cantelliExtremalWeight v t : ℝ) • f t +
        (1 - (cantelliExtremalWeight v t : ℝ)) • f (-v / t) := by
  rw [cantelliExtremalMeasure_def]
  exact integral_bernoulliMeasure t (-v / t) (cantelliExtremalWeight v t) f

/-- The coordinate identity on `ℝ` belongs to `L²(cantelliExtremalMeasure v t)`. -/
theorem memLp_id_cantelliExtremalMeasure (v t : ℝ) :
    MemLp id 2 (cantelliExtremalMeasure v t) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
    (integrable_cantelliExtremalMeasure v t fun x ↦ x ^ 2)

/-- For `0 ≤ v` and `0 < t`, the coordinate identity on `ℝ` has expectation `0` under
`cantelliExtremalMeasure v t`. -/
@[simp, grind =]
theorem integral_id_cantelliExtremalMeasure {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    ∫ x, x ∂cantelliExtremalMeasure v t = 0 := by
  have hden : 0 < v + t ^ 2 := add_pos_of_nonneg_of_pos hv (sq_pos_of_pos ht)
  rw [integral_cantelliExtremalMeasure, one_sub_coe_cantelliExtremalWeight hv ht,
    coe_cantelliExtremalWeight hv t]
  simp only [smul_eq_mul]
  field_simp [ht.ne', hden.ne']
  ring

/-- For `0 ≤ v` and `0 < t`, the coordinate identity on `ℝ` has variance `v` under
`cantelliExtremalMeasure v t`. -/
@[simp, grind =]
theorem variance_id_cantelliExtremalMeasure {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    variance id (cantelliExtremalMeasure v t) = v := by
  have hden : 0 < v + t ^ 2 := add_pos_of_nonneg_of_pos hv (sq_pos_of_pos ht)
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, integral_id_cantelliExtremalMeasure hv ht, sub_zero]
  rw [integral_cantelliExtremalMeasure, one_sub_coe_cantelliExtremalWeight hv ht,
    coe_cantelliExtremalWeight hv t]
  simp only [smul_eq_mul]
  field_simp [ht.ne', hden.ne']
  ring

/-- For `0 ≤ v` and `0 < t`, the upper-tail probability `{x : ℝ | t ≤ x}` under
`cantelliExtremalMeasure v t` equals `v / (v + t ^ 2)`. -/
@[simp, grind =]
theorem cantelliExtremalMeasure_real_Ici {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    (cantelliExtremalMeasure v t).real {x : ℝ | t ≤ x} = v / (v + t ^ 2) := by
  have hneg : -v / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) ht.le
  have hnotMem : -v / t ∉ ({x : ℝ | t ≤ x} : Set ℝ) := by
    simp only [Set.mem_ofPred_eq, not_le]
    linarith
  have hmeas : MeasurableSet ({x : ℝ | t ≤ x} : Set ℝ) :=
    measurableSet_le measurable_const measurable_id
  have ht_mem : t ∈ ({x : ℝ | t ≤ x} : Set ℝ) := by
    simp only [Set.mem_ofPred_eq, le_refl]
  rw [cantelliExtremalMeasure_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem (cantelliExtremalWeight v t) hmeas ht_mem hnotMem,
    coe_cantelliExtremalWeight hv t]

/-- Under `μ := cantelliExtremalMeasure v t` (`0 ≤ v`, `0 < t`), the coordinate random variable
`id : ℝ → ℝ` attains Cantelli's upper-tail bound with equality. -/
theorem cantelliExtremalMeasure_real_sub_integral_ge_eq {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    (cantelliExtremalMeasure v t).real {x : ℝ | t ≤ id x - (cantelliExtremalMeasure v t)[id]} =
      variance id (cantelliExtremalMeasure v t) /
        (variance id (cantelliExtremalMeasure v t) + t ^ 2) := by
  simp only [id_eq, integral_id_cantelliExtremalMeasure hv ht, sub_zero,
    variance_id_cantelliExtremalMeasure hv ht, cantelliExtremalMeasure_real_Ici hv ht]

/-- **Sharpness and non-vacuity of Cantelli's inequality**: for every variance `v > 0` and every
threshold `t > 0`, there exist a Borel probability measure `μ` on the nontrivial carrier `ℝ` and a
random variable `X : ℝ → ℝ` in `L²(μ)` with `μ[X] = 0` and `variance X μ = v` attaining
`μ.real {x | t ≤ X x - μ[X]} = v / (v + t ^ 2)`. -/
theorem exists_nontrivial_cantelli_sharp {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    ∃ (μ : Measure ℝ) (X : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ Nontrivial ℝ ∧ MemLp X 2 μ ∧ μ[X] = 0 ∧ variance X μ = v ∧
        0 < μ.real {x | t ≤ X x - μ[X]} ∧
        μ.real {x | t ≤ X x - μ[X]} = v / (v + t ^ 2) := by
  refine ⟨cantelliExtremalMeasure v t, id, inferInstance, inferInstance,
    memLp_id_cantelliExtremalMeasure v t, integral_id_cantelliExtremalMeasure hv.le ht,
    variance_id_cantelliExtremalMeasure hv.le ht, ?_, ?_⟩
  · have heq := cantelliExtremalMeasure_real_sub_integral_ge_eq hv.le ht
    rw [variance_id_cantelliExtremalMeasure hv.le ht] at heq
    rw [heq]
    exact div_pos hv (add_pos hv (sq_pos_of_pos ht))
  · have heq := cantelliExtremalMeasure_real_sub_integral_ge_eq hv.le ht
    rwa [variance_id_cantelliExtremalMeasure hv.le ht] at heq

end CantelliExtremality

end ProbabilityTheory
