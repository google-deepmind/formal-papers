module

public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Fourth-Moment Deviation Bounds and Normalized Anti-Concentration

This module develops fourth-moment one-sided deviation bounds, Zelen's zero-threshold fourth-moment
lower tail bound, Kwan–Wigderson normalized fourth-moment anti-concentration inequalities, discrete
finite-sum specializations, and concrete sharpness and non-vacuity witnesses:

- `MemLp` integrability guards: on a finite (or probability) measure space, `MemLp Y p μ` implies
  `Integrable (fun ω ↦ Y ω ^ k) μ` for every `k ≤ p`, guarding Mathlib's totalized Bochner
  integrals against non-integrable zero defaults when `p = 4` (`k = 1, 2, 3, 4`).
- He–Zhang–Zhang fourth-moment deviation bound (`ProbabilityTheory.hzz_poly_bound`,
  `ProbabilityTheory.measureReal_ge_zero_le_of_memLp_four`): for `Y ∈ L^4(μ)` and `0 < y`,
  `μ.real {ω | 0 ≤ Y ω} ≤ 1 - (4 / 9) * (2 √3 - 3) * (-2 E[Y]/y + 3 E[Y^2]/y^2 - E[Y^4]/y^4)`.
- Zelen zero-threshold fourth-moment lower bound
  (`ProbabilityTheory.sq_integral_sq_le_integral_pow_four`,
  `ProbabilityTheory.one_le_integral_pow_four_of_integral_sq_eq_one`,
  `ProbabilityTheory.measureReal_lt_zero_ge_of_moments`): for `Y ∈ L^4(μ)` with `E[Y] = 0`,
  `E[Y^2] = 1`, and `E[Y^3] = 0`, one has `1 ≤ E[Y^4]` and `1 / (2 E[Y^4]) ≤ μ.real {ω | Y ω < 0}`.
- Normalized fourth-moment anti-concentration (`ProbabilityTheory.fourthMomentBeta_pos`,
  `ProbabilityTheory.pos_measureReal_gt_zero_ge_of_fourth_moment_le_two`,
  `ProbabilityTheory.quarter_le_measureReal_gt_zero_of_third_moment_eq_zero`) and discrete
  finite-sum specializations on `Fin n → ℝ`
  (`ProbabilityTheory.card_gt_zero_ge_of_fourth_moment_le_two_fin`,
  `ProbabilityTheory.quarter_mul_le_card_gt_zero_of_third_moment_eq_zero_fin`).
- Concrete sharpness and non-vacuity witnesses
  (`ProbabilityTheory.exists_bool_rademacher_fourthMoment_witness`,
  `ProbabilityTheory.exists_threePoint_fourthMoment_two_attainment`).

## Main declarations

- `ProbabilityTheory.integrable_pow_of_memLp_of_le`,
  `ProbabilityTheory.integrable_of_memLp_four`,
  `ProbabilityTheory.integrable_sq_of_memLp_four`,
  `ProbabilityTheory.integrable_pow_three_of_memLp_four`,
  `ProbabilityTheory.integrable_pow_four_of_memLp_four`: `MemLp` power integrability guards.
- `ProbabilityTheory.hzz_poly_bound`,
  `ProbabilityTheory.measureReal_ge_zero_le_of_memLp_four`: He–Zhang–Zhang fourth-moment deviation
  inequality.
- `ProbabilityTheory.sq_integral_sq_le_integral_pow_four`,
  `ProbabilityTheory.one_le_integral_pow_four_of_integral_sq_eq_one`,
  `ProbabilityTheory.measureReal_lt_zero_ge_of_moments`: Zelen's zero-threshold fourth-moment
  lower bound.
- `ProbabilityTheory.fourthMomentBeta_pos`,
  `ProbabilityTheory.pos_measureReal_gt_zero_ge_of_fourth_moment_le_two`,
  `ProbabilityTheory.quarter_le_measureReal_gt_zero_of_third_moment_eq_zero`,
  `ProbabilityTheory.card_gt_zero_ge_of_fourth_moment_le_two_fin`,
  `ProbabilityTheory.quarter_mul_le_card_gt_zero_of_third_moment_eq_zero_fin`: normalized
  fourth-moment anti-concentration bounds and discrete finite-sum specializations.
- `ProbabilityTheory.exists_bool_rademacher_fourthMoment_witness`,
  `ProbabilityTheory.exists_threePoint_fourthMoment_two_attainment`: uniform `Bool` Rademacher and
  symmetric three-point `Fin 3` sharpness witnesses.

## References

* Matthew Kwan, Yuval Wigderson, *The inertia bound is far from tight*, arXiv:2312.04925 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### `MemLp` power integrability helpers -/

section MemLpIntegrability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- On a finite measure space, membership in `L^p(μ)` for a natural exponent `p` implies
integrability of every monomial `ω ↦ Y ω ^ k` with `k ≤ p`. -/
theorem integrable_pow_of_memLp_of_le [IsFiniteMeasure μ] {Y : Ω → ℝ} {p k : ℕ}
    (hk : k ≤ p) (hY : MemLp Y p μ) : Integrable (fun ω ↦ Y ω ^ k) μ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hYk : MemLp Y k μ := hY.mono_exponent (by exact_mod_cast hk)
    have hnorm : Integrable (fun ω ↦ ‖Y ω‖ ^ k) μ := hYk.integrable_norm_pow hk_pos.ne'
    have hmeas : AEStronglyMeasurable (fun ω ↦ Y ω ^ k) μ :=
      (continuous_pow k).comp_aestronglyMeasurable hY.aestronglyMeasurable
    exact hnorm.mono' hmeas (Eventually.of_forall fun ω ↦ by simp [norm_pow])

/-- On a probability space, `Y ∈ L^4(μ)` implies `Y` is integrable. -/
theorem integrable_of_memLp_four [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 4 μ) :
    Integrable Y μ := by
  simpa using integrable_pow_of_memLp_of_le (k := 1) (p := 4) (by decide) hY

/-- On a probability space, `Y ∈ L^4(μ)` implies `ω ↦ Y ω ^ 2` is integrable. -/
theorem integrable_sq_of_memLp_four [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 4 μ) :
    Integrable (fun ω ↦ Y ω ^ 2) μ :=
  integrable_pow_of_memLp_of_le (k := 2) (p := 4) (by decide) hY

/-- On a probability space, `Y ∈ L^4(μ)` implies `ω ↦ Y ω ^ 3` is integrable. -/
theorem integrable_pow_three_of_memLp_four [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : MemLp Y 4 μ) : Integrable (fun ω ↦ Y ω ^ 3) μ :=
  integrable_pow_of_memLp_of_le (k := 3) (p := 4) (by decide) hY

/-- On a probability space, `Y ∈ L^4(μ)` implies `ω ↦ Y ω ^ 4` is integrable. -/
theorem integrable_pow_four_of_memLp_four [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : MemLp Y 4 μ) : Integrable (fun ω ↦ Y ω ^ 4) μ :=
  integrable_pow_of_memLp_of_le (k := 4) (p := 4) le_rfl hY

end MemLpIntegrability

/-! ### He–Zhang–Zhang (2010) fourth-moment deviation bound -/

section HeZhangZhang

private lemma hzz_const_pos : 0 < (4 / 9 : ℝ) * (2 * Real.sqrt 3 - 3) := by
  have hsq : (3 : ℝ) < 2 * Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  linarith

/-- Pointwise polynomial domination for the He–Zhang–Zhang fourth-moment deviation inequality:
for every `t : ℝ`,
`(4 / 9) * (2 * √3 - 3) * (-2 * t + 3 * t ^ 2 - t ^ 4) ≤ Set.indicator {s : ℝ | s < 0} 1 t`. -/
theorem hzz_poly_bound (t : ℝ) :
    (4 / 9 : ℝ) * (2 * Real.sqrt 3 - 3) * (-2 * t + 3 * t ^ 2 - t ^ 4) ≤
      Set.indicator {s : ℝ | s < 0} 1 t := by
  set c : ℝ := (4 / 9 : ℝ) * (2 * Real.sqrt 3 - 3)
  have hc_pos : 0 < c := hzz_const_pos
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, hs2]
  have hs4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]
    norm_num
  by_cases ht : t < 0
  · rw [Set.indicator_of_mem (show t ∈ {s : ℝ | s < 0} from ht), Pi.one_apply]
    set t₀ : ℝ := -(1 + Real.sqrt 3) / 2
    have h1_lt_s : 1 < Real.sqrt 3 := by
      nlinarith [Real.sqrt_nonneg 3, hs2]
    have h_diff :
        (9 + 6 * Real.sqrt 3) / 4 - (-2 * t + 3 * t ^ 2 - t ^ 4) =
          (t - t₀) ^ 2 * ((t + t₀) ^ 2 + (Real.sqrt 3 - 1)) := by
      dsimp [t₀]
      ring_nf
      simp only [hs2, hs3, hs4]
      ring
    have h_fact_nn : 0 ≤ (t - t₀) ^ 2 * ((t + t₀) ^ 2 + (Real.sqrt 3 - 1)) := by
      positivity
    have h_le_inv : -2 * t + 3 * t ^ 2 - t ^ 4 ≤ (9 + 6 * Real.sqrt 3) / 4 := by
      linarith
    have hc_inv : c * ((9 + 6 * Real.sqrt 3) / 4) = 1 := by
      dsimp [c]
      ring_nf
      rw [hs2]
      norm_num
    calc
      c * (-2 * t + 3 * t ^ 2 - t ^ 4)
          ≤ c * ((9 + 6 * Real.sqrt 3) / 4) := mul_le_mul_of_nonneg_left h_le_inv hc_pos.le
      _ = 1 := hc_inv
  · rw [Set.indicator_of_notMem (show t ∉ {s : ℝ | s < 0} from ht)]
    have ht_nn : 0 ≤ t := not_lt.mp ht
    have h_poly : -2 * t + 3 * t ^ 2 - t ^ 4 = -(t * (t - 1) ^ 2 * (t + 2)) := by ring
    have h_nonpos : -2 * t + 3 * t ^ 2 - t ^ 4 ≤ 0 := by
      rw [h_poly]
      have h_prod : 0 ≤ t * (t - 1) ^ 2 * (t + 2) := by positivity
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le h_nonpos

/-- **He–Zhang–Zhang (2010, Theorem 2.1) fourth-moment deviation bound**: for any random variable
`Y ∈ L^4(μ)` on a probability space and any scale `0 < y`,
`μ.real {ω | 0 ≤ Y ω} ≤ 1 - (4 / 9) * (2 √3 - 3) * (-2 E[Y]/y + 3 E[Y^2]/y^2 - E[Y^4]/y^4)`. -/
theorem measureReal_ge_zero_le_of_memLp_four {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    {y : ℝ} (hy : 0 < y) :
    μ.real {ω | 0 ≤ Y ω} ≤
      1 - (4 / 9 : ℝ) * (2 * Real.sqrt 3 - 3) *
        (-2 * (∫ ω, Y ω ∂μ) / y + 3 * (∫ ω, Y ω ^ 2 ∂μ) / y ^ 2 -
          (∫ ω, Y ω ^ 4 ∂μ) / y ^ 4) := by
  set c : ℝ := (4 / 9 : ℝ) * (2 * Real.sqrt 3 - 3)
  have hY1 : Integrable Y μ := integrable_of_memLp_four hY
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := integrable_sq_of_memLp_four hY
  have hY4 : Integrable (fun ω ↦ Y ω ^ 4) μ := integrable_pow_four_of_memLp_four hY
  let f : Ω → ℝ := fun ω ↦ c * (-2 * (Y ω / y) + 3 * (Y ω / y) ^ 2 - (Y ω / y) ^ 4)
  have hf_eq : f = fun ω ↦
      ((-2 * c / y) * Y ω + (3 * c / y ^ 2) * Y ω ^ 2) + (-(c / y ^ 4)) * Y ω ^ 4 := by
    ext ω
    dsimp [f]
    ring
  have hf12 : Integrable (fun ω ↦ (-2 * c / y) * Y ω + (3 * c / y ^ 2) * Y ω ^ 2) μ :=
    (hY1.const_mul (-2 * c / y)).add (hY2.const_mul (3 * c / y ^ 2))
  have hf_int : Integrable f μ := by
    rw [hf_eq]
    exact hf12.add (hY4.const_mul (-(c / y ^ 4)))
  have hnull : NullMeasurableSet {ω | Y ω < 0} μ :=
    hY.aemeasurable.nullMeasurable measurableSet_Iio
  have hind_int : Integrable ({ω | Y ω < 0}.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator₀ hnull
  have h_pt : ∀ ω, f ω ≤ {ω | Y ω < 0}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    have hbound := hzz_poly_bound (Y ω / y)
    have hset : (Y ω / y ∈ {s : ℝ | s < 0}) ↔ (ω ∈ {ω | Y ω < 0}) := by
      change Y ω / y < 0 ↔ Y ω < 0
      rw [div_lt_iff₀ hy, zero_mul]
    by_cases hmem : ω ∈ {ω | Y ω < 0}
    · have hmem' : Y ω / y ∈ {s : ℝ | s < 0} := hset.mpr hmem
      simpa [f, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem'] using hbound
    · have hmem' : Y ω / y ∉ {s : ℝ | s < 0} := fun h ↦ hmem (hset.mp h)
      simpa [f, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem'] using hbound
  have h_int_le : ∫ ω, f ω ∂μ ≤ ∫ ω, {ω | Y ω < 0}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
    integral_mono hf_int hind_int h_pt
  have hlhs : ∫ ω, f ω ∂μ = c * (-2 * (∫ ω, Y ω ∂μ) / y +
      3 * (∫ ω, Y ω ^ 2 ∂μ) / y ^ 2 - (∫ ω, Y ω ^ 4 ∂μ) / y ^ 4) := by
    rw [hf_eq, integral_add hf12 (hY4.const_mul (-(c / y ^ 4))),
      integral_add (hY1.const_mul (-2 * c / y)) (hY2.const_mul (3 * c / y ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hrhs : ∫ ω, {ω | Y ω < 0}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real {ω | Y ω < 0} := by
    rw [integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
  have hcompl : {ω | 0 ≤ Y ω} = {ω | Y ω < 0}ᶜ := by
    ext ω
    simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull]
  linarith

end HeZhangZhang

/-! ### Zelen (1954) zero-threshold fourth-moment lower bound -/

section Zelen

/-- On a probability space, `(∫ ω, Y ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, Y ω ^ 4 ∂μ` for every `Y ∈ L^4(μ)`. -/
theorem sq_integral_sq_le_integral_pow_four {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 4 μ) :
    (∫ ω, Y ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, Y ω ^ 4 ∂μ := by
  set a : ℝ := ∫ ω, Y ω ^ 2 ∂μ
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := integrable_sq_of_memLp_four hY
  have hY4 : Integrable (fun ω ↦ Y ω ^ 4) μ := integrable_pow_four_of_memLp_four hY
  have h_nn : 0 ≤ ∫ ω, (Y ω ^ 2 - a) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have h12 : Integrable (fun ω ↦ Y ω ^ 4 + -(2 * a) * Y ω ^ 2) μ :=
    hY4.add (hY2.const_mul _)
  have h_eq : (fun ω ↦ (Y ω ^ 2 - a) ^ 2) =
      fun ω ↦ (Y ω ^ 4 + (-(2 * a)) * Y ω ^ 2) + a ^ 2 := by
    ext ω
    ring
  rw [h_eq, integral_add h12 (integrable_const _),
    integral_add hY4 (hY2.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h_nn
  change 0 ≤ ∫ ω, Y ω ^ 4 ∂μ + -(2 * a) * a + a ^ 2 at h_nn
  linarith

/-- On a probability space, a unit-second-moment variable `Y ∈ L^4(μ)` satisfies
`1 ≤ ∫ ω, Y ω ^ 4 ∂μ`. -/
theorem one_le_integral_pow_four_of_integral_sq_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    (h2 : ∫ ω, Y ω ^ 2 ∂μ = 1) : 1 ≤ ∫ ω, Y ω ^ 4 ∂μ := by
  have h := sq_integral_sq_le_integral_pow_four hY
  rwa [h2, one_pow] at h

/-- **Zelen (1954) zero-threshold fourth-moment lower bound**: for any random variable `Y ∈ L^4(μ)`
on a probability space with `E[Y] = 0`, `E[Y^2] = 1`, and `E[Y^3] = 0`, one has
`1 / (2 * ∫ ω, Y ω ^ 4 ∂μ) ≤ μ.real {ω | Y ω < 0}`. -/
theorem measureReal_lt_zero_ge_of_moments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    (h1 : ∫ ω, Y ω ∂μ = 0) (h2 : ∫ ω, Y ω ^ 2 ∂μ = 1) (h3 : ∫ ω, Y ω ^ 3 ∂μ = 0) :
    1 / (2 * ∫ ω, Y ω ^ 4 ∂μ) ≤ μ.real {ω | Y ω < 0} := by
  have hm4_ge : 1 ≤ ∫ ω, Y ω ^ 4 ∂μ := one_le_integral_pow_four_of_integral_sq_eq_one hY h2
  set s : ℝ := Real.sqrt (∫ ω, Y ω ^ 4 ∂μ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = ∫ ω, Y ω ^ 4 ∂μ := Real.sq_sqrt (by linarith)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let P : ℝ → ℝ := fun t ↦ -(1 / (2 * s ^ 4)) * t * (t + 3 * s / 2) * (t - s) ^ 2
  have hP_nonpos : ∀ {t : ℝ}, 0 ≤ t → P t ≤ 0 := by
    intro t ht
    dsimp [P]
    have h_prod : 0 ≤ 1 / (2 * s ^ 4) * t * (t + 3 * s / 2) * (t - s) ^ 2 := by positivity
    linarith
  have hP_le_one : ∀ t : ℝ, P t ≤ 1 := by
    intro t
    have h_id : 1 - P t = (1 / (2 * s ^ 4)) * (t + s) ^ 2 *
        ((t - 5 * s / 4) ^ 2 + 7 * s ^ 2 / 16) := by
      dsimp [P]
      field_simp [hs_ne]
      ring
    have h_nn : 0 ≤ (1 / (2 * s ^ 4)) * (t + s) ^ 2 *
        ((t - 5 * s / 4) ^ 2 + 7 * s ^ 2 / 16) := by positivity
    linarith
  have hY1 : Integrable Y μ := integrable_of_memLp_four hY
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := integrable_sq_of_memLp_four hY
  have hY3 : Integrable (fun ω ↦ Y ω ^ 3) μ := integrable_pow_three_of_memLp_four hY
  have hY4 : Integrable (fun ω ↦ Y ω ^ 4) μ := integrable_pow_four_of_memLp_four hY
  have h12 : Integrable (fun ω ↦ -(3 / (4 * s)) * Y ω + (1 / s ^ 2) * Y ω ^ 2) μ :=
    (hY1.const_mul _).add (hY2.const_mul _)
  have h123 : Integrable (fun ω ↦
      (-(3 / (4 * s)) * Y ω + (1 / s ^ 2) * Y ω ^ 2) + (1 / (4 * s ^ 3)) * Y ω ^ 3) μ :=
    h12.add (hY3.const_mul _)
  have hP_expand : (fun ω ↦ P (Y ω)) = fun ω ↦
      ((-(3 / (4 * s)) * Y ω + (1 / s ^ 2) * Y ω ^ 2) +
        (1 / (4 * s ^ 3)) * Y ω ^ 3) + (-(1 / (2 * s ^ 4))) * Y ω ^ 4 := by
    ext ω
    dsimp [P]
    field_simp [hs_ne]
    ring
  have hP_int : Integrable (fun ω ↦ P (Y ω)) μ := by
    rw [hP_expand]
    exact h123.add (hY4.const_mul _)
  have hnull : NullMeasurableSet {ω | Y ω < 0} μ :=
    hY.aemeasurable.nullMeasurable measurableSet_Iio
  have hind_int : Integrable ({ω | Y ω < 0}.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator₀ hnull
  have h_pt : ∀ ω, P (Y ω) ≤ {ω | Y ω < 0}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases hmem : Y ω < 0
    · simpa [Set.indicator_of_mem (show ω ∈ {ω | Y ω < 0} from hmem)] using hP_le_one (Y ω)
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | Y ω < 0} from hmem)]
      exact hP_nonpos (not_lt.mp hmem)
  have h_int_le :
      ∫ ω, P (Y ω) ∂μ ≤ ∫ ω, {ω | Y ω < 0}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
    integral_mono hP_int hind_int h_pt
  have hlhs : ∫ ω, P (Y ω) ∂μ = 1 / (2 * ∫ ω, Y ω ^ 4 ∂μ) := by
    rw [hP_expand, integral_add h123 (hY4.const_mul _), integral_add h12 (hY3.const_mul _),
      integral_add (hY1.const_mul _) (hY2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      h1, h2, h3, ← hs_sq]
    field_simp [hs_ne]
    ring
  have hrhs : ∫ ω, {ω | Y ω < 0}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real {ω | Y ω < 0} := by
    rw [integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
  linarith

end Zelen

/-! ### Normalized fourth-moment anti-concentration (Kwan–Wigderson Lemma 2.3) -/

section KwanWigderson

/-- The Kwan–Wigderson normalized fourth-moment anti-concentration constant `√3 - 3 / 2` is
strictly positive. -/
theorem fourthMomentBeta_pos : 0 < Real.sqrt 3 - 3 / 2 := by
  have h : (3 / 2 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  linarith

/-- **Kwan–Wigderson normalized fourth-moment anti-concentration bound** (general case): for
`X ∈ L^4(μ)` on a probability space with `E[X] = 0`, `E[X^2] = 1`, and `E[X^4] ≤ 2`, one has
`√3 - 3 / 2 ≤ μ.real {ω | 0 < X ω}`. -/
theorem pos_measureReal_gt_zero_ge_of_fourth_moment_le_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ)
    (h1 : ∫ ω, X ω ∂μ = 0) (h2 : ∫ ω, X ω ^ 2 ∂μ = 1) (h4 : ∫ ω, X ω ^ 4 ∂μ ≤ 2) :
    Real.sqrt 3 - 3 / 2 ≤ μ.real {ω | 0 < X ω} := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hy_pos : 0 < 2 / Real.sqrt 3 := div_pos two_pos hs3_pos
  have hdev := measureReal_ge_zero_le_of_memLp_four hX.neg hy_pos
  have hneg1 : ∫ ω, (-X) ω ∂μ = 0 := by
    change ∫ ω, -X ω ∂μ = 0
    rw [integral_neg, h1, neg_zero]
  have hneg2 : ∫ ω, (-X) ω ^ 2 ∂μ = 1 := by
    simpa [neg_sq] using h2
  have hneg4 : ∫ ω, (-X) ω ^ 4 ∂μ = ∫ ω, X ω ^ 4 ∂μ := by
    congr 1
    ext ω
    simp only [Pi.neg_apply]
    ring
  rw [hneg1, hneg2, hneg4] at hdev
  have hnull : NullMeasurableSet {ω | 0 < X ω} μ :=
    hX.aemeasurable.nullMeasurable measurableSet_Ioi
  have hset : {ω | 0 ≤ (-X) ω} = {ω | 0 < X ω}ᶜ := by
    ext ω
    simp [not_lt]
  rw [hset, probReal_compl_eq_one_sub₀ hnull] at hdev
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc_pos : 0 < (4 / 9 : ℝ) * (2 * Real.sqrt 3 - 3) := hzz_const_pos
  have hy2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, hs2]
    norm_num
  have hy4 : (2 / Real.sqrt 3) ^ 4 = 16 / 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hy2]
    norm_num
  have h_inner : (9 / 8 : ℝ) ≤ -2 * 0 / (2 / Real.sqrt 3) +
      3 * 1 / (2 / Real.sqrt 3) ^ 2 - (∫ ω, X ω ^ 4 ∂μ) / (2 / Real.sqrt 3) ^ 4 := by
    rw [hy2, hy4]
    linarith
  have h_mul := mul_le_mul_of_nonneg_left h_inner hc_pos.le
  have h_rhs_eq : (4 / 9 : ℝ) * (2 * Real.sqrt 3 - 3) * (9 / 8 : ℝ) = Real.sqrt 3 - 3 / 2 := by
    ring
  linarith

/-- **Kwan–Wigderson normalized fourth-moment anti-concentration bound** (symmetric third-moment
case): for `X ∈ L^4(μ)` on a probability space with `E[X] = 0`, `E[X^2] = 1`, `E[X^3] = 0`, and
`E[X^4] ≤ 2`, one has `1 / 4 ≤ μ.real {ω | 0 < X ω}`. -/
theorem quarter_le_measureReal_gt_zero_of_third_moment_eq_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 4 μ) (h1 : ∫ ω, X ω ∂μ = 0) (h2 : ∫ ω, X ω ^ 2 ∂μ = 1)
    (h3 : ∫ ω, X ω ^ 3 ∂μ = 0) (h4 : ∫ ω, X ω ^ 4 ∂μ ≤ 2) :
    1 / 4 ≤ μ.real {ω | 0 < X ω} := by
  have hneg1 : ∫ ω, (-X) ω ∂μ = 0 := by
    change ∫ ω, -X ω ∂μ = 0
    rw [integral_neg, h1, neg_zero]
  have hneg2 : ∫ ω, (-X) ω ^ 2 ∂μ = 1 := by
    simpa [neg_sq] using h2
  have hneg3 : ∫ ω, (-X) ω ^ 3 ∂μ = 0 := by
    have hpow : (fun ω ↦ (-X) ω ^ 3) = fun ω ↦ -(X ω ^ 3) := by
      ext ω
      simp only [Pi.neg_apply]
      ring
    rw [hpow, integral_neg, h3, neg_zero]
  have hneg4 : ∫ ω, (-X) ω ^ 4 ∂μ = ∫ ω, X ω ^ 4 ∂μ := by
    congr 1
    ext ω
    simp only [Pi.neg_apply]
    ring
  have hz := measureReal_lt_zero_ge_of_moments hX.neg hneg1 hneg2 hneg3
  have hset : {ω | (-X) ω < 0} = {ω | 0 < X ω} := by
    ext ω
    simp
  rw [hneg4, hset] at hz
  have hm4_ge : 1 ≤ ∫ ω, X ω ^ 4 ∂μ := one_le_integral_pow_four_of_integral_sq_eq_one hX h2
  have hq : (1 / 4 : ℝ) ≤ 1 / (2 * ∫ ω, X ω ^ 4 ∂μ) := by
    rw [one_div_le_one_div (by norm_num) (by linarith)]
    linarith
  exact hq.trans hz

section DiscreteFin

private noncomputable def uniformFinPMF {n : ℕ} (hn : 0 < n) : PMF (Fin n) :=
  PMF.ofFintype (fun _ ↦ (n : ℝ≥0∞)⁻¹) <| by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)]

private lemma integral_uniformFin {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    ∫ i, g i ∂(uniformFinPMF hn).toMeasure = (∑ i, g i) / n := by
  rw [PMF.integral_eq_sum]
  simp only [uniformFinPMF, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma measureReal_uniformFin_gt_zero {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    (uniformFinPMF hn).toMeasure.real {i | 0 < f i} =
      ((Finset.univ.filter fun i ↦ 0 < f i).card : ℝ) / n := by
  let μ := (uniformFinPMF hn).toMeasure
  have hind : μ.real {i | 0 < f i} =
      ∫ i, ({j | 0 < f j}.indicator (fun _ ↦ (1 : ℝ))) i ∂μ := by
    rw [integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_one]
  rw [hind, integral_uniformFin hn]
  have hsum : ∑ x : Fin n, ({j | 0 < f j}.indicator (fun _ ↦ (1 : ℝ))) x =
      ((Finset.univ.filter fun i ↦ 0 < f i).card : ℝ) := by
    simp [Set.indicator_apply, Finset.sum_boole]
  rw [hsum]

/-- Discrete finite-sum specialization of the Kwan–Wigderson fourth-moment anti-concentration bound
on `Fin n → ℝ`: for `0 < n` and `f : Fin n → ℝ` with `∑ i, f i = 0`, `∑ i, f i ^ 2 = n`, and
`(∑ i, f i ^ 4) / n ≤ 2`, at least `(√3 - 3 / 2) * n` coordinates are strictly positive. -/
theorem card_gt_zero_ge_of_fourth_moment_le_two_fin {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ}
    (h1 : ∑ i, f i = 0) (h2 : ∑ i, f i ^ 2 = n) (h4 : (∑ i, f i ^ 4) / n ≤ 2) :
    (Real.sqrt 3 - 3 / 2) * n ≤ ((Finset.univ.filter fun i ↦ 0 < f i).card : ℝ) := by
  let μ := (uniformFinPMF hn).toMeasure
  have hμ1 : ∫ i, f i ∂μ = 0 := by
    rw [integral_uniformFin hn, h1, zero_div]
  have hμ2 : ∫ i, f i ^ 2 ∂μ = 1 := by
    rw [integral_uniformFin hn, h2, div_self (Nat.cast_ne_zero.mpr hn.ne')]
  have hμ4 : ∫ i, f i ^ 4 ∂μ ≤ 2 := by
    rw [integral_uniformFin hn]
    exact h4
  have hkw := pos_measureReal_gt_zero_ge_of_fourth_moment_le_two
    (MemLp.of_discrete (μ := μ)) hμ1 hμ2 hμ4
  rw [measureReal_uniformFin_gt_zero hn] at hkw
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (le_div_iff₀ hn_pos).mp hkw

/-- Discrete finite-sum specialization of Zelen's symmetric fourth-moment anti-concentration bound
on `Fin n → ℝ`: for `0 < n` and `f : Fin n → ℝ` with `∑ i, f i = 0`, `∑ i, f i ^ 2 = n`,
`∑ i, f i ^ 3 = 0`, and `(∑ i, f i ^ 4) / n ≤ 2`, at least `n / 4` coordinates are strictly
positive. -/
theorem quarter_mul_le_card_gt_zero_of_third_moment_eq_zero_fin {n : ℕ} (hn : 0 < n)
    {f : Fin n → ℝ} (h1 : ∑ i, f i = 0) (h2 : ∑ i, f i ^ 2 = n) (h3 : ∑ i, f i ^ 3 = 0)
    (h4 : (∑ i, f i ^ 4) / n ≤ 2) :
    (n : ℝ) / 4 ≤ ((Finset.univ.filter fun i ↦ 0 < f i).card : ℝ) := by
  let μ := (uniformFinPMF hn).toMeasure
  have hμ1 : ∫ i, f i ∂μ = 0 := by
    rw [integral_uniformFin hn, h1, zero_div]
  have hμ2 : ∫ i, f i ^ 2 ∂μ = 1 := by
    rw [integral_uniformFin hn, h2, div_self (Nat.cast_ne_zero.mpr hn.ne')]
  have hμ3 : ∫ i, f i ^ 3 ∂μ = 0 := by
    rw [integral_uniformFin hn, h3, zero_div]
  have hμ4 : ∫ i, f i ^ 4 ∂μ ≤ 2 := by
    rw [integral_uniformFin hn]
    exact h4
  have hz := quarter_le_measureReal_gt_zero_of_third_moment_eq_zero
    (MemLp.of_discrete (μ := μ)) hμ1 hμ2 hμ3 hμ4
  rw [measureReal_uniformFin_gt_zero hn] at hz
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul := (le_div_iff₀ hn_pos).mp hz
  linarith

end DiscreteFin

end KwanWigderson

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity and unguarded-threshold refutation witness on `Bool`: the uniform `{-1, +1}`
Rademacher variable satisfies `E[X] = 0`, `E[X^2] = 1`, `E[X^3] = 0`, `E[X^4] = 1`, and
`μ.real {0 < X} = 1 / 2 ≥ 1 / 4`, while at threshold `a = 1 / 2` the naive unguarded formula
`1 / (2 * E[X^4] * (1 - a))` evaluates to `1 > 1 / 2 = μ.real {a < X}`. -/
theorem exists_bool_rademacher_fourthMoment_witness :
    ∃ (μ : Measure Bool) (X : Bool → ℝ),
      IsProbabilityMeasure μ ∧ MemLp X 4 μ ∧
      ∫ b, X b ∂μ = 0 ∧ ∫ b, X b ^ 2 ∂μ = 1 ∧
      ∫ b, X b ^ 3 ∂μ = 0 ∧ ∫ b, X b ^ 4 ∂μ = 1 ∧
      μ.real {b | 0 < X b} = 1 / 2 ∧ (1 / 4 : ℝ) ≤ μ.real {b | 0 < X b} ∧
      μ.real {b | (1 / 2 : ℝ) < X b} <
        1 / (2 * (∫ b, X b ^ 4 ∂μ) * (1 - (1 / 2 : ℝ))) := by
  let p : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2)) <| by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let μ : Measure Bool := p.toMeasure
  let X : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hLp : MemLp X 4 μ := MemLp.of_discrete
  have hint (g : Bool → ℝ) : ∫ b, g b ∂μ = (g true + g false) / 2 := by
    rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      smul_eq_mul]
    ring
  have h1 : ∫ b, X b ∂μ = 0 := by rw [hint]; norm_num [X]
  have h2 : ∫ b, X b ^ 2 ∂μ = 1 := by rw [hint]; norm_num [X]
  have h3 : ∫ b, X b ^ 3 ∂μ = 0 := by rw [hint]; norm_num [X]
  have h4 : ∫ b, X b ^ 4 ∂μ = 1 := by rw [hint]; norm_num [X]
  have hset0 : {b : Bool | 0 < X b} = {true} := by
    ext b
    cases b <;> simp [X]
  have hsetHalf : {b : Bool | (1 / 2 : ℝ) < X b} = {true} := by
    ext b
    cases b <;> simp [X] <;> norm_num
  have htrue : μ.real {true} = 1 / 2 := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton true)]
    simp [p]
  refine ⟨μ, X, hprob, hLp, h1, h2, h3, h4, ?_, ?_, ?_⟩
  · rw [hset0, htrue]
  · rw [hset0, htrue]; norm_num
  · rw [hsetHalf, htrue, h4]; norm_num

/-- Sharpness witness for `E[X^4] = 2`: the symmetric three-point law on `Fin 3` taking values
`-√2, 0, √2` with weights `1 / 4, 1 / 2, 1 / 4` satisfies `E[X] = 0`, `E[X^2] = 1`, `E[X^3] = 0`,
`E[X^4] = 2`, and attains exact equality `ν.real {i | 0 < X i} = 1 / 4` in Zelen's
zero-threshold bound and Kwan–Wigderson's symmetric anti-concentration inequality. -/
theorem exists_threePoint_fourthMoment_two_attainment :
    ∃ (ν : Measure (Fin 3)) (X : Fin 3 → ℝ),
      IsProbabilityMeasure ν ∧ MemLp X 4 ν ∧
      ∫ i, X i ∂ν = 0 ∧ ∫ i, X i ^ 2 ∂ν = 1 ∧
      ∫ i, X i ^ 3 ∂ν = 0 ∧ ∫ i, X i ^ 4 ∂ν = 2 ∧
      ν.real {i | 0 < X i} = 1 / 4 := by
  let w : Fin 3 → ℝ≥0∞ := fun i ↦
    if i = 0 then ENNReal.ofReal (1 / 4)
    else if i = 1 then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (1 / 4)
  have hw : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    dsimp [w]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let p : PMF (Fin 3) := PMF.ofFintype w hw
  let ν : Measure (Fin 3) := p.toMeasure
  let X : Fin 3 → ℝ := fun i ↦ match i with | 0 => -Real.sqrt 2 | 1 => 0 | 2 => Real.sqrt 2
  have hprob : IsProbabilityMeasure ν := inferInstance
  have hLp : MemLp X 4 ν := MemLp.of_discrete
  have hint (g : Fin 3 → ℝ) :
      ∫ i, g i ∂ν = (1 / 4 : ℝ) * g 0 + (1 / 2 : ℝ) * g 1 + (1 / 4 : ℝ) * g 2 := by
    rw [PMF.integral_eq_sum, Fin.sum_univ_three]
    simp [p, w, smul_eq_mul]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : ∫ i, X i ∂ν = 0 := by
    rw [hint]
    simp [X]
  have h2 : ∫ i, X i ^ 2 ∂ν = 1 := by
    rw [hint]
    simp [X, hs2]
    norm_num
  have h3 : ∫ i, X i ^ 3 ∂ν = 0 := by
    rw [hint]
    simp [X]
    ring
  have h4 : ∫ i, X i ^ 4 ∂ν = 2 := by
    rw [hint]
    have hs4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]
      norm_num
    simp [X, hs4]
    ring_nf
    rw [hs4]
    norm_num
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hset : {i : Fin 3 | 0 < X i} = {2} := by
    ext i
    fin_cases i <;> simp [X, hs_pos, hs_pos.le]
  have hmeas : ν.real {i | 0 < X i} = 1 / 4 := by
    rw [hset, measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton 2)]
    simp [p, w]
  exact ⟨ν, X, hprob, hLp, h1, h2, h3, h4, hmeas⟩

end Witnesses

end ProbabilityTheory
