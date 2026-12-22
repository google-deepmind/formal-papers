module

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Tactic.Positivity

/-!
# Uniform Scalar, Affine, Complex, and Vector/Matrix Quantization

Uniform mid-tread quantization in fixed-step, bit-depth-parameterized, affine range-normalized,
complex, Euclidean vector, and matrix Frobenius settings inside `namespace FloatingPoint`:

1. **Scalar quantization** (`uniformQuantize`): `Δ * ⌊x / Δ + 1 / 2⌋`, grid fixed points,
   idempotence, monotonicity, exact cell membership, signed error interval `(-Δ / 2, Δ / 2]`,
   half-step bound, midpoint attainment, `IsFloatRound` bridge, and `Δ = 0` sharpness.
2. **Complex quantization** (`uniformQuantizeC`): real/imaginary projection API, idempotence,
   componentwise bounds, sharp `√2 * (Δ / 2)` norm bound, and diagonal midpoint attainment.
3. **Bit-depth and affine quantization** (`bitQuantStep`, `bitQuantStepPow2`,
   `affineUniformQuantize`): positivity, antitonicity, range-scaled error bounds, `b`-bit
   specialization, and `[a, b]` invariance.
4. **Vector and matrix quantization** (`uniformQuantizeVec`, `uniformQuantizeVecC`): exact `ℓ²`
   bounds and matrix Frobenius entrywise sum-of-squares and norm bounds.
5. **Hardware witnesses**: 8-bit DAC (`1 / 255`) and 12-bit ADC (`1 / 4095`) bounds.

## Main declarations

- `FloatingPoint.uniformQuantize`, `FloatingPoint.uniformQuantize_def`,
  `FloatingPoint.uniformQuantize_apply`, `FloatingPoint.uniformQuantize_zero_step`,
  `FloatingPoint.uniformQuantize_zero`, `FloatingPoint.uniformQuantize_int_mul`,
  `FloatingPoint.uniformQuantize_idem`, `FloatingPoint.monotone_uniformQuantize`,
  `FloatingPoint.uniformQuantize_eq_int_mul_iff`, `FloatingPoint.uniformQuantize_sub_mem_Ioc`,
  `FloatingPoint.abs_uniformQuantize_sub_le`, `FloatingPoint.abs_uniformQuantize_sub_eq_half_step`,
  `FloatingPoint.isFloatRound_uniformQuantize`,
  `FloatingPoint.exists_abs_uniformQuantize_zero_step_gt`.
- `FloatingPoint.uniformQuantizeC`, `FloatingPoint.uniformQuantizeC_def`,
  `FloatingPoint.uniformQuantizeC_re`, `FloatingPoint.uniformQuantizeC_im`,
  `FloatingPoint.norm_uniformQuantizeC_sub_le`.
- `FloatingPoint.bitQuantStep`, `FloatingPoint.bitQuantStepPow2`,
  `FloatingPoint.bitQuantStep_pos`, `FloatingPoint.bitQuantStep_anti_bits`,
  `FloatingPoint.affineUniformQuantize`, `FloatingPoint.abs_affineUniformQuantize_sub_le`,
  `FloatingPoint.abs_affineUniformQuantize_bitQuantStep_sub_le`,
  `FloatingPoint.affineUniformQuantize_mem_Icc_of_mem_Icc`.
- `FloatingPoint.uniformQuantizeVec`, `FloatingPoint.uniformQuantizeVecC`,
  `FloatingPoint.norm_uniformQuantizeVec_sub_le`,
  `FloatingPoint.norm_uniformQuantizeVecC_sub_le`,
  `FloatingPoint.sum_sq_uniformQuantize_sub_le`,
  `FloatingPoint.sum_norm_sq_uniformQuantizeC_sub_le`,
  `FloatingPoint.frobeniusNorm_map_uniformQuantize_sub_le`,
  `FloatingPoint.frobeniusNorm_map_uniformQuantizeC_sub_le`.
- `FloatingPoint.bitQuantStep_one_eight`, `FloatingPoint.bitQuantStep_one_twelve`,
  `FloatingPoint.abs_uniformQuantize_eightBit_sub_le`,
  `FloatingPoint.abs_uniformQuantize_twelveBit_sub_le`.

## References

* Chelsea Drum, Lucas Onisk, Ariana N. Brown, James G. Nagy, *Optical Fourier Transform-Based
  Preconditioning for Large-Scale Inverse Problems*, arXiv:2610.17275 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Uniform mid-tread scalar quantization -/

section ScalarQuantization

/-- Uniform mid-tread scalar quantization with step size `Δ`: rounds `x` to `Δ * ⌊x / Δ + 1 / 2⌋`,
breaking exact half-step ties upward. At `Δ = 0`, division totalization yields `0`. -/
noncomputable def uniformQuantize (Δ x : ℝ) : ℝ := Δ * (⌊x / Δ + 1 / 2⌋ : ℝ)

theorem uniformQuantize_def (Δ : ℝ) :
    uniformQuantize Δ = fun x ↦ Δ * (⌊x / Δ + 1 / 2⌋ : ℝ) := by rfl

@[simp, grind =] theorem uniformQuantize_apply (Δ x : ℝ) :
    uniformQuantize Δ x = Δ * (⌊x / Δ + 1 / 2⌋ : ℝ) := by rfl

/-- Zero step size collapses `uniformQuantize 0 x` to `0`. -/
theorem uniformQuantize_zero_step (x : ℝ) : uniformQuantize 0 x = 0 := by simp

/-- Zero is a fixed point of `uniformQuantize Δ` for every `Δ : ℝ`. -/
theorem uniformQuantize_zero (Δ : ℝ) : uniformQuantize Δ 0 = 0 := by
  rw [uniformQuantize_apply, zero_div, zero_add]
  have hfl : (⌊(1 / 2 : ℝ)⌋ : ℤ) = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hfl, Int.cast_zero, mul_zero]

/-- Scaling equivariance: `uniformQuantize (c * Δ) (c * x) = c * uniformQuantize Δ x`. -/
theorem uniformQuantize_scale (c Δ x : ℝ) :
    uniformQuantize (c * Δ) (c * x) = c * uniformQuantize Δ x := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_mul, uniformQuantize_zero_step]
  · rw [uniformQuantize_apply, uniformQuantize_apply, mul_div_mul_left _ _ hc, mul_assoc]

/-- Translation equivariance by integer grid multiples for `0 < Δ`. -/
theorem uniformQuantize_add_int_mul {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) (k : ℤ) :
    uniformQuantize Δ (x + (k : ℝ) * Δ) = uniformQuantize Δ x + (k : ℝ) * Δ := by
  rw [uniformQuantize_apply, uniformQuantize_apply, add_div, mul_div_cancel_right₀ _ hΔ.ne',
    add_right_comm, Int.floor_add_intCast, Int.cast_add]; ring

/-- Every integer multiple `k * Δ` is an exact fixed point of `uniformQuantize Δ` for `0 < Δ`. -/
theorem uniformQuantize_int_mul {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) :
    uniformQuantize Δ ((k : ℝ) * Δ) = (k : ℝ) * Δ := by
  have h := uniformQuantize_add_int_mul hΔ 0 k
  rwa [zero_add, uniformQuantize_zero, zero_add] at h

/-- Exact idempotence of `uniformQuantize Δ` for `0 < Δ`. -/
theorem uniformQuantize_idem {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    uniformQuantize Δ (uniformQuantize Δ x) = uniformQuantize Δ x := by
  have hq : uniformQuantize Δ x = (⌊x / Δ + 1 / 2⌋ : ℝ) * Δ := by
    rw [uniformQuantize_apply, mul_comm]
  rw [hq]; exact uniformQuantize_int_mul hΔ ⌊x / Δ + 1 / 2⌋

/-- `uniformQuantize Δ` is monotone for every nonnegative step size `0 ≤ Δ`. -/
theorem monotone_uniformQuantize {Δ : ℝ} (hΔ : 0 ≤ Δ) : Monotone (uniformQuantize Δ) := by
  intro x y hxy; rw [uniformQuantize_apply, uniformQuantize_apply]
  refine mul_le_mul_of_nonneg_left (Int.cast_le.mpr (Int.floor_mono ?_)) hΔ
  exact add_le_add_left (div_le_div_of_nonneg_right hxy hΔ) _

/-- Exact quantization cell characterization for `0 < Δ`. -/
theorem uniformQuantize_eq_int_mul_iff {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) (k : ℤ) :
    uniformQuantize Δ x = (k : ℝ) * Δ ↔
      ((k : ℝ) - 1 / 2) * Δ ≤ x ∧ x < ((k : ℝ) + 1 / 2) * Δ := by
  rw [uniformQuantize_apply, mul_comm Δ, mul_eq_mul_right_iff, or_iff_left hΔ.ne', Int.cast_inj,
    Int.floor_eq_iff, ← sub_le_iff_le_add, ← lt_sub_iff_add_lt, le_div_iff₀ hΔ, div_lt_iff₀ hΔ]
  have hsub : ((k : ℝ) + 1 - 1 / 2) = (k : ℝ) + 1 / 2 := by ring
  rw [hsub]

/-- Signed error interval: `uniformQuantize Δ x - x ∈ (-Δ / 2, Δ / 2]` for `0 < Δ`. -/
theorem uniformQuantize_sub_mem_Ioc {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    uniformQuantize Δ x - x ∈ Set.Ioc (-(Δ / 2)) (Δ / 2) := by
  have hk := (uniformQuantize_eq_int_mul_iff hΔ x ⌊x / Δ + 1 / 2⌋).mp
    (by rw [uniformQuantize_apply, mul_comm])
  rw [uniformQuantize_apply, mul_comm Δ]; refine ⟨?_, ?_⟩ <;> linarith [hk.1, hk.2]

/-- Half-step uniform quantization error bound: `|uniformQuantize Δ x - x| ≤ Δ / 2` for `0 < Δ`. -/
theorem abs_uniformQuantize_sub_le {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    |uniformQuantize Δ x - x| ≤ Δ / 2 := by
  have hmem := uniformQuantize_sub_mem_Ioc hΔ x; exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩

/-- Symmetric half-step error bound: `|x - uniformQuantize Δ x| ≤ Δ / 2` for `0 < Δ`. -/
theorem abs_sub_uniformQuantize_le {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    |x - uniformQuantize Δ x| ≤ Δ / 2 := by
  rw [abs_sub_comm]; exact abs_uniformQuantize_sub_le hΔ x

/-- Value at the positive half-step midpoint: `uniformQuantize Δ (Δ / 2) = Δ` for `0 < Δ`. -/
theorem uniformQuantize_half_step {Δ : ℝ} (hΔ : 0 < Δ) : uniformQuantize Δ (Δ / 2) = Δ := by
  have hdiv : (Δ / 2) / Δ + 1 / 2 = (1 : ℤ) := by field_simp [hΔ.ne']; ring
  rw [uniformQuantize_apply, hdiv, Int.floor_intCast, Int.cast_one, mul_one]

/-- Sharpness attainment at `x = Δ / 2`: `|uniformQuantize Δ (Δ / 2) - Δ / 2| = Δ / 2`. -/
theorem abs_uniformQuantize_sub_eq_half_step {Δ : ℝ} (hΔ : 0 < Δ) :
    |uniformQuantize Δ (Δ / 2) - Δ / 2| = Δ / 2 := by
  rw [uniformQuantize_half_step hΔ, show Δ - Δ / 2 = Δ / 2 by ring, abs_of_pos (half_pos hΔ)]

/-- Value at the negative half-step midpoint: `uniformQuantize Δ (-(Δ / 2)) = 0` for `0 < Δ`. -/
theorem uniformQuantize_neg_half_step {Δ : ℝ} (hΔ : 0 < Δ) :
    uniformQuantize Δ (-(Δ / 2)) = 0 := by
  have hdiv : (-(Δ / 2)) / Δ + 1 / 2 = (0 : ℤ) := by field_simp [hΔ.ne']; ring
  rw [uniformQuantize_apply, hdiv, Int.floor_intCast, Int.cast_zero, mul_zero]

/-- Bridge to `FloatingPoint.IsFloatRound` for inputs bounded away from zero (`0 < m ≤ |x|`). -/
theorem isFloatRound_uniformQuantize {Δ m x : ℝ} (hΔ : 0 < Δ) (hm : 0 < m) (hx : m ≤ |x|) :
    IsFloatRound (Δ / (2 * m)) x (uniformQuantize Δ x) := by
  have hx0 : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hm hx)
  refine (isFloatRound_iff _ _ _).mpr ⟨(uniformQuantize Δ x - x) / x, ?_, by field_simp [hx0]; ring⟩
  rw [abs_div]
  calc |uniformQuantize Δ x - x| / |x|
      ≤ (Δ / 2) / |x| := div_le_div_of_nonneg_right (abs_uniformQuantize_sub_le hΔ x) (abs_nonneg x)
    _ ≤ (Δ / 2) / m := div_le_div_of_nonneg_left (by positivity) hm hx
    _ = Δ / (2 * m) := by ring

/-- Sharpness of `0 < Δ`: at `Δ = 0`, `|uniformQuantize 0 x - x| ≤ Δ / 2` fails at `x = 1`. -/
theorem exists_abs_uniformQuantize_zero_step_gt :
    ∃ x : ℝ, (0 : ℝ) / 2 < |uniformQuantize 0 x - x| :=
  ⟨1, by rw [uniformQuantize_zero_step]; norm_num⟩

/-- Non-tautology witness: `uniformQuantize` strictly moves non-grid points such as `1 / 2`. -/
theorem exists_uniformQuantize_ne_self : ∃ Δ x : ℝ, 0 < Δ ∧ uniformQuantize Δ x ≠ x :=
  ⟨1, 1 / 2, zero_lt_one, by
    rw [uniformQuantize_half_step (zero_lt_one : (0 : ℝ) < 1)]; norm_num⟩

end ScalarQuantization

/-! ### Complex componentwise quantization -/

section ComplexQuantization

/-- Componentwise uniform mid-tread quantization on `ℂ`. -/
noncomputable def uniformQuantizeC (Δ : ℝ) (z : ℂ) : ℂ :=
  ⟨uniformQuantize Δ z.re, uniformQuantize Δ z.im⟩

theorem uniformQuantizeC_def (Δ : ℝ) (z : ℂ) :
    uniformQuantizeC Δ z = ⟨uniformQuantize Δ z.re, uniformQuantize Δ z.im⟩ := by rfl

@[simp, grind =] theorem uniformQuantizeC_re (Δ : ℝ) (z : ℂ) :
    (uniformQuantizeC Δ z).re = uniformQuantize Δ z.re := by rfl

@[simp, grind =] theorem uniformQuantizeC_im (Δ : ℝ) (z : ℂ) :
    (uniformQuantizeC Δ z).im = uniformQuantize Δ z.im := by rfl

/-- Zero step size collapses `uniformQuantizeC 0 z` to `0`. -/
theorem uniformQuantizeC_zero_step (z : ℂ) : uniformQuantizeC 0 z = 0 := by
  apply Complex.ext <;> simp only [uniformQuantizeC_re, uniformQuantizeC_im, Complex.zero_re,
    Complex.zero_im, uniformQuantize_zero_step]

/-- Zero is a fixed point of `uniformQuantizeC Δ`. -/
theorem uniformQuantizeC_zero (Δ : ℝ) : uniformQuantizeC Δ 0 = 0 := by
  apply Complex.ext <;> simp only [uniformQuantizeC_re, uniformQuantizeC_im, Complex.zero_re,
    Complex.zero_im, uniformQuantize_zero]

/-- On real numbers embedded into `ℂ`, `uniformQuantizeC` agrees with `uniformQuantize`. -/
theorem uniformQuantizeC_ofReal (Δ x : ℝ) :
    uniformQuantizeC Δ (x : ℂ) = (uniformQuantize Δ x : ℂ) := by
  apply Complex.ext <;> simp only [uniformQuantizeC_re, uniformQuantizeC_im, Complex.ofReal_re,
    Complex.ofReal_im, uniformQuantize_zero]

/-- Exact idempotence of `uniformQuantizeC Δ` for `0 < Δ`. -/
theorem uniformQuantizeC_idem {Δ : ℝ} (hΔ : 0 < Δ) (z : ℂ) :
    uniformQuantizeC Δ (uniformQuantizeC Δ z) = uniformQuantizeC Δ z := by
  apply Complex.ext <;> simp only [uniformQuantizeC_re, uniformQuantizeC_im,
    uniformQuantize_idem hΔ]

/-- Real-part quantization error bound for `0 < Δ`. -/
theorem abs_re_uniformQuantizeC_sub_le {Δ : ℝ} (hΔ : 0 < Δ) (z : ℂ) :
    |(uniformQuantizeC Δ z - z).re| ≤ Δ / 2 := by
  simpa using abs_uniformQuantize_sub_le hΔ z.re

/-- Imaginary-part quantization error bound for `0 < Δ`. -/
theorem abs_im_uniformQuantizeC_sub_le {Δ : ℝ} (hΔ : 0 < Δ) (z : ℂ) :
    |(uniformQuantizeC Δ z - z).im| ≤ Δ / 2 := by
  simpa using abs_uniformQuantize_sub_le hΔ z.im

/-- Squared modulus error bound: `‖uniformQuantizeC Δ z - z‖ ^ 2 ≤ 2 * (Δ / 2) ^ 2`. -/
theorem norm_sq_uniformQuantizeC_sub_le {Δ : ℝ} (hΔ : 0 < Δ) (z : ℂ) :
    ‖uniformQuantizeC Δ z - z‖ ^ 2 ≤ 2 * (Δ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  have hre : (uniformQuantizeC Δ z - z).re ^ 2 ≤ (Δ / 2) ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_pos (half_pos hΔ)] using abs_re_uniformQuantizeC_sub_le hΔ z)
  have him : (uniformQuantizeC Δ z - z).im ^ 2 ≤ (Δ / 2) ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_pos (half_pos hΔ)] using abs_im_uniformQuantizeC_sub_le hΔ z)
  linarith

/-- Complex modulus error bound: `‖uniformQuantizeC Δ z - z‖ ≤ √2 * (Δ / 2)` for `0 < Δ`. -/
theorem norm_uniformQuantizeC_sub_le {Δ : ℝ} (hΔ : 0 < Δ) (z : ℂ) :
    ‖uniformQuantizeC Δ z - z‖ ≤ Real.sqrt 2 * (Δ / 2) := by
  calc ‖uniformQuantizeC Δ z - z‖
      ≤ Real.sqrt 2 * max |(uniformQuantizeC Δ z - z).re| |(uniformQuantizeC Δ z - z).im| :=
        Complex.norm_le_sqrt_two_mul_max _
    _ ≤ Real.sqrt 2 * (Δ / 2) := mul_le_mul_of_nonneg_left
        (max_le (abs_re_uniformQuantizeC_sub_le hΔ z) (abs_im_uniformQuantizeC_sub_le hΔ z))
        (Real.sqrt_nonneg _)

/-- Sharpness of the complex quantization error bound at `⟨Δ / 2, Δ / 2⟩` for `0 < Δ`. -/
theorem norm_uniformQuantizeC_sub_eq_sqrt_two_mul_half_step {Δ : ℝ} (hΔ : 0 < Δ) :
    ‖uniformQuantizeC Δ ⟨Δ / 2, Δ / 2⟩ - ⟨Δ / 2, Δ / 2⟩‖ = Real.sqrt 2 * (Δ / 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.sub_re, Complex.sub_im, uniformQuantizeC_re, uniformQuantizeC_im,
    uniformQuantize_half_step hΔ]
  rw [show Δ - Δ / 2 = Δ / 2 by ring, ← two_mul, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (half_pos hΔ).le]

end ComplexQuantization

/-! ### Bit-depth step sizes and range-normalized quantization -/

section BitDepthAndAffine

/-- Quantization step size for `b`-bit endpoint-preserving uniform quantization over `span`:
`span / (2 ^ b - 1)`. Returns `0` at `b = 0` by division totalization. -/
noncomputable def bitQuantStep (span : ℝ) (b : ℕ) : ℝ := span / ((2 : ℝ) ^ b - 1)

theorem bitQuantStep_def (span : ℝ) (b : ℕ) :
    bitQuantStep span b = span / ((2 : ℝ) ^ b - 1) := by rfl

@[simp, grind =] theorem bitQuantStep_zero (span : ℝ) : bitQuantStep span 0 = 0 := by
  simp [bitQuantStep_def]

@[simp, grind =] theorem bitQuantStep_one (span : ℝ) : bitQuantStep span 1 = span := by
  rw [bitQuantStep_def]; norm_num

private lemma two_pow_sub_one_pos {b : ℕ} (hb : 1 ≤ b) : (0 : ℝ) < (2 : ℝ) ^ b - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb
  linarith

/-- Nonnegativity of `bitQuantStep` for `0 ≤ span` and every bit depth `b`. -/
theorem bitQuantStep_nonneg {span : ℝ} (hspan : 0 ≤ span) (b : ℕ) : 0 ≤ bitQuantStep span b := by
  rw [bitQuantStep_def]
  have hden : (0 : ℝ) ≤ (2 : ℝ) ^ b - 1 := by
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := b)]
  exact div_nonneg hspan hden

/-- Strict positivity of `bitQuantStep` for `0 < span` and `1 ≤ b`. -/
theorem bitQuantStep_pos {span : ℝ} (hspan : 0 < span) {b : ℕ} (hb : 1 ≤ b) :
    0 < bitQuantStep span b := div_pos hspan (two_pow_sub_one_pos hb)

/-- Increasing bit depth `1 ≤ b₁ ≤ b₂` decreases `bitQuantStep` for `0 ≤ span`. -/
theorem bitQuantStep_anti_bits {span : ℝ} (hspan : 0 ≤ span) {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁)
    (hb : b₁ ≤ b₂) : bitQuantStep span b₂ ≤ bitQuantStep span b₁ := by
  rw [bitQuantStep_def, bitQuantStep_def]
  refine div_le_div_of_nonneg_left hspan (two_pow_sub_one_pos hb₁) ?_
  linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb]

/-- Antitonicity of `bitQuantStep span` on `Set.Ici 1` for `0 ≤ span`. -/
theorem bitQuantStep_antitoneOn {span : ℝ} (hspan : 0 ≤ span) :
    AntitoneOn (bitQuantStep span) (Set.Ici 1) :=
  fun _ hb₁ _ _ h ↦ bitQuantStep_anti_bits hspan hb₁ h

/-- Multiplicative scaling: `span * bitQuantStep 1 b = bitQuantStep span b`. -/
theorem mul_bitQuantStep_one (span : ℝ) (b : ℕ) :
    span * bitQuantStep 1 b = bitQuantStep span b := by
  rw [bitQuantStep_def, bitQuantStep_def, mul_one_div]

/-- Power-of-two `b`-bit quantization step size `span / 2 ^ b`. -/
noncomputable def bitQuantStepPow2 (span : ℝ) (b : ℕ) : ℝ := span / (2 : ℝ) ^ b

theorem bitQuantStepPow2_def (span : ℝ) (b : ℕ) :
    bitQuantStepPow2 span b = span / (2 : ℝ) ^ b := by rfl

@[simp, grind =] theorem bitQuantStepPow2_zero (span : ℝ) : bitQuantStepPow2 span 0 = span := by
  simp [bitQuantStepPow2_def]

/-- Recurrence `bitQuantStepPow2 span (b + 1) = bitQuantStepPow2 span b / 2`. -/
theorem bitQuantStepPow2_succ (span : ℝ) (b : ℕ) :
    bitQuantStepPow2 span (b + 1) = bitQuantStepPow2 span b / 2 := by
  rw [bitQuantStepPow2_def, bitQuantStepPow2_def, pow_succ, div_mul_eq_div_div]

/-- Strict positivity of `bitQuantStepPow2` for `0 < span`. -/
theorem bitQuantStepPow2_pos {span : ℝ} (hspan : 0 < span) (b : ℕ) :
    0 < bitQuantStepPow2 span b := by rw [bitQuantStepPow2_def]; positivity

/-- `bitQuantStepPow2 span` is antitone in the bit depth for `0 ≤ span`. -/
theorem bitQuantStepPow2_anti_bits {span : ℝ} (hspan : 0 ≤ span) :
    Antitone (bitQuantStepPow2 span) := by
  intro b₁ b₂ hb; rw [bitQuantStepPow2_def, bitQuantStepPow2_def]
  exact div_le_div_of_nonneg_left hspan (by positivity) (pow_le_pow_right₀ (by norm_num) hb)

/-- Comparison `bitQuantStepPow2 span b ≤ bitQuantStep span b` for `0 ≤ span` and `1 ≤ b`. -/
theorem bitQuantStepPow2_le_bitQuantStep {span : ℝ} (hspan : 0 ≤ span) {b : ℕ} (hb : 1 ≤ b) :
    bitQuantStepPow2 span b ≤ bitQuantStep span b := by
  rw [bitQuantStepPow2_def, bitQuantStep_def]
  exact div_le_div_of_nonneg_left hspan (two_pow_sub_one_pos hb) (by linarith)

/-- Affine range-normalized uniform quantization on `[a, b]` with normalized step size `Δ`. -/
noncomputable def affineUniformQuantize (a b Δ x : ℝ) : ℝ :=
  a + (b - a) * uniformQuantize Δ ((x - a) / (b - a))

theorem affineUniformQuantize_def (a b Δ : ℝ) :
    affineUniformQuantize a b Δ = fun x ↦ a + (b - a) * uniformQuantize Δ ((x - a) / (b - a)) := by
  rfl

@[simp, grind =] theorem affineUniformQuantize_apply (a b Δ x : ℝ) :
    affineUniformQuantize a b Δ x = a + (b - a) * uniformQuantize Δ ((x - a) / (b - a)) := by
  rfl

/-- The left endpoint `a` is always a fixed point of `affineUniformQuantize a b Δ`. -/
theorem affineUniformQuantize_left (a b Δ : ℝ) : affineUniformQuantize a b Δ a = a := by
  rw [affineUniformQuantize_apply, sub_self, zero_div, uniformQuantize_zero, mul_zero, add_zero]

/-- Exact signed error interval for `affineUniformQuantize a b Δ` when `a < b` and `0 < Δ`. -/
theorem affineUniformQuantize_sub_mem_Ioc {a b Δ : ℝ} (hab : a < b) (hΔ : 0 < Δ) (x : ℝ) :
    affineUniformQuantize a b Δ x - x ∈ Set.Ioc (-((b - a) * Δ / 2)) ((b - a) * Δ / 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmem := uniformQuantize_sub_mem_Ioc hΔ ((x - a) / (b - a))
  have hid : affineUniformQuantize a b Δ x - x =
      (b - a) * (uniformQuantize Δ ((x - a) / (b - a)) - (x - a) / (b - a)) := by
    rw [affineUniformQuantize_apply]; field_simp [hba.ne']; ring
  rw [hid]
  exact ⟨by linarith [mul_lt_mul_of_pos_left hmem.1 hba],
    by linarith [mul_le_mul_of_nonneg_left hmem.2 hba.le]⟩

/-- Half-step error bound for affine range-normalized quantization:
`|affineUniformQuantize a b Δ x - x| ≤ (b - a) * Δ / 2` for `a < b` and `0 < Δ`. -/
theorem abs_affineUniformQuantize_sub_le {a b Δ : ℝ} (hab : a < b) (hΔ : 0 < Δ) (x : ℝ) :
    |affineUniformQuantize a b Δ x - x| ≤ (b - a) * Δ / 2 := by
  have hmem := affineUniformQuantize_sub_mem_Ioc hab hΔ x
  exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩

/-- Specialization of `abs_affineUniformQuantize_sub_le` to `bits`-bit step size (`1 ≤ bits`). -/
theorem abs_affineUniformQuantize_bitQuantStep_sub_le {a b : ℝ} (hab : a < b) {bits : ℕ}
    (hbits : 1 ≤ bits) (x : ℝ) :
    |affineUniformQuantize a b (bitQuantStep 1 bits) x - x| ≤
      (b - a) / (2 * ((2 : ℝ) ^ bits - 1)) := by
  calc |affineUniformQuantize a b (bitQuantStep 1 bits) x - x|
      ≤ (b - a) * bitQuantStep 1 bits / 2 :=
        abs_affineUniformQuantize_sub_le hab (bitQuantStep_pos zero_lt_one hbits) x
    _ = (b - a) / (2 * ((2 : ℝ) ^ bits - 1)) := by
        rw [mul_bitQuantStep_one, bitQuantStep_def, div_div, mul_comm ((2 : ℝ) ^ bits - 1) 2]

/-- The right endpoint `b` is an exact fixed point of `bits`-bit affine quantization. -/
theorem affineUniformQuantize_right_bitQuantStep {a b : ℝ} (hab : a < b) {bits : ℕ}
    (hbits : 1 ≤ bits) : affineUniformQuantize a b (bitQuantStep 1 bits) b = b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hΔ : 0 < bitQuantStep 1 bits := bitQuantStep_pos zero_lt_one hbits
  have h1 : (1 : ℝ) = (((2 ^ bits - 1 : ℕ) : ℤ) : ℝ) * bitQuantStep 1 bits := by
    have hpow : 1 ≤ 2 ^ bits := Nat.one_le_pow _ 2 (by norm_num)
    rw [Int.cast_natCast, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      bitQuantStep_def, mul_one_div, div_self (two_pow_sub_one_pos hbits).ne']
  have hq : uniformQuantize (bitQuantStep 1 bits) 1 = 1 := by
    conv_lhs => arg 2; rw [h1]
    rw [uniformQuantize_int_mul hΔ, ← h1]
  rw [affineUniformQuantize_apply, div_self hba.ne', hq]; ring

/-- `bits`-bit affine range-normalized quantization maps `[a, b]` into `[a, b]`. -/
theorem affineUniformQuantize_mem_Icc_of_mem_Icc {a b : ℝ} (hab : a < b) {bits : ℕ}
    (hbits : 1 ≤ bits) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    affineUniformQuantize a b (bitQuantStep 1 bits) x ∈ Set.Icc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hΔ0 : 0 ≤ bitQuantStep 1 bits := bitQuantStep_nonneg zero_le_one bits
  have hmono : Monotone (affineUniformQuantize a b (bitQuantStep 1 bits)) := by
    intro u v huv; rw [affineUniformQuantize_apply, affineUniformQuantize_apply]
    have hq := monotone_uniformQuantize hΔ0
      (div_le_div_of_nonneg_right (sub_le_sub_right huv a) hba.le)
    nlinarith
  exact ⟨le_trans (le_of_eq (affineUniformQuantize_left a b (bitQuantStep 1 bits)).symm)
      (hmono hx.1),
    le_trans (hmono hx.2) (le_of_eq (affineUniformQuantize_right_bitQuantStep hab hbits))⟩

end BitDepthAndAffine

/-! ### Vector Euclidean and matrix Frobenius quantization bounds -/

section VectorAndMatrix

/-- Coordinatewise uniform mid-tread quantization on `EuclideanSpace ℝ ι`. -/
noncomputable def uniformQuantizeVec {ι : Type*} (Δ : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ uniformQuantize Δ (x i)

theorem uniformQuantizeVec_def {ι : Type*} (Δ : ℝ) (x : EuclideanSpace ℝ ι) :
    uniformQuantizeVec Δ x = WithLp.toLp 2 fun i ↦ uniformQuantize Δ (x i) := by rfl

@[simp, grind =] theorem uniformQuantizeVec_apply {ι : Type*} (Δ : ℝ) (x : EuclideanSpace ℝ ι)
    (i : ι) : uniformQuantizeVec Δ x i = uniformQuantize Δ (x i) := by rfl

/-- Zero step size collapses `uniformQuantizeVec 0 x` to `0`. -/
theorem uniformQuantizeVec_zero_step {ι : Type*} (x : EuclideanSpace ℝ ι) :
    uniformQuantizeVec 0 x = 0 := by
  ext i; simp only [uniformQuantizeVec_apply, PiLp.zero_apply, uniformQuantize_zero_step]

/-- The zero vector is a fixed point of `uniformQuantizeVec Δ`. -/
theorem uniformQuantizeVec_zero {ι : Type*} (Δ : ℝ) :
    uniformQuantizeVec Δ (0 : EuclideanSpace ℝ ι) = 0 := by
  ext i; simp only [uniformQuantizeVec_apply, PiLp.zero_apply, uniformQuantize_zero]

/-- Exact idempotence of `uniformQuantizeVec Δ` for `0 < Δ`. -/
theorem uniformQuantizeVec_idem {ι : Type*} {Δ : ℝ} (hΔ : 0 < Δ) (x : EuclideanSpace ℝ ι) :
    uniformQuantizeVec Δ (uniformQuantizeVec Δ x) = uniformQuantizeVec Δ x := by
  ext i; simp only [uniformQuantizeVec_apply, uniformQuantize_idem hΔ]

/-- Squared Euclidean error bound:
`‖uniformQuantizeVec Δ x - x‖ ^ 2 ≤ Fintype.card ι * (Δ / 2) ^ 2` for `0 < Δ`. -/
theorem norm_sq_uniformQuantizeVec_sub_le {ι : Type*} [Fintype ι] {Δ : ℝ} (hΔ : 0 < Δ)
    (x : EuclideanSpace ℝ ι) :
    ‖uniformQuantizeVec Δ x - x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * (Δ / 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : ι, (uniformQuantize Δ (x i) - x i) ^ 2
      ≤ ∑ _i : ι, (Δ / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦
        sq_le_sq.mpr (by simpa [abs_of_pos (half_pos hΔ)] using abs_uniformQuantize_sub_le hΔ (x i))
    _ = (Fintype.card ι : ℝ) * (Δ / 2) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Euclidean (`ℓ²`) error bound:
`‖uniformQuantizeVec Δ x - x‖ ≤ √(Fintype.card ι) * (Δ / 2)` for `0 < Δ`. -/
theorem norm_uniformQuantizeVec_sub_le {ι : Type*} [Fintype ι] {Δ : ℝ} (hΔ : 0 < Δ)
    (x : EuclideanSpace ℝ ι) :
    ‖uniformQuantizeVec Δ x - x‖ ≤ Real.sqrt (Fintype.card ι) * (Δ / 2) := by
  have hsq := Real.sqrt_le_sqrt (norm_sq_uniformQuantizeVec_sub_le hΔ x)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (half_pos hΔ).le] at hsq

/-- Sharpness of the Euclidean vector quantization bound at `i ↦ Δ / 2` for `0 < Δ`. -/
theorem norm_uniformQuantizeVec_sub_eq_of_half_step {ι : Type*} [Fintype ι] {Δ : ℝ}
    (hΔ : 0 < Δ) :
    ‖uniformQuantizeVec Δ (WithLp.toLp 2 fun _ : ι ↦ Δ / 2) -
        WithLp.toLp 2 fun _ : ι ↦ Δ / 2‖ =
      Real.sqrt (Fintype.card ι) * (Δ / 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [PiLp.sub_apply, uniformQuantizeVec_apply,
    uniformQuantize_half_step hΔ, Real.norm_eq_abs]
  rw [show Δ - Δ / 2 = Δ / 2 by ring, abs_of_pos (half_pos hΔ), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (half_pos hΔ).le]

/-- Coordinatewise uniform mid-tread quantization on complex `EuclideanSpace ℂ ι`. -/
noncomputable def uniformQuantizeVecC {ι : Type*} (Δ : ℝ) (z : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ uniformQuantizeC Δ (z i)

theorem uniformQuantizeVecC_def {ι : Type*} (Δ : ℝ) (z : EuclideanSpace ℂ ι) :
    uniformQuantizeVecC Δ z = WithLp.toLp 2 fun i ↦ uniformQuantizeC Δ (z i) := by rfl

@[simp, grind =] theorem uniformQuantizeVecC_apply {ι : Type*} (Δ : ℝ) (z : EuclideanSpace ℂ ι)
    (i : ι) : uniformQuantizeVecC Δ z i = uniformQuantizeC Δ (z i) := by rfl

/-- Zero step size collapses `uniformQuantizeVecC 0 z` to `0`. -/
theorem uniformQuantizeVecC_zero_step {ι : Type*} (z : EuclideanSpace ℂ ι) :
    uniformQuantizeVecC 0 z = 0 := by
  ext i; simp only [uniformQuantizeVecC_apply, PiLp.zero_apply, uniformQuantizeC_zero_step]

/-- The zero complex vector is a fixed point of `uniformQuantizeVecC Δ`. -/
theorem uniformQuantizeVecC_zero {ι : Type*} (Δ : ℝ) :
    uniformQuantizeVecC Δ (0 : EuclideanSpace ℂ ι) = 0 := by
  ext i; simp only [uniformQuantizeVecC_apply, PiLp.zero_apply, uniformQuantizeC_zero]

/-- Exact idempotence of `uniformQuantizeVecC Δ` for `0 < Δ`. -/
theorem uniformQuantizeVecC_idem {ι : Type*} {Δ : ℝ} (hΔ : 0 < Δ) (z : EuclideanSpace ℂ ι) :
    uniformQuantizeVecC Δ (uniformQuantizeVecC Δ z) = uniformQuantizeVecC Δ z := by
  ext i; simp only [uniformQuantizeVecC_apply, uniformQuantizeC_idem hΔ]

/-- Squared Euclidean error bound for complex `uniformQuantizeVecC`. -/
theorem norm_sq_uniformQuantizeVecC_sub_le {ι : Type*} [Fintype ι] {Δ : ℝ} (hΔ : 0 < Δ)
    (z : EuclideanSpace ℂ ι) :
    ‖uniformQuantizeVecC Δ z - z‖ ^ 2 ≤ 2 * (Fintype.card ι : ℝ) * (Δ / 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : ι, ‖uniformQuantizeC Δ (z i) - z i‖ ^ 2
      ≤ ∑ _i : ι, 2 * (Δ / 2) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ norm_sq_uniformQuantizeC_sub_le hΔ (z i)
    _ = 2 * (Fintype.card ι : ℝ) * (Δ / 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Complex Euclidean (`ℓ²`) error bound:
`‖uniformQuantizeVecC Δ z - z‖ ≤ √(2 * Fintype.card ι) * (Δ / 2)` for `0 < Δ`. -/
theorem norm_uniformQuantizeVecC_sub_le {ι : Type*} [Fintype ι] {Δ : ℝ} (hΔ : 0 < Δ)
    (z : EuclideanSpace ℂ ι) :
    ‖uniformQuantizeVecC Δ z - z‖ ≤ Real.sqrt (2 * Fintype.card ι) * (Δ / 2) := by
  have hsq := Real.sqrt_le_sqrt (norm_sq_uniformQuantizeVecC_sub_le hΔ z)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (half_pos hΔ).le] at hsq

/-- Real matrix Frobenius squared error bound:
`∑ i, ∑ j, (uniformQuantize Δ (A i j) - A i j) ^ 2 ≤ card ι * card κ * (Δ / 2) ^ 2`. -/
theorem sum_sq_uniformQuantize_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] {Δ : ℝ}
    (hΔ : 0 < Δ) (A : Matrix ι κ ℝ) :
    ∑ i : ι, ∑ j : κ, (uniformQuantize Δ (A i j) - A i j) ^ 2 ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (Δ / 2) ^ 2 := by
  calc ∑ i : ι, ∑ j : κ, (uniformQuantize Δ (A i j) - A i j) ^ 2
      ≤ ∑ _i : ι, ∑ _j : κ, (Δ / 2) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          sq_le_sq.mpr (by simpa [abs_of_pos (half_pos hΔ)] using
            abs_uniformQuantize_sub_le hΔ (A i j))
    _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (Δ / 2) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Complex matrix Frobenius squared error bound:
`∑ i, ∑ j, ‖uniformQuantizeC Δ (M i j) - M i j‖ ^ 2 ≤ 2 * card ι * card κ * (Δ / 2) ^ 2`. -/
theorem sum_norm_sq_uniformQuantizeC_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] {Δ : ℝ}
    (hΔ : 0 < Δ) (M : Matrix ι κ ℂ) :
    ∑ i : ι, ∑ j : κ, ‖uniformQuantizeC Δ (M i j) - M i j‖ ^ 2 ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (Δ / 2) ^ 2 := by
  calc ∑ i : ι, ∑ j : κ, ‖uniformQuantizeC Δ (M i j) - M i j‖ ^ 2
      ≤ ∑ _i : ι, ∑ _j : κ, 2 * (Δ / 2) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          norm_sq_uniformQuantizeC_sub_le hΔ (M i j)
    _ = 2 * (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (Δ / 2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

section FrobeniusNorm
open scoped Matrix.Norms.Frobenius
/-- Frobenius norm bound for entrywise real matrix quantization `A.map (uniformQuantize Δ)`. -/
theorem frobeniusNorm_map_uniformQuantize_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] {Δ : ℝ}
    (hΔ : 0 < Δ) (A : Matrix ι κ ℝ) :
    ‖A.map (uniformQuantize Δ) - A‖ ≤
      Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * (Δ / 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : ∑ i : ι, ∑ j : κ, ‖(A.map (uniformQuantize Δ) - A) i j‖ ^ (2 : ℝ) ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (Δ / 2) ^ 2 := by
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using sum_sq_uniformQuantize_sub_le hΔ A
  have hsq := Real.sqrt_le_sqrt hsum
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (half_pos hΔ).le] at hsq

/-- Frobenius norm bound for entrywise complex matrix quantization `M.map (uniformQuantizeC Δ)`. -/
theorem frobeniusNorm_map_uniformQuantizeC_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] {Δ : ℝ}
    (hΔ : 0 < Δ) (M : Matrix ι κ ℂ) :
    ‖M.map (uniformQuantizeC Δ) - M‖ ≤
      Real.sqrt (2 * (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * (Δ / 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : ∑ i : ι, ∑ j : κ, ‖(M.map (uniformQuantizeC Δ) - M) i j‖ ^ (2 : ℝ) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (Δ / 2) ^ 2 := by
    simpa [Real.rpow_two] using sum_norm_sq_uniformQuantizeC_sub_le hΔ M
  have hsq := Real.sqrt_le_sqrt hsum
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (half_pos hΔ).le] at hsq
end FrobeniusNorm

end VectorAndMatrix

/-! ### Concrete 8-bit DAC and 12-bit ADC witnesses -/

section ConcreteWitnesses

/-- Concrete 8-bit DAC unit-span step size: `bitQuantStep 1 8 = 1 / 255`. -/
theorem bitQuantStep_one_eight : bitQuantStep 1 8 = 1 / 255 := by rw [bitQuantStep_def]; norm_num

/-- Concrete 12-bit ADC unit-span step size: `bitQuantStep 1 12 = 1 / 4095`. -/
theorem bitQuantStep_one_twelve : bitQuantStep 1 12 = 1 / 4095 := by
  rw [bitQuantStep_def]; norm_num

/-- Concrete 8-bit DAC scalar quantization error bound on unit span: `|Q(x) - x| ≤ 1 / 510`. -/
theorem abs_uniformQuantize_eightBit_sub_le (x : ℝ) :
    |uniformQuantize (bitQuantStep 1 8) x - x| ≤ 1 / 510 := by
  calc |uniformQuantize (bitQuantStep 1 8) x - x|
      ≤ bitQuantStep 1 8 / 2 :=
        abs_uniformQuantize_sub_le (bitQuantStep_pos zero_lt_one (by omega : 1 ≤ 8)) x
    _ = 1 / 510 := by rw [bitQuantStep_one_eight]; norm_num

/-- Concrete 12-bit ADC scalar quantization error bound on unit span: `|Q(x) - x| ≤ 1 / 8190`. -/
theorem abs_uniformQuantize_twelveBit_sub_le (x : ℝ) :
    |uniformQuantize (bitQuantStep 1 12) x - x| ≤ 1 / 8190 := by
  calc |uniformQuantize (bitQuantStep 1 12) x - x|
      ≤ bitQuantStep 1 12 / 2 :=
        abs_uniformQuantize_sub_le (bitQuantStep_pos zero_lt_one (by omega : 1 ≤ 12)) x
    _ = 1 / 8190 := by rw [bitQuantStep_one_twelve]; norm_num

/-- Concrete 8-bit DAC affine range-normalized error bound over `[a, b]` (`a < b`). -/
theorem abs_affineUniformQuantize_eightBit_sub_le {a b : ℝ} (hab : a < b) (x : ℝ) :
    |affineUniformQuantize a b (bitQuantStep 1 8) x - x| ≤ (b - a) / 510 := by
  calc |affineUniformQuantize a b (bitQuantStep 1 8) x - x|
      ≤ (b - a) / (2 * ((2 : ℝ) ^ 8 - 1)) :=
        abs_affineUniformQuantize_bitQuantStep_sub_le hab (by omega : 1 ≤ 8) x
    _ = (b - a) / 510 := by norm_num

/-- Concrete 12-bit ADC affine range-normalized error bound over `[a, b]` (`a < b`). -/
theorem abs_affineUniformQuantize_twelveBit_sub_le {a b : ℝ} (hab : a < b) (x : ℝ) :
    |affineUniformQuantize a b (bitQuantStep 1 12) x - x| ≤ (b - a) / 8190 := by
  calc |affineUniformQuantize a b (bitQuantStep 1 12) x - x|
      ≤ (b - a) / (2 * ((2 : ℝ) ^ 12 - 1)) :=
        abs_affineUniformQuantize_bitQuantStep_sub_le hab (by omega : 1 ≤ 12) x
    _ = (b - a) / 8190 := by norm_num

end ConcreteWitnesses

end FloatingPoint
