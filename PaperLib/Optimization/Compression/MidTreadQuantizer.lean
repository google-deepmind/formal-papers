/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Uniform Asymmetric Mid-Tread Scalar and Vector Quantizers

This module develops scalar and Euclidean vector uniform asymmetric mid-tread quantization
operators and rounding-error bounds under standard Lean axioms inside `namespace Optimization`:

- **Scalar and vector mid-tread quantizers**: `Optimization.midTreadQuant`
  ($q_\Delta(x) = \Delta \lfloor x / \Delta \rfloor$) and its componentwise Euclidean lifting
  `Optimization.midTreadQuantVec` on `EuclideanSpace ℝ ι`, together with `_def` and `@[simp]` API
  lemmas (`Optimization.midTreadQuant_zero`, `Optimization.midTreadQuantVec_apply`,
  `Optimization.midTreadQuantVec_zero`, `Optimization.midTreadQuant_int_mul`,
  `Optimization.midTreadQuant_idem`), scaling equivariance, monotonicity, and cell membership.
- **Scalar half-open residual bounds**: `Optimization.midTreadQuant_le`,
  `Optimization.lt_midTreadQuant_add`, `Optimization.sub_midTreadQuant_nonneg`,
  `Optimization.sub_midTreadQuant_lt`, `Optimization.abs_sub_midTreadQuant_lt`, and
  `Optimization.abs_sub_midTreadQuant_le` for `0 < Δ`.
- **Euclidean vector and finite-average error bounds**: `Optimization.norm_sub_midTreadQuantVec_le`,
  `Optimization.norm_sub_midTreadQuantVec_lt`,
  `Optimization.norm_finset_avg_midTreadQuantVec_sub_le`, and
  `Optimization.norm_perturbed_finset_avg_midTreadQuantVec_sub_le` (plus strict nonempty-index
  variants).
- **Non-vacuity and sharpness witnesses**: exact half-grid evaluations and asymptotic tightness of
  $\sqrt{2}\,\Delta$ and $2\sqrt{2}\,\Delta$ on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Optimization.midTreadQuant`, `Optimization.midTreadQuant_def`,
  `Optimization.midTreadQuant_zero`, `Optimization.midTreadQuant_int_mul`,
  `Optimization.midTreadQuant_idem`, `Optimization.monotone_midTreadQuant`
- `Optimization.midTreadQuantVec`, `Optimization.midTreadQuantVec_def`,
  `Optimization.midTreadQuantVec_apply`, `Optimization.midTreadQuantVec_zero`,
  `Optimization.midTreadQuantVec_idem`
- `Optimization.midTreadQuant_le`, `Optimization.lt_midTreadQuant_add`,
  `Optimization.sub_midTreadQuant_nonneg`, `Optimization.sub_midTreadQuant_lt`,
  `Optimization.abs_sub_midTreadQuant_le`
- `Optimization.norm_sub_midTreadQuantVec_le`, `Optimization.norm_sub_midTreadQuantVec_lt`,
  `Optimization.norm_finset_avg_midTreadQuantVec_sub_le`,
  `Optimization.norm_perturbed_finset_avg_midTreadQuantVec_sub_le`
- `Optimization.norm_sub_midTreadQuantVec_half_step_fin2`,
  `Optimization.exists_norm_perturbed_finset_avg_gt_fin2`

## References

* Ruochen Wu, Xu Du, Mohammadreza Doostmohammadian, Karl H. Johansson, Apostolos I. Rikos,
  *Distributed Optimization with Nesterov Momentum and Finite-Time Quantized Averaging over
  Directed Networks: Extended Version*, arXiv:2604.16906 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace Optimization

/-! ### Scalar and vector mid-tread quantizer definitions and invariants -/

section DefinitionsAndInvariants

/-- Scalar uniform asymmetric mid-tread quantizer with resolution `Δ`: maps `x : ℝ` to
`Δ * ⌊x / Δ⌋`. At `Δ = 0`, division and multiplication totalization yields `0`. -/
noncomputable def midTreadQuant (Δ x : ℝ) : ℝ :=
  Δ * (Int.floor (x / Δ) : ℝ)

/-- Definitional expansion of `Optimization.midTreadQuant`. -/
theorem midTreadQuant_def (Δ x : ℝ) :
    midTreadQuant Δ x = Δ * (Int.floor (x / Δ) : ℝ) := by
  rfl

/-- Componentwise uniform asymmetric mid-tread quantizer on `EuclideanSpace ℝ ι`. -/
noncomputable def midTreadQuantVec {ι : Type*} (Δ : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun r ↦ midTreadQuant Δ (x r))

/-- Definitional expansion of `Optimization.midTreadQuantVec`. -/
theorem midTreadQuantVec_def {ι : Type*} (Δ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    midTreadQuantVec Δ x = WithLp.toLp 2 (fun r ↦ midTreadQuant Δ (x r)) := by
  rfl

/-- Coordinate projection of `Optimization.midTreadQuantVec`. -/
@[simp, grind =]
theorem midTreadQuantVec_apply {ι : Type*} (Δ : ℝ)
    (x : EuclideanSpace ℝ ι) (r : ι) :
    midTreadQuantVec Δ x r = midTreadQuant Δ (x r) := by
  rfl

/-- Zero is a fixed point of `Optimization.midTreadQuant` for every resolution `Δ`. -/
@[simp, grind =]
theorem midTreadQuant_zero (Δ : ℝ) : midTreadQuant Δ 0 = 0 := by
  rw [midTreadQuant_def, zero_div, Int.floor_zero, Int.cast_zero, mul_zero]

/-- Zero resolution collapses `Optimization.midTreadQuant 0 x` to `0`. -/
@[simp, grind =]
theorem midTreadQuant_zero_step (x : ℝ) : midTreadQuant 0 x = 0 := by
  rw [midTreadQuant_def, zero_mul]

/-- The zero vector is a fixed point of `Optimization.midTreadQuantVec`. -/
@[simp, grind =]
theorem midTreadQuantVec_zero {ι : Type*} (Δ : ℝ) :
    midTreadQuantVec Δ (0 : EuclideanSpace ℝ ι) = 0 := by
  ext r
  simp

/-- Zero resolution collapses `Optimization.midTreadQuantVec 0 x` to `0`. -/
@[simp, grind =]
theorem midTreadQuantVec_zero_step {ι : Type*}
    (x : EuclideanSpace ℝ ι) :
    midTreadQuantVec 0 x = 0 := by
  ext r
  simp

/-- Positive or negative scaling equivariance:
`midTreadQuant (c * Δ) (c * x) = c * midTreadQuant Δ x`. -/
theorem midTreadQuant_scale (c Δ x : ℝ) :
    midTreadQuant (c * Δ) (c * x) = c * midTreadQuant Δ x := by
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [midTreadQuant_def, midTreadQuant_def, mul_div_mul_left _ _ hc, mul_assoc]

/-- Grid-translation equivariance: adding an integer multiple `(m : ℝ) * Δ` shifts the quantized
value by `(m : ℝ) * Δ` whenever `Δ ≠ 0`. -/
theorem midTreadQuant_add_int_mul {Δ : ℝ} (hΔ : Δ ≠ 0) (x : ℝ) (m : ℤ) :
    midTreadQuant Δ (x + (m : ℝ) * Δ) = midTreadQuant Δ x + (m : ℝ) * Δ := by
  rw [midTreadQuant_def, midTreadQuant_def, add_div, mul_div_cancel_right₀ _ hΔ,
    Int.floor_add_intCast, Int.cast_add]
  ring

/-- Every integer grid multiple `(m : ℝ) * Δ` is a fixed point of `midTreadQuant Δ` for
`Δ ≠ 0`. -/
@[simp, grind =]
theorem midTreadQuant_int_mul {Δ : ℝ} (hΔ : Δ ≠ 0) (m : ℤ) :
    midTreadQuant Δ ((m : ℝ) * Δ) = (m : ℝ) * Δ := by
  have h := midTreadQuant_add_int_mul hΔ 0 m
  simpa using h

/-- Idempotence of `Optimization.midTreadQuant` for every nonzero resolution `Δ ≠ 0`. -/
@[simp, grind =]
theorem midTreadQuant_idem {Δ : ℝ} (hΔ : Δ ≠ 0) (x : ℝ) :
    midTreadQuant Δ (midTreadQuant Δ x) = midTreadQuant Δ x := by
  rw [midTreadQuant_def, midTreadQuant_def, mul_div_cancel_left₀ _ hΔ, Int.floor_intCast]

/-- Idempotence of `Optimization.midTreadQuantVec` for every nonzero resolution `Δ ≠ 0`. -/
@[simp, grind =]
theorem midTreadQuantVec_idem {ι : Type*} {Δ : ℝ} (hΔ : Δ ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    midTreadQuantVec Δ (midTreadQuantVec Δ x) = midTreadQuantVec Δ x := by
  ext r
  simp [hΔ]

/-- Every integer grid vector `(m r : ℝ) * Δ` is a fixed point of `midTreadQuantVec Δ` for
`Δ ≠ 0`. -/
@[simp]
theorem midTreadQuantVec_int_mul {ι : Type*} {Δ : ℝ} (hΔ : Δ ≠ 0)
    (m : ι → ℤ) :
    midTreadQuantVec Δ (WithLp.toLp 2 (fun r ↦ (m r : ℝ) * Δ)) =
      WithLp.toLp 2 (fun r ↦ (m r : ℝ) * Δ) := by
  ext r
  simp [hΔ]

/-- Monotonicity of `Optimization.midTreadQuant Δ` for every nonnegative resolution `0 ≤ Δ`. -/
theorem monotone_midTreadQuant {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Monotone (midTreadQuant Δ) := by
  intro x y hxy
  rw [midTreadQuant_def, midTreadQuant_def]
  exact mul_le_mul_of_nonneg_left
    (Int.cast_le.mpr (Int.floor_mono (div_le_div_of_nonneg_right hxy hΔ))) hΔ

/-- Exact quantization cell characterization: for `0 < Δ`, `midTreadQuant Δ x = m * Δ` if and
only if `x` lies in the half-open cell `[m * Δ, (m + 1) * Δ)`. -/
theorem midTreadQuant_eq_int_mul_iff {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) (m : ℤ) :
    midTreadQuant Δ x = (m : ℝ) * Δ ↔
      (m : ℝ) * Δ ≤ x ∧ x < ((m : ℝ) + 1) * Δ := by
  rw [midTreadQuant_def, mul_comm Δ, mul_left_inj' hΔ.ne', Int.cast_inj, Int.floor_eq_iff,
    le_div_iff₀ hΔ, div_lt_iff₀ hΔ]

end DefinitionsAndInvariants

/-! ### Scalar half-open residual bounds -/

section ScalarBounds

/-- Lower cell bound: `midTreadQuant Δ x ≤ x` whenever `0 < Δ`. -/
theorem midTreadQuant_le {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    midTreadQuant Δ x ≤ x := by
  rw [midTreadQuant_def, mul_comm]
  exact (le_div_iff₀ hΔ).mp (Int.floor_le (x / Δ))

/-- Strict upper cell bound: `x < midTreadQuant Δ x + Δ` whenever `0 < Δ`. -/
theorem lt_midTreadQuant_add {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    x < midTreadQuant Δ x + Δ := by
  rw [midTreadQuant_def]
  have hlt : x < ((Int.floor (x / Δ) : ℝ) + 1) * Δ :=
    (div_lt_iff₀ hΔ).mp (Int.lt_floor_add_one (x / Δ))
  linarith

/-- Nonnegativity of the scalar quantization residual `x - midTreadQuant Δ x` for `0 < Δ`. -/
theorem sub_midTreadQuant_nonneg {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    0 ≤ x - midTreadQuant Δ x :=
  sub_nonneg.mpr (midTreadQuant_le hΔ x)

/-- Strict upper bound `x - midTreadQuant Δ x < Δ` on the scalar quantization residual for
`0 < Δ`. -/
theorem sub_midTreadQuant_lt {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    x - midTreadQuant Δ x < Δ :=
  sub_lt_iff_lt_add'.mpr (lt_midTreadQuant_add hΔ x)

/-- Strict absolute scalar quantization error bound `|x - midTreadQuant Δ x| < Δ` for `0 < Δ`. -/
theorem abs_sub_midTreadQuant_lt {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    |x - midTreadQuant Δ x| < Δ :=
  abs_lt.mpr ⟨by linarith [sub_midTreadQuant_nonneg hΔ x], sub_midTreadQuant_lt hΔ x⟩

/-- Non-strict absolute scalar quantization error bound `|x - midTreadQuant Δ x| ≤ Δ` for
`0 < Δ`. -/
theorem abs_sub_midTreadQuant_le {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    |x - midTreadQuant Δ x| ≤ Δ :=
  (abs_sub_midTreadQuant_lt hΔ x).le

end ScalarBounds

/-! ### Euclidean vector and finite-average quantization bounds -/

section EuclideanBounds

private lemma norm_le_sqrt_card_mul_of_abs_le {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 ≤ c) (hv : ∀ r, |v r| ≤ c) :
    ‖v‖ ≤ Real.sqrt (Fintype.card ι) * c := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ r : ι, ‖v r‖ ^ 2 ≤ (Fintype.card ι : ℝ) * c ^ 2 := by
    calc ∑ r : ι, ‖v r‖ ^ 2
        ≤ ∑ _r : ι, c ^ 2 := Finset.sum_le_sum fun r _ ↦ by
          rw [Real.norm_eq_abs]
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hc] using hv r)
      _ = (Fintype.card ι : ℝ) * c ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc Real.sqrt (∑ r : ι, ‖v r‖ ^ 2)
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * c ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card ι) * c := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hc]

private lemma norm_lt_sqrt_card_mul_of_abs_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 < c) (hv : ∀ r, |v r| < c) :
    ‖v‖ < Real.sqrt (Fintype.card ι) * c := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ r : ι, ‖v r‖ ^ 2 < (Fintype.card ι : ℝ) * c ^ 2 := by
    calc ∑ r : ι, ‖v r‖ ^ 2
        < ∑ _r : ι, c ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          fun r _ ↦ by
            rw [Real.norm_eq_abs]
            exact sq_lt_sq.mpr (by simpa [abs_of_pos hc] using hv r)
      _ = (Fintype.card ι : ℝ) * c ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc Real.sqrt (∑ r : ι, ‖v r‖ ^ 2)
      < Real.sqrt ((Fintype.card ι : ℝ) * c ^ 2) :=
        Real.sqrt_lt_sqrt (Finset.sum_nonneg fun r _ ↦ sq_nonneg _) hsum
    _ = Real.sqrt (Fintype.card ι) * c := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hc.le]

private lemma piLp_sum_apply {ι V : Type*}
    (s : Finset V) (f : V → EuclideanSpace ℝ ι) (r : ι) :
    (∑ j ∈ s, f j) r = ∑ j ∈ s, f j r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, PiLp.add_apply, ih]

private lemma abs_finset_avg_midTreadQuantVec_sub_coord_lt {ι : Type*}
    {V : Type*} [Fintype V] [Nonempty V] {Δ : ℝ} (hΔ : 0 < Δ)
    (z : V → EuclideanSpace ℝ ι) (r : ι) :
    |(((1 : ℝ) / Fintype.card V) • ∑ j : V, midTreadQuantVec Δ (z j) -
        ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j) r| < Δ := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcoord :
      (((1 : ℝ) / Fintype.card V) • ∑ j : V, midTreadQuantVec Δ (z j) -
          ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j) r =
        ((1 : ℝ) / Fintype.card V) *
          ∑ j : V, (midTreadQuant Δ (z j r) - z j r) := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply,
      midTreadQuantVec_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [hcoord, abs_mul, abs_of_pos (one_div_pos.mpr hn)]
  have hsum :
      |∑ j : V, (midTreadQuant Δ (z j r) - z j r)| < (Fintype.card V : ℝ) * Δ := by
    calc |∑ j : V, (midTreadQuant Δ (z j r) - z j r)|
        ≤ ∑ j : V, |midTreadQuant Δ (z j r) - z j r| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _j : V, Δ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ by
          rw [abs_sub_comm]
          exact abs_sub_midTreadQuant_lt hΔ (z j r)
      _ = (Fintype.card V : ℝ) * Δ := by simp [Finset.sum_const, nsmul_eq_mul]
  calc ((1 : ℝ) / Fintype.card V) * |∑ j : V, (midTreadQuant Δ (z j r) - z j r)|
      < ((1 : ℝ) / Fintype.card V) * ((Fintype.card V : ℝ) * Δ) :=
        mul_lt_mul_of_pos_left hsum (one_div_pos.mpr hn)
    _ = Δ := by field_simp [hn.ne']

private lemma abs_perturbed_finset_avg_midTreadQuantVec_sub_coord_lt {ι : Type*}
    {V : Type*} [Fintype V] [Nonempty V] {Δ : ℝ} (hΔ : 0 < Δ)
    (z : V → EuclideanSpace ℝ ι) (x ρ : EuclideanSpace ℝ ι)
    (hx : x = ((1 : ℝ) / Fintype.card V) • ∑ j : V, midTreadQuantVec Δ (z j) - ρ)
    (hρ : ∀ r, |ρ r| ≤ Δ) (r : ι) :
    |(x - ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j) r| < 2 * Δ := by
  have havg := abs_finset_avg_midTreadQuantVec_sub_coord_lt hΔ z r
  have hsub :
      (x - ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j) r =
        (((1 : ℝ) / Fintype.card V) • ∑ j : V, midTreadQuantVec Δ (z j) -
          ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j) r - ρ r := by
    subst hx
    simp only [PiLp.sub_apply]
    ring
  rw [hsub]
  calc |(((1 : ℝ) / Fintype.card V) • ∑ j : V, midTreadQuantVec Δ (z j) -
          ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j) r - ρ r|
      ≤ |(((1 : ℝ) / Fintype.card V) • ∑ j : V, midTreadQuantVec Δ (z j) -
          ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j) r| + |ρ r| := abs_sub _ _
    _ < Δ + Δ := add_lt_add_of_lt_of_le havg (hρ r)
    _ = 2 * Δ := by ring

/-- Euclidean (`ℓ²`) error bound for `Optimization.midTreadQuantVec`:
`‖x - midTreadQuantVec Δ x‖ ≤ √(Fintype.card ι) * Δ` whenever `0 < Δ`. -/
theorem norm_sub_midTreadQuantVec_le {ι : Type*} [Fintype ι] {Δ : ℝ} (hΔ : 0 < Δ)
    (x : EuclideanSpace ℝ ι) :
    ‖x - midTreadQuantVec Δ x‖ ≤ Real.sqrt (Fintype.card ι) * Δ :=
  norm_le_sqrt_card_mul_of_abs_le (x - midTreadQuantVec Δ x) hΔ.le fun r ↦ by
    simpa [PiLp.sub_apply] using abs_sub_midTreadQuant_le hΔ (x r)

/-- Strict Euclidean (`ℓ²`) error bound for `Optimization.midTreadQuantVec` over nonempty index
sets: `‖x - midTreadQuantVec Δ x‖ < √(Fintype.card ι) * Δ` whenever `0 < Δ`. -/
theorem norm_sub_midTreadQuantVec_lt {ι : Type*} [Fintype ι] [Nonempty ι] {Δ : ℝ}
    (hΔ : 0 < Δ) (x : EuclideanSpace ℝ ι) :
    ‖x - midTreadQuantVec Δ x‖ < Real.sqrt (Fintype.card ι) * Δ :=
  norm_lt_sqrt_card_mul_of_abs_lt (x - midTreadQuantVec Δ x) hΔ fun r ↦ by
    simpa [PiLp.sub_apply] using abs_sub_midTreadQuant_lt hΔ (x r)

/-- Euclidean (`ℓ²`) error bound between the empirical average of quantized vectors and the
empirical average of unquantized vectors over a nonempty finite index set `V`. -/
theorem norm_finset_avg_midTreadQuantVec_sub_le {ι : Type*} [Fintype ι]
    {V : Type*} [Fintype V] [Nonempty V] {Δ : ℝ} (hΔ : 0 < Δ)
    (z : V → EuclideanSpace ℝ ι) :
    ‖((1 : ℝ) / Fintype.card V) • ∑ j : V, midTreadQuantVec Δ (z j) -
        ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j‖ ≤
      Real.sqrt (Fintype.card ι) * Δ :=
  norm_le_sqrt_card_mul_of_abs_le _ hΔ.le fun r ↦
    (abs_finset_avg_midTreadQuantVec_sub_coord_lt hΔ z r).le

/-- Strict Euclidean (`ℓ²`) error bound between the empirical average of quantized vectors and
the empirical average of unquantized vectors when both `ι` and `V` are nonempty. -/
theorem norm_finset_avg_midTreadQuantVec_sub_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    {V : Type*} [Fintype V] [Nonempty V] {Δ : ℝ} (hΔ : 0 < Δ)
    (z : V → EuclideanSpace ℝ ι) :
    ‖((1 : ℝ) / Fintype.card V) • ∑ j : V, midTreadQuantVec Δ (z j) -
        ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j‖ <
      Real.sqrt (Fintype.card ι) * Δ :=
  norm_lt_sqrt_card_mul_of_abs_lt _ hΔ fun r ↦
    abs_finset_avg_midTreadQuantVec_sub_coord_lt hΔ z r

/-- Euclidean (`ℓ²`) error bound for a consensus-perturbed quantized average: if
`x = (1 / |V|) • ∑ j, midTreadQuantVec Δ (z j) - ρ` with coordinatewise consensus error
`|ρ r| ≤ Δ`, then `‖x - (1 / |V|) • ∑ j, z j‖ ≤ 2 * √(Fintype.card ι) * Δ`. -/
theorem norm_perturbed_finset_avg_midTreadQuantVec_sub_le {ι : Type*} [Fintype ι]
    {V : Type*} [Fintype V] [Nonempty V] {Δ : ℝ} (hΔ : 0 < Δ)
    (z : V → EuclideanSpace ℝ ι) (x ρ : EuclideanSpace ℝ ι)
    (hx : x = ((1 : ℝ) / Fintype.card V) • ∑ j : V, midTreadQuantVec Δ (z j) - ρ)
    (hρ : ∀ r, |ρ r| ≤ Δ) :
    ‖x - ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j‖ ≤
      2 * Real.sqrt (Fintype.card ι) * Δ := by
  have hle :
      ‖x - ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j‖ ≤
        Real.sqrt (Fintype.card ι) * (2 * Δ) :=
    norm_le_sqrt_card_mul_of_abs_le _ (by positivity) fun r ↦
      (abs_perturbed_finset_avg_midTreadQuantVec_sub_coord_lt hΔ z x ρ hx hρ r).le
  linarith

/-- Strict Euclidean (`ℓ²`) error bound for a consensus-perturbed quantized average over
nonempty coordinate index sets `ι`:
`‖x - (1 / |V|) • ∑ j, z j‖ < 2 * √(Fintype.card ι) * Δ`. -/
theorem norm_perturbed_finset_avg_midTreadQuantVec_sub_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    {V : Type*} [Fintype V] [Nonempty V] {Δ : ℝ} (hΔ : 0 < Δ)
    (z : V → EuclideanSpace ℝ ι) (x ρ : EuclideanSpace ℝ ι)
    (hx : x = ((1 : ℝ) / Fintype.card V) • ∑ j : V, midTreadQuantVec Δ (z j) - ρ)
    (hρ : ∀ r, |ρ r| ≤ Δ) :
    ‖x - ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j‖ <
      2 * Real.sqrt (Fintype.card ι) * Δ := by
  have hlt :
      ‖x - ((1 : ℝ) / Fintype.card V) • ∑ j : V, z j‖ <
        Real.sqrt (Fintype.card ι) * (2 * Δ) :=
    norm_lt_sqrt_card_mul_of_abs_lt _ (by positivity) fun r ↦
      abs_perturbed_finset_avg_midTreadQuantVec_sub_coord_lt hΔ z x ρ hx hρ r
  linarith

end EuclideanBounds

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma midTreadQuantVec_const_sub_eq_zero {ι : Type*}
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ0 : 0 < δ) (hδΔ : δ ≤ Δ) :
    midTreadQuantVec Δ (WithLp.toLp 2 (fun _ : ι ↦ Δ - δ)) = 0 := by
  ext r
  have hfl : Int.floor ((Δ - δ) / Δ) = 0 := by
    rw [Int.floor_eq_iff, le_div_iff₀ hΔ, div_lt_iff₀ hΔ, Int.cast_zero, zero_mul,
      zero_add, one_mul]
    exact ⟨by linarith, by linarith⟩
  simp [midTreadQuant_def, hfl]

private lemma sqrt_two_mul_lt {δ : ℝ} (hδ : 0 < δ) : Real.sqrt 2 * δ < 2 * δ := by
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact mul_lt_mul_of_pos_right hsqrt2 hδ

/-- Exact evaluation of `Optimization.midTreadQuant` at the half-grid point `Δ / 2` for
`0 < Δ`. -/
theorem midTreadQuant_half_step {Δ : ℝ} (hΔ : 0 < Δ) :
    midTreadQuant Δ (Δ / 2) = 0 := by
  have hfl : Int.floor ((Δ / 2) / Δ) = 0 := by
    rw [Int.floor_eq_iff, le_div_iff₀ hΔ, div_lt_iff₀ hΔ]
    constructor <;> linarith
  rw [midTreadQuant_def, hfl, Int.cast_zero, mul_zero]

/-- Exact Euclidean error norm at the half-grid diagonal vector `(Δ / 2, Δ / 2)` in
`EuclideanSpace ℝ (Fin 2)` for `0 < Δ`. -/
theorem norm_sub_midTreadQuantVec_half_step_fin2 {Δ : ℝ} (hΔ : 0 < Δ) :
    ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ Δ / 2) -
        midTreadQuantVec Δ (WithLp.toLp 2 (fun _ : Fin 2 ↦ Δ / 2))‖ =
      Real.sqrt 2 * (Δ / 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [PiLp.sub_apply, midTreadQuantVec_apply, midTreadQuant_half_step hΔ, sub_zero,
    Real.norm_eq_abs, abs_of_pos (half_pos hΔ)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (half_pos hΔ).le]

/-- Exact consensus-perturbed error norm `(3 / 2) * √2 * Δ` in `EuclideanSpace ℝ (Fin 2)` when
both nodes hold `(Δ / 2, Δ / 2)` and the consensus residual is `(Δ, Δ)`. -/
theorem norm_perturbed_avg_half_step_fin2 {Δ : ℝ} (hΔ : 0 < Δ) :
    ‖(((1 : ℝ) / Fintype.card (Fin 2)) •
          ∑ _j : Fin 2, midTreadQuantVec Δ (WithLp.toLp 2 (fun _ : Fin 2 ↦ Δ / 2)) -
        WithLp.toLp 2 (fun _ : Fin 2 ↦ Δ)) -
      ((1 : ℝ) / Fintype.card (Fin 2)) •
        ∑ _j : Fin 2, WithLp.toLp 2 (fun _ : Fin 2 ↦ Δ / 2)‖ =
      (3 / 2) * Real.sqrt 2 * Δ := by
  have hq : midTreadQuantVec Δ (WithLp.toLp 2 (fun _ : Fin 2 ↦ Δ / 2)) = 0 := by
    ext r
    simp [midTreadQuant_half_step hΔ]
  rw [hq, Finset.sum_const_zero, smul_zero, zero_sub, EuclideanSpace.norm_eq]
  have hcoord : ∀ r : Fin 2,
      ‖(-WithLp.toLp 2 (fun _ : Fin 2 ↦ Δ) -
          ((1 : ℝ) / Fintype.card (Fin 2)) •
            ∑ _j : Fin 2, WithLp.toLp 2 (fun _ : Fin 2 ↦ Δ / 2)) r‖ =
        (3 / 2) * Δ := by
    intro r
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show -Δ - (1 : ℝ) / 2 * (2 * (Δ / 2)) = -((3 / 2) * Δ) by ring,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  rw [Finset.sum_congr rfl fun r _ ↦ by rw [hcoord r]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq (by positivity : 0 ≤ (3 / 2) * Δ)]
  ring

/-- Asymptotic sharpness of `√2 * Δ` in `EuclideanSpace ℝ (Fin 2)`: for every `0 < Δ` and
`0 < ε`, there exists `x` whose quantization error norm exceeds `√2 * Δ - ε`. -/
theorem exists_norm_sub_midTreadQuantVec_gt_fin2 {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      Real.sqrt 2 * Δ - ε < ‖x - midTreadQuantVec Δ x‖ := by
  obtain ⟨δ, hδ_pos, hδ_le_half, hδ_le_eps⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ Δ / 2 ∧ δ ≤ ε / 2 :=
    ⟨min (Δ / 2) (ε / 2), lt_min (half_pos hΔ) (half_pos hε),
      min_le_left _ _, min_le_right _ _⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ Δ - δ)
  have hq : midTreadQuantVec Δ x = 0 :=
    midTreadQuantVec_const_sub_eq_zero hΔ hδ_pos (by linarith)
  refine ⟨x, ?_⟩
  rw [hq, sub_zero, EuclideanSpace.norm_eq]
  have hpos : 0 < Δ - δ := by linarith
  have hcoord : ∀ r : Fin 2, ‖x r‖ = Δ - δ := fun r ↦ by
    simp [x, Real.norm_eq_abs, abs_of_pos hpos]
  rw [Finset.sum_congr rfl fun r _ ↦ by rw [hcoord r]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hpos.le]
  have hmul := sqrt_two_mul_lt hδ_pos
  linarith

/-- Asymptotic sharpness of the `2 * √2 * Δ` consensus-perturbed bound in
`EuclideanSpace ℝ (Fin 2)`: for every `0 < Δ` and `0 < ε`, there exist node vectors
`z : Fin 2 → EuclideanSpace ℝ (Fin 2)` and a perturbation `ρ` with `∀ r, |ρ r| ≤ Δ` such that
`2 * √2 * Δ - ε < ‖x - (1 / 2) • ∑ j, z j‖`. -/
theorem exists_norm_perturbed_finset_avg_gt_fin2 {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) :
    ∃ (z : Fin 2 → EuclideanSpace ℝ (Fin 2)) (x ρ : EuclideanSpace ℝ (Fin 2)),
      x = ((1 : ℝ) / Fintype.card (Fin 2)) • ∑ j : Fin 2, midTreadQuantVec Δ (z j) - ρ ∧
        (∀ r, |ρ r| ≤ Δ) ∧
        2 * Real.sqrt 2 * Δ - ε <
          ‖x - ((1 : ℝ) / Fintype.card (Fin 2)) • ∑ j : Fin 2, z j‖ := by
  obtain ⟨δ, hδ_pos, hδ_le_half, hδ_le_eps⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ Δ / 2 ∧ δ ≤ ε / 2 :=
    ⟨min (Δ / 2) (ε / 2), lt_min (half_pos hΔ) (half_pos hε),
      min_le_left _ _, min_le_right _ _⟩
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ Δ - δ)
  let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ u
  let ρ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ Δ)
  let x : EuclideanSpace ℝ (Fin 2) :=
    ((1 : ℝ) / Fintype.card (Fin 2)) • ∑ j : Fin 2, midTreadQuantVec Δ (z j) - ρ
  have hqu : midTreadQuantVec Δ u = 0 :=
    midTreadQuantVec_const_sub_eq_zero hΔ hδ_pos (by linarith)
  refine ⟨z, x, ρ, rfl, fun r ↦ ?_, ?_⟩
  · simp [ρ, abs_of_pos hΔ]
  · have hx_eq : x = -ρ := by
      simp [x, z, hqu]
    have hz_eq : ((1 : ℝ) / Fintype.card (Fin 2)) • ∑ j : Fin 2, z j = u := by
      ext r
      simp only [z, u, PiLp.smul_apply, smul_eq_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hx_eq, hz_eq, EuclideanSpace.norm_eq]
    have hpos : 0 < 2 * Δ - δ := by linarith
    have hcoord : ∀ r : Fin 2, ‖(-ρ - u) r‖ = 2 * Δ - δ := by
      intro r
      simp only [ρ, u, PiLp.sub_apply, PiLp.neg_apply]
      rw [show -Δ - (Δ - δ) = -(2 * Δ - δ) by ring, Real.norm_eq_abs, abs_neg,
        abs_of_pos hpos]
    rw [Finset.sum_congr rfl fun r _ ↦ by rw [hcoord r]]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hpos.le]
    have hmul := sqrt_two_mul_lt hδ_pos
    linarith

end Witnesses

end Optimization

end
