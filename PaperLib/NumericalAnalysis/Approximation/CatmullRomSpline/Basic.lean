module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tension-Parameterized Cubic Catmull–Rom Splines

This module develops the algebraic and differential foundations of tension-parameterized cubic
Catmull–Rom splines over general rings, fields, and normed vector spaces under standard Lean
axioms.

## Main declarations

* `NumericalAnalysis.cubicPowerBasisVec`: the cubic monomial power-basis vector
  `fun i : Fin 4 ↦ t ^ (i : ℕ)`, together with pointwise evaluation, tuple form, and
  interpolation uniqueness (`NumericalAnalysis.cubicPowerBasisVec_sum_eq_zero_of_eval`,
  `NumericalAnalysis.cubicPowerBasisVec_sum_eq_iff`) over characteristic-zero fields.
* `NumericalAnalysis.cubicBezierMatrix`: the `4 × 4` cubic Bézier monomial basis matrix over an
  arbitrary ring.
* `NumericalAnalysis.catmullRomDoubleMatrix` and `NumericalAnalysis.catmullRomMatrix`: the `4 × 4`
  tension-parameterized Catmull–Rom characteristic matrix and its unit-tension specialization
  `NumericalAnalysis.catmullRomMatrix_one`.
* `NumericalAnalysis.catmullRom`: tension-parameterized cubic Catmull–Rom spline segment over a
  field `K` and `K`-module `V`, with endpoint interpolation (`NumericalAnalysis.catmullRom_zero`,
  `NumericalAnalysis.catmullRom_one`), zero-tension straight-line segment containment
  (`NumericalAnalysis.catmullRom_zero_tension`,
  `NumericalAnalysis.catmullRom_zero_tension_mem_segment`), derivative formulas
  (`NumericalAnalysis.hasDerivAt_catmullRom`, `NumericalAnalysis.hasDerivAt_catmullRom_zero`,
  `NumericalAnalysis.hasDerivAt_catmullRom_one`), strict monotonicity of endpoint tangent norms
  with respect to nonnegative tension (`NumericalAnalysis.norm_tangent_catmullRom_lt_of_lt`,
  `NumericalAnalysis.norm_tangent_catmullRom_one_lt_of_lt`), and `C¹`-concatenation of adjacent
  segments (`NumericalAnalysis.catmullRom_concat_C1`).
* `NumericalAnalysis.catmullRomWindow` and `NumericalAnalysis.catmullRom_chain_C1`: sliding
  four-point control windows and global `C¹`-smoothness across multi-segment Catmull–Rom spline
  chains.

## References

* Soroosh Tayebi Arasteh, Adam Kalisz, *Conversion Between Cubic Bezier Curves and Catmull-Rom
  Splines*, arXiv:2011.08232 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

open scoped Matrix

/-! ### 1. Cubic Monomial Power Basis -/

section PowerBasis

/-- The cubic monomial power-basis vector `fun i : Fin 4 ↦ t ^ (i : ℕ)`, representing
`[1, t, t^2, t^3]`. -/
@[expose] def cubicPowerBasisVec {R : Type*} [Semiring R] (t : R) : Fin 4 → R :=
  fun i ↦ t ^ (i : ℕ)

/-- Definitional unfolding of `cubicPowerBasisVec`. -/
theorem cubicPowerBasisVec_def {R : Type*} [Semiring R] (t : R) :
    cubicPowerBasisVec t = fun i : Fin 4 ↦ t ^ (i : ℕ) := rfl

/-- Entrywise evaluation of `cubicPowerBasisVec`. -/
@[simp, grind =]
theorem cubicPowerBasisVec_apply {R : Type*} [Semiring R] (t : R) (i : Fin 4) :
    cubicPowerBasisVec t i = t ^ (i : ℕ) := rfl

/-- Explicit tuple representation `![1, t, t^2, t^3]` of `cubicPowerBasisVec`. -/
theorem cubicPowerBasisVec_eq_vec {R : Type*} [Semiring R] (t : R) :
    cubicPowerBasisVec t = ![1, t, t ^ 2, t ^ 3] := by
  ext i
  fin_cases i <;> simp

/-- If a cubic polynomial `∑ i : Fin 4, cubicPowerBasisVec t i • u i` vanishes at `t = 0, 1, 2, 3`
over a characteristic-zero field `K`, then all four vector coefficients `u i` are zero. -/
theorem cubicPowerBasisVec_sum_eq_zero_of_eval {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {u : Fin 4 → V}
    (h0 : ∑ i : Fin 4, cubicPowerBasisVec (0 : K) i • u i = 0)
    (h1 : ∑ i : Fin 4, cubicPowerBasisVec (1 : K) i • u i = 0)
    (h2 : ∑ i : Fin 4, cubicPowerBasisVec (2 : K) i • u i = 0)
    (h3 : ∑ i : Fin 4, cubicPowerBasisVec (3 : K) i • u i = 0) :
    u = 0 := by
  simp only [Fin.sum_univ_four, cubicPowerBasisVec_apply, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, Fin.val_two, zero_smul, add_zero] at h0 h1 h2 h3
  have h0' : u 0 = 0 := by
    simpa [show (⟨3, by decide⟩ : Fin 4).val = 3 from rfl] using h0
  have h1' : u 1 + u 2 + u 3 = 0 := by
    simpa [h0', show (⟨3, by decide⟩ : Fin 4).val = 3 from rfl] using h1
  have h2' : (2 : K) • u 1 + (4 : K) • u 2 + (8 : K) • u 3 = 0 := by
    have hpow2 : (2 : K) ^ (2 : ℕ) = 4 := by norm_num
    have hpow3 : (2 : K) ^ (⟨3, by decide⟩ : Fin 4).val = 8 := by norm_num
    simpa [h0', hpow2, hpow3] using h2
  have h3' : (3 : K) • u 1 + (9 : K) • u 2 + (27 : K) • u 3 = 0 := by
    have hpow2 : (3 : K) ^ (2 : ℕ) = 9 := by norm_num
    have hpow3 : (3 : K) ^ (⟨3, by decide⟩ : Fin 4).val = 27 := by norm_num
    simpa [h0', hpow2, hpow3] using h3
  have e2 : (2 : K) • u 2 + (6 : K) • u 3 = 0 := by
    calc
      (2 : K) • u 2 + (6 : K) • u 3
        = ((2 : K) • u 1 + (4 : K) • u 2 + (8 : K) • u 3) - (2 : K) • (u 1 + u 2 + u 3) := by
            module
      _ = 0 - (2 : K) • 0 := by rw [h2', h1']
      _ = 0 := by simp
  have e3 : (6 : K) • u 2 + (24 : K) • u 3 = 0 := by
    calc
      (6 : K) • u 2 + (24 : K) • u 3
        = ((3 : K) • u 1 + (9 : K) • u 2 + (27 : K) • u 3) - (3 : K) • (u 1 + u 2 + u 3) := by
            module
      _ = 0 - (3 : K) • 0 := by rw [h3', h1']
      _ = 0 := by simp
  have hu3s : (6 : K) • u 3 = 0 := by
    calc
      (6 : K) • u 3
        = ((6 : K) • u 2 + (24 : K) • u 3) - (3 : K) • ((2 : K) • u 2 + (6 : K) • u 3) := by
            module
      _ = 0 - (3 : K) • 0 := by rw [e3, e2]
      _ = 0 := by simp
  have hu3 : u 3 = 0 := (smul_eq_zero.mp hu3s).resolve_left (by norm_num)
  have hu2s : (2 : K) • u 2 = 0 := by simpa [hu3] using e2
  have hu2 : u 2 = 0 := (smul_eq_zero.mp hu2s).resolve_left (by norm_num)
  have hu1 : u 1 = 0 := by simpa [hu2, hu3] using h1'
  ext i
  fin_cases i <;> simp [h0', hu1, hu2, hu3]

/-- Two cubic power-basis expansions over a characteristic-zero field `K` agree for all `t : K`
if and only if their vector coefficient tuples are equal. -/
theorem cubicPowerBasisVec_sum_eq_iff {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (u v : Fin 4 → V) :
    (∀ t : K, ∑ i : Fin 4, cubicPowerBasisVec t i • u i =
      ∑ i : Fin 4, cubicPowerBasisVec t i • v i) ↔ u = v := by
  constructor
  · intro h
    have hdiff : ∀ t : K, ∑ i : Fin 4, cubicPowerBasisVec t i • (u i - v i) = 0 := by
      intro t
      simp_rw [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      exact h t
    have hzero :=
      cubicPowerBasisVec_sum_eq_zero_of_eval (hdiff 0) (hdiff 1) (hdiff 2) (hdiff 3)
    ext i
    exact sub_eq_zero.mp (congrFun hzero i)
  · rintro rfl _
    rfl

end PowerBasis

/-! ### 2. Cubic Bézier and Catmull–Rom Characteristic Matrices -/

section Matrices

/-- The `4 × 4` cubic Bézier monomial power-basis matrix over an arbitrary ring `R`. -/
@[expose] def cubicBezierMatrix (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => (1 : R)
    | 1, 0 => -3 | 1, 1 => 3
    | 2, 0 => 3  | 2, 1 => -6 | 2, 2 => 3
    | 3, 0 => -1 | 3, 1 => 3  | 3, 2 => -3 | 3, 3 => 1
    | _, _ => 0

/-- Definitional unfolding of `cubicBezierMatrix`. -/
theorem cubicBezierMatrix_def (R : Type*) [Ring R] :
    cubicBezierMatrix R = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => (1 : R)
      | 1, 0 => -3 | 1, 1 => 3
      | 2, 0 => 3  | 2, 1 => -6 | 2, 2 => 3
      | 3, 0 => -1 | 3, 1 => 3  | 3, 2 => -3 | 3, 3 => 1
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `cubicBezierMatrix`. -/
@[simp, grind =]
theorem cubicBezierMatrix_apply (R : Type*) [Ring R] (i j : Fin 4) :
    cubicBezierMatrix R i j = match i.val, j.val with
      | 0, 0 => (1 : R)
      | 1, 0 => -3 | 1, 1 => 3
      | 2, 0 => 3  | 2, 1 => -6 | 2, 2 => 3
      | 3, 0 => -1 | 3, 1 => 3  | 3, 2 => -3 | 3, 3 => 1
      | _, _ => 0 := rfl

/-- Twice the cubic Catmull–Rom characteristic matrix with tension `τ` over a ring `R`. -/
@[expose] def catmullRomDoubleMatrix (R : Type*) [Ring R] (τ : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 1 => (2 : R)
    | 1, 0 => -τ    | 1, 2 => τ
    | 2, 0 => 2 * τ | 2, 1 => τ - 6 | 2, 2 => -2 * (τ - 3) | 2, 3 => -τ
    | 3, 0 => -τ    | 3, 1 => 4 - τ | 3, 2 => τ - 4        | 3, 3 => τ
    | _, _ => 0

/-- Definitional unfolding of `catmullRomDoubleMatrix`. -/
theorem catmullRomDoubleMatrix_def (R : Type*) [Ring R] (τ : R) :
    catmullRomDoubleMatrix R τ = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 1 => (2 : R)
      | 1, 0 => -τ    | 1, 2 => τ
      | 2, 0 => 2 * τ | 2, 1 => τ - 6 | 2, 2 => -2 * (τ - 3) | 2, 3 => -τ
      | 3, 0 => -τ    | 3, 1 => 4 - τ | 3, 2 => τ - 4        | 3, 3 => τ
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `catmullRomDoubleMatrix`. -/
@[simp, grind =]
theorem catmullRomDoubleMatrix_apply (R : Type*) [Ring R] (τ : R) (i j : Fin 4) :
    catmullRomDoubleMatrix R τ i j = match i.val, j.val with
      | 0, 1 => (2 : R)
      | 1, 0 => -τ    | 1, 2 => τ
      | 2, 0 => 2 * τ | 2, 1 => τ - 6 | 2, 2 => -2 * (τ - 3) | 2, 3 => -τ
      | 3, 0 => -τ    | 3, 1 => 4 - τ | 3, 2 => τ - 4        | 3, 3 => τ
      | _, _ => 0 := rfl

/-- The `4 × 4` cubic Catmull–Rom characteristic matrix `2⁻¹ • catmullRomDoubleMatrix K τ` with
tension factor `τ` over a field `K`. -/
@[expose] def catmullRomMatrix (K : Type*) [Field K] (τ : K) : Matrix (Fin 4) (Fin 4) K :=
  (2 : K)⁻¹ • catmullRomDoubleMatrix K τ

/-- Definitional unfolding of `catmullRomMatrix`. -/
theorem catmullRomMatrix_def (K : Type*) [Field K] (τ : K) :
    catmullRomMatrix K τ = (2 : K)⁻¹ • catmullRomDoubleMatrix K τ := rfl

/-- Entrywise evaluation of `catmullRomMatrix`. -/
@[simp, grind =]
theorem catmullRomMatrix_apply (K : Type*) [Field K] (τ : K) (i j : Fin 4) :
    catmullRomMatrix K τ i j = (2 : K)⁻¹ * catmullRomDoubleMatrix K τ i j := rfl

/-- Specialization of `catmullRomMatrix` at unit tension `τ = 1`. -/
theorem catmullRomMatrix_one (K : Type*) [Field K] :
    catmullRomMatrix K 1 = (2 : K)⁻¹ • Matrix.of (fun i j ↦ match i.val, j.val with
      | 0, 1 => (2 : K)
      | 1, 0 => -1 | 1, 2 => 1
      | 2, 0 => 2  | 2, 1 => -5 | 2, 2 => 4  | 2, 3 => -1
      | 3, 0 => -1 | 3, 1 => 3  | 3, 2 => -3 | 3, 3 => 1
      | _, _ => 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

end Matrices

/-! ### 3. Cubic Catmull–Rom Spline Segments -/

section CatmullRomSegment

/-- Cubic Catmull–Rom spline segment with tension `τ` and four control points `P' : Fin 4 → V`
evaluated at parameter `t : K`. -/
@[expose] def catmullRom {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (τ : K) (P' : Fin 4 → V) (t : K) : V :=
  ∑ i : Fin 4, cubicPowerBasisVec t i • (∑ j : Fin 4, catmullRomMatrix K τ i j • P' j)

/-- Definitional unfolding of `catmullRom`. -/
theorem catmullRom_def {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (τ : K) (P' : Fin 4 → V) :
    catmullRom τ P' =
      fun t ↦ ∑ i : Fin 4, cubicPowerBasisVec t i •
        (∑ j : Fin 4, catmullRomMatrix K τ i j • P' j) :=
  rfl

/-- Pointwise evaluation of `catmullRom`. -/
theorem catmullRom_apply {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (τ : K) (P' : Fin 4 → V) (t : K) :
    catmullRom τ P' t =
      ∑ i : Fin 4, cubicPowerBasisVec t i •
        (∑ j : Fin 4, catmullRomMatrix K τ i j • P' j) :=
  rfl

/-- Scalar dot-product matrix form of `catmullRom`. -/
theorem catmullRom_eq_dotProduct {K : Type*} [Field K] (τ : K) (P' : Fin 4 → K)
    (t : K) :
    catmullRom τ P' t = dotProduct (cubicPowerBasisVec t) (catmullRomMatrix K τ *ᵥ P') := by
  rw [catmullRom_apply]
  simp only [dotProduct, Matrix.mulVec, smul_eq_mul]

/-- Explicit cubic polynomial expansion of `catmullRom τ P' t` over a characteristic-zero
field `K`. -/
theorem catmullRom_eq_explicit {K : Type*} {V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) (t : K) :
    catmullRom τ P' t =
      P' 1 +
      ((t * τ / 2) • (P' 2 - P' 0)) +
      (t ^ 2 • (τ • P' 0 + ((τ - 6) / 2) • P' 1 + (3 - τ) • P' 2 - (τ / 2) • P' 3)) +
      (t ^ 3 • ((-(τ / 2)) • P' 0 + ((4 - τ) / 2) • P' 1 + ((τ - 4) / 2) • P' 2 +
        (τ / 2) • P' 3)) := by
  rw [catmullRom_apply, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, cubicPowerBasisVec_apply, catmullRomMatrix_apply,
    catmullRomDoubleMatrix_apply, Fin.isValue]
  norm_num
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h0 : -(t * (1 / 2 * τ)) + t ^ 2 * (1 / 2 * (2 * τ)) - t ^ 3 * (1 / 2 * τ) =
      -(t * τ / 2) + t ^ 2 * τ + t ^ 3 * (-(τ / 2)) := by field_simp [h2]; ring
  have h1 : 1 + t ^ 2 * (1 / 2 * (τ - 6)) + t ^ 3 * (1 / 2 * (4 - τ)) =
      1 + t ^ 2 * ((τ - 6) / 2) + t ^ 3 * ((4 - τ) / 2) := by field_simp [h2]
  have h2c : t * (1 / 2 * τ) - t ^ 2 * (1 / 2 * (2 * (τ - 3))) + t ^ 3 * (1 / 2 * (τ - 4)) =
      t * τ / 2 + t ^ 2 * (3 - τ) + t ^ 3 * ((τ - 4) / 2) := by field_simp [h2]; ring
  have h3 : -(t ^ 2 * (1 / 2 * τ)) + t ^ 3 * (1 / 2 * τ) =
      -(t ^ 2 * (τ / 2)) + t ^ 3 * (τ / 2) := by field_simp [h2]
  trans ((-(t * (1 / 2 * τ)) + t ^ 2 * (1 / 2 * (2 * τ)) - t ^ 3 * (1 / 2 * τ)) • P' 0 +
      (1 + t ^ 2 * (1 / 2 * (τ - 6)) + t ^ 3 * (1 / 2 * (4 - τ))) • P' 1 +
      (t * (1 / 2 * τ) - t ^ 2 * (1 / 2 * (2 * (τ - 3))) + t ^ 3 * (1 / 2 * (τ - 4))) • P' 2 +
      (-(t ^ 2 * (1 / 2 * τ)) + t ^ 3 * (1 / 2 * τ)) • P' 3)
  · module
  · rw [h0, h1, h2c, h3]
    module

/-- Endpoint interpolation at `t = 0`: `catmullRom τ P' 0 = P' 1`. -/
@[simp, grind =]
theorem catmullRom_zero {K : Type*} {V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) : catmullRom τ P' 0 = P' 1 := by
  rw [catmullRom_eq_explicit]
  simp

/-- Endpoint interpolation at `t = 1`: `catmullRom τ P' 1 = P' 2`. -/
@[simp, grind =]
theorem catmullRom_one {K : Type*} {V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) : catmullRom τ P' 1 = P' 2 := by
  rw [catmullRom_eq_explicit]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have s0 : -(1 * τ / 2) + τ + -(τ / 2) = 0 := by field_simp [h2]; ring
  have s1 : (1 : K) + (τ - 6) / 2 + (4 - τ) / 2 = 0 := by field_simp [h2]; ring
  have s2 : 1 * τ / 2 + (3 - τ) + (τ - 4) / 2 = 1 := by field_simp [h2]; ring
  have s3 : -(τ / 2) + τ / 2 = 0 := by ring
  calc
    P' 1 + ((1 * τ / 2) • (P' 2 - P' 0)) +
        ((1 : K) ^ 2 • (τ • P' 0 + ((τ - 6) / 2) • P' 1 + (3 - τ) • P' 2 - (τ / 2) • P' 3)) +
        ((1 : K) ^ 3 • ((-(τ / 2)) • P' 0 + ((4 - τ) / 2) • P' 1 + ((τ - 4) / 2) • P' 2 +
          (τ / 2) • P' 3))
      = (-(1 * τ / 2) + τ + -(τ / 2)) • P' 0 + (1 + (τ - 6) / 2 + (4 - τ) / 2) • P' 1 +
          (1 * τ / 2 + (3 - τ) + (τ - 4) / 2) • P' 2 + (-(τ / 2) + τ / 2) • P' 3 := by module
    _ = P' 2 := by rw [s0, s1, s2, s3]; simp

/-- At zero tension `τ = 0`, `catmullRom 0 P' t` reduces to the smoothstep-reparameterized chord
`P' 1 + (3 * t ^ 2 - 2 * t ^ 3) • (P' 2 - P' 1)`. -/
theorem catmullRom_zero_tension {K : Type*} {V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (P' : Fin 4 → V) (t : K) :
    catmullRom 0 P' t = P' 1 + (3 * t ^ 2 - 2 * t ^ 3) • (P' 2 - P' 1) := by
  rw [catmullRom_eq_explicit]
  norm_num
  module

/-- At zero tension `τ = 0`, for `t ∈ [0, 1]`, the real Catmull–Rom curve `catmullRom 0 P' t`
lies in the closed line segment between `P' 1` and `P' 2`. -/
theorem catmullRom_zero_tension_mem_segment {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P' : Fin 4 → V) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    catmullRom (0 : ℝ) P' t ∈ segment ℝ (P' 1) (P' 2) := by
  rw [catmullRom_zero_tension, segment_eq_image]
  refine ⟨3 * t ^ 2 - 2 * t ^ 3, ⟨?_, ?_⟩, ?_⟩
  · have h : 3 * t ^ 2 - 2 * t ^ 3 = t ^ 2 * (3 - 2 * t) := by ring
    rw [h]
    exact mul_nonneg (sq_nonneg t) (by linarith)
  · have h : 1 - (3 * t ^ 2 - 2 * t ^ 3) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    have hnn : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) := mul_nonneg (sq_nonneg (1 - t)) (by linarith)
    linarith
  · module

/-- Constant control points produce a constant Catmull–Rom spline. -/
@[simp]
theorem catmullRom_const {K : Type*} {V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (τ : K) (v : V) (t : K) : catmullRom τ (fun _ ↦ v) t = v := by
  rw [catmullRom_eq_explicit]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have c2 : τ + (τ - 6) / 2 + (3 - τ) - τ / 2 = 0 := by field_simp [h2]; ring
  have c3 : -(τ / 2) + (4 - τ) / 2 + (τ - 4) / 2 + τ / 2 = 0 := by field_simp [h2]; ring
  calc
    v + (t * τ / 2) • (v - v) + t ^ 2 • (τ • v + ((τ - 6) / 2) • v + (3 - τ) • v -
        (τ / 2) • v) +
        t ^ 3 • ((-(τ / 2)) • v + ((4 - τ) / 2) • v + ((τ - 4) / 2) • v + (τ / 2) • v)
      = v + t ^ 2 • ((τ + (τ - 6) / 2 + (3 - τ) - τ / 2) • v) +
        t ^ 3 • ((-(τ / 2) + (4 - τ) / 2 + (τ - 4) / 2 + τ / 2) • v) := by
          simp only [sub_self, smul_zero, add_zero]
          module
    _ = v := by rw [c2, c3]; simp

/-- Explicit derivative of a real-parameter Catmull–Rom spline at arbitrary `t : ℝ`. -/
theorem hasDerivAt_catmullRom {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : ℝ) (P' : Fin 4 → V) (t : ℝ) :
    HasDerivAt (catmullRom τ P')
      ((τ / 2) • (P' 2 - P' 0) +
        (2 * t) • (τ • P' 0 + ((τ - 6) / 2) • P' 1 + (3 - τ) • P' 2 - (τ / 2) • P' 3) +
        (3 * t ^ 2) • ((-(τ / 2)) • P' 0 + ((4 - τ) / 2) • P' 1 + ((τ - 4) / 2) • P' 2 +
          (τ / 2) • P' 3)) t := by
  have hfun : catmullRom τ P' = fun s : ℝ ↦
      P' 1 +
      ((s * τ / 2) • (P' 2 - P' 0)) +
      (s ^ 2 • (τ • P' 0 + ((τ - 6) / 2) • P' 1 + (3 - τ) • P' 2 - (τ / 2) • P' 3)) +
      (s ^ 3 • ((-(τ / 2)) • P' 0 + ((4 - τ) / 2) • P' 1 + ((τ - 4) / 2) • P' 2 +
        (τ / 2) • P' 3)) :=
    funext (catmullRom_eq_explicit τ P')
  rw [hfun]
  have hd0 : HasDerivAt (fun _ : ℝ ↦ P' 1) 0 t := hasDerivAt_const t (P' 1)
  have hd1 : HasDerivAt (fun s : ℝ ↦ s * τ / 2) (τ / 2) t := by
    simpa using ((hasDerivAt_id t).mul_const τ).div_const 2
  have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_id t).fun_pow 2
  have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
    simpa using (hasDerivAt_id t).fun_pow 3
  have hd1v := hd1.smul_const (P' 2 - P' 0)
  have hd2v := hd2.smul_const
    (τ • P' 0 + ((τ - 6) / 2) • P' 1 + (3 - τ) • P' 2 - (τ / 2) • P' 3)
  have hd3v := hd3.smul_const
    ((-(τ / 2)) • P' 0 + ((4 - τ) / 2) • P' 1 + ((τ - 4) / 2) • P' 2 + (τ / 2) • P' 3)
  have hsum := ((hd0.fun_add hd1v).fun_add hd2v).fun_add hd3v
  simpa using hsum

/-- Departure tangent of `catmullRom τ P'` at `t = 0`: `(τ / 2) • (P' 2 - P' 0)`. -/
theorem hasDerivAt_catmullRom_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : ℝ) (P' : Fin 4 → V) :
    HasDerivAt (catmullRom τ P') ((τ / 2) • (P' 2 - P' 0)) (0 : ℝ) := by
  simpa using hasDerivAt_catmullRom τ P' (0 : ℝ)

/-- Arrival tangent of `catmullRom τ P'` at `t = 1`: `(τ / 2) • (P' 3 - P' 1)`. -/
theorem hasDerivAt_catmullRom_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : ℝ) (P' : Fin 4 → V) :
    HasDerivAt (catmullRom τ P') ((τ / 2) • (P' 3 - P' 1)) (1 : ℝ) := by
  have h := hasDerivAt_catmullRom τ P' (1 : ℝ)
  have c0 : -(τ / 2) + 2 * τ + 3 * (-(τ / 2)) = 0 := by ring
  have c1 : 2 * ((τ - 6) / 2) + 3 * ((4 - τ) / 2) = -(τ / 2) := by ring
  have c2 : τ / 2 + 2 * (3 - τ) + 3 * ((τ - 4) / 2) = 0 := by ring
  have c3 : 2 * (-(τ / 2)) + 3 * (τ / 2) = τ / 2 := by ring
  have heq :
      (τ / 2) • (P' 2 - P' 0) +
        (2 * (1 : ℝ)) • (τ • P' 0 + ((τ - 6) / 2) • P' 1 + (3 - τ) • P' 2 - (τ / 2) • P' 3) +
        (3 * (1 : ℝ) ^ 2) • ((-(τ / 2)) • P' 0 + ((4 - τ) / 2) • P' 1 +
          ((τ - 4) / 2) • P' 2 + (τ / 2) • P' 3) =
      (τ / 2) • (P' 3 - P' 1) := by
    calc
      (τ / 2) • (P' 2 - P' 0) +
          (2 * (1 : ℝ)) • (τ • P' 0 + ((τ - 6) / 2) • P' 1 + (3 - τ) • P' 2 -
            (τ / 2) • P' 3) +
          (3 * (1 : ℝ) ^ 2) • ((-(τ / 2)) • P' 0 + ((4 - τ) / 2) • P' 1 +
            ((τ - 4) / 2) • P' 2 + (τ / 2) • P' 3)
        = (-(τ / 2) + 2 * τ + 3 * (-(τ / 2))) • P' 0 +
            (2 * ((τ - 6) / 2) + 3 * ((4 - τ) / 2)) • P' 1 +
            (τ / 2 + 2 * (3 - τ) + 3 * ((τ - 4) / 2)) • P' 2 +
            (2 * (-(τ / 2)) + 3 * (τ / 2)) • P' 3 := by module
      _ = (τ / 2) • (P' 3 - P' 1) := by
          rw [c0, c1, c2, c3]
          module
  rwa [heq] at h

/-- At unit tension `τ = 1`, the Catmull–Rom curve departs and arrives with tangents equal to
half the chords `P' 2 - P' 0` and `P' 3 - P' 1`. -/
theorem catmullRom_one_tangents {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P' : Fin 4 → V) :
    HasDerivAt (catmullRom (1 : ℝ) P') ((1 / 2 : ℝ) • (P' 2 - P' 0)) (0 : ℝ) ∧
    HasDerivAt (catmullRom (1 : ℝ) P') ((1 / 2 : ℝ) • (P' 3 - P' 1)) (1 : ℝ) :=
  ⟨hasDerivAt_catmullRom_zero 1 P', hasDerivAt_catmullRom_one 1 P'⟩

/-- The departure tangent norm `‖deriv (catmullRom τ P') 0‖` increases strictly with `τ ≥ 0`
whenever `P' 2 ≠ P' 0`. -/
theorem norm_tangent_catmullRom_lt_of_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂) {P' : Fin 4 → V} (hP : P' 2 ≠ P' 0) :
    ‖deriv (catmullRom τ₁ P') (0 : ℝ)‖ < ‖deriv (catmullRom τ₂ P') (0 : ℝ)‖ := by
  rw [(hasDerivAt_catmullRom_zero τ₁ P').deriv, (hasDerivAt_catmullRom_zero τ₂ P').deriv,
    norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  exact mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.mpr (sub_ne_zero.mpr hP))

/-- The arrival tangent norm `‖deriv (catmullRom τ P') 1‖` increases strictly with `τ ≥ 0`
whenever `P' 3 ≠ P' 1`. -/
theorem norm_tangent_catmullRom_one_lt_of_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂) {P' : Fin 4 → V} (hP : P' 3 ≠ P' 1) :
    ‖deriv (catmullRom τ₁ P') (1 : ℝ)‖ < ‖deriv (catmullRom τ₂ P') (1 : ℝ)‖ := by
  rw [(hasDerivAt_catmullRom_one τ₁ P').deriv, (hasDerivAt_catmullRom_one τ₂ P').deriv,
    norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  exact mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.mpr (sub_ne_zero.mpr hP))

/-- `C¹`-continuity of two concatenated Catmull–Rom segments: adjacent segments on five
consecutive control points `Q : Fin 5 → V` match in both position and derivative at the shared
interior point `Q 2`. -/
theorem catmullRom_concat_C1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : ℝ) (Q : Fin 5 → V) :
    let seg₁ := catmullRom τ (fun i : Fin 4 ↦ Q i.castSucc)
    let seg₂ := catmullRom τ (fun i : Fin 4 ↦ Q i.succ)
    seg₁ (1 : ℝ) = seg₂ (0 : ℝ) ∧
      ∃ d : V, HasDerivAt seg₁ d (1 : ℝ) ∧ HasDerivAt seg₂ d (0 : ℝ) := by
  refine ⟨by simp, (τ / 2) • (Q 3 - Q 1), ?_, ?_⟩
  · simpa using hasDerivAt_catmullRom_one τ (fun i : Fin 4 ↦ Q i.castSucc)
  · simpa using hasDerivAt_catmullRom_zero τ (fun i : Fin 4 ↦ Q i.succ)

end CatmullRomSegment

/-! ### 4. Multi-Segment Catmull–Rom Chains -/

section CatmullRomChain

/-- Sliding four-point control window `i ↦ Q (k + i)` extracting the local stencil of segment `k`
from a chain `Q : Fin (m + 3) → V` of `m + 3` control points. -/
@[expose] def catmullRomWindow {V : Type*} {m : ℕ} (Q : Fin (m + 3) → V) (k : Fin m) : Fin 4 → V :=
  fun i ↦ Q ⟨k.val + i.val, by omega⟩

/-- Definitional unfolding of `catmullRomWindow`. -/
theorem catmullRomWindow_def {V : Type*} {m : ℕ} (Q : Fin (m + 3) → V) (k : Fin m) :
    catmullRomWindow Q k = fun i : Fin 4 ↦ Q ⟨k.val + i.val, by omega⟩ := rfl

/-- Entrywise evaluation of `catmullRomWindow`. -/
@[simp, grind =]
theorem catmullRomWindow_apply {V : Type*} {m : ℕ} (Q : Fin (m + 3) → V) (k : Fin m)
    (i : Fin 4) :
    catmullRomWindow Q k i = Q ⟨k.val + i.val, by omega⟩ := rfl

/-- Global `C¹`-smoothness across a multi-segment Catmull–Rom spline chain: for any `m : ℕ`,
`τ : ℝ`, `Q : Fin (m + 3) → V`, and `k : ℕ` with `k + 1 < m`, segment `k` at `t = 1` and segment
`k + 1` at `t = 0` match in position `Q ⟨k + 2, _⟩` and derivative
`(τ / 2) • (Q ⟨k + 3, _⟩ - Q ⟨k + 1, _⟩)`. -/
theorem catmullRom_chain_C1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ} (τ : ℝ) (Q : Fin (m + 3) → V) (k : ℕ) (hk : k + 1 < m) :
    let seg₁ := catmullRom τ (catmullRomWindow Q ⟨k, Nat.lt_of_succ_lt hk⟩)
    let seg₂ := catmullRom τ (catmullRomWindow Q ⟨k + 1, hk⟩)
    seg₁ (1 : ℝ) = Q ⟨k + 2, by omega⟩ ∧
      seg₂ (0 : ℝ) = Q ⟨k + 2, by omega⟩ ∧
      HasDerivAt seg₁ ((τ / 2) • (Q ⟨k + 3, by omega⟩ - Q ⟨k + 1, by omega⟩)) (1 : ℝ) ∧
      HasDerivAt seg₂ ((τ / 2) • (Q ⟨k + 3, by omega⟩ - Q ⟨k + 1, by omega⟩)) (0 : ℝ) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [catmullRom_one, catmullRomWindow_apply]
    rfl
  · rw [catmullRom_zero, catmullRomWindow_apply]
    rfl
  · have h1 : catmullRomWindow Q ⟨k, Nat.lt_of_succ_lt hk⟩ 3 = Q ⟨k + 3, by omega⟩ := rfl
    have h2 : catmullRomWindow Q ⟨k, Nat.lt_of_succ_lt hk⟩ 1 = Q ⟨k + 1, by omega⟩ := rfl
    rw [← h1, ← h2]
    exact hasDerivAt_catmullRom_one τ (catmullRomWindow Q ⟨k, Nat.lt_of_succ_lt hk⟩)
  · have h1 : catmullRomWindow Q ⟨k + 1, hk⟩ 2 = Q ⟨k + 3, by omega⟩ := rfl
    have h2 : catmullRomWindow Q ⟨k + 1, hk⟩ 0 = Q ⟨k + 1, by omega⟩ := rfl
    rw [← h1, ← h2]
    exact hasDerivAt_catmullRom_zero τ (catmullRomWindow Q ⟨k + 1, hk⟩)

end CatmullRomChain

end NumericalAnalysis
