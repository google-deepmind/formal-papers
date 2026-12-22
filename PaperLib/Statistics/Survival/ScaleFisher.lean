module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.QuadraticBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Scale-Regression Fisher Information, Interval-Censoring Geometry, and Spectral Coercivity

Mathematical infrastructure for scale-regression Fisher information and interval-censoring
quadratic distances:

1. **Interval-censoring 2×2 information matrix** (`ProbabilityTheory.intervalCensoringInfoMatrix`,
   `intervalCensoringQuadForm`, `intervalCensoringBilinForm`): three-square decomposition, positive
   semidefiniteness for `0 < s₂ ≤ s₁ < 1`, positive definiteness for `0 < s₂ < s₁ < 1`,
   Cauchy–Schwarz, parallelogram law, triangle inequality, and reverse-triangle estimates.
2. **Scale-score Fisher information** (`ProbabilityTheory.scaleScoreIntegrand`,
   `scaleBoundaryTerm`, `scaleFisherIntegrand`, `scaleFisherInfo`): integration by parts linking
   `∫ scaleScoreIntegrand` and `scaleFisherInfo` on bounded and unbounded intervals, nonnegativity
   under `scaleBoundaryTerm ≤ 0`, higher-order tail decay `y ^ (k + 1) * iteratedDeriv k g y → 0`
   under integrability + tail convergence, higher-order derivative integrability, or tail
   antitonicity, plus `exp (-y)` and `1 / y` witnesses.
3. **Stirling exponential Taylor remainder** (`Real.abs_exp_sub_sum_range_le`,
   `Real.abs_exp_sub_sum_range_le_stirling`, `Real.abs_exp_sub_quadratic_le_stirling`): uniform
   remainder bounds for `exp x - ∑ i ≤ j, x ^ i / i!` reusing `Mathlib`'s Stirling sequence.
4. **Positive-definite spectral coercivity**
   (`Matrix.PosDef.minEigenvalue_mul_norm_sq_le_toQuadraticForm'`,
   `Matrix.PosDef.exists_pos_mul_norm_sq_le_dotProduct`,
   `Matrix.PosDef.exists_pos_mul_norm_sq_le_inner_toEuclideanCLM`,
   `Matrix.PosDef.exists_pos_mul_norm_sq_le_of_isCompact`): spectral lower bounds via
   `Mathlib.Analysis.Matrix.PosDef` and compact-family coercivity via
   `TauCeti.exists_uniform_quadratic_bounds`, plus `[Nontrivial]` `Fin 2` witnesses.
-/

public section

open Filter Function Matrix MeasureTheory Real Set
open scoped InnerProductSpace Topology

/-! ### 1. Interval-Censoring 2×2 Information Matrix -/

namespace ProbabilityTheory

section IntervalCensoringMatrix

/-- Symmetric 2×2 interval-censoring information matrix associated with survival probabilities
`s₁, s₂`: entries `(1 - s₂)/(1 - s₁)`, `-1`, `-1`, `s₁/s₂`. -/
noncomputable def intervalCensoringInfoMatrix (s₁ s₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (1 - s₂) / (1 - s₁) | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => s₁ / s₂

/-- Definitional expansion of `intervalCensoringInfoMatrix`. -/
theorem intervalCensoringInfoMatrix_def (s₁ s₂ : ℝ) :
    intervalCensoringInfoMatrix s₁ s₂ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (1 - s₂) / (1 - s₁) | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => s₁ / s₂ := by rfl

/-- `(0, 0)` entry of `intervalCensoringInfoMatrix`. -/
@[simp]
theorem intervalCensoringInfoMatrix_zero_zero (s₁ s₂ : ℝ) :
    intervalCensoringInfoMatrix s₁ s₂ 0 0 = (1 - s₂) / (1 - s₁) := by rfl

/-- `(0, 1)` entry of `intervalCensoringInfoMatrix`. -/
@[simp]
theorem intervalCensoringInfoMatrix_zero_one (s₁ s₂ : ℝ) :
    intervalCensoringInfoMatrix s₁ s₂ 0 1 = -1 := by rfl

/-- `(1, 0)` entry of `intervalCensoringInfoMatrix`. -/
@[simp]
theorem intervalCensoringInfoMatrix_one_zero (s₁ s₂ : ℝ) :
    intervalCensoringInfoMatrix s₁ s₂ 1 0 = -1 := by rfl

/-- `(1, 1)` entry of `intervalCensoringInfoMatrix`. -/
@[simp]
theorem intervalCensoringInfoMatrix_one_one (s₁ s₂ : ℝ) :
    intervalCensoringInfoMatrix s₁ s₂ 1 1 = s₁ / s₂ := by rfl

/-- Symmetry of `intervalCensoringInfoMatrix`. -/
@[simp]
theorem intervalCensoringInfoMatrix_transpose (s₁ s₂ : ℝ) :
    (intervalCensoringInfoMatrix s₁ s₂)ᵀ = intervalCensoringInfoMatrix s₁ s₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `intervalCensoringInfoMatrix` is Hermitian over `ℝ`. -/
theorem isHermitian_intervalCensoringInfoMatrix (s₁ s₂ : ℝ) :
    (intervalCensoringInfoMatrix s₁ s₂).IsHermitian := by simp [Matrix.IsHermitian]

/-- Determinant of `intervalCensoringInfoMatrix` for `s₁ ≠ 1` and `s₂ ≠ 0`. -/
theorem det_intervalCensoringInfoMatrix {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 1) (hs₂ : s₂ ≠ 0) :
    (intervalCensoringInfoMatrix s₁ s₂).det = (s₁ - s₂) / ((1 - s₁) * s₂) := by
  rw [Matrix.det_fin_two]
  simp only [intervalCensoringInfoMatrix_zero_zero, intervalCensoringInfoMatrix_zero_one,
    intervalCensoringInfoMatrix_one_zero, intervalCensoringInfoMatrix_one_one]
  field_simp [sub_ne_zero.mpr hs₁.symm, hs₂]; ring

/-- Quadratic form `w ⬝ᵥ intervalCensoringInfoMatrix s₁ s₂ *ᵥ w`. -/
noncomputable def intervalCensoringQuadForm (s₁ s₂ : ℝ) (w : Fin 2 → ℝ) : ℝ :=
  w ⬝ᵥ (intervalCensoringInfoMatrix s₁ s₂ *ᵥ w)

/-- Definitional expansion of `intervalCensoringQuadForm`. -/
theorem intervalCensoringQuadForm_def (s₁ s₂ : ℝ) (w : Fin 2 → ℝ) :
    intervalCensoringQuadForm s₁ s₂ w = w ⬝ᵥ (intervalCensoringInfoMatrix s₁ s₂ *ᵥ w) := by rfl

/-- Bilinear form `u ⬝ᵥ intervalCensoringInfoMatrix s₁ s₂ *ᵥ v`. -/
noncomputable def intervalCensoringBilinForm (s₁ s₂ : ℝ) (u v : Fin 2 → ℝ) : ℝ :=
  u ⬝ᵥ (intervalCensoringInfoMatrix s₁ s₂ *ᵥ v)

/-- Definitional expansion of `intervalCensoringBilinForm`. -/
theorem intervalCensoringBilinForm_def (s₁ s₂ : ℝ) (u v : Fin 2 → ℝ) :
    intervalCensoringBilinForm s₁ s₂ u v = u ⬝ᵥ (intervalCensoringInfoMatrix s₁ s₂ *ᵥ v) := by rfl

/-- Diagonal evaluation of `intervalCensoringBilinForm` equals `intervalCensoringQuadForm`. -/
@[simp]
theorem intervalCensoringBilinForm_self (s₁ s₂ : ℝ) (w : Fin 2 → ℝ) :
    intervalCensoringBilinForm s₁ s₂ w w = intervalCensoringQuadForm s₁ s₂ w := by rfl

/-- Quadratic form vanishes at `0`. -/
@[simp]
theorem intervalCensoringQuadForm_zero (s₁ s₂ : ℝ) :
    intervalCensoringQuadForm s₁ s₂ 0 = 0 := by simp [intervalCensoringQuadForm_def]

/-- Quadratic form is invariant under negation. -/
@[simp]
theorem intervalCensoringQuadForm_neg (s₁ s₂ : ℝ) (w : Fin 2 → ℝ) :
    intervalCensoringQuadForm s₁ s₂ (-w) = intervalCensoringQuadForm s₁ s₂ w := by
  simp [intervalCensoringQuadForm_def, Matrix.mulVec_neg]

/-- Quadratic form scales quadratically. -/
theorem intervalCensoringQuadForm_smul (s₁ s₂ c : ℝ) (w : Fin 2 → ℝ) :
    intervalCensoringQuadForm s₁ s₂ (c • w) = c ^ 2 * intervalCensoringQuadForm s₁ s₂ w := by
  simp only [intervalCensoringQuadForm_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  ring

/-- Symmetry of `intervalCensoringBilinForm`. -/
theorem intervalCensoringBilinForm_comm (s₁ s₂ : ℝ) (u v : Fin 2 → ℝ) :
    intervalCensoringBilinForm s₁ s₂ u v = intervalCensoringBilinForm s₁ s₂ v u := by
  rw [intervalCensoringBilinForm_def, intervalCensoringBilinForm_def, Matrix.dotProduct_mulVec,
    ← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    intervalCensoringInfoMatrix_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]

/-- Left additivity of `intervalCensoringBilinForm`. -/
theorem intervalCensoringBilinForm_add_left (s₁ s₂ : ℝ) (u₁ u₂ v : Fin 2 → ℝ) :
    intervalCensoringBilinForm s₁ s₂ (u₁ + u₂) v =
      intervalCensoringBilinForm s₁ s₂ u₁ v + intervalCensoringBilinForm s₁ s₂ u₂ v := by
  simp [intervalCensoringBilinForm_def, add_dotProduct]

/-- Right additivity of `intervalCensoringBilinForm`. -/
theorem intervalCensoringBilinForm_add_right (s₁ s₂ : ℝ) (u v₁ v₂ : Fin 2 → ℝ) :
    intervalCensoringBilinForm s₁ s₂ u (v₁ + v₂) =
      intervalCensoringBilinForm s₁ s₂ u v₁ + intervalCensoringBilinForm s₁ s₂ u v₂ := by
  simp [intervalCensoringBilinForm_def, Matrix.mulVec_add, dotProduct_add]

/-- Left scalar linearity of `intervalCensoringBilinForm`. -/
theorem intervalCensoringBilinForm_smul_left (s₁ s₂ c : ℝ) (u v : Fin 2 → ℝ) :
    intervalCensoringBilinForm s₁ s₂ (c • u) v = c * intervalCensoringBilinForm s₁ s₂ u v := by
  simp [intervalCensoringBilinForm_def, smul_dotProduct]

/-- Polarization identity for `intervalCensoringQuadForm (u + v)`. -/
theorem intervalCensoringQuadForm_add (s₁ s₂ : ℝ) (u v : Fin 2 → ℝ) :
    intervalCensoringQuadForm s₁ s₂ (u + v) = intervalCensoringQuadForm s₁ s₂ u +
      2 * intervalCensoringBilinForm s₁ s₂ u v + intervalCensoringQuadForm s₁ s₂ v := by
  rw [← intervalCensoringBilinForm_self, intervalCensoringBilinForm_add_left,
    intervalCensoringBilinForm_add_right, intervalCensoringBilinForm_add_right,
    intervalCensoringBilinForm_self, intervalCensoringBilinForm_self,
    intervalCensoringBilinForm_comm s₁ s₂ v u]
  ring

/-- Polarization identity for `intervalCensoringQuadForm (u - v)`. -/
theorem intervalCensoringQuadForm_sub (s₁ s₂ : ℝ) (u v : Fin 2 → ℝ) :
    intervalCensoringQuadForm s₁ s₂ (u - v) = intervalCensoringQuadForm s₁ s₂ u -
      2 * intervalCensoringBilinForm s₁ s₂ u v + intervalCensoringQuadForm s₁ s₂ v := by
  rw [sub_eq_add_neg, intervalCensoringQuadForm_add, intervalCensoringQuadForm_neg,
    show intervalCensoringBilinForm s₁ s₂ u (-v) = -intervalCensoringBilinForm s₁ s₂ u v by
      rw [intervalCensoringBilinForm_comm, ← neg_one_smul ℝ v,
        intervalCensoringBilinForm_smul_left, intervalCensoringBilinForm_comm]; ring]
  ring

/-- Explicit scalar formula for `intervalCensoringQuadForm`. -/
theorem intervalCensoringQuadForm_eq (s₁ s₂ : ℝ) (w : Fin 2 → ℝ) :
    intervalCensoringQuadForm s₁ s₂ w =
      ((1 - s₂) / (1 - s₁)) * w 0 ^ 2 - 2 * w 0 * w 1 + (s₁ / s₂) * w 1 ^ 2 := by
  simp only [intervalCensoringQuadForm_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    intervalCensoringInfoMatrix_zero_zero, intervalCensoringInfoMatrix_zero_one,
    intervalCensoringInfoMatrix_one_zero, intervalCensoringInfoMatrix_one_one]
  ring

/-- **Three-square decomposition** of `intervalCensoringQuadForm` for `s₁ ≠ 1`, `s₂ ≠ 0`. -/
theorem intervalCensoringQuadForm_eq_three_squares {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 1) (hs₂ : s₂ ≠ 0)
    (w : Fin 2 → ℝ) :
    intervalCensoringQuadForm s₁ s₂ w =
      ((s₁ - s₂) / (1 - s₁)) * w 0 ^ 2 + (w 0 - w 1) ^ 2 + ((s₁ - s₂) / s₂) * w 1 ^ 2 := by
  rw [intervalCensoringQuadForm_eq]
  field_simp [sub_ne_zero.mpr hs₁.symm, hs₂]; ring

/-- Normalized three-square decomposition `Q w / (s₁ - s₂)` used in Case 2 interval censoring. -/
theorem intervalCensoringQuadForm_div_eq_three_squares {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 1) (hs₂ : s₂ ≠ 0)
    (hdiff : s₁ ≠ s₂) (w : Fin 2 → ℝ) :
    intervalCensoringQuadForm s₁ s₂ w / (s₁ - s₂) =
      w 0 ^ 2 / (1 - s₁) + (w 0 - w 1) ^ 2 / (s₁ - s₂) + w 1 ^ 2 / s₂ := by
  rw [intervalCensoringQuadForm_eq_three_squares hs₁ hs₂ w]
  field_simp [sub_ne_zero.mpr hs₁.symm, hs₂, sub_ne_zero.mpr hdiff]

/-- Nonnegativity of `intervalCensoringQuadForm` whenever `0 < s₂ ≤ s₁ < 1`. -/
theorem intervalCensoringQuadForm_nonneg {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁) (hs₁ : s₁ < 1)
    (w : Fin 2 → ℝ) : 0 ≤ intervalCensoringQuadForm s₁ s₂ w := by
  rw [intervalCensoringQuadForm_eq_three_squares hs₁.ne hs₂.ne']
  have h1 : 0 ≤ s₁ - s₂ := sub_nonneg.mpr hle
  have h2 : 0 < 1 - s₁ := sub_pos.mpr hs₁
  positivity

/-- `intervalCensoringInfoMatrix s₁ s₂` is positive semidefinite for `0 < s₂ ≤ s₁ < 1`. -/
theorem posSemidef_intervalCensoringInfoMatrix {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁)
    (hs₁ : s₁ < 1) : (intervalCensoringInfoMatrix s₁ s₂).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_intervalCensoringInfoMatrix s₁ s₂)
    fun w ↦ by rw [star_trivial]; exact intervalCensoringQuadForm_nonneg hs₂ hle hs₁ w

/-- Strict positivity of `intervalCensoringQuadForm` on nonzero vectors for `0 < s₂ < s₁ < 1`. -/
theorem intervalCensoringQuadForm_pos {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hlt : s₂ < s₁) (hs₁ : s₁ < 1)
    {w : Fin 2 → ℝ} (hw : w ≠ 0) : 0 < intervalCensoringQuadForm s₁ s₂ w := by
  rw [intervalCensoringQuadForm_eq_three_squares hs₁.ne hs₂.ne']
  have hdiff : 0 < s₁ - s₂ := sub_pos.mpr hlt
  have h1 : 0 < 1 - s₁ := sub_pos.mpr hs₁
  by_contra! hle
  have hz0 : ((s₁ - s₂) / (1 - s₁)) * w 0 ^ 2 = 0 := by
    have : 0 ≤ (w 0 - w 1) ^ 2 + ((s₁ - s₂) / s₂) * w 1 ^ 2 := by positivity
    have : 0 ≤ ((s₁ - s₂) / (1 - s₁)) * w 0 ^ 2 := by positivity
    linarith
  have hz1 : ((s₁ - s₂) / s₂) * w 1 ^ 2 = 0 := by
    have : 0 ≤ ((s₁ - s₂) / (1 - s₁)) * w 0 ^ 2 + (w 0 - w 1) ^ 2 := by positivity
    have : 0 ≤ ((s₁ - s₂) / s₂) * w 1 ^ 2 := by positivity
    linarith
  have hw0 : w 0 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_left (div_pos hdiff h1).ne')
  have hw1 : w 1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left (div_pos hdiff hs₂).ne')
  exact hw (by ext i; fin_cases i <;> assumption)

/-- `intervalCensoringInfoMatrix s₁ s₂` is positive definite for `0 < s₂ < s₁ < 1`. -/
theorem posDef_intervalCensoringInfoMatrix {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hlt : s₂ < s₁)
    (hs₁ : s₁ < 1) : (intervalCensoringInfoMatrix s₁ s₂).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_intervalCensoringInfoMatrix s₁ s₂)
    fun _ hw ↦ by rw [star_trivial]; exact intervalCensoringQuadForm_pos hs₂ hlt hs₁ hw

/-- On the diagonal `s₁ = s₂`, `intervalCensoringQuadForm` vanishes along `(1, 1)`. -/
theorem intervalCensoringQuadForm_diag_eq_zero {s : ℝ} (hs : s ≠ 0) (hs1 : s ≠ 1) :
    intervalCensoringQuadForm s s (fun _ ↦ 1) = 0 := by
  rw [intervalCensoringQuadForm_eq_three_squares hs1 hs]; norm_num

/-- **Cauchy–Schwarz inequality** for `intervalCensoringBilinForm` when `0 < s₂ ≤ s₁ < 1`. -/
theorem intervalCensoringBilinForm_sq_le {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁) (hs₁ : s₁ < 1)
    (u v : Fin 2 → ℝ) :
    (intervalCensoringBilinForm s₁ s₂ u v) ^ 2 ≤
      intervalCensoringQuadForm s₁ s₂ u * intervalCensoringQuadForm s₁ s₂ v := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * intervalCensoringQuadForm s₁ s₂ u +
      2 * t * intervalCensoringBilinForm s₁ s₂ u v + intervalCensoringQuadForm s₁ s₂ v := fun t ↦ by
    have h := intervalCensoringQuadForm_nonneg hs₂ hle hs₁ (t • u + v)
    rw [intervalCensoringQuadForm_add, intervalCensoringQuadForm_smul,
      intervalCensoringBilinForm_smul_left] at h
    linarith
  have hu := intervalCensoringQuadForm_nonneg hs₂ hle hs₁ u
  rcases eq_or_lt_of_le hu with hu0 | hupos
  · have hb0 : intervalCensoringBilinForm s₁ s₂ u v = 0 := by
      by_contra hne
      have hbad := hquad (-(intervalCensoringQuadForm s₁ s₂ v + 1) /
        (2 * intervalCensoringBilinForm s₁ s₂ u v))
      rw [← hu0, mul_zero, zero_add] at hbad
      have h2b : 2 * intervalCensoringBilinForm s₁ s₂ u v ≠ 0 := by simp [hne]
      have heq : 2 * (-(intervalCensoringQuadForm s₁ s₂ v + 1) /
          (2 * intervalCensoringBilinForm s₁ s₂ u v)) * intervalCensoringBilinForm s₁ s₂ u v +
          intervalCensoringQuadForm s₁ s₂ v = -1 := by field_simp [h2b]; ring
      linarith
    simp [hb0, ← hu0]
  · have hmin := hquad (-intervalCensoringBilinForm s₁ s₂ u v / intervalCensoringQuadForm s₁ s₂ u)
    have hcalc : (-intervalCensoringBilinForm s₁ s₂ u v / intervalCensoringQuadForm s₁ s₂ u) ^ 2 *
          intervalCensoringQuadForm s₁ s₂ u +
        2 * (-intervalCensoringBilinForm s₁ s₂ u v / intervalCensoringQuadForm s₁ s₂ u) *
          intervalCensoringBilinForm s₁ s₂ u v + intervalCensoringQuadForm s₁ s₂ v =
        (intervalCensoringQuadForm s₁ s₂ u * intervalCensoringQuadForm s₁ s₂ v -
          (intervalCensoringBilinForm s₁ s₂ u v) ^ 2) / intervalCensoringQuadForm s₁ s₂ u := by
      field_simp [hupos.ne']; ring
    rw [hcalc, div_nonneg_iff] at hmin
    rcases hmin with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- **Parallelogram identity** for `intervalCensoringQuadForm`. -/
theorem intervalCensoringQuadForm_parallelogram (s₁ s₂ : ℝ) (u v : Fin 2 → ℝ) :
    intervalCensoringQuadForm s₁ s₂ (u + v) + intervalCensoringQuadForm s₁ s₂ (u - v) =
      2 * intervalCensoringQuadForm s₁ s₂ u + 2 * intervalCensoringQuadForm s₁ s₂ v := by
  rw [intervalCensoringQuadForm_add, intervalCensoringQuadForm_sub]; ring

/-- **Triangle inequality** for `√(intervalCensoringQuadForm)` when `0 < s₂ ≤ s₁ < 1`. -/
theorem sqrt_intervalCensoringQuadForm_add_le {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁)
    (hs₁ : s₁ < 1) (u v : Fin 2 → ℝ) :
    √(intervalCensoringQuadForm s₁ s₂ (u + v)) ≤
      √(intervalCensoringQuadForm s₁ s₂ u) + √(intervalCensoringQuadForm s₁ s₂ v) := by
  have hu := intervalCensoringQuadForm_nonneg hs₂ hle hs₁ u
  have hv := intervalCensoringQuadForm_nonneg hs₂ hle hs₁ v
  have hsq : (intervalCensoringBilinForm s₁ s₂ u v) ^ 2 ≤
      (√(intervalCensoringQuadForm s₁ s₂ u) * √(intervalCensoringQuadForm s₁ s₂ v)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    exact intervalCensoringBilinForm_sq_le hs₂ hle hs₁ u v
  have hbilin : intervalCensoringBilinForm s₁ s₂ u v ≤
      √(intervalCensoringQuadForm s₁ s₂ u) * √(intervalCensoringQuadForm s₁ s₂ v) :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [intervalCensoringQuadForm_add, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith

/-- Quadratic doubling bound `Q (u + v) ≤ 2 * Q u + 2 * Q v` for `0 < s₂ ≤ s₁ < 1`. -/
theorem intervalCensoringQuadForm_add_le_two_mul {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁)
    (hs₁ : s₁ < 1) (u v : Fin 2 → ℝ) :
    intervalCensoringQuadForm s₁ s₂ (u + v) ≤
      2 * intervalCensoringQuadForm s₁ s₂ u + 2 * intervalCensoringQuadForm s₁ s₂ v := by
  have h := intervalCensoringQuadForm_nonneg hs₂ hle hs₁ (u - v)
  linarith [intervalCensoringQuadForm_parallelogram s₁ s₂ u v]

/-- **Reverse-triangle inequality** for `√(intervalCensoringQuadForm)` when `0 < s₂ ≤ s₁ < 1`. -/
theorem abs_sqrt_intervalCensoringQuadForm_sub_le {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁)
    (hs₁ : s₁ < 1) (u v : Fin 2 → ℝ) :
    |√(intervalCensoringQuadForm s₁ s₂ u) - √(intervalCensoringQuadForm s₁ s₂ v)| ≤
      √(intervalCensoringQuadForm s₁ s₂ (u - v)) := by
  have h1 : √(intervalCensoringQuadForm s₁ s₂ u) ≤
      √(intervalCensoringQuadForm s₁ s₂ v) + √(intervalCensoringQuadForm s₁ s₂ (u - v)) := by
    simpa [add_sub_cancel] using sqrt_intervalCensoringQuadForm_add_le hs₂ hle hs₁ v (u - v)
  have h2 : √(intervalCensoringQuadForm s₁ s₂ v) ≤
      √(intervalCensoringQuadForm s₁ s₂ u) + √(intervalCensoringQuadForm s₁ s₂ (u - v)) := by
    have hs := sqrt_intervalCensoringQuadForm_add_le hs₂ hle hs₁ u (v - u)
    have heq : intervalCensoringQuadForm s₁ s₂ (v - u) =
        intervalCensoringQuadForm s₁ s₂ (u - v) := by
      rw [← intervalCensoringQuadForm_neg s₁ s₂ (u - v), neg_sub]
    simpa [heq, add_sub_cancel] using hs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Additive squared reverse-triangle inequality `(√(Q u) - √(Q v)) ^ 2 ≤ Q (u + v)`. -/
theorem sq_sqrt_intervalCensoringQuadForm_sub_le_add {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁)
    (hs₁ : s₁ < 1) (u v : Fin 2 → ℝ) :
    (√(intervalCensoringQuadForm s₁ s₂ u) - √(intervalCensoringQuadForm s₁ s₂ v)) ^ 2 ≤
      intervalCensoringQuadForm s₁ s₂ (u + v) := by
  have h := abs_sqrt_intervalCensoringQuadForm_sub_le hs₂ hle hs₁ u (-v)
  rw [intervalCensoringQuadForm_neg, sub_neg_eq_add] at h
  calc (√(intervalCensoringQuadForm s₁ s₂ u) - √(intervalCensoringQuadForm s₁ s₂ v)) ^ 2
      ≤ (√(intervalCensoringQuadForm s₁ s₂ (u + v))) ^ 2 := by
        rw [← sq_abs (√(intervalCensoringQuadForm s₁ s₂ u) - √(intervalCensoringQuadForm s₁ s₂ v))]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = intervalCensoringQuadForm s₁ s₂ (u + v) :=
        Real.sq_sqrt (intervalCensoringQuadForm_nonneg hs₂ hle hs₁ (u + v))

end IntervalCensoringMatrix

/-! ### 2. Scale-Score Fisher Information IBP and Tail Decay -/

section ScaleFisherInformation

/-- Nonnegative scale-score Fisher integrand `(y * deriv g y / g y + 1) ^ 2 * g y`. -/
noncomputable def scaleScoreIntegrand (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (y * deriv g y / g y + 1) ^ 2 * g y

/-- Definitional expansion of `scaleScoreIntegrand`. -/
theorem scaleScoreIntegrand_def (g : ℝ → ℝ) (y : ℝ) :
    scaleScoreIntegrand g y = (y * deriv g y / g y + 1) ^ 2 * g y := by rfl

/-- Boundary term `y ^ 2 * deriv g y + y * g y` appearing in scale-score integration by parts. -/
noncomputable def scaleBoundaryTerm (g : ℝ → ℝ) (y : ℝ) : ℝ := y ^ 2 * deriv g y + y * g y

/-- Definitional expansion of `scaleBoundaryTerm`. -/
theorem scaleBoundaryTerm_def (g : ℝ → ℝ) (y : ℝ) :
    scaleBoundaryTerm g y = y ^ 2 * deriv g y + y * g y := by rfl

/-- `scaleBoundaryTerm` vanishes at `y = 0`. -/
@[simp]
theorem scaleBoundaryTerm_zero (g : ℝ → ℝ) : scaleBoundaryTerm g 0 = 0 := by
  simp [scaleBoundaryTerm_def]

/-- Scale-regression Fisher Hessian integrand
`y ^ 2 * (deriv g y) ^ 2 / g y - y * deriv g y - y ^ 2 * iteratedDeriv 2 g y`. -/
noncomputable def scaleFisherIntegrand (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  y ^ 2 * (deriv g y) ^ 2 / g y - y * deriv g y - y ^ 2 * iteratedDeriv 2 g y

/-- Definitional expansion of `scaleFisherIntegrand`. -/
theorem scaleFisherIntegrand_def (g : ℝ → ℝ) (y : ℝ) :
    scaleFisherIntegrand g y =
      y ^ 2 * (deriv g y) ^ 2 / g y - y * deriv g y - y ^ 2 * iteratedDeriv 2 g y := by rfl

/-- Scale-regression Fisher information `∫ y in s, scaleFisherIntegrand g y`. -/
noncomputable def scaleFisherInfo (g : ℝ → ℝ) (s : Set ℝ) : ℝ :=
  ∫ y in s, scaleFisherIntegrand g y

/-- Definitional expansion of `scaleFisherInfo`. -/
theorem scaleFisherInfo_def (g : ℝ → ℝ) (s : Set ℝ) :
    scaleFisherInfo g s = ∫ y in s, scaleFisherIntegrand g y := by rfl

/-- Scale-regression Fisher information over `∅` is `0`. -/
@[simp]
theorem scaleFisherInfo_empty (g : ℝ → ℝ) : scaleFisherInfo g ∅ = 0 := by
  simp [scaleFisherInfo_def]

/-- `scaleScoreIntegrand g y` is nonnegative wherever `0 ≤ g y`. -/
theorem scaleScoreIntegrand_nonneg {g : ℝ → ℝ} {y : ℝ} (hg : 0 ≤ g y) :
    0 ≤ scaleScoreIntegrand g y := mul_nonneg (sq_nonneg _) hg

private lemma contDiffAt_iteratedDeriv_nat {y : ℝ} :
    ∀ {k m : ℕ} {g : ℝ → ℝ}, ContDiffAt ℝ (m + k : ℕ) g y → ContDiffAt ℝ m (iteratedDeriv k g) y
  | 0, _, _, h => by simpa using h
  | k + 1, m, _, h => by
    rw [iteratedDeriv_succ']
    exact contDiffAt_iteratedDeriv_nat (h.derivWithin (by norm_cast))

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {g : ℝ → ℝ} {y : ℝ} {k : ℕ}
    (h : ContDiffAt ℝ (k + 1 : ℕ) g y) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g y) y := by
  have hk1 : ContDiffAt ℝ 1 (iteratedDeriv k g) y :=
    contDiffAt_iteratedDeriv_nat (m := 1) (h.of_le (by norm_cast; omega))
  rw [iteratedDeriv_succ]
  exact (hk1.differentiableAt one_ne_zero).hasDerivAt

/-- Derivative of `scaleBoundaryTerm g` at a `C^2` point `y`. -/
theorem hasDerivAt_scaleBoundaryTerm {g : ℝ → ℝ} {y : ℝ} (hg : ContDiffAt ℝ 2 g y) :
    HasDerivAt (scaleBoundaryTerm g)
      (y ^ 2 * iteratedDeriv 2 g y + 3 * y * deriv g y + g y) y := by
  have hg1 : HasDerivAt g (deriv g y) y := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hg2 : HasDerivAt (deriv g) (iteratedDeriv 2 g y) y := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) hg
  have hy2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  exact ((hy2.mul hg2).add ((hasDerivAt_id y).mul hg1)).congr_deriv (by simp only [id_eq]; ring)

/-- Pointwise identity `scaleScoreIntegrand - deriv (scaleBoundaryTerm g) = scaleFisherIntegrand`
at any `C^2` point with `g y ≠ 0`. -/
theorem scaleScoreIntegrand_sub_deriv_scaleBoundaryTerm {g : ℝ → ℝ} {y : ℝ}
    (hg : ContDiffAt ℝ 2 g y) (hgy : g y ≠ 0) :
    scaleScoreIntegrand g y - deriv (scaleBoundaryTerm g) y = scaleFisherIntegrand g y := by
  rw [(hasDerivAt_scaleBoundaryTerm hg).deriv, scaleScoreIntegrand_def, scaleFisherIntegrand_def]
  field_simp [hgy]; ring

/-- **Integration by parts on `[a, b]`**: `scaleFisherInfo g (Ioc a b)` equals
`(∫ y in a..b, scaleScoreIntegrand g y) - (scaleBoundaryTerm g b - scaleBoundaryTerm g a)`. -/
theorem scaleFisherInfo_Ioc_eq_integral_sub {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ y ∈ Set.Icc a b, ContDiffAt ℝ 2 g y) (hpos : ∀ y ∈ Set.Icc a b, g y ≠ 0) :
    scaleFisherInfo g (Set.Ioc a b) =
      (∫ y in a..b, scaleScoreIntegrand g y) -
        (scaleBoundaryTerm g b - scaleBoundaryTerm g a) := by
  have hcont_g : ContinuousOn g (Set.Icc a b) := fun y hy ↦
    (hc y hy).continuousAt.continuousWithinAt
  have hcont_g' : ContinuousOn (deriv g) (Set.Icc a b) := fun y hy ↦ by
    have hd := hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (hc y hy)
    rw [iteratedDeriv_one] at hd
    exact hd.continuousAt.continuousWithinAt
  have hcont_g'' : ContinuousOn (iteratedDeriv 2 g) (Set.Icc a b) := fun y hy ↦
    (contDiffAt_iteratedDeriv_nat (m := 0) (k := 2) (hc y hy)).continuousAt.continuousWithinAt
  have hint_score : IntervalIntegrable (scaleScoreIntegrand g) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      ((((continuousOn_id.mul hcont_g').div hcont_g fun y hy ↦ hpos y hy).add
        continuousOn_const).pow 2 |>.mul hcont_g)
  have hint_fisher : IntervalIntegrable (scaleFisherIntegrand g) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      ((((continuousOn_id.pow 2).mul (hcont_g'.pow 2)).div hcont_g
        fun y hy ↦ hpos y hy).sub (continuousOn_id.mul hcont_g') |>.sub
        ((continuousOn_id.pow 2).mul hcont_g''))
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (scaleBoundaryTerm g) (scaleScoreIntegrand g y - scaleFisherIntegrand g y) y := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    have hd := hasDerivAt_scaleBoundaryTerm (hc y hy)
    refine hd.congr_deriv ?_
    rw [← hd.deriv, ← scaleScoreIntegrand_sub_deriv_scaleBoundaryTerm (hc y hy) (hpos y hy),
      sub_sub_cancel]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_score.sub hint_fisher)
  rw [intervalIntegral.integral_sub hint_score hint_fisher] at hftc
  rw [scaleFisherInfo_def, ← intervalIntegral.integral_of_le hab]
  linarith

/-- Integration by parts on `[0, b]` allowing a boundary zero or endpoint singularity at `0`. -/
theorem scaleFisherInfo_Ioc_zero_eq_integral_sub {g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hcont : ContinuousOn (scaleBoundaryTerm g) (Set.Icc 0 b))
    (hc : ∀ y ∈ Set.Ioo 0 b, ContDiffAt ℝ 2 g y) (hpos : ∀ y ∈ Set.Ioo 0 b, g y ≠ 0)
    (hint_score : IntervalIntegrable (scaleScoreIntegrand g) volume 0 b)
    (hint_fisher : IntervalIntegrable (scaleFisherIntegrand g) volume 0 b) :
    scaleFisherInfo g (Set.Ioc 0 b) =
      (∫ y in (0 : ℝ)..b, scaleScoreIntegrand g y) - scaleBoundaryTerm g b := by
  have hderiv : ∀ y ∈ Set.Ioo 0 b,
      HasDerivAt (scaleBoundaryTerm g) (scaleScoreIntegrand g y - scaleFisherIntegrand g y) y := by
    intro y hy
    have hd := hasDerivAt_scaleBoundaryTerm (hc y hy)
    refine hd.congr_deriv ?_
    rw [← hd.deriv, ← scaleScoreIntegrand_sub_deriv_scaleBoundaryTerm (hc y hy) (hpos y hy),
      sub_sub_cancel]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hcont hderiv
    (hint_score.sub hint_fisher)
  rw [intervalIntegral.integral_sub hint_score hint_fisher, scaleBoundaryTerm_zero,
    sub_zero] at hftc
  rw [scaleFisherInfo_def, ← intervalIntegral.integral_of_le hb]
  linarith

/-- Nonnegativity of `scaleFisherInfo g (Set.Ioc 0 b)` whenever `0 ≤ g` on `(0, b]` and
`scaleBoundaryTerm g b ≤ 0`. -/
theorem scaleFisherInfo_Ioc_zero_nonneg {g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hcont : ContinuousOn (scaleBoundaryTerm g) (Set.Icc 0 b))
    (hc : ∀ y ∈ Set.Ioo 0 b, ContDiffAt ℝ 2 g y) (hpos : ∀ y ∈ Set.Ioo 0 b, g y ≠ 0)
    (hnn : ∀ y ∈ Set.Ioc 0 b, 0 ≤ g y) (hbnd : scaleBoundaryTerm g b ≤ 0)
    (hint_score : IntervalIntegrable (scaleScoreIntegrand g) volume 0 b)
    (hint_fisher : IntervalIntegrable (scaleFisherIntegrand g) volume 0 b) :
    0 ≤ scaleFisherInfo g (Set.Ioc 0 b) := by
  rw [scaleFisherInfo_Ioc_zero_eq_integral_sub hb hcont hc hpos hint_score hint_fisher,
    intervalIntegral.integral_of_le hb]
  have hint_pos : 0 ≤ ∫ y in Set.Ioc 0 b, scaleScoreIntegrand g y :=
    setIntegral_nonneg measurableSet_Ioc fun y hy ↦ scaleScoreIntegrand_nonneg (hnn y hy)
  linarith

/-- **Tail decay (tail-convergence criterion)**: if `y ^ k * h y` is integrable on `(a, ∞)` and
`y ^ (k + 1) * h y` converges to `L` at `+∞`, then `L = 0`. -/
theorem tendsto_pow_succ_mul_atTop_zero_of_integrableOn {h : ℝ → ℝ} {a L : ℝ} (k : ℕ)
    (hint : IntegrableOn (fun y ↦ y ^ k * h y) (Set.Ioi a))
    (hlim : Tendsto (fun y ↦ y ^ (k + 1) * h y) atTop (𝓝 L)) : L = 0 := by
  by_contra hL
  have hpos : 0 < |L| / 2 := by positivity
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds L hpos))
  let R : ℝ := max (max a 1) R₀
  have hR1 : 1 ≤ R := (le_max_right a 1).trans (le_max_left _ R₀)
  have hRa : a ≤ R := (le_max_left a 1).trans (le_max_left _ R₀)
  have hbound : ∀ y ∈ Set.Ioi R, ‖(|L| / 2) * y⁻¹‖ ≤ ‖y ^ k * h y‖ := by
    intro y (hy : R < y)
    have hy0 : 0 < y := zero_lt_one.trans (hR1.trans_lt hy)
    have hball := hR₀ y ((le_max_right _ R₀).trans hy.le)
    rw [Real.dist_eq] at hball
    have hlow : |L| / 2 ≤ |y ^ (k + 1) * h y| := by
      have htri := abs_sub_abs_le_abs_sub L (y ^ (k + 1) * h y)
      rw [abs_sub_comm] at htri
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hy0),
      abs_of_pos hpos]
    refine (mul_le_mul_of_nonneg_right hlow (inv_pos.mpr hy0).le).trans_eq ?_
    rw [← abs_of_pos (inv_pos.mpr hy0), ← abs_mul]
    congr 1
    rw [pow_succ]
    field_simp [hy0.ne']
  have hintR : IntegrableOn (fun y ↦ y ^ k * h y) (Set.Ioi R) :=
    hint.mono_set (Set.Ioi_subset_Ioi hRa)
  have hint_inv : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Set.Ioi R) := by
    have hmul : IntegrableOn (fun y : ℝ ↦ (|L| / 2) * y⁻¹) (Set.Ioi R) :=
      Integrable.mono hintR
        (measurable_const.mul measurable_inv).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono hbound)
    have hinv_eq : (fun y : ℝ ↦ y⁻¹) = fun y ↦ (|L| / 2)⁻¹ * ((|L| / 2) * y⁻¹) := by
      ext y; field_simp [hpos.ne']
    rw [hinv_eq]
    exact hmul.const_mul (|L| / 2)⁻¹
  exact not_integrableOn_Ioi_inv hint_inv

/-- **Tail decay (higher-order derivative integrability criterion)**: if `g` is `C^(k+1)` on
`[a, ∞)` and both `y ^ k * iteratedDeriv k g y` and `y ^ (k + 1) * iteratedDeriv (k + 1) g y` are
integrable on `(a, ∞)`, then `y ^ (k + 1) * iteratedDeriv k g y → 0` as `y → +∞`. -/
theorem tendsto_pow_succ_mul_iteratedDeriv_atTop_zero {g : ℝ → ℝ} {a : ℝ} (k : ℕ)
    (hc : ∀ y ∈ Set.Ici a, ContDiffAt ℝ (k + 1 : ℕ) g y)
    (hk : IntegrableOn (fun y ↦ y ^ k * iteratedDeriv k g y) (Set.Ioi a))
    (hk1 : IntegrableOn (fun y ↦ y ^ (k + 1) * iteratedDeriv (k + 1) g y) (Set.Ioi a)) :
    Tendsto (fun y ↦ y ^ (k + 1) * iteratedDeriv k g y) atTop (𝓝 0) := by
  let r : ℝ := max a 1
  have har : a ≤ r := le_max_left a 1
  let F : ℝ → ℝ := fun y ↦ y ^ (k + 1) * iteratedDeriv k g y
  let F' : ℝ → ℝ := fun y ↦ (k + 1 : ℝ) * y ^ k * iteratedDeriv k g y +
    y ^ (k + 1) * iteratedDeriv (k + 1) g y
  have hF'int : IntegrableOn F' (Set.Ioi r) :=
    (IntegrableOn.mono_set ((hk.const_mul (k + 1 : ℝ)).add hk1)
      (Set.Ioi_subset_Ioi har)).congr_fun
      (fun y _ ↦ by simp only [F', Pi.add_apply]; ring) measurableSet_Ioi
  have hderiv : ∀ y ∈ Set.Ici r, HasDerivAt F (F' y) y := fun y hy ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * y ^ k) y := by
      simpa using hasDerivAt_pow (k + 1) y
    exact (hpow.mul (hasDerivAt_iteratedDeriv_of_contDiffAt (hc y (har.trans hy)))).congr_deriv
      (by simp [F'])
  have hftc : ∀ᶠ Y in atTop, F r + ∫ y in r..Y, F' y = F Y := by
    filter_upwards [eventually_ge_atTop r] with Y hY
    have hint_Y : IntervalIntegrable F' volume r Y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hY).mpr
        (hF'int.mono_set Set.Ioc_subset_Ioi_self)
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hderiv y (by rw [Set.uIcc_of_le hY] at hy; exact hy.1)) hint_Y
    linarith
  have hlim : Tendsto F atTop (𝓝 (F r + ∫ y in Set.Ioi r, F' y)) :=
    ((intervalIntegral_tendsto_integral_Ioi r hF'int tendsto_id).const_add (F r)).congr' hftc
  have hzero := tendsto_pow_succ_mul_atTop_zero_of_integrableOn k hk hlim
  rw [hzero] at hlim
  exact hlim

/-- **Tail decay (tail-antitonicity criterion)**: if `0 ≤ h` on `(a, ∞)`, `h` is antitone on
`[a, ∞)` (`0 ≤ a`), and `y ^ k * h y` is integrable on `(a, ∞)`, then `y ^ (k + 1) * h y → 0`
as `y → +∞`. -/
theorem tendsto_pow_succ_mul_atTop_zero_of_antitoneOn {h : ℝ → ℝ} {a : ℝ} (k : ℕ) (ha : 0 ≤ a)
    (hnn : ∀ y ∈ Set.Ioi a, 0 ≤ h y) (hanti : AntitoneOn h (Set.Ici a))
    (hint : IntegrableOn (fun y ↦ y ^ k * h y) (Set.Ioi a)) :
    Tendsto (fun y ↦ y ^ (k + 1) * h y) atTop (𝓝 0) := by
  have hupper : ∀ᶠ y in atTop,
      y ^ (k + 1) * h y ≤ (2 : ℝ) ^ (k + 1) * ∫ u in Set.Ioi (y / 2), u ^ k * h u := by
    filter_upwards [eventually_gt_atTop (max (2 * a) 0)] with y hy
    have hya : 2 * a < y := (le_max_left _ _).trans_lt hy
    have hy0 : 0 < y := (le_max_right _ _).trans_lt hy
    have hy2a : a < y / 2 := by linarith
    have hy2_pos : 0 < y / 2 := by linarith
    have hy_mem : y ∈ Set.Ici a := (by linarith : a ≤ y)
    have hconst : (y / 2) * ((y / 2) ^ k * h y) = ∫ _ in Set.Ioc (y / 2) y, (y / 2) ^ k * h y := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith : y / 2 ≤ y), smul_eq_mul]
      ring
    have hint_tail : IntegrableOn (fun u ↦ u ^ k * h u) (Set.Ioi (y / 2)) :=
      hint.mono_set (Set.Ioi_subset_Ioi hy2a.le)
    have hint_Ioc : IntegrableOn (fun u ↦ u ^ k * h u) (Set.Ioc (y / 2) y) :=
      hint_tail.mono_set Set.Ioc_subset_Ioi_self
    have hle_Ioc : ∫ _ in Set.Ioc (y / 2) y, (y / 2) ^ k * h y ≤
        ∫ u in Set.Ioc (y / 2) y, u ^ k * h u := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hint_Ioc measurableSet_Ioc fun u hu ↦ ?_
      have hua : a < u := hy2a.trans hu.1
      exact mul_le_mul (pow_le_pow_left₀ hy2_pos.le hu.1.le k) (hanti hua.le hy_mem hu.2)
        (hnn y (by linarith : a < y)) (pow_nonneg (hy2_pos.le.trans hu.1.le) k)
    have hle_tail : ∫ u in Set.Ioc (y / 2) y, u ^ k * h u ≤
        ∫ u in Set.Ioi (y / 2), u ^ k * h u :=
      setIntegral_mono_set hint_tail ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
        mul_nonneg (pow_nonneg (hy2_pos.le.trans hu.le) k) (hnn u (hy2a.trans hu)))
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    have hpow : (2 : ℝ) ^ (k + 1) * ((y / 2) * ((y / 2) ^ k * h y)) = y ^ (k + 1) * h y := by
      calc (2 : ℝ) ^ (k + 1) * ((y / 2) * ((y / 2) ^ k * h y))
          = (2 : ℝ) ^ (k + 1) * (((y / 2) * (y / 2) ^ k) * h y) := by ring
        _ = ((2 : ℝ) ^ (k + 1) * (y / 2) ^ (k + 1)) * h y := by rw [← pow_succ', mul_assoc]
        _ = (2 * (y / 2)) ^ (k + 1) * h y := by rw [mul_pow]
        _ = y ^ (k + 1) * h y := by rw [mul_div_cancel₀ _ two_ne_zero]
    rw [← hpow]
    exact mul_le_mul_of_nonneg_left (hconst.symm ▸ hle_Ioc.trans hle_tail) (by positivity)
  have hlower : ∀ᶠ y in atTop, (0 : ℝ) ≤ y ^ (k + 1) * h y := by
    filter_upwards [eventually_gt_atTop a] with y hy
    exact mul_nonneg (pow_nonneg (ha.trans hy.le) _) (hnn y hy)
  have hlim_rhs : Tendsto (fun y : ℝ ↦ (2 : ℝ) ^ (k + 1) * ∫ u in Set.Ioi (y / 2), u ^ k * h u)
      atTop (𝓝 0) := by
    have ht := tendsto_integral_Ioi_zero (f := fun u ↦ u ^ k * h u) (μ := volume)
      (tendsto_id.atTop_div_const two_pos)
    simpa using ht.const_mul ((2 : ℝ) ^ (k + 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs hlower hupper

/-- **Infinite-horizon scale-score Fisher IBP**: on `(0, ∞)` when `scaleBoundaryTerm g` vanishes
at `0⁺` and `+∞`, `scaleFisherInfo g (Set.Ioi 0) = ∫ y in Set.Ioi 0, scaleScoreIntegrand g y`. -/
theorem scaleFisherInfo_Ioi_zero_eq_integral_scaleScoreIntegrand {g : ℝ → ℝ}
    (hc : ∀ y ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ 2 g y) (hpos : ∀ y ∈ Set.Ioi (0 : ℝ), g y ≠ 0)
    (h0 : Tendsto (scaleBoundaryTerm g) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (scaleBoundaryTerm g) atTop (𝓝 0))
    (hint_score : IntegrableOn (scaleScoreIntegrand g) (Set.Ioi 0))
    (hint_fisher : IntegrableOn (scaleFisherIntegrand g) (Set.Ioi 0)) :
    scaleFisherInfo g (Set.Ioi 0) = ∫ y in Set.Ioi 0, scaleScoreIntegrand g y := by
  let F : ℝ → ℝ := Function.update (scaleBoundaryTerm g) 0 0
  have hF0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
    refine continuousWithinAt_update_same.mpr ?_
    simpa [Ici_sdiff_left] using h0
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (scaleScoreIntegrand g y - scaleFisherIntegrand g y) y := by
    intro y (hy : 0 < y)
    have hd := hasDerivAt_scaleBoundaryTerm (hc y hy)
    have hdiff : HasDerivAt (scaleBoundaryTerm g)
        (scaleScoreIntegrand g y - scaleFisherIntegrand g y) y := by
      rw [← scaleScoreIntegrand_sub_deriv_scaleBoundaryTerm (hc y hy) (hpos y hy), sub_sub_cancel]
      exact hd.congr_deriv hd.deriv.symm
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hy.ne'] with z hz
    exact Function.update_of_ne hz 0 (scaleBoundaryTerm g)
  have hFinf : Tendsto F atTop (𝓝 0) := by
    refine hinf.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with y hy
    exact (Function.update_of_ne hy 0 (scaleBoundaryTerm g)).symm
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hF0 hderiv (hint_score.sub hint_fisher) hFinf
  have hFzero : F 0 = 0 := Function.update_self 0 0 (scaleBoundaryTerm g)
  rw [integral_sub hint_score hint_fisher, hFzero, sub_self, sub_eq_zero] at hI
  rw [scaleFisherInfo_def, ← hI]

/-- Nonnegativity of `scaleFisherInfo g (Set.Ioi 0)` under vanishing boundary limits and `0 ≤ g`. -/
theorem scaleFisherInfo_Ioi_zero_nonneg {g : ℝ → ℝ}
    (hc : ∀ y ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ 2 g y) (hpos : ∀ y ∈ Set.Ioi (0 : ℝ), g y ≠ 0)
    (hnn : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ g y)
    (h0 : Tendsto (scaleBoundaryTerm g) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (scaleBoundaryTerm g) atTop (𝓝 0))
    (hint_score : IntegrableOn (scaleScoreIntegrand g) (Set.Ioi 0))
    (hint_fisher : IntegrableOn (scaleFisherIntegrand g) (Set.Ioi 0)) :
    0 ≤ scaleFisherInfo g (Set.Ioi 0) := by
  rw [scaleFisherInfo_Ioi_zero_eq_integral_scaleScoreIntegrand
    hc hpos h0 hinf hint_score hint_fisher]
  exact setIntegral_nonneg measurableSet_Ioi fun y hy ↦ scaleScoreIntegrand_nonneg (hnn y hy)

/-- Exponential witness: for `g y = exp (-y)` and `1 ≤ b`, `scaleBoundaryTerm g b ≤ 0`. -/
theorem scaleBoundaryTerm_exp_neg_nonpos {b : ℝ} (hb : 1 ≤ b) :
    scaleBoundaryTerm (fun y ↦ Real.exp (-y)) b ≤ 0 := by
  have hd : deriv (fun y ↦ Real.exp (-y)) b = -Real.exp (-b) := by
    simpa using ((hasDerivAt_id b).neg.exp).deriv
  rw [scaleBoundaryTerm_def, hd,
    show b ^ 2 * -Real.exp (-b) + b * Real.exp (-b) = b * (1 - b) * Real.exp (-b) by ring]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (Real.exp_pos _).le

/-- Scale-invariance witness: for `g y = 1 / y` (`0 < y`), both `scaleScoreIntegrand g y = 0` and
`scaleBoundaryTerm g y = 0`. -/
theorem scaleScoreIntegrand_inv_eq_zero {y : ℝ} (hy : 0 < y) :
    scaleScoreIntegrand (fun x : ℝ ↦ 1 / x) y = 0 ∧
      scaleBoundaryTerm (fun x : ℝ ↦ 1 / x) y = 0 := by
  have hd : deriv (fun x : ℝ ↦ 1 / x) y = -(y ^ 2)⁻¹ := by simp [one_div]
  rw [scaleScoreIntegrand_def, scaleBoundaryTerm_def, hd]
  refine ⟨?_, ?_⟩ <;> field_simp [hy.ne'] <;> ring

end ScaleFisherInformation

end ProbabilityTheory

/-! ### 3. Stirling Exponential Taylor Remainder -/

namespace Real

section StirlingExpRemainder

/-- Explicit exponential Taylor remainder bound:
`|exp x - ∑ i ∈ range (j + 1), x ^ i / i!| ≤ |x| ^ (j + 1) * exp |x| / (j + 1)!`. -/
theorem abs_exp_sub_sum_range_le (x : ℝ) (j : ℕ) :
    |Real.exp x - ∑ i ∈ Finset.range (j + 1), x ^ i / (i.factorial : ℝ)| ≤
      |x| ^ (j + 1) * Real.exp |x| / ((j + 1).factorial : ℝ) := by
  have hsum : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have htail : HasSum (fun k : ℕ ↦ x ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℝ))
      (Real.exp x - ∑ i ∈ Finset.range (j + 1), x ^ i / (i.factorial : ℝ)) :=
    (hasSum_nat_add_iff (f := fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (j + 1)).mpr
      (by simpa only [sub_add_cancel] using hsum)
  have hrhs : HasSum (fun k : ℕ ↦ (|x| ^ (j + 1) / ((j + 1).factorial : ℝ)) *
      (|x| ^ k / (k.factorial : ℝ)))
      ((|x| ^ (j + 1) / ((j + 1).factorial : ℝ)) * Real.exp |x|) := by
    have hsum_abs : HasSum (fun k : ℕ ↦ |x| ^ k / (k.factorial : ℝ)) (Real.exp |x|) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp |x|
    exact hsum_abs.mul_left (|x| ^ (j + 1) / ((j + 1).factorial : ℝ))
  have hle := htail.norm_le_of_bounded hrhs fun k ↦ ?_
  · simpa only [Real.norm_eq_abs, div_mul_eq_mul_div] using hle
  · rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hdvd : (j + 1).factorial * k.factorial ≤ (k + (j + 1)).factorial :=
      Nat.le_of_dvd (Nat.factorial_pos _)
        (by simpa [add_comm] using Nat.factorial_mul_factorial_dvd_factorial_add (j + 1) k)
    have hprod : ((j + 1).factorial : ℝ) * (k.factorial : ℝ) ≤
        ((k + (j + 1)).factorial : ℝ) := by exact_mod_cast hdvd
    rw [pow_add, mul_comm (|x| ^ k), div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- **Stirling exponential Taylor remainder** (Guan Eq. (942)):
`|exp x - ∑ i ∈ range (j + 1), x ^ i / i!| ≤`
`exp 2 * √(j + 1) * |x| ^ (j + 1) * exp |x| / (√(2 * π) * (j + 1)!)`. -/
theorem abs_exp_sub_sum_range_le_stirling (x : ℝ) (j : ℕ) :
    |Real.exp x - ∑ i ∈ Finset.range (j + 1), x ^ i / (i.factorial : ℝ)| ≤
      Real.exp 2 * √(j + 1 : ℝ) * |x| ^ (j + 1) * Real.exp |x| /
        (√(2 * π) * ((j + 1).factorial : ℝ)) := by
  have hst : √(2 * π) ≤ Real.exp 1 := by
    have h1 := Stirling.sqrt_pi_le_stirlingSeq one_ne_zero
    rw [Stirling.stirlingSeq_one, le_div_iff₀ (Real.sqrt_pos.mpr two_pos)] at h1
    rw [Real.sqrt_mul zero_le_two, mul_comm (√2) (√π)]
    exact h1
  have hfactor : (1 : ℝ) ≤ Real.exp 2 * √(j + 1 : ℝ) / √(2 * π) := by
    rw [one_le_div (Real.sqrt_pos.mpr (by positivity))]
    have hexp : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    have hsqrt : (1 : ℝ) ≤ √(j + 1 : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos j)
    calc √(2 * π) ≤ Real.exp 1 := hst
      _ ≤ Real.exp 2 * 1 := by linarith
      _ ≤ Real.exp 2 * √(j + 1 : ℝ) := by gcongr
  calc |Real.exp x - ∑ i ∈ Finset.range (j + 1), x ^ i / (i.factorial : ℝ)|
      ≤ |x| ^ (j + 1) * Real.exp |x| / ((j + 1).factorial : ℝ) := abs_exp_sub_sum_range_le x j
    _ = 1 * (|x| ^ (j + 1) * Real.exp |x| / ((j + 1).factorial : ℝ)) := (one_mul _).symm
    _ ≤ (Real.exp 2 * √(j + 1 : ℝ) / √(2 * π)) *
          (|x| ^ (j + 1) * Real.exp |x| / ((j + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = Real.exp 2 * √(j + 1 : ℝ) * |x| ^ (j + 1) * Real.exp |x| /
          (√(2 * π) * ((j + 1).factorial : ℝ)) := by ring

/-- Quadratic specialization (`j = 2`) of the exponential Taylor remainder bound. -/
theorem abs_exp_sub_quadratic_le (x : ℝ) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤ |x| ^ 3 * Real.exp |x| / 6 := by
  have h := abs_exp_sub_sum_range_le x 2
  have hsum : (∑ i ∈ Finset.range 3, x ^ i / (i.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial_succ]
  have hfac : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by
    exact_mod_cast (by decide : (2 + 1 : ℕ).factorial = 6)
  rw [hsum, show Real.exp x - (1 + x + x ^ 2 / 2) = Real.exp x - 1 - x - x ^ 2 / 2 by ring,
    hfac] at h
  exact h

/-- Quadratic specialization (`j = 2`) of the Stirling exponential Taylor remainder bound. -/
theorem abs_exp_sub_quadratic_le_stirling (x : ℝ) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤
      Real.exp 2 * √3 * |x| ^ 3 * Real.exp |x| / (√(2 * π) * 6) := by
  have h := abs_exp_sub_sum_range_le_stirling x 2
  have hsum : (∑ i ∈ Finset.range 3, x ^ i / (i.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial_succ]
  have hfac : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by
    exact_mod_cast (by decide : (2 + 1 : ℕ).factorial = 6)
  have h3 : (((2 : ℕ) : ℝ) + 1) = 3 := by norm_num
  rw [hsum, show Real.exp x - (1 + x + x ^ 2 / 2) = Real.exp x - 1 - x - x ^ 2 / 2 by ring,
    hfac, h3] at h
  exact h

end StirlingExpRemainder

end Real

/-! ### 4. Positive-Definiteness Spectral Coercivity -/

namespace Matrix.PosDef

section PosDefCoercivity

variable {ι : Type*} [Fintype ι]

/-- **Spectral minimum-eigenvalue coercivity**: for a positive-definite real matrix `A` on a
nonempty finite index type `ι`, `(inf' eigenvalues) * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' (WithLp.ofLp ξ)`.
-/
theorem minEigenvalue_mul_norm_sq_le_toQuadraticForm' [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (ξ : EuclideanSpace ℝ ι) :
    (Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues) * ‖ξ‖ ^ 2 ≤
      A.toQuadraticForm' (WithLp.ofLp ξ) := by
  let b := hA.isHermitian.eigenvectorBasis
  let lam := hA.isHermitian.eigenvalues
  have hAeig : ∀ i : ι, Matrix.toEuclideanCLM (𝕜 := ℝ) A (b i) = lam i • b i := fun i ↦ by
    ext j
    exact congr_fun (hA.isHermitian.mulVec_eigenvectorBasis i) j
  have hAξ : Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ = ∑ i, (lam i * ⟪b i, ξ⟫_ℝ) • b i := by
    conv_lhs => rw [← b.sum_repr' ξ]
    simp [map_sum, map_smul, hAeig, smul_smul, mul_comm]
  have hinner : ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ⟫_ℝ = ∑ i, lam i * ⟪b i, ξ⟫_ℝ ^ 2 := by
    calc ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ⟫_ℝ
        = ⟪∑ i, ⟪b i, ξ⟫_ℝ • b i, ∑ j, (lam j * ⟪b j, ξ⟫_ℝ) • b j⟫_ℝ := by
          nth_rw 1 [← b.sum_repr' ξ]; rw [hAξ]
      _ = ∑ i, ∑ j, ⟪b i, ξ⟫_ℝ * (lam j * ⟪b j, ξ⟫_ℝ) * ⟪b i, b j⟫_ℝ := by
          simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]; ring_nf
      _ = ∑ i, lam i * ⟪b i, ξ⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · rw [b.inner_eq_one, mul_one]; ring
          · intro j _ hji; rw [b.inner_eq_zero hji.symm, mul_zero]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hnorm : ‖ξ‖ ^ 2 = ∑ i, ⟪b i, ξ⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right ξ).symm
  have hquad : A.toQuadraticForm' (WithLp.ofLp ξ) = ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ⟫_ℝ := by
    rw [Matrix.toQuadraticForm'_apply, Matrix.inner_toEuclideanCLM]
  rw [hquad, hinner, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (sq_nonneg _)

/-- **Quadratic coercivity (`A.toQuadraticForm'`)**: every positive-definite real matrix `A`
admits `lamMin > 0` with `lamMin * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' (WithLp.ofLp ξ)` for all
`ξ : EuclideanSpace ℝ ι` (including empty index types `IsEmpty ι`). -/
theorem exists_pos_mul_norm_sq_le_toQuadraticForm' [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) :
    ∃ lamMin > 0, ∀ ξ : EuclideanSpace ℝ ι,
      lamMin * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' (WithLp.ofLp ξ) := by
  by_cases hι : IsEmpty ι
  · exact ⟨1, one_pos, fun ξ ↦ by simp [Subsingleton.elim ξ 0, Matrix.toQuadraticForm'_apply]⟩
  · have hne : Nonempty ι := not_isEmpty_iff.mp hι
    exact ⟨Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hA.eigenvalues_pos i,
      fun ξ ↦ minEigenvalue_mul_norm_sq_le_toQuadraticForm' hA ξ⟩

/-- **Quadratic coercivity (`dotProduct` form)**: every positive-definite real matrix `A` admits
`lamMin > 0` with `lamMin * ‖ξ‖ ^ 2 ≤ dotProduct (WithLp.ofLp ξ) (A *ᵥ WithLp.ofLp ξ)`. -/
theorem exists_pos_mul_norm_sq_le_dotProduct {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ lamMin > 0, ∀ ξ : EuclideanSpace ℝ ι,
      lamMin * ‖ξ‖ ^ 2 ≤ dotProduct (WithLp.ofLp ξ) (A *ᵥ WithLp.ofLp ξ) := by
  classical
  obtain ⟨lamMin, hpos, hle⟩ := exists_pos_mul_norm_sq_le_toQuadraticForm' hA
  exact ⟨lamMin, hpos, fun ξ ↦ (hle ξ).trans_eq (Matrix.toQuadraticForm'_apply A (WithLp.ofLp ξ))⟩

/-- **Quadratic coercivity (`inner` / `toEuclideanCLM` form)**: every positive-definite real
matrix `A` admits `lamMin > 0` with `lamMin * ‖ξ‖ ^ 2 ≤ ⟪ξ, Matrix.toEuclideanCLM A ξ⟫_ℝ`. -/
theorem exists_pos_mul_norm_sq_le_inner_toEuclideanCLM [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) :
    ∃ lamMin > 0, ∀ ξ : EuclideanSpace ℝ ι,
      lamMin * ‖ξ‖ ^ 2 ≤ ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ⟫_ℝ := by
  obtain ⟨lamMin, hpos, hle⟩ := exists_pos_mul_norm_sq_le_dotProduct hA
  exact ⟨lamMin, hpos, fun ξ ↦ (hle ξ).trans_eq (Matrix.inner_toEuclideanCLM A ξ ξ).symm⟩

/-- **Compact-family coercivity** via `TauCeti.exists_uniform_quadratic_bounds`: a continuous
family of positive-definite real matrices on a compact set `s : Set X` admits uniform constants
`0 < lamMin` and `0 < lamMax` independent of `x ∈ s` and `ξ : EuclideanSpace ℝ ι`. -/
theorem exists_pos_mul_norm_sq_le_of_isCompact {X : Type*} [TopologicalSpace X]
    (A : X → Matrix ι ι ℝ) {s : Set X} (hs : IsCompact s) (hA : ContinuousOn A s)
    (hpos : ∀ x ∈ s, (A x).PosDef) :
    ∃ lamMin lamMax : ℝ, 0 < lamMin ∧ 0 < lamMax ∧ ∀ x ∈ s, ∀ ξ : EuclideanSpace ℝ ι,
      lamMin * ‖ξ‖ ^ 2 ≤ dotProduct (WithLp.ofLp ξ) (A x *ᵥ WithLp.ofLp ξ) ∧
        dotProduct (WithLp.ofLp ξ) (A x *ᵥ WithLp.ofLp ξ) ≤ lamMax * ‖ξ‖ ^ 2 := by
  classical
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  obtain ⟨a, b, ha, hb, hbound⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (fun x : s ↦ A x.val) hA.domRestrict
      fun x ↦ hpos x.val x.property
  refine ⟨a, b, ha, hb, fun x hx ξ ↦ ?_⟩
  simpa only [Matrix.toQuadraticForm'_apply] using hbound ⟨x, hx⟩ ξ

end PosDefCoercivity

end Matrix.PosDef

namespace ProbabilityTheory

/-- `[Nontrivial]` `Fin 2` positive witness: `intervalCensoringInfoMatrix (3 / 4) (1 / 4)` is
positive definite and satisfies explicit spectral coercivity with `λ_min = 2`. -/
theorem intervalCensoringInfoMatrix_witness_posDef :
    (intervalCensoringInfoMatrix (3 / 4) (1 / 4)).PosDef ∧
      ∀ ξ : EuclideanSpace ℝ (Fin 2), 2 * ‖ξ‖ ^ 2 ≤
        dotProduct (WithLp.ofLp ξ)
          (intervalCensoringInfoMatrix (3 / 4) (1 / 4) *ᵥ WithLp.ofLp ξ) := by
  refine ⟨posDef_intervalCensoringInfoMatrix (by norm_num) (by norm_num) (by norm_num), fun ξ ↦ ?_⟩
  have hq : dotProduct (WithLp.ofLp ξ)
      (intervalCensoringInfoMatrix (3 / 4) (1 / 4) *ᵥ WithLp.ofLp ξ) =
      3 * (ξ 0) ^ 2 - 2 * (ξ 0) * (ξ 1) + 3 * (ξ 1) ^ 2 := by
    change intervalCensoringQuadForm (3 / 4) (1 / 4) (WithLp.ofLp ξ) = _
    rw [intervalCensoringQuadForm_eq]; norm_num
  have hnorm : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [hq, hnorm]; nlinarith [sq_nonneg (ξ 0 - ξ 1)]

/-- `[Nontrivial]` `Fin 2` boundary witness: `intervalCensoringInfoMatrix (1 / 2) (1 / 2)` is
positive semidefinite, not positive definite, and fails positive quadratic coercivity. -/
theorem intervalCensoringInfoMatrix_witness_not_posDef :
    (intervalCensoringInfoMatrix (1 / 2) (1 / 2)).PosSemidef ∧
      ¬ (intervalCensoringInfoMatrix (1 / 2) (1 / 2)).PosDef ∧
      ¬ ∃ lamMin > 0, ∀ ξ : EuclideanSpace ℝ (Fin 2), lamMin * ‖ξ‖ ^ 2 ≤
        dotProduct (WithLp.ofLp ξ)
          (intervalCensoringInfoMatrix (1 / 2) (1 / 2) *ᵥ WithLp.ofLp ξ) := by
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hzero : dotProduct (WithLp.ofLp ξ₀)
      (intervalCensoringInfoMatrix (1 / 2) (1 / 2) *ᵥ WithLp.ofLp ξ₀) = 0 :=
    intervalCensoringQuadForm_diag_eq_zero (by norm_num) (by norm_num)
  have hnorm : ‖ξ₀‖ ^ 2 = 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [ξ₀]
  refine ⟨posSemidef_intervalCensoringInfoMatrix (by norm_num) le_rfl (by norm_num), ?_, ?_⟩
  · intro hpd
    have hne : (WithLp.ofLp ξ₀) ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [ξ₀] at this
    exact (hpd.dotProduct_mulVec_pos hne).ne' hzero
  · rintro ⟨lamMin, hpos, hle⟩
    have h := hle ξ₀
    rw [hnorm, hzero] at h
    linarith

end ProbabilityTheory
