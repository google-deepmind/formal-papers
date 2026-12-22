module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Ahlfors–Stoll Möbius Automorphisms on the Real Unit Ball

Vector-algebraic, conformal, Jacobian, and gyration theory of the Ahlfors–Stoll involutive Möbius
transformations `Real.unitBallMobius` on the open and closed unit balls of a real inner product
space `E`, together with the exact real Jacobian determinant on `EuclideanSpace ℝ (Fin n)` and the
Möbius–orthogonal composition law.

## Main declarations

* `Real.mobiusBracketSq`, `Real.unitBallMobius`: the squared Möbius bracket
  `[a, x]² = 1 - 2⟪a, x⟫_ℝ + ‖a‖² ‖x‖²` and Ahlfors–Stoll Möbius transformation `φ_a(x)` on a real
  inner product space `E`.
* `Real.mobiusBracketSq_eq`, `Real.mobiusBracketSq_symm`, `Real.mobiusBracketSq_pos`:
  sum-of-squares identity, symmetry, and strict positivity of `[a, x]²` for `a ∈ ball 0 1` and
  `x ∈ closedBall 0 1`.
* `Real.norm_unitBallMobius_sq`, `Real.one_sub_norm_unitBallMobius_sq`,
  `Real.norm_sub_unitBallMobius_sq`, `Real.mobiusBracketSq_unitBallMobius_unitBallMobius`,
  `Real.norm_sub_unitBallMobius_sq_div`: radial, chordal, bracket, and Poincaré chordal identities.
* `Real.mapsTo_ball_unitBallMobius`, `Real.mapsTo_closedBall_unitBallMobius`,
  `Real.mapsTo_sphere_unitBallMobius`, `Real.unitBallMobius_unitBallMobius`,
  `Real.linearIsometryEquiv_unitBallMobius`, `Real.contDiffAt_unitBallMobius_closedBall`,
  `Real.continuousOn_unitBallMobius_closedBall`, `Real.unitBallMobiusSphere`: domain preservation,
  involution law, orthogonal equivariance, smoothness, and boundary sphere restriction.
* `Real.hasFDerivAt_unitBallMobius_zero`, `Real.fderiv_unitBallMobius_zero`,
  `Real.norm_fderiv_unitBallMobius`, `Real.inner_fderiv_unitBallMobius`,
  `Real.abs_det_fderiv_unitBallMobius`: origin differential, conformal stretch and inner-product
  preservation, and Euclidean Jacobian determinant.
* `Real.exists_linearIsometryEquiv_unitBallMobius_comp`: Möbius–orthogonal composition (gyration)
  law `φ_a(φ_z(w)) = φ_{φ_a(z)}(U w)` on `closedBall 0 1`.
* `Real.unitBallMobius_planar_witness`: explicit planar evaluation and Jacobian benchmark on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Adel Khalfallah, Fathi Haggui, Miodrag Mateljević, *Khavinson conjecture for hyperbolic
  harmonic functions on the unit ball*, arXiv:2103.00638 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace Real

/-! ### Part 1: Squared Möbius bracket and Ahlfors–Stoll Möbius map -/

section AlgebraicIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared Ahlfors–Stoll Möbius bracket `[a, x]² = 1 - 2⟪a, x⟫_ℝ + ‖a‖² ‖x‖²` on a real inner
product space. -/
noncomputable def mobiusBracketSq (a x : E) : ℝ :=
  1 - 2 * inner ℝ a x + ‖a‖ ^ 2 * ‖x‖ ^ 2

/-- Unfolding equation for `Real.mobiusBracketSq`. -/
theorem mobiusBracketSq_def (a x : E) :
    mobiusBracketSq a x = 1 - 2 * inner ℝ a x + ‖a‖ ^ 2 * ‖x‖ ^ 2 := by rfl

@[simp] theorem mobiusBracketSq_zero_left (x : E) : mobiusBracketSq 0 x = 1 := by
  simp [mobiusBracketSq_def]

@[simp] theorem mobiusBracketSq_zero_right (a : E) : mobiusBracketSq a 0 = 1 := by
  simp [mobiusBracketSq_def]

/-- Diagonal evaluation `mobiusBracketSq a a = (1 - ‖a‖²)²`. -/
theorem mobiusBracketSq_self (a : E) : mobiusBracketSq a a = (1 - ‖a‖ ^ 2) ^ 2 := by
  rw [mobiusBracketSq_def, real_inner_self_eq_norm_sq]
  ring

/-- Symmetry `mobiusBracketSq a x = mobiusBracketSq x a`. -/
theorem mobiusBracketSq_symm (a x : E) : mobiusBracketSq a x = mobiusBracketSq x a := by
  rw [mobiusBracketSq_def, mobiusBracketSq_def, real_inner_comm, mul_comm (‖a‖ ^ 2)]

/-- Sum-of-squares decomposition `[a, x]² = (1 - ‖a‖²)(1 - ‖x‖²) + ‖x - a‖²`. -/
theorem mobiusBracketSq_eq (a x : E) :
    mobiusBracketSq a x = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) + ‖x - a‖ ^ 2 := by
  rw [mobiusBracketSq_def, norm_sub_sq_real, real_inner_comm]
  ring

/-- Cauchy–Schwarz lower bound `(1 - ‖a‖ ‖x‖)² ≤ mobiusBracketSq a x`. -/
theorem sq_one_sub_norm_mul_le_mobiusBracketSq (a x : E) :
    (1 - ‖a‖ * ‖x‖) ^ 2 ≤ mobiusBracketSq a x := by
  rw [mobiusBracketSq_def]
  nlinarith [real_inner_le_norm a x]

/-- Strict positivity `0 < mobiusBracketSq a x` for `a ∈ Metric.ball 0 1` and
`x ∈ Metric.closedBall 0 1`. -/
theorem mobiusBracketSq_pos {a x : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hx : x ∈ Metric.closedBall (0 : E) 1) :
    0 < mobiusBracketSq a x := by
  rw [mem_ball_zero_iff] at ha
  rw [mem_closedBall_zero_iff] at hx
  have hprod : ‖a‖ * ‖x‖ < 1 := by nlinarith [norm_nonneg a, norm_nonneg x]
  have hsq : 0 < (1 - ‖a‖ * ‖x‖) ^ 2 := sq_pos_of_pos (sub_pos.mpr hprod)
  exact hsq.trans_le (sq_one_sub_norm_mul_le_mobiusBracketSq a x)

/-- Nonvanishing `mobiusBracketSq a x ≠ 0` for `a ∈ Metric.ball 0 1` and
`x ∈ Metric.closedBall 0 1`. -/
theorem mobiusBracketSq_ne_zero {a x : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hx : x ∈ Metric.closedBall (0 : E) 1) :
    mobiusBracketSq a x ≠ 0 :=
  (mobiusBracketSq_pos ha hx).ne'

/-- Ahlfors–Stoll involutive Möbius transformation
`φ_a(x) = [a, x]⁻² ((1 - 2⟪a, x⟫_ℝ + ‖x‖²) a - (1 - ‖a‖²) x)` on a real inner product space `E`. -/
noncomputable def unitBallMobius (a x : E) : E :=
  (mobiusBracketSq a x)⁻¹ • ((1 - 2 * inner ℝ a x + ‖x‖ ^ 2) • a - (1 - ‖a‖ ^ 2) • x)

/-- Unfolding equation for `Real.unitBallMobius`. -/
theorem unitBallMobius_def (a x : E) :
    unitBallMobius a x =
      (mobiusBracketSq a x)⁻¹ • ((1 - 2 * inner ℝ a x + ‖x‖ ^ 2) • a - (1 - ‖a‖ ^ 2) • x) := by
  rfl

@[simp] theorem unitBallMobius_zero_left (x : E) : unitBallMobius (0 : E) x = -x := by
  simp [unitBallMobius_def]

@[simp] theorem unitBallMobius_zero_right (a : E) : unitBallMobius a 0 = a := by
  simp [unitBallMobius_def]

private lemma norm_linComb3_sq (α β γ : ℝ) (a x y : E) :
    ‖α • a + β • x + γ • y‖ ^ 2 =
      α ^ 2 * ‖a‖ ^ 2 + β ^ 2 * ‖x‖ ^ 2 + γ ^ 2 * ‖y‖ ^ 2 +
        2 * α * β * inner ℝ a x + 2 * α * γ * inner ℝ a y + 2 * β * γ * inner ℝ x y := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  rw [real_inner_comm x a, real_inner_comm y a, real_inner_comm y x]
  ring

private lemma norm_numerator_unitBallMobius_sq (a x : E) :
    ‖(1 - 2 * inner ℝ a x + ‖x‖ ^ 2) • a - (1 - ‖a‖ ^ 2) • x‖ ^ 2 =
      mobiusBracketSq a x * ‖x - a‖ ^ 2 := by
  have h := norm_linComb3_sq (1 - 2 * inner ℝ a x + ‖x‖ ^ 2) (-(1 - ‖a‖ ^ 2)) 0 a x 0
  simp only [zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, zero_pow two_ne_zero, mul_zero,
    inner_zero_right] at h
  rw [h, mobiusBracketSq_def, norm_sub_sq_real, real_inner_comm]
  ring

/-- Squared norm formula `‖φ_a(x)‖² = ‖x - a‖² / [a, x]²` whenever `mobiusBracketSq a x ≠ 0`. -/
theorem norm_unitBallMobius_sq_of_ne_zero {a x : E} (h : mobiusBracketSq a x ≠ 0) :
    ‖unitBallMobius a x‖ ^ 2 = ‖x - a‖ ^ 2 / mobiusBracketSq a x := by
  rw [unitBallMobius_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_numerator_unitBallMobius_sq, inv_pow]
  field_simp [h]

/-- Squared norm formula `‖φ_a(x)‖² = ‖x - a‖² / [a, x]²` for `a ∈ Metric.ball 0 1` and
`x ∈ Metric.closedBall 0 1`. -/
theorem norm_unitBallMobius_sq {a x : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hx : x ∈ Metric.closedBall (0 : E) 1) :
    ‖unitBallMobius a x‖ ^ 2 = ‖x - a‖ ^ 2 / mobiusBracketSq a x :=
  norm_unitBallMobius_sq_of_ne_zero (mobiusBracketSq_ne_zero ha hx)

/-- Fundamental radial identity `1 - ‖φ_a(x)‖² = (1 - ‖a‖²)(1 - ‖x‖²) / [a, x]²` whenever
`mobiusBracketSq a x ≠ 0`. -/
theorem one_sub_norm_unitBallMobius_sq_of_ne_zero {a x : E} (h : mobiusBracketSq a x ≠ 0) :
    1 - ‖unitBallMobius a x‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) / mobiusBracketSq a x := by
  rw [norm_unitBallMobius_sq_of_ne_zero h, one_sub_div h]
  congr 1
  linarith [mobiusBracketSq_eq a x]

/-- Fundamental radial identity `1 - ‖φ_a(x)‖² = (1 - ‖a‖²)(1 - ‖x‖²) / [a, x]²` for
`a ∈ Metric.ball 0 1` and `x ∈ Metric.closedBall 0 1`. -/
theorem one_sub_norm_unitBallMobius_sq {a x : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hx : x ∈ Metric.closedBall (0 : E) 1) :
    1 - ‖unitBallMobius a x‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) / mobiusBracketSq a x :=
  one_sub_norm_unitBallMobius_sq_of_ne_zero (mobiusBracketSq_ne_zero ha hx)

/-- For `a ∈ Metric.ball (0 : E) 1`, `unitBallMobius a a = 0`. -/
@[simp] theorem unitBallMobius_self {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    unitBallMobius a a = 0 := by
  have ha1 : 1 - ‖a‖ ^ 2 ≠ 0 := by
    rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have h := one_sub_norm_unitBallMobius_sq ha (ball_subset_closedBall ha)
  rw [mobiusBracketSq_self, ← sq, div_self (pow_ne_zero 2 ha1), sub_eq_self, sq_eq_zero_iff,
    norm_eq_zero] at h
  exact h

/-- Chordal distance identity
`‖φ_a(x) - φ_a(y)‖² = (1 - ‖a‖²)² ‖x - y‖² / ([a, x]² [a, y]²)` whenever both denominators are
nonzero. -/
theorem norm_sub_unitBallMobius_sq_of_ne_zero {a x y : E}
    (hx : mobiusBracketSq a x ≠ 0) (hy : mobiusBracketSq a y ≠ 0) :
    ‖unitBallMobius a x - unitBallMobius a y‖ ^ 2 =
      (1 - ‖a‖ ^ 2) ^ 2 * ‖x - y‖ ^ 2 / (mobiusBracketSq a x * mobiusBracketSq a y) := by
  set Bx := mobiusBracketSq a x
  set By := mobiusBracketSq a y
  set cx := inner ℝ a x
  set cy := inner ℝ a y
  set α := ‖x‖ ^ 2 - ‖y‖ ^ 2 - 2 * ‖x‖ ^ 2 * cy + 2 * ‖y‖ ^ 2 * cx
  have hnum :
      By • ((1 - 2 * cx + ‖x‖ ^ 2) • a - (1 - ‖a‖ ^ 2) • x) -
          Bx • ((1 - 2 * cy + ‖y‖ ^ 2) • a - (1 - ‖a‖ ^ 2) • y) =
        (1 - ‖a‖ ^ 2) • (α • a + (-By) • x + Bx • y) := by
    have hcoeff :
        By * (1 - 2 * cx + ‖x‖ ^ 2) - Bx * (1 - 2 * cy + ‖y‖ ^ 2) = (1 - ‖a‖ ^ 2) * α := by
      dsimp only [Bx, By, cx, cy, α]
      rw [mobiusBracketSq_def, mobiusBracketSq_def]
      ring
    have h1 : By • ((1 - 2 * cx + ‖x‖ ^ 2) • a - (1 - ‖a‖ ^ 2) • x) -
        Bx • ((1 - 2 * cy + ‖y‖ ^ 2) • a - (1 - ‖a‖ ^ 2) • y) =
        (By * (1 - 2 * cx + ‖x‖ ^ 2) - Bx * (1 - 2 * cy + ‖y‖ ^ 2)) • a +
          (-(By * (1 - ‖a‖ ^ 2))) • x + (Bx * (1 - ‖a‖ ^ 2)) • y := by
      rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, sub_smul, neg_smul]
      abel
    have h2 : (1 - ‖a‖ ^ 2) • (α • a + (-By) • x + Bx • y) =
        ((1 - ‖a‖ ^ 2) * α) • a + ((1 - ‖a‖ ^ 2) * (-By)) • x + ((1 - ‖a‖ ^ 2) * Bx) • y := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    rw [h1, h2, hcoeff,
      show -(By * (1 - ‖a‖ ^ 2)) = (1 - ‖a‖ ^ 2) * (-By) by ring,
      show Bx * (1 - ‖a‖ ^ 2) = (1 - ‖a‖ ^ 2) * Bx by ring]
  have hdiff : unitBallMobius a x - unitBallMobius a y =
      ((Bx * By)⁻¹ * (1 - ‖a‖ ^ 2)) • (α • a + (-By) • x + Bx • y) := by
    rw [unitBallMobius_def, unitBallMobius_def]
    change Bx⁻¹ • ((1 - 2 * cx + ‖x‖ ^ 2) • a - (1 - ‖a‖ ^ 2) • x) -
        By⁻¹ • ((1 - 2 * cy + ‖y‖ ^ 2) • a - (1 - ‖a‖ ^ 2) • y) = _
    rw [show Bx⁻¹ = (Bx * By)⁻¹ * By by field_simp [hx, hy],
      show By⁻¹ = (Bx * By)⁻¹ * Bx by field_simp [hx, hy],
      mul_smul, mul_smul, ← smul_sub, hnum, smul_smul]
  have hV : ‖α • a + (-By) • x + Bx • y‖ ^ 2 = Bx * By * ‖x - y‖ ^ 2 := by
    rw [norm_linComb3_sq, norm_sub_sq_real]
    dsimp only [α, Bx, By, cx, cy]
    rw [mobiusBracketSq_def, mobiusBracketSq_def]
    ring
  rw [hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hV, mul_pow, inv_pow]
  field_simp [hx, hy]

/-- Chordal distance identity
`‖φ_a(x) - φ_a(y)‖² = (1 - ‖a‖²)² ‖x - y‖² / ([a, x]² [a, y]²)` on `Metric.closedBall 0 1`. -/
theorem norm_sub_unitBallMobius_sq {a x y : E}
    (ha : a ∈ Metric.ball (0 : E) 1)
    (hx : x ∈ Metric.closedBall (0 : E) 1) (hy : y ∈ Metric.closedBall (0 : E) 1) :
    ‖unitBallMobius a x - unitBallMobius a y‖ ^ 2 =
      (1 - ‖a‖ ^ 2) ^ 2 * ‖x - y‖ ^ 2 / (mobiusBracketSq a x * mobiusBracketSq a y) :=
  norm_sub_unitBallMobius_sq_of_ne_zero
    (mobiusBracketSq_ne_zero ha hx) (mobiusBracketSq_ne_zero ha hy)

/-- Transformation law for the squared Möbius bracket whenever denominators are nonzero:
`[φ_a(x), φ_a(y)]² = (1 - ‖a‖²)² [x, y]² / ([a, x]² [a, y]²)`. -/
theorem mobiusBracketSq_unitBallMobius_unitBallMobius_of_ne_zero {a x y : E}
    (hx : mobiusBracketSq a x ≠ 0) (hy : mobiusBracketSq a y ≠ 0) :
    mobiusBracketSq (unitBallMobius a x) (unitBallMobius a y) =
      (1 - ‖a‖ ^ 2) ^ 2 * mobiusBracketSq x y / (mobiusBracketSq a x * mobiusBracketSq a y) := by
  rw [mobiusBracketSq_eq (unitBallMobius a x) (unitBallMobius a y),
    one_sub_norm_unitBallMobius_sq_of_ne_zero hx,
    one_sub_norm_unitBallMobius_sq_of_ne_zero hy,
    norm_sub_unitBallMobius_sq_of_ne_zero hy hx,
    mobiusBracketSq_eq x y]
  field_simp [hx, hy]

/-- Transformation law for the squared Möbius bracket on `Metric.closedBall 0 1`:
`[φ_a(x), φ_a(y)]² = (1 - ‖a‖²)² [x, y]² / ([a, x]² [a, y]²)`. -/
theorem mobiusBracketSq_unitBallMobius_unitBallMobius {a x y : E}
    (ha : a ∈ Metric.ball (0 : E) 1)
    (hx : x ∈ Metric.closedBall (0 : E) 1) (hy : y ∈ Metric.closedBall (0 : E) 1) :
    mobiusBracketSq (unitBallMobius a x) (unitBallMobius a y) =
      (1 - ‖a‖ ^ 2) ^ 2 * mobiusBracketSq x y / (mobiusBracketSq a x * mobiusBracketSq a y) :=
  mobiusBracketSq_unitBallMobius_unitBallMobius_of_ne_zero
    (mobiusBracketSq_ne_zero ha hx) (mobiusBracketSq_ne_zero ha hy)

/-- Reciprocal bracket identity `[a, φ_a(x)]² = (1 - ‖a‖²)² / [a, x]²` whenever
`mobiusBracketSq a x ≠ 0`. -/
theorem mobiusBracketSq_unitBallMobius_right {a x : E} (hx : mobiusBracketSq a x ≠ 0) :
    mobiusBracketSq a (unitBallMobius a x) = (1 - ‖a‖ ^ 2) ^ 2 / mobiusBracketSq a x := by
  have h := mobiusBracketSq_unitBallMobius_unitBallMobius_of_ne_zero (a := a) (x := x) (y := 0)
    hx (by simp)
  simpa [mobiusBracketSq_symm] using h

/-- Poincaré chordal invariant preservation on `Metric.ball 0 1`:
`‖φ_a(x) - φ_a(y)‖² / ((1 - ‖φ_a(x)‖²)(1 - ‖φ_a(y)‖²)) = ‖x - y‖² / ((1 - ‖x‖²)(1 - ‖y‖²))`. -/
theorem norm_sub_unitBallMobius_sq_div {a x y : E}
    (ha : a ∈ Metric.ball (0 : E) 1)
    (hx : x ∈ Metric.ball (0 : E) 1) (hy : y ∈ Metric.ball (0 : E) 1) :
    ‖unitBallMobius a x - unitBallMobius a y‖ ^ 2 /
        ((1 - ‖unitBallMobius a x‖ ^ 2) * (1 - ‖unitBallMobius a y‖ ^ 2)) =
      ‖x - y‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
  have ha1 : 1 - ‖a‖ ^ 2 ≠ 0 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hx1 : 1 - ‖x‖ ^ 2 ≠ 0 := by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  have hy1 : 1 - ‖y‖ ^ 2 ≠ 0 := by rw [mem_ball_zero_iff] at hy; nlinarith [norm_nonneg y]
  have hBx : mobiusBracketSq a x ≠ 0 := mobiusBracketSq_ne_zero ha (ball_subset_closedBall hx)
  have hBy : mobiusBracketSq a y ≠ 0 := mobiusBracketSq_ne_zero ha (ball_subset_closedBall hy)
  rw [norm_sub_unitBallMobius_sq_of_ne_zero hBx hBy,
    one_sub_norm_unitBallMobius_sq_of_ne_zero hBx,
    one_sub_norm_unitBallMobius_sq_of_ne_zero hBy]
  field_simp [ha1, hx1, hy1, hBx, hBy]

end AlgebraicIdentities

/-! ### Part 2: Domain preservation, involution, smoothness, and boundary restriction -/

section RegularityAndInvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] theorem mobiusBracketSq_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (a x : E) :
    mobiusBracketSq (U a) (U x) = mobiusBracketSq a x := by
  simp [mobiusBracketSq_def, U.inner_map_map, U.norm_map]

/-- Orthogonal equivariance `U (unitBallMobius a x) = unitBallMobius (U a) (U x)` for every
surjective real-linear isometry `U : E ≃ₗᵢ[ℝ] E`. -/
theorem linearIsometryEquiv_unitBallMobius (U : E ≃ₗᵢ[ℝ] E) (a x : E) :
    U (unitBallMobius a x) = unitBallMobius (U a) (U x) := by
  simp [unitBallMobius_def, map_smul, map_sub, U.inner_map_map, U.norm_map]

/-- `unitBallMobius a` maps `Metric.ball (0 : E) 1` into itself for `a ∈ Metric.ball (0 : E) 1`. -/
theorem mapsTo_ball_unitBallMobius {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    MapsTo (unitBallMobius a) (Metric.ball (0 : E) 1) (Metric.ball (0 : E) 1) := by
  intro x hx
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  have hB : 0 < mobiusBracketSq a x := mobiusBracketSq_pos ha (ball_subset_closedBall hx)
  have hpos : 0 < 1 - ‖unitBallMobius a x‖ ^ 2 := by
    rw [one_sub_norm_unitBallMobius_sq ha (ball_subset_closedBall hx)]
    positivity
  rw [mem_ball_zero_iff]
  by_contra hge
  push Not at hge
  nlinarith

/-- `unitBallMobius a` maps `Metric.closedBall (0 : E) 1` into itself for
`a ∈ Metric.ball (0 : E) 1`. -/
theorem mapsTo_closedBall_unitBallMobius {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    MapsTo (unitBallMobius a) (Metric.closedBall (0 : E) 1) (Metric.closedBall (0 : E) 1) := by
  intro x hx
  have ha1 : 0 ≤ 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hx1 : 0 ≤ 1 - ‖x‖ ^ 2 := by rw [mem_closedBall_zero_iff] at hx; nlinarith [norm_nonneg x]
  have hB : 0 < mobiusBracketSq a x := mobiusBracketSq_pos ha hx
  have hnn : 0 ≤ 1 - ‖unitBallMobius a x‖ ^ 2 := by
    rw [one_sub_norm_unitBallMobius_sq ha hx]
    positivity
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg (unitBallMobius a x)]

/-- `unitBallMobius a` maps `Metric.sphere (0 : E) 1` into itself for
`a ∈ Metric.ball (0 : E) 1`. -/
theorem mapsTo_sphere_unitBallMobius {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    MapsTo (unitBallMobius a) (Metric.sphere (0 : E) 1) (Metric.sphere (0 : E) 1) := by
  intro x hx
  have h0 : 1 - ‖unitBallMobius a x‖ ^ 2 = 0 := by
    rw [one_sub_norm_unitBallMobius_sq ha (sphere_subset_closedBall hx),
      mem_sphere_zero_iff_norm.mp hx]
    simp
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (unitBallMobius a x)]

/-- Involution law `unitBallMobius a (unitBallMobius a x) = x` for `a ∈ Metric.ball (0 : E) 1` and
`x ∈ Metric.closedBall (0 : E) 1`. -/
@[simp] theorem unitBallMobius_unitBallMobius {a x : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hx : x ∈ Metric.closedBall (0 : E) 1) :
    unitBallMobius a (unitBallMobius a x) = x := by
  set y := unitBallMobius a x
  set A := ‖a‖ ^ 2
  set X := ‖x‖ ^ 2
  set c := inner ℝ a x
  set B := mobiusBracketSq a x
  have hB : B ≠ 0 := mobiusBracketSq_ne_zero ha hx
  have hA1 : 1 - A ≠ 0 := by
    dsimp only [A]; rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hy_norm : ‖y‖ ^ 2 = (A - 2 * c + X) / B := by
    rw [norm_unitBallMobius_sq ha hx, norm_sub_sq_real, real_inner_comm]
    dsimp only [A, X, c, B]; ring_nf
  have hay : inner ℝ a y = (A - c - A * c + A * X) / B := by
    dsimp only [y]
    rw [unitBallMobius_def, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    dsimp only [A, X, c, B]
    field_simp [hB]
    ring
  have hBy : mobiusBracketSq a y = (1 - A) ^ 2 / B := mobiusBracketSq_unitBallMobius_right hB
  have hcoeff : 1 - 2 * inner ℝ a y + ‖y‖ ^ 2 = (1 - A) * (1 - 2 * c + X) / B := by
    rw [hay, hy_norm]
    field_simp [hB]
    dsimp only [A, X, c, B]
    rw [mobiusBracketSq_def]
    ring
  have hnum_y :
      ((1 - A) * (1 - 2 * c + X) / B) • a - (1 - A) • y = ((1 - A) ^ 2 / B) • x := by
    dsimp only [y]
    rw [unitBallMobius_def]
    change ((1 - A) * (1 - 2 * c + X) / B) • a -
        (1 - A) • (B⁻¹ • ((1 - 2 * c + X) • a - (1 - A) • x)) = _
    rw [smul_smul, smul_sub, smul_smul, smul_smul,
      show (1 - A) * B⁻¹ * (1 - 2 * c + X) = (1 - A) * (1 - 2 * c + X) / B by ring,
      sub_sub_cancel, show (1 - A) * B⁻¹ * (1 - A) = (1 - A) ^ 2 / B by ring]
  rw [unitBallMobius_def, hBy, hcoeff, hnum_y, smul_smul,
    inv_mul_cancel₀ (div_ne_zero (pow_ne_zero 2 hA1) hB), one_smul]

private lemma contDiff_mobiusBracketSq (a : E) {k : WithTop ℕ∞} :
    ContDiff ℝ k (mobiusBracketSq a) := by
  have hL : ContDiff ℝ k (innerSL ℝ a) := (innerSL ℝ a).contDiff
  have hN : ContDiff ℝ k (fun w : E ↦ ‖w‖ ^ 2) := contDiff_norm_sq ℝ
  exact (contDiff_const.sub (contDiff_const.mul hL)).add (contDiff_const.mul hN)

/-- `unitBallMobius a` is `C^k` over `ℝ` at any point `x` where `mobiusBracketSq a x ≠ 0`. -/
theorem contDiffAt_unitBallMobius_of_ne_zero {a x : E} (h : mobiusBracketSq a x ≠ 0)
    {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (unitBallMobius a) x := by
  have hB : ContDiffAt ℝ k (mobiusBracketSq a) x := (contDiff_mobiusBracketSq a).contDiffAt
  have hL : ContDiffAt ℝ k (innerSL ℝ a) x := (innerSL ℝ a).contDiff.contDiffAt
  have hN : ContDiffAt ℝ k (fun w : E ↦ ‖w‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hnum : ContDiffAt ℝ k
      (fun w : E ↦ (1 - 2 * inner ℝ a w + ‖w‖ ^ 2) • a - (1 - ‖a‖ ^ 2) • w) x :=
    (((contDiffAt_const.sub (contDiffAt_const.mul hL)).add hN).smul contDiffAt_const).sub
      (contDiffAt_const.smul contDiffAt_id)
  exact (hB.inv h).smul hnum

/-- For `a ∈ Metric.ball (0 : E) 1` and `x ∈ Metric.closedBall (0 : E) 1`, `unitBallMobius a` is
`C^k` over `ℝ` at `x`. -/
theorem contDiffAt_unitBallMobius_closedBall {a x : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hx : x ∈ Metric.closedBall (0 : E) 1) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (unitBallMobius a) x :=
  contDiffAt_unitBallMobius_of_ne_zero (mobiusBracketSq_ne_zero ha hx)

/-- `unitBallMobius a` is continuous on `Metric.closedBall (0 : E) 1` for
`a ∈ Metric.ball (0 : E) 1`. -/
theorem continuousOn_unitBallMobius_closedBall {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    ContinuousOn (unitBallMobius a) (Metric.closedBall (0 : E) 1) :=
  fun _ hx ↦ (contDiffAt_unitBallMobius_closedBall ha hx (k := 0)).continuousAt.continuousWithinAt

/-- Restriction of the Ahlfors–Stoll Möbius involution `unitBallMobius a` to
`Metric.sphere (0 : E) 1`. -/
noncomputable def unitBallMobiusSphere {a : E} (ha : a ∈ Metric.ball (0 : E) 1)
    (η : Metric.sphere (0 : E) 1) : Metric.sphere (0 : E) 1 :=
  ⟨unitBallMobius a η, mapsTo_sphere_unitBallMobius ha η.property⟩

/-- Unfolding equation for `Real.unitBallMobiusSphere`. -/
theorem unitBallMobiusSphere_def {a : E} (ha : a ∈ Metric.ball (0 : E) 1)
    (η : Metric.sphere (0 : E) 1) :
    unitBallMobiusSphere ha η =
      ⟨unitBallMobius a η, mapsTo_sphere_unitBallMobius ha η.property⟩ := by rfl

@[simp] theorem coe_unitBallMobiusSphere {a : E} (ha : a ∈ Metric.ball (0 : E) 1)
    (η : Metric.sphere (0 : E) 1) :
    (unitBallMobiusSphere ha η : E) = unitBallMobius a η := by rfl

/-- `unitBallMobiusSphere ha` is an involution on `Metric.sphere (0 : E) 1`. -/
theorem unitBallMobiusSphere_involutive {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    Function.Involutive (unitBallMobiusSphere ha) := fun η ↦
  Subtype.ext (unitBallMobius_unitBallMobius ha (sphere_subset_closedBall η.property))

@[simp] theorem unitBallMobiusSphere_unitBallMobiusSphere {a : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (η : Metric.sphere (0 : E) 1) :
    unitBallMobiusSphere ha (unitBallMobiusSphere ha η) = η :=
  unitBallMobiusSphere_involutive ha η

/-- `unitBallMobiusSphere ha` is continuous on `Metric.sphere (0 : E) 1`. -/
theorem continuous_unitBallMobiusSphere {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    Continuous (unitBallMobiusSphere ha) :=
  ((continuousOn_unitBallMobius_closedBall ha).comp_continuous continuous_subtypeVal
    fun η ↦ sphere_subset_closedBall η.property).subtype_mk _

/-- `unitBallMobiusSphere ha` is Borel-measurable on `Metric.sphere (0 : E) 1`. -/
theorem measurable_unitBallMobiusSphere [MeasurableSpace E] [BorelSpace E]
    {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    Measurable (unitBallMobiusSphere ha) :=
  (continuous_unitBallMobiusSphere ha).measurable

end RegularityAndInvolution

/-! ### Part 3: Origin differential, conformality, Jacobian, and Möbius–orthogonal composition -/

section ConformalityAndComposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At the origin, `unitBallMobius a` has Fréchet derivative
`-(1 - ‖a‖²) • ContinuousLinearMap.id ℝ E`. -/
theorem hasFDerivAt_unitBallMobius_zero (a : E) :
    HasFDerivAt (unitBallMobius a) (-(1 - ‖a‖ ^ 2) • ContinuousLinearMap.id ℝ E) 0 := by
  have hnsq : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
    simpa using (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt
  have hlin : HasFDerivAt (fun w : E ↦ 1 - 2 * inner ℝ a w) ((-2 : ℝ) • innerSL ℝ a) 0 := by
    refine (((innerSL ℝ a).hasFDerivAt.const_mul (2 : ℝ)).const_sub (1 : ℝ)).congr_fderiv ?_
    ext v
    change -(2 * inner ℝ a v) = -2 * inner ℝ a v
    ring
  have hB : HasFDerivAt (mobiusBracketSq a) ((-2 : ℝ) • innerSL ℝ a) 0 := by
    have hsum := hlin.add (hnsq.const_mul (‖a‖ ^ 2))
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
    · simp [mobiusBracketSq_def]
    · ext v; simp
  have hB0 : mobiusBracketSq a 0 ≠ 0 := by simp
  have hBinv : HasFDerivAt (fun w : E ↦ (mobiusBracketSq a w)⁻¹) ((2 : ℝ) • innerSL ℝ a) 0 := by
    refine ((hasDerivAt_inv hB0).comp_hasFDerivAt 0 hB).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      mobiusBracketSq_zero_right, smul_eq_mul]
    norm_num
  have hnum : HasFDerivAt (fun w : E ↦ (1 - 2 * inner ℝ a w + ‖w‖ ^ 2) • a - (1 - ‖a‖ ^ 2) • w)
      (((-2 : ℝ) • innerSL ℝ a).smulRight a - (1 - ‖a‖ ^ 2) • ContinuousLinearMap.id ℝ E) 0 := by
    have h1 : HasFDerivAt (fun w : E ↦ 1 - 2 * inner ℝ a w + ‖w‖ ^ 2)
        ((-2 : ℝ) • innerSL ℝ a) 0 := by
      have hsum := hlin.add hnsq
      refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      ext v; simp
    exact (h1.smul_const a).sub ((hasFDerivAt_id (0 : E)).const_smul (1 - ‖a‖ ^ 2))
  refine (hBinv.smul hnum).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, mobiusBracketSq_zero_right, inv_one, one_smul, inner_zero_right, mul_zero,
    sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, smul_zero, smul_eq_mul]
  have hcancel : (-2 * inner ℝ a v) • a + (2 * inner ℝ a v) • a = 0 := by
    rw [← add_smul]
    have h0 : (-2 : ℝ) * inner ℝ a v + 2 * inner ℝ a v = 0 := by ring
    rw [h0, zero_smul]
  calc
    (-2 * inner ℝ a v) • a - (1 - ‖a‖ ^ 2) • v + (2 * inner ℝ a v) • a
      = ((-2 * inner ℝ a v) • a + (2 * inner ℝ a v) • a) - (1 - ‖a‖ ^ 2) • v := by abel
    _ = -(1 - ‖a‖ ^ 2) • v := by rw [hcancel, zero_sub, neg_smul]

/-- Explicit Fréchet derivative `fderiv ℝ (unitBallMobius a) 0 = -(1 - ‖a‖²) • id`. -/
@[simp] theorem fderiv_unitBallMobius_zero (a : E) :
    fderiv ℝ (unitBallMobius a) 0 = -(1 - ‖a‖ ^ 2) • ContinuousLinearMap.id ℝ E :=
  (hasFDerivAt_unitBallMobius_zero a).fderiv

/-- Conformal stretch formula `‖Dφ_a(x) v‖ = ((1 - ‖a‖²) / [a, x]²) ‖v‖` for
`a ∈ Metric.ball (0 : E) 1` and `x ∈ Metric.closedBall (0 : E) 1`. -/
theorem norm_fderiv_unitBallMobius {a x : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hx : x ∈ Metric.closedBall (0 : E) 1) (v : E) :
    ‖fderiv ℝ (unitBallMobius a) x v‖ = ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) * ‖v‖ := by
  have hd : DifferentiableAt ℝ (unitBallMobius a) x :=
    (contDiffAt_unitBallMobius_closedBall ha hx (k := 1)).differentiableAt one_ne_zero
  have hcurve : HasDerivAt (fun t : ℝ ↦ unitBallMobius a (x + t • v))
      (fderiv ℝ (unitBallMobius a) x v) 0 := by
    have hx0 : HasFDerivAt (unitBallMobius a) (fderiv ℝ (unitBallMobius a) x)
        (x + (0 : ℝ) • v) := by simpa using hd.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact hx0.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (unitBallMobius a (x + t • v) - unitBallMobius a x))
      (𝓝[≠] 0) (𝓝 (fderiv ℝ (unitBallMobius a) x v)) := by
    simpa using hcurve.tendsto_slope_zero
  have hnorm_lhs : Tendsto
      (fun t : ℝ ↦ ‖t⁻¹ • (unitBallMobius a (x + t • v) - unitBallMobius a x)‖ ^ 2)
      (𝓝[≠] 0) (𝓝 (‖fderiv ℝ (unitBallMobius a) x v‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp hslope
  have hBx_pos : 0 < mobiusBracketSq a x := mobiusBracketSq_pos ha hx
  have hBt_cont : Continuous (fun t : ℝ ↦ mobiusBracketSq a (x + t • v)) :=
    (contDiff_mobiusBracketSq a (k := 0)).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hBt_tendsto : Tendsto (fun t : ℝ ↦ mobiusBracketSq a (x + t • v))
      (𝓝 0) (𝓝 (mobiusBracketSq a x)) := by
    simpa using hBt_cont.tendsto 0
  have hBt_ne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ mobiusBracketSq a (x + t • v) ≠ 0 := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    exact (tendsto_nhdsWithin_of_tendsto_nhds hBt_tendsto).eventually_ne hBx_pos.ne'
  have heq :
      (fun t : ℝ ↦ ‖t⁻¹ • (unitBallMobius a (x + t • v) - unitBallMobius a x)‖ ^ 2) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ (1 - ‖a‖ ^ 2) ^ 2 * ‖v‖ ^ 2 /
          (mobiusBracketSq a (x + t • v) * mobiusBracketSq a x) := by
    filter_upwards [hBt_ne] with t ⟨ht0, hBt⟩
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      norm_sub_unitBallMobius_sq_of_ne_zero hBt hBx_pos.ne', add_sub_cancel_left, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp [ht0, hBt, hBx_pos.ne']
  have hnorm_rhs : Tendsto
      (fun t : ℝ ↦ (1 - ‖a‖ ^ 2) ^ 2 * ‖v‖ ^ 2 /
        (mobiusBracketSq a (x + t • v) * mobiusBracketSq a x))
      (𝓝[≠] 0) (𝓝 ((((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) * ‖v‖) ^ 2)) := by
    have hden : Tendsto (fun t : ℝ ↦ mobiusBracketSq a (x + t • v) * mobiusBracketSq a x)
        (𝓝[≠] 0) (𝓝 (mobiusBracketSq a x * mobiusBracketSq a x)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds hBt_tendsto).mul tendsto_const_nhds
    have hdiv := (tendsto_const_nhds (x := (1 - ‖a‖ ^ 2) ^ 2 * ‖v‖ ^ 2)).div hden
      (mul_ne_zero hBx_pos.ne' hBx_pos.ne')
    convert hdiv using 2
    field_simp [hBx_pos.ne']
  have hsq_eq : ‖fderiv ℝ (unitBallMobius a) x v‖ ^ 2 =
      (((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) * ‖v‖) ^ 2 :=
    tendsto_nhds_unique (hnorm_lhs.congr' heq) hnorm_rhs
  have ha1 : 0 ≤ 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hrhs_nn : 0 ≤ ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) * ‖v‖ := by positivity
  exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq_eq

/-- Conformal inner-product preservation:
`⟪Dφ_a(x) u, Dφ_a(x) v⟫_ℝ = ((1 - ‖a‖²) / [a, x]²)² ⟪u, v⟫_ℝ` for `a ∈ Metric.ball (0 : E) 1` and
`x ∈ Metric.closedBall (0 : E) 1`. -/
theorem inner_fderiv_unitBallMobius {a x : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hx : x ∈ Metric.closedBall (0 : E) 1) (u v : E) :
    inner ℝ (fderiv ℝ (unitBallMobius a) x u) (fderiv ℝ (unitBallMobius a) x v) =
      ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) ^ 2 * inner ℝ u v := by
  set L := fderiv ℝ (unitBallMobius a) x
  have hadd := norm_fderiv_unitBallMobius ha hx (u + v)
  have hu := norm_fderiv_unitBallMobius ha hx u
  have hv := norm_fderiv_unitBallMobius ha hx v
  have h1 : ‖L (u + v)‖ ^ 2 = (((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) * ‖u + v‖) ^ 2 := by
    rw [hadd]
  rw [map_add, norm_add_sq_real, mul_pow, norm_add_sq_real, hu, hv] at h1
  linarith

/-- Infinitesimal Poincaré metric invariance on `Metric.ball (0 : E) 1`:
`‖Dφ_a(x) v‖ / (1 - ‖φ_a(x)‖²) = ‖v‖ / (1 - ‖x‖²)`. -/
theorem norm_fderiv_unitBallMobius_div_one_sub_norm_sq {a x : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hx : x ∈ Metric.ball (0 : E) 1) (v : E) :
    ‖fderiv ℝ (unitBallMobius a) x v‖ / (1 - ‖unitBallMobius a x‖ ^ 2) =
      ‖v‖ / (1 - ‖x‖ ^ 2) := by
  have ha1 : 1 - ‖a‖ ^ 2 ≠ 0 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hx1 : 1 - ‖x‖ ^ 2 ≠ 0 := by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  have hB : mobiusBracketSq a x ≠ 0 := mobiusBracketSq_ne_zero ha (ball_subset_closedBall hx)
  rw [norm_fderiv_unitBallMobius ha (ball_subset_closedBall hx),
    one_sub_norm_unitBallMobius_sq ha (ball_subset_closedBall hx)]
  field_simp [ha1, hx1, hB]

/-- **Möbius–Orthogonal Composition (Gyration) Law**: for any `a, z ∈ Metric.ball (0 : E) 1`, there
exists a surjective real-linear isometry `U : E ≃ₗᵢ[ℝ] E` such that
`unitBallMobius a (unitBallMobius z w) = unitBallMobius (unitBallMobius a z) (U w)` for all
`w ∈ Metric.closedBall (0 : E) 1`. -/
theorem exists_linearIsometryEquiv_unitBallMobius_comp {a z : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hz : z ∈ Metric.ball (0 : E) 1) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ w ∈ Metric.closedBall (0 : E) 1,
      unitBallMobius a (unitBallMobius z w) = unitBallMobius (unitBallMobius a z) (U w) := by
  set b : E := unitBallMobius a z
  have hb : b ∈ Metric.ball (0 : E) 1 := mapsTo_ball_unitBallMobius ha hz
  let g : E → E := fun w ↦ unitBallMobius b (unitBallMobius a (unitBallMobius z w))
  let h : E → E := fun w ↦ unitBallMobius z (unitBallMobius a (unitBallMobius b w))
  have hg0 : g 0 = 0 := by simp [g, b, hb]
  have hh0 : h 0 = 0 := by
    dsimp only [h, b]
    rw [unitBallMobius_zero_right, unitBallMobius_unitBallMobius ha (ball_subset_closedBall hz),
      unitBallMobius_self hz]
  have hg_maps_ball : MapsTo g (Metric.ball (0 : E) 1) (Metric.ball (0 : E) 1) :=
    (mapsTo_ball_unitBallMobius hb).comp
      ((mapsTo_ball_unitBallMobius ha).comp (mapsTo_ball_unitBallMobius hz))
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : E) 1) :=
    (continuousOn_unitBallMobius_closedBall hb).comp
      ((continuousOn_unitBallMobius_closedBall ha).comp
        (continuousOn_unitBallMobius_closedBall hz) (mapsTo_closedBall_unitBallMobius hz))
      ((mapsTo_closedBall_unitBallMobius ha).comp (mapsTo_closedBall_unitBallMobius hz))
  have hg_diff0 : DifferentiableAt ℝ g 0 := by
    have h1 : DifferentiableAt ℝ (unitBallMobius z) 0 :=
      (contDiffAt_unitBallMobius_closedBall hz (mem_closedBall_self zero_le_one)
        (k := 1)).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ (unitBallMobius a) (unitBallMobius z 0) := by
      rw [unitBallMobius_zero_right]
      exact (contDiffAt_unitBallMobius_closedBall ha (ball_subset_closedBall hz)
        (k := 1)).differentiableAt one_ne_zero
    have h3 : DifferentiableAt ℝ (unitBallMobius b) (unitBallMobius a (unitBallMobius z 0)) := by
      rw [unitBallMobius_zero_right]
      exact (contDiffAt_unitBallMobius_closedBall hb (ball_subset_closedBall hb)
        (k := 1)).differentiableAt one_ne_zero
    exact h3.comp 0 (h2.comp 0 h1)
  have hh_diff0 : DifferentiableAt ℝ h 0 := by
    have h1 : DifferentiableAt ℝ (unitBallMobius b) 0 :=
      (contDiffAt_unitBallMobius_closedBall hb (mem_closedBall_self zero_le_one)
        (k := 1)).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ (unitBallMobius a) (unitBallMobius b 0) := by
      rw [unitBallMobius_zero_right]
      exact (contDiffAt_unitBallMobius_closedBall ha (ball_subset_closedBall hb)
        (k := 1)).differentiableAt one_ne_zero
    have h3 : DifferentiableAt ℝ (unitBallMobius z) (unitBallMobius a (unitBallMobius b 0)) := by
      rw [unitBallMobius_zero_right, unitBallMobius_unitBallMobius ha (ball_subset_closedBall hz)]
      exact (contDiffAt_unitBallMobius_closedBall hz (ball_subset_closedBall hz)
        (k := 1)).differentiableAt one_ne_zero
    exact h3.comp 0 (h2.comp 0 h1)
  have h_left : ∀ w ∈ Metric.closedBall (0 : E) 1, h (g w) = w := fun w hw ↦ by
    have hw1 : unitBallMobius z w ∈ Metric.closedBall (0 : E) 1 :=
      mapsTo_closedBall_unitBallMobius hz hw
    have hw2 : unitBallMobius a (unitBallMobius z w) ∈ Metric.closedBall (0 : E) 1 :=
      mapsTo_closedBall_unitBallMobius ha hw1
    dsimp only [g, h]
    rw [unitBallMobius_unitBallMobius hb hw2, unitBallMobius_unitBallMobius ha hw1,
      unitBallMobius_unitBallMobius hz hw]
  have h_right : ∀ w ∈ Metric.closedBall (0 : E) 1, g (h w) = w := fun w hw ↦ by
    have hw1 : unitBallMobius b w ∈ Metric.closedBall (0 : E) 1 :=
      mapsTo_closedBall_unitBallMobius hb hw
    have hw2 : unitBallMobius a (unitBallMobius b w) ∈ Metric.closedBall (0 : E) 1 :=
      mapsTo_closedBall_unitBallMobius ha hw1
    dsimp only [g, h]
    rw [unitBallMobius_unitBallMobius hz hw2, unitBallMobius_unitBallMobius ha hw1,
      unitBallMobius_unitBallMobius hb hw]
  let L : E →L[ℝ] E := fderiv ℝ g 0
  let M : E →L[ℝ] E := fderiv ℝ h 0
  have hML : M.comp L = ContinuousLinearMap.id ℝ E := by
    have hh_d : HasFDerivAt h M (g 0) := by rw [hg0]; exact hh_diff0.hasFDerivAt
    exact (hh_d.comp 0 hg_diff0.hasFDerivAt).unique
      ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (ball_mem_nhds 0 zero_lt_one)
          fun w hw ↦ h_left w (ball_subset_closedBall hw)))
  have hLM : L.comp M = ContinuousLinearMap.id ℝ E := by
    have hg_d : HasFDerivAt g L (h 0) := by rw [hh0]; exact hg_diff0.hasFDerivAt
    exact (hg_d.comp 0 hh_diff0.hasFDerivAt).unique
      ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (ball_mem_nhds 0 zero_lt_one)
          fun w hw ↦ h_right w (ball_subset_closedBall hw)))
  have hratio : ∀ x ∈ Metric.ball (0 : E) 1, ∀ y ∈ Metric.ball (0 : E) 1,
      ‖g x - g y‖ ^ 2 / ((1 - ‖g x‖ ^ 2) * (1 - ‖g y‖ ^ 2)) =
        ‖x - y‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := fun x hx y hy ↦ by
    dsimp only [g]
    rw [norm_sub_unitBallMobius_sq_div hb
        (mapsTo_ball_unitBallMobius ha (mapsTo_ball_unitBallMobius hz hx))
        (mapsTo_ball_unitBallMobius ha (mapsTo_ball_unitBallMobius hz hy)),
      norm_sub_unitBallMobius_sq_div ha
        (mapsTo_ball_unitBallMobius hz hx) (mapsTo_ball_unitBallMobius hz hy),
      norm_sub_unitBallMobius_sq_div hz hx hy]
  have hg_norm : ∀ x ∈ Metric.ball (0 : E) 1, ‖g x‖ = ‖x‖ := fun x hx ↦ by
    have h0 := hratio x hx 0 (mem_ball_self zero_lt_one)
    rw [hg0, sub_zero, sub_zero, norm_zero, zero_pow two_ne_zero, sub_zero, mul_one, mul_one] at h0
    have hgx_lt : ‖g x‖ < 1 := mem_ball_zero_iff.mp (hg_maps_ball hx)
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have h1 : 0 < 1 - ‖g x‖ ^ 2 := by nlinarith [norm_nonneg (g x)]
    have h2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    rw [div_eq_div_iff h1.ne' h2.ne'] at h0
    have hsq : ‖g x‖ ^ 2 = ‖x‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hg_inner : ∀ x ∈ Metric.ball (0 : E) 1, ∀ y ∈ Metric.ball (0 : E) 1,
      inner ℝ (g x) (g y) = inner ℝ x y := fun x hx y hy ↦ by
    have hxy := hratio x hx y hy
    rw [hg_norm x hx, hg_norm y hy] at hxy
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have hden : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) ≠ 0 := by
      have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have h2 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      exact mul_ne_zero h1.ne' h2.ne'
    have hsub_sq : ‖g x - g y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      exact (div_left_inj₀ hden).mp hxy
    rw [norm_sub_sq_real, norm_sub_sq_real, hg_norm x hx, hg_norm y hy] at hsub_sq
    linarith
  have hslope_g : ∀ v : E, Tendsto (fun t : ℝ ↦ t⁻¹ • g (t • v)) (𝓝[≠] 0) (𝓝 (L v)) := fun v ↦ by
    have hcurve : HasDerivAt (fun t : ℝ ↦ g (t • v)) (L v) 0 := by
      have h0 : HasFDerivAt g L ((0 : ℝ) • v) := by simpa using hg_diff0.hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      exact h0.comp_hasDerivAt 0 hline
    simpa [hg0] using hcurve.tendsto_slope_zero
  have htv_mem : ∀ v : E, ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ t • v ∈ Metric.ball (0 : E) 1 := fun v ↦ by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    have hcont : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
    have ht0 : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto 0
    exact (tendsto_nhdsWithin_of_tendsto_nhds ht0).eventually (ball_mem_nhds 0 zero_lt_one)
  have hL_norm : ∀ v : E, ‖L v‖ = ‖v‖ := fun v ↦ by
    have hlim : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • g (t • v)‖) (𝓝[≠] 0) (𝓝 ‖L v‖) :=
      (continuous_norm.tendsto _).comp (hslope_g v)
    have hev : (fun t : ℝ ↦ ‖t⁻¹ • g (t • v)‖) =ᶠ[𝓝[≠] 0] fun _ : ℝ ↦ ‖v‖ := by
      filter_upwards [htv_mem v] with t ⟨ht0, htv⟩
      rw [norm_smul, hg_norm (t • v) htv, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, inv_mul_cancel_left₀ (abs_ne_zero.mpr ht0)]
    exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  let U : E ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv :=
        { toLinearMap := L.toLinearMap
          invFun := M
          left_inv := DFunLike.congr_fun hML
          right_inv := DFunLike.congr_fun hLM }
      norm_map' := hL_norm }
  have hg_eq_ball : ∀ x ∈ Metric.ball (0 : E) 1, g x = U x := fun x hx ↦ by
    have hinner_x : inner ℝ (g x) (L x) = ‖x‖ ^ 2 := by
      have hlim : Tendsto (fun t : ℝ ↦ inner ℝ (g x) (t⁻¹ • g (t • x)))
          (𝓝[≠] 0) (𝓝 (inner ℝ (g x) (L x))) :=
        ((innerSL ℝ (g x)).continuous.tendsto _).comp (hslope_g x)
      have hev : (fun t : ℝ ↦ inner ℝ (g x) (t⁻¹ • g (t • x))) =ᶠ[𝓝[≠] 0]
          fun _ : ℝ ↦ ‖x‖ ^ 2 := by
        filter_upwards [htv_mem x] with t ⟨ht0, htx⟩
        rw [inner_smul_right, hg_inner x hx (t • x) htx, inner_smul_right,
          real_inner_self_eq_norm_sq, inv_mul_cancel_left₀ ht0]
      exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
    have hdiff_zero : ‖g x - L x‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hg_norm x hx, hL_norm x, hinner_x]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero))
  have hg_eq_closedBall : ∀ w ∈ Metric.closedBall (0 : E) 1, g w = U w := fun w hw ↦ by
    let u : ℕ → E := fun k ↦ (1 - ((k : ℝ) + 2)⁻¹) • w
    have hu_tendsto : Tendsto u atTop (𝓝 w) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      simpa only [one_smul] using (h1.smul_const w : Tendsto u atTop (𝓝 ((1 : ℝ) • w)))
    have hu_mem : ∀ k : ℕ, u k ∈ Metric.ball (0 : E) 1 := fun k ↦ by
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hlt1 : 1 - ((k : ℝ) + 2)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr hpos)
      have hnn : 0 ≤ 1 - ((k : ℝ) + 2)⁻¹ := by
        linarith [inv_le_one_of_one_le₀
          (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ k + 2)]
      rw [mem_ball_zero_iff]
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg hnn]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) hnn).trans_lt
        (by rwa [mul_one])
    have hu_cb : Tendsto u atTop (𝓝[Metric.closedBall (0 : E) 1] w) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (Filter.Eventually.of_forall fun k ↦ ball_subset_closedBall (hu_mem k))
    have hlim_g : Tendsto (g ∘ u) atTop (𝓝 (g w)) := (hg_cont w hw).tendsto.comp hu_cb
    have hlim_U : Tendsto (U ∘ u) atTop (𝓝 (U w)) := (U.continuous.tendsto w).comp hu_tendsto
    rw [show g ∘ u = U ∘ u from funext fun k ↦ hg_eq_ball (u k) (hu_mem k)] at hlim_g
    exact tendsto_nhds_unique hlim_g hlim_U
  refine ⟨U, fun w hw ↦ ?_⟩
  have hgw := hg_eq_closedBall w hw
  have hw2 : unitBallMobius a (unitBallMobius z w) ∈ Metric.closedBall (0 : E) 1 :=
    mapsTo_closedBall_unitBallMobius ha (mapsTo_closedBall_unitBallMobius hz hw)
  have hinv := congrArg (unitBallMobius b) hgw
  dsimp only [g] at hinv
  rwa [unitBallMobius_unitBallMobius hb hw2] at hinv

end ConformalityAndComposition

/-! ### Part 4: Euclidean Jacobian determinant and planar benchmark witnesses -/

section EuclideanJacobian

/-- Exact real Jacobian determinant of `unitBallMobius a` on `EuclideanSpace ℝ (Fin n)`:
`|(fderiv ℝ (unitBallMobius a) x).det| = ((1 - ‖a‖²) / [a, x]²) ^ n` for `a ∈ Metric.ball 0 1`
and `x ∈ Metric.closedBall 0 1`. -/
theorem abs_det_fderiv_unitBallMobius {n : ℕ}
    {a x : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (hx : x ∈ Metric.closedBall 0 1) :
    |(fderiv ℝ (unitBallMobius a) x).det| =
      ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) ^ n := by
  set c : ℝ := (1 - ‖a‖ ^ 2) / mobiusBracketSq a x
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hB : 0 < mobiusBracketSq a x := mobiusBracketSq_pos ha hx
  have hc_pos : 0 < c := div_pos ha1 hB
  let L := (fderiv ℝ (unitBallMobius a) x).toLinearMap
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := c⁻¹ • L
  have hT_norm : ∀ v, ‖T v‖ = ‖v‖ := fun v ↦ by
    dsimp only [T, L]
    rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, norm_smul,
      norm_fderiv_unitBallMobius ha hx v, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      inv_mul_cancel_left₀ hc_pos.ne']
  let T_li : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := T, norm_map' := hT_norm }
  have hbij : Function.Bijective T :=
    ⟨T_li.injective, LinearMap.surjective_of_injective T_li.injective⟩
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearEquiv := LinearEquiv.ofBijective T hbij
      norm_map' := hT_norm }
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hmem : U.toLinearMap.toMatrix b.toBasis b.toBasis ∈ Matrix.unitaryGroup (Fin n) ℝ :=
    U.toMatrix_mem_unitaryGroup b b
  have hdet_sq : |T.det| = 1 := by
    have hU : U.toLinearMap = T := rfl
    rw [← hU, ← LinearMap.det_toMatrix b.toBasis]
    have hunit := (Matrix.det_of_mem_unitary hmem).2
    simp only [star_trivial] at hunit
    have habs_sq : |(U.toLinearMap.toMatrix b.toBasis b.toBasis).det| ^ 2 = 1 := by
      rw [sq_abs, sq]; exact hunit
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp habs_sq
  have hL_eq : L = c • T := by
    dsimp only [T]; rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  rw [ContinuousLinearMap.det]
  change |L.det| = c ^ n
  rw [hL_eq, LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul, hdet_sq, mul_one,
    abs_pow, abs_of_pos hc_pos]

/-- Explicit planar non-vacuity and benchmark evaluation on `EuclideanSpace ℝ (Fin 2)` at
`a = (1/2, 0)` and `x = (0, 1)`: `a ∈ ball 0 1`, `x ∈ sphere 0 1`, `φ_a(a) = 0`,
`φ_a(0, 1) = (4/5, -3/5) ∈ sphere 0 1`, `φ_a(φ_a(w)) = w` on `closedBall 0 1`, and
`|(fderiv ℝ (unitBallMobius a) 0).det| = 9 / 16 < 1`. -/
theorem unitBallMobius_planar_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let a : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
    a ∈ Metric.ball 0 1 ∧
      e₁ ∈ Metric.sphere 0 1 ∧
      unitBallMobius a a = 0 ∧
      unitBallMobius a e₁ = (4 / 5 : ℝ) • e₀ - (3 / 5 : ℝ) • e₁ ∧
      (∀ w ∈ Metric.closedBall 0 1, unitBallMobius a (unitBallMobius a w) = w) ∧
      |(fderiv ℝ (unitBallMobius a) 0).det| = 9 / 16 ∧
      |(fderiv ℝ (unitBallMobius a) 0).det| < 1 := by
  intro e₀ e₁ a
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have ha_norm : ‖a‖ = 1 / 2 := by
    dsimp only [a]; rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]; norm_num
  have ha_mem : a ∈ Metric.ball 0 1 := by rw [mem_ball_zero_iff, ha_norm]; norm_num
  have he₁_mem : e₁ ∈ Metric.sphere 0 1 := by rw [mem_sphere_zero_iff_norm, he₁_norm]
  have horth : inner ℝ a e₁ = 0 := by
    dsimp only [a, e₀, e₁]
    rw [inner_smul_left]
    simp [EuclideanSpace.inner_single_right]
  have hbracket : mobiusBracketSq a e₁ = 5 / 4 := by
    rw [mobiusBracketSq_def, horth, ha_norm, he₁_norm]; norm_num
  have hval : unitBallMobius a e₁ = (4 / 5 : ℝ) • e₀ - (3 / 5 : ℝ) • e₁ := by
    rw [unitBallMobius_def, hbracket, horth, ha_norm, he₁_norm]
    dsimp only [a]
    rw [smul_sub, smul_smul, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> norm_num
  have h0_cb : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 := by simp
  have hdet : |(fderiv ℝ (unitBallMobius a) 0).det| = 9 / 16 := by
    rw [abs_det_fderiv_unitBallMobius ha_mem h0_cb, mobiusBracketSq_zero_right, ha_norm]
    norm_num
  exact ⟨ha_mem, he₁_mem, unitBallMobius_self ha_mem, hval,
    fun w hw ↦ unitBallMobius_unitBallMobius ha_mem hw, hdet, by linarith⟩

end EuclideanJacobian

end Real

end
