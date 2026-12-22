module

public import PaperLib.NumericalAnalysis.Approximation.Hermite

/-!
# Two-Point Cubic Hermite Polynomials

Explicit dimensionless-coordinate representation of two-point osculatory cubic Hermite
interpolation over an arbitrary field `K`:

1. `cubicHermitePoly a b y₀ y₁ y'₀ y'₁`: two-point cubic Hermite polynomial in `K[X]` expressed
   in the affine coordinate `θ = (X - a) / (b - a)`.
2. `natDegree_cubicHermitePoly_le`: degree bound `≤ 3`.
3. `eval_cubicHermitePoly_left`, `eval_cubicHermitePoly_right`,
   `eval_derivative_cubicHermitePoly_left`, `eval_derivative_cubicHermitePoly_right`: nodal value
   and derivative interpolation identities.
4. `cubicHermitePoly_eq_hermiteInterpolant`: uniqueness identification with
   `Lagrange.hermiteInterpolant ![a, b] ![y₀, y₁] ![y'₀, y'₁]` for distinct nodes `a ≠ b`.

## Main declarations

- `NumericalAnalysis.NonlinearEquations.cubicHermitePoly`
- `NumericalAnalysis.NonlinearEquations.cubicHermitePoly_def`
- `NumericalAnalysis.NonlinearEquations.natDegree_cubicHermitePoly_le`
- `NumericalAnalysis.NonlinearEquations.eval_cubicHermitePoly_left`
- `NumericalAnalysis.NonlinearEquations.eval_cubicHermitePoly_right`
- `NumericalAnalysis.NonlinearEquations.eval_derivative_cubicHermitePoly_left`
- `NumericalAnalysis.NonlinearEquations.eval_derivative_cubicHermitePoly_right`
- `NumericalAnalysis.NonlinearEquations.cubicHermitePoly_eq_hermiteInterpolant`

## References

* Robert M. Corless, *Inverse Cubic Iteration*, arXiv:2007.06571 (2020) (source licensed under
  CC BY 4.0).
-/

open Polynomial

namespace NumericalAnalysis.NonlinearEquations

section CubicHermite

variable {K : Type*} [Field K]

/-- Two-point cubic Hermite polynomial on `[a, b]` with nodal values `y₀, y₁` and derivatives
`y'₀, y'₁`, expressed in the affine coordinate `θ = (X - a) / (b - a)`. -/
@[expose] public noncomputable def cubicHermitePoly (a b y₀ y₁ y'₀ y'₁ : K) : K[X] :=
  let h := b - a
  let θ := C h⁻¹ * (X - C a)
  (1 + 2 * θ) * (θ - 1) ^ 2 * C y₀ + θ * (θ - 1) ^ 2 * C (h * y'₀) +
    θ ^ 2 * (3 - 2 * θ) * C y₁ + θ ^ 2 * (θ - 1) * C (h * y'₁)

/-- Definitional unfolding of `cubicHermitePoly`. -/
public theorem cubicHermitePoly_def (a b y₀ y₁ y'₀ y'₁ : K) :
    cubicHermitePoly a b y₀ y₁ y'₀ y'₁ =
      let h := b - a
      let θ := C h⁻¹ * (X - C a)
      (1 + 2 * θ) * (θ - 1) ^ 2 * C y₀ + θ * (θ - 1) ^ 2 * C (h * y'₀) +
        θ ^ 2 * (3 - 2 * θ) * C y₁ + θ ^ 2 * (θ - 1) * C (h * y'₁) :=
  rfl

/-- Degree upper bound `(cubicHermitePoly a b y₀ y₁ y'₀ y'₁).natDegree ≤ 3`. -/
public theorem natDegree_cubicHermitePoly_le (a b y₀ y₁ y'₀ y'₁ : K) :
    (cubicHermitePoly a b y₀ y₁ y'₀ y'₁).natDegree ≤ 3 := by
  rw [cubicHermitePoly_def]
  set θ : K[X] := C (b - a)⁻¹ * (X - C a)
  have hθ : θ.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h1 : (1 + 2 * θ).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le (2 : K) θ).trans hθ
  have h5 : (θ - 1).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hθ (by simp))
  have h2 : ((θ - 1) ^ 2).natDegree ≤ 2 :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 h5)
  have h3 : (3 - 2 * θ).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le (2 : K) θ).trans hθ
  have h4 : (θ ^ 2).natDegree ≤ 2 :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hθ)
  have ht1 : ((1 + 2 * θ) * (θ - 1) ^ 2 * C y₀).natDegree ≤ 3 :=
    (Polynomial.natDegree_mul_C_le _ _).trans
      (Polynomial.natDegree_mul_le.trans (add_le_add h1 h2))
  have ht2 : (θ * (θ - 1) ^ 2 * C ((b - a) * y'₀)).natDegree ≤ 3 :=
    (Polynomial.natDegree_mul_C_le _ _).trans
      (Polynomial.natDegree_mul_le.trans (add_le_add hθ h2))
  have ht3 : (θ ^ 2 * (3 - 2 * θ) * C y₁).natDegree ≤ 3 :=
    (Polynomial.natDegree_mul_C_le _ _).trans
      (Polynomial.natDegree_mul_le.trans (add_le_add h4 h3))
  have ht4 : (θ ^ 2 * (θ - 1) * C ((b - a) * y'₁)).natDegree ≤ 3 :=
    (Polynomial.natDegree_mul_C_le _ _).trans
      (Polynomial.natDegree_mul_le.trans (add_le_add h4 h5))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ht4)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ht3)
  exact (Polynomial.natDegree_add_le _ _).trans (max_le ht1 ht2)

/-- Evaluation of `cubicHermitePoly` at the left node `a`. -/
@[simp]
public theorem eval_cubicHermitePoly_left (a b y₀ y₁ y'₀ y'₁ : K) :
    (cubicHermitePoly a b y₀ y₁ y'₀ y'₁).eval a = y₀ := by
  simp [cubicHermitePoly_def]

/-- Evaluation of `cubicHermitePoly` at the right node `b` when `a ≠ b`. -/
@[simp]
public theorem eval_cubicHermitePoly_right {a b : K} (hab : a ≠ b) (y₀ y₁ y'₀ y'₁ : K) :
    (cubicHermitePoly a b y₀ y₁ y'₀ y'₁).eval b = y₁ := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp [cubicHermitePoly_def, hne]
  ring

private lemma eval_derivative_cubicHermitePoly (a b y₀ y₁ y'₀ y'₁ x : K) :
    (cubicHermitePoly a b y₀ y₁ y'₀ y'₁).derivative.eval x =
      let h := b - a
      let t := h⁻¹ * (x - a)
      h⁻¹ * (6 * t * (t - 1) * y₀ + (t - 1) * (3 * t - 1) * (h * y'₀) +
        6 * t * (1 - t) * y₁ + t * (3 * t - 2) * (h * y'₁)) := by
  rw [cubicHermitePoly_def]
  dsimp only
  set h : K := b - a
  set θ : K[X] := C h⁻¹ * (X - C a)
  have hθd : θ.derivative = C h⁻¹ := by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one]
  have hθe : θ.eval x = h⁻¹ * (x - a) := by
    simp [θ]
  have h1d : (1 + 2 * θ).derivative = 2 * C h⁻¹ := by
    rw [Polynomial.derivative_add, Polynomial.derivative_one, zero_add, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, zero_mul, zero_add, hθd]
  have h2d : ((θ - 1) ^ 2).derivative = 2 * (θ - 1) * C h⁻¹ := by
    rw [sq, Polynomial.derivative_mul, Polynomial.derivative_sub, hθd, Polynomial.derivative_one,
      sub_zero]
    ring
  have h3d : (θ ^ 2).derivative = 2 * θ * C h⁻¹ := by
    rw [sq, Polynomial.derivative_mul, hθd]
    ring
  have h4d : (3 - 2 * θ).derivative = -(2 * C h⁻¹) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_ofNat, zero_sub,
      Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add, hθd]
  have h5d : (θ - 1).derivative = C h⁻¹ := by
    rw [Polynomial.derivative_sub, hθd, Polynomial.derivative_one, sub_zero]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    mul_zero, add_zero, h1d, h2d, hθd, h3d, h4d, h5d]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat, hθe]
  ring

/-- Derivative evaluation of `cubicHermitePoly` at the left node `a` when `a ≠ b`. -/
@[simp]
public theorem eval_derivative_cubicHermitePoly_left
    {a b : K} (hab : a ≠ b) (y₀ y₁ y'₀ y'₁ : K) :
    (cubicHermitePoly a b y₀ y₁ y'₀ y'₁).derivative.eval a = y'₀ := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [eval_derivative_cubicHermitePoly]
  dsimp only
  simp only [sub_self, mul_zero, zero_mul, zero_sub, zero_add, add_zero, neg_mul, neg_neg,
    one_mul]
  exact inv_mul_cancel_left₀ hne y'₀

/-- Derivative evaluation of `cubicHermitePoly` at the right node `b` when `a ≠ b`. -/
@[simp]
public theorem eval_derivative_cubicHermitePoly_right
    {a b : K} (hab : a ≠ b) (y₀ y₁ y'₀ y'₁ : K) :
    (cubicHermitePoly a b y₀ y₁ y'₀ y'₁).derivative.eval b = y'₁ := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [eval_derivative_cubicHermitePoly]
  dsimp only
  rw [inv_mul_cancel₀ hne]
  simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add, one_mul]
  field_simp [hne]
  ring

/-- Identification of `cubicHermitePoly` with `Lagrange.hermiteInterpolant` on two distinct
nodes `![a, b]`. -/
public theorem cubicHermitePoly_eq_hermiteInterpolant
    {a b : K} (hab : a ≠ b) (y₀ y₁ y'₀ y'₁ : K) :
    cubicHermitePoly a b y₀ y₁ y'₀ y'₁ =
      Lagrange.hermiteInterpolant ![a, b] ![y₀, y₁] ![y'₀, y'₁] := by
  have hinj : Function.Injective ![a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  refine Lagrange.eq_hermiteInterpolant_of_natDegree_le hinj
    (natDegree_cubicHermitePoly_le a b y₀ y₁ y'₀ y'₁) ?_ ?_
  · intro k
    fin_cases k <;> simp [hab]
  · intro k
    fin_cases k <;> simp [hab]

end CubicHermite

end NumericalAnalysis.NonlinearEquations
