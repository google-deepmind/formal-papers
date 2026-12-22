module

public import PaperLib.Algebra.Polynomial.Parity
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# One-Dimensional Dunkl Differential-Difference Operator and Symmetric Weighted IBP

Algebraic and real-analytic infrastructure for the one-dimensional Dunkl differential-difference
operator `T_μ`, its interaction with polynomial parity decomposition (`Polynomial.evenPart` and
`Polynomial.oddPart` from `PaperLib.Algebra.Polynomial.Parity`), and weighted Dunkl integration
by parts and second-order operator symmetry on symmetric intervals `[-R, R]`.

## Main declarations

* Parity helpers extending `PaperLib.Algebra.Polynomial.Parity`:
  `Polynomial.evenPart_eq_inv_two_mul`, `Polynomial.oddPart_eq_inv_two_mul`,
  `Polynomial.evenPart_C_mul`, `Polynomial.oddPart_C_mul`, `Polynomial.evenPart_zero`,
  `Polynomial.oddPart_zero`, `Polynomial.evenPart_X_pow`, `Polynomial.oddPart_X_pow`,
  `Polynomial.natDegree_evenPart_le`, `Polynomial.natDegree_oddPart_le`,
  `Polynomial.map_evenPart`, `Polynomial.map_oddPart`, `Polynomial.eval_evenPart_neg`,
  `Polynomial.eval_oddPart_neg`, `Polynomial.comp_neg_X_evenPart`,
  `Polynomial.comp_neg_X_oddPart`, `Polynomial.comp_X_sq_comp_neg_X`,
  `Polynomial.X_mul_comp_X_sq_comp_neg_X`.
* Algebraic Dunkl operator `Polynomial.dunklOp`, `Polynomial.dunklOpLM`, and Dunkl multiplier
  sequence `Polynomial.dunklGamma`:
  `Polynomial.dunklGamma_def`, `Polynomial.dunklGamma_zero`, `Polynomial.dunklGamma_two_mul`,
  `Polynomial.dunklGamma_two_mul_add_one`, `Polynomial.dunklGamma_zero_param`,
  `Polynomial.dunklGamma_add_succ`, `Polynomial.dunklGamma_pos`, `Polynomial.dunklGamma_nonneg`,
  `Polynomial.dunklOp_def`, `Polynomial.dunklOpLM_def`, `Polynomial.dunklOpLM_apply`,
  `Polynomial.coeff_dunklOp`, `Polynomial.coeff_dunklOp_eq_dunklGamma`,
  `Polynomial.coeff_dunklOp_even`, `Polynomial.coeff_dunklOp_odd`,
  `Polynomial.dunklOp_zero`, `Polynomial.dunklOp_one`, `Polynomial.dunklOp_C`,
  `Polynomial.dunklOp_X`, `Polynomial.dunklOp_add`, `Polynomial.dunklOp_sub`,
  `Polynomial.dunklOp_neg`, `Polynomial.dunklOp_smul`, `Polynomial.dunklOp_C_mul`,
  `Polynomial.dunklOp_zero_param`, `Polynomial.dunklOp_of_comp_neg_X`,
  `Polynomial.dunklOp_of_isEven`, `Polynomial.dunklOp_X_pow_even`,
  `Polynomial.dunklOp_X_pow_odd`, `Polynomial.natDegree_dunklOp_le`,
  `Polynomial.degree_dunklOp_lt`, `Polynomial.dunklOp_comp_neg_X`,
  `Polynomial.IsEven.dunklOp`, `Polynomial.IsOdd.dunklOp`,
  `Polynomial.evenPart_dunklOp`, `Polynomial.oddPart_dunklOp`, `Polynomial.dunklOp_map`,
  `Polynomial.X_mul_divX_sub_comp_neg_X`, `Polynomial.dunklOp_mul_of_comp_neg_X_left`,
  `Polynomial.dunklOp_mul_of_comp_neg_X_right`, `Polynomial.dunklOp_mul_of_isEven_left`,
  `Polynomial.dunklOp_mul_of_isEven_right`, `Polynomial.dunklOp_X_mul`,
  `Polynomial.dunklOp_comp_X_sq`, `Polynomial.dunklOp_X_mul_comp_X_sq`,
  `Polynomial.dunklOp_sq_comp_X_sq`, `Polynomial.dunklOp_sq_X_mul_comp_X_sq`,
  `Polynomial.eval_dunklOp_of_ne_zero`, `Polynomial.eval_zero_dunklOp`.
* Real-analytic Dunkl operator and symmetric weighted integration by parts:
  `Polynomial.dunklAnalyticOp`, `Polynomial.dunklAnalyticOp_def`,
  `Polynomial.dunklAnalyticOp_of_ne_zero`, `Polynomial.dunklAnalyticOp_zero_at`,
  `Polynomial.eval_dunklOp_eq_dunklAnalyticOp`, `Polynomial.dunklAnalyticOp_mul_even`,
  `Polynomial.intervalIntegrable_abs_rpow_mul`,
  `Polynomial.integral_abs_rpow_mul_dunklWeighted_ibp`,
  `Polynomial.integral_abs_rpow_mul_dunklOp_add_eq`,
  `Polynomial.integral_abs_rpow_mul_dunklSecondOrder_eq`,
  `Polynomial.integral_abs_rpow_mul_dunklSecondOrder_symm`,
  `Polynomial.integral_even_weight_mul_parityProj_symm`.
* Concrete non-vacuity witnesses:
  `Polynomial.dunklOp_rat_witness`, `Polynomial.dunklOp_ibp_real_witness`.
-/

public section
noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Polynomial

/-! ### Section 1: Additional parity decomposition helpers -/

section ParityHelpers

section SemiringParityHelpers
variable {R : Type*} [Semiring R]

/-- Scalar multiplication by `C c` commutes with `Polynomial.evenPart`. -/
@[simp, grind =] theorem evenPart_C_mul (c : R) (p : R[X]) :
    (C c * p).evenPart = C c * p.evenPart := by
  simpa only [smul_eq_C_mul] using evenPart_smul c p

/-- Scalar multiplication by `C c` commutes with `Polynomial.oddPart`. -/
@[simp, grind =] theorem oddPart_C_mul (c : R) (p : R[X]) :
    (C c * p).oddPart = C c * p.oddPart := by
  simpa only [smul_eq_C_mul] using oddPart_smul c p

/-- The even part of `0` is `0`. -/
@[simp, grind =] theorem evenPart_zero : (0 : R[X]).evenPart = 0 := IsEven.zero.evenPart_eq

/-- The odd part of `0` is `0`. -/
@[simp, grind =] theorem oddPart_zero : (0 : R[X]).oddPart = 0 := IsOdd.zero.oddPart_eq

/-- The even part of `X ^ n` is `X ^ n` for even `n` and `0` for odd `n`. -/
theorem evenPart_X_pow (n : ℕ) :
    ((X : R[X]) ^ n).evenPart = if Even n then X ^ n else 0 := by
  split_ifs with hn
  · exact (isEven_X_pow_of_even hn).evenPart_eq
  · exact (isOdd_X_pow_of_odd (Nat.not_even_iff_odd.mp hn)).evenPart_eq_zero

/-- The odd part of `X ^ n` is `X ^ n` for odd `n` and `0` for even `n`. -/
theorem oddPart_X_pow (n : ℕ) :
    ((X : R[X]) ^ n).oddPart = if Odd n then X ^ n else 0 := by
  split_ifs with hn
  · exact (isOdd_X_pow_of_odd hn).oddPart_eq
  · exact (isEven_X_pow_of_even (Nat.not_odd_iff_even.mp hn)).oddPart_eq_zero

/-- The degree of `p.evenPart` does not exceed the degree of `p`. -/
theorem natDegree_evenPart_le (p : R[X]) : p.evenPart.natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_evenPart, coeff_eq_zero_of_natDegree_lt hk, ite_self]

/-- The degree of `p.oddPart` does not exceed the degree of `p`. -/
theorem natDegree_oddPart_le (p : R[X]) : p.oddPart.natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_oddPart, coeff_eq_zero_of_natDegree_lt hk, ite_self]

/-- Coefficientwise mapping by a semiring homomorphism commutes with `Polynomial.evenPart`. -/
theorem map_evenPart {S : Type*} [Semiring S] (f : R →+* S) (p : R[X]) :
    p.evenPart.map f = (p.map f).evenPart := by
  ext k; rw [coeff_map, coeff_evenPart, coeff_evenPart, coeff_map]; split_ifs <;> simp

/-- Coefficientwise mapping by a semiring homomorphism commutes with `Polynomial.oddPart`. -/
theorem map_oddPart {S : Type*} [Semiring S] (f : R →+* S) (p : R[X]) :
    p.oddPart.map f = (p.map f).oddPart := by
  ext k; rw [coeff_map, coeff_oddPart, coeff_oddPart, coeff_map]; split_ifs <;> simp

end SemiringParityHelpers

section RingParityHelpers
variable {R : Type*} [Ring R]

/-- Evaluation of `p.evenPart` at `-x` equals its evaluation at `x`. -/
@[simp, grind =] theorem eval_evenPart_neg (p : R[X]) (x : R) :
    p.evenPart.eval (-x) = p.evenPart.eval x := (isEven_evenPart p).eval_neg x

/-- Evaluation of `p.oddPart` at `-x` negates its evaluation at `x`. -/
@[simp, grind =] theorem eval_oddPart_neg (p : R[X]) (x : R) :
    p.oddPart.eval (-x) = -p.oddPart.eval x := (isOdd_oddPart p).eval_neg x

/-- Composition of `p.evenPart` with `-X` leaves `p.evenPart` unchanged. -/
@[simp, grind =] theorem comp_neg_X_evenPart (p : R[X]) :
    p.evenPart.comp (-X) = p.evenPart := (isEven_evenPart p).comp_neg_X

/-- Composition of `p.oddPart` with `-X` negates `p.oddPart`. -/
@[simp, grind =] theorem comp_neg_X_oddPart (p : R[X]) :
    p.oddPart.comp (-X) = -p.oddPart := (isOdd_oddPart p).comp_neg_X

/-- For any polynomial `q : S[X]`, `q.comp (X ^ 2)` is invariant under `X ↦ -X`. -/
theorem comp_X_sq_comp_neg_X {S : Type*} [CommRing S] (q : S[X]) :
    (q.comp (X ^ 2)).comp (-X) = q.comp (X ^ 2) :=
  (IsEven.comp_left q (isEven_X_pow_of_even even_two)).comp_neg_X

/-- For any polynomial `q : S[X]`, `X * q.comp (X ^ 2)` is negated under `X ↦ -X`. -/
theorem X_mul_comp_X_sq_comp_neg_X {S : Type*} [CommRing S] (q : S[X]) :
    (X * q.comp (X ^ 2)).comp (-X) = -(X * q.comp (X ^ 2)) :=
  (IsEven.comp_left q (isEven_X_pow_of_even even_two)).X_mul.comp_neg_X

end RingParityHelpers

section FieldParityHelpers
variable {K : Type*} [Field K] [CharZero K]

/-- Over a field of characteristic zero, `p.evenPart = C 2⁻¹ * (p + p.comp (-X))`. -/
theorem evenPart_eq_inv_two_mul (p : K[X]) :
    p.evenPart = C (2 : K)⁻¹ * (p + p.comp (-X)) := by
  calc p.evenPart = C (2 : K)⁻¹ * (C (2 : K) * p.evenPart) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1, one_mul]
    _ = C (2 : K)⁻¹ * ((2 : ℕ) • p.evenPart) := by rw [nsmul_eq_mul, Nat.cast_ofNat, C_ofNat]
    _ = C (2 : K)⁻¹ * (p + p.comp (-X)) := by rw [two_nsmul_evenPart p]

/-- Over a field of characteristic zero, `p.oddPart = C 2⁻¹ * (p - p.comp (-X))`. -/
theorem oddPart_eq_inv_two_mul (p : K[X]) :
    p.oddPart = C (2 : K)⁻¹ * (p - p.comp (-X)) := by
  calc p.oddPart = C (2 : K)⁻¹ * (C (2 : K) * p.oddPart) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1, one_mul]
    _ = C (2 : K)⁻¹ * ((2 : ℕ) • p.oddPart) := by rw [nsmul_eq_mul, Nat.cast_ofNat, C_ofNat]
    _ = C (2 : K)⁻¹ * (p - p.comp (-X)) := by rw [two_nsmul_oddPart p]

end FieldParityHelpers
end ParityHelpers

/-! ### Section 2: Algebraic one-dimensional Dunkl operator `Polynomial.dunklOp` -/

section DunklGamma
variable {R : Type*} [Semiring R]

/-- Dunkl multiplier sequence `γ_μ(n) = n` for even `n` and `n + 2 * μ` for odd `n`. -/
def dunklGamma (μ : R) (n : ℕ) : R :=
  if Even n then (n : R) else (n : R) + 2 * μ

/-- Definitional expansion of `Polynomial.dunklGamma`. -/
theorem dunklGamma_def (μ : R) (n : ℕ) :
    dunklGamma μ n = if Even n then (n : R) else (n : R) + 2 * μ := by rfl

@[simp, grind =] theorem dunklGamma_zero (μ : R) : dunklGamma μ 0 = 0 := by simp [dunklGamma_def]

@[simp, grind =] theorem dunklGamma_two_mul (μ : R) (m : ℕ) :
    dunklGamma μ (2 * m) = 2 * (m : R) := by simp [dunklGamma_def]

@[simp, grind =] theorem dunklGamma_two_mul_add_one (μ : R) (m : ℕ) :
    dunklGamma μ (2 * m + 1) = 2 * (m : R) + 1 + 2 * μ := by
  simp [dunklGamma_def, Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)]

@[simp, grind =] theorem dunklGamma_zero_param (n : ℕ) : dunklGamma (0 : R) n = (n : R) := by
  simp [dunklGamma_def]

/-- Consecutive sum identity `γ_μ(n) + γ_μ(n + 1) = 2 * n + 2 * μ + 1`. -/
theorem dunklGamma_add_succ {S : Type*} [CommSemiring S] (μ : S) (n : ℕ) :
    dunklGamma μ n + dunklGamma μ (n + 1) = 2 * (n : S) + 2 * μ + 1 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, dunklGamma_two_mul, dunklGamma_two_mul_add_one]; push_cast; ring
  · rw [dunklGamma_two_mul_add_one, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      dunklGamma_two_mul]; push_cast; ring

/-- Positivity of `dunklGamma μ n` over `ℝ` for `-1 / 2 < μ` and `1 ≤ n`. -/
theorem dunklGamma_pos {μ : ℝ} (hμ : -1 / 2 < μ) {n : ℕ} (hn : 1 ≤ n) : 0 < dunklGamma μ n := by
  rw [dunklGamma_def]; split_ifs
  · exact_mod_cast hn
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

/-- Nonnegativity of `dunklGamma μ n` over `ℝ` for `-1 / 2 < μ` and all `n : ℕ`. -/
theorem dunklGamma_nonneg {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) : 0 ≤ dunklGamma μ n := by
  cases n with | zero => simp | succ m => exact (dunklGamma_pos hμ (Nat.succ_pos m)).le

end DunklGamma

section AlgebraicDunkl
variable {R : Type*} [CommRing R]

/-- The algebraic one-dimensional Dunkl differential-difference operator with parameter `μ : R`:
`T_μ(p) = p' + μ * (p(X) - p(-X)) / X`, where division by `X` is exact via `Polynomial.divX`. -/
def dunklOp (μ : R) (p : R[X]) : R[X] :=
  p.derivative + C μ * divX (p - p.comp (-X))

/-- Definitional unfolding of `Polynomial.dunklOp`. -/
theorem dunklOp_def (μ : R) (p : R[X]) :
    dunklOp μ p = p.derivative + C μ * divX (p - p.comp (-X)) := by rfl

/-- Coefficient formula for `Polynomial.dunklOp`:
`(dunklOp μ p).coeff k = ((k + 1) + μ * (1 - (-1) ^ (k + 1))) * p.coeff (k + 1)`. -/
@[simp, grind =] theorem coeff_dunklOp (μ : R) (p : R[X]) (k : ℕ) :
    (dunklOp μ p).coeff k =
      ((k : R) + 1) * p.coeff (k + 1) + μ * (1 - (-1 : R) ^ (k + 1)) * p.coeff (k + 1) := by
  rw [dunklOp_def, coeff_add, coeff_derivative, coeff_C_mul, coeff_divX, coeff_sub,
    comp_neg_X_coeff]; ring

/-- Coefficient formula for `Polynomial.dunklOp` in terms of `Polynomial.dunklGamma`:
`(dunklOp μ p).coeff k = dunklGamma μ (k + 1) * p.coeff (k + 1)`. -/
theorem coeff_dunklOp_eq_dunklGamma (μ : R) (p : R[X]) (k : ℕ) :
    (dunklOp μ p).coeff k = dunklGamma μ (k + 1) * p.coeff (k + 1) := by
  rw [coeff_dunklOp, dunklGamma_def]
  split_ifs with h
  · rw [h.neg_one_pow]; push_cast; ring
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; push_cast; ring

/-- On an even index `2 * m`, `(dunklOp μ p).coeff (2 * m) = (2 * m + 1 + 2 * μ) *
p.coeff (2 * m + 1)`. -/
theorem coeff_dunklOp_even (μ : R) (p : R[X]) (m : ℕ) :
    (dunklOp μ p).coeff (2 * m) = ((2 * m : R) + 1 + 2 * μ) * p.coeff (2 * m + 1) := by
  rw [coeff_dunklOp, (Odd.neg_one_pow ⟨m, rfl⟩ : (-1 : R) ^ (2 * m + 1) = -1)]
  push_cast; ring

/-- On an odd index `2 * m + 1`, `(dunklOp μ p).coeff (2 * m + 1) = (2 * m + 2) *
p.coeff (2 * m + 2)`. -/
theorem coeff_dunklOp_odd (μ : R) (p : R[X]) (m : ℕ) :
    (dunklOp μ p).coeff (2 * m + 1) = ((2 * m : R) + 2) * p.coeff (2 * m + 2) := by
  rw [coeff_dunklOp, (Even.neg_one_pow ⟨m + 1, by omega⟩ : (-1 : R) ^ (2 * m + 1 + 1) = 1)]
  push_cast; ring

@[simp, grind =] theorem dunklOp_zero (μ : R) : dunklOp μ (0 : R[X]) = 0 := by ext k; simp

@[simp, grind =] theorem dunklOp_C (μ c : R) : dunklOp μ (C c) = 0 := by ext k; simp

@[simp, grind =] theorem dunklOp_one (μ : R) : dunklOp μ (1 : R[X]) = 0 := by
  simpa only [C_1] using dunklOp_C μ (1 : R)

@[simp, grind =] theorem dunklOp_X (μ : R) : dunklOp μ (X : R[X]) = C (1 + 2 * μ) := by
  ext k; cases k with
  | zero => simp [coeff_dunklOp]; ring
  | succ m => simp [coeff_dunklOp, coeff_X, coeff_one]

@[simp, grind =] theorem dunklOp_add (μ : R) (p q : R[X]) :
    dunklOp μ (p + q) = dunklOp μ p + dunklOp μ q := by
  ext k; simp only [coeff_dunklOp, coeff_add]; ring

@[simp, grind =] theorem dunklOp_neg (μ : R) (p : R[X]) :
    dunklOp μ (-p) = -dunklOp μ p := by
  ext k; simp only [coeff_dunklOp, coeff_neg]; ring

@[simp, grind =] theorem dunklOp_sub (μ : R) (p q : R[X]) :
    dunklOp μ (p - q) = dunklOp μ p - dunklOp μ q := by
  rw [sub_eq_add_neg, dunklOp_add, dunklOp_neg, sub_eq_add_neg]

@[simp, grind =] theorem dunklOp_smul (μ c : R) (p : R[X]) :
    dunklOp μ (c • p) = c • dunklOp μ p := by
  ext k; simp only [coeff_dunklOp, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem dunklOp_C_mul (μ c : R) (p : R[X]) :
    dunklOp μ (C c * p) = C c * dunklOp μ p := by
  simpa only [smul_eq_C_mul] using dunklOp_smul μ c p

/-- Bundling `Polynomial.dunklOp μ` as an `R`-linear endomorphism of `R[X]`. -/
def dunklOpLM (μ : R) : R[X] →ₗ[R] R[X] where
  toFun := dunklOp μ
  map_add' := dunklOp_add μ
  map_smul' := dunklOp_smul μ

/-- Definitional expansion of `Polynomial.dunklOpLM`. -/
theorem dunklOpLM_def (μ : R) :
    dunklOpLM μ = { toFun := dunklOp μ, map_add' := dunklOp_add μ, map_smul' := dunklOp_smul μ } :=
  by rfl

/-- Applying `Polynomial.dunklOpLM μ` to `p` computes `dunklOp μ p`. -/
@[simp, grind =] theorem dunklOpLM_apply (μ : R) (p : R[X]) :
    dunklOpLM μ p = dunklOp μ p := by rfl

/-- At parameter `μ = 0`, the Dunkl operator reduces to the ordinary derivative. -/
@[simp, grind =] theorem dunklOp_zero_param (p : R[X]) :
    dunklOp (0 : R) p = p.derivative := by simp [dunklOp_def]

/-- On any reflection-invariant polynomial `p.comp (-X) = p`, `dunklOp μ p = p.derivative`. -/
theorem dunklOp_of_comp_neg_X (μ : R) {p : R[X]} (hp : p.comp (-X) = p) :
    dunklOp μ p = p.derivative := by
  rw [dunklOp_def, hp, sub_self, divX_zero, mul_zero, add_zero]

/-- On any even polynomial `p`, `dunklOp μ p = p.derivative`. -/
theorem dunklOp_of_isEven (μ : R) {p : R[X]} (hp : p.IsEven) :
    dunklOp μ p = p.derivative := dunklOp_of_comp_neg_X μ hp.comp_neg_X

/-- Action of `dunklOp μ` on an even monomial power `X ^ (2 * m)`. -/
theorem dunklOp_X_pow_even (μ : R) (m : ℕ) :
    dunklOp μ ((X : R[X]) ^ (2 * m)) = C (2 * m : R) * X ^ (2 * m - 1) := by
  rw [dunklOp_of_isEven μ (isEven_X_pow_of_even (even_two_mul m)), derivative_X_pow]; simp

/-- Action of `dunklOp μ` on an odd monomial power `X ^ (2 * m + 1)`. -/
theorem dunklOp_X_pow_odd (μ : R) (m : ℕ) :
    dunklOp μ ((X : R[X]) ^ (2 * m + 1)) = C ((2 * m + 1 : R) + 2 * μ) * X ^ (2 * m) := by
  ext k; rw [coeff_dunklOp, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  by_cases hk : k = 2 * m
  · subst hk; simp only [↓reduceIte, mul_one]
    rw [(Odd.neg_one_pow ⟨m, rfl⟩ : (-1 : R) ^ (2 * m + 1) = -1)]; push_cast; ring
  · simp [hk]

/-- Degree bound for `Polynomial.dunklOp`: `(dunklOp μ p).natDegree ≤ p.natDegree - 1`. -/
theorem natDegree_dunklOp_le (μ : R) (p : R[X]) :
    (dunklOp μ p).natDegree ≤ p.natDegree - 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_dunklOp, coeff_eq_zero_of_natDegree_lt (by omega)]; ring

/-- Strict degree drop for `Polynomial.dunklOp` on any nonzero polynomial. -/
theorem degree_dunklOp_lt (μ : R) {p : R[X]} (hp : p ≠ 0) :
    (dunklOp μ p).degree < p.degree := by
  by_cases hd : dunklOp μ p = 0
  · rw [hd, degree_zero]; exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hp)
  · rw [degree_eq_natDegree hd, degree_eq_natDegree hp]
    refine WithBot.coe_lt_coe.mpr ?_
    by_cases h0 : p.natDegree = 0
    · exact absurd (by rw [eq_C_of_natDegree_eq_zero h0, dunklOp_C]) hd
    · exact lt_of_le_of_lt (natDegree_dunklOp_le μ p)
        (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)

/-- Reflection anticommutation: `(dunklOp μ p).comp (-X) = -dunklOp μ (p.comp (-X))`. -/
theorem dunklOp_comp_neg_X (μ : R) (p : R[X]) :
    (dunklOp μ p).comp (-X) = -dunklOp μ (p.comp (-X)) := by
  ext k
  rw [comp_neg_X_coeff, coeff_neg, coeff_dunklOp, coeff_dunklOp, comp_neg_X_coeff, pow_succ]
  ring

/-- `dunklOp μ` sends even polynomials to odd polynomials. -/
theorem IsEven.dunklOp (μ : R) {p : R[X]} (hp : p.IsEven) : (dunklOp μ p).IsOdd := fun k hk ↦ by
  rw [coeff_dunklOp, hp (k + 1) (hk.add_odd odd_one)]; ring

/-- `dunklOp μ` sends odd polynomials to even polynomials. -/
theorem IsOdd.dunklOp (μ : R) {p : R[X]} (hp : p.IsOdd) : (dunklOp μ p).IsEven := fun k hk ↦ by
  rw [coeff_dunklOp, hp (k + 1) (hk.add_odd odd_one)]; ring

/-- The even part of `dunklOp μ p` is `dunklOp μ p.oddPart`. -/
@[simp, grind =] theorem evenPart_dunklOp (μ : R) (p : R[X]) :
    (dunklOp μ p).evenPart = dunklOp μ p.oddPart := by
  conv_lhs => rw [← evenPart_add_oddPart p, dunklOp_add, evenPart_add]
  rw [((isEven_evenPart p).dunklOp μ).evenPart_eq_zero,
    ((isOdd_oddPart p).dunklOp μ).evenPart_eq, zero_add]

/-- The odd part of `dunklOp μ p` is `dunklOp μ p.evenPart`. -/
@[simp, grind =] theorem oddPart_dunklOp (μ : R) (p : R[X]) :
    (dunklOp μ p).oddPart = dunklOp μ p.evenPart := by
  conv_lhs => rw [← evenPart_add_oddPart p, dunklOp_add, oddPart_add]
  rw [((isEven_evenPart p).dunklOp μ).oddPart_eq,
    ((isOdd_oddPart p).dunklOp μ).oddPart_eq_zero, add_zero]

/-- Coefficientwise mapping along a ring homomorphism commutes with `Polynomial.dunklOp`. -/
theorem dunklOp_map {S : Type*} [CommRing S] (f : R →+* S) (μ : R) (p : R[X]) :
    (dunklOp μ p).map f = dunklOp (f μ) (p.map f) := by
  ext k; simp [coeff_dunklOp, map_add, map_mul, map_sub, map_pow, map_neg, map_one, map_natCast]

/-- Exact `X`-multiplication identity: `X * divX (p - p.comp (-X)) = p - p.comp (-X)`. -/
theorem X_mul_divX_sub_comp_neg_X (p : R[X]) :
    X * divX (p - p.comp (-X)) = p - p.comp (-X) := by
  have h0 : (p - p.comp (-X)).coeff 0 = 0 := by simp [comp_neg_X_coeff]
  simpa [h0] using X_mul_divX_add (p - p.comp (-X))

private lemma eq_of_X_mul_eq {p q : R[X]} (h : X * p = X * q) : p = q := by
  ext k; simpa only [coeff_X_mul] using congr_arg (fun r : R[X] ↦ r.coeff (k + 1)) h

/-- Product rule when the left factor `e` is reflection-invariant (`e.comp (-X) = e`). -/
theorem dunklOp_mul_of_comp_neg_X_left (μ : R) {e : R[X]} (he : e.comp (-X) = e) (p : R[X]) :
    dunklOp μ (e * p) = e.derivative * p + e * dunklOp μ p := by
  have hdiv : divX (e * p - (e * p).comp (-X)) = e * divX (p - p.comp (-X)) :=
    eq_of_X_mul_eq <| calc
      X * divX (e * p - (e * p).comp (-X))
          = e * p - (e * p).comp (-X) := X_mul_divX_sub_comp_neg_X (e * p)
      _ = e * (p - p.comp (-X)) := by rw [mul_comp, he]; ring
      _ = e * (X * divX (p - p.comp (-X))) := by rw [X_mul_divX_sub_comp_neg_X p]
      _ = X * (e * divX (p - p.comp (-X))) := by ring
  rw [dunklOp_def, dunklOp_def, derivative_mul, hdiv]; ring

/-- Product rule when the right factor `e` is reflection-invariant (`e.comp (-X) = e`). -/
theorem dunklOp_mul_of_comp_neg_X_right (μ : R) (p : R[X]) {e : R[X]} (he : e.comp (-X) = e) :
    dunklOp μ (p * e) = dunklOp μ p * e + p * e.derivative := by
  rw [mul_comm p e, dunklOp_mul_of_comp_neg_X_left μ he p]; ring

/-- Product rule when the left factor `e` is even (`e.IsEven`). -/
theorem dunklOp_mul_of_isEven_left (μ : R) {e : R[X]} (he : e.IsEven) (p : R[X]) :
    dunklOp μ (e * p) = e.derivative * p + e * dunklOp μ p :=
  dunklOp_mul_of_comp_neg_X_left μ he.comp_neg_X p

/-- Product rule when the right factor `e` is even (`e.IsEven`). -/
theorem dunklOp_mul_of_isEven_right (μ : R) (p : R[X]) {e : R[X]} (he : e.IsEven) :
    dunklOp μ (p * e) = dunklOp μ p * e + p * e.derivative :=
  dunklOp_mul_of_comp_neg_X_right μ p he.comp_neg_X

/-- Multiplication by `X` rule: `T_μ(X * p) = p + X * T_μ(p) + 2 μ * p(-X)`. -/
theorem dunklOp_X_mul (μ : R) (p : R[X]) :
    dunklOp μ (X * p) = p + X * dunklOp μ p + C (2 * μ) * p.comp (-X) := by
  ext k; cases k with
  | zero =>
    simp only [coeff_dunklOp, coeff_add, coeff_X_mul_zero, coeff_C_mul, comp_neg_X_coeff,
      coeff_X_mul, Nat.cast_zero, zero_add, pow_one, pow_zero, one_mul]; ring
  | succ m =>
    simp only [coeff_dunklOp, coeff_add, coeff_X_mul, coeff_C_mul, comp_neg_X_coeff,
      Nat.cast_add, Nat.cast_one, pow_succ]; ring

/-- Action of `dunklOp μ` on `q(X ^ 2)`: `T_μ(q(X ^ 2)) = 2 X q'(X ^ 2)`. -/
theorem dunklOp_comp_X_sq (μ : R) (q : R[X]) :
    dunklOp μ (q.comp (X ^ 2)) = 2 * X * q.derivative.comp (X ^ 2) := by
  rw [dunklOp_of_comp_neg_X μ (comp_X_sq_comp_neg_X q), derivative_comp, derivative_pow,
    derivative_X]
  simp only [Nat.cast_ofNat, mul_one, C_ofNat]; ring

/-- Action of `dunklOp μ` on `X * q(X ^ 2)`:
`T_μ(X * q(X ^ 2)) = (1 + 2 μ) q(X ^ 2) + 2 X ^ 2 q'(X ^ 2)`. -/
theorem dunklOp_X_mul_comp_X_sq (μ : R) (q : R[X]) :
    dunklOp μ (X * q.comp (X ^ 2)) =
      C (1 + 2 * μ) * q.comp (X ^ 2) + 2 * X ^ 2 * q.derivative.comp (X ^ 2) := by
  rw [dunklOp_X_mul, dunklOp_comp_X_sq, comp_X_sq_comp_neg_X, C_add, C_1]; ring

/-- Second iterate `T_μ^2` on `q(X ^ 2)`:
`T_μ^2(q(X ^ 2)) = 4 X ^ 2 q''(X ^ 2) + (2 + 4 μ) q'(X ^ 2)`. -/
theorem dunklOp_sq_comp_X_sq (μ : R) (q : R[X]) :
    dunklOp μ (dunklOp μ (q.comp (X ^ 2))) =
      4 * X ^ 2 * q.derivative.derivative.comp (X ^ 2) +
        C (2 + 4 * μ) * q.derivative.comp (X ^ 2) := by
  have h1 : (2 : R[X]) * X * q.derivative.comp (X ^ 2) =
      C (2 : R) * (X * q.derivative.comp (X ^ 2)) := by rw [C_ofNat]; ring
  rw [dunklOp_comp_X_sq, h1, dunklOp_C_mul, dunklOp_X_mul_comp_X_sq, mul_add, ← mul_assoc,
    ← C_mul, show (2 : R) * (1 + 2 * μ) = 2 + 4 * μ by ring, C_ofNat]; ring

/-- Second iterate `T_μ^2` on `X * q(X ^ 2)`:
`T_μ^2(X * q(X ^ 2)) = 4 X ^ 3 q''(X ^ 2) + (6 + 4 μ) X q'(X ^ 2)`. -/
theorem dunklOp_sq_X_mul_comp_X_sq (μ : R) (q : R[X]) :
    dunklOp μ (dunklOp μ (X * q.comp (X ^ 2))) =
      4 * X ^ 3 * q.derivative.derivative.comp (X ^ 2) +
        C (6 + 4 * μ) * X * q.derivative.comp (X ^ 2) := by
  have hterm : dunklOp μ (2 * X ^ 2 * q.derivative.comp (X ^ 2)) =
      4 * X * q.derivative.comp (X ^ 2) + 4 * X ^ 3 * q.derivative.derivative.comp (X ^ 2) := by
    rw [show (2 : R[X]) * X ^ 2 * q.derivative.comp (X ^ 2) =
          C (2 : R) * (X ^ 2 * q.derivative.comp (X ^ 2)) by rw [C_ofNat]; ring,
      dunklOp_C_mul, dunklOp_mul_of_isEven_left μ (isEven_X_pow_of_even even_two),
      dunklOp_comp_X_sq, derivative_pow, derivative_X]
    simp only [Nat.cast_ofNat, mul_one, C_ofNat]; ring
  rw [dunklOp_X_mul_comp_X_sq, dunklOp_add, dunklOp_C_mul, dunklOp_comp_X_sq, hterm]
  have h6 : C (6 + 4 * μ) = C (1 + 2 * μ) * 2 + 4 := by
    rw [← C_ofNat 2, ← C_ofNat 4, ← C_mul, ← C_add]; congr 1; ring
  rw [h6]; ring

/-- Evaluation of `dunklOp μ p` at `0`: `(dunklOp μ p).eval 0 = (1 + 2 * μ) * p.coeff 1`. -/
@[simp, grind =] theorem eval_zero_dunklOp (μ : R) (p : R[X]) :
    (dunklOp μ p).eval 0 = (1 + 2 * μ) * p.coeff 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_dunklOp]
  simp only [Nat.cast_zero, zero_add, pow_one]; ring

/-- Pointwise evaluation of `dunklOp μ p` over any field `K` at `x ≠ 0`. -/
theorem eval_dunklOp_of_ne_zero {K : Type*} [Field K] (μ : K) (p : K[X]) {x : K} (hx : x ≠ 0) :
    (dunklOp μ p).eval x = p.derivative.eval x + μ * (p.eval x - p.eval (-x)) / x := by
  have hdiv : (divX (p - p.comp (-X))).eval x = (p.eval x - p.eval (-x)) / x := by
    have h := congr_arg (fun r : K[X] ↦ r.eval x) (X_mul_divX_sub_comp_neg_X p)
    simp only [eval_mul, eval_X, eval_sub, eval_comp, eval_neg] at h
    exact eq_div_of_mul_eq hx (by rw [mul_comm]; exact h)
  rw [dunklOp_def, eval_add, eval_mul, eval_C, hdiv, mul_div_assoc]

end AlgebraicDunkl

/-! ### Section 3: Real-analytic Dunkl operator and symmetric weighted integration by parts -/

section RealAnalyticDunkl

/-- Real-analytic one-dimensional Dunkl differential-difference operator `T_μ` on `f : ℝ → ℝ`,
with removable-singularity extension `(1 + 2 * μ) * deriv f 0` at `x = 0`. -/
def dunklAnalyticOp (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x + μ * (if x = 0 then 2 * deriv f 0 else (f x - f (-x)) / x)

/-- Definitional unfolding of `Polynomial.dunklAnalyticOp`. -/
theorem dunklAnalyticOp_def (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    dunklAnalyticOp μ f x =
      deriv f x + μ * (if x = 0 then 2 * deriv f 0 else (f x - f (-x)) / x) := by rfl

/-- Pointwise formula for `dunklAnalyticOp μ f x` away from `x = 0`. -/
theorem dunklAnalyticOp_of_ne_zero (μ : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    dunklAnalyticOp μ f x = deriv f x + μ * ((f x - f (-x)) / x) := by
  simp [dunklAnalyticOp_def, hx]

/-- Value of `dunklAnalyticOp μ f` at `x = 0`: `(1 + 2 * μ) * deriv f 0`. -/
@[simp, grind =] theorem dunklAnalyticOp_zero_at (μ : ℝ) (f : ℝ → ℝ) :
    dunklAnalyticOp μ f 0 = (1 + 2 * μ) * deriv f 0 := by simp [dunklAnalyticOp_def]; ring

/-- Exact agreement between the algebraic and real-analytic Dunkl operators on every real
polynomial `p : ℝ[X]` at every point `x : ℝ` (including `x = 0`). -/
theorem eval_dunklOp_eq_dunklAnalyticOp (μ : ℝ) (p : ℝ[X]) (x : ℝ) :
    (dunklOp μ p).eval x = dunklAnalyticOp μ (fun t ↦ p.eval t) x := by
  by_cases hx : x = 0
  · subst hx
    rw [eval_zero_dunklOp, dunklAnalyticOp_zero_at, (p.hasDerivAt 0).deriv,
      ← coeff_zero_eq_eval_zero, coeff_derivative]; simp
  · rw [eval_dunklOp_of_ne_zero μ p hx, dunklAnalyticOp_of_ne_zero μ _ hx,
      (p.hasDerivAt x).deriv, mul_div_assoc]

/-- Product rule for `dunklAnalyticOp` when `w : ℝ → ℝ` is even and both `w` and `f` are
differentiable at `x` (including `x = 0`, where evenness forces `deriv w 0 = 0`). -/
theorem dunklAnalyticOp_mul_even (μ : ℝ) {w f : ℝ → ℝ} (hw_even : ∀ t, w (-t) = w t) {x : ℝ}
    (hw : DifferentiableAt ℝ w x) (hf : DifferentiableAt ℝ f x) :
    dunklAnalyticOp μ (fun t ↦ w t * f t) x =
      deriv w x * f x + w x * dunklAnalyticOp μ f x := by
  by_cases hx : x = 0
  · subst hx
    have hcomp : HasDerivAt (fun t ↦ w (-t)) (-(deriv w 0)) 0 := by
      have h0 : HasDerivAt w (deriv w 0) (-0 : ℝ) := by simpa using hw.hasDerivAt
      simpa only [Function.comp_def, mul_neg, mul_one] using h0.comp 0 (hasDerivAt_neg (0 : ℝ))
    have hneg : HasDerivAt w (-(deriv w 0)) 0 := by
      convert hcomp using 1; ext t; exact (hw_even t).symm
    have hdw0 : deriv w 0 = 0 := by linarith [hw.hasDerivAt.unique hneg]
    rw [dunklAnalyticOp_zero_at, dunklAnalyticOp_zero_at, deriv_fun_mul hw hf, hdw0]; ring
  · rw [dunklAnalyticOp_of_ne_zero μ _ hx, dunklAnalyticOp_of_ne_zero μ _ hx,
      deriv_fun_mul hw hf, hw_even x]; ring

/-! #### Weighted interval integrability and Dunkl integration by parts on `[-R, R]` -/

/-- For `-1 < r` and `φ : ℝ → ℝ` continuous on `Set.uIcc a b`, `x ↦ |x| ^ r * φ x` is interval
integrable on `[a, b]`. -/
theorem intervalIntegrable_abs_rpow_mul {r : ℝ} (hr : -1 < r) {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.uIcc a b)) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ r * φ x) volume a b :=
  (TauCeti.intervalIntegrable_abs_rpow hr a b).mul_continuousOn hφ

private lemma hasDerivAt_abs_rpow_of_ne_zero {r x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ r) (r * |x| ^ r / x) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : (fun t : ℝ ↦ |t| ^ r) =ᶠ[𝓝 x] (fun t : ℝ ↦ (-t) ^ r) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht; rw [abs_of_neg ht]
    have hneg : 0 < -x := by linarith
    have hd := (Real.hasDerivAt_rpow_const (x := -x) (p := r) (Or.inl hneg.ne')).comp x
      (hasDerivAt_neg x)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hlt, Real.rpow_sub hneg, Real.rpow_one]; field_simp [hlt.ne]
  · have hev : (fun t : ℝ ↦ |t| ^ r) =ᶠ[𝓝 x] (fun t : ℝ ↦ t ^ r) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht; rw [abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ r) (r * x ^ (r - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hgt.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hgt, Real.rpow_sub hgt, Real.rpow_one]; ring

private lemma hasDerivAt_dunkl_ibp_even_odd {μ : ℝ} {w w' : ℝ → ℝ}
    {f g : ℝ[X]} (hf : f.IsEven) (hg : g.IsOdd) {x : ℝ} (hx : x ≠ 0)
    (hw : HasDerivAt w (w' x) x) :
    HasDerivAt (fun t ↦ |t| ^ (2 * μ) * w t * (f.eval t * g.eval t))
      (|x| ^ (2 * μ) * w x *
          ((dunklOp μ f).eval x * g.eval x + f.eval x * (dunklOp μ g).eval x) +
        |x| ^ (2 * μ) * w' x * (f.eval x * g.eval x)) x := by
  have h1 : HasDerivAt (fun t ↦ |t| ^ (2 * μ) * w t)
      (2 * μ * |x| ^ (2 * μ) / x * w x + |x| ^ (2 * μ) * w' x) x :=
    (hasDerivAt_abs_rpow_of_ne_zero (r := 2 * μ) hx).mul hw
  have h2 : HasDerivAt (fun t ↦ f.eval t * g.eval t)
      (f.derivative.eval x * g.eval x + f.eval x * g.derivative.eval x) x :=
    (f.hasDerivAt x).mul (g.hasDerivAt x)
  refine (h1.mul h2).congr_deriv ?_
  rw [eval_dunklOp_of_ne_zero μ f hx, eval_dunklOp_of_ne_zero μ g hx, hf.eval_neg x, hg.eval_neg x]
  field_simp [hx]; ring

private lemma tendsto_abs_rpow_mul_odd_zero {μ : ℝ} (hμ : -1 / 2 < μ)
    {w : ℝ → ℝ} (hw0 : ContinuousAt w 0) {h : ℝ[X]} (hh : h.IsOdd) :
    Tendsto (fun t : ℝ ↦ |t| ^ (2 * μ) * w t * h.eval t) (𝓝 0) (𝓝 0) := by
  obtain ⟨r, hr⟩ := hh.exists_eq_X_mul_comp_X_sq
  have heq : ∀ t : ℝ, |t| ^ (2 * μ) * w t * h.eval t =
      (|t| ^ (2 * μ) * t) * (w t * (r.comp (X ^ 2)).eval t) := fun t ↦ by
    rw [hr, eval_mul, eval_X]; ring
  simp_rw [heq]
  have hpow : Tendsto (fun t : ℝ ↦ |t| ^ (2 * μ) * t) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| ^ (2 * μ + 1)) (fun t ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
        ← Real.rpow_add_one' (abs_nonneg t) (by linarith)]
    · have hcont : Continuous (fun t : ℝ ↦ |t| ^ (2 * μ + 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow (by linarith : (2 * μ + 1 : ℝ) ≠ 0)] using hcont.tendsto 0
  have hrest := hw0.tendsto.mul (r.comp (X ^ 2)).continuous.continuousAt.tendsto
  simpa only [zero_mul] using hpow.mul hrest

private lemma integral_abs_rpow_mul_dunklWeighted_ibp_even_odd {μ R : ℝ}
    (hμ : -1 / 2 < μ) (hR : 0 < R) {w w' : ℝ → ℝ}
    (hw_even : ∀ x, w (-x) = w x) (hw_cont : ContinuousOn w (Set.Icc (-R) R))
    (hw_deriv : ∀ x ∈ Set.Ioo (-R) R, HasDerivAt w (w' x) x)
    {f g : ℝ[X]} (hf : f.IsEven) (hg : g.IsOdd)
    (hint_w' : IntervalIntegrable
      (fun x ↦ |x| ^ (2 * μ) * w' x * (f.eval x * g.eval x)) volume (-R) R) :
    ∫ x in (-R)..R,
        (|x| ^ (2 * μ) * w x *
          ((dunklOp μ f).eval x * g.eval x + f.eval x * (dunklOp μ g).eval x) +
          |x| ^ (2 * μ) * w' x * (f.eval x * g.eval x)) =
      R ^ (2 * μ) * w R * (f.eval R * g.eval R - f.eval (-R) * g.eval (-R)) := by
  let F : ℝ → ℝ := fun t ↦ |t| ^ (2 * μ) * w t * (f.eval t * g.eval t)
  let G : ℝ → ℝ := fun x ↦
    |x| ^ (2 * μ) * w x *
        ((dunklOp μ f).eval x * g.eval x + f.eval x * (dunklOp μ g).eval x) +
      |x| ^ (2 * μ) * w' x * (f.eval x * g.eval x)
  have h1_int : IntervalIntegrable
      (fun x ↦ |x| ^ (2 * μ) * w x *
        ((dunklOp μ f).eval x * g.eval x + f.eval x * (dunklOp μ g).eval x)) volume (-R) R := by
    have hcont : ContinuousOn
        (fun x ↦ w x * ((dunklOp μ f).eval x * g.eval x + f.eval x * (dunklOp μ g).eval x))
        (Set.uIcc (-R) R) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact hw_cont.mul ((((dunklOp μ f).continuous.mul g.continuous).add
        (f.continuous.mul (dunklOp μ g).continuous)).continuousOn)
    simpa only [mul_assoc] using intervalIntegrable_abs_rpow_mul (r := 2 * μ) (by linarith) hcont
  have hG_int : IntervalIntegrable G volume (-R) R := h1_int.add hint_w'
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (-R) R := by
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩
  have hG_left : IntervalIntegrable G volume (-R) 0 :=
    hG_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h0_mem)
  have hG_right : IntervalIntegrable G volume 0 R :=
    hG_int.mono_set (Set.uIcc_subset_uIcc h0_mem Set.right_mem_uIcc)
  have hF0 : Tendsto F (𝓝 0) (𝓝 0) := by
    simpa only [F, eval_mul] using tendsto_abs_rpow_mul_odd_zero hμ
      (hw_cont.continuousAt (Icc_mem_nhds (by linarith) hR)) (hf.mul_isOdd hg)
  have hF_negR : Tendsto F (𝓝[>] (-R)) (𝓝 (F (-R))) :=
    ((continuous_abs.continuousAt.rpow_const
        (Or.inl (by rw [abs_neg, abs_of_pos hR]; exact hR.ne'))).continuousWithinAt.mul
      ((hw_cont (-R) ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith)) Set.Ioo_subset_Icc_self))).mul
      (f.continuous.mul g.continuous).continuousAt.continuousWithinAt
  have hF_posR : Tendsto F (𝓝[<] R) (𝓝 (F R)) :=
    ((continuous_abs.continuousAt.rpow_const
        (Or.inl (by rw [abs_of_pos hR]; exact hR.ne'))).continuousWithinAt.mul
      ((hw_cont R ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith)) Set.Ioo_subset_Icc_self))).mul
      (f.continuous.mul g.continuous).continuousAt.continuousWithinAt
  have hint_left : ∫ x in (-R)..0, G x = 0 - F (-R) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by linarith)
      (fun x hx ↦ hasDerivAt_dunkl_ibp_even_odd hf hg hx.2.ne (hw_deriv x ⟨hx.1, lt_trans hx.2 hR⟩))
      hG_left hF_negR (hF0.mono_left nhdsWithin_le_nhds)
  have hint_right : ∫ x in (0 : ℝ)..R, G x = F R - 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR
      (fun x hx ↦ hasDerivAt_dunkl_ibp_even_odd hf hg hx.1.ne'
        (hw_deriv x ⟨lt_trans (by linarith) hx.1, hx.2⟩))
      hG_right (hF0.mono_left nhdsWithin_le_nhds) hF_posR
  rw [(intervalIntegral.integral_add_adjacent_intervals hG_left hG_right).symm,
    hint_left, hint_right]
  simp only [F, abs_neg, abs_of_pos hR, hw_even R]; ring

private lemma hasDerivAt_even_odd_deriv {w w' : ℝ → ℝ} {R : ℝ}
    (hw_even : ∀ x, w (-x) = w x) (hw_deriv : ∀ x ∈ Set.Ioo (-R) R, HasDerivAt w (w' x) x)
    {x : ℝ} (hx : x ∈ Set.Ioo (-R) R) : w' (-x) = -w' x := by
  have h1 := (hw_deriv (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x (hasDerivAt_neg x)
  have h2 : HasDerivAt w (-(w' (-x))) x := by
    convert h1 using 1
    · ext t; exact (hw_even t).symm
    · ring
  linarith [(hw_deriv x hx).unique h2]

/-- **Weighted Dunkl integration by parts on `[-R, R]`**: for `-1 / 2 < μ`, `0 < R`, any even
weight `w` continuous on `[-R, R]` with derivative `w'` on `(-R, R)` satisfying polynomial-weighted
integrability against `|x| ^ (2 * μ)`, and any real polynomials `f, g : ℝ[X]`,
`(∫_{-R}^{R} |x|^{2μ} w ((T_μ f) g + f (T_μ g))) + (∫_{-R}^{R} |x|^{2μ} w' f g) =
R^{2μ} w(R) (f(R) g(R) - f(-R) g(-R))`. -/
theorem integral_abs_rpow_mul_dunklWeighted_ibp {μ R : ℝ} (hμ : -1 / 2 < μ) (hR : 0 < R)
    {w w' : ℝ → ℝ} (hw_even : ∀ x, w (-x) = w x)
    (hw_cont : ContinuousOn w (Set.Icc (-R) R))
    (hw_deriv : ∀ x ∈ Set.Ioo (-R) R, HasDerivAt w (w' x) x)
    (hw'_int : ∀ p : ℝ[X],
      IntervalIntegrable (fun x ↦ |x| ^ (2 * μ) * w' x * p.eval x) volume (-R) R)
    (f g : ℝ[X]) :
    (∫ x in (-R)..R, |x| ^ (2 * μ) * w x *
        ((dunklOp μ f).eval x * g.eval x + f.eval x * (dunklOp μ g).eval x)) +
      (∫ x in (-R)..R, |x| ^ (2 * μ) * w' x * (f.eval x * g.eval x)) =
      R ^ (2 * μ) * w R * (f.eval R * g.eval R - f.eval (-R) * g.eval (-R)) := by
  have hint_main : ∀ u v : ℝ[X], IntervalIntegrable
      (fun x ↦ |x| ^ (2 * μ) * w x *
        ((dunklOp μ u).eval x * v.eval x + u.eval x * (dunklOp μ v).eval x)) volume (-R) R := by
    intro u v
    have hcont : ContinuousOn
        (fun x ↦ w x * ((dunklOp μ u).eval x * v.eval x + u.eval x * (dunklOp μ v).eval x))
        (Set.uIcc (-R) R) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact hw_cont.mul ((((dunklOp μ u).continuous.mul v.continuous).add
        (u.continuous.mul (dunklOp μ v).continuous)).continuousOn)
    simpa only [mul_assoc] using intervalIntegrable_abs_rpow_mul (r := 2 * μ) (by linarith) hcont
  have hint_w' : ∀ u v : ℝ[X], IntervalIntegrable
      (fun x ↦ |x| ^ (2 * μ) * w' x * (u.eval x * v.eval x)) volume (-R) R := fun u v ↦ by
    simpa only [eval_mul] using hw'_int (u * v)
  have hsame : ∀ u v : ℝ[X], ((u.IsEven ∧ v.IsEven) ∨ (u.IsOdd ∧ v.IsOdd)) →
      ∫ x in (-R)..R,
          (|x| ^ (2 * μ) * w x *
            ((dunklOp μ u).eval x * v.eval x + u.eval x * (dunklOp μ v).eval x) +
            |x| ^ (2 * μ) * w' x * (u.eval x * v.eval x)) =
        R ^ (2 * μ) * w R * (u.eval R * v.eval R - u.eval (-R) * v.eval (-R)) := by
    intro u v hpar
    have hprod_even : (u * v).IsEven :=
      hpar.elim (fun ⟨hu, hv⟩ ↦ hu.mul hv) (fun ⟨hu, hv⟩ ↦ hu.mul hv)
    have h1_odd : Function.Odd (fun x ↦ |x| ^ (2 * μ) * w x *
        ((dunklOp μ u).eval x * v.eval x + u.eval x * (dunklOp μ v).eval x)) := fun x ↦ by
      dsimp only
      rcases hpar with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        (rw [abs_neg, hw_even x, (hu.dunklOp μ).eval_neg x, hv.eval_neg x, hu.eval_neg x,
          (hv.dunklOp μ).eval_neg x]; ring)
    have h2_zero : ∫ x in (-R)..R, |x| ^ (2 * μ) * w' x * (u.eval x * v.eval x) = 0 := by
      let w'odd : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioo (-R) R then w' x else 0
      have hae : (fun x ↦ |x| ^ (2 * μ) * w' x * (u.eval x * v.eval x)) =ᵐ[volume.restrict
          (Set.uIoc (-R) R)] (fun x ↦ |x| ^ (2 * μ) * w'odd x * (u.eval x * v.eval x)) := by
        rw [Set.uIoc_of_le (by linarith), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        simp only [w'odd, hx, ↓reduceIte]
      rw [intervalIntegral.integral_congr_ae_restrict hae]
      refine intervalIntegral.integral_eq_zero_of_odd (Eventually.of_forall fun x ↦ ?_) R
      have hpe : u.eval (-x) * v.eval (-x) = u.eval x * v.eval x := by
        simpa only [eval_mul] using hprod_even.eval_neg x
      by_cases hx : x ∈ Set.Ioo (-R) R
      · have hnx : -x ∈ Set.Ioo (-R) R := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        simp only [w'odd, hx, hnx, ↓reduceIte, abs_neg, hpe,
          hasDerivAt_even_odd_deriv hw_even hw_deriv hx]; ring
      · have hnx : -x ∉ Set.Ioo (-R) R := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
        simp only [w'odd, hx, hnx, ↓reduceIte, mul_zero, zero_mul, neg_zero]
    rw [intervalIntegral.integral_add (hint_main u v) (hint_w' u v),
      intervalIntegral.integral_eq_zero_of_odd (Eventually.of_forall fun x ↦ h1_odd x) R,
      h2_zero, add_zero]
    have hR_eq : u.eval (-R) * v.eval (-R) = u.eval R * v.eval R := by
      simpa only [eval_mul] using hprod_even.eval_neg R
    rw [hR_eq, sub_self, mul_zero]
  have hbilin : ∀ u v : ℝ[X], (u.IsEven ∨ u.IsOdd) → (v.IsEven ∨ v.IsOdd) →
      (∫ x in (-R)..R, |x| ^ (2 * μ) * w x *
          ((dunklOp μ u).eval x * v.eval x + u.eval x * (dunklOp μ v).eval x)) +
        (∫ x in (-R)..R, |x| ^ (2 * μ) * w' x * (u.eval x * v.eval x)) =
        R ^ (2 * μ) * w R * (u.eval R * v.eval R - u.eval (-R) * v.eval (-R)) := by
    intro u v hu hv
    rw [← intervalIntegral.integral_add (hint_main u v) (hint_w' u v)]
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hsame u v (Or.inl ⟨hu, hv⟩)
    · exact integral_abs_rpow_mul_dunklWeighted_ibp_even_odd hμ hR hw_even hw_cont hw_deriv
        hu hv (hint_w' u v)
    · convert integral_abs_rpow_mul_dunklWeighted_ibp_even_odd hμ hR hw_even hw_cont hw_deriv
        hv hu (hint_w' v u) using 1
      · exact intervalIntegral.integral_congr fun x _ ↦ by ring
      · ring
    · exact hsame u v (Or.inr ⟨hu, hv⟩)
  let fe := f.evenPart; let fo := f.oddPart; let ge := g.evenPart; let go := g.oddPart
  have hf_eq : f = fe + fo := (evenPart_add_oddPart f).symm
  have hg_eq : g = ge + go := (evenPart_add_oddPart g).symm
  have h_ee := hbilin fe ge (Or.inl (isEven_evenPart f)) (Or.inl (isEven_evenPart g))
  have h_eo := hbilin fe go (Or.inl (isEven_evenPart f)) (Or.inr (isOdd_oddPart g))
  have h_oe := hbilin fo ge (Or.inr (isOdd_oddPart f)) (Or.inl (isEven_evenPart g))
  have h_oo := hbilin fo go (Or.inr (isOdd_oddPart f)) (Or.inr (isOdd_oddPart g))
  have hsplit4 : ∀ (φ : ℝ[X] → ℝ[X] → ℝ → ℝ),
      (∀ u v, IntervalIntegrable (φ u v) volume (-R) R) →
      (∀ x, φ f g x = φ fe ge x + φ fe go x + φ fo ge x + φ fo go x) →
      ∫ x in (-R)..R, φ f g x = (∫ x in (-R)..R, φ fe ge x) + (∫ x in (-R)..R, φ fe go x) +
        (∫ x in (-R)..R, φ fo ge x) + (∫ x in (-R)..R, φ fo go x) := fun φ hi hpt ↦ by
    rw [← intervalIntegral.integral_add (hi fe ge) (hi fe go),
      ← intervalIntegral.integral_add ((hi fe ge).add (hi fe go)) (hi fo ge),
      ← intervalIntegral.integral_add (((hi fe ge).add (hi fe go)).add (hi fo ge)) (hi fo go)]
    exact intervalIntegral.integral_congr fun x _ ↦ hpt x
  have hI1 := hsplit4 (fun u v x ↦ |x| ^ (2 * μ) * w x *
      ((dunklOp μ u).eval x * v.eval x + u.eval x * (dunklOp μ v).eval x)) hint_main fun x ↦ by
    rw [hf_eq, hg_eq, dunklOp_add, dunklOp_add, eval_add, eval_add, eval_add, eval_add]; ring
  have hI2 := hsplit4 (fun u v x ↦ |x| ^ (2 * μ) * w' x * (u.eval x * v.eval x))
    hint_w' fun x ↦ by rw [hf_eq, hg_eq, eval_add, eval_add]; ring
  rw [hI1, hI2]
  have hsum :
      R ^ (2 * μ) * w R * (fe.eval R * ge.eval R - fe.eval (-R) * ge.eval (-R)) +
      R ^ (2 * μ) * w R * (fe.eval R * go.eval R - fe.eval (-R) * go.eval (-R)) +
      R ^ (2 * μ) * w R * (fo.eval R * ge.eval R - fo.eval (-R) * ge.eval (-R)) +
      R ^ (2 * μ) * w R * (fo.eval R * go.eval R - fo.eval (-R) * go.eval (-R)) =
      R ^ (2 * μ) * w R * (f.eval R * g.eval R - f.eval (-R) * g.eval (-R)) := by
    rw [hf_eq, hg_eq, eval_add, eval_add, eval_add, eval_add]; ring
  linarith

/-- **Pure `|x| ^ (2 * μ)` Dunkl integration by parts on `[-R, R]`** (`w = 1`, `w' = 0`). -/
theorem integral_abs_rpow_mul_dunklOp_add_eq {μ R : ℝ} (hμ : -1 / 2 < μ) (hR : 0 < R)
    (f g : ℝ[X]) :
    ∫ x in (-R)..R, |x| ^ (2 * μ) *
        ((dunklOp μ f).eval x * g.eval x + f.eval x * (dunklOp μ g).eval x) =
      R ^ (2 * μ) * (f.eval R * g.eval R - f.eval (-R) * g.eval (-R)) := by
  have h := integral_abs_rpow_mul_dunklWeighted_ibp hμ hR (w := fun _ ↦ (1 : ℝ))
    (w' := fun _ ↦ (0 : ℝ)) (fun _ ↦ rfl) continuousOn_const
    (fun x _ ↦ hasDerivAt_const x (1 : ℝ))
    (fun _ ↦ by simpa only [mul_zero, zero_mul] using intervalIntegrable_const) f g
  simpa only [mul_one, mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero] using h

/-- **Boundary-vanishing second-order Dunkl Green identity**: when an even weight `w` vanishes at
`±R` (`w R = 0`), integrating `|x| ^ (2 * μ) * (w' * T_μ f + w * T_μ^2 f) * g` over `[-R, R]`
produces the symmetric Dirichlet form `- ∫ |x| ^ (2 * μ) * w * (T_μ f) * (T_μ g)`. -/
theorem integral_abs_rpow_mul_dunklSecondOrder_eq {μ R : ℝ} (hμ : -1 / 2 < μ) (hR : 0 < R)
    {w w' : ℝ → ℝ} (hw_even : ∀ x, w (-x) = w x)
    (hw_cont : ContinuousOn w (Set.Icc (-R) R))
    (hw_deriv : ∀ x ∈ Set.Ioo (-R) R, HasDerivAt w (w' x) x)
    (hw'_int : ∀ p : ℝ[X],
      IntervalIntegrable (fun x ↦ |x| ^ (2 * μ) * w' x * p.eval x) volume (-R) R)
    (hwR : w R = 0) (f g : ℝ[X]) :
    ∫ x in (-R)..R, |x| ^ (2 * μ) *
        (w' x * (dunklOp μ f).eval x + w x * (dunklOp μ (dunklOp μ f)).eval x) * g.eval x =
      -∫ x in (-R)..R, |x| ^ (2 * μ) * w x * ((dunklOp μ f).eval x * (dunklOp μ g).eval x) := by
  have hibp := integral_abs_rpow_mul_dunklWeighted_ibp hμ hR hw_even hw_cont hw_deriv hw'_int
    (dunklOp μ f) g
  rw [hwR, mul_zero, zero_mul] at hibp
  have hint_w : ∀ u v : ℝ[X], IntervalIntegrable
      (fun x ↦ |x| ^ (2 * μ) * w x * (u.eval x * v.eval x)) volume (-R) R := fun u v ↦ by
    have hcont : ContinuousOn (fun x ↦ w x * (u.eval x * v.eval x)) (Set.uIcc (-R) R) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact hw_cont.mul (u.continuous.mul v.continuous).continuousOn
    simpa only [mul_assoc] using intervalIntegrable_abs_rpow_mul (r := 2 * μ) (by linarith) hcont
  have hint_a := hint_w (dunklOp μ (dunklOp μ f)) g
  have hint_b := hint_w (dunklOp μ f) (dunklOp μ g)
  have hint_c : IntervalIntegrable
      (fun x ↦ |x| ^ (2 * μ) * w' x * ((dunklOp μ f).eval x * g.eval x)) volume (-R) R := by
    simpa only [eval_mul] using hw'_int (dunklOp μ f * g)
  have hsplit3 :
      (∫ x in (-R)..R, |x| ^ (2 * μ) *
          (w' x * (dunklOp μ f).eval x + w x * (dunklOp μ (dunklOp μ f)).eval x) * g.eval x) =
        (∫ x in (-R)..R, |x| ^ (2 * μ) * w' x * ((dunklOp μ f).eval x * g.eval x)) +
        (∫ x in (-R)..R, |x| ^ (2 * μ) * w x * ((dunklOp μ (dunklOp μ f)).eval x * g.eval x)) := by
    rw [← intervalIntegral.integral_add hint_c hint_a]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hsplit :
      ∫ x in (-R)..R, |x| ^ (2 * μ) * w x *
          ((dunklOp μ (dunklOp μ f)).eval x * g.eval x +
            (dunklOp μ f).eval x * (dunklOp μ g).eval x) =
        (∫ x in (-R)..R, |x| ^ (2 * μ) * w x * ((dunklOp μ (dunklOp μ f)).eval x * g.eval x)) +
        (∫ x in (-R)..R, |x| ^ (2 * μ) * w x * ((dunklOp μ f).eval x * (dunklOp μ g).eval x)) := by
    rw [← intervalIntegral.integral_add hint_a hint_b]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hsplit3]; rw [hsplit] at hibp; linarith

/-- **Symmetry of second-order Dunkl operators with boundary-vanishing even weight**:
under the hypotheses of `integral_abs_rpow_mul_dunklSecondOrder_eq`, the bilinear form
`(f, g) ↦ ∫_{-R}^{R} |x|^{2μ} (w' T_μ f + w T_μ^2 f) g` is symmetric in `f` and `g`. -/
theorem integral_abs_rpow_mul_dunklSecondOrder_symm {μ R : ℝ} (hμ : -1 / 2 < μ) (hR : 0 < R)
    {w w' : ℝ → ℝ} (hw_even : ∀ x, w (-x) = w x)
    (hw_cont : ContinuousOn w (Set.Icc (-R) R))
    (hw_deriv : ∀ x ∈ Set.Ioo (-R) R, HasDerivAt w (w' x) x)
    (hw'_int : ∀ p : ℝ[X],
      IntervalIntegrable (fun x ↦ |x| ^ (2 * μ) * w' x * p.eval x) volume (-R) R)
    (hwR : w R = 0) (f g : ℝ[X]) :
    ∫ x in (-R)..R, |x| ^ (2 * μ) *
        (w' x * (dunklOp μ f).eval x + w x * (dunklOp μ (dunklOp μ f)).eval x) * g.eval x =
      ∫ x in (-R)..R, |x| ^ (2 * μ) * f.eval x *
        (w' x * (dunklOp μ g).eval x + w x * (dunklOp μ (dunklOp μ g)).eval x) := by
  rw [integral_abs_rpow_mul_dunklSecondOrder_eq hμ hR hw_even hw_cont hw_deriv hw'_int hwR f g]
  have hcomm :
      ∫ x in (-R)..R, |x| ^ (2 * μ) * f.eval x *
          (w' x * (dunklOp μ g).eval x + w x * (dunklOp μ (dunklOp μ g)).eval x) =
        ∫ x in (-R)..R, |x| ^ (2 * μ) *
          (w' x * (dunklOp μ g).eval x + w x * (dunklOp μ (dunklOp μ g)).eval x) * f.eval x :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hcomm, integral_abs_rpow_mul_dunklSecondOrder_eq hμ hR hw_even hw_cont hw_deriv hw'_int hwR
    g f]
  congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- **Symmetry of parity-projection multipliers against any even integrable weight `W`**:
for any even weight `W : ℝ → ℝ` on `[-R, R]` whose products with polynomials are integrable,
and any scalars `c₀, c₁ : ℝ`, the bilinear form
`(f, g) ↦ ∫_{-R}^{R} W(x) (c₀ f_even(x) + c₁ f_odd(x)) g(x)` is symmetric in `f` and `g`. -/
theorem integral_even_weight_mul_parityProj_symm {R : ℝ} {W : ℝ → ℝ}
    (hW_even : ∀ x, W (-x) = W x)
    (hW_int : ∀ p : ℝ[X], IntervalIntegrable (fun x ↦ W x * p.eval x) volume (-R) R)
    (c₀ c₁ : ℝ) (f g : ℝ[X]) :
    ∫ x in (-R)..R, W x * (c₀ * f.evenPart.eval x + c₁ * f.oddPart.eval x) * g.eval x =
      ∫ x in (-R)..R, W x * f.eval x * (c₀ * g.evenPart.eval x + c₁ * g.oddPart.eval x) := by
  have hint : ∀ u v : ℝ[X],
      IntervalIntegrable (fun x ↦ W x * (u.eval x * v.eval x)) volume (-R) R := fun u v ↦ by
    simpa only [eval_mul] using hW_int (u * v)
  have heval_parity : ∀ u v : ℝ[X],
      ∫ x in (-R)..R, W x * (c₀ * u.evenPart.eval x + c₁ * u.oddPart.eval x) * v.eval x =
        c₀ * (∫ x in (-R)..R, W x * (u.evenPart.eval x * v.evenPart.eval x)) +
        c₁ * (∫ x in (-R)..R, W x * (u.oddPart.eval x * v.oddPart.eval x)) := by
    intro u v
    have heo : ∫ x in (-R)..R, W x * (u.evenPart.eval x * v.oddPart.eval x) = 0 :=
      intervalIntegral.integral_eq_zero_of_odd (Eventually.of_forall fun x ↦ by
        rw [hW_even x, eval_evenPart_neg, eval_oddPart_neg]; ring) R
    have hoe : ∫ x in (-R)..R, W x * (u.oddPart.eval x * v.evenPart.eval x) = 0 :=
      intervalIntegral.integral_eq_zero_of_odd (Eventually.of_forall fun x ↦ by
        rw [hW_even x, eval_oddPart_neg, eval_evenPart_neg]; ring) R
    have h1 := ((hint u.evenPart v.evenPart).const_mul c₀).add
      ((hint u.evenPart v.oddPart).const_mul c₀)
    have h2 := ((hint u.oddPart v.evenPart).const_mul c₁).add
      ((hint u.oddPart v.oddPart).const_mul c₁)
    have hexpand :
        ∫ x in (-R)..R, W x * (c₀ * u.evenPart.eval x + c₁ * u.oddPart.eval x) * v.eval x =
          ((∫ x in (-R)..R, c₀ * (W x * (u.evenPart.eval x * v.evenPart.eval x))) +
            (∫ x in (-R)..R, c₀ * (W x * (u.evenPart.eval x * v.oddPart.eval x)))) +
          ((∫ x in (-R)..R, c₁ * (W x * (u.oddPart.eval x * v.evenPart.eval x))) +
            (∫ x in (-R)..R, c₁ * (W x * (u.oddPart.eval x * v.oddPart.eval x)))) := by
      rw [← intervalIntegral.integral_add ((hint u.evenPart v.evenPart).const_mul c₀)
            ((hint u.evenPart v.oddPart).const_mul c₀),
        ← intervalIntegral.integral_add ((hint u.oddPart v.evenPart).const_mul c₁)
            ((hint u.oddPart v.oddPart).const_mul c₁),
        ← intervalIntegral.integral_add h1 h2]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hv : v.eval x = v.evenPart.eval x + v.oddPart.eval x := by
        rw [← eval_add, evenPart_add_oddPart]
      rw [hv]; ring
    rw [hexpand, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, heo, hoe]; ring
  rw [heval_parity f g]
  have hcomm :
      ∫ x in (-R)..R, W x * f.eval x * (c₀ * g.evenPart.eval x + c₁ * g.oddPart.eval x) =
        ∫ x in (-R)..R, W x * (c₀ * g.evenPart.eval x + c₁ * g.oddPart.eval x) * f.eval x :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hcomm, heval_parity g f]
  congr 1
  · congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by ring
  · congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by ring

end RealAnalyticDunkl

/-! ### Section 4: Concrete non-vacuity witnesses -/

section ConcreteWitnesses

/-- Concrete rational witness for `Polynomial.dunklOp`:
`T_3(X^3 - 2 X^2 + X - 5) = 9 X^2 - 4 X + 7`. -/
theorem dunklOp_rat_witness :
    dunklOp (3 : ℚ) (X ^ 3 - 2 * X ^ 2 + X - 5) = 9 * X ^ 2 - 4 * X + 7 := by
  have h5 : (5 : ℚ[X]) = C 5 := (C_ofNat 5).symm
  have h2 : (2 : ℚ[X]) = C 2 := (C_ofNat 2).symm
  have h3 : (X : ℚ[X]) ^ 3 = X ^ (2 * 1 + 1) := rfl
  have hsq : (X : ℚ[X]) ^ 2 = X ^ (2 * 1) := rfl
  rw [dunklOp_sub, dunklOp_add, dunklOp_sub, h5, dunklOp_C, h2, dunklOp_C_mul, h3, hsq,
    dunklOp_X_pow_odd, dunklOp_X_pow_even, dunklOp_X]
  simp only [Nat.cast_one, mul_one, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  norm_num [C_ofNat]; ring

/-- Concrete real Dunkl integration-by-parts witness at `μ = 1`, `R = 1`, `f = X ^ 2`, `g = X`:
`∫_{-1}^{1} |x| ^ 2 * ((T_1(X ^ 2))(x) * x + x ^ 2 * (T_1(X))(x)) dx = 2`. -/
theorem dunklOp_ibp_real_witness :
    ∫ x in (-1 : ℝ)..1, |x| ^ (2 * (1 : ℝ)) *
        ((dunklOp (1 : ℝ) (X ^ 2)).eval x * (X : ℝ[X]).eval x +
          (X ^ 2 : ℝ[X]).eval x * (dunklOp (1 : ℝ) X).eval x) = 2 := by
  rw [integral_abs_rpow_mul_dunklOp_add_eq (μ := (1 : ℝ)) (R := (1 : ℝ))
    (by norm_num) zero_lt_one (X ^ 2) X]
  simp only [eval_pow, eval_X]; norm_num

end ConcreteWitnesses

end Polynomial
