module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Turbiner–Zhang `𝔰𝔩₂` Realization and Quasi-Exact Solvability

This module formalizes the polynomial `𝔰𝔩₂` differential-operator realization and Zhang's
algebraization theorem for quasi-exactly solvable (QES) second-order polynomial differential
operators over commutative rings and fields (Turbiner 1988, Kamran–Olver 1990, Ushveridze 1994,
Zhang 2013, Zhang 2016):

1. **Elementary operators (`mulXOp`, `derivOp`)**: multiplication by `X` and differentiation on
   `R[X]`, satisfying `[∂_X, M_X] = 1` and `∂_X^(k+1) M_X = M_X ∂_X^(k+1) + (k + 1) ∂_X^k`.
2. **Turbiner–Zhang `𝔰𝔩₂` realization (`raiseOp`, `lowerOp`, `cartanOp`, `sl2PolyRep`)**:
   `J₊ = X² ∂_X - n X`, `J₋ = ∂_X`, and `J₀ = X ∂_X - (n/2) id` satisfy `[J₊, J₋] = -2 J₀`,
   `[J₊, J₀] = -J₊`, and `[J₋, J₀] = J₋`. Over any field `K` with `2 ≠ 0`,
   `((2 : K) • J₀, J₊, -J₋)` is an `IsSl2Triple` for every `n : ℕ` (including `n = 0`), induces
   `sl2PolyRep K n : 𝔰𝔩₂(K) →ₗ⁅K⁆ End_K(K[X])`, and leaves `Polynomial.degreeLT K (n + 1)`
   invariant.
3. **Quadratic QES operators and algebraization (`secondOrderDiffOp`, `qesSecondOrderOp`,
   `IsQesAlgebraizable`)**: expansion of quadratic expressions in `(J₊, J₀, J₋)` as
   `P₄ ∂_X² + P₃ ∂_X + P₂`, characterization of the quadratic `𝔰𝔩₂`-enveloping image via
   `IsQesAlgebraizable`, and equivalence with `degreeLT K (n + 1)` invariance for `1 ≤ n` over
   characteristic zero fields.
4. **Higher-order identity and `ℚ`-witnesses**: `M_X ∂_X^(k+1) = J₀ ∂_X^k + (n/2) ∂_X^k` (and
   `M_X ∂_X³ = J₀ J₋² + (n/2) ∂_X²`), plus `n = 1` witnesses and an `n = 0` sharpness witness.

Results are proved under standard Lean axioms.

## Main declarations

* `LieAlgebra.QES.mulXOp`, `LieAlgebra.QES.derivOp`, `LieAlgebra.QES.derivOp_mul_mulXOp_sub`,
  `LieAlgebra.QES.derivOp_pow_succ_mul_mulXOp`.
* `LieAlgebra.QES.raiseOp`, `LieAlgebra.QES.lowerOp`, `LieAlgebra.QES.cartanOp`,
  `LieAlgebra.QES.lie_raiseOp_lowerOp`, `LieAlgebra.QES.lie_raiseOp_cartanOp`,
  `LieAlgebra.QES.lie_lowerOp_cartanOp`, `LieAlgebra.QES.isSl2Triple_qes`,
  `LieAlgebra.QES.sl2PolyRep`, `LieAlgebra.QES.raiseOp_mem_degreeLT`,
  `LieAlgebra.QES.lowerOp_mem_degreeLT`, `LieAlgebra.QES.cartanOp_mem_degreeLT`,
  `LieAlgebra.QES.sl2PolyRep_mem_degreeLT`.
* `LieAlgebra.QES.secondOrderDiffOp`, `LieAlgebra.QES.secondOrderDiffOp_injective`,
  `LieAlgebra.QES.qesSecondOrderOp`, `LieAlgebra.QES.qesSecondOrderOp_eq_secondOrderDiffOp`,
  `LieAlgebra.QES.IsQesAlgebraizable`, `LieAlgebra.QES.exists_qesSecondOrderOp_eq_iff`,
  `LieAlgebra.QES.mapsTo_degreeLT_secondOrderDiffOp_iff`.
* `LieAlgebra.QES.mulXOp_mul_derivOp_pow_succ`, `LieAlgebra.QES.mulXOp_mul_derivOp_cube`,
  `LieAlgebra.QES.isQesAlgebraizable_one_witness`,
  `LieAlgebra.QES.not_isQesAlgebraizable_one_witness`,
  `LieAlgebra.QES.mapsTo_degreeLT_zero_sharpness`.

## References

* L. M. Nieto, S. Zarrinkamar, *Hidden $sl(2)-$Symmetry of the Generalized Landau-Zener Vibronic
  Model*, arXiv:2502.21145 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

namespace LieAlgebra.QES

open Polynomial

/-! ### 1. Elementary differential operators on `R[X]` -/

section ElementaryOps

variable (R : Type*) [CommRing R]

/-- Left multiplication by `X` as an `R`-linear endomorphism of `R[X]`. -/
def mulXOp : Module.End R R[X] := LinearMap.mulLeft R Polynomial.X

/-- Definitional unfolding of `mulXOp`. -/
theorem mulXOp_def : mulXOp R = LinearMap.mulLeft R Polynomial.X := by rfl

/-- Evaluation of `mulXOp` on a polynomial `p`. -/
@[simp, grind =]
theorem mulXOp_apply (p : R[X]) : mulXOp R p = Polynomial.X * p := by rfl

/-- Formal polynomial differentiation as an `R`-linear endomorphism of `R[X]`. -/
def derivOp : Module.End R R[X] := Polynomial.derivative

/-- Definitional unfolding of `derivOp`. -/
theorem derivOp_def : derivOp R = Polynomial.derivative := by rfl

/-- Evaluation of `derivOp` on a polynomial `p`. -/
@[simp, grind =]
theorem derivOp_apply (p : R[X]) : derivOp R p = Polynomial.derivative p := by rfl

variable {R}

/-- Iterated power of `mulXOp` acts by multiplication by `X ^ k`. -/
@[simp, grind =]
theorem mulXOp_pow_apply (k : ℕ) (p : R[X]) : (mulXOp R ^ k) p = Polynomial.X ^ k * p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_apply_eq_comp, ih, mulXOp_apply]; ring

/-- Iterated power of `derivOp` acts by iterated polynomial derivative. -/
@[simp, grind =]
theorem derivOp_pow_apply (k : ℕ) (p : R[X]) :
    (derivOp R ^ k) p = Polynomial.derivative^[k] p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, derivOp_apply, ih, Function.iterate_succ_apply']

/-- Weyl algebra commutator relation `derivOp R * mulXOp R - mulXOp R * derivOp R = 1`. -/
theorem derivOp_mul_mulXOp_sub : derivOp R * mulXOp R - mulXOp R * derivOp R = 1 := by
  refine LinearMap.ext fun p ↦ ?_
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, one_apply_eq_self,
    mulXOp_apply, derivOp_apply, derivOp_apply, mulXOp_apply, Polynomial.derivative_mul,
    Polynomial.derivative_X]
  ring

/-- Higher-order Weyl commutation identity
`∂_X ^ (k + 1) * M_X = M_X * ∂_X ^ (k + 1) + (k + 1) • ∂_X ^ k`. -/
theorem derivOp_pow_succ_mul_mulXOp (k : ℕ) :
    derivOp R ^ (k + 1) * mulXOp R =
      mulXOp R * derivOp R ^ (k + 1) + ((k : R) + 1) • derivOp R ^ k := by
  have h1 : derivOp R * mulXOp R = 1 + mulXOp R * derivOp R :=
    sub_eq_iff_eq_add.mp (derivOp_mul_mulXOp_sub (R := R))
  induction k with
  | zero => simp [h1, add_comm]
  | succ k ih =>
      calc derivOp R ^ (k + 2) * mulXOp R
          = derivOp R * (derivOp R ^ (k + 1) * mulXOp R) := by rw [pow_succ', mul_assoc]
        _ = derivOp R * mulXOp R * derivOp R ^ (k + 1) +
              ((k : R) + 1) • derivOp R ^ (k + 1) := by
              rw [ih, mul_add, mul_smul_comm, ← mul_assoc, ← pow_succ']
        _ = mulXOp R * derivOp R ^ (k + 2) + ((k + 1 : ℕ) + 1 : R) • derivOp R ^ (k + 1) := by
              rw [h1, add_mul, one_mul, mul_assoc, ← pow_succ' (derivOp R) (k + 1)]
              push_cast
              module

end ElementaryOps

/-! ### 2. Turbiner–Zhang `𝔰𝔩₂` differential realization -/

section Sl2Realization

variable (R : Type*) [CommRing R]

/-- The Turbiner raising differential operator `J₊ = X² ∂_X - n X` on `R[X]`. -/
def raiseOp (n : ℕ) : Module.End R R[X] :=
  mulXOp R ^ 2 * derivOp R - (n : R) • mulXOp R

/-- Definitional unfolding of `raiseOp`. -/
theorem raiseOp_def (n : ℕ) :
    raiseOp R n = mulXOp R ^ 2 * derivOp R - (n : R) • mulXOp R := by rfl

/-- Evaluation of `raiseOp` on a polynomial `p`. -/
@[simp, grind =]
theorem raiseOp_apply (n : ℕ) (p : R[X]) :
    raiseOp R n p = Polynomial.X ^ 2 * Polynomial.derivative p - n • (Polynomial.X * p) := by
  rw [raiseOp_def, LinearMap.sub_apply, mul_apply_eq_comp, mulXOp_pow_apply, derivOp_apply,
    LinearMap.smul_apply, mulXOp_apply, Nat.cast_smul_eq_nsmul]

/-- The Turbiner lowering differential operator `J₋ = ∂_X` on `R[X]`. -/
def lowerOp : Module.End R R[X] := derivOp R

/-- Definitional unfolding of `lowerOp`. -/
theorem lowerOp_def : lowerOp R = derivOp R := by rfl

/-- Evaluation of `lowerOp` on a polynomial `p`. -/
@[simp, grind =]
theorem lowerOp_apply (p : R[X]) : lowerOp R p = Polynomial.derivative p := by
  rw [lowerOp_def, derivOp_apply]

variable (K : Type*) [Field K]

/-- The Turbiner Cartan differential operator `J₀ = X ∂_X - (n / 2) id` on `K[X]`. -/
def cartanOp (n : ℕ) : Module.End K K[X] :=
  mulXOp K * derivOp K - ((n : K) / 2) • 1

/-- Definitional unfolding of `cartanOp`. -/
theorem cartanOp_def (n : ℕ) :
    cartanOp K n = mulXOp K * derivOp K - ((n : K) / 2) • 1 := by rfl

/-- Evaluation of `cartanOp` on a polynomial `p`. -/
@[simp, grind =]
theorem cartanOp_apply (n : ℕ) (p : K[X]) :
    cartanOp K n p = Polynomial.X * Polynomial.derivative p - ((n : K) / 2) • p := by
  rw [cartanOp_def, LinearMap.sub_apply, mul_apply_eq_comp, mulXOp_apply, derivOp_apply,
    LinearMap.smul_apply, one_apply_eq_self]

end Sl2Realization

section LieAlgebraStructure

attribute [local instance 100] LieRing.ofAssociativeRing

section

variable {K : Type*} [Field K]

/-- Bracket relation `⁅raiseOp K n, cartanOp K n⁆ = -raiseOp K n`. -/
theorem lie_raiseOp_cartanOp (n : ℕ) :
    ⁅raiseOp K n, cartanOp K n⁆ = -raiseOp K n := by
  refine LinearMap.ext fun p ↦ ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, LinearMap.neg_apply]
  simp only [raiseOp_apply, cartanOp_apply, ← Nat.cast_smul_eq_nsmul K n,
    Polynomial.smul_eq_C_mul]
  rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C_mul,
    Polynomial.derivative_mul, Polynomial.derivative_X]
  simp only [Nat.cast_ofNat, pow_one, Nat.add_one_sub_one, mul_one, one_mul, map_ofNat]
  ring

/-- Bracket relation `⁅lowerOp K, cartanOp K n⁆ = lowerOp K`. -/
theorem lie_lowerOp_cartanOp (n : ℕ) :
    ⁅lowerOp K, cartanOp K n⁆ = lowerOp K := by
  refine LinearMap.ext fun p ↦ ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp]
  simp only [lowerOp_apply, cartanOp_apply, Polynomial.smul_eq_C_mul]
  rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C_mul]
  ring

variable [NeZero (2 : K)]

private theorem neg_two_mul_half (n : ℕ) : (-2 : K) * ((n : K) / 2) = -(n : K) := by
  have := NeZero.ne (2 : K); field_simp

private theorem two_mul_half (n : ℕ) : (2 : K) * ((n : K) / 2) = (n : K) := by
  have := NeZero.ne (2 : K); field_simp

/-- Bracket relation `⁅raiseOp K n, lowerOp K⁆ = (-2 : K) • cartanOp K n`. -/
theorem lie_raiseOp_lowerOp (n : ℕ) :
    ⁅raiseOp K n, lowerOp K⁆ = (-2 : K) • cartanOp K n := by
  refine LinearMap.ext fun p ↦ ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, LinearMap.smul_apply]
  simp only [raiseOp_apply, lowerOp_apply, cartanOp_apply, ← Nat.cast_smul_eq_nsmul K n,
    Polynomial.smul_eq_C_mul]
  rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
    Polynomial.derivative_X]
  simp only [Nat.cast_ofNat, pow_one, Nat.add_one_sub_one, mul_one, one_mul, map_ofNat]
  have hC : C (-2 : K) * (C ((n : K) / 2) * p) = -(C (n : K) * p) := by
    rw [← mul_assoc, ← map_mul, neg_two_mul_half n, map_neg, neg_mul]
  rw [mul_sub, hC, map_neg, map_ofNat]
  ring

private theorem two_smul_cartanOp_one (n : ℕ) :
    (((2 : K) • cartanOp K n) (1 : K[X])) = -C (n : K) := by
  rw [LinearMap.smul_apply, cartanOp_apply, Polynomial.derivative_one, mul_zero, zero_sub,
    smul_neg, smul_smul, two_mul_half n, Polynomial.smul_eq_C_mul, mul_one]

private theorem two_smul_cartanOp_X (n : ℕ) :
    (((2 : K) • cartanOp K n) (Polynomial.X : K[X])) = C (2 - (n : K)) * Polynomial.X := by
  rw [LinearMap.smul_apply, cartanOp_apply, Polynomial.derivative_X, mul_one, smul_sub,
    smul_smul, two_mul_half n, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, map_sub,
    map_ofNat]
  ring

/-- The Turbiner differential operators `((2 : K) • cartanOp K n, raiseOp K n, -lowerOp K)` form
an `IsSl2Triple` over `K` for every `n : ℕ` (including `n = 0`). -/
theorem isSl2Triple_qes (n : ℕ) :
    IsSl2Triple ((2 : K) • cartanOp K n) (raiseOp K n) (-lowerOp K) where
  h_ne_zero := by
    intro h0
    have h1 : (((2 : K) • cartanOp K n) (1 : K[X])) = 0 := by rw [h0]; rfl
    have hX : (((2 : K) • cartanOp K n) (Polynomial.X : K[X])) = 0 := by rw [h0]; rfl
    rw [two_smul_cartanOp_one] at h1
    rw [two_smul_cartanOp_X] at hX
    have hn0 : (n : K) = 0 := by simpa using congrArg (fun p : K[X] ↦ p.coeff 0) h1
    have hc1 := congrArg (fun p : K[X] ↦ p.coeff 1) hX
    simp only [Polynomial.coeff_C_mul_X, Polynomial.coeff_zero, hn0, sub_zero] at hc1
    exact NeZero.ne (2 : K) hc1
  lie_e_f := by rw [lie_neg, lie_raiseOp_lowerOp, neg_smul, neg_neg]
  lie_h_e_nsmul := by
    rw [smul_lie, ← lie_skew (cartanOp K n), lie_raiseOp_cartanOp, neg_neg, two_smul K,
      two_smul ℕ]
  lie_h_f_nsmul := by
    rw [smul_lie, lie_neg, ← lie_skew (cartanOp K n), lie_lowerOp_cartanOp, neg_neg, smul_neg,
      two_smul K, two_smul ℕ, neg_neg]

/-- Dual `IsSl2Triple` realization `((-2 : K) • cartanOp K n, -lowerOp K, raiseOp K n)`. -/
theorem isSl2Triple_qes_neg (n : ℕ) :
    IsSl2Triple ((-2 : K) • cartanOp K n) (-lowerOp K) (raiseOp K n) := by
  simpa [neg_smul] using (isSl2Triple_qes (K := K) n).symm

/-- Swapped `IsSl2Triple` realization `((-2 : K) • cartanOp K n, lowerOp K, -raiseOp K n)`. -/
theorem isSl2Triple_qes_swap (n : ℕ) :
    IsSl2Triple ((-2 : K) • cartanOp K n) (lowerOp K) (-raiseOp K n) := by
  simpa [neg_smul] using (isSl2Triple_qes_neg (K := K) n).neg_symm

end

variable (K : Type*) [Field K] [NeZero (2 : K)]

/-- The Turbiner polynomial `𝔰𝔩₂`-representation `sl (Fin 2) K →ₗ⁅K⁆ Module.End K K[X]`,
sending `(E₀₁, E₁₀, E₀₀ - E₁₁)` to `(raiseOp K n, -lowerOp K, (2 : K) • cartanOp K n)`. -/
def sl2PolyRep (n : ℕ) :
    LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K K[X] :=
  TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis K) (TauCeti.lie_slFinTwoBasis_zero_one K)
    (TauCeti.lie_slFinTwoBasis_two_zero K) (TauCeti.lie_slFinTwoBasis_two_one K)
    (raiseOp K n) (-lowerOp K) ((2 : K) • cartanOp K n)
    (isSl2Triple_qes (K := K) n).lie_e_f
    (by rw [(isSl2Triple_qes (K := K) n).lie_h_e_nsmul, two_smul ℕ, two_smul K])
    (by rw [(isSl2Triple_qes (K := K) n).lie_h_f_nsmul, two_smul ℕ, two_smul K])

/-- Definitional unfolding of `sl2PolyRep` via `TauCeti.lieHomOfSl2Basis`. -/
theorem sl2PolyRep_def (n : ℕ) :
    sl2PolyRep K n =
      TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis K) (TauCeti.lie_slFinTwoBasis_zero_one K)
        (TauCeti.lie_slFinTwoBasis_two_zero K) (TauCeti.lie_slFinTwoBasis_two_one K)
        (raiseOp K n) (-lowerOp K) ((2 : K) • cartanOp K n)
        (isSl2Triple_qes (K := K) n).lie_e_f
        (by rw [(isSl2Triple_qes (K := K) n).lie_h_e_nsmul, two_smul ℕ, two_smul K])
        (by rw [(isSl2Triple_qes (K := K) n).lie_h_f_nsmul, two_smul ℕ, two_smul K]) := by
  rfl

variable {K}

/-- `sl2PolyRep` sends `E₀₁` to `raiseOp K n`. -/
@[simp, grind =]
theorem sl2PolyRep_single_zero_one (n : ℕ) :
    sl2PolyRep K n (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1) = raiseOp K n := by
  rw [sl2PolyRep_def, ← TauCeti.slFinTwoBasis_zero K]
  exact TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ 0

/-- `sl2PolyRep` sends `E₁₀` to `-lowerOp K`. -/
@[simp, grind =]
theorem sl2PolyRep_single_one_zero (n : ℕ) :
    sl2PolyRep K n (LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1) = -lowerOp K := by
  rw [sl2PolyRep_def, ← TauCeti.slFinTwoBasis_one K]
  exact TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ 1

/-- `sl2PolyRep` sends `E₀₀ - E₁₁` to `(2 : K) • cartanOp K n`. -/
@[simp, grind =]
theorem sl2PolyRep_singleSubSingle_zero_one (n : ℕ) :
    sl2PolyRep K n (LieAlgebra.SpecialLinear.singleSubSingle 0 1 1) = (2 : K) • cartanOp K n := by
  rw [sl2PolyRep_def, ← TauCeti.slFinTwoBasis_two K]
  exact TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ 2

end LieAlgebraStructure

section DegreeLTInvariance

private theorem coeff_eq_zero_of_mem_degreeLT {R : Type*} [CommRing R] {n : ℕ} {p : R[X]}
    (hp : p ∈ Polynomial.degreeLT R (n + 1)) {m : ℕ} (hm : n + 1 ≤ m) : p.coeff m = 0 :=
  Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hp) (WithBot.coe_le_coe.mpr hm))

/-- `raiseOp R n` preserves the finite-dimensional polynomial subspace `degreeLT R (n + 1)`. -/
theorem raiseOp_mem_degreeLT {R : Type*} [CommRing R] (n : ℕ) {p : R[X]}
    (hp : p ∈ Polynomial.degreeLT R (n + 1)) :
    raiseOp R n p ∈ Polynomial.degreeLT R (n + 1) := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [raiseOp_apply, ← Nat.cast_smul_eq_nsmul R n, Polynomial.smul_eq_C_mul,
    Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
  rcases Nat.lt_trichotomy m 2 with hm2 | rfl | hm2
  · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · omega
    · simp [(by omega : n = 0)]
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · have hp1 := coeff_eq_zero_of_mem_degreeLT hp (m := 1) (by omega)
      simp [Polynomial.coeff_derivative, hp1]
    · simp [Polynomial.coeff_derivative]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, Nat.add_sub_cancel,
      Polynomial.coeff_derivative, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    rcases eq_or_ne (k + 1) n with hkn | hkn
    · have hkn' : (k : R) + 1 = (n : R) := by rw [← Nat.cast_one, ← Nat.cast_add, hkn]
      linear_combination p.coeff (k + 1) * hkn'
    · have hpk := coeff_eq_zero_of_mem_degreeLT hp (m := k + 1) (by omega)
      simp [hpk]

/-- `lowerOp R` preserves `degreeLT R (n + 1)`. -/
theorem lowerOp_mem_degreeLT {R : Type*} [CommRing R] (n : ℕ) {p : R[X]}
    (hp : p ∈ Polynomial.degreeLT R (n + 1)) :
    lowerOp R p ∈ Polynomial.degreeLT R (n + 1) := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  have hp1 := coeff_eq_zero_of_mem_degreeLT hp (m := m + 1) (by omega)
  simp [lowerOp_apply, Polynomial.coeff_derivative, hp1]

/-- `cartanOp K n` preserves `degreeLT K (n + 1)`. -/
theorem cartanOp_mem_degreeLT {K : Type*} [Field K] (n : ℕ) {p : K[X]}
    (hp : p ∈ Polynomial.degreeLT K (n + 1)) :
    cartanOp K n p ∈ Polynomial.degreeLT K (n + 1) := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [cartanOp_apply, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply]
  rcases m with _ | m
  · omega
  · have hpm := coeff_eq_zero_of_mem_degreeLT hp (m := m + 1) hm
    simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hpm]

/-- Every operator in the image of `sl2PolyRep K n` preserves `degreeLT K (n + 1)`. -/
theorem sl2PolyRep_mem_degreeLT {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ)
    (A : LieAlgebra.SpecialLinear.sl (Fin 2) K) {p : K[X]}
    (hp : p ∈ Polynomial.degreeLT K (n + 1)) :
    sl2PolyRep K n A p ∈ Polynomial.degreeLT K (n + 1) := by
  have hA := TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle A zero_ne_one
  rw [hA, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [sl2PolyRep_single_zero_one, sl2PolyRep_single_one_zero,
    sl2PolyRep_singleSubSingle_zero_one, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.neg_apply]
  refine Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (raiseOp_mem_degreeLT n hp))
    (Submodule.smul_mem _ _ (Submodule.neg_mem _ (lowerOp_mem_degreeLT n hp))))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (cartanOp_mem_degreeLT n hp)))

end DegreeLTInvariance

/-! ### 3. Quadratic QES operators & Zhang's algebraization theorem -/

section SecondOrderDiffOp

variable {R : Type*} [CommRing R]

/-- The second-order polynomial differential operator `p ↦ P₄ p'' + P₃ p' + P₂ p` on `R[X]`. -/
def secondOrderDiffOp (P₄ P₃ P₂ : R[X]) : Module.End R R[X] :=
  LinearMap.mulLeft R P₄ * derivOp R ^ 2 +
    LinearMap.mulLeft R P₃ * derivOp R + LinearMap.mulLeft R P₂

/-- Definitional unfolding of `secondOrderDiffOp`. -/
theorem secondOrderDiffOp_def (P₄ P₃ P₂ : R[X]) :
    secondOrderDiffOp P₄ P₃ P₂ =
      LinearMap.mulLeft R P₄ * derivOp R ^ 2 +
        LinearMap.mulLeft R P₃ * derivOp R + LinearMap.mulLeft R P₂ := by rfl

/-- Evaluation of `secondOrderDiffOp P₄ P₃ P₂` on a polynomial `p`. -/
@[simp, grind =]
theorem secondOrderDiffOp_apply (P₄ P₃ P₂ p : R[X]) :
    secondOrderDiffOp P₄ P₃ P₂ p =
      P₄ * Polynomial.derivative^[2] p + P₃ * Polynomial.derivative p + P₂ * p := by
  simp [secondOrderDiffOp_def, mul_apply_eq_comp, LinearMap.mulLeft_apply]

/-- Additivity of `secondOrderDiffOp` in the coefficient polynomials `(P₄, P₃, P₂)`. -/
theorem secondOrderDiffOp_add (P₄ Q₄ P₃ Q₃ P₂ Q₂ : R[X]) :
    secondOrderDiffOp (P₄ + Q₄) (P₃ + Q₃) (P₂ + Q₂) =
      secondOrderDiffOp P₄ P₃ P₂ + secondOrderDiffOp Q₄ Q₃ Q₂ := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [secondOrderDiffOp_apply, LinearMap.add_apply]
  ring

/-- `R`-scalar compatibility of `secondOrderDiffOp` in the coefficient polynomials. -/
theorem secondOrderDiffOp_smul (c : R) (P₄ P₃ P₂ : R[X]) :
    secondOrderDiffOp (c • P₄) (c • P₃) (c • P₂) = c • secondOrderDiffOp P₄ P₃ P₂ := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [secondOrderDiffOp_apply, LinearMap.smul_apply, Polynomial.smul_eq_C_mul]
  ring

/-- Over any field `K` with `2 ≠ 0`, `secondOrderDiffOp P₄ P₃ P₂` uniquely determines
`(P₄, P₃, P₂)`. -/
theorem secondOrderDiffOp_injective {K : Type*} [Field K] [NeZero (2 : K)]
    {P₄ Q₄ P₃ Q₃ P₂ Q₂ : K[X]}
    (h : secondOrderDiffOp P₄ P₃ P₂ = secondOrderDiffOp Q₄ Q₃ Q₂) :
    P₄ = Q₄ ∧ P₃ = Q₃ ∧ P₂ = Q₂ := by
  have h1 := LinearMap.congr_fun h (1 : K[X])
  have hX := LinearMap.congr_fun h (Polynomial.X : K[X])
  have hX2 := LinearMap.congr_fun h (Polynomial.X ^ 2 : K[X])
  simp only [secondOrderDiffOp_apply, Function.iterate_succ_apply', Function.iterate_zero_apply,
    Polynomial.derivative_one, mul_zero, zero_add, mul_one, Polynomial.derivative_X,
    Polynomial.derivative_zero] at h1 hX
  have h3 : P₃ = Q₃ := add_right_cancel (h1 ▸ hX)
  have h4 : P₄ = Q₄ := by
    simp only [secondOrderDiffOp_apply, Function.iterate_succ_apply', Function.iterate_zero_apply,
      Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.derivative_mul,
      Polynomial.derivative_X, mul_one] at hX2
    rw [h1, h3] at hX2
    have hmul : P₄ * C (2 : K) = Q₄ * C (2 : K) := by
      simpa [add_assoc, (map_ofNat C (2 : ℕ)).symm] using add_right_cancel hX2
    exact mul_right_cancel₀ (Polynomial.C_ne_zero.mpr (NeZero.ne 2)) hmul
  exact ⟨h4, h3, h1⟩

end SecondOrderDiffOp

section QesOperators

variable (K : Type*) [Field K]

/-- General quadratic expression in the Turbiner `𝔰𝔩₂` generators `(J₊, J₀, J₋)` on `K[X]`. -/
def qesSecondOrderOp (n : ℕ) (cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c : K) :
    Module.End K K[X] :=
  cₚₚ • (raiseOp K n ^ 2) + cₚ₀ • (raiseOp K n * cartanOp K n) +
    cₚₘ • (raiseOp K n * lowerOp K) + c₀ₘ • (cartanOp K n * lowerOp K) +
    cₘₘ • (lowerOp K ^ 2) + cₚ • raiseOp K n + c₀ • cartanOp K n +
    cₘ • lowerOp K + c • 1

/-- Definitional unfolding of `qesSecondOrderOp`. -/
theorem qesSecondOrderOp_def (n : ℕ) (cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c : K) :
    qesSecondOrderOp K n cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c =
      cₚₚ • (raiseOp K n ^ 2) + cₚ₀ • (raiseOp K n * cartanOp K n) +
        cₚₘ • (raiseOp K n * lowerOp K) + c₀ₘ • (cartanOp K n * lowerOp K) +
        cₘₘ • (lowerOp K ^ 2) + cₚ • raiseOp K n + c₀ • cartanOp K n +
        cₘ • lowerOp K + c • 1 := by rfl

/-- Evaluation of `qesSecondOrderOp` on a polynomial `p`. -/
@[simp, grind =]
theorem qesSecondOrderOp_apply (n : ℕ) (cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c : K) (p : K[X]) :
    qesSecondOrderOp K n cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c p =
      cₚₚ • raiseOp K n (raiseOp K n p) + cₚ₀ • raiseOp K n (cartanOp K n p) +
        cₚₘ • raiseOp K n (lowerOp K p) + c₀ₘ • cartanOp K n (lowerOp K p) +
        cₘₘ • lowerOp K (lowerOp K p) + cₚ • raiseOp K n p +
        c₀ • cartanOp K n p + cₘ • lowerOp K p + c • p := by
  simp [qesSecondOrderOp_def, sq]

variable {K}

/-- Every `qesSecondOrderOp` preserves `Polynomial.degreeLT K (n + 1)`. -/
theorem qesSecondOrderOp_mem_degreeLT (n : ℕ) (cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c : K) {p : K[X]}
    (hp : p ∈ Polynomial.degreeLT K (n + 1)) :
    qesSecondOrderOp K n cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c p ∈ Polynomial.degreeLT K (n + 1) := by
  rw [qesSecondOrderOp_apply]
  have h1 := raiseOp_mem_degreeLT n hp
  have h2 := cartanOp_mem_degreeLT n hp
  have h3 := lowerOp_mem_degreeLT n hp
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_
  · exact Submodule.smul_mem _ _ (raiseOp_mem_degreeLT n h1)
  · exact Submodule.smul_mem _ _ (raiseOp_mem_degreeLT n h2)
  · exact Submodule.smul_mem _ _ (raiseOp_mem_degreeLT n h3)
  · exact Submodule.smul_mem _ _ (cartanOp_mem_degreeLT n h3)
  · exact Submodule.smul_mem _ _ (lowerOp_mem_degreeLT n h3)
  · exact Submodule.smul_mem _ _ h1
  · exact Submodule.smul_mem _ _ h2
  · exact Submodule.smul_mem _ _ h3
  · exact Submodule.smul_mem _ _ hp

private theorem raiseOp_sq_eq (n : ℕ) :
    raiseOp K n ^ 2 =
      secondOrderDiffOp (Polynomial.X ^ 4) (C (2 - 2 * (n : K)) * Polynomial.X ^ 3)
        (C ((n : K) * ((n : K) - 1)) * Polynomial.X ^ 2) := by
  refine LinearMap.ext fun p ↦ ?_
  rw [sq, mul_apply_eq_comp, secondOrderDiffOp_apply]
  simp only [raiseOp_apply, ← Nat.cast_smul_eq_nsmul K n, Polynomial.smul_eq_C_mul]
  rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
    Polynomial.derivative_X]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.cast_ofNat, pow_one,
    Nat.add_one_sub_one, mul_one, one_mul, map_sub, map_mul, map_one, map_ofNat]
  ring

private theorem raiseOp_mul_cartanOp_eq [NeZero (2 : K)] (n : ℕ) :
    raiseOp K n * cartanOp K n =
      secondOrderDiffOp (Polynomial.X ^ 3) (C (1 - 3 * (n : K) / 2) * Polynomial.X ^ 2)
        (C ((n : K) ^ 2 / 2) * Polynomial.X) := by
  refine LinearMap.ext fun p ↦ ?_
  rw [mul_apply_eq_comp, raiseOp_apply, cartanOp_apply, secondOrderDiffOp_apply,
    ← Nat.cast_smul_eq_nsmul K n, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C_mul]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, one_mul]
  have hCn : C (n : K) = 2 * C ((n : K) / 2) := by
    nth_rw 1 [← two_mul_half (K := K) n]; rw [map_mul, map_ofNat]
  have hC3 : C (1 - 3 * (n : K) / 2) = 1 - 3 * C ((n : K) / 2) := by
    rw [mul_div_assoc, map_sub, map_one, map_mul, map_ofNat]
  have hC2 : C ((n : K) ^ 2 / 2) = C (n : K) * C ((n : K) / 2) := by
    rw [sq, mul_div_assoc, map_mul]
  rw [hC3, hC2, hCn]
  ring

private theorem raiseOp_mul_lowerOp_eq (n : ℕ) :
    raiseOp K n * lowerOp K =
      secondOrderDiffOp (Polynomial.X ^ 2) (-(C (n : K) * Polynomial.X)) 0 := by
  refine LinearMap.ext fun p ↦ ?_
  simp [mul_apply_eq_comp, ← Nat.cast_smul_eq_nsmul K n, Polynomial.smul_eq_C_mul,
    Function.iterate_succ_apply']
  ring

private theorem cartanOp_mul_lowerOp_eq (n : ℕ) :
    cartanOp K n * lowerOp K = secondOrderDiffOp Polynomial.X (-C ((n : K) / 2)) 0 := by
  refine LinearMap.ext fun p ↦ ?_
  simp [mul_apply_eq_comp, Polynomial.smul_eq_C_mul, Function.iterate_succ_apply']
  ring

private theorem lowerOp_sq_eq : lowerOp K ^ 2 = secondOrderDiffOp (1 : K[X]) 0 0 := by
  refine LinearMap.ext fun p ↦ ?_
  simp [sq, mul_apply_eq_comp, Function.iterate_succ_apply']

private theorem raiseOp_eq_secondOrder (n : ℕ) :
    raiseOp K n = secondOrderDiffOp 0 (Polynomial.X ^ 2) (-(C (n : K) * Polynomial.X)) := by
  refine LinearMap.ext fun p ↦ ?_
  simp [← Nat.cast_smul_eq_nsmul K n, Polynomial.smul_eq_C_mul]; ring

private theorem cartanOp_eq_secondOrder (n : ℕ) :
    cartanOp K n = secondOrderDiffOp 0 Polynomial.X (-C ((n : K) / 2)) := by
  refine LinearMap.ext fun p ↦ ?_
  simp [Polynomial.smul_eq_C_mul]; ring

private theorem lowerOp_eq_secondOrder : lowerOp K = secondOrderDiffOp (0 : K[X]) 1 0 := by
  refine LinearMap.ext fun p ↦ ?_; simp

private theorem one_eq_secondOrder : (1 : Module.End K K[X]) = secondOrderDiffOp 0 0 1 := by
  refine LinearMap.ext fun p ↦ ?_; simp

/-- Expansion of `qesSecondOrderOp` as an explicit `secondOrderDiffOp P₄ P₃ P₂`. -/
theorem qesSecondOrderOp_eq_secondOrderDiffOp [NeZero (2 : K)] (n : ℕ)
    (cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c : K) :
    qesSecondOrderOp K n cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c =
      secondOrderDiffOp
        (C cₚₚ * Polynomial.X ^ 4 + C cₚ₀ * Polynomial.X ^ 3 + C cₚₘ * Polynomial.X ^ 2 +
          C c₀ₘ * Polynomial.X + C cₘₘ)
        (C (cₚₚ * (2 - 2 * (n : K))) * Polynomial.X ^ 3 +
          C (cₚ + cₚ₀ * (1 - 3 * (n : K) / 2)) * Polynomial.X ^ 2 +
          C (c₀ - (n : K) * cₚₘ) * Polynomial.X + C (cₘ - (n : K) / 2 * c₀ₘ))
        (C (cₚₚ * (n : K) * ((n : K) - 1)) * Polynomial.X ^ 2 +
          C ((n : K) ^ 2 / 2 * cₚ₀ - (n : K) * cₚ) * Polynomial.X +
          C (c - (n : K) / 2 * c₀)) := by
  rw [qesSecondOrderOp_def, raiseOp_sq_eq, raiseOp_mul_cartanOp_eq, raiseOp_mul_lowerOp_eq,
    cartanOp_mul_lowerOp_eq, lowerOp_sq_eq, raiseOp_eq_secondOrder, cartanOp_eq_secondOrder,
    lowerOp_eq_secondOrder, one_eq_secondOrder]
  simp only [← secondOrderDiffOp_smul, ← secondOrderDiffOp_add]
  congr 1 <;> · simp only [Polynomial.smul_eq_C_mul, map_add, map_sub, map_mul, map_ofNat]; ring

end QesOperators

section Algebraizability

variable (K : Type*) [Field K]

/-- A triple `(P₄, P₃, P₂)` is QES-algebraizable of degree `n` if `deg P₄ ≤ 4`, `deg P₃ ≤ 3`,
`deg P₂ ≤ 2`, and the three Zhang compatibility relations hold. -/
def IsQesAlgebraizable (n : ℕ) (P₄ P₃ P₂ : K[X]) : Prop :=
  P₄ ∈ Polynomial.degreeLT K 5 ∧ P₃ ∈ Polynomial.degreeLT K 4 ∧ P₂ ∈ Polynomial.degreeLT K 3 ∧
    P₃.coeff 3 = -2 * ((n : K) - 1) * P₄.coeff 4 ∧
    P₂.coeff 2 = (n : K) * ((n : K) - 1) * P₄.coeff 4 ∧
    P₂.coeff 1 = -(n : K) * (((n : K) - 1) * P₄.coeff 3 + P₃.coeff 2)

/-- Definitional unfolding of `IsQesAlgebraizable`. -/
theorem isQesAlgebraizable_def (n : ℕ) (P₄ P₃ P₂ : K[X]) :
    IsQesAlgebraizable K n P₄ P₃ P₂ =
      (P₄ ∈ Polynomial.degreeLT K 5 ∧ P₃ ∈ Polynomial.degreeLT K 4 ∧
        P₂ ∈ Polynomial.degreeLT K 3 ∧ P₃.coeff 3 = -2 * ((n : K) - 1) * P₄.coeff 4 ∧
        P₂.coeff 2 = (n : K) * ((n : K) - 1) * P₄.coeff 4 ∧
        P₂.coeff 1 = -(n : K) * (((n : K) - 1) * P₄.coeff 3 + P₃.coeff 2)) := by rfl

/-- Characterization of `IsQesAlgebraizable`. -/
@[simp, grind =]
theorem isQesAlgebraizable_iff (n : ℕ) (P₄ P₃ P₂ : K[X]) :
    IsQesAlgebraizable K n P₄ P₃ P₂ ↔
      P₄ ∈ Polynomial.degreeLT K 5 ∧ P₃ ∈ Polynomial.degreeLT K 4 ∧
        P₂ ∈ Polynomial.degreeLT K 3 ∧ P₃.coeff 3 = -2 * ((n : K) - 1) * P₄.coeff 4 ∧
        P₂.coeff 2 = (n : K) * ((n : K) - 1) * P₄.coeff 4 ∧
        P₂.coeff 1 = -(n : K) * (((n : K) - 1) * P₄.coeff 3 + P₃.coeff 2) := by
  rw [isQesAlgebraizable_def]

variable {K}

private theorem eq_sum_C_mul_X_pow_of_mem_degreeLT {d : ℕ} {p : K[X]}
    (hp : p ∈ Polynomial.degreeLT K d) :
    p = ∑ i ∈ Finset.range d, C (p.coeff i) * Polynomial.X ^ i := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < d
  · rw [Finset.sum_eq_single m (fun b _ hbm ↦ by simp [Ne.symm hbm])
      (fun h ↦ absurd (Finset.mem_range.mpr hm) h)]
    simp
  · rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hp)
      (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm))), Finset.sum_eq_zero]
    intro b hb
    have hbd := Finset.mem_range.mp hb
    simp [show m ≠ b by omega]

private theorem C_mul_X_pow_mem_degreeLT (d k : ℕ) (hk : k < d) (a : K) :
    C a * Polynomial.X ^ k ∈ Polynomial.degreeLT K d := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact Polynomial.monomial_coe_mem_degreeLT ⟨k, hk⟩ a

private theorem C_mul_X_mem_degreeLT (d : ℕ) (hd : 1 < d) (a : K) :
    C a * Polynomial.X ∈ Polynomial.degreeLT K d := by
  simpa only [pow_one] using C_mul_X_pow_mem_degreeLT d 1 hd a

private theorem C_mem_degreeLT (d : ℕ) (hd : 0 < d) (a : K) :
    C a ∈ Polynomial.degreeLT K d := by
  simpa only [pow_zero, mul_one] using C_mul_X_pow_mem_degreeLT d 0 hd a

private theorem X_pow_mem_degreeLT {n k : ℕ} (hk : k ≤ n) :
    (Polynomial.X ^ k : K[X]) ∈ Polynomial.degreeLT K (n + 1) :=
  Polynomial.mem_degreeLT.mpr <|
    (Polynomial.degree_X_pow_le k).trans_lt (Nat.cast_lt.mpr (by omega))

/-- **Zhang's Lie-algebraic representation theorem**: `secondOrderDiffOp P₄ P₃ P₂` lies in the
quadratic `𝔰𝔩₂` enveloping image `qesSecondOrderOp K n ...` iff `IsQesAlgebraizable K n P₄ P₃ P₂`.
-/
theorem exists_qesSecondOrderOp_eq_iff [NeZero (2 : K)] (n : ℕ) (P₄ P₃ P₂ : K[X]) :
    (∃ cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c,
        secondOrderDiffOp P₄ P₃ P₂ =
          qesSecondOrderOp K n cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c) ↔
      IsQesAlgebraizable K n P₄ P₃ P₂ := by
  constructor
  · rintro ⟨cₚₚ, cₚ₀, cₚₘ, c₀ₘ, cₘₘ, cₚ, c₀, cₘ, c, h⟩
    rw [qesSecondOrderOp_eq_secondOrderDiffOp] at h
    rcases secondOrderDiffOp_injective h with ⟨rfl, rfl, rfl⟩
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (C_mul_X_pow_mem_degreeLT 5 4 (by omega) _) (C_mul_X_pow_mem_degreeLT 5 3 (by omega) _))
        (C_mul_X_pow_mem_degreeLT 5 2 (by omega) _)) (C_mul_X_mem_degreeLT 5 (by omega) _))
        (C_mem_degreeLT 5 (by omega) _)
    · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (C_mul_X_pow_mem_degreeLT 4 3 (by omega) _) (C_mul_X_pow_mem_degreeLT 4 2 (by omega) _))
        (C_mul_X_mem_degreeLT 4 (by omega) _)) (C_mem_degreeLT 4 (by omega) _)
    · exact Submodule.add_mem _ (Submodule.add_mem _
        (C_mul_X_pow_mem_degreeLT 3 2 (by omega) _) (C_mul_X_mem_degreeLT 3 (by omega) _))
        (C_mem_degreeLT 3 (by omega) _)
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]; norm_num; ring
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]; norm_num; ring
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]; norm_num; field_simp; ring
  · intro hQ
    rcases (isQesAlgebraizable_iff K n P₄ P₃ P₂).mp hQ with ⟨h4, h3, h2, hb3, hd2, hd1⟩
    let cₚₚ := P₄.coeff 4; let cₚ₀ := P₄.coeff 3; let cₚₘ := P₄.coeff 2
    let c₀ₘ := P₄.coeff 1; let cₘₘ := P₄.coeff 0
    let cₚ := P₃.coeff 2 - cₚ₀ * (1 - 3 * (n : K) / 2)
    let c₀ := P₃.coeff 1 + (n : K) * cₚₘ
    let cₘ := P₃.coeff 0 + (n : K) / 2 * c₀ₘ
    let c := P₂.coeff 0 + (n : K) / 2 * c₀
    refine ⟨cₚₚ, cₚ₀, cₚₘ, c₀ₘ, cₘₘ, cₚ, c₀, cₘ, c, ?_⟩
    rw [qesSecondOrderOp_eq_secondOrderDiffOp]
    have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
    congr 1
    · rw [eq_sum_C_mul_X_pow_of_mem_degreeLT h4]
      simp [Finset.sum_range_succ, cₚₚ, cₚ₀, cₚₘ, c₀ₘ, cₘₘ]; ring
    · rw [eq_sum_C_mul_X_pow_of_mem_degreeLT h3]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        mul_one, pow_one, hb3]
      rw [show cₚ + cₚ₀ * (1 - 3 * (n : K) / 2) = P₃.coeff 2 by dsimp [cₚ]; ring,
        show c₀ - (n : K) * cₚₘ = P₃.coeff 1 by dsimp [c₀]; ring,
        show cₘ - (n : K) / 2 * c₀ₘ = P₃.coeff 0 by dsimp [cₘ]; ring,
        show cₚₚ * (2 - 2 * (n : K)) = -2 * ((n : K) - 1) * P₄.coeff 4 by dsimp [cₚₚ]; ring]
      ring
    · rw [eq_sum_C_mul_X_pow_of_mem_degreeLT h2]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        mul_one, pow_one, hd2, hd1]
      rw [show cₚₚ * (n : K) * ((n : K) - 1) = (n : K) * ((n : K) - 1) * P₄.coeff 4 by
          dsimp [cₚₚ]; ring,
        show (n : K) ^ 2 / 2 * cₚ₀ - (n : K) * cₚ =
          -(n : K) * (((n : K) - 1) * P₄.coeff 3 + P₃.coeff 2) by
          dsimp [cₚ, cₚ₀]; field_simp; ring,
        show c - (n : K) / 2 * c₀ = P₂.coeff 0 by dsimp [c]; ring]
      ring

private theorem coeff_secondOrderDiffOp_X_pow (P₄ P₃ P₂ : K[X]) {k m : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ m) :
    (secondOrderDiffOp P₄ P₃ P₂ (Polynomial.X ^ k)).coeff m =
      ((k : K) * ((k : K) - 1)) * P₄.coeff (m - (k - 2)) +
        (k : K) * P₃.coeff (m - (k - 1)) + P₂.coeff (m - k) := by
  rw [secondOrderDiffOp_apply, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.derivative_X_pow, Polynomial.coeff_add, Polynomial.coeff_add]
  have hdesc : (Nat.descFactorial k 2 : K) = (k : K) * ((k : K) - 1) := by
    rcases k with _ | _ | k
    · omega
    · simp
    · rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring
  have hmul : ∀ (Q : K[X]) (a : K) (d : ℕ), d ≤ m →
      (Q * (C a * Polynomial.X ^ d)).coeff m = a * Q.coeff (m - d) := by
    intro Q a d hd
    rw [← mul_assoc, mul_comm Q (C a), Polynomial.coeff_mul_X_pow',
      ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Polynomial.coeff_C_mul]
  rw [hmul P₄ _ (k - 2) (by omega), hmul P₃ _ (k - 1) (by omega), Polynomial.coeff_mul_X_pow',
    ite_eq_left_iff.mpr (fun h ↦ absurd hkm h), hdesc]

/-- **Zhang's algebraization theorem**: over any field `K` of characteristic zero and any `1 ≤ n`,
`secondOrderDiffOp P₄ P₃ P₂` with `deg P₄ ≤ 4`, `deg P₃ ≤ 3`, `deg P₂ ≤ 2` leaves
`Polynomial.degreeLT K (n + 1)` invariant iff `IsQesAlgebraizable K n P₄ P₃ P₂`. -/
theorem mapsTo_degreeLT_secondOrderDiffOp_iff [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    {P₄ P₃ P₂ : K[X]} (h4 : P₄ ∈ Polynomial.degreeLT K 5)
    (h3 : P₃ ∈ Polynomial.degreeLT K 4) (h2 : P₂ ∈ Polynomial.degreeLT K 3) :
    (∀ p ∈ Polynomial.degreeLT K (n + 1),
        secondOrderDiffOp P₄ P₃ P₂ p ∈ Polynomial.degreeLT K (n + 1)) ↔
      IsQesAlgebraizable K n P₄ P₃ P₂ := by
  constructor
  · intro hmap
    have hXn := hmap _ (X_pow_mem_degreeLT (le_refl n))
    have hXn1 := hmap _ (X_pow_mem_degreeLT (Nat.sub_le n 1))
    have heq2 :
        ((n : K) * ((n : K) - 1)) * P₄.coeff 3 + (n : K) * P₃.coeff 2 + P₂.coeff 1 = 0 := by
      have hc := coeff_eq_zero_of_mem_degreeLT hXn (m := n + 1) (by omega)
      rw [coeff_secondOrderDiffOp_X_pow P₄ P₃ P₂ hn (by omega)] at hc
      rcases eq_or_ne n 1 with rfl | hn2
      · simpa using hc
      · rwa [show n + 1 - (n - 2) = 3 by omega, show n + 1 - (n - 1) = 2 by omega,
          show n + 1 - n = 1 by omega] at hc
    have heq1 :
        ((n : K) * ((n : K) - 1)) * P₄.coeff 4 + (n : K) * P₃.coeff 3 + P₂.coeff 2 = 0 := by
      have hc := coeff_eq_zero_of_mem_degreeLT hXn (m := n + 2) (by omega)
      rw [coeff_secondOrderDiffOp_X_pow P₄ P₃ P₂ hn (by omega)] at hc
      rcases eq_or_ne n 1 with rfl | hn2
      · simpa using hc
      · rwa [show n + 2 - (n - 2) = 4 by omega, show n + 2 - (n - 1) = 3 by omega,
          show n + 2 - n = 2 by omega] at hc
    have heq3 :
        (((n : K) - 1) * ((n : K) - 2)) * P₄.coeff 4 + ((n : K) - 1) * P₃.coeff 3 +
          P₂.coeff 2 = 0 := by
      rcases eq_or_ne n 1 with rfl | hn2
      · simpa using coeff_eq_zero_of_mem_degreeLT hXn1 (m := 2) (by omega)
      · have hc := coeff_eq_zero_of_mem_degreeLT hXn1 (m := n + 1) (by omega)
        rw [coeff_secondOrderDiffOp_X_pow P₄ P₃ P₂ (by omega) (by omega)] at hc
        have hcast : ((n - 1 : ℕ) : K) = (n : K) - 1 := by simpa using Nat.cast_sub hn
        rw [hcast, show (n : K) - 1 - 1 = (n : K) - 2 by ring] at hc
        rcases eq_or_ne n 2 with rfl | hn3
        · simpa [sub_self] using hc
        · rwa [show n + 1 - (n - 1 - 2) = 4 by omega, show n + 1 - (n - 1 - 1) = 3 by omega,
            show n + 1 - (n - 1) = 2 by omega] at hc
    have hb3 : P₃.coeff 3 = -2 * ((n : K) - 1) * P₄.coeff 4 := by linear_combination heq1 - heq3
    have hd2 : P₂.coeff 2 = (n : K) * ((n : K) - 1) * P₄.coeff 4 := by
      linear_combination heq1 - (n : K) * hb3
    have hd1 : P₂.coeff 1 = -(n : K) * (((n : K) - 1) * P₄.coeff 3 + P₃.coeff 2) := by
      linear_combination heq2
    exact (isQesAlgebraizable_iff K n P₄ P₃ P₂).mpr ⟨h4, h3, h2, hb3, hd2, hd1⟩
  · intro hQ
    have : NeZero (2 : K) := ⟨by norm_num⟩
    rcases (exists_qesSecondOrderOp_eq_iff n P₄ P₃ P₂).mpr hQ with
      ⟨cₚₚ, cₚ₀, cₚₘ, c₀ₘ, cₘₘ, cₚ, c₀, cₘ, c, h⟩
    intro p hp; rw [h]
    exact qesSecondOrderOp_mem_degreeLT n cₚₚ cₚ₀ cₚₘ c₀ₘ cₘₘ cₚ c₀ cₘ c hp

end Algebraizability

/-! ### 4. Higher-order identity (Zhang 2016) and witnesses over `ℚ` -/

section HigherOrderAndWitnesses

/-- Zhang's higher-order operator identity `M_X ∂_X^(k + 1) = J₀ ∂_X^k + (n / 2) • ∂_X^k`. -/
theorem mulXOp_mul_derivOp_pow_succ {K : Type*} [Field K] (n k : ℕ) :
    mulXOp K * derivOp K ^ (k + 1) =
      cartanOp K n * derivOp K ^ k + ((n : K) / 2) • derivOp K ^ k := by
  rw [cartanOp_def, sub_mul, smul_mul_assoc, one_mul, mul_assoc, ← pow_succ', sub_add_cancel]

/-- Cubic specialization `M_X ∂_X³ = J₀ J₋² + (n / 2) • ∂_X²` used in fourth-order QES models. -/
theorem mulXOp_mul_derivOp_cube {K : Type*} [Field K] (n : ℕ) :
    mulXOp K * derivOp K ^ 3 =
      cartanOp K n * lowerOp K ^ 2 + ((n : K) / 2) • derivOp K ^ 2 := by
  simpa [lowerOp_def] using mulXOp_mul_derivOp_pow_succ (K := K) n 2

/-- Positive base-case witness at `n = 1` over `ℚ`: `(X⁴, X², -X)` is QES-algebraizable and equals
`raiseOp ℚ 1 ^ 2 + raiseOp ℚ 1`. -/
theorem isQesAlgebraizable_one_witness :
    IsQesAlgebraizable ℚ 1 (Polynomial.X ^ 4) (Polynomial.X ^ 2) (-Polynomial.X) ∧
      secondOrderDiffOp (Polynomial.X ^ 4 : ℚ[X]) (Polynomial.X ^ 2) (-Polynomial.X) =
        qesSecondOrderOp ℚ 1 1 0 0 0 0 1 0 0 0 := by
  refine ⟨⟨X_pow_mem_degreeLT (by omega), X_pow_mem_degreeLT (by omega), ?_,
      by simp [Polynomial.coeff_X_pow], by simp [Polynomial.coeff_X_pow, Polynomial.coeff_X],
      by simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]⟩, ?_⟩
  · exact Polynomial.mem_degreeLT.mpr <|
      (Polynomial.degree_neg _).le.trans_lt (Polynomial.degree_X_le.trans_lt (by norm_num))
  · rw [qesSecondOrderOp_eq_secondOrderDiffOp]; congr 1 <;> simp

/-- Negative sharpness witness at `n = 1` over `ℚ`: `(X⁴, X², 0)` fails `IsQesAlgebraizable ℚ 1`
and fails to preserve `degreeLT ℚ 2` on `X`. -/
theorem not_isQesAlgebraizable_one_witness :
    ¬ IsQesAlgebraizable ℚ 1 (Polynomial.X ^ 4) (Polynomial.X ^ 2) 0 ∧
      (Polynomial.X : ℚ[X]) ∈ Polynomial.degreeLT ℚ 2 ∧
      secondOrderDiffOp (Polynomial.X ^ 4 : ℚ[X]) (Polynomial.X ^ 2) 0 Polynomial.X ∉
        Polynomial.degreeLT ℚ 2 := by
  refine ⟨fun h ↦ by simp at h, Polynomial.mem_degreeLT.mpr (by simp), fun hmem ↦ ?_⟩
  have hlt := Polynomial.mem_degreeLT.mp hmem
  rw [show secondOrderDiffOp (Polynomial.X ^ 4 : ℚ[X]) (Polynomial.X ^ 2) 0 Polynomial.X =
    Polynomial.X ^ 2 by simp [Function.iterate_succ_apply'], Polynomial.degree_X_pow] at hlt
  norm_num at hlt

/-- Sharpness witness at `n = 0` over `ℚ`: `secondOrderDiffOp (X ^ 4) 0 0` preserves
`Polynomial.degreeLT ℚ 1`, yet `IsQesAlgebraizable ℚ 0 (X ^ 4) 0 0` fails. -/
theorem mapsTo_degreeLT_zero_sharpness :
    (∀ p ∈ Polynomial.degreeLT ℚ 1,
        secondOrderDiffOp (Polynomial.X ^ 4 : ℚ[X]) 0 0 p ∈ Polynomial.degreeLT ℚ 1) ∧
      ¬ IsQesAlgebraizable ℚ 0 (Polynomial.X ^ 4) 0 0 := by
  refine ⟨fun p hp ↦ ?_, fun h ↦ by simp at h⟩
  have hdeg : p.degree ≤ 0 :=
    Polynomial.mem_degreeLE.mp (Polynomial.degreeLT_succ_eq_degreeLE (R := ℚ) (n := 0) ▸ hp)
  rw [Polynomial.eq_C_of_degree_le_zero hdeg]
  simp [Function.iterate_succ_apply']

end HigherOrderAndWitnesses

end LieAlgebra.QES
