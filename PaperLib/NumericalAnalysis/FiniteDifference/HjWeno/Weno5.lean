module

public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weights
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fifth-Order Hamilton–Jacobi WENO5 Derivative Reconstruction

Fifth-order HJ-WENO5 derivative reconstruction on `ℝ`, `Fin 5 → ℝ`, and `EuclideanSpace ℝ (Fin d)`
via `wenoWeights`, `wenoRecon`, `fdStencilOp`, and `balsaraShuBeta`:
1. **Substencils, weights, indicators**: `hjWeno5LinearWeights`, `hjWeno5Substencil`,
   `hjWeno5Linear`, `hjWeno5Beta`, `hjWeno5Weights`, `hjWeno5Left`, `hjWeno5Right`.
2. **Smoothness indicators**: `hjWeno5Beta_nonneg`, Balsara–Shu $L^2(-1, 0)$ equivalence on
   `hjWeno5BasisPoly` (`hjWeno5Beta_eq_balsaraShu`), vanishing (`hjWeno5Beta_eq_zero_iff`), weight
   recovery (`hjWeno5Weights_eq_linear_of_const`), constant reproduction, and shift equivariance.
3. **1D & multi-D derivative operators**: `hjWeno5DerivLeft`, `hjWeno5DerivRight`,
   `hjWeno5LinearDerivLeft`, `hjWeno5LinearDerivRight`, `hjWeno5PartialLeft`,
   `hjWeno5PartialRight`; `fdStencilOp` bridges, `HasDerivOrder 3` and `HasDerivOrder 5`, cubic
   exactness for nonlinear WENO5, degree-5 exactness and $\mathcal{O}(h^5)$ consistency for linear
   WENO5, and multi-D cubic exactness along coordinate axes.
4. **Discontinuity witness**: near `(0, 0, 0, 1, 1)` (`ε = 1 / 100`), `hjWeno5Weights` assigns
   `> 99 / 100` to stencil `0` and `hjWeno5Left ≠ hjWeno5Linear`.

## Main declarations

* `NumericalAnalysis.hjWeno5LinearWeights`, `hjWeno5LinearWeights_pos`,
  `sum_hjWeno5LinearWeights_eq_one`, `hjWeno5Substencil`, `hjWeno5Linear`, `hjWeno5Linear_eq`,
  `hjWeno5Beta`, `hjWeno5Weights`, `hjWeno5Left`, `hjWeno5Right`, `hjWeno5Beta_nonneg`,
  `hjWeno5BasisPoly`, `hjWeno5Beta_eq_balsaraShu`, `hjWeno5Beta_eq_zero_iff`,
  `hjWeno5Weights_eq_linear_of_const`, `hjWeno5Left_const`, `hjWeno5Right_const`,
  `hjWeno5Left_add_const`, `hjWeno5DerivLeft`, `hjWeno5DerivRight`, `hjWeno5LinearDerivLeft`,
  `hjWeno5LinearDerivRight`, `hjWeno5PartialLeft`, `hjWeno5PartialRight`,
  `hjWeno5Substencil_hasDerivOrder`, `hjWeno5LinearLeft_hasDerivOrder`,
  `hjWeno5LinearRight_hasDerivOrder`, `hjWeno5DerivLeft_polynomial_exact`,
  `hjWeno5DerivRight_polynomial_exact`, `hjWeno5LinearDerivLeft_polynomial_exact`,
  `hjWeno5LinearDerivRight_polynomial_exact`, `hjWeno5LinearDerivLeft_sub_deriv_isBigO`,
  `hjWeno5LinearDerivRight_sub_deriv_isBigO`, `hjWeno5PartialLeft_cubic`,
  `hjWeno5PartialRight_cubic`, `hjWeno5Weights_step_gt`, `hjWeno5Left_step_ne_linear`.

## References

* Yuan Liu, Jianliang Qian, *High-order WENO-based semi-implicit Newton-type fast sweeping
  methods for static Hamilton-Jacobi equations*, arXiv:2608.01304 (2026) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open Filter Set
open scoped Asymptotics Topology

namespace NumericalAnalysis

/-! ### 1. Substencils, Optimal Weights, Smoothness Indicators, and Reconstruction -/
section Definitions

/-- Optimal linear fifth-order WENO5 weights `(1/10, 3/5, 3/10)`. -/
noncomputable def hjWeno5LinearWeights : Fin 3 → ℝ := fun | 0 => 1 / 10 | 1 => 3 / 5 | 2 => 3 / 10

theorem hjWeno5LinearWeights_def :
    hjWeno5LinearWeights = fun | 0 => 1 / 10 | 1 => 3 / 5 | 2 => 3 / 10 := rfl

@[simp, grind =] theorem hjWeno5LinearWeights_zero : hjWeno5LinearWeights 0 = 1 / 10 := rfl

@[simp, grind =] theorem hjWeno5LinearWeights_one : hjWeno5LinearWeights 1 = 3 / 5 := rfl

@[simp, grind =] theorem hjWeno5LinearWeights_two : hjWeno5LinearWeights 2 = 3 / 10 := rfl

/-- Strict positivity of every optimal linear WENO5 weight. -/
theorem hjWeno5LinearWeights_pos (k : Fin 3) : 0 < hjWeno5LinearWeights k := by
  fin_cases k <;> norm_num

/-- Optimal linear WENO5 weights form a partition of unity. -/
theorem sum_hjWeno5LinearWeights_eq_one : ∑ k : Fin 3, hjWeno5LinearWeights k = 1 := by
  rw [Fin.sum_univ_three]; norm_num

/-- Three third-order ENO substencil approximations from `(D_{-3}, D_{-2}, D_{-1}, D_0, D_1)`. -/
noncomputable def hjWeno5Substencil (D : Fin 5 → ℝ) : Fin 3 → ℝ := fun
  | 0 => (1 / 3) * D 0 - (7 / 6) * D 1 + (11 / 6) * D 2
  | 1 => -(1 / 6) * D 1 + (5 / 6) * D 2 + (1 / 3) * D 3
  | 2 => (1 / 3) * D 2 + (5 / 6) * D 3 - (1 / 6) * D 4

theorem hjWeno5Substencil_def (D : Fin 5 → ℝ) :
    hjWeno5Substencil D = fun
      | 0 => (1 / 3) * D 0 - (7 / 6) * D 1 + (11 / 6) * D 2
      | 1 => -(1 / 6) * D 1 + (5 / 6) * D 2 + (1 / 3) * D 3
      | 2 => (1 / 3) * D 2 + (5 / 6) * D 3 - (1 / 6) * D 4 := rfl

@[simp, grind =] theorem hjWeno5Substencil_zero (D : Fin 5 → ℝ) :
    hjWeno5Substencil D 0 = (1 / 3) * D 0 - (7 / 6) * D 1 + (11 / 6) * D 2 := rfl

@[simp, grind =] theorem hjWeno5Substencil_one (D : Fin 5 → ℝ) :
    hjWeno5Substencil D 1 = -(1 / 6) * D 1 + (5 / 6) * D 2 + (1 / 3) * D 3 := rfl

@[simp, grind =] theorem hjWeno5Substencil_two (D : Fin 5 → ℝ) :
    hjWeno5Substencil D 2 = (1 / 3) * D 2 + (5 / 6) * D 3 - (1 / 6) * D 4 := rfl

@[simp] theorem hjWeno5Substencil_const (c : ℝ) (k : Fin 3) :
    hjWeno5Substencil (fun _ ↦ c) k = c := by fin_cases k <;> simp <;> ring

/-- Shift equivariance of `hjWeno5Substencil` under constant shifts. -/
theorem hjWeno5Substencil_add_const (D : Fin 5 → ℝ) (c : ℝ) (k : Fin 3) :
    hjWeno5Substencil (fun j ↦ D j + c) k = hjWeno5Substencil D k + c := by
  fin_cases k <;> simp <;> ring

/-- Ideal fifth-order linear WENO5 combination `∑ k, d_k * hjWeno5Substencil D k`. -/
noncomputable def hjWeno5Linear (D : Fin 5 → ℝ) : ℝ :=
  ∑ k : Fin 3, hjWeno5LinearWeights k * hjWeno5Substencil D k

theorem hjWeno5Linear_def (D : Fin 5 → ℝ) :
    hjWeno5Linear D = ∑ k : Fin 3, hjWeno5LinearWeights k * hjWeno5Substencil D k := rfl

/-- Closed-form fifth-order linear WENO5 formula on divided differences `D`. -/
theorem hjWeno5Linear_eq (D : Fin 5 → ℝ) :
    hjWeno5Linear D =
      (1 / 30) * D 0 - (13 / 60) * D 1 + (47 / 60) * D 2 + (9 / 20) * D 3 - (1 / 20) * D 4 := by
  rw [hjWeno5Linear_def, Fin.sum_univ_three]
  simp only [hjWeno5LinearWeights_zero, hjWeno5LinearWeights_one, hjWeno5LinearWeights_two,
    hjWeno5Substencil_zero, hjWeno5Substencil_one, hjWeno5Substencil_two]; ring

@[simp] theorem hjWeno5Linear_const (c : ℝ) : hjWeno5Linear (fun _ ↦ c) = c := by
  rw [hjWeno5Linear_eq]; ring

/-- Shift equivariance of `hjWeno5Linear` under constant shifts. -/
theorem hjWeno5Linear_add_const (D : Fin 5 → ℝ) (c : ℝ) :
    hjWeno5Linear (fun j ↦ D j + c) = hjWeno5Linear D + c := by simp only [hjWeno5Linear_eq]; ring

/-- Jiang–Shu fifth-order WENO5 smoothness indicators `(β₀, β₁, β₂)` from `D`. -/
noncomputable def hjWeno5Beta (D : Fin 5 → ℝ) : Fin 3 → ℝ := fun
  | 0 => (13 / 12) * (D 0 - 2 * D 1 + D 2) ^ 2 + (1 / 4) * (D 0 - 4 * D 1 + 3 * D 2) ^ 2
  | 1 => (13 / 12) * (D 1 - 2 * D 2 + D 3) ^ 2 + (1 / 4) * (D 3 - D 1) ^ 2
  | 2 => (13 / 12) * (D 2 - 2 * D 3 + D 4) ^ 2 + (1 / 4) * (3 * D 2 - 4 * D 3 + D 4) ^ 2

theorem hjWeno5Beta_def (D : Fin 5 → ℝ) :
    hjWeno5Beta D = fun
      | 0 => (13 / 12) * (D 0 - 2 * D 1 + D 2) ^ 2 + (1 / 4) * (D 0 - 4 * D 1 + 3 * D 2) ^ 2
      | 1 => (13 / 12) * (D 1 - 2 * D 2 + D 3) ^ 2 + (1 / 4) * (D 3 - D 1) ^ 2
      | 2 => (13 / 12) * (D 2 - 2 * D 3 + D 4) ^ 2 + (1 / 4) * (3 * D 2 - 4 * D 3 + D 4) ^ 2 := rfl

@[simp, grind =] theorem hjWeno5Beta_zero (D : Fin 5 → ℝ) :
    hjWeno5Beta D 0 =
      (13 / 12) * (D 0 - 2 * D 1 + D 2) ^ 2 + (1 / 4) * (D 0 - 4 * D 1 + 3 * D 2) ^ 2 := rfl

@[simp, grind =] theorem hjWeno5Beta_one (D : Fin 5 → ℝ) :
    hjWeno5Beta D 1 = (13 / 12) * (D 1 - 2 * D 2 + D 3) ^ 2 + (1 / 4) * (D 3 - D 1) ^ 2 := rfl

@[simp, grind =] theorem hjWeno5Beta_two (D : Fin 5 → ℝ) :
    hjWeno5Beta D 2 =
      (13 / 12) * (D 2 - 2 * D 3 + D 4) ^ 2 + (1 / 4) * (3 * D 2 - 4 * D 3 + D 4) ^ 2 := rfl

@[simp] theorem hjWeno5Beta_const (c : ℝ) (k : Fin 3) :
    hjWeno5Beta (fun _ ↦ c) k = 0 := by fin_cases k <;> simp <;> ring

@[simp] theorem hjWeno5Beta_add_const (D : Fin 5 → ℝ) (c : ℝ) (k : Fin 3) :
    hjWeno5Beta (fun j ↦ D j + c) k = hjWeno5Beta D k := by fin_cases k <;> simp <;> ring

/-- Normalized nonlinear WENO5 stencil weights `ω_k`. -/
noncomputable def hjWeno5Weights (ε : ℝ) (D : Fin 5 → ℝ) : Fin 3 → ℝ :=
  wenoWeights ε hjWeno5LinearWeights (hjWeno5Beta D)

theorem hjWeno5Weights_def (ε : ℝ) (D : Fin 5 → ℝ) :
    hjWeno5Weights ε D = wenoWeights ε hjWeno5LinearWeights (hjWeno5Beta D) := rfl

theorem hjWeno5Weights_apply (ε : ℝ) (D : Fin 5 → ℝ) (k : Fin 3) :
    hjWeno5Weights ε D k = wenoWeights ε hjWeno5LinearWeights (hjWeno5Beta D) k := rfl

/-- Left-biased (`∂⁻`) fifth-order HJ-WENO5 reconstruction from `(D_{-3}, ..., D_1)`. -/
noncomputable def hjWeno5Left (ε : ℝ) (D : Fin 5 → ℝ) : ℝ :=
  wenoRecon ε hjWeno5LinearWeights (hjWeno5Beta D) (hjWeno5Substencil D)

theorem hjWeno5Left_def (ε : ℝ) (D : Fin 5 → ℝ) :
    hjWeno5Left ε D =
      wenoRecon ε hjWeno5LinearWeights (hjWeno5Beta D) (hjWeno5Substencil D) := rfl

/-- Right-biased (`∂⁺`) fifth-order HJ-WENO5 reconstruction by mirror symmetry. -/
noncomputable def hjWeno5Right (ε : ℝ) (D : Fin 5 → ℝ) : ℝ :=
  hjWeno5Left ε (fun j ↦ D ⟨4 - j.val, by omega⟩)

theorem hjWeno5Right_def (ε : ℝ) (D : Fin 5 → ℝ) :
    hjWeno5Right ε D = hjWeno5Left ε (fun j ↦ D ⟨4 - j.val, by omega⟩) := rfl

end Definitions

/-! ### 2. Smoothness Indicators, Balsara–Shu Equivalence, and Weight Recovery -/
section SmoothnessIndicators
open Polynomial (C X)

/-- Unconditional nonnegativity of the WENO5 smoothness indicators. -/
theorem hjWeno5Beta_nonneg (D : Fin 5 → ℝ) (k : Fin 3) : 0 ≤ hjWeno5Beta D k := by
  fin_cases k <;> simp only [hjWeno5Beta_def] <;> positivity

/-- Strict positivity of every normalized WENO5 weight for `0 < ε`. -/
theorem hjWeno5Weights_pos {ε : ℝ} (hε : 0 < ε) (D : Fin 5 → ℝ) (k : Fin 3) :
    0 < hjWeno5Weights ε D k :=
  wenoWeights_pos hε hjWeno5LinearWeights_pos (hjWeno5Beta_nonneg D) k

/-- Nonnegativity of every normalized WENO5 weight for `0 < ε`. -/
theorem hjWeno5Weights_nonneg {ε : ℝ} (hε : 0 < ε) (D : Fin 5 → ℝ) (k : Fin 3) :
    0 ≤ hjWeno5Weights ε D k := (hjWeno5Weights_pos hε D k).le

/-- Partition of unity for normalized WENO5 weights when `0 < ε`. -/
theorem sum_hjWeno5Weights_eq_one {ε : ℝ} (hε : 0 < ε) (D : Fin 5 → ℝ) :
    ∑ k : Fin 3, hjWeno5Weights ε D k = 1 :=
  sum_wenoWeights_eq_one (by omega) hε hjWeno5LinearWeights_pos (hjWeno5Beta_nonneg D)

/-- Open unit interval membership `hjWeno5Weights ε D k ∈ Set.Ioo 0 1` for `0 < ε`. -/
theorem hjWeno5Weights_mem_Ioo {ε : ℝ} (hε : 0 < ε) (D : Fin 5 → ℝ) (k : Fin 3) :
    hjWeno5Weights ε D k ∈ Set.Ioo 0 1 :=
  wenoWeights_mem_Ioo (by omega) hε hjWeno5LinearWeights_pos (hjWeno5Beta_nonneg D) k

/-- Quadratic Lagrange basis polynomials `q_k u` on `[-1, 0]` for WENO5 substencils `k = 0..2`. -/
noncomputable def hjWeno5BasisPoly : Fin 3 → Fin 3 → Polynomial ℝ
  | 0, 0 => C (1 / 3) + X + C (1 / 2) * X ^ 2 | 0, 1 => C (-7 / 6) - C 3 * X - X ^ 2
  | 0, 2 => C (11 / 6) + C 2 * X + C (1 / 2) * X ^ 2
  | 1, 0 => C (-1 / 6) + C (1 / 2) * X ^ 2 | 1, 1 => C (5 / 6) - X - X ^ 2
  | 1, 2 => C (1 / 3) + X + C (1 / 2) * X ^ 2
  | 2, 0 => C (1 / 3) - X + C (1 / 2) * X ^ 2 | 2, 1 => C (5 / 6) + X - X ^ 2
  | 2, 2 => C (-1 / 6) + C (1 / 2) * X ^ 2

theorem hjWeno5BasisPoly_def (k u : Fin 3) :
    hjWeno5BasisPoly k u = match k, u with
      | 0, 0 => C (1 / 3) + X + C (1 / 2) * X ^ 2 | 0, 1 => C (-7 / 6) - C 3 * X - X ^ 2
      | 0, 2 => C (11 / 6) + C 2 * X + C (1 / 2) * X ^ 2
      | 1, 0 => C (-1 / 6) + C (1 / 2) * X ^ 2 | 1, 1 => C (5 / 6) - X - X ^ 2
      | 1, 2 => C (1 / 3) + X + C (1 / 2) * X ^ 2
      | 2, 0 => C (1 / 3) - X + C (1 / 2) * X ^ 2 | 2, 1 => C (5 / 6) + X - X ^ 2
      | 2, 2 => C (-1 / 6) + C (1 / 2) * X ^ 2 := rfl

private noncomputable def basisCoeffs : Fin 3 → Fin 3 → ℝ × ℝ × ℝ
  | 0, 0 => (1 / 3, 1, 1 / 2) | 0, 1 => (-7 / 6, -3, -1) | 0, 2 => (11 / 6, 2, 1 / 2)
  | 1, 0 => (-1 / 6, 0, 1 / 2) | 1, 1 => (5 / 6, -1, -1) | 1, 2 => (1 / 3, 1, 1 / 2)
  | 2, 0 => (1 / 3, -1, 1 / 2) | 2, 1 => (5 / 6, 1, -1) | 2, 2 => (-1 / 6, 0, 1 / 2)

private lemma hjWeno5BasisPoly_eq_coeffs (k : Fin 3) :
    hjWeno5BasisPoly k = fun u ↦ C (basisCoeffs k u).1 + C (basisCoeffs k u).2.1 * X +
      C (basisCoeffs k u).2.2 * X ^ 2 := by
  ext1 u; fin_cases k <;> fin_cases u <;> simp [hjWeno5BasisPoly_def, basisCoeffs, sub_eq_add_neg]

/-- Each WENO5 substencil equals the evaluation at `0` of its basis combination. -/
theorem hjWeno5Substencil_eq_eval_zero (D : Fin 5 → ℝ) (k : Fin 3) :
    hjWeno5Substencil D k =
      (∑ u : Fin 3, D ⟨k.val + u.val, by omega⟩ • hjWeno5BasisPoly k u).eval 0 := by
  rw [Fin.sum_univ_three, Polynomial.eval_add, Polynomial.eval_add]
  simp only [Polynomial.eval_smul, smul_eq_mul]
  fin_cases k <;> simp [hjWeno5BasisPoly_def] <;> ring

private lemma integral_linear_mul_linear (a₀ a₁ b₀ b₁ : ℝ) :
    ∫ x in (-1 : ℝ)..0, (C a₀ + C a₁ * X).eval x * (C b₀ + C b₁ * X).eval x =
      a₀ * b₀ - (a₀ * b₁ + a₁ * b₀) / 2 + a₁ * b₁ / 3 := by
  set p := C a₀ + C a₁ * X; set q := C b₀ + C b₁ * X
  have hd : ∀ u v : ℝ, (C u + C v * X).natDegree ≤ 1 := fun _ _ ↦ (Polynomial.natDegree_add_le
    _ _).trans (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hpq : (p * q).natDegree + 1 ≤ 3 :=
    Nat.succ_le_succ (Polynomial.natDegree_mul_le.trans (add_le_add (hd _ _) (hd _ _)))
  rw [integral_polynomial_eval_mul_eval, show ∑ k ∈ Finset.range ((p * q).natDegree + 1),
      (p * q).coeff k * (-1 : ℝ) ^ k / (k + 1 : ℝ) = ∑ k ∈ Finset.range 3,
      (p * q).coeff k * (-1 : ℝ) ^ k / (k + 1 : ℝ) from
    Finset.sum_subset (Finset.range_mono hpq) fun k _ hkn ↦ by
      have hk : (p * q).natDegree < k := by rw [Finset.mem_range] at hkn; omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk]]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, show p * q =
      C (a₀ * b₀) + C (a₀ * b₁ + a₁ * b₀) * X + C (a₁ * b₁) * X ^ 2 by
    simp only [p, q, map_mul, map_add]; ring]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]; norm_num; ring

private lemma balsaraShuBeta_quadratic (a₀ a₁ a₂ D : Fin 3 → ℝ) :
    let q : Fin 3 → Polynomial ℝ := fun u ↦ C (a₀ u) + C (a₁ u) * X + C (a₂ u) * X ^ 2
    let A₁ := ∑ u : Fin 3, D u * a₁ u; let A₂ := ∑ u : Fin 3, D u * a₂ u
    balsaraShuBeta q D = (A₁ - A₂) ^ 2 + (13 / 3) * A₂ ^ 2 := by
  intro q A₁ A₂
  rw [balsaraShuBeta_eq_sum_gram, show Finset.Ico 1 3 = {1, 2} by decide]
  have hd1 : ∀ u, Polynomial.derivative^[1] (q u) = C (a₁ u) + C (2 * a₂ u) * X := fun u ↦ by
    simp only [q, Function.iterate_one, Polynomial.derivative_add, Polynomial.derivative_C,
      zero_add, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one,
      Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.C_mul, Polynomial.C_ofNat]; ring
  have hd2 : ∀ u, Polynomial.derivative^[2] (q u) = C (2 * a₂ u) + C 0 * X := fun u ↦ by
    rw [Function.iterate_succ_apply', hd1]; simp [Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X]
  have hgram : ∀ u v, (∑ l ∈ ({1, 2} : Finset ℕ), ∫ x in (-1 : ℝ)..0,
      (Polynomial.derivative^[l] (q u)).eval x * (Polynomial.derivative^[l] (q v)).eval x) =
      a₁ u * a₁ v - (a₁ u * a₂ v + a₂ u * a₁ v) + (16 / 3) * (a₂ u * a₂ v) := fun u v ↦ by
    rw [Finset.sum_pair (by decide), hd1 u, hd1 v, hd2 u, hd2 v,
      integral_linear_mul_linear, integral_linear_mul_linear]; ring
  simp_rw [hgram, Fin.sum_univ_three]
  dsimp only [A₁, A₂]; rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring

/-- Exact equivalence between `hjWeno5Beta D k` and `balsaraShuBeta` on `hjWeno5BasisPoly k`. -/
theorem hjWeno5Beta_eq_balsaraShu (D : Fin 5 → ℝ) (k : Fin 3) :
    hjWeno5Beta D k =
      balsaraShuBeta (hjWeno5BasisPoly k) (fun u ↦ D ⟨k.val + u.val, by omega⟩) := by
  rw [hjWeno5BasisPoly_eq_coeffs k, balsaraShuBeta_quadratic]
  simp only [Fin.sum_univ_three]; fin_cases k <;> simp [basisCoeffs] <;> ring

private lemma sos_eq_zero_iff (a b : ℝ) :
    (13 / 12 : ℝ) * a ^ 2 + (1 / 4 : ℝ) * b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; norm_num

/-- Exact vanishing characterization of `hjWeno5Beta D k`: `hjWeno5Beta D k = 0` iff the three
divided differences in substencil `k` are equal. -/
theorem hjWeno5Beta_eq_zero_iff (D : Fin 5 → ℝ) (k : Fin 3) :
    hjWeno5Beta D k = 0 ↔ D ⟨k.val, by omega⟩ = D ⟨k.val + 1, by omega⟩ ∧
        D ⟨k.val + 1, by omega⟩ = D ⟨k.val + 2, by omega⟩ := by
  fin_cases k <;> simp only [hjWeno5Beta_def, sos_eq_zero_iff]
  · change _ ↔ D 0 = D 1 ∧ D 1 = D 2; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  · change _ ↔ D 1 = D 2 ∧ D 2 = D 3; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  · change _ ↔ D 2 = D 3 ∧ D 3 = D 4; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem hjWeno5Beta_zero_eq_zero_iff (D : Fin 5 → ℝ) :
    hjWeno5Beta D 0 = 0 ↔ D 0 = D 1 ∧ D 1 = D 2 := hjWeno5Beta_eq_zero_iff D 0

theorem hjWeno5Beta_one_eq_zero_iff (D : Fin 5 → ℝ) :
    hjWeno5Beta D 1 = 0 ↔ D 1 = D 2 ∧ D 2 = D 3 := hjWeno5Beta_eq_zero_iff D 1

theorem hjWeno5Beta_two_eq_zero_iff (D : Fin 5 → ℝ) :
    hjWeno5Beta D 2 = 0 ↔ D 2 = D 3 ∧ D 3 = D 4 := hjWeno5Beta_eq_zero_iff D 2

/-- On constant `D`, weights recover `hjWeno5LinearWeights` (`0 < ε`). -/
@[simp] theorem hjWeno5Weights_eq_linear_of_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) (k : Fin 3) :
    hjWeno5Weights ε (fun _ ↦ c) k = hjWeno5LinearWeights k := by
  rw [hjWeno5Weights_apply]
  exact wenoWeights_eq_of_beta_zero hε sum_hjWeno5LinearWeights_eq_one (hjWeno5Beta_const c) k

/-- Shift invariance of normalized WENO5 weights under adding a constant to `D`. -/
@[simp] theorem hjWeno5Weights_add_const (ε : ℝ) (D : Fin 5 → ℝ) (c : ℝ) (k : Fin 3) :
    hjWeno5Weights ε (fun j ↦ D j + c) k = hjWeno5Weights ε D k := by
  have hβ : hjWeno5Beta (fun j ↦ D j + c) = hjWeno5Beta D := funext (hjWeno5Beta_add_const D c)
  rw [hjWeno5Weights_apply, hjWeno5Weights_apply, hβ]

/-- Constant reproduction for `hjWeno5Left` when `0 < ε`. -/
@[simp] theorem hjWeno5Left_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    hjWeno5Left ε (fun _ ↦ c) = c := by
  rw [hjWeno5Left_def, show hjWeno5Substencil (fun _ ↦ c) = fun _ ↦ c from
    funext (hjWeno5Substencil_const c)]
  exact wenoRecon_const (by omega) hε hjWeno5LinearWeights_pos (hjWeno5Beta_nonneg _) c

/-- Constant reproduction for `hjWeno5Right` when `0 < ε`. -/
@[simp] theorem hjWeno5Right_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    hjWeno5Right ε (fun _ ↦ c) = c := hjWeno5Left_const hε c

/-- Shift equivariance of `hjWeno5Left` under adding a constant `c` when `0 < ε`. -/
theorem hjWeno5Left_add_const {ε : ℝ} (hε : 0 < ε) (D : Fin 5 → ℝ) (c : ℝ) :
    hjWeno5Left ε (fun j ↦ D j + c) = hjWeno5Left ε D + c := by
  rw [hjWeno5Left_def, hjWeno5Left_def,
    show hjWeno5Beta (fun j ↦ D j + c) = hjWeno5Beta D from funext (hjWeno5Beta_add_const D c),
    show hjWeno5Substencil (fun j ↦ D j + c) = fun k ↦ hjWeno5Substencil D k + c from
      funext (hjWeno5Substencil_add_const D c)]
  exact wenoRecon_add_const (by omega) hε hjWeno5LinearWeights_pos
    (hjWeno5Beta_nonneg D) (hjWeno5Substencil D) c

/-- Shift equivariance of `hjWeno5Right` under adding a constant `c` when `0 < ε`. -/
theorem hjWeno5Right_add_const {ε : ℝ} (hε : 0 < ε) (D : Fin 5 → ℝ) (c : ℝ) :
    hjWeno5Right ε (fun j ↦ D j + c) = hjWeno5Right ε D + c :=
  hjWeno5Left_add_const hε (fun j ↦ D ⟨4 - j.val, by omega⟩) c
end SmoothnessIndicators

/-! ### 3. 1D and Multi-D Derivative Operators and Accuracy -/
section DerivativeOperators

/-- Left-biased divided differences `(D_{-3}, D_{-2}, D_{-1}, D_0, D_1)` of `u` at `(x, h)`. -/
noncomputable def hjWeno5DivDiffLeft (h : ℝ) (u : ℝ → ℝ) (x : ℝ) (j : Fin 5) : ℝ :=
  (u (x + ((j : ℝ) - 2) * h) - u (x + ((j : ℝ) - 3) * h)) / h

/-- Right-biased divided differences `(D_{-2}, D_{-1}, D_0, D_1, D_2)` of `u` at `(x, h)`. -/
noncomputable def hjWeno5DivDiffRight (h : ℝ) (u : ℝ → ℝ) (x : ℝ) (j : Fin 5) : ℝ :=
  (u (x + ((j : ℝ) - 1) * h) - u (x + ((j : ℝ) - 2) * h)) / h

theorem hjWeno5DivDiffLeft_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) (j : Fin 5) :
    hjWeno5DivDiffLeft h u x j = (u (x + ((j : ℝ) - 2) * h) - u (x + ((j : ℝ) - 3) * h)) / h :=
  rfl

theorem hjWeno5DivDiffRight_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) (j : Fin 5) :
    hjWeno5DivDiffRight h u x j = (u (x + ((j : ℝ) - 1) * h) - u (x + ((j : ℝ) - 2) * h)) / h :=
  rfl

private lemma hjWeno5DivDiffLeft_eval (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno5DivDiffLeft h u x 0 = (u (x + (-2) * h) - u (x + (-3) * h)) / h ∧
      hjWeno5DivDiffLeft h u x 1 = (u (x + (-1) * h) - u (x + (-2) * h)) / h ∧
      hjWeno5DivDiffLeft h u x 2 = (u x - u (x + (-1) * h)) / h ∧
      hjWeno5DivDiffLeft h u x 3 = (u (x + h) - u x) / h ∧
      hjWeno5DivDiffLeft h u x 4 = (u (x + 2 * h) - u (x + h)) / h := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hjWeno5DivDiffLeft_def]; congr 2 <;> norm_num)

private lemma hjWeno5DivDiffRight_mirror (h : ℝ) (u : ℝ → ℝ) (x : ℝ) (j : Fin 5) :
    hjWeno5DivDiffRight h u x ⟨4 - j.val, by omega⟩ = hjWeno5DivDiffLeft (-h) u x j := by
  rw [hjWeno5DivDiffRight_def, hjWeno5DivDiffLeft_def,
    show ((⟨4 - j.val, by omega⟩ : Fin 5) : ℝ) = 4 - (j : ℝ) by
      simp [Nat.cast_sub (by omega : j.val ≤ 4)],
    show (4 - (j : ℝ) - 1) * h = ((j : ℝ) - 3) * (-h) by ring,
    show (4 - (j : ℝ) - 2) * h = ((j : ℝ) - 2) * (-h) by ring, div_neg, ← neg_div, neg_sub]

/-- 1D left-biased (`∂⁻`) HJ-WENO5 derivative operator at spacing `h`. -/
noncomputable def hjWeno5DerivLeft (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno5Left ε (hjWeno5DivDiffLeft h u x)

/-- 1D right-biased (`∂⁺`) HJ-WENO5 derivative operator at spacing `h`. -/
noncomputable def hjWeno5DerivRight (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno5Right ε (hjWeno5DivDiffRight h u x)

/-- 1D ideal linear left-biased HJ-WENO5 derivative operator at spacing `h`. -/
noncomputable def hjWeno5LinearDerivLeft (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno5Linear (hjWeno5DivDiffLeft h u x)

/-- 1D ideal linear right-biased HJ-WENO5 derivative operator at spacing `h`. -/
noncomputable def hjWeno5LinearDerivRight (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno5Linear (fun j ↦ hjWeno5DivDiffRight h u x ⟨4 - j.val, by omega⟩)

theorem hjWeno5DerivLeft_def (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno5DerivLeft ε h u x = hjWeno5Left ε (hjWeno5DivDiffLeft h u x) := rfl

theorem hjWeno5DerivRight_def (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno5DerivRight ε h u x = hjWeno5Right ε (hjWeno5DivDiffRight h u x) := rfl

theorem hjWeno5LinearDerivLeft_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno5LinearDerivLeft h u x = hjWeno5Linear (hjWeno5DivDiffLeft h u x) := rfl

theorem hjWeno5LinearDerivRight_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno5LinearDerivRight h u x =
      hjWeno5Linear (fun j ↦ hjWeno5DivDiffRight h u x ⟨4 - j.val, by omega⟩) := rfl

/-- Mirror symmetry connecting `hjWeno5DerivRight` at `h` to `hjWeno5DerivLeft` at `-h`. -/
theorem hjWeno5DerivRight_eq_left_neg (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno5DerivRight ε h u x = hjWeno5DerivLeft ε (-h) u x := by
  rw [hjWeno5DerivRight_def, hjWeno5Right_def, hjWeno5DerivLeft_def]
  congr 1; ext j; exact hjWeno5DivDiffRight_mirror h u x j

/-- Mirror symmetry connecting `hjWeno5LinearDerivRight` at `h` to `hjWeno5LinearDerivLeft` at
`-h`. -/
theorem hjWeno5LinearDerivRight_eq_left_neg (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno5LinearDerivRight h u x = hjWeno5LinearDerivLeft (-h) u x := by
  rw [hjWeno5LinearDerivRight_def, hjWeno5LinearDerivLeft_def]
  congr 1; ext j; exact hjWeno5DivDiffRight_mirror h u x j

@[simp] theorem hjWeno5DerivLeft_const (ε h c x : ℝ) : hjWeno5DerivLeft ε h (fun _ ↦ c) x = 0 := by
  rw [hjWeno5DerivLeft_def, hjWeno5Left_def, wenoRecon_def, show hjWeno5DivDiffLeft h (fun _ ↦ c)
    x = fun _ ↦ 0 from funext fun _ ↦ by simp [hjWeno5DivDiffLeft_def]]; simp

@[simp] theorem hjWeno5DerivRight_const (ε h c x : ℝ) :
    hjWeno5DerivRight ε h (fun _ ↦ c) x = 0 := by
  rw [hjWeno5DerivRight_eq_left_neg]; exact hjWeno5DerivLeft_const ε (-h) c x

@[simp] theorem hjWeno5LinearDerivLeft_const (h c x : ℝ) :
    hjWeno5LinearDerivLeft h (fun _ ↦ c) x = 0 := by
  rw [hjWeno5LinearDerivLeft_def, show hjWeno5DivDiffLeft h (fun _ ↦ c) x = fun _ ↦ 0 from
    funext fun _ ↦ by simp [hjWeno5DivDiffLeft_def], hjWeno5Linear_const]

@[simp] theorem hjWeno5LinearDerivRight_const (h c x : ℝ) :
    hjWeno5LinearDerivRight h (fun _ ↦ c) x = 0 := by
  rw [hjWeno5LinearDerivRight_eq_left_neg]; exact hjWeno5LinearDerivLeft_const (-h) c x

/-- Nodal weights of the three 4-point WENO5 substencil derivative operators. -/
noncomputable def hjWeno5SubstencilWeights : Fin 3 → Fin 4 → ℝ
  | 0, 0 => -1 / 3 | 0, 1 => 3 / 2 | 0, 2 => -3 | 0, 3 => 11 / 6
  | 1, 0 => 1 / 6 | 1, 1 => -1 | 1, 2 => 1 / 2 | 1, 3 => 1 / 3
  | 2, 0 => -1 / 3 | 2, 1 => -1 / 2 | 2, 2 => 1 | 2, 3 => -1 / 6

/-- Dimensionless nodal offsets `[-3,-2,-1,0]`, `[-2,-1,0,1]`, `[-1,0,1,2]` of the substencils. -/
noncomputable def hjWeno5SubstencilOffs : Fin 3 → Fin 4 → ℝ
  | 0, 0 => -3 | 0, 1 => -2 | 0, 2 => -1 | 0, 3 => 0
  | 1, 0 => -2 | 1, 1 => -1 | 1, 2 => 0 | 1, 3 => 1
  | 2, 0 => -1 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 2

/-- Nodal weights `[-1/30, 1/4, -1, 1/3, 1/2, -1/20]` of the optimal left-biased WENO5 stencil. -/
noncomputable def hjWeno5LinearLeftWeights : Fin 6 → ℝ := fun
  | 0 => -1 / 30 | 1 => 1 / 4 | 2 => -1 | 3 => 1 / 3 | 4 => 1 / 2 | 5 => -1 / 20

/-- Dimensionless nodal offsets `[-3, -2, -1, 0, 1, 2]` of the optimal left-biased WENO5 stencil. -/
noncomputable def hjWeno5LinearLeftOffs : Fin 6 → ℝ := fun
  | 0 => -3 | 1 => -2 | 2 => -1 | 3 => 0 | 4 => 1 | 5 => 2

/-- Nodal weights `[1/20, -1/2, -1/3, 1, -1/4, 1/30]` of the optimal right-biased WENO5 stencil. -/
noncomputable def hjWeno5LinearRightWeights : Fin 6 → ℝ := fun
  | 0 => 1 / 20 | 1 => -1 / 2 | 2 => -1 / 3 | 3 => 1 | 4 => -1 / 4 | 5 => 1 / 30

/-- Dimensionless nodal offsets `[-2, -1, 0, 1, 2, 3]` of the optimal right-biased WENO5 stencil. -/
noncomputable def hjWeno5LinearRightOffs : Fin 6 → ℝ := fun
  | 0 => -2 | 1 => -1 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3

/-- Expresses each WENO5 substencil directly as a 4-point `fdStencilOp`. -/
theorem hjWeno5Substencil_eq_fdStencilOp (k : Fin 3) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno5Substencil (hjWeno5DivDiffLeft h u x) k =
      fdStencilOp (hjWeno5SubstencilWeights k) (hjWeno5SubstencilOffs k) h u x := by
  by_cases hh : h = 0
  · subst hh; simp only [fdStencilOp_def, div_zero]; fin_cases k <;> simp [hjWeno5DivDiffLeft_def]
  · obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := hjWeno5DivDiffLeft_eval h u x
    rw [hjWeno5Substencil_def, fdStencilOp_def, Fin.sum_univ_four]
    fin_cases k <;> dsimp only <;> simp only [hjWeno5SubstencilWeights, hjWeno5SubstencilOffs,
      zero_mul, add_zero, one_mul, hd0, hd1, hd2, hd3, hd4] <;> (field_simp; ring)

/-- Expresses `hjWeno5LinearDerivLeft` directly as a 6-point `fdStencilOp`. -/
theorem hjWeno5LinearDerivLeft_eq_fdStencilOp (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno5LinearDerivLeft h u x =
      fdStencilOp hjWeno5LinearLeftWeights hjWeno5LinearLeftOffs h u x := by
  by_cases hh : h = 0
  · subst hh; simp [hjWeno5LinearDerivLeft_def, hjWeno5Linear_eq, hjWeno5DivDiffLeft_def,
      fdStencilOp_def]
  · obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := hjWeno5DivDiffLeft_eval h u x
    rw [hjWeno5LinearDerivLeft_def, hjWeno5Linear_eq, hd0, hd1, hd2, hd3, hd4, fdStencilOp_def,
      Fin.sum_univ_six]
    simp only [hjWeno5LinearLeftWeights, hjWeno5LinearLeftOffs, zero_mul, add_zero, one_mul]
    field_simp; ring

/-- Expresses `hjWeno5LinearDerivRight` directly as a 6-point `fdStencilOp`. -/
theorem hjWeno5LinearDerivRight_eq_fdStencilOp (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno5LinearDerivRight h u x =
      fdStencilOp hjWeno5LinearRightWeights hjWeno5LinearRightOffs h u x := by
  rw [hjWeno5LinearDerivRight_eq_left_neg, hjWeno5LinearDerivLeft_eq_fdStencilOp, fdStencilOp_def,
    fdStencilOp_def, Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [hjWeno5LinearLeftWeights, hjWeno5LinearRightWeights, hjWeno5LinearLeftOffs,
    hjWeno5LinearRightOffs, zero_mul, neg_zero, add_zero, one_mul, mul_neg, neg_mul, neg_neg,
    div_neg, ← neg_div]; congr 1; ring

/-- Each WENO5 substencil satisfies `HasDerivOrder 3`. -/
theorem hjWeno5Substencil_hasDerivOrder (k : Fin 3) :
    HasDerivOrder 3 (hjWeno5SubstencilWeights k) (hjWeno5SubstencilOffs k) := by
  intro m _; rw [Fin.sum_univ_four]; fin_cases k <;> rcases m with _ | _ | _ | _ | m <;>
    first | omega | norm_num [hjWeno5SubstencilWeights, hjWeno5SubstencilOffs]

/-- The optimal left-biased WENO5 stencil satisfies `HasDerivOrder 5`. -/
theorem hjWeno5LinearLeft_hasDerivOrder :
    HasDerivOrder 5 hjWeno5LinearLeftWeights hjWeno5LinearLeftOffs := by
  intro m _; rw [Fin.sum_univ_six]; rcases m with _ | _ | _ | _ | _ | _ | m <;>
    first | omega | norm_num [hjWeno5LinearLeftWeights, hjWeno5LinearLeftOffs]

/-- The optimal right-biased WENO5 stencil satisfies `HasDerivOrder 5`. -/
theorem hjWeno5LinearRight_hasDerivOrder :
    HasDerivOrder 5 hjWeno5LinearRightWeights hjWeno5LinearRightOffs := by
  intro m _; rw [Fin.sum_univ_six]; rcases m with _ | _ | _ | _ | _ | _ | m <;>
    first | omega | norm_num [hjWeno5LinearRightWeights, hjWeno5LinearRightOffs]

/-- Exactness of nonlinear `hjWeno5DerivLeft` on polynomials of degree `≤ 3` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno5DerivLeft_polynomial_exact {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 3) (x : ℝ) :
    hjWeno5DerivLeft ε h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  have hsub : hjWeno5Substencil (hjWeno5DivDiffLeft h (fun t ↦ P.eval t) x) =
      fun _ ↦ (Polynomial.derivative P).eval x := funext fun k ↦ (by
    rw [hjWeno5Substencil_eq_fdStencilOp]
    exact fdStencilOp_polynomial_exact (hjWeno5Substencil_hasDerivOrder k) hh P hP x)
  rw [hjWeno5DerivLeft_def, hjWeno5Left_def, hsub]
  exact wenoRecon_const (by omega) hε hjWeno5LinearWeights_pos (hjWeno5Beta_nonneg _) _

/-- Exactness of nonlinear `hjWeno5DerivRight` on polynomials of degree `≤ 3` (`0 < ε`, `h ≠ 0`).
-/
theorem hjWeno5DerivRight_polynomial_exact {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 3) (x : ℝ) :
    hjWeno5DerivRight ε h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  rw [hjWeno5DerivRight_eq_left_neg]
  exact hjWeno5DerivLeft_polynomial_exact hε (neg_ne_zero.mpr hh) P hP x

/-- Exactness of `hjWeno5LinearDerivLeft` on polynomials of degree `≤ 5` (`h ≠ 0`). -/
theorem hjWeno5LinearDerivLeft_polynomial_exact {h : ℝ} (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 5) (x : ℝ) :
    hjWeno5LinearDerivLeft h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  rw [hjWeno5LinearDerivLeft_eq_fdStencilOp]
  exact fdStencilOp_polynomial_exact hjWeno5LinearLeft_hasDerivOrder hh P hP x

/-- Exactness of `hjWeno5LinearDerivRight` on polynomials of degree `≤ 5` (`h ≠ 0`). -/
theorem hjWeno5LinearDerivRight_polynomial_exact {h : ℝ} (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 5) (x : ℝ) :
    hjWeno5LinearDerivRight h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  rw [hjWeno5LinearDerivRight_eq_fdStencilOp]
  exact fdStencilOp_polynomial_exact hjWeno5LinearRight_hasDerivOrder hh P hP x

/-- Fifth-order $\mathcal{O}(h^5)$ consistency of `hjWeno5LinearDerivLeft` on `ContDiff ℝ 6`. -/
theorem hjWeno5LinearDerivLeft_sub_deriv_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u) (x : ℝ) :
    (fun h ↦ hjWeno5LinearDerivLeft h u x - deriv u x) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) := by
  simp_rw [hjWeno5LinearDerivLeft_eq_fdStencilOp]
  exact fdStencilOp_sub_deriv_isBigO (by omega) hjWeno5LinearLeft_hasDerivOrder hu x

/-- Fifth-order $\mathcal{O}(h^5)$ consistency of `hjWeno5LinearDerivRight` on `ContDiff ℝ 6`. -/
theorem hjWeno5LinearDerivRight_sub_deriv_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u) (x : ℝ) :
    (fun h ↦ hjWeno5LinearDerivRight h u x - deriv u x) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) := by
  simp_rw [hjWeno5LinearDerivRight_eq_fdStencilOp]
  exact fdStencilOp_sub_deriv_isBigO (by omega) hjWeno5LinearRight_hasDerivOrder hu x

section MultiD
open Polynomial (C X)
variable {d : ℕ}

/-- Directional left-biased (`∂_k⁻`) HJ-WENO5 partial derivative on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hjWeno5PartialLeft (ε h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hjWeno5DerivLeft ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0

/-- Directional right-biased (`∂_k⁺`) HJ-WENO5 partial derivative on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hjWeno5PartialRight (ε h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hjWeno5DerivRight ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0

theorem hjWeno5PartialLeft_def (ε h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno5PartialLeft ε h k u x =
      hjWeno5DerivLeft ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0 := rfl

theorem hjWeno5PartialRight_def (ε h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno5PartialRight ε h k u x =
      hjWeno5DerivRight ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0 := rfl

@[simp] theorem hjWeno5PartialLeft_const (ε h : ℝ) (k : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hjWeno5PartialLeft ε h k (fun _ ↦ c) x = 0 :=
  hjWeno5DerivLeft_const ε h c 0

@[simp] theorem hjWeno5PartialRight_const (ε h : ℝ) (k : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hjWeno5PartialRight ε h k (fun _ ↦ c) x = 0 :=
  hjWeno5DerivRight_const ε h c 0

/-- Exactness of `hjWeno5PartialLeft` along coordinate axis `k` for degree `≤ 3` polynomials. -/
theorem hjWeno5PartialLeft_axis_polynomial {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0) (k : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (P : Polynomial ℝ)
    (hP : P.natDegree ≤ 3) (hu : ∀ t : ℝ, u (x + EuclideanSpace.single k t) = P.eval t) :
    hjWeno5PartialLeft ε h k u x = (Polynomial.derivative P).eval 0 := by
  simp_rw [hjWeno5PartialLeft_def, hu]; exact hjWeno5DerivLeft_polynomial_exact hε hh P hP 0

/-- Exactness of `hjWeno5PartialRight` along coordinate axis `k` for degree `≤ 3` polynomials. -/
theorem hjWeno5PartialRight_axis_polynomial {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0) (k : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (P : Polynomial ℝ)
    (hP : P.natDegree ≤ 3) (hu : ∀ t : ℝ, u (x + EuclideanSpace.single k t) = P.eval t) :
    hjWeno5PartialRight ε h k u x = (Polynomial.derivative P).eval 0 := by
  simp_rw [hjWeno5PartialRight_def, hu]; exact hjWeno5DerivRight_polynomial_exact hε hh P hP 0

private lemma cubic_poly_along_axis (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 3 ∧
      (Polynomial.derivative P).eval 0 = b k + ∑ j, (A k j + A j k) * x j +
        ∑ j, ∑ l, (T k j l + T j k l + T j l k) * x j * x l ∧
      ∀ t : ℝ, c₀ + ∑ i, b i * (x + EuclideanSpace.single k t) i +
          ∑ i, ∑ j, A i j * (x + EuclideanSpace.single k t) i *
            (x + EuclideanSpace.single k t) j +
          ∑ i, ∑ j, ∑ l, T i j l * (x + EuclideanSpace.single k t) i *
            (x + EuclideanSpace.single k t) j * (x + EuclideanSpace.single k t) l = P.eval t := by
  let δ : Fin d → ℝ := fun i ↦ if i = k then 1 else 0
  let L : Fin d → Polynomial ℝ := fun i ↦ C (x i) + C (δ i) * X
  let P : Polynomial ℝ := C c₀ + ∑ i, C (b i) * L i + ∑ i, ∑ j, C (A i j) * (L i * L j) +
    ∑ i, ∑ j, ∑ l, C (T i j l) * (L i * (L j * L l))
  have hLdeg : ∀ i, (L i).natDegree ≤ 1 := fun i ↦ (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hCdeg : ∀ (r : ℝ) (p : Polynomial ℝ), (C r * p).natDegree ≤ p.natDegree := fun _ _ ↦
    Polynomial.natDegree_mul_le.trans (by simp)
  have hL0 : ∀ i, (L i).eval 0 = x i := fun i ↦ by simp [L]
  have hLd : ∀ i, Polynomial.derivative (L i) = C (δ i) := fun i ↦ by
    simp [L, Polynomial.derivative_add, Polynomial.derivative_C]
  refine ⟨P, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (hCdeg _ _).trans
          ((hLdeg i).trans (by omega)))))
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (hCdeg _ _).trans
            ((Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hLdeg i) (hLdeg j))).trans
              (by omega)))))
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦ (hCdeg _ _).trans
          (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hLdeg i)
            (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hLdeg j) (hLdeg l)))))))
  · simp only [P, Polynomial.derivative_add, Polynomial.derivative_C, zero_add, map_sum,
      Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, hL0, hLd]
    simp [δ, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, add_assoc]
  · intro t
    have hev : ∀ i, (L i).eval t = (x + EuclideanSpace.single k t) i := fun i ↦ by
      simp only [L, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        PiLp.add_apply, PiLp.single_apply, δ]; split_ifs <;> ring
    simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, hev, mul_assoc]

/-- Multi-dimensional cubic exactness of `hjWeno5PartialLeft` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno5PartialLeft_cubic {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0) (k : Fin d)
    (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ) (T : Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno5PartialLeft ε h k (fun y ↦ c₀ + ∑ i, b i * y i + ∑ i, ∑ j, A i j * y i * y j +
        ∑ i, ∑ j, ∑ l, T i j l * y i * y j * y l) x = b k + ∑ j, (A k j + A j k) * x j +
      ∑ j, ∑ l, (T k j l + T j k l + T j l k) * x j * x l := by
  rcases cubic_poly_along_axis c₀ b A T x k with ⟨P, hP, hderiv, heval⟩
  rw [hjWeno5PartialLeft_axis_polynomial hε hh k P hP heval, hderiv]

/-- Multi-dimensional cubic exactness of `hjWeno5PartialRight` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno5PartialRight_cubic {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0) (k : Fin d)
    (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ) (T : Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno5PartialRight ε h k (fun y ↦ c₀ + ∑ i, b i * y i + ∑ i, ∑ j, A i j * y i * y j +
        ∑ i, ∑ j, ∑ l, T i j l * y i * y j * y l) x = b k + ∑ j, (A k j + A j k) * x j +
      ∑ j, ∑ l, (T k j l + T j k l + T j l k) * x j * x l := by
  rcases cubic_poly_along_axis c₀ b A T x k with ⟨P, hP, hderiv, heval⟩
  rw [hjWeno5PartialRight_axis_polynomial hε hh k P hP heval, hderiv]
end MultiD
end DerivativeOperators

/-! ### 4. Non-Oscillatory Discontinuity Witnesses -/
section Witnesses
/-- Non-oscillatory weight concentration near `(0, 0, 0, 1, 1)` at `ε = 1 / 100`: stencil `0`
receives weight `> 99 / 100` while normalized weights lie in `(0, 1)` and sum to `1`. -/
theorem hjWeno5Weights_step_gt :
    let D : Fin 5 → ℝ := fun j ↦ if j.val < 3 then 0 else 1
    (99 / 100 : ℝ) < hjWeno5Weights (1 / 100) D 0 ∧ hjWeno5Weights (1 / 100) D 0 ∈ Set.Ioo 0 1 ∧
      ∑ k : Fin 3, hjWeno5Weights (1 / 100) D k = 1 := by
  intro D
  refine ⟨?_, hjWeno5Weights_mem_Ioo (by norm_num) D 0, sum_hjWeno5Weights_eq_one (by norm_num) D⟩
  rw [hjWeno5Weights_apply, wenoWeights_apply, Fin.sum_univ_three]
  simp only [wenoRawWeight_def, hjWeno5LinearWeights_zero, hjWeno5LinearWeights_one,
    hjWeno5LinearWeights_two, hjWeno5Beta_zero, hjWeno5Beta_one, hjWeno5Beta_two]; norm_num [D]

/-- Strict separation near `(0, 0, 0, 1, 1)` at `ε = 1 / 100`: `hjWeno5Left ≠ hjWeno5Linear`. -/
theorem hjWeno5Left_step_ne_linear :
    let D : Fin 5 → ℝ := fun j ↦ if j.val < 3 then 0 else 1
    hjWeno5Left (1 / 100) D ≠ hjWeno5Linear D := by
  intro D
  rw [hjWeno5Left_def, wenoRecon_def, hjWeno5Linear_eq]
  simp only [wenoWeights_apply, wenoRawWeight_def]; simp_rw [Fin.sum_univ_three]
  simp only [hjWeno5LinearWeights_zero, hjWeno5LinearWeights_one, hjWeno5LinearWeights_two,
    hjWeno5Beta_zero, hjWeno5Beta_one, hjWeno5Beta_two, hjWeno5Substencil_zero,
    hjWeno5Substencil_one, hjWeno5Substencil_two]; norm_num [D]
end Witnesses
end NumericalAnalysis
