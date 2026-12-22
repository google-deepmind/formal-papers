module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fifth-Order WENO Substencil Polynomials, Smoothness Indicators, and Nonlinear Weights

Reusable finite-difference fifth-order WENO (WENO5) algebraic, polynomial, smoothness-indicator,
and nonlinear-weight theory on `ℝ`, `Fin 3 → ℝ`, `Fin 5 → ℝ`, `ℤ → ℝ`, and `Polynomial ℝ`:

1. **Undivided differences (`undividedDiff`)**: recursive forward undivided differences on
   `ℤ → ℝ`, shift invariance, linearity, and vanishing on constants.
2. **Candidate stencils, quadratic reconstruction polynomials, and ideal weights**:
   `weno5LinearWeight` (`(1/10, 3/5, 3/10)`), quadratic cell-average reconstruction polynomials
   `weno5SubPoly` in `Polynomial ℝ` with exact `intervalIntegral` cell-average interpolation,
   candidate interface fluxes `weno5FluxCand` (with affine evaluation and `(10 / 3) * M`
   amplitude bound), left- and right-biased optimal fifth-order linear fluxes `weno5LinearFlux`
   and `weno5LinearFluxNeg`, generic nonlinear reconstruction `weno5Recon` (with constant
   reproduction, shift equivariance, affine exactness, algebraic deviation identity, and
   `(10 / 3) * M` stability bound), uniform 5-point stencil `weno5Stencil`, and degree-`≤ 5`
   polynomial derivative consistency `weno5LinearFlux_diff_poly`.
3. **Smoothness indicators**: Liu–Osher–Chan `weno5LocBeta` (with `undividedDiff` equivalence)
   and Jiang–Shu `weno5JSBeta` (with the exact $L^2$ derivative-integral identity on
   `weno5SubPoly`, nonnegativity, constant vanishing, shift invariance, stencil-reversal mirror
   symmetry, quadratic scalar homogeneity, affine uniformity, and exact constant-stencil
   vanishing characterizations).
4. **Nonlinear weight families, Jiang–Shu interface reconstructions, and discontinuity
   witnesses**: general power-weighted WENO-JS/WENO-LOC (`weno5PowerAlpha`, `weno5PowerWeight`),
   nodal quadratic Jiang–Shu weights `weno5JSWeight` and left/right interface reconstructions
   `weno5ReconPos`/`weno5ReconNeg` (constant reproduction, shift equivariance, affine exactness,
   `(10 / 3) * M` amplitude bounds, `ContDiff ℝ ⊤` smoothness, and unit-step discontinuity
   stencil-suppression witnesses), and generic WENO-Z weights (`weno5ZAlpha`, `weno5ZWeight`)
   with exact deviation identity, sharp perturbation bounds, and discontinuity ratio bounds.

## Main declarations

* `NumericalAnalysis.undividedDiff`, `undividedDiff_zero`, `undividedDiff_one`,
  `undividedDiff_two`, `undividedDiff_add_const`, `undividedDiff_add`, `undividedDiff_smul`,
  `undividedDiff_const`.
* `NumericalAnalysis.weno5LinearWeight`, `weno5LinearWeight_pos`,
  `sum_weno5LinearWeight_eq_one`, `weno5SubPoly`, `intervalIntegral_weno5SubPoly`,
  `weno5FluxCand`, `weno5SubPoly_eval_half`, `weno5FluxCand_affine`, `abs_weno5FluxCand_le`,
  `weno5LinearFlux`, `weno5LinearFluxNeg`, `sum_weno5LinearWeight_mul_fluxCand`, `weno5Recon`,
  `weno5Recon_const`, `weno5Recon_add_const`, `weno5Recon_affine`, `weno5Recon_sub_linearFlux`,
  `abs_weno5Recon_le`, `weno5Stencil`, `weno5LinearFlux_diff_poly`.
* `NumericalAnalysis.weno5LocBeta`, `weno5LocBeta_eq_undividedDiff`, `weno5JSBeta`,
  `weno5JSBeta_eq_integral`, `weno5JSBeta_rev`, `weno5JSBeta_smul`, `weno5JSBeta_affine`,
  `weno5JSBeta_zero_eq_zero_iff`, `weno5JSBeta_one_eq_zero_iff`, `weno5JSBeta_two_eq_zero_iff`,
  `weno5JSBeta_eq_zero_iff`.
* `NumericalAnalysis.weno5PowerAlpha`, `weno5PowerWeight`, `weno5PowerWeight_mem_Ioo`,
  `sum_weno5PowerWeight_eq_one`, `weno5PowerWeight_of_const_beta_of_ne_zero`,
  `weno5PowerWeight_of_eq_beta`, `weno5JSWeight`, `sum_weno5JSWeight_eq_one`,
  `weno5JSWeight_const`, `weno5JSWeight_affine`, `weno5ReconPos`, `weno5ReconNeg`,
  `weno5ReconPos_const`, `weno5ReconPos_add_const`, `weno5ReconPos_affine`,
  `abs_weno5ReconPos_le`, `contDiff_weno5ReconPos_comp`, `contDiff_weno5ReconPos`,
  `weno5ZAlpha`, `weno5ZWeight`, `sum_weno5ZWeight_eq_one`, `weno5ZWeight_sub_linear`,
  `abs_weno5ZWeight_sub_linear_le_of_le`, `weno5ZAlpha_div_weno5ZAlpha`, `weno5ZWeight_le_div`.
* `NumericalAnalysis.weno5JSBeta_step_zero`, `weno5JSBeta_step_one`, `weno5JSBeta_step_two`,
  `weno5JSBeta_single_step_two`, `weno5JSWeight_step_zero_gt`, `weno5ReconPos_step_ne_linear`.
-/

open Polynomial

namespace NumericalAnalysis

private theorem integral_quadratic_eval (c₀ c₁ c₂ a b : ℝ) :
    ∫ η in a..b, (c₀ + c₁ * η + c₂ * η ^ 2) =
      c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) + c₂ * ((b ^ 3 - a ^ 3) / 3) := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ c₀) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun η : ℝ ↦ c₁ * η) MeasureTheory.volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have h3 : IntervalIntegrable (fun η : ℝ ↦ c₂ * η ^ 2) MeasureTheory.volume a b :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable a b
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul]
  have hp1 : ∫ η in a..b, η = (b ^ 2 - a ^ 2) / 2 := by
    rw [show (fun η : ℝ ↦ η) = fun η ↦ η ^ 1 by ext η; ring, integral_pow]; norm_num
  have hp2 : ∫ η in a..b, η ^ 2 = (b ^ 3 - a ^ 3) / 3 := by
    rw [integral_pow]; norm_num
  rw [hp1, hp2]; ring

private theorem integral_quadratic_js (c₀ c₁ c₂ : ℝ) :
    let p : Polynomial ℝ := C (1 / 24 : ℝ) * (C c₀ + C (12 * c₁) * X + C (12 * c₂) * X ^ 2)
    (∫ η in (-1 / 2 : ℝ)..(1 / 2), (Polynomial.derivative p).eval η ^ 2) +
      (∫ η in (-1 / 2 : ℝ)..(1 / 2),
        (Polynomial.derivative (Polynomial.derivative p)).eval η ^ 2) =
      (13 / 12) * c₂ ^ 2 + (1 / 4) * c₁ ^ 2 := by
  intro p
  have hp1 : ∀ η : ℝ, (Polynomial.derivative p).eval η ^ 2 =
      ((1 / 4) * c₁ ^ 2) + (c₁ * c₂) * η + c₂ ^ 2 * η ^ 2 := fun η ↦ by
    simp only [p, derivative_mul, derivative_add, derivative_C, derivative_X, derivative_X_pow,
      zero_mul, zero_add, eval_add, eval_mul, eval_C, eval_X, eval_pow, mul_one,
      Nat.cast_ofNat]; ring
  have hp2 : ∀ η : ℝ, (Polynomial.derivative (Polynomial.derivative p)).eval η ^ 2 = c₂ ^ 2 := by
    intro η
    simp only [p, derivative_mul, derivative_add, derivative_C, derivative_X, derivative_X_pow,
      zero_mul, zero_add, eval_mul, eval_C, eval_X, eval_pow, mul_one, Nat.cast_ofNat]; ring
  simp_rw [hp1, hp2]
  rw [integral_quadratic_eval, intervalIntegral.integral_const, smul_eq_mul]; ring

end NumericalAnalysis

@[expose] public section

namespace NumericalAnalysis

/-! ### 1. Undivided Differences -/

section UndividedDiff

/-- Recursive `n`-th order forward undivided difference `Δ^n f_i` on a grid function
`f : ℤ → ℝ`. -/
def undividedDiff (f : ℤ → ℝ) (i : ℤ) : ℕ → ℝ
  | 0 => f i
  | n + 1 => undividedDiff f (i + 1) n - undividedDiff f i n

/-- Recursive unfolding equation for `undividedDiff`. -/
theorem undividedDiff_def (f : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    undividedDiff f i (n + 1) = undividedDiff f (i + 1) n - undividedDiff f i n := rfl

/-- Zeroth-order forward undivided difference equals `f i`. -/
@[simp, grind =] theorem undividedDiff_zero (f : ℤ → ℝ) (i : ℤ) :
    undividedDiff f i 0 = f i := rfl

/-- First-order forward undivided difference equals `f (i + 1) - f i`. -/
@[simp, grind =] theorem undividedDiff_one (f : ℤ → ℝ) (i : ℤ) :
    undividedDiff f i 1 = f (i + 1) - f i := rfl

/-- Second-order forward undivided difference equals `f (i + 2) - 2 * f (i + 1) + f i`. -/
@[simp, grind =] theorem undividedDiff_two (f : ℤ → ℝ) (i : ℤ) :
    undividedDiff f i 2 = f (i + 2) - 2 * f (i + 1) + f i := by
  simp only [undividedDiff_def, undividedDiff_zero, show i + 1 + 1 = i + 2 by omega]; ring

/-- Shift invariance of undivided differences of order `n + 1`. -/
@[simp] theorem undividedDiff_add_const (f : ℤ → ℝ) (c : ℝ) (i : ℤ) (n : ℕ) :
    undividedDiff (fun j ↦ f j + c) i (n + 1) = undividedDiff f i (n + 1) := by
  induction n generalizing i with
  | zero => simp only [zero_add, undividedDiff_one]; ring
  | succ n ih =>
    rw [undividedDiff_def, ih (i + 1), ih i, ← undividedDiff_def]

/-- Additivity of `undividedDiff` in the grid function. -/
theorem undividedDiff_add (f g : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    undividedDiff (fun j ↦ f j + g j) i n = undividedDiff f i n + undividedDiff g i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [undividedDiff_def, ih]; ring

/-- Scalar homogeneity of `undividedDiff` in the grid function. -/
theorem undividedDiff_smul (a : ℝ) (f : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    undividedDiff (fun j ↦ a * f j) i n = a * undividedDiff f i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [undividedDiff_def, ih]; ring

/-- Undivided differences of order `n ≥ 1` vanish on constant grid functions. -/
@[simp] theorem undividedDiff_const (c : ℝ) (i : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    undividedDiff (fun _ ↦ c) i n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m generalizing i with
  | zero => simp only [zero_add, undividedDiff_one, sub_self]
  | succ m ih => rw [undividedDiff_def, ih (i + 1), ih i, sub_self]

end UndividedDiff

/-! ### 2. Fifth-Order WENO Candidate Stencils, Polynomials, and Ideal Weights -/

section Weno5Basic

/-- Ideal positive linear weights `(1/10, 3/5, 3/10)` for fifth-order WENO reconstruction. -/
noncomputable def weno5LinearWeight : Fin 3 → ℝ
  | 0 => 1 / 10
  | 1 => 3 / 5
  | 2 => 3 / 10

/-- Explicit match equation for `weno5LinearWeight`. -/
theorem weno5LinearWeight_def (k : Fin 3) :
    weno5LinearWeight k = match k with | 0 => 1 / 10 | 1 => 3 / 5 | 2 => 3 / 10 := by
  fin_cases k <;> rfl

/-- Left substencil ideal WENO5 linear weight `d₀ = 1 / 10`. -/
@[simp, grind =] theorem weno5LinearWeight_zero : weno5LinearWeight 0 = 1 / 10 := rfl

/-- Central substencil ideal WENO5 linear weight `d₁ = 3 / 5`. -/
@[simp, grind =] theorem weno5LinearWeight_one : weno5LinearWeight 1 = 3 / 5 := rfl

/-- Right substencil ideal WENO5 linear weight `d₂ = 3 / 10`. -/
@[simp, grind =] theorem weno5LinearWeight_two : weno5LinearWeight 2 = 3 / 10 := rfl

/-- Every ideal linear weight of WENO5 is strictly positive. -/
theorem weno5LinearWeight_pos (k : Fin 3) : 0 < weno5LinearWeight k := by
  fin_cases k <;> norm_num

/-- Every ideal linear weight of WENO5 is nonnegative. -/
theorem weno5LinearWeight_nonneg (k : Fin 3) : 0 ≤ weno5LinearWeight k :=
  (weno5LinearWeight_pos k).le

/-- The three ideal linear weights of WENO5 sum to `1`. -/
@[simp, grind =] theorem sum_weno5LinearWeight_eq_one : ∑ k : Fin 3, weno5LinearWeight k = 1 := by
  rw [Fin.sum_univ_three]; norm_num

/-- The `k`-th quadratic cell-average reconstruction polynomial $p_k(\eta) \in \mathbb{R}[\eta]$
in normalized cell coordinate $\eta = (x - x_i) / \Delta x$, interpolating the three cell
averages $(v_k, v_{k+1}, v_{k+2})$ on stencil $S_k$. -/
noncomputable def weno5SubPoly (k : Fin 3) (v : Fin 5 → ℝ) : Polynomial ℝ :=
  match k with
  | 0 =>
    C (1 / 24 : ℝ) * (C (-v 0 + 2 * v 1 + 23 * v 2) +
      C (12 * (v 0 - 4 * v 1 + 3 * v 2)) * X + C (12 * (v 0 - 2 * v 1 + v 2)) * X ^ 2)
  | 1 =>
    C (1 / 24 : ℝ) * (C (-v 1 + 26 * v 2 - v 3) +
      C (12 * (v 3 - v 1)) * X + C (12 * (v 1 - 2 * v 2 + v 3)) * X ^ 2)
  | 2 =>
    C (1 / 24 : ℝ) * (C (23 * v 2 + 2 * v 3 - v 4) +
      C (12 * (-3 * v 2 + 4 * v 3 - v 4)) * X + C (12 * (v 2 - 2 * v 3 + v 4)) * X ^ 2)

/-- Explicit formula for the left quadratic reconstruction polynomial `weno5SubPoly 0 v`. -/
theorem weno5SubPoly_zero_def (v : Fin 5 → ℝ) :
    weno5SubPoly 0 v = C (1 / 24 : ℝ) * (C (-v 0 + 2 * v 1 + 23 * v 2) +
      C (12 * (v 0 - 4 * v 1 + 3 * v 2)) * X + C (12 * (v 0 - 2 * v 1 + v 2)) * X ^ 2) := rfl

/-- Explicit formula for the central quadratic reconstruction polynomial `weno5SubPoly 1 v`. -/
theorem weno5SubPoly_one_def (v : Fin 5 → ℝ) :
    weno5SubPoly 1 v = C (1 / 24 : ℝ) * (C (-v 1 + 26 * v 2 - v 3) +
      C (12 * (v 3 - v 1)) * X + C (12 * (v 1 - 2 * v 2 + v 3)) * X ^ 2) := rfl

/-- Explicit formula for the right quadratic reconstruction polynomial `weno5SubPoly 2 v`. -/
theorem weno5SubPoly_two_def (v : Fin 5 → ℝ) :
    weno5SubPoly 2 v = C (1 / 24 : ℝ) * (C (23 * v 2 + 2 * v 3 - v 4) +
      C (12 * (-3 * v 2 + 4 * v 3 - v 4)) * X + C (12 * (v 2 - 2 * v 3 + v 4)) * X ^ 2) := rfl

/-- Exact cell-average interpolation of `weno5SubPoly`: for each candidate stencil `k : Fin 3`
and each of its three cells `m : Fin 3` (shift `j = k + m - 2`), integrating `weno5SubPoly k v`
over `[j - 1/2, j + 1/2]` recovers `v ⟨k.1 + m.1, _⟩`. -/
theorem intervalIntegral_weno5SubPoly (k m : Fin 3) (v : Fin 5 → ℝ) :
    ∫ η in (((k : ℝ) + (m : ℝ) - 2) - 1 / 2)..(((k : ℝ) + (m : ℝ) - 2) + 1 / 2),
      (weno5SubPoly k v).eval η = v ⟨k.val + m.val, by omega⟩ := by
  have heq : ∀ c₀ c₁ c₂ : ℝ,
      (fun η : ℝ ↦ (1 / 24 : ℝ) * (c₀ + c₁ * η + c₂ * η ^ 2)) =
        fun η ↦ (1 / 24 * c₀) + (1 / 24 * c₁) * η + (1 / 24 * c₂) * η ^ 2 := fun c₀ c₁ c₂ ↦ by
    ext η; ring
  fin_cases k <;> fin_cases m <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, weno5SubPoly, eval_mul, eval_add,
      eval_C, eval_X, eval_pow] <;>
    rw [heq, integral_quadratic_eval] <;>
    exact by ring_nf; rfl

/-- Candidate third-order interface flux `q_k(v)` at `x_{i+1/2}` for substencil `k : Fin 3`. -/
noncomputable def weno5FluxCand (k : Fin 3) (v : Fin 5 → ℝ) : ℝ :=
  match k with
  | 0 => (2 * v 0 - 7 * v 1 + 11 * v 2) / 6
  | 1 => (-v 1 + 5 * v 2 + 2 * v 3) / 6
  | 2 => (2 * v 2 + 5 * v 3 - v 4) / 6

/-- Explicit match equation for `weno5FluxCand`. -/
theorem weno5FluxCand_def (k : Fin 3) (v : Fin 5 → ℝ) :
    weno5FluxCand k v = match k with
      | 0 => (2 * v 0 - 7 * v 1 + 11 * v 2) / 6
      | 1 => (-v 1 + 5 * v 2 + 2 * v 3) / 6
      | 2 => (2 * v 2 + 5 * v 3 - v 4) / 6 := by
  fin_cases k <;> rfl

/-- Left substencil third-order candidate flux `(2 v₀ - 7 v₁ + 11 v₂) / 6`. -/
@[simp, grind =] theorem weno5FluxCand_zero (v : Fin 5 → ℝ) :
    weno5FluxCand 0 v = (2 * v 0 - 7 * v 1 + 11 * v 2) / 6 := rfl

/-- Central substencil third-order candidate flux `(-v₁ + 5 v₂ + 2 v₃) / 6`. -/
@[simp, grind =] theorem weno5FluxCand_one (v : Fin 5 → ℝ) :
    weno5FluxCand 1 v = (-v 1 + 5 * v 2 + 2 * v 3) / 6 := rfl

/-- Right substencil third-order candidate flux `(2 v₂ + 5 v₃ - v₄) / 6`. -/
@[simp, grind =] theorem weno5FluxCand_two (v : Fin 5 → ℝ) :
    weno5FluxCand 2 v = (2 * v 2 + 5 * v 3 - v 4) / 6 := rfl

/-- Evaluating `weno5SubPoly k v` at the right cell interface `η = 1 / 2` yields
`weno5FluxCand k v`. -/
theorem weno5SubPoly_eval_half (k : Fin 3) (v : Fin 5 → ℝ) :
    (weno5SubPoly k v).eval (1 / 2) = weno5FluxCand k v := by
  fin_cases k <;>
    simp only [weno5SubPoly, weno5FluxCand, eval_mul, eval_add, eval_C, eval_X, eval_pow] <;> ring

/-- Every candidate interface flux reproduces constant stencils identically. -/
@[simp] theorem weno5FluxCand_const (k : Fin 3) (c : ℝ) :
    weno5FluxCand k (fun _ ↦ c) = c := by
  fin_cases k <;> simp only [weno5FluxCand] <;> ring

/-- Shift equivariance of `weno5FluxCand` under adding a uniform constant `c`. -/
@[simp] theorem weno5FluxCand_add_const (k : Fin 3) (v : Fin 5 → ℝ) (c : ℝ) :
    weno5FluxCand k (fun j ↦ v j + c) = weno5FluxCand k v + c := by
  fin_cases k <;> simp only [weno5FluxCand] <;> ring

/-- Every candidate interface flux evaluates to `a + b / 2` on the affine stencil
`![a - 2 * b, a - b, a, a + b, a + 2 * b]`. -/
@[simp, grind =] theorem weno5FluxCand_affine (k : Fin 3) (a b : ℝ) :
    weno5FluxCand k ![a - 2 * b, a - b, a, a + b, a + 2 * b] = a + b / 2 := by
  fin_cases k <;> simp only [weno5FluxCand, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> ring

/-- Sharp `(10 / 3) * M` amplitude bound on each candidate flux `weno5FluxCand k v` when all five
stencil entries satisfy `|v j| ≤ M`. -/
theorem abs_weno5FluxCand_le {v : Fin 5 → ℝ} {M : ℝ} (hv : ∀ j : Fin 5, |v j| ≤ M) (k : Fin 3) :
    |weno5FluxCand k v| ≤ (10 / 3) * M := by
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3; have h4 := hv 4
  have hM : 0 ≤ M := (abs_nonneg (v 0)).trans h0
  fin_cases k
  · rw [Fin.zero_eta, weno5FluxCand_zero, show (2 * v 0 - 7 * v 1 + 11 * v 2) / 6 =
      (1 / 3) * v 0 + (-(7 / 6) * v 1 + (11 / 6) * v 2) by ring]
    refine (abs_add_le _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul]; norm_num; linarith
  · rw [Fin.mk_one, weno5FluxCand_one, show (-v 1 + 5 * v 2 + 2 * v 3) / 6 =
      -(1 / 6) * v 1 + ((5 / 6) * v 2 + (1 / 3) * v 3) by ring]
    refine (abs_add_le _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul]; norm_num; linarith
  · simp only [Fin.reduceFinMk, weno5FluxCand_two]
    rw [show (2 * v 2 + 5 * v 3 - v 4) / 6 =
      (1 / 3) * v 2 + ((5 / 6) * v 3 + -(1 / 6) * v 4) by ring]
    refine (abs_add_le _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul]; norm_num; linarith

/-- Optimal fifth-order left-biased linear upwind interface flux on the 5-point stencil `v`. -/
noncomputable def weno5LinearFlux (v : Fin 5 → ℝ) : ℝ :=
  (2 * v 0 - 13 * v 1 + 47 * v 2 + 27 * v 3 - 3 * v 4) / 60

/-- Defining formula for `weno5LinearFlux`. -/
theorem weno5LinearFlux_def (v : Fin 5 → ℝ) :
    weno5LinearFlux v = (2 * v 0 - 13 * v 1 + 47 * v 2 + 27 * v 3 - 3 * v 4) / 60 := rfl

/-- Optimal fifth-order right-biased linear interface flux obtained by stencil reversal
`j ↦ v j.rev`. -/
noncomputable def weno5LinearFluxNeg (v : Fin 5 → ℝ) : ℝ :=
  weno5LinearFlux (fun j ↦ v j.rev)

/-- Defining mirror identity for `weno5LinearFluxNeg`. -/
theorem weno5LinearFluxNeg_def (v : Fin 5 → ℝ) :
    weno5LinearFluxNeg v = weno5LinearFlux (fun j ↦ v j.rev) := rfl

/-- The ideal-weight convex combination of the three candidate fluxes recovers
`weno5LinearFlux`. -/
@[simp] theorem sum_weno5LinearWeight_mul_fluxCand (v : Fin 5 → ℝ) :
    ∑ k : Fin 3, weno5LinearWeight k * weno5FluxCand k v = weno5LinearFlux v := by
  rw [Fin.sum_univ_three]
  simp only [weno5LinearWeight_zero, weno5LinearWeight_one, weno5LinearWeight_two,
    weno5FluxCand_zero, weno5FluxCand_one, weno5FluxCand_two, weno5LinearFlux_def]; ring

/-- Constant reproduction of `weno5LinearFlux`. -/
@[simp] theorem weno5LinearFlux_const (c : ℝ) : weno5LinearFlux (fun _ ↦ c) = c := by
  rw [weno5LinearFlux_def]; ring

/-- Constant reproduction of `weno5LinearFluxNeg`. -/
@[simp] theorem weno5LinearFluxNeg_const (c : ℝ) : weno5LinearFluxNeg (fun _ ↦ c) = c :=
  weno5LinearFlux_const c

/-- Shift equivariance of `weno5LinearFlux`. -/
@[simp] theorem weno5LinearFlux_add_const (v : Fin 5 → ℝ) (c : ℝ) :
    weno5LinearFlux (fun j ↦ v j + c) = weno5LinearFlux v + c := by
  rw [weno5LinearFlux_def, weno5LinearFlux_def]; ring

/-- Shift equivariance of `weno5LinearFluxNeg`. -/
@[simp] theorem weno5LinearFluxNeg_add_const (v : Fin 5 → ℝ) (c : ℝ) :
    weno5LinearFluxNeg (fun j ↦ v j + c) = weno5LinearFluxNeg v + c :=
  weno5LinearFlux_add_const (fun j ↦ v j.rev) c

/-- Nonlinear fifth-order WENO reconstruction `∑ k, w k * weno5FluxCand k v` for arbitrary
weights `w : Fin 3 → ℝ`. -/
noncomputable def weno5Recon (w : Fin 3 → ℝ) (v : Fin 5 → ℝ) : ℝ :=
  ∑ k : Fin 3, w k * weno5FluxCand k v

/-- Defining sum for `weno5Recon`. -/
theorem weno5Recon_def (w : Fin 3 → ℝ) (v : Fin 5 → ℝ) :
    weno5Recon w v = ∑ k : Fin 3, w k * weno5FluxCand k v := rfl

/-- Evaluating `weno5Recon` at the ideal linear weights recovers `weno5LinearFlux`. -/
@[simp, grind =] theorem weno5Recon_linearWeight (v : Fin 5 → ℝ) :
    weno5Recon weno5LinearWeight v = weno5LinearFlux v :=
  sum_weno5LinearWeight_mul_fluxCand v

/-- Constant reproduction of `weno5Recon` whenever the weights sum to `1`. -/
theorem weno5Recon_const {w : Fin 3 → ℝ} (hw : ∑ k : Fin 3, w k = 1) (c : ℝ) :
    weno5Recon w (fun _ ↦ c) = c := by
  rw [weno5Recon_def]; simp only [weno5FluxCand_const, ← Finset.sum_mul, hw, one_mul]

/-- Shift equivariance of `weno5Recon` whenever the weights sum to `1`. -/
theorem weno5Recon_add_const {w : Fin 3 → ℝ} (hw : ∑ k : Fin 3, w k = 1)
    (v : Fin 5 → ℝ) (c : ℝ) :
    weno5Recon w (fun j ↦ v j + c) = weno5Recon w v + c := by
  rw [weno5Recon_def, weno5Recon_def]
  simp only [weno5FluxCand_add_const, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw,
    one_mul]

/-- Affine exactness of `weno5Recon` whenever the weights sum to `1`. -/
theorem weno5Recon_affine {w : Fin 3 → ℝ} (hw : ∑ k : Fin 3, w k = 1) (a b : ℝ) :
    weno5Recon w ![a - 2 * b, a - b, a, a + b, a + 2 * b] = a + b / 2 := by
  rw [weno5Recon_def]; simp only [weno5FluxCand_affine, ← Finset.sum_mul, hw, one_mul]

/-- Sharp `(10 / 3) * M` amplitude bound for `weno5Recon w v` whenever `w` consists of nonnegative
weights summing to `1` and all inputs satisfy `|v j| ≤ M`. -/
theorem abs_weno5Recon_le {w : Fin 3 → ℝ} {v : Fin 5 → ℝ} {M : ℝ}
    (hw0 : ∀ k : Fin 3, 0 ≤ w k) (hw1 : ∑ k : Fin 3, w k = 1) (hv : ∀ j : Fin 5, |v j| ≤ M) :
    |weno5Recon w v| ≤ (10 / 3) * M := by
  rw [weno5Recon_def]
  calc |∑ k : Fin 3, w k * weno5FluxCand k v|
      ≤ ∑ k : Fin 3, |w k * weno5FluxCand k v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin 3, w k * |weno5FluxCand k v| :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hw0 k)]
    _ ≤ ∑ k : Fin 3, w k * ((10 / 3) * M) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (abs_weno5FluxCand_le hv k) (hw0 k)
    _ = (10 / 3) * M := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Exact algebraic deviation identity between `weno5Recon w v` and `weno5LinearFlux v`, allowing
subtraction of an arbitrary reference scalar `c` from each candidate flux whenever
`∑ k, w k = 1`. -/
theorem weno5Recon_sub_linearFlux {w : Fin 3 → ℝ} (hw : ∑ k : Fin 3, w k = 1)
    (v : Fin 5 → ℝ) (c : ℝ) :
    weno5Recon w v - weno5LinearFlux v =
      ∑ k : Fin 3, (w k - weno5LinearWeight k) * (weno5FluxCand k v - c) := by
  rw [weno5Recon_def, ← sum_weno5LinearWeight_mul_fluxCand]
  have hzero : ∑ k : Fin 3, (w k - weno5LinearWeight k) * c = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hw, sum_weno5LinearWeight_eq_one, sub_self,
      zero_mul]
  rw [← Finset.sum_sub_distrib]
  calc ∑ k : Fin 3, (w k * weno5FluxCand k v - weno5LinearWeight k * weno5FluxCand k v)
      = (∑ k : Fin 3, (w k - weno5LinearWeight k) * weno5FluxCand k v) -
          ∑ k : Fin 3, (w k - weno5LinearWeight k) * c := by
        rw [hzero, sub_zero]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin 3, (w k - weno5LinearWeight k) * (weno5FluxCand k v - c) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Five-point uniform stencil `(f (x - 2h), f (x - h), f x, f (x + h), f (x + 2h))`. -/
def weno5Stencil (f : ℝ → ℝ) (x h : ℝ) : Fin 5 → ℝ :=
  ![f (x - 2 * h), f (x - h), f x, f (x + h), f (x + 2 * h)]

/-- Explicit vector formula for `weno5Stencil`. -/
theorem weno5Stencil_def (f : ℝ → ℝ) (x h : ℝ) :
    weno5Stencil f x h = ![f (x - 2 * h), f (x - h), f x, f (x + h), f (x + 2 * h)] := rfl

/-- Entry `0` of `weno5Stencil f x h` equals `f (x - 2 * h)`. -/
@[simp, grind =] theorem weno5Stencil_zero (f : ℝ → ℝ) (x h : ℝ) :
    weno5Stencil f x h 0 = f (x - 2 * h) := rfl

/-- Entry `1` of `weno5Stencil f x h` equals `f (x - h)`. -/
@[simp, grind =] theorem weno5Stencil_one (f : ℝ → ℝ) (x h : ℝ) :
    weno5Stencil f x h 1 = f (x - h) := rfl

/-- Entry `2` of `weno5Stencil f x h` equals `f x`. -/
@[simp, grind =] theorem weno5Stencil_two (f : ℝ → ℝ) (x h : ℝ) :
    weno5Stencil f x h 2 = f x := rfl

/-- Entry `3` of `weno5Stencil f x h` equals `f (x + h)`. -/
@[simp, grind =] theorem weno5Stencil_three (f : ℝ → ℝ) (x h : ℝ) :
    weno5Stencil f x h 3 = f (x + h) := rfl

/-- Entry `4` of `weno5Stencil f x h` equals `f (x + 2 * h)`. -/
@[simp, grind =] theorem weno5Stencil_four (f : ℝ → ℝ) (x h : ℝ) :
    weno5Stencil f x h 4 = f (x + 2 * h) := rfl

/-- Exact polynomial consistency of the fifth-order linear flux-difference operator: for any
polynomial `p : Polynomial ℝ` of degree `≤ 5` and `h ≠ 0`,
`(weno5LinearFlux (weno5Stencil p.eval x h) - weno5LinearFlux (weno5Stencil p.eval (x - h) h)) / h
= (Polynomial.derivative p).eval x`. -/
theorem weno5LinearFlux_diff_poly {p : Polynomial ℝ} (hp : p.natDegree ≤ 5) (x : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    (weno5LinearFlux (weno5Stencil (fun y ↦ p.eval y) x h) -
        weno5LinearFlux (weno5Stencil (fun y ↦ p.eval y) (x - h) h)) / h =
      (Polynomial.derivative p).eval x := by
  have hp_eq : p = ∑ i ∈ Finset.range 6, C (p.coeff i) * X ^ i :=
    p.as_sum_range_C_mul_X_pow' (by omega)
  have hpeval : ∀ y : ℝ, p.eval y =
      p.coeff 0 + p.coeff 1 * y + p.coeff 2 * y ^ 2 + p.coeff 3 * y ^ 3 +
        p.coeff 4 * y ^ 4 + p.coeff 5 * y ^ 5 := fun y ↦ by
    conv_lhs => rw [hp_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring
  have hpderiv : (Polynomial.derivative p).eval x =
      p.coeff 1 + 2 * p.coeff 2 * x + 3 * p.coeff 3 * x ^ 2 +
        4 * p.coeff 4 * x ^ 3 + 5 * p.coeff 5 * x ^ 4 := by
    conv_lhs => rw [hp_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, map_add,
      derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, eval_add, eval_mul,
      eval_C, eval_pow, eval_X]
    norm_num; ring
  rw [hpderiv, weno5LinearFlux_def, weno5LinearFlux_def]
  simp only [weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three,
    weno5Stencil_four, hpeval]
  field_simp [hh]; ring

end Weno5Basic

/-! ### 3. Smoothness Indicators (Liu–Osher–Chan and Jiang–Shu) -/

section SmoothnessIndicators

/-- Liu–Osher–Chan smoothness indicator on substencil `k : Fin 3`. -/
noncomputable def weno5LocBeta (k : Fin 3) (v : Fin 5 → ℝ) : ℝ :=
  match k with
  | 0 => (1 / 2) * ((v 1 - v 0) ^ 2 + (v 2 - v 1) ^ 2) + (v 2 - 2 * v 1 + v 0) ^ 2
  | 1 => (1 / 2) * ((v 2 - v 1) ^ 2 + (v 3 - v 2) ^ 2) + (v 1 - 2 * v 2 + v 3) ^ 2
  | 2 => (1 / 2) * ((v 3 - v 2) ^ 2 + (v 4 - v 3) ^ 2) + (v 4 - 2 * v 3 + v 2) ^ 2

/-- Explicit match equation for `weno5LocBeta`. -/
theorem weno5LocBeta_def (k : Fin 3) (v : Fin 5 → ℝ) :
    weno5LocBeta k v = match k with
      | 0 => (1 / 2) * ((v 1 - v 0) ^ 2 + (v 2 - v 1) ^ 2) + (v 2 - 2 * v 1 + v 0) ^ 2
      | 1 => (1 / 2) * ((v 2 - v 1) ^ 2 + (v 3 - v 2) ^ 2) + (v 1 - 2 * v 2 + v 3) ^ 2
      | 2 => (1 / 2) * ((v 3 - v 2) ^ 2 + (v 4 - v 3) ^ 2) + (v 4 - 2 * v 3 + v 2) ^ 2 := by
  fin_cases k <;> rfl

/-- Left substencil Liu–Osher–Chan smoothness indicator `weno5LocBeta 0 v`. -/
@[simp, grind =] theorem weno5LocBeta_zero (v : Fin 5 → ℝ) :
    weno5LocBeta 0 v =
      (1 / 2) * ((v 1 - v 0) ^ 2 + (v 2 - v 1) ^ 2) + (v 2 - 2 * v 1 + v 0) ^ 2 := rfl

/-- Central substencil Liu–Osher–Chan smoothness indicator `weno5LocBeta 1 v`. -/
@[simp, grind =] theorem weno5LocBeta_one (v : Fin 5 → ℝ) :
    weno5LocBeta 1 v =
      (1 / 2) * ((v 2 - v 1) ^ 2 + (v 3 - v 2) ^ 2) + (v 1 - 2 * v 2 + v 3) ^ 2 := rfl

/-- Right substencil Liu–Osher–Chan smoothness indicator `weno5LocBeta 2 v`. -/
@[simp, grind =] theorem weno5LocBeta_two (v : Fin 5 → ℝ) :
    weno5LocBeta 2 v =
      (1 / 2) * ((v 3 - v 2) ^ 2 + (v 4 - v 3) ^ 2) + (v 4 - 2 * v 3 + v 2) ^ 2 := rfl

/-- Equivalence of `weno5LocBeta` with first- and second-order `undividedDiff`. -/
theorem weno5LocBeta_eq_undividedDiff (f : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    weno5LocBeta k ![f (i - 2), f (i - 1), f i, f (i + 1), f (i + 2)] =
      (1 / 2) * (undividedDiff f (i + (k : ℤ) - 2) 1 ^ 2 +
          undividedDiff f (i + (k : ℤ) - 1) 1 ^ 2) +
        undividedDiff f (i + (k : ℤ) - 2) 2 ^ 2 := by
  fin_cases k
  · simp only [weno5LocBeta, undividedDiff_one, undividedDiff_two, Nat.cast_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show i + 0 - 2 = i - 2 by omega, show i + 0 - 1 = i - 1 by omega,
      show i - 2 + 1 = i - 1 by omega, show i - 1 + 1 = i by omega,
      show i - 2 + 2 = i by omega]
  · simp only [weno5LocBeta, undividedDiff_one, undividedDiff_two, Nat.cast_one,
      Matrix.cons_val_one, Matrix.cons_val,
      show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega,
      show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega]; ring
  · simp only [weno5LocBeta, undividedDiff_one, undividedDiff_two, Nat.cast_ofNat,
      Matrix.cons_val, show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega,
      show i + 1 + 1 = i + 2 by omega]

/-- Nonnegativity of `weno5LocBeta`. -/
theorem weno5LocBeta_nonneg (k : Fin 3) (v : Fin 5 → ℝ) : 0 ≤ weno5LocBeta k v := by
  fin_cases k <;> simp only [weno5LocBeta] <;> positivity

/-- Vanishing of `weno5LocBeta` on constant stencils. -/
@[simp] theorem weno5LocBeta_const (k : Fin 3) (c : ℝ) :
    weno5LocBeta k (fun _ ↦ c) = 0 := by
  fin_cases k <;> simp only [weno5LocBeta] <;> ring

/-- Shift invariance of `weno5LocBeta`. -/
@[simp] theorem weno5LocBeta_add_const (k : Fin 3) (v : Fin 5 → ℝ) (c : ℝ) :
    weno5LocBeta k (fun j ↦ v j + c) = weno5LocBeta k v := by
  fin_cases k <;> simp only [weno5LocBeta] <;> ring

/-- Jiang–Shu fifth-order WENO quadratic smoothness indicator $\beta_k$ on substencil `k : Fin 3`.
-/
noncomputable def weno5JSBeta (k : Fin 3) (v : Fin 5 → ℝ) : ℝ :=
  match k with
  | 0 => (13 / 12) * (v 0 - 2 * v 1 + v 2) ^ 2 + (1 / 4) * (v 0 - 4 * v 1 + 3 * v 2) ^ 2
  | 1 => (13 / 12) * (v 1 - 2 * v 2 + v 3) ^ 2 + (1 / 4) * (v 3 - v 1) ^ 2
  | 2 => (13 / 12) * (v 2 - 2 * v 3 + v 4) ^ 2 + (1 / 4) * (3 * v 2 - 4 * v 3 + v 4) ^ 2

/-- Explicit match equation for `weno5JSBeta`. -/
theorem weno5JSBeta_def (k : Fin 3) (v : Fin 5 → ℝ) :
    weno5JSBeta k v = match k with
      | 0 => (13 / 12) * (v 0 - 2 * v 1 + v 2) ^ 2 + (1 / 4) * (v 0 - 4 * v 1 + 3 * v 2) ^ 2
      | 1 => (13 / 12) * (v 1 - 2 * v 2 + v 3) ^ 2 + (1 / 4) * (v 3 - v 1) ^ 2
      | 2 => (13 / 12) * (v 2 - 2 * v 3 + v 4) ^ 2 + (1 / 4) * (3 * v 2 - 4 * v 3 + v 4) ^ 2 := by
  fin_cases k <;> rfl

/-- Left substencil Jiang–Shu smoothness indicator `weno5JSBeta 0 v`. -/
@[simp, grind =] theorem weno5JSBeta_zero (v : Fin 5 → ℝ) :
    weno5JSBeta 0 v =
      (13 / 12) * (v 0 - 2 * v 1 + v 2) ^ 2 + (1 / 4) * (v 0 - 4 * v 1 + 3 * v 2) ^ 2 := rfl

/-- Central substencil Jiang–Shu smoothness indicator `weno5JSBeta 1 v`. -/
@[simp, grind =] theorem weno5JSBeta_one (v : Fin 5 → ℝ) :
    weno5JSBeta 1 v =
      (13 / 12) * (v 1 - 2 * v 2 + v 3) ^ 2 + (1 / 4) * (v 3 - v 1) ^ 2 := rfl

/-- Right substencil Jiang–Shu smoothness indicator `weno5JSBeta 2 v`. -/
@[simp, grind =] theorem weno5JSBeta_two (v : Fin 5 → ℝ) :
    weno5JSBeta 2 v =
      (13 / 12) * (v 2 - 2 * v 3 + v 4) ^ 2 + (1 / 4) * (3 * v 2 - 4 * v 3 + v 4) ^ 2 := rfl

/-- Exact Jiang–Shu $L^2$ integral identity: for every candidate stencil `k : Fin 3`,
`weno5JSBeta k v` equals $\int_{-1/2}^{1/2} (p_k'(\eta))^2\,d\eta +
\int_{-1/2}^{1/2} (p_k''(\eta))^2\,d\eta$ for `p_k = weno5SubPoly k v`. -/
theorem weno5JSBeta_eq_integral (k : Fin 3) (v : Fin 5 → ℝ) :
    weno5JSBeta k v =
      (∫ η in (-1 / 2 : ℝ)..(1 / 2), (Polynomial.derivative (weno5SubPoly k v)).eval η ^ 2) +
      (∫ η in (-1 / 2 : ℝ)..(1 / 2),
        (Polynomial.derivative (Polynomial.derivative (weno5SubPoly k v))).eval η ^ 2) := by
  fin_cases k
  · exact (integral_quadratic_js (-v 0 + 2 * v 1 + 23 * v 2) (v 0 - 4 * v 1 + 3 * v 2)
      (v 0 - 2 * v 1 + v 2)).symm
  · exact (integral_quadratic_js (-v 1 + 26 * v 2 - v 3) (v 3 - v 1)
      (v 1 - 2 * v 2 + v 3)).symm
  · have h := integral_quadratic_js (23 * v 2 + 2 * v 3 - v 4) (-3 * v 2 + 4 * v 3 - v 4)
      (v 2 - 2 * v 3 + v 4)
    change weno5JSBeta 2 v = _
    rw [weno5JSBeta_two, show (13 / 12 : ℝ) * (v 2 - 2 * v 3 + v 4) ^ 2 +
      (1 / 4) * (3 * v 2 - 4 * v 3 + v 4) ^ 2 = (13 / 12) * (v 2 - 2 * v 3 + v 4) ^ 2 +
      (1 / 4) * (-3 * v 2 + 4 * v 3 - v 4) ^ 2 by ring]
    exact h.symm

/-- Nonnegativity of `weno5JSBeta`. -/
theorem weno5JSBeta_nonneg (k : Fin 3) (v : Fin 5 → ℝ) : 0 ≤ weno5JSBeta k v := by
  fin_cases k <;> simp only [weno5JSBeta] <;> positivity

/-- Vanishing of `weno5JSBeta` on constant stencils. -/
@[simp] theorem weno5JSBeta_const (k : Fin 3) (c : ℝ) :
    weno5JSBeta k (fun _ ↦ c) = 0 := by
  fin_cases k <;> simp only [weno5JSBeta] <;> ring

/-- Shift invariance of `weno5JSBeta`. -/
@[simp] theorem weno5JSBeta_add_const (k : Fin 3) (v : Fin 5 → ℝ) (c : ℝ) :
    weno5JSBeta k (fun j ↦ v j + c) = weno5JSBeta k v := by
  fin_cases k <;> simp only [weno5JSBeta] <;> ring

/-- Mirror symmetry of `weno5JSBeta` under stencil reversal: reversing `v` swaps the left and right
indicators (`k = 0 ↔ k = 2`) and preserves the central indicator (`k = 1`). -/
theorem weno5JSBeta_rev (k : Fin 3) (v : Fin 5 → ℝ) :
    weno5JSBeta k (fun j ↦ v j.rev) = weno5JSBeta k.rev v := by
  fin_cases k <;> simp only [weno5JSBeta, Fin.rev] <;> norm_num <;> ring

/-- Quadratic homogeneity of `weno5JSBeta` under scalar multiplication. -/
theorem weno5JSBeta_smul (k : Fin 3) (a : ℝ) (v : Fin 5 → ℝ) :
    weno5JSBeta k (fun j ↦ a * v j) = a ^ 2 * weno5JSBeta k v := by
  fin_cases k <;> simp only [weno5JSBeta] <;> ring

/-- Affine uniformity of `weno5JSBeta`: all three Jiang–Shu indicators equal `b ^ 2` on the affine
stencil `![a - 2 * b, a - b, a, a + b, a + 2 * b]`. -/
theorem weno5JSBeta_affine (k : Fin 3) (a b : ℝ) :
    weno5JSBeta k ![a - 2 * b, a - b, a, a + b, a + 2 * b] = b ^ 2 := by
  fin_cases k <;> simp only [weno5JSBeta, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> ring

/-- Exact vanishing characterization of `weno5JSBeta 0 v`: vanishes iff `v 0 = v 2 ∧ v 1 = v 2`. -/
theorem weno5JSBeta_zero_eq_zero_iff (v : Fin 5 → ℝ) :
    weno5JSBeta 0 v = 0 ↔ v 0 = v 2 ∧ v 1 = v 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by rw [weno5JSBeta_zero, h0, h1]; ring⟩
  rw [weno5JSBeta_zero] at h
  have ha := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0 - 4 * v 1 + 3 * v 2)] :
    (v 0 - 2 * v 1 + v 2) ^ 2 = 0)
  have hb := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0 - 2 * v 1 + v 2)] :
    (v 0 - 4 * v 1 + 3 * v 2) ^ 2 = 0)
  exact ⟨by linarith, by linarith⟩

/-- Exact vanishing characterization of `weno5JSBeta 1 v`: vanishes iff `v 1 = v 2 ∧ v 3 = v 2`. -/
theorem weno5JSBeta_one_eq_zero_iff (v : Fin 5 → ℝ) :
    weno5JSBeta 1 v = 0 ↔ v 1 = v 2 ∧ v 3 = v 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h3⟩ ↦ by rw [weno5JSBeta_one, h1, h3]; ring⟩
  rw [weno5JSBeta_one] at h
  have ha := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 3 - v 1)] :
    (v 1 - 2 * v 2 + v 3) ^ 2 = 0)
  have hb := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 1 - 2 * v 2 + v 3)] :
    (v 3 - v 1) ^ 2 = 0)
  exact ⟨by linarith, by linarith⟩

/-- Exact vanishing characterization of `weno5JSBeta 2 v`: vanishes iff `v 3 = v 2 ∧ v 4 = v 2`. -/
theorem weno5JSBeta_two_eq_zero_iff (v : Fin 5 → ℝ) :
    weno5JSBeta 2 v = 0 ↔ v 3 = v 2 ∧ v 4 = v 2 := by
  have hrev := weno5JSBeta_rev 0 v
  change weno5JSBeta 0 (fun j ↦ v j.rev) = weno5JSBeta 2 v at hrev
  rw [← hrev, weno5JSBeta_zero_eq_zero_iff, and_comm]; rfl

/-- Exact vanishing characterization of the full Jiang–Shu indicator triple: all three indicators
vanish iff all five stencil entries equal `v 2`. -/
theorem weno5JSBeta_eq_zero_iff (v : Fin 5 → ℝ) :
    (∀ k : Fin 3, weno5JSBeta k v = 0) ↔ v 0 = v 2 ∧ v 1 = v 2 ∧ v 3 = v 2 ∧ v 4 = v 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h3, h4⟩ k ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := (weno5JSBeta_zero_eq_zero_iff v).mp (h 0)
    obtain ⟨h3, h4⟩ := (weno5JSBeta_two_eq_zero_iff v).mp (h 2)
    exact ⟨h0, h1, h3, h4⟩
  · have hv : v = fun _ ↦ v 2 := by ext j; fin_cases j <;> (first | assumption | rfl)
    rw [hv, weno5JSBeta_const]

end SmoothnessIndicators

/-! ### 4. Power-Weighted (WENO-JS / WENO-LOC), Nodal WENO-JS, and WENO-Z Nonlinear Weights -/

section NonlinearWeights

/-- Unnormalized power-weighted WENO5 weight $\alpha_k = d_k / (\varepsilon + \beta_k)^p$. -/
noncomputable def weno5PowerAlpha (ε : ℝ) (p : ℕ) (β : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  weno5LinearWeight k / (ε + β k) ^ p

/-- Normalized power-weighted WENO5 weight $\omega_k = \alpha_k / \sum_l \alpha_l$. -/
noncomputable def weno5PowerWeight (ε : ℝ) (p : ℕ) (β : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  weno5PowerAlpha ε p β k / ∑ l : Fin 3, weno5PowerAlpha ε p β l

/-- Defining formula for `weno5PowerAlpha`. -/
theorem weno5PowerAlpha_def (ε : ℝ) (p : ℕ) (β : Fin 3 → ℝ) (k : Fin 3) :
    weno5PowerAlpha ε p β k = weno5LinearWeight k / (ε + β k) ^ p := rfl

/-- Defining formula for `weno5PowerWeight`. -/
theorem weno5PowerWeight_def (ε : ℝ) (p : ℕ) (β : Fin 3 → ℝ) (k : Fin 3) :
    weno5PowerWeight ε p β k =
      weno5PowerAlpha ε p β k / ∑ l : Fin 3, weno5PowerAlpha ε p β l := rfl

/-- Positivity of `weno5PowerAlpha` whenever `0 < ε` and all `0 ≤ β l`. -/
theorem weno5PowerAlpha_pos {ε : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hβ : ∀ l, 0 ≤ β l) (k : Fin 3) : 0 < weno5PowerAlpha ε p β k := by
  rw [weno5PowerAlpha_def]
  exact div_pos (weno5LinearWeight_pos k) (pow_pos (add_pos_of_pos_of_nonneg hε (hβ k)) p)

/-- Positivity of `∑ l, weno5PowerAlpha ε p β l`. -/
theorem sum_weno5PowerAlpha_pos {ε : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hβ : ∀ l, 0 ≤ β l) : 0 < ∑ l : Fin 3, weno5PowerAlpha ε p β l :=
  Finset.sum_pos (fun l _ ↦ weno5PowerAlpha_pos hε hβ l) Finset.univ_nonempty

/-- Strict positivity of normalized power weights `weno5PowerWeight`. -/
theorem weno5PowerWeight_pos {ε : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hβ : ∀ l, 0 ≤ β l) (k : Fin 3) : 0 < weno5PowerWeight ε p β k :=
  div_pos (weno5PowerAlpha_pos hε hβ k) (sum_weno5PowerAlpha_pos hε hβ)

/-- Nonnegativity of normalized power weights `weno5PowerWeight`. -/
theorem weno5PowerWeight_nonneg {ε : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hβ : ∀ l, 0 ≤ β l) (k : Fin 3) : 0 ≤ weno5PowerWeight ε p β k :=
  (weno5PowerWeight_pos hε hβ k).le

/-- Partition of unity for `weno5PowerWeight`. -/
theorem sum_weno5PowerWeight_eq_one {ε : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hβ : ∀ l, 0 ≤ β l) : ∑ k : Fin 3, weno5PowerWeight ε p β k = 1 := by
  simp only [weno5PowerWeight_def, ← Finset.sum_div]
  exact div_self (sum_weno5PowerAlpha_pos hε hβ).ne'

/-- Strict upper bound `weno5PowerWeight ε p β k < 1`. -/
theorem weno5PowerWeight_lt_one {ε : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hβ : ∀ l, 0 ≤ β l) (k : Fin 3) : weno5PowerWeight ε p β k < 1 := by
  have hsum := sum_weno5PowerWeight_eq_one (p := p) hε hβ
  have hpos := fun l ↦ weno5PowerWeight_pos (p := p) hε hβ l
  rw [Fin.sum_univ_three] at hsum
  fin_cases k
  · exact (by linarith [hpos 1, hpos 2] : weno5PowerWeight ε p β 0 < 1)
  · exact (by linarith [hpos 0, hpos 2] : weno5PowerWeight ε p β 1 < 1)
  · exact (by linarith [hpos 0, hpos 1] : weno5PowerWeight ε p β 2 < 1)

/-- For `0 < ε` and nonnegative `β`, every normalized power weight lies strictly in `(0, 1)`. -/
theorem weno5PowerWeight_mem_Ioo {ε : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hβ : ∀ l, 0 ≤ β l) (k : Fin 3) : weno5PowerWeight ε p β k ∈ Set.Ioo 0 1 :=
  ⟨weno5PowerWeight_pos hε hβ k, weno5PowerWeight_lt_one hε hβ k⟩

/-- Whenever all three smoothness indicators coincide and `ε + β 0 ≠ 0`, `weno5PowerWeight`
recovers `weno5LinearWeight` without requiring positivity of `ε`. -/
theorem weno5PowerWeight_of_const_beta_of_ne_zero {ε : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hden : ε + β 0 ≠ 0) (hβ : ∀ k l, β k = β l) (k : Fin 3) :
    weno5PowerWeight ε p β k = weno5LinearWeight k := by
  have hβ0 : ∀ l, β l = β 0 := fun l ↦ hβ l 0
  rw [weno5PowerWeight_def]
  simp only [weno5PowerAlpha_def, hβ0, div_eq_mul_inv, ← Finset.sum_mul,
    sum_weno5LinearWeight_eq_one, one_mul]
  exact mul_div_cancel_right₀ (weno5LinearWeight k) (inv_ne_zero (pow_ne_zero p hden))

/-- Equal nonnegative smoothness indicators recover the ideal linear weights `weno5LinearWeight`. -/
theorem weno5PowerWeight_of_eq_beta {ε c : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hc : 0 ≤ c) (hβ : ∀ l, β l = c) (k : Fin 3) :
    weno5PowerWeight ε p β k = weno5LinearWeight k :=
  weno5PowerWeight_of_const_beta_of_ne_zero
    (by rw [hβ 0]; exact (add_pos_of_pos_of_nonneg hε hc).ne')
    (fun r s ↦ by rw [hβ r, hβ s]) k

/-- Left-biased quadratic Jiang–Shu WENO5 weight
$\omega_k^{\mathrm{JS}}(\varepsilon, v) = \omega_k(\varepsilon, 2, \beta^{\mathrm{JS}}(v))$. -/
noncomputable def weno5JSWeight (ε : ℝ) (v : Fin 5 → ℝ) (k : Fin 3) : ℝ :=
  weno5PowerWeight ε 2 (fun l ↦ weno5JSBeta l v) k

/-- Defining equation for `weno5JSWeight`. -/
theorem weno5JSWeight_def (ε : ℝ) (v : Fin 5 → ℝ) (k : Fin 3) :
    weno5JSWeight ε v k = weno5PowerWeight ε 2 (fun l ↦ weno5JSBeta l v) k := rfl

/-- Shift invariance of `weno5JSWeight` under adding a uniform constant `c` to `v`. -/
@[simp] theorem weno5JSWeight_add_const (ε : ℝ) (v : Fin 5 → ℝ) (c : ℝ) (k : Fin 3) :
    weno5JSWeight ε (fun j ↦ v j + c) k = weno5JSWeight ε v k := by
  simp only [weno5JSWeight_def, weno5JSBeta_add_const]

/-- Strict positivity of `weno5JSWeight` for `0 < ε`. -/
theorem weno5JSWeight_pos {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < weno5JSWeight ε v k :=
  weno5PowerWeight_pos hε (fun l ↦ weno5JSBeta_nonneg l v) k

/-- Nonnegativity of `weno5JSWeight` for `0 < ε`. -/
theorem weno5JSWeight_nonneg {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 ≤ weno5JSWeight ε v k :=
  (weno5JSWeight_pos hε v k).le

/-- Strict upper bound `weno5JSWeight ε v k < 1` for `0 < ε`. -/
theorem weno5JSWeight_lt_one {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ) (k : Fin 3) :
    weno5JSWeight ε v k < 1 :=
  weno5PowerWeight_lt_one hε (fun l ↦ weno5JSBeta_nonneg l v) k

/-- Strict `(0, 1)` simplex interior membership of `weno5JSWeight` for `0 < ε`. -/
theorem weno5JSWeight_mem_Ioo {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ) (k : Fin 3) :
    weno5JSWeight ε v k ∈ Set.Ioo 0 1 :=
  weno5PowerWeight_mem_Ioo hε (fun l ↦ weno5JSBeta_nonneg l v) k

/-- Partition of unity for `weno5JSWeight` when `0 < ε`. -/
theorem sum_weno5JSWeight_eq_one {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ) :
    ∑ k : Fin 3, weno5JSWeight ε v k = 1 :=
  sum_weno5PowerWeight_eq_one hε (fun l ↦ weno5JSBeta_nonneg l v)

/-- On any constant stencil with `0 < ε`, `weno5JSWeight` recovers `weno5LinearWeight`. -/
@[simp] theorem weno5JSWeight_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) (k : Fin 3) :
    weno5JSWeight ε (fun _ ↦ c) k = weno5LinearWeight k :=
  weno5PowerWeight_of_eq_beta hε le_rfl (fun l ↦ weno5JSBeta_const l c) k

/-- On any affine stencil `![a - 2 * b, a - b, a, a + b, a + 2 * b]` with `0 < ε`,
`weno5JSWeight` recovers `weno5LinearWeight`. -/
theorem weno5JSWeight_affine {ε : ℝ} (hε : 0 < ε) (a b : ℝ) (k : Fin 3) :
    weno5JSWeight ε ![a - 2 * b, a - b, a, a + b, a + 2 * b] k = weno5LinearWeight k :=
  weno5PowerWeight_of_eq_beta hε (sq_nonneg b) (fun l ↦ weno5JSBeta_affine l a b) k

/-- Left-biased (`+`) nonlinear fifth-order Jiang–Shu WENO interface reconstruction
`weno5Recon (weno5JSWeight ε v) v`. -/
noncomputable def weno5ReconPos (ε : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  weno5Recon (weno5JSWeight ε v) v

/-- Right-biased (`-`) nonlinear fifth-order Jiang–Shu WENO interface reconstruction obtained by
stencil reversal `j ↦ v j.rev`. -/
noncomputable def weno5ReconNeg (ε : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  weno5ReconPos ε (fun j ↦ v j.rev)

/-- Defining equation for `weno5ReconPos`. -/
theorem weno5ReconPos_def (ε : ℝ) (v : Fin 5 → ℝ) :
    weno5ReconPos ε v = weno5Recon (weno5JSWeight ε v) v := rfl

/-- Defining mirror equation for `weno5ReconNeg`. -/
theorem weno5ReconNeg_def (ε : ℝ) (v : Fin 5 → ℝ) :
    weno5ReconNeg ε v = weno5ReconPos ε (fun j ↦ v j.rev) := rfl

/-- Constant reproduction of `weno5ReconPos` for `0 < ε`. -/
@[simp] theorem weno5ReconPos_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno5ReconPos ε (fun _ ↦ c) = c :=
  weno5Recon_const (sum_weno5JSWeight_eq_one hε _) c

/-- Constant reproduction of `weno5ReconNeg` for `0 < ε`. -/
@[simp] theorem weno5ReconNeg_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno5ReconNeg ε (fun _ ↦ c) = c :=
  weno5ReconPos_const hε c

/-- Shift equivariance of `weno5ReconPos` for `0 < ε`. -/
theorem weno5ReconPos_add_const {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ) (c : ℝ) :
    weno5ReconPos ε (fun j ↦ v j + c) = weno5ReconPos ε v + c := by
  rw [weno5ReconPos_def, show weno5JSWeight ε (fun j ↦ v j + c) = weno5JSWeight ε v from
    funext (weno5JSWeight_add_const ε v c), weno5Recon_add_const (sum_weno5JSWeight_eq_one hε v),
    ← weno5ReconPos_def]

/-- Shift equivariance of `weno5ReconNeg` for `0 < ε`. -/
theorem weno5ReconNeg_add_const {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ) (c : ℝ) :
    weno5ReconNeg ε (fun j ↦ v j + c) = weno5ReconNeg ε v + c :=
  weno5ReconPos_add_const hε (fun j ↦ v j.rev) c

/-- Affine exactness of `weno5ReconPos` for `0 < ε`: reconstructs `a + b / 2`. -/
theorem weno5ReconPos_affine {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    weno5ReconPos ε ![a - 2 * b, a - b, a, a + b, a + 2 * b] = a + b / 2 :=
  weno5Recon_affine (sum_weno5JSWeight_eq_one hε _) a b

/-- Affine exactness of `weno5ReconNeg` for `0 < ε`: reconstructs `a - b / 2`. -/
theorem weno5ReconNeg_affine {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    weno5ReconNeg ε ![a - 2 * b, a - b, a, a + b, a + 2 * b] = a - b / 2 := by
  rw [weno5ReconNeg_def]
  have hrev : (fun j : Fin 5 ↦ (![a - 2 * b, a - b, a, a + b, a + 2 * b] : Fin 5 → ℝ) j.rev) =
      ![a - 2 * (-b), a - (-b), a, a + (-b), a + 2 * (-b)] := by
    ext j; fin_cases j <;> simp [Fin.rev] <;> ring
  rw [hrev, weno5ReconPos_affine hε a (-b)]; ring

/-- Sharp `(10 / 3) * M` amplitude bound for `weno5ReconPos` (`0 < ε`) when all inputs satisfy
`|v j| ≤ M`. -/
theorem abs_weno5ReconPos_le {ε : ℝ} {v : Fin 5 → ℝ} {M : ℝ}
    (hε : 0 < ε) (hv : ∀ j : Fin 5, |v j| ≤ M) :
    |weno5ReconPos ε v| ≤ (10 / 3) * M :=
  abs_weno5Recon_le (weno5JSWeight_nonneg hε v) (sum_weno5JSWeight_eq_one hε v) hv

/-- Sharp `(10 / 3) * M` amplitude bound for `weno5ReconNeg` (`0 < ε`) when all inputs satisfy
`|v j| ≤ M`. -/
theorem abs_weno5ReconNeg_le {ε : ℝ} {v : Fin 5 → ℝ} {M : ℝ}
    (hε : 0 < ε) (hv : ∀ j : Fin 5, |v j| ≤ M) :
    |weno5ReconNeg ε v| ≤ (10 / 3) * M :=
  abs_weno5ReconPos_le hε fun j ↦ hv j.rev

/-- Composition smoothness rule for `weno5ReconPos`: for `0 < ε`, composing `weno5ReconPos ε` with
any `Fin 5`-tuple of `ContDiff ℝ n` maps preserves `ContDiff ℝ n` regularity (including `n = ⊤`). -/
theorem contDiff_weno5ReconPos_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {ε : ℝ} (hε : 0 < ε) {g : E → Fin 5 → ℝ}
    (hg : ∀ j : Fin 5, ContDiff ℝ n (fun x ↦ g x j)) :
    ContDiff ℝ n (fun x ↦ weno5ReconPos ε (g x)) := by
  have hβ : ∀ k : Fin 3, ContDiff ℝ n (fun x ↦ weno5JSBeta k (g x)) := fun k ↦ by
    fin_cases k
    · exact (contDiff_const.mul
        ((((hg 0).sub (contDiff_const.mul (hg 1))).add (hg 2)).pow 2)).add
        (contDiff_const.mul
          ((((hg 0).sub (contDiff_const.mul (hg 1))).add (contDiff_const.mul (hg 2))).pow 2))
    · exact (contDiff_const.mul
        ((((hg 1).sub (contDiff_const.mul (hg 2))).add (hg 3)).pow 2)).add
        (contDiff_const.mul (((hg 3).sub (hg 1)).pow 2))
    · exact (contDiff_const.mul
        ((((hg 2).sub (contDiff_const.mul (hg 3))).add (hg 4)).pow 2)).add
        (contDiff_const.mul
          ((((contDiff_const.mul (hg 2)).sub (contDiff_const.mul (hg 3))).add (hg 4)).pow 2))
  have hα : ∀ k : Fin 3,
      ContDiff ℝ n (fun x ↦ weno5PowerAlpha ε 2 (fun l ↦ weno5JSBeta l (g x)) k) := fun k ↦
    contDiff_const.div ((contDiff_const.add (hβ k)).pow 2) fun x ↦
      pow_ne_zero 2 (add_pos_of_pos_of_nonneg hε (weno5JSBeta_nonneg k (g x))).ne'
  have hsum : ContDiff ℝ n
      (fun x ↦ ∑ l : Fin 3, weno5PowerAlpha ε 2 (fun m ↦ weno5JSBeta m (g x)) l) :=
    ContDiff.sum fun l _ ↦ hα l
  have hw : ∀ k : Fin 3, ContDiff ℝ n (fun x ↦ weno5JSWeight ε (g x) k) := fun k ↦
    (hα k).div hsum fun x ↦ (sum_weno5PowerAlpha_pos hε (fun l ↦ weno5JSBeta_nonneg l (g x))).ne'
  have hq : ∀ k : Fin 3, ContDiff ℝ n (fun x ↦ weno5FluxCand k (g x)) := fun k ↦ by
    fin_cases k
    · exact ((((contDiff_const.mul (hg 0)).sub (contDiff_const.mul (hg 1))).add
        (contDiff_const.mul (hg 2)))).div_const 6
    · exact (((hg 1).neg.add (contDiff_const.mul (hg 2))).add
        (contDiff_const.mul (hg 3))).div_const 6
    · exact (((contDiff_const.mul (hg 2)).add (contDiff_const.mul (hg 3))).sub
        (hg 4)).div_const 6
  simp_rw [weno5ReconPos_def, weno5Recon_def]
  exact ContDiff.sum fun k _ ↦ (hw k).mul (hq k)

/-- Composition smoothness rule for `weno5ReconNeg` when `0 < ε`. -/
theorem contDiff_weno5ReconNeg_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {ε : ℝ} (hε : 0 < ε) {g : E → Fin 5 → ℝ}
    (hg : ∀ j : Fin 5, ContDiff ℝ n (fun x ↦ g x j)) :
    ContDiff ℝ n (fun x ↦ weno5ReconNeg ε (g x)) :=
  contDiff_weno5ReconPos_comp hε fun j ↦ hg j.rev

/-- For `0 < ε`, the left-biased nonlinear reconstruction `weno5ReconPos ε : (Fin 5 → ℝ) → ℝ` is
`ContDiff ℝ ⊤`. -/
theorem contDiff_weno5ReconPos {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ⊤ (weno5ReconPos ε) :=
  contDiff_weno5ReconPos_comp hε fun j ↦ contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) j

/-- For `0 < ε`, the right-biased nonlinear reconstruction `weno5ReconNeg ε : (Fin 5 → ℝ) → ℝ` is
`ContDiff ℝ ⊤`. -/
theorem contDiff_weno5ReconNeg {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ⊤ (weno5ReconNeg ε) :=
  contDiff_weno5ReconNeg_comp hε fun j ↦ contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) j

/-- Unnormalized WENO-Z weight $\alpha_k^Z = d_k \bigl(1 + (\tau / (\beta_k + \varepsilon))^p\bigr)$
with global smoothness indicator $\tau$ and exponent $p \in \mathbb{N}$. -/
noncomputable def weno5ZAlpha (ε τ : ℝ) (p : ℕ) (β : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  weno5LinearWeight k * (1 + (τ / (β k + ε)) ^ p)

/-- Normalized WENO-Z weight $\omega_k^Z = \alpha_k^Z / \sum_l \alpha_l^Z$. -/
noncomputable def weno5ZWeight (ε τ : ℝ) (p : ℕ) (β : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  weno5ZAlpha ε τ p β k / ∑ l : Fin 3, weno5ZAlpha ε τ p β l

/-- Defining formula for `weno5ZAlpha`. -/
theorem weno5ZAlpha_def (ε τ : ℝ) (p : ℕ) (β : Fin 3 → ℝ) (k : Fin 3) :
    weno5ZAlpha ε τ p β k = weno5LinearWeight k * (1 + (τ / (β k + ε)) ^ p) := rfl

/-- Defining formula for `weno5ZWeight`. -/
theorem weno5ZWeight_def (ε τ : ℝ) (p : ℕ) (β : Fin 3 → ℝ) (k : Fin 3) :
    weno5ZWeight ε τ p β k =
      weno5ZAlpha ε τ p β k / ∑ l : Fin 3, weno5ZAlpha ε τ p β l := rfl

/-- Positivity of `weno5ZAlpha` whenever `0 < ε`, `0 ≤ τ`, and all `0 ≤ β l`. -/
theorem weno5ZAlpha_pos {ε τ : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hβ : ∀ l, 0 ≤ β l) (k : Fin 3) : 0 < weno5ZAlpha ε τ p β k := by
  rw [weno5ZAlpha_def]
  have hr : 0 ≤ (τ / (β k + ε)) ^ p := pow_nonneg (div_nonneg hτ (by linarith [hβ k])) p
  exact mul_pos (weno5LinearWeight_pos k) (by linarith)

/-- Lower bound `1 ≤ ∑ l, weno5ZAlpha ε τ p β l`. -/
theorem one_le_sum_weno5ZAlpha {ε τ : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hβ : ∀ l, 0 ≤ β l) : 1 ≤ ∑ l : Fin 3, weno5ZAlpha ε τ p β l := by
  have hle : ∀ l : Fin 3, weno5LinearWeight l ≤ weno5ZAlpha ε τ p β l := fun l ↦ by
    rw [weno5ZAlpha_def]
    have hr : 0 ≤ (τ / (β l + ε)) ^ p := pow_nonneg (div_nonneg hτ (by linarith [hβ l])) p
    nlinarith [weno5LinearWeight_pos l]
  calc (1 : ℝ) = ∑ l : Fin 3, weno5LinearWeight l := sum_weno5LinearWeight_eq_one.symm
    _ ≤ ∑ l : Fin 3, weno5ZAlpha ε τ p β l := Finset.sum_le_sum fun l _ ↦ hle l

/-- Strict positivity of normalized WENO-Z weights `weno5ZWeight`. -/
theorem weno5ZWeight_pos {ε τ : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hβ : ∀ l, 0 ≤ β l) (k : Fin 3) : 0 < weno5ZWeight ε τ p β k :=
  div_pos (weno5ZAlpha_pos hε hτ hβ k)
    (lt_of_lt_of_le zero_lt_one (one_le_sum_weno5ZAlpha hε hτ hβ))

/-- Partition of unity for `weno5ZWeight`. -/
theorem sum_weno5ZWeight_eq_one {ε τ : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hβ : ∀ l, 0 ≤ β l) : ∑ k : Fin 3, weno5ZWeight ε τ p β k = 1 := by
  simp only [weno5ZWeight_def, ← Finset.sum_div]
  exact div_self (lt_of_lt_of_le zero_lt_one (one_le_sum_weno5ZAlpha hε hτ hβ)).ne'

/-- Strict upper bound `weno5ZWeight ε τ p β k < 1`. -/
theorem weno5ZWeight_lt_one {ε τ : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hβ : ∀ l, 0 ≤ β l) (k : Fin 3) : weno5ZWeight ε τ p β k < 1 := by
  have hsum := sum_weno5ZWeight_eq_one (p := p) hε hτ hβ
  have hpos := fun l ↦ weno5ZWeight_pos (p := p) hε hτ hβ l
  rw [Fin.sum_univ_three] at hsum
  fin_cases k
  · exact (by linarith [hpos 1, hpos 2] : weno5ZWeight ε τ p β 0 < 1)
  · exact (by linarith [hpos 0, hpos 2] : weno5ZWeight ε τ p β 1 < 1)
  · exact (by linarith [hpos 0, hpos 1] : weno5ZWeight ε τ p β 2 < 1)

/-- When `τ = 0` and `1 ≤ p`, `weno5ZWeight` recovers `weno5LinearWeight`. -/
theorem weno5ZWeight_zero_tau {ε : ℝ} {p : ℕ} (hp : 1 ≤ p) (β : Fin 3 → ℝ) (k : Fin 3) :
    weno5ZWeight ε 0 p β k = weno5LinearWeight k := by
  have hp0 : p ≠ 0 := by omega
  simp only [weno5ZWeight_def, weno5ZAlpha_def, zero_div, zero_pow hp0, add_zero, mul_one,
    sum_weno5LinearWeight_eq_one, div_one]

/-- Equal smoothness indicators recover `weno5LinearWeight` for `weno5ZWeight`. -/
theorem weno5ZWeight_of_eq_beta {ε τ c : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hβ : ∀ l, β l = c) (k : Fin 3) :
    weno5ZWeight ε τ p β k = weno5LinearWeight k := by
  have hfac : 0 < 1 + (τ / (c + ε)) ^ p := by
    have : 0 ≤ (τ / (c + ε)) ^ p := pow_nonneg (div_nonneg hτ (by linarith)) p
    linarith
  rw [weno5ZWeight_def]
  simp only [weno5ZAlpha_def, hβ, ← Finset.sum_mul, sum_weno5LinearWeight_eq_one, one_mul]
  field_simp [hfac.ne']

/-- Exact deviation identity for `weno5ZWeight`:
`ω_k^Z - d_k = d_k * ((τ/(β_k+ε))^p - ∑_l d_l (τ/(β_l+ε))^p) / (1 + ∑_l d_l (τ/(β_l+ε))^p)`. -/
theorem weno5ZWeight_sub_linear {ε τ : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hβ : ∀ l, 0 ≤ β l) (k : Fin 3) :
    weno5ZWeight ε τ p β k - weno5LinearWeight k =
      weno5LinearWeight k *
        ((τ / (β k + ε)) ^ p - ∑ l : Fin 3, weno5LinearWeight l * (τ / (β l + ε)) ^ p) /
        (1 + ∑ l : Fin 3, weno5LinearWeight l * (τ / (β l + ε)) ^ p) := by
  have hsum : ∑ l : Fin 3, weno5ZAlpha ε τ p β l =
      1 + ∑ l : Fin 3, weno5LinearWeight l * (τ / (β l + ε)) ^ p := by
    simp only [weno5ZAlpha_def, mul_add, mul_one, Finset.sum_add_distrib,
      sum_weno5LinearWeight_eq_one]
  have hpos : 0 < 1 + ∑ l : Fin 3, weno5LinearWeight l * (τ / (β l + ε)) ^ p := by
    rw [← hsum]
    exact lt_of_lt_of_le zero_lt_one (one_le_sum_weno5ZAlpha hε hτ hβ)
  rw [weno5ZWeight_def, hsum, weno5ZAlpha_def]
  field_simp [hpos.ne']; ring

/-- Sharp perturbation bound for `weno5ZWeight`: if `0 ≤ M ≤ β l` for all `l : Fin 3`, then
`|weno5ZWeight ε τ p β k - weno5LinearWeight k| ≤ weno5LinearWeight k * (τ / (M + ε)) ^ p`. -/
theorem abs_weno5ZWeight_sub_linear_le_of_le {ε τ M : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hβ : ∀ l, M ≤ β l) (k : Fin 3) :
    |weno5ZWeight ε τ p β k - weno5LinearWeight k| ≤
      weno5LinearWeight k * (τ / (M + ε)) ^ p := by
  have hβ0 : ∀ l, 0 ≤ β l := fun l ↦ le_trans hM (hβ l)
  rw [weno5ZWeight_sub_linear hε hτ hβ0 k]
  set r : Fin 3 → ℝ := fun l ↦ (τ / (β l + ε)) ^ p
  set B : ℝ := (τ / (M + ε)) ^ p
  have hr_nonneg : ∀ l, 0 ≤ r l := fun l ↦ pow_nonneg (div_nonneg hτ (by linarith [hβ0 l])) p
  have hr_le : ∀ l, r l ≤ B := fun l ↦ pow_le_pow_left₀ (div_nonneg hτ (by linarith [hβ0 l]))
    (div_le_div_of_nonneg_left hτ (by linarith) (by linarith [hβ l])) p
  have havg_nonneg : 0 ≤ ∑ l : Fin 3, weno5LinearWeight l * r l :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (weno5LinearWeight_nonneg l) (hr_nonneg l)
  have havg_le : ∑ l : Fin 3, weno5LinearWeight l * r l ≤ B := by
    calc ∑ l : Fin 3, weno5LinearWeight l * r l
        ≤ ∑ l : Fin 3, weno5LinearWeight l * B :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hr_le l)
            (weno5LinearWeight_nonneg l)
      _ = B := by rw [← Finset.sum_mul, sum_weno5LinearWeight_eq_one, one_mul]
  have hdiff : |r k - ∑ l : Fin 3, weno5LinearWeight l * r l| ≤ B :=
    abs_sub_le_iff.mpr ⟨by linarith [hr_le k, havg_nonneg], by linarith [hr_nonneg k, havg_le]⟩
  have hden_ge : 1 ≤ 1 + ∑ l : Fin 3, weno5LinearWeight l * r l := by linarith
  have hden_pos : 0 < 1 + ∑ l : Fin 3, weno5LinearWeight l * r l := by linarith
  rw [abs_div, abs_mul, abs_of_pos (weno5LinearWeight_pos k), abs_of_pos hden_pos]
  calc weno5LinearWeight k * |r k - ∑ l : Fin 3, weno5LinearWeight l * r l| /
        (1 + ∑ l : Fin 3, weno5LinearWeight l * r l)
      ≤ weno5LinearWeight k * |r k - ∑ l : Fin 3, weno5LinearWeight l * r l| / 1 :=
        div_le_div_of_nonneg_left (mul_nonneg (weno5LinearWeight_nonneg k) (abs_nonneg _))
          zero_lt_one hden_ge
    _ ≤ weno5LinearWeight k * B := by
        rw [div_one]; exact mul_le_mul_of_nonneg_left hdiff (weno5LinearWeight_nonneg k)

/-- Exact ratio of two unnormalized WENO-Z weights. -/
theorem weno5ZAlpha_div_weno5ZAlpha {ε τ : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hβ : ∀ l, 0 ≤ β l) (k l : Fin 3) :
    weno5ZAlpha ε τ p β k / weno5ZAlpha ε τ p β l =
      (weno5LinearWeight k / weno5LinearWeight l) *
        ((1 + (τ / (β k + ε)) ^ p) / (1 + (τ / (β l + ε)) ^ p)) := by
  have hpos := weno5ZAlpha_pos (p := p) hε hτ hβ l
  have hdl := weno5LinearWeight_pos l
  have hrl : 0 < 1 + (τ / (β l + ε)) ^ p := by
    have : 0 ≤ (τ / (β l + ε)) ^ p := pow_nonneg (div_nonneg hτ (by linarith [hβ l])) p
    linarith
  rw [weno5ZAlpha_def, weno5ZAlpha_def]
  field_simp [hpos.ne', hdl.ne', hrl.ne']

/-- Discontinuity suppression bound: for any two candidate stencils `k, l : Fin 3`,
`weno5ZWeight ε τ p β k ≤ weno5ZAlpha ε τ p β k / weno5ZAlpha ε τ p β l`. -/
theorem weno5ZWeight_le_div {ε τ : ℝ} {p : ℕ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hβ : ∀ j, 0 ≤ β j) (k l : Fin 3) :
    weno5ZWeight ε τ p β k ≤ weno5ZAlpha ε τ p β k / weno5ZAlpha ε τ p β l := by
  rw [weno5ZWeight_def]
  have hle : weno5ZAlpha ε τ p β l ≤ ∑ j : Fin 3, weno5ZAlpha ε τ p β j :=
    Finset.single_le_sum (fun j _ ↦ (weno5ZAlpha_pos hε hτ hβ j).le) (Finset.mem_univ l)
  exact div_le_div_of_nonneg_left (weno5ZAlpha_pos hε hτ hβ k).le
    (weno5ZAlpha_pos hε hτ hβ l) hle

end NonlinearWeights

/-! ### 5. Discontinuity Stencil-Suppression Witnesses -/

section DiscontinuityWitnesses

/-- Smooth left Jiang–Shu indicator vanishes on the unit-step stencil `![0, 0, 0, 1, 1]`. -/
theorem weno5JSBeta_step_zero : weno5JSBeta 0 ![0, 0, 0, 1, 1] = 0 := by
  rw [weno5JSBeta_zero]; norm_num

/-- Central Jiang–Shu indicator across the unit-step stencil `![0, 0, 0, 1, 1]` equals `4 / 3`. -/
theorem weno5JSBeta_step_one : weno5JSBeta 1 ![0, 0, 0, 1, 1] = 4 / 3 := by
  rw [weno5JSBeta_one]; norm_num

/-- Right Jiang–Shu indicator across the unit-step stencil `![0, 0, 0, 1, 1]` equals `10 / 3`. -/
theorem weno5JSBeta_step_two : weno5JSBeta 2 ![0, 0, 0, 1, 1] = 10 / 3 := by
  rw [weno5JSBeta_two]; norm_num

/-- Right Jiang–Shu indicator on the shifted unit-step stencil `![0, 0, 0, 0, 1]` equals `4 / 3`. -/
theorem weno5JSBeta_single_step_two : weno5JSBeta 2 ![0, 0, 0, 0, 1] = 4 / 3 := by
  rw [weno5JSBeta_two]; norm_num

/-- Discontinuity weight concentration on `![0, 0, 0, 1, 1]` at `ε = 1 / 1000`: the smooth left
substencil receives Jiang–Shu nonlinear weight strictly exceeding `999 / 1000`. -/
theorem weno5JSWeight_step_zero_gt :
    (999 / 1000 : ℝ) < weno5JSWeight (1 / 1000) ![0, 0, 0, 1, 1] 0 := by
  rw [weno5JSWeight_def, weno5PowerWeight_def, Fin.sum_univ_three]
  simp only [weno5PowerAlpha_def, weno5LinearWeight_zero, weno5LinearWeight_one,
    weno5LinearWeight_two, weno5JSBeta_step_zero, weno5JSBeta_step_one, weno5JSBeta_step_two]
  norm_num

/-- Strict separation of the nonlinear Jiang–Shu WENO5 reconstruction from the oscillatory optimal
fifth-order linear flux across `![0, 0, 0, 1, 1]` at `ε = 1 / 1000`. -/
theorem weno5ReconPos_step_ne_linear :
    weno5ReconPos (1 / 1000) ![0, 0, 0, 1, 1] ≠ weno5LinearFlux ![0, 0, 0, 1, 1] := by
  rw [weno5ReconPos_def, weno5Recon_def, Fin.sum_univ_three, weno5LinearFlux_def]
  simp only [weno5JSWeight_def, weno5PowerWeight_def, Fin.sum_univ_three, weno5PowerAlpha_def,
    weno5LinearWeight_zero, weno5LinearWeight_one, weno5LinearWeight_two, weno5JSBeta_step_zero,
    weno5JSBeta_step_one, weno5JSBeta_step_two, weno5FluxCand_zero, weno5FluxCand_one,
    weno5FluxCand_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end DiscontinuityWitnesses

end NumericalAnalysis
