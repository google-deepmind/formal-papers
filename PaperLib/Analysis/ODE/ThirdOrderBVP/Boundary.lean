/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Third-Order Linear Boundary Functionals, Non-Resonance, and Boundary Polynomials

Domain-agnostic algebraic and calculus infrastructure for general two-point linear boundary
conditions on `[0, a]` of the form
`B[u] = α₀ u(0) + β₀ u'(0) + γ₀ u''(0) + α₁ u(a) + β₁ u'(a) + γ₁ u''(a)`.

## Main declarations

* `ODE.ThirdOrderBVP.BoundaryFunctional`, `ODE.ThirdOrderBVP.BoundaryFunctional.atZero`,
  `ODE.ThirdOrderBVP.BoundaryFunctional.atRight`: six-coefficient linear boundary functional
  carrier and endpoint constructors.
* `ODE.ThirdOrderBVP.BoundaryFunctional.evalOn`,
  `ODE.ThirdOrderBVP.BoundaryFunctional.evalWithin`: whole-line and `[0, a]`-intrinsic evaluations,
  equivalence for `C³` functions on `0 < a`, congruence on `[0, a]`, and linear closure.
* `ODE.ThirdOrderBVP.quadBasis`, `ODE.ThirdOrderBVP.collocationMatrix`,
  `ODE.ThirdOrderBVP.coeffMatrix`, `ODE.ThirdOrderBVP.IsNonresonant`: quadratic polynomial basis,
  `3 × 3` collocation matrix, `3 × 6` coefficient matrix, full-rank criterion, and kernel
  triviality equivalence.
* `ODE.ThirdOrderBVP.dualBasis`, `ODE.ThirdOrderBVP.boundaryPoly`,
  `ODE.ThirdOrderBVP.eqOn_zero_of_iteratedDerivWithin_three_eq_zero`: dual quadratic basis,
  inhomogeneous boundary-data quadratic interpolant, and uniqueness for the homogeneous third-order
  problem `u''' = 0` on `[0, a]`.
* `ODE.ThirdOrderBVP.mixedDirichletNeumannBC`,
  `ODE.ThirdOrderBVP.isNonresonant_mixedDirichletNeumannBC`,
  `ODE.ThirdOrderBVP.resonantRankThreeBC`,
  `ODE.ThirdOrderBVP.rank_resonantRankThreeBC_and_not_isNonresonant`: non-resonant and
  rank-3 resonant concrete boundary-condition witnesses on `[0, 1]`.

## References

* Dang Quang A, Dang Quang Long, *A unified approach to study the existence and numerical
  solution of functional differential equation*, arXiv:2101.09519 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace ODE.ThirdOrderBVP

open Set

/-! ### 1. Boundary Functionals and Endpoint Constructors -/

/-- Six-coefficient linear boundary functional on `[0, a]`:
`B[u] = α₀ u(0) + β₀ u'(0) + γ₀ u''(0) + α₁ u(a) + β₁ u'(a) + γ₁ u''(a)`. -/
@[ext]
structure BoundaryFunctional where
  /-- Coefficient of `u(0)`. -/
  α₀ : ℝ
  /-- Coefficient of `u'(0)`. -/
  β₀ : ℝ
  /-- Coefficient of `u''(0)`. -/
  γ₀ : ℝ
  /-- Coefficient of `u(a)`. -/
  α₁ : ℝ
  /-- Coefficient of `u'(a)`. -/
  β₁ : ℝ
  /-- Coefficient of `u''(a)`. -/
  γ₁ : ℝ

namespace BoundaryFunctional

/-- Left-endpoint boundary functional `α u(0) + β u'(0) + γ u''(0)`. -/
def atZero (α β γ : ℝ) : BoundaryFunctional :=
  ⟨α, β, γ, 0, 0, 0⟩

/-- Definitional formula for `BoundaryFunctional.atZero`. -/
lemma atZero_def (α β γ : ℝ) : atZero α β γ = ⟨α, β, γ, 0, 0, 0⟩ := rfl

/-- Left `u(0)` coefficient of `BoundaryFunctional.atZero`. -/
@[simp, grind =] lemma atZero_α₀ (α β γ : ℝ) : (atZero α β γ).α₀ = α := rfl

/-- Left `u'(0)` coefficient of `BoundaryFunctional.atZero`. -/
@[simp, grind =] lemma atZero_β₀ (α β γ : ℝ) : (atZero α β γ).β₀ = β := rfl

/-- Left `u''(0)` coefficient of `BoundaryFunctional.atZero`. -/
@[simp, grind =] lemma atZero_γ₀ (α β γ : ℝ) : (atZero α β γ).γ₀ = γ := rfl

/-- Right `u(a)` coefficient of `BoundaryFunctional.atZero`. -/
@[simp, grind =] lemma atZero_α₁ (α β γ : ℝ) : (atZero α β γ).α₁ = 0 := rfl

/-- Right `u'(a)` coefficient of `BoundaryFunctional.atZero`. -/
@[simp, grind =] lemma atZero_β₁ (α β γ : ℝ) : (atZero α β γ).β₁ = 0 := rfl

/-- Right `u''(a)` coefficient of `BoundaryFunctional.atZero`. -/
@[simp, grind =] lemma atZero_γ₁ (α β γ : ℝ) : (atZero α β γ).γ₁ = 0 := rfl

/-- Right-endpoint boundary functional `α u(a) + β u'(a) + γ u''(a)`. -/
def atRight (α β γ : ℝ) : BoundaryFunctional :=
  ⟨0, 0, 0, α, β, γ⟩

/-- Definitional formula for `BoundaryFunctional.atRight`. -/
lemma atRight_def (α β γ : ℝ) : atRight α β γ = ⟨0, 0, 0, α, β, γ⟩ := rfl

/-- Left `u(0)` coefficient of `BoundaryFunctional.atRight`. -/
@[simp, grind =] lemma atRight_α₀ (α β γ : ℝ) : (atRight α β γ).α₀ = 0 := rfl

/-- Left `u'(0)` coefficient of `BoundaryFunctional.atRight`. -/
@[simp, grind =] lemma atRight_β₀ (α β γ : ℝ) : (atRight α β γ).β₀ = 0 := rfl

/-- Left `u''(0)` coefficient of `BoundaryFunctional.atRight`. -/
@[simp, grind =] lemma atRight_γ₀ (α β γ : ℝ) : (atRight α β γ).γ₀ = 0 := rfl

/-- Right `u(a)` coefficient of `BoundaryFunctional.atRight`. -/
@[simp, grind =] lemma atRight_α₁ (α β γ : ℝ) : (atRight α β γ).α₁ = α := rfl

/-- Right `u'(a)` coefficient of `BoundaryFunctional.atRight`. -/
@[simp, grind =] lemma atRight_β₁ (α β γ : ℝ) : (atRight α β γ).β₁ = β := rfl

/-- Right `u''(a)` coefficient of `BoundaryFunctional.atRight`. -/
@[simp, grind =] lemma atRight_γ₁ (α β γ : ℝ) : (atRight α β γ).γ₁ = γ := rfl

/-! ### 2. Evaluation Maps `evalOn` and `evalWithin` -/

/-- Evaluation of a boundary functional on a globally defined function `u : ℝ → ℝ` at `0` and `a`
using ambient derivatives `deriv` and `iteratedDeriv 2`. -/
noncomputable def evalOn (F : BoundaryFunctional) (a : ℝ) (u : ℝ → ℝ) : ℝ :=
  F.α₀ * u 0 + F.β₀ * deriv u 0 + F.γ₀ * iteratedDeriv 2 u 0 +
    F.α₁ * u a + F.β₁ * deriv u a + F.γ₁ * iteratedDeriv 2 u a

/-- Definitional formula for `BoundaryFunctional.evalOn`. -/
lemma evalOn_def (F : BoundaryFunctional) (a : ℝ) (u : ℝ → ℝ) :
    F.evalOn a u = F.α₀ * u 0 + F.β₀ * deriv u 0 + F.γ₀ * iteratedDeriv 2 u 0 +
      F.α₁ * u a + F.β₁ * deriv u a + F.γ₁ * iteratedDeriv 2 u a := rfl

/-- Evaluation of `evalOn` on the zero function vanishes. -/
@[simp, grind =]
lemma evalOn_zero (F : BoundaryFunctional) (a : ℝ) : F.evalOn a 0 = 0 := by
  simp [evalOn_def]

/-- Evaluation of `evalOn` on the constant zero function vanishes. -/
lemma evalOn_fun_zero (F : BoundaryFunctional) (a : ℝ) : F.evalOn a (fun _ ↦ 0) = 0 := by
  simp [evalOn_def]

/-- Scalar multiplication law for `BoundaryFunctional.evalOn`. -/
@[simp]
lemma evalOn_smul (F : BoundaryFunctional) (a c : ℝ) (u : ℝ → ℝ) :
    F.evalOn a (c • u) = c * F.evalOn a u := by
  simp only [evalOn_def, Pi.smul_apply, smul_eq_mul, deriv_const_smul_field,
    iteratedDeriv_const_smul_field]
  ring

/-- Constant multiplication law for `BoundaryFunctional.evalOn`. -/
lemma evalOn_const_mul (F : BoundaryFunctional) (a c : ℝ) (u : ℝ → ℝ) :
    F.evalOn a (fun t ↦ c * u t) = c * F.evalOn a u :=
  F.evalOn_smul a c u

/-- Negation law for `BoundaryFunctional.evalOn`. -/
@[to_fun evalOn_fun_neg, simp]
lemma evalOn_neg (F : BoundaryFunctional) (a : ℝ) (u : ℝ → ℝ) :
    F.evalOn a (-u) = -F.evalOn a u := by
  simpa using F.evalOn_smul a (-1) u

/-- Additivity of `BoundaryFunctional.evalOn` on `C²` functions. -/
@[to_fun evalOn_fun_add]
lemma evalOn_add (F : BoundaryFunctional) (a : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    F.evalOn a (u + v) = F.evalOn a u + F.evalOn a v := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by decide)
  have hv1 : Differentiable ℝ v := hv.differentiable (by decide)
  have hu2 : ContDiffAt ℝ 2 u 0 := hu.contDiffAt
  have hv2 : ContDiffAt ℝ 2 v 0 := hv.contDiffAt
  have hu2a : ContDiffAt ℝ 2 u a := hu.contDiffAt
  have hv2a : ContDiffAt ℝ 2 v a := hv.contDiffAt
  simp only [evalOn_def, Pi.add_apply, deriv_add hu1.differentiableAt hv1.differentiableAt,
    iteratedDeriv_add hu2 hv2, iteratedDeriv_add hu2a hv2a]
  ring

/-- Subtractivity of `BoundaryFunctional.evalOn` on `C²` functions. -/
@[to_fun evalOn_fun_sub]
lemma evalOn_sub (F : BoundaryFunctional) (a : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    F.evalOn a (u - v) = F.evalOn a u - F.evalOn a v := by
  have hvn : ContDiff ℝ 2 (-v) := hv.neg
  rw [sub_eq_add_neg, F.evalOn_add a hu hvn, F.evalOn_neg, sub_eq_add_neg]

/-- Intrinsic evaluation of a boundary functional on `[0, a]` using `iteratedDerivWithin` on
`Set.Icc 0 a`. -/
noncomputable def evalWithin (F : BoundaryFunctional) (a : ℝ) (u : ℝ → ℝ) : ℝ :=
  F.α₀ * u 0 + F.β₀ * iteratedDerivWithin 1 u (Icc 0 a) 0 +
    F.γ₀ * iteratedDerivWithin 2 u (Icc 0 a) 0 +
    F.α₁ * u a + F.β₁ * iteratedDerivWithin 1 u (Icc 0 a) a +
    F.γ₁ * iteratedDerivWithin 2 u (Icc 0 a) a

/-- Definitional formula for `BoundaryFunctional.evalWithin`. -/
lemma evalWithin_def (F : BoundaryFunctional) (a : ℝ) (u : ℝ → ℝ) :
    F.evalWithin a u = F.α₀ * u 0 + F.β₀ * iteratedDerivWithin 1 u (Icc 0 a) 0 +
      F.γ₀ * iteratedDerivWithin 2 u (Icc 0 a) 0 +
      F.α₁ * u a + F.β₁ * iteratedDerivWithin 1 u (Icc 0 a) a +
      F.γ₁ * iteratedDerivWithin 2 u (Icc 0 a) a := rfl

/-- For `0 < a` and `ContDiff ℝ 3 u`, `evalWithin` coincides with `evalOn`. -/
theorem evalWithin_eq_evalOn (F : BoundaryFunctional) {a : ℝ} (ha : 0 < a) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) : F.evalWithin a u = F.evalOn a u := by
  have hud : UniqueDiffOn ℝ (Icc 0 a) := uniqueDiffOn_Icc ha
  have hu10 : ContDiffAt ℝ 1 u 0 := (hu.of_le (by norm_num)).contDiffAt
  have hu1a : ContDiffAt ℝ 1 u a := (hu.of_le (by norm_num)).contDiffAt
  have hu20 : ContDiffAt ℝ 2 u 0 := (hu.of_le (by norm_num)).contDiffAt
  have hu2a : ContDiffAt ℝ 2 u a := (hu.of_le (by norm_num)).contDiffAt
  rw [evalWithin_def, evalOn_def,
    iteratedDerivWithin_eq_iteratedDeriv hud hu10 (left_mem_Icc.mpr ha.le),
    iteratedDerivWithin_eq_iteratedDeriv hud hu20 (left_mem_Icc.mpr ha.le),
    iteratedDerivWithin_eq_iteratedDeriv hud hu1a (right_mem_Icc.mpr ha.le),
    iteratedDerivWithin_eq_iteratedDeriv hud hu2a (right_mem_Icc.mpr ha.le),
    iteratedDeriv_one]

/-- Congruence of `BoundaryFunctional.evalWithin` for functions agreeing on `[0, a]` (`0 ≤ a`). -/
theorem evalWithin_congr (F : BoundaryFunctional) {a : ℝ} (ha : 0 ≤ a) {u v : ℝ → ℝ}
    (huv : EqOn u v (Icc 0 a)) : F.evalWithin a u = F.evalWithin a v := by
  have h0 : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.mpr ha
  have ha_mem : a ∈ Icc 0 a := right_mem_Icc.mpr ha
  rw [evalWithin_def, evalWithin_def, huv h0, huv ha_mem,
    iteratedDerivWithin_congr huv h0, iteratedDerivWithin_congr huv ha_mem,
    iteratedDerivWithin_congr huv h0, iteratedDerivWithin_congr huv ha_mem]

/-- Evaluation of `evalWithin` on the zero function vanishes. -/
@[simp, grind =]
lemma evalWithin_zero (F : BoundaryFunctional) (a : ℝ) : F.evalWithin a 0 = 0 := by
  simp [evalWithin_def]

/-- Evaluation of `evalWithin` on the constant zero function vanishes. -/
lemma evalWithin_fun_zero (F : BoundaryFunctional) (a : ℝ) :
    F.evalWithin a (fun _ ↦ 0) = 0 := by
  simp [evalWithin_def]

/-- Scalar homogeneity of `BoundaryFunctional.evalWithin`. -/
@[simp]
lemma evalWithin_smul (F : BoundaryFunctional) (a c : ℝ) (u : ℝ → ℝ) :
    F.evalWithin a (c • u) = c * F.evalWithin a u := by
  simp only [evalWithin_def, Pi.smul_apply, smul_eq_mul, iteratedDerivWithin_const_smul_field]
  ring

/-- Constant-multiple homogeneity of `BoundaryFunctional.evalWithin`. -/
lemma evalWithin_const_mul (F : BoundaryFunctional) (a c : ℝ) (u : ℝ → ℝ) :
    F.evalWithin a (fun t ↦ c * u t) = c * F.evalWithin a u :=
  F.evalWithin_smul a c u

/-- Negation law for `BoundaryFunctional.evalWithin`. -/
@[to_fun evalWithin_fun_neg, simp]
lemma evalWithin_neg (F : BoundaryFunctional) (a : ℝ) (u : ℝ → ℝ) :
    F.evalWithin a (-u) = -F.evalWithin a u := by
  simpa using F.evalWithin_smul a (-1) u

/-- Additivity of `BoundaryFunctional.evalWithin` on `C²([0, a])` functions (`0 < a`). -/
@[to_fun evalWithin_fun_add]
lemma evalWithin_add (F : BoundaryFunctional) {a : ℝ} (ha : 0 < a) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc 0 a)) (hv : ContDiffOn ℝ 2 v (Icc 0 a)) :
    F.evalWithin a (u + v) = F.evalWithin a u + F.evalWithin a v := by
  have hud : UniqueDiffOn ℝ (Icc 0 a) := uniqueDiffOn_Icc ha
  have h0 : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.mpr ha.le
  have ha_mem : a ∈ Icc 0 a := right_mem_Icc.mpr ha.le
  have hu1 := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hv1 := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  simp only [evalWithin_def, Pi.add_apply,
    iteratedDerivWithin_add h0 hud (hu1 0 h0) (hv1 0 h0),
    iteratedDerivWithin_add ha_mem hud (hu1 a ha_mem) (hv1 a ha_mem),
    iteratedDerivWithin_add h0 hud (hu 0 h0) (hv 0 h0),
    iteratedDerivWithin_add ha_mem hud (hu a ha_mem) (hv a ha_mem)]
  ring

/-- Subtractivity of `BoundaryFunctional.evalWithin` on `C²([0, a])` functions (`0 < a`). -/
@[to_fun evalWithin_fun_sub]
lemma evalWithin_sub (F : BoundaryFunctional) {a : ℝ} (ha : 0 < a) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc 0 a)) (hv : ContDiffOn ℝ 2 v (Icc 0 a)) :
    F.evalWithin a (u - v) = F.evalWithin a u - F.evalWithin a v := by
  have hvn : ContDiffOn ℝ 2 (-v) (Icc 0 a) := hv.neg
  rw [sub_eq_add_neg, F.evalWithin_add ha hu hvn, F.evalWithin_neg, sub_eq_add_neg]

/-- Function-form finite-sum additivity of `BoundaryFunctional.evalWithin` on `C²([0, a])`. -/
lemma evalWithin_fun_sum {ι : Type*} (F : BoundaryFunctional) {a : ℝ} (ha : 0 < a)
    {s : Finset ι} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ 2 (f i) (Icc 0 a)) :
    F.evalWithin a (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, F.evalWithin a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalWithin_fun_zero]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    have hsum : ContDiffOn ℝ 2 (fun t ↦ ∑ x ∈ s, f x t) (Icc 0 a) := ContDiffOn.sum hf.2
    simp only [Finset.sum_insert hi]
    rw [F.evalWithin_fun_add ha hf.1 hsum, ih hf.2]

/-- Finite-sum additivity of `BoundaryFunctional.evalWithin` on `C²([0, a])` functions
(`0 < a`). -/
lemma evalWithin_sum {ι : Type*} (F : BoundaryFunctional) {a : ℝ} (ha : 0 < a)
    {s : Finset ι} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ 2 (f i) (Icc 0 a)) :
    F.evalWithin a (∑ i ∈ s, f i) = ∑ i ∈ s, F.evalWithin a (f i) := by
  simpa only [Finset.sum_fn] using F.evalWithin_fun_sum ha hf

end BoundaryFunctional

/-! ### 3. Quadratic Basis, Collocation Matrix, and Non-Resonance -/

/-- Canonical normalized quadratic basis on `ℝ`: `1`, `t`, `t ^ 2 / 2` for `j = 0, 1, 2`. -/
noncomputable def quadBasis (j : Fin 3) (t : ℝ) : ℝ :=
  match j with
  | 0 => 1
  | 1 => t
  | 2 => t ^ 2 / 2

/-- Definitional formula for `quadBasis`. -/
lemma quadBasis_def (j : Fin 3) (t : ℝ) :
    quadBasis j t = match j with | 0 => 1 | 1 => t | 2 => t ^ 2 / 2 := rfl

/-- Zero-th quadratic basis function `quadBasis 0 t = 1`. -/
@[simp, grind =] lemma quadBasis_zero (t : ℝ) : quadBasis 0 t = 1 := rfl

/-- First quadratic basis function `quadBasis 1 t = t`. -/
@[simp, grind =] lemma quadBasis_one (t : ℝ) : quadBasis 1 t = t := rfl

/-- Second quadratic basis function `quadBasis 2 t = t ^ 2 / 2`. -/
@[simp, grind =] lemma quadBasis_two (t : ℝ) : quadBasis 2 t = t ^ 2 / 2 := rfl

/-- Each quadratic basis function `quadBasis j` is `C^n` for any smoothness order `n`. -/
@[fun_prop]
lemma contDiff_quadBasis {n : WithTop ℕ∞} (j : Fin 3) : ContDiff ℝ n (quadBasis j) := by
  fin_cases j <;> dsimp
  · have h0 : quadBasis 0 = fun _ ↦ 1 := funext quadBasis_zero
    rw [h0]; exact contDiff_const
  · have h1 : quadBasis 1 = fun t ↦ t := funext quadBasis_one
    rw [h1]; exact contDiff_id
  · have h2 : quadBasis 2 = fun t ↦ t ^ 2 / 2 := funext quadBasis_two
    rw [h2]; exact (contDiff_id.pow 2).div_const 2

private lemma deriv_quadBasis_zero (t : ℝ) : deriv (quadBasis 0) t = 0 := by
  simp [show quadBasis 0 = fun _ ↦ 1 from funext quadBasis_zero]

private lemma deriv_quadBasis_one (t : ℝ) : deriv (quadBasis 1) t = 1 := by
  simp [show quadBasis 1 = id from funext quadBasis_one]

private lemma deriv_quadBasis_two (t : ℝ) : deriv (quadBasis 2) t = t := by
  have h : quadBasis 2 = fun s : ℝ ↦ s ^ 2 / 2 := funext quadBasis_two
  rw [h]
  exact (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)).deriv

private lemma iteratedDeriv_two_quadBasis_zero (t : ℝ) :
    iteratedDeriv 2 (quadBasis 0) t = 0 := by
  nth_rw 1 [show (2 : ℕ) = 1 + 1 from rfl]
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (quadBasis 0) = fun _ ↦ 0 from funext deriv_quadBasis_zero, deriv_const']

private lemma iteratedDeriv_two_quadBasis_one (t : ℝ) :
    iteratedDeriv 2 (quadBasis 1) t = 0 := by
  nth_rw 1 [show (2 : ℕ) = 1 + 1 from rfl]
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (quadBasis 1) = fun _ ↦ 1 from funext deriv_quadBasis_one, deriv_const']

private lemma iteratedDeriv_two_quadBasis_two (t : ℝ) :
    iteratedDeriv 2 (quadBasis 2) t = 1 := by
  nth_rw 1 [show (2 : ℕ) = 1 + 1 from rfl]
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (quadBasis 2) = id from funext deriv_quadBasis_two]
  exact (hasDerivAt_id t).deriv

/-- Third derivative of every quadratic basis function vanishes everywhere. -/
@[simp, grind =]
lemma iteratedDeriv_three_quadBasis (j : Fin 3) (t : ℝ) :
    iteratedDeriv 3 (quadBasis j) t = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  fin_cases j <;> dsimp
  · rw [show iteratedDeriv 2 (quadBasis 0) = fun _ ↦ 0 from
      funext iteratedDeriv_two_quadBasis_zero, deriv_const']
  · rw [show iteratedDeriv 2 (quadBasis 1) = fun _ ↦ 0 from
      funext iteratedDeriv_two_quadBasis_one, deriv_const']
  · rw [show iteratedDeriv 2 (quadBasis 2) = fun _ ↦ 1 from
      funext iteratedDeriv_two_quadBasis_two, deriv_const']

/-- Evaluation of a boundary functional on `quadBasis 0`: `F.α₀ + F.α₁`. -/
lemma evalOn_quadBasis_zero (F : BoundaryFunctional) (a : ℝ) :
    F.evalOn a (quadBasis 0) = F.α₀ + F.α₁ := by
  rw [BoundaryFunctional.evalOn_def, quadBasis_zero, quadBasis_zero,
    deriv_quadBasis_zero, deriv_quadBasis_zero,
    iteratedDeriv_two_quadBasis_zero, iteratedDeriv_two_quadBasis_zero]
  ring

/-- Evaluation of a boundary functional on `quadBasis 1`: `F.β₀ + F.α₁ * a + F.β₁`. -/
lemma evalOn_quadBasis_one (F : BoundaryFunctional) (a : ℝ) :
    F.evalOn a (quadBasis 1) = F.β₀ + F.α₁ * a + F.β₁ := by
  rw [BoundaryFunctional.evalOn_def, quadBasis_one, quadBasis_one,
    deriv_quadBasis_one, deriv_quadBasis_one,
    iteratedDeriv_two_quadBasis_one, iteratedDeriv_two_quadBasis_one]
  ring

/-- Evaluation of a boundary functional on `quadBasis 2`:
`F.γ₀ + F.α₁ * (a ^ 2 / 2) + F.β₁ * a + F.γ₁`. -/
lemma evalOn_quadBasis_two (F : BoundaryFunctional) (a : ℝ) :
    F.evalOn a (quadBasis 2) = F.γ₀ + F.α₁ * (a ^ 2 / 2) + F.β₁ * a + F.γ₁ := by
  rw [BoundaryFunctional.evalOn_def, quadBasis_two, quadBasis_two,
    deriv_quadBasis_two, deriv_quadBasis_two,
    iteratedDeriv_two_quadBasis_two, iteratedDeriv_two_quadBasis_two]
  ring

/-- `3 × 3` collocation matrix of boundary functionals `B : Fin 3 → BoundaryFunctional` on
`[0, a]`, with `(i, j)` entry `(B i).evalOn a (quadBasis j)`. -/
noncomputable def collocationMatrix (B : Fin 3 → BoundaryFunctional) (a : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (B i).evalOn a (quadBasis j)

/-- Definitional formula for `collocationMatrix`. -/
lemma collocationMatrix_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) :
    collocationMatrix B a = Matrix.of fun i j ↦ (B i).evalOn a (quadBasis j) := rfl

/-- Entry formula for `collocationMatrix`. -/
@[simp, grind =]
lemma collocationMatrix_apply (B : Fin 3 → BoundaryFunctional) (a : ℝ) (i j : Fin 3) :
    collocationMatrix B a i j = (B i).evalOn a (quadBasis j) := rfl

/-- Closed-form column-0 entry of `collocationMatrix`. -/
lemma collocationMatrix_apply_zero (B : Fin 3 → BoundaryFunctional) (a : ℝ) (i : Fin 3) :
    collocationMatrix B a i 0 = (B i).α₀ + (B i).α₁ :=
  evalOn_quadBasis_zero (B i) a

/-- Closed-form column-1 entry of `collocationMatrix`. -/
lemma collocationMatrix_apply_one (B : Fin 3 → BoundaryFunctional) (a : ℝ) (i : Fin 3) :
    collocationMatrix B a i 1 = (B i).β₀ + (B i).α₁ * a + (B i).β₁ :=
  evalOn_quadBasis_one (B i) a

/-- Closed-form column-2 entry of `collocationMatrix`. -/
lemma collocationMatrix_apply_two (B : Fin 3 → BoundaryFunctional) (a : ℝ) (i : Fin 3) :
    collocationMatrix B a i 2 =
      (B i).γ₀ + (B i).α₁ * (a ^ 2 / 2) + (B i).β₁ * a + (B i).γ₁ :=
  evalOn_quadBasis_two (B i) a

/-- `3 × 6` coefficient matrix of a triple of boundary functionals `B : Fin 3 → BoundaryFunctional`,
with columns `(α₀, β₀, γ₀, α₁, β₁, γ₁)`. -/
def coeffMatrix (B : Fin 3 → BoundaryFunctional) : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match j with
    | 0 => (B i).α₀
    | 1 => (B i).β₀
    | 2 => (B i).γ₀
    | 3 => (B i).α₁
    | 4 => (B i).β₁
    | 5 => (B i).γ₁

/-- Definitional formula for `coeffMatrix`. -/
lemma coeffMatrix_def (B : Fin 3 → BoundaryFunctional) :
    coeffMatrix B = Matrix.of fun i j ↦ match j with
      | 0 => (B i).α₀
      | 1 => (B i).β₀
      | 2 => (B i).γ₀
      | 3 => (B i).α₁
      | 4 => (B i).β₁
      | 5 => (B i).γ₁ := rfl

/-- Entry formula for `coeffMatrix`. -/
@[simp, grind =]
lemma coeffMatrix_apply (B : Fin 3 → BoundaryFunctional) (i : Fin 3) (j : Fin 6) :
    coeffMatrix B i j = match j with
      | 0 => (B i).α₀
      | 1 => (B i).β₀
      | 2 => (B i).γ₀
      | 3 => (B i).α₁
      | 4 => (B i).β₁
      | 5 => (B i).γ₁ := rfl

/-- `6 × 3` jet evaluation matrix of `(quadBasis 0, quadBasis 1, quadBasis 2)` at `0` and `a`,
factoring `collocationMatrix B a = coeffMatrix B * quadEvalMatrix a`. -/
noncomputable def quadEvalMatrix (a : ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun k j ↦ match k, j with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 0 => 1
    | 3, 1 => a
    | 3, 2 => a ^ 2 / 2
    | 4, 1 => 1
    | 4, 2 => a
    | 5, 2 => 1
    | _, _ => 0

/-- Definitional formula for `quadEvalMatrix`. -/
lemma quadEvalMatrix_def (a : ℝ) :
    quadEvalMatrix a = Matrix.of fun k j ↦ match k, j with
      | 0, 0 => 1
      | 1, 1 => 1
      | 2, 2 => 1
      | 3, 0 => 1
      | 3, 1 => a
      | 3, 2 => a ^ 2 / 2
      | 4, 1 => 1
      | 4, 2 => a
      | 5, 2 => 1
      | _, _ => 0 := rfl

/-- Matrix factorization `collocationMatrix B a = coeffMatrix B * quadEvalMatrix a`. -/
lemma collocationMatrix_eq_coeffMatrix_mul (B : Fin 3 → BoundaryFunctional) (a : ℝ) :
    collocationMatrix B a = coeffMatrix B * quadEvalMatrix a := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases j <;> dsimp
  · change collocationMatrix B a i 0 = _
    rw [collocationMatrix_apply_zero]; simp [quadEvalMatrix_def]
  · change collocationMatrix B a i 1 = _
    rw [collocationMatrix_apply_one]; simp [quadEvalMatrix_def]
  · change collocationMatrix B a i 2 = _
    rw [collocationMatrix_apply_two]; simp [quadEvalMatrix_def]

/-- Non-resonance predicate for `B : Fin 3 → BoundaryFunctional` on `[0, a]`:
the `3 × 3` collocation matrix `collocationMatrix B a` has unit determinant. -/
def IsNonresonant (B : Fin 3 → BoundaryFunctional) (a : ℝ) : Prop :=
  IsUnit (collocationMatrix B a).det

/-- Definitional formula for `IsNonresonant`. -/
lemma isNonresonant_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) :
    IsNonresonant B a = IsUnit (collocationMatrix B a).det := rfl

/-- Equivalent determinant-nonzero characterization of `IsNonresonant`. -/
@[simp, grind =]
lemma isNonresonant_iff (B : Fin 3 → BoundaryFunctional) (a : ℝ) :
    IsNonresonant B a ↔ (collocationMatrix B a).det ≠ 0 :=
  isUnit_iff_ne_zero

/-- Non-resonance holds if and only if no nonzero quadratic polynomial `∑ j, c j * quadBasis j`
annihilates all three boundary functionals `B i`. -/
theorem isNonresonant_iff_quad_trivial (B : Fin 3 → BoundaryFunctional) (a : ℝ) :
    IsNonresonant B a ↔
      ∀ c : Fin 3 → ℝ,
        (∀ i, (B i).evalOn a (fun t ↦ ∑ j, c j * quadBasis j t) = 0) → c = 0 := by
  have heval : ∀ (c : Fin 3 → ℝ) (i : Fin 3),
      (B i).evalOn a (fun t ↦ ∑ j, c j * quadBasis j t) =
        Matrix.mulVec (collocationMatrix B a) c i := by
    intro c i
    have hcont : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        ContDiff ℝ 2 (fun t ↦ c j * quadBasis j t) := fun j _ ↦
      contDiff_const.mul (contDiff_quadBasis j)
    have hcd : ∀ (s : Finset (Fin 3)),
        (B i).evalOn a (fun t ↦ ∑ j ∈ s, c j * quadBasis j t) =
          ∑ j ∈ s, c j * (B i).evalOn a (quadBasis j) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [BoundaryFunctional.evalOn_fun_zero]
      | insert j s hj ih =>
        have hsum_cd : ContDiff ℝ 2 (fun t ↦ ∑ k ∈ s, c k * quadBasis k t) :=
          ContDiff.sum fun k hk ↦ hcont k (Finset.mem_univ k)
        have hadd := (B i).evalOn_fun_add a (hcont j (Finset.mem_univ j)) hsum_cd
        simp only [Finset.sum_insert hj]
        rw [hadd, (B i).evalOn_const_mul, ih]
    rw [hcd Finset.univ,
      show Matrix.mulVec (collocationMatrix B a) c i = ∑ j : Fin 3, collocationMatrix B a i j * c j
        from rfl]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [collocationMatrix_apply, mul_comm]
  simp only [heval, isNonresonant_iff]
  constructor
  · intro hdet c hc
    by_contra hne
    have hmul : Matrix.mulVec (collocationMatrix B a) c = 0 := funext hc
    exact hdet ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨c, hne, hmul⟩)
  · intro htriv hdet
    obtain ⟨c, hcne, hmul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
    exact hcne (htriv c fun i ↦ congrFun hmul i)

/-- Every non-resonant triple of boundary functionals has full coefficient matrix rank `3`. -/
theorem rank_coeffMatrix_eq_three_of_isNonresonant {B : Fin 3 → BoundaryFunctional} {a : ℝ}
    (hB : IsNonresonant B a) : (coeffMatrix B).rank = 3 := by
  have hcol_rank : (collocationMatrix B a).rank = 3 := by
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero ((isNonresonant_iff B a).mp hB)
  have hle : (coeffMatrix B).rank ≤ 3 := (coeffMatrix B).rank_le_height
  have hge : 3 ≤ (coeffMatrix B).rank := by
    nth_rw 1 [← hcol_rank]
    rw [collocationMatrix_eq_coeffMatrix_mul B a]
    exact Matrix.rank_mul_le_left (coeffMatrix B) (quadEvalMatrix a)
  exact le_antisymm hle hge

/-! ### 4. Dual Quadratic Basis, Boundary Polynomial, and Homogeneous Uniqueness -/

/-- Dual quadratic basis function `dualBasis B a k` associated to `B` on `[0, a]`, defined using
the `k`-th column of `(collocationMatrix B a)⁻¹`. -/
noncomputable def dualBasis (B : Fin 3 → BoundaryFunctional) (a : ℝ) (k : Fin 3) (t : ℝ) : ℝ :=
  ∑ j : Fin 3, (collocationMatrix B a)⁻¹ j k * quadBasis j t

/-- Definitional formula for `dualBasis`. -/
lemma dualBasis_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (k : Fin 3) (t : ℝ) :
    dualBasis B a k t = ∑ j : Fin 3, (collocationMatrix B a)⁻¹ j k * quadBasis j t := rfl

/-- Expanded quadratic form of `dualBasis B a k t`. -/
lemma dualBasis_eq (B : Fin 3 → BoundaryFunctional) (a : ℝ) (k : Fin 3) (t : ℝ) :
    dualBasis B a k t =
      (collocationMatrix B a)⁻¹ 0 k + (collocationMatrix B a)⁻¹ 1 k * t +
        (collocationMatrix B a)⁻¹ 2 k * (t ^ 2 / 2) := by
  rw [dualBasis_def, Fin.sum_univ_three]
  simp only [quadBasis_zero, quadBasis_one, quadBasis_two, mul_one]

/-- Every `dualBasis B a k` is `C^n` on `ℝ` for any smoothness order `n`. -/
@[fun_prop]
lemma contDiff_dualBasis {n : WithTop ℕ∞} (B : Fin 3 → BoundaryFunctional) (a : ℝ)
    (k : Fin 3) : ContDiff ℝ n (dualBasis B a k) := by
  have hfun : dualBasis B a k =
      fun t ↦ ∑ j : Fin 3, (collocationMatrix B a)⁻¹ j k * quadBasis j t :=
    funext (dualBasis_def B a k)
  rw [hfun]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_quadBasis j)

/-- Continuity of `dualBasis B a k`. -/
@[fun_prop]
lemma continuous_dualBasis (B : Fin 3 → BoundaryFunctional) (a : ℝ) (k : Fin 3) :
    Continuous (dualBasis B a k) :=
  (contDiff_dualBasis (n := 0) B a k).continuous

/-- Third derivative of `dualBasis B a k` vanishes everywhere on `ℝ`. -/
@[simp, grind =]
lemma iteratedDeriv_three_dualBasis (B : Fin 3 → BoundaryFunctional) (a : ℝ) (k : Fin 3)
    (t : ℝ) : iteratedDeriv 3 (dualBasis B a k) t = 0 := by
  have hfun : dualBasis B a k =
      fun x ↦ ∑ j : Fin 3, (collocationMatrix B a)⁻¹ j k * quadBasis j x :=
    funext (dualBasis_def B a k)
  rw [hfun, iteratedDeriv_fun_sum
    (fun j _ ↦ (contDiff_const.mul (contDiff_quadBasis j)).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_three_quadBasis, mul_zero,
    Finset.sum_const_zero]

/-- Third `iteratedDerivWithin` of `dualBasis B a k` on `[0, a]` vanishes (`0 < a`). -/
lemma iteratedDerivWithin_three_dualBasis (B : Fin 3 → BoundaryFunctional) {a : ℝ} (ha : 0 < a)
    (k : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 a) :
    iteratedDerivWithin 3 (dualBasis B a k) (Icc 0 a) t = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha)
    (contDiff_dualBasis (n := 3) B a k).contDiffAt ht, iteratedDeriv_three_dualBasis]

/-- Biorthogonality of `dualBasis` under `evalOn` when `IsNonresonant B a`. -/
theorem evalOn_dualBasis {B : Fin 3 → BoundaryFunctional} {a : ℝ} (hB : IsNonresonant B a)
    (i k : Fin 3) : (B i).evalOn a (dualBasis B a k) = if i = k then 1 else 0 := by
  have heval : ∀ (s : Finset (Fin 3)),
      (B i).evalOn a (fun t ↦ ∑ j ∈ s, (collocationMatrix B a)⁻¹ j k * quadBasis j t) =
        ∑ j ∈ s, collocationMatrix B a i j * (collocationMatrix B a)⁻¹ j k := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [BoundaryFunctional.evalOn_fun_zero]
    | insert j s hj ih =>
      have hj_cd : ContDiff ℝ 2 (fun t ↦ (collocationMatrix B a)⁻¹ j k * quadBasis j t) :=
        contDiff_const.mul (contDiff_quadBasis j)
      have hs_cd : ContDiff ℝ 2
          (fun t ↦ ∑ m ∈ s, (collocationMatrix B a)⁻¹ m k * quadBasis m t) :=
        ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_quadBasis m)
      simp only [Finset.sum_insert hj]
      rw [(B i).evalOn_fun_add a hj_cd hs_cd, (B i).evalOn_const_mul, ih,
        collocationMatrix_apply, mul_comm ((collocationMatrix B a)⁻¹ j k)]
  have hfun : dualBasis B a k =
      fun t ↦ ∑ j : Fin 3, (collocationMatrix B a)⁻¹ j k * quadBasis j t :=
    funext (dualBasis_def B a k)
  rw [hfun, heval Finset.univ, ← Matrix.mul_apply,
    Matrix.mul_nonsing_inv _ ((isNonresonant_def B a).mp hB), Matrix.one_apply]

/-- Biorthogonality of `dualBasis` under `evalWithin` when `0 < a` and `IsNonresonant B a`. -/
theorem evalWithin_dualBasis {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) (i k : Fin 3) :
    (B i).evalWithin a (dualBasis B a k) = if i = k then 1 else 0 := by
  rw [(B i).evalWithin_eq_evalOn ha (contDiff_dualBasis B a k), evalOn_dualBasis hB i k]

/-- Unique quadratic polynomial matching prescribed boundary values `b : Fin 3 → ℝ` under `B`
on `[0, a]`. -/
noncomputable def boundaryPoly (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (t : ℝ) : ℝ :=
  ∑ k : Fin 3, b k * dualBasis B a k t

/-- Definitional formula for `boundaryPoly`. -/
lemma boundaryPoly_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ) (t : ℝ) :
    boundaryPoly B a b t = ∑ k : Fin 3, b k * dualBasis B a k t := rfl

/-- `boundaryPoly B a b` is `C^n` on `ℝ` for every smoothness order `n`. -/
@[fun_prop]
theorem contDiff_boundaryPoly {n : WithTop ℕ∞} (B : Fin 3 → BoundaryFunctional) (a : ℝ)
    (b : Fin 3 → ℝ) : ContDiff ℝ n (boundaryPoly B a b) := by
  have hfun : boundaryPoly B a b = fun t ↦ ∑ k : Fin 3, b k * dualBasis B a k t :=
    funext (boundaryPoly_def B a b)
  rw [hfun]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_dualBasis B a k)

/-- Third global derivative of `boundaryPoly B a b` vanishes everywhere on `ℝ`. -/
@[simp, grind =]
theorem iteratedDeriv_three_boundaryPoly (B : Fin 3 → BoundaryFunctional) (a : ℝ)
    (b : Fin 3 → ℝ) (t : ℝ) : iteratedDeriv 3 (boundaryPoly B a b) t = 0 := by
  have hfun : boundaryPoly B a b = fun x ↦ ∑ k : Fin 3, b k * dualBasis B a k x :=
    funext (boundaryPoly_def B a b)
  rw [hfun, iteratedDeriv_fun_sum
    (fun k _ ↦ (contDiff_const.mul (contDiff_dualBasis B a k)).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_three_dualBasis, mul_zero,
    Finset.sum_const_zero]

/-- Third `iteratedDerivWithin` of `boundaryPoly B a b` on `[0, a]` vanishes (`0 < a`). -/
theorem iteratedDerivWithin_three_boundaryPoly (B : Fin 3 → BoundaryFunctional) {a : ℝ}
    (ha : 0 < a) (b : Fin 3 → ℝ) {t : ℝ} (ht : t ∈ Icc 0 a) :
    iteratedDerivWithin 3 (boundaryPoly B a b) (Icc 0 a) t = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha)
    (contDiff_boundaryPoly (n := 3) B a b).contDiffAt ht, iteratedDeriv_three_boundaryPoly]

/-- `boundaryPoly B a b` satisfies `(B i).evalWithin a (boundaryPoly B a b) = b i` when `0 < a`
and `IsNonresonant B a`. -/
theorem evalWithin_boundaryPoly {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) (b : Fin 3 → ℝ) (i : Fin 3) :
    (B i).evalWithin a (boundaryPoly B a b) = b i := by
  have hfun : boundaryPoly B a b = fun t ↦ ∑ k : Fin 3, b k * dualBasis B a k t :=
    funext (boundaryPoly_def B a b)
  rw [hfun, (B i).evalWithin_fun_sum ha
    (fun k _ ↦ (contDiff_const.mul (contDiff_dualBasis B a k)).contDiffOn)]
  simp only [BoundaryFunctional.evalWithin_const_mul, evalWithin_dualBasis ha hB]
  simp [Finset.sum_ite_eq, Finset.mem_univ]

/-- **Uniqueness for the homogeneous third-order BVP**: if `0 < a`, `IsNonresonant B a`,
`u ∈ C³([0, a])`, `iteratedDerivWithin 3 u (Icc 0 a) = 0` on `[0, a]`, and
`(B i).evalWithin a u = 0` for all `i`, then `u = 0` on `[0, a]`. -/
theorem eqOn_zero_of_iteratedDerivWithin_three_eq_zero {B : Fin 3 → BoundaryFunctional}
    {a : ℝ} (ha : 0 < a) (hB : IsNonresonant B a) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 u (Icc 0 a))
    (hode : ∀ t ∈ Icc 0 a, iteratedDerivWithin 3 u (Icc 0 a) t = 0)
    (hbc : ∀ i, (B i).evalWithin a u = 0) :
    ∀ t ∈ Icc 0 a, u t = 0 := by
  let c : Fin 3 → ℝ := fun j ↦ match j with
    | 0 => u 0
    | 1 => iteratedDerivWithin 1 u (Icc 0 a) 0
    | 2 => iteratedDerivWithin 2 u (Icc 0 a) 0
  let q : ℝ → ℝ := fun t ↦ ∑ j : Fin 3, c j * quadBasis j t
  have h_eq : EqOn u q (Icc 0 a) := by
    intro t ht
    have hrem := taylor_mean_remainder_bound (a := 0) (b := a) (C := 0) (n := 2)
      hu ht (fun y hy ↦ by rw [hode y hy, norm_zero])
    simp only [zero_mul, zero_div, norm_le_zero_iff, sub_eq_zero] at hrem
    rw [hrem]
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, sub_zero, Nat.cast_zero,
      Nat.cast_one, Nat.factorial_zero, Nat.factorial_one, smul_eq_mul, q, Fin.sum_univ_three,
      quadBasis_zero, quadBasis_one, quadBasis_two, c]
    ring
  have hq_cd : ContDiff ℝ 3 q :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_quadBasis j)
  have hc0 : c = 0 := (isNonresonant_iff_quad_trivial B a).mp hB c fun i ↦ by
    rw [← (B i).evalWithin_eq_evalOn ha hq_cd, (B i).evalWithin_congr ha.le h_eq.symm, hbc i]
  intro t ht
  rw [h_eq ht]
  simp [q, hc0]

/-! ### 5. Concrete Non-Resonant and Rank-3 Resonant Witnesses -/

/-- Non-resonant boundary condition triple `(u(0), u'(0), u'(1))` on `[0, 1]`. -/
def mixedDirichletNeumannBC : Fin 3 → BoundaryFunctional
  | 0 => BoundaryFunctional.atZero 1 0 0
  | 1 => BoundaryFunctional.atZero 0 1 0
  | 2 => BoundaryFunctional.atRight 0 1 0

/-- Definitional values of `mixedDirichletNeumannBC`. -/
lemma mixedDirichletNeumannBC_def :
    mixedDirichletNeumannBC = fun i : Fin 3 ↦ match i with
      | 0 => BoundaryFunctional.atZero 1 0 0
      | 1 => BoundaryFunctional.atZero 0 1 0
      | 2 => BoundaryFunctional.atRight 0 1 0 := rfl

/-- `mixedDirichletNeumannBC` is non-resonant on `[0, 1]`. -/
theorem isNonresonant_mixedDirichletNeumannBC : IsNonresonant mixedDirichletNeumannBC 1 := by
  rw [isNonresonant_iff, Matrix.det_fin_three]
  simp only [collocationMatrix_apply_zero, collocationMatrix_apply_one,
    collocationMatrix_apply_two, mixedDirichletNeumannBC_def, BoundaryFunctional.atZero_α₀,
    BoundaryFunctional.atZero_β₀, BoundaryFunctional.atZero_γ₀,
    BoundaryFunctional.atZero_α₁, BoundaryFunctional.atZero_β₁,
    BoundaryFunctional.atZero_γ₁, BoundaryFunctional.atRight_α₀,
    BoundaryFunctional.atRight_β₀, BoundaryFunctional.atRight_γ₀,
    BoundaryFunctional.atRight_α₁, BoundaryFunctional.atRight_β₁,
    BoundaryFunctional.atRight_γ₁]
  norm_num

/-- Boundary condition triple `(u'(0), u''(0), u'(1))` whose coefficient matrix has rank `3`,
yet is resonant on `[0, 1]` because constant functions lie in the kernel. -/
def resonantRankThreeBC : Fin 3 → BoundaryFunctional
  | 0 => BoundaryFunctional.atZero 0 1 0
  | 1 => BoundaryFunctional.atZero 0 0 1
  | 2 => BoundaryFunctional.atRight 0 1 0

/-- Definitional values of `resonantRankThreeBC`. -/
lemma resonantRankThreeBC_def :
    resonantRankThreeBC = fun i : Fin 3 ↦ match i with
      | 0 => BoundaryFunctional.atZero 0 1 0
      | 1 => BoundaryFunctional.atZero 0 0 1
      | 2 => BoundaryFunctional.atRight 0 1 0 := rfl

/-- `resonantRankThreeBC` has full `3 × 6` coefficient rank `3`, yet fails non-resonance at
`a = 1`. -/
theorem rank_resonantRankThreeBC_and_not_isNonresonant :
    (coeffMatrix resonantRankThreeBC).rank = 3 ∧ ¬ IsNonresonant resonantRankThreeBC 1 := by
  refine ⟨?_, ?_⟩
  · let P : Matrix (Fin 6) (Fin 3) ℝ := Matrix.of fun k j ↦
      match k, j with
      | 1, 0 => 1
      | 2, 1 => 1
      | 4, 2 => 1
      | _, _ => 0
    have hmul : coeffMatrix resonantRankThreeBC * P = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_six]
      fin_cases i <;> fin_cases j <;>
        simp [P, resonantRankThreeBC_def]
    have hge : 3 ≤ (coeffMatrix resonantRankThreeBC).rank := by
      calc 3 = (1 : Matrix (Fin 3) (Fin 3) ℝ).rank := by simp
        _ = (coeffMatrix resonantRankThreeBC * P).rank := by rw [hmul]
        _ ≤ (coeffMatrix resonantRankThreeBC).rank := Matrix.rank_mul_le_left _ _
    exact le_antisymm (coeffMatrix resonantRankThreeBC).rank_le_height hge
  · rw [isNonresonant_iff, Matrix.det_fin_three]
    simp only [collocationMatrix_apply_zero, collocationMatrix_apply_one,
      collocationMatrix_apply_two, resonantRankThreeBC_def, BoundaryFunctional.atZero_α₀,
      BoundaryFunctional.atZero_β₀, BoundaryFunctional.atZero_γ₀,
      BoundaryFunctional.atZero_α₁, BoundaryFunctional.atZero_β₁,
      BoundaryFunctional.atZero_γ₁, BoundaryFunctional.atRight_α₀,
      BoundaryFunctional.atRight_β₀, BoundaryFunctional.atRight_γ₀,
      BoundaryFunctional.atRight_α₁, BoundaryFunctional.atRight_β₁,
      BoundaryFunctional.atRight_γ₁]
    norm_num

end ODE.ThirdOrderBVP
