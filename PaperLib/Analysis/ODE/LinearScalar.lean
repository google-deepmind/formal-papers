module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import PaperLib.Analysis.ODE.Wronskian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PaperLib.Analysis.ODE.Biquadratic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scalar Linear Differential Operators, Affine Rescaling, and Explicit Second-Order Classification

Reusable Layer 3 theory for scalar `n`-th order and second-order linear ODEs on `ℝ`:
operators and `ContDiffAt` linearity, solution predicates, superposition, homogeneous `Submodule`s,
nontrivial witnesses, second-order variation of parameters via `TauCeti.scalarWronskian`, affine
interval rescaling `[t₁, t₂] ↔ [-1, 1]`, and exact `iff` classifications for constant-coefficient
and Cauchy–Euler second-order homogeneous ODEs.

## Main declarations

* Operators & linearity: `ODE.nthOrderLinearOp`, `ODE.secondOrderLinearOp`,
  `ODE.secondOrderLinearOp_eq_nthOrderLinearOp`, `ODE.nthOrderLinearOp_zero`,
  `ODE.nthOrderLinearOp_one`, `ODE.nthOrderLinearOp_{zero_fun,add,smul,sub,sum}`,
  `ODE.secondOrderLinearOp_{zero_fun,add,smul,sub,sum}`.
* Solutions & submodules: `ODE.IsNthOrderLinearSolOn`, `ODE.IsNthOrderLinearSol`,
  `ODE.IsSecondOrderLinearSolOn`, `ODE.IsSecondOrderLinearSol`,
  `ODE.isNthOrderLinearSolOn_iff_sub_homogeneous`, `ODE.nthOrderHomSolSubmoduleOn`,
  `ODE.nthOrderHomSolSubmodule`, `ODE.secondOrderHomSolSubmoduleOn`,
  `ODE.secondOrderHomSolSubmodule`, `ODE.exists_isNthOrderLinearSol_witnesses`,
  `ODE.exists_isSecondOrderLinearSol_witnesses`.
* Variation of parameters: `ODE.secondOrder_variationOfParameters`,
  `ODE.isSecondOrderLinearSolOn_variationOfParameters`, `ODE.variationParamDeriv₁`,
  `ODE.variationParamDeriv₂`, `ODE.variationParamDeriv_orthogonality`,
  `ODE.variationParamDeriv_forcing`, `ODE.isSecondOrderLinearSolOn_variationOfParameters_cramer`.
* Affine rescaling: `ODE.affineToUnit`, `ODE.unitToAffine`, `ODE.affineToUnitEquiv`,
  `ODE.rescaledSecondOrderOp`, `ODE.secondOrderLinearOp_comp_affineToUnit`,
  `ODE.isSecondOrderLinearSolOn_Icc_iff_rescaled`.
* Explicit classifications: `ODE.isSecondOrderLinearSol_const_doubleRoot_iff`,
  `ODE.isSecondOrderLinearSol_const_distinctRoots_iff`,
  `ODE.isSecondOrderLinearSol_const_complexRoots_iff`,
  `ODE.isSecondOrderLinearSolOn_Ioi_cauchyEuler_iff`,
  `ODE.isSecondOrderLinearSolOn_Ioi_cauchyEuler_distinctRoots_iff`,
  `ODE.isSecondOrderLinearSolOn_Ioi_cauchyEuler_doubleRoot_iff`,
  `ODE.isSecondOrderLinearSolOn_Ioi_cauchyEuler_one_two_iff`.
-/

@[expose] public section

open Filter Set Topology

namespace ODE

/-! ### 1. Scalar `n`-th Order and Second-Order Linear Differential Operators -/

section LinearOperators

/-- Scalar **`n`-th order linear differential operator**
`L_n(y)(t) = ∑ k : Fin (n + 1), a k t * y^{(k)}(t)`. -/
noncomputable def nthOrderLinearOp (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), a k t * iteratedDeriv (k : ℕ) y t

theorem nthOrderLinearOp_def (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (y : ℝ → ℝ) :
    nthOrderLinearOp n a y = fun t ↦ ∑ k : Fin (n + 1), a k t * iteratedDeriv (k : ℕ) y t := rfl

@[simp, grind =] theorem nthOrderLinearOp_apply (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (y : ℝ → ℝ)
    (t : ℝ) : nthOrderLinearOp n a y t = ∑ k : Fin (n + 1), a k t * iteratedDeriv (k : ℕ) y t := rfl

/-- Scalar **second-order linear differential operator**
`L_2(y)(t) = f₂(t) y''(t) + f₁(t) y'(t) + f₀(t) y(t)`. -/
noncomputable def secondOrderLinearOp (f₂ f₁ f₀ : ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  f₂ t * iteratedDeriv 2 y t + f₁ t * deriv y t + f₀ t * y t

theorem secondOrderLinearOp_def (f₂ f₁ f₀ : ℝ → ℝ) (y : ℝ → ℝ) :
    secondOrderLinearOp f₂ f₁ f₀ y =
      fun t ↦ f₂ t * iteratedDeriv 2 y t + f₁ t * deriv y t + f₀ t * y t := rfl

@[simp, grind =] theorem secondOrderLinearOp_apply (f₂ f₁ f₀ : ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    secondOrderLinearOp f₂ f₁ f₀ y t =
      f₂ t * iteratedDeriv 2 y t + f₁ t * deriv y t + f₀ t * y t := rfl

/-- Bridge identifying `ODE.secondOrderLinearOp f₂ f₁ f₀` with `ODE.nthOrderLinearOp 2` on
`![f₀, f₁, f₂]`. -/
theorem secondOrderLinearOp_eq_nthOrderLinearOp (f₂ f₁ f₀ y : ℝ → ℝ) (t : ℝ) :
    secondOrderLinearOp f₂ f₁ f₀ y t = nthOrderLinearOp 2 ![f₀, f₁, f₂] y t := by
  simp only [secondOrderLinearOp_apply, nthOrderLinearOp_apply]; rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    iteratedDeriv_zero, iteratedDeriv_one]; ring

/-- Zeroth-order specialization of `ODE.nthOrderLinearOp`. -/
theorem nthOrderLinearOp_zero (a : Fin 1 → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    nthOrderLinearOp 0 a y t = a 0 t * y t := by simp [nthOrderLinearOp_apply]

/-- First-order specialization of `ODE.nthOrderLinearOp`. -/
theorem nthOrderLinearOp_one (a : Fin 2 → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    nthOrderLinearOp 1 a y t = a 0 t * y t + a 1 t * deriv y t := by
  simp [nthOrderLinearOp_apply, Fin.sum_univ_two]

section NthOrderLin
variable {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ)
/-- `ODE.nthOrderLinearOp` maps the zero function to `0`. -/
theorem nthOrderLinearOp_zero_fun (t : ℝ) : nthOrderLinearOp n a 0 t = 0 := by
  simp [nthOrderLinearOp_apply]

/-- Pointwise additivity of `ODE.nthOrderLinearOp` for `Cⁿ` functions at `t`. -/
theorem nthOrderLinearOp_add {y₁ y₂ : ℝ → ℝ} {t : ℝ} (hy₁ : ContDiffAt ℝ n y₁ t)
    (hy₂ : ContDiffAt ℝ n y₂ t) :
    nthOrderLinearOp n a (y₁ + y₂) t = nthOrderLinearOp n a y₁ t + nthOrderLinearOp n a y₂ t := by
  simp only [nthOrderLinearOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_of_lt_succ k.isLt
  rw [iteratedDeriv_add (hy₁.of_le hk) (hy₂.of_le hk), mul_add]

/-- Pointwise real-scalar homogeneity of `ODE.nthOrderLinearOp`. -/
theorem nthOrderLinearOp_smul (c : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    nthOrderLinearOp n a (c • y) t = c * nthOrderLinearOp n a y t := by
  simp only [nthOrderLinearOp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_const_smul_field, smul_eq_mul]; ring

/-- Pointwise subtractivity of `ODE.nthOrderLinearOp` for `Cⁿ` functions at `t`. -/
theorem nthOrderLinearOp_sub {y₁ y₂ : ℝ → ℝ} {t : ℝ} (hy₁ : ContDiffAt ℝ n y₁ t)
    (hy₂ : ContDiffAt ℝ n y₂ t) :
    nthOrderLinearOp n a (y₁ - y₂) t = nthOrderLinearOp n a y₁ t - nthOrderLinearOp n a y₂ t := by
  have hneg : ContDiffAt ℝ n (-y₂) t := hy₂.neg
  have hsmul : nthOrderLinearOp n a (-y₂) t = -nthOrderLinearOp n a y₂ t := by
    simpa only [neg_one_smul, neg_one_mul] using nthOrderLinearOp_smul a (-1) y₂ t
  rw [sub_eq_add_neg, nthOrderLinearOp_add a hy₁ hneg, hsmul, sub_eq_add_neg]

/-- Pointwise finite-sum additivity of `ODE.nthOrderLinearOp` for `Cⁿ` functions at `t`. -/
theorem nthOrderLinearOp_sum {ι : Type*} (s : Finset ι) {y : ι → ℝ → ℝ} {t : ℝ}
    (hy : ∀ i ∈ s, ContDiffAt ℝ n (y i) t) :
    nthOrderLinearOp n a (∑ i ∈ s, y i) t = ∑ i ∈ s, nthOrderLinearOp n a (y i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hys : ∀ j ∈ s, ContDiffAt ℝ n (y j) t := fun j hj ↦ hy j (Finset.mem_insert_of_mem hj)
    have hsum : ContDiffAt ℝ n (∑ j ∈ s, y j) t := by
      rw [show (∑ j ∈ s, y j) = fun τ ↦ ∑ j ∈ s, y j τ from funext fun τ ↦ Finset.sum_apply τ s y]
      exact ContDiffAt.sum fun j hj ↦ hys j hj
    rw [Finset.sum_insert hi, nthOrderLinearOp_add a (hy i (Finset.mem_insert_self i s)) hsum,
      ih hys, Finset.sum_insert hi]
end NthOrderLin

section SecondOrderLin
variable (f₂ f₁ f₀ : ℝ → ℝ)
/-- `ODE.secondOrderLinearOp` maps the zero function to `0`. -/
theorem secondOrderLinearOp_zero_fun (t : ℝ) : secondOrderLinearOp f₂ f₁ f₀ 0 t = 0 := by
  rw [secondOrderLinearOp_eq_nthOrderLinearOp, nthOrderLinearOp_zero_fun]

/-- Pointwise additivity of `ODE.secondOrderLinearOp` for `C²` functions at `t`. -/
theorem secondOrderLinearOp_add {y₁ y₂ : ℝ → ℝ} {t : ℝ} (hy₁ : ContDiffAt ℝ 2 y₁ t)
    (hy₂ : ContDiffAt ℝ 2 y₂ t) :
    secondOrderLinearOp f₂ f₁ f₀ (y₁ + y₂) t =
      secondOrderLinearOp f₂ f₁ f₀ y₁ t + secondOrderLinearOp f₂ f₁ f₀ y₂ t := by
  simpa only [secondOrderLinearOp_eq_nthOrderLinearOp] using
    nthOrderLinearOp_add ![f₀, f₁, f₂] hy₁ hy₂

/-- Pointwise real-scalar homogeneity of `ODE.secondOrderLinearOp`. -/
theorem secondOrderLinearOp_smul (c : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    secondOrderLinearOp f₂ f₁ f₀ (c • y) t = c * secondOrderLinearOp f₂ f₁ f₀ y t := by
  simpa only [secondOrderLinearOp_eq_nthOrderLinearOp] using
    nthOrderLinearOp_smul ![f₀, f₁, f₂] c y t

/-- Pointwise subtractivity of `ODE.secondOrderLinearOp` for `C²` functions at `t`. -/
theorem secondOrderLinearOp_sub {y₁ y₂ : ℝ → ℝ} {t : ℝ} (hy₁ : ContDiffAt ℝ 2 y₁ t)
    (hy₂ : ContDiffAt ℝ 2 y₂ t) :
    secondOrderLinearOp f₂ f₁ f₀ (y₁ - y₂) t =
      secondOrderLinearOp f₂ f₁ f₀ y₁ t - secondOrderLinearOp f₂ f₁ f₀ y₂ t := by
  simpa only [secondOrderLinearOp_eq_nthOrderLinearOp] using
    nthOrderLinearOp_sub ![f₀, f₁, f₂] hy₁ hy₂

/-- Pointwise finite-sum additivity of `ODE.secondOrderLinearOp` for `C²` functions at `t`. -/
theorem secondOrderLinearOp_sum {ι : Type*} (s : Finset ι) {y : ι → ℝ → ℝ} {t : ℝ}
    (hy : ∀ i ∈ s, ContDiffAt ℝ 2 (y i) t) :
    secondOrderLinearOp f₂ f₁ f₀ (∑ i ∈ s, y i) t =
      ∑ i ∈ s, secondOrderLinearOp f₂ f₁ f₀ (y i) t := by
  simpa only [secondOrderLinearOp_eq_nthOrderLinearOp] using
    nthOrderLinearOp_sum ![f₀, f₁, f₂] s hy

private lemma secondOrderLinearOp_congr_nhds {y₁ y₂ : ℝ → ℝ} {t : ℝ} (h : y₁ =ᶠ[𝓝 t] y₂) :
    secondOrderLinearOp f₂ f₁ f₀ y₁ t = secondOrderLinearOp f₂ f₁ f₀ y₂ t := by
  have h2 : iteratedDeriv 2 y₁ t = iteratedDeriv 2 y₂ t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    exact h.deriv.deriv_eq
  simp only [secondOrderLinearOp_apply, h.eq_of_nhds, h.deriv_eq, h2]
end SecondOrderLin
end LinearOperators

/-! ### 2. Solution Predicates, Superposition, and Homogeneous Solution Submodules -/

section SolutionPredicates

section SolDefs
variable (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (f₂ f₁ f₀ f : ℝ → ℝ) (s : Set ℝ) (y : ℝ → ℝ)

/-- `y` is a **`Cⁿ` solution on `s ⊆ ℝ`** of `nthOrderLinearOp n a y t = f t`. -/
def IsNthOrderLinearSolOn : Prop :=
  (∀ t ∈ s, ContDiffAt ℝ n y t) ∧ ∀ t ∈ s, nthOrderLinearOp n a y t = f t

theorem isNthOrderLinearSolOn_def : IsNthOrderLinearSolOn n a f s y =
    ((∀ t ∈ s, ContDiffAt ℝ n y t) ∧ ∀ t ∈ s, nthOrderLinearOp n a y t = f t) := rfl

@[simp, grind =] theorem isNthOrderLinearSolOn_iff : IsNthOrderLinearSolOn n a f s y ↔
    (∀ t ∈ s, ContDiffAt ℝ n y t) ∧ ∀ t ∈ s, nthOrderLinearOp n a y t = f t := Iff.rfl

/-- `y` is a **global `Cⁿ` solution on `ℝ`** of `nthOrderLinearOp n a y t = f t`. -/
def IsNthOrderLinearSol : Prop := ContDiff ℝ n y ∧ ∀ t : ℝ, nthOrderLinearOp n a y t = f t

theorem isNthOrderLinearSol_def :
    IsNthOrderLinearSol n a f y = (ContDiff ℝ n y ∧ ∀ t : ℝ, nthOrderLinearOp n a y t = f t) := rfl

@[simp, grind =] theorem isNthOrderLinearSol_iff :
    IsNthOrderLinearSol n a f y ↔ ContDiff ℝ n y ∧ ∀ t : ℝ, nthOrderLinearOp n a y t = f t :=
  Iff.rfl

/-- Global `Cⁿ` solutions on `ℝ` coincide with `Cⁿ` solutions on `Set.univ`. -/
theorem isNthOrderLinearSol_iff_on_univ :
    IsNthOrderLinearSol n a f y ↔ IsNthOrderLinearSolOn n a f Set.univ y := by
  simp [contDiff_iff_contDiffAt]

/-- `y` is a **`C²` solution on `s ⊆ ℝ`** of `secondOrderLinearOp f₂ f₁ f₀ y t = f t`. -/
def IsSecondOrderLinearSolOn : Prop :=
  (∀ t ∈ s, ContDiffAt ℝ 2 y t) ∧ ∀ t ∈ s, secondOrderLinearOp f₂ f₁ f₀ y t = f t

theorem isSecondOrderLinearSolOn_def : IsSecondOrderLinearSolOn f₂ f₁ f₀ f s y =
    ((∀ t ∈ s, ContDiffAt ℝ 2 y t) ∧ ∀ t ∈ s, secondOrderLinearOp f₂ f₁ f₀ y t = f t) := rfl

@[simp, grind =] theorem isSecondOrderLinearSolOn_iff : IsSecondOrderLinearSolOn f₂ f₁ f₀ f s y ↔
    (∀ t ∈ s, ContDiffAt ℝ 2 y t) ∧ ∀ t ∈ s, secondOrderLinearOp f₂ f₁ f₀ y t = f t := Iff.rfl

/-- `y` is a **global `C²` solution on `ℝ`** of `secondOrderLinearOp f₂ f₁ f₀ y t = f t`. -/
def IsSecondOrderLinearSol : Prop :=
  ContDiff ℝ 2 y ∧ ∀ t : ℝ, secondOrderLinearOp f₂ f₁ f₀ y t = f t

theorem isSecondOrderLinearSol_def : IsSecondOrderLinearSol f₂ f₁ f₀ f y =
    (ContDiff ℝ 2 y ∧ ∀ t : ℝ, secondOrderLinearOp f₂ f₁ f₀ y t = f t) := rfl

@[simp, grind =] theorem isSecondOrderLinearSol_iff : IsSecondOrderLinearSol f₂ f₁ f₀ f y ↔
    ContDiff ℝ 2 y ∧ ∀ t : ℝ, secondOrderLinearOp f₂ f₁ f₀ y t = f t := Iff.rfl

/-- Bridge between second-order and `n = 2` linear ODE solutions on `s`. -/
theorem isSecondOrderLinearSolOn_iff_nthOrder :
    IsSecondOrderLinearSolOn f₂ f₁ f₀ f s y ↔ IsNthOrderLinearSolOn 2 ![f₀, f₁, f₂] f s y := by
  simp only [isSecondOrderLinearSolOn_iff, isNthOrderLinearSolOn_iff,
    secondOrderLinearOp_eq_nthOrderLinearOp, Nat.cast_ofNat]

/-- Bridge between global second-order and `n = 2` linear ODE solutions on `ℝ`. -/
theorem isSecondOrderLinearSol_iff_nthOrder :
    IsSecondOrderLinearSol f₂ f₁ f₀ f y ↔ IsNthOrderLinearSol 2 ![f₀, f₁, f₂] f y := by
  simp only [isSecondOrderLinearSol_iff, isNthOrderLinearSol_iff,
    secondOrderLinearOp_eq_nthOrderLinearOp, Nat.cast_ofNat]

/-- Global second-order `C²` solutions on `ℝ` coincide with solutions on `Set.univ`. -/
theorem isSecondOrderLinearSol_iff_on_univ :
    IsSecondOrderLinearSol f₂ f₁ f₀ f y ↔ IsSecondOrderLinearSolOn f₂ f₁ f₀ f Set.univ y := by
  simp [contDiff_iff_contDiffAt]
end SolDefs

section SolClosure
variable {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} {f₂ f₁ f₀ f f₁' f₂' y y₁ y₂ yₚ : ℝ → ℝ}
  {s s₁ s₂ : Set ℝ}

/-- Restrict an `n`-th order solution from `s₂` to `s₁ ⊆ s₂`. -/
theorem IsNthOrderLinearSolOn.mono (h : IsNthOrderLinearSolOn n a f s₂ y) (hs : s₁ ⊆ s₂) :
    IsNthOrderLinearSolOn n a f s₁ y := ⟨fun t ht ↦ h.1 t (hs ht), fun t ht ↦ h.2 t (hs ht)⟩

/-- Restrict a global `n`-th order solution to any subset `s ⊆ ℝ`. -/
theorem IsNthOrderLinearSol.on (h : IsNthOrderLinearSol n a f y) (s : Set ℝ) :
    IsNthOrderLinearSolOn n a f s y :=
  ((isNthOrderLinearSol_iff_on_univ n a f y).mp h).mono (subset_univ s)

/-- Restrict a second-order solution from `s₂` to `s₁ ⊆ s₂`. -/
theorem IsSecondOrderLinearSolOn.mono (h : IsSecondOrderLinearSolOn f₂ f₁ f₀ f s₂ y)
    (hs : s₁ ⊆ s₂) : IsSecondOrderLinearSolOn f₂ f₁ f₀ f s₁ y :=
  ⟨fun t ht ↦ h.1 t (hs ht), fun t ht ↦ h.2 t (hs ht)⟩

/-- Restrict a global second-order solution to any subset `s ⊆ ℝ`. -/
theorem IsSecondOrderLinearSol.on (h : IsSecondOrderLinearSol f₂ f₁ f₀ f y) (s : Set ℝ) :
    IsSecondOrderLinearSolOn f₂ f₁ f₀ f s y :=
  ((isSecondOrderLinearSol_iff_on_univ f₂ f₁ f₀ f y).mp h).mono (subset_univ s)

/-- Zero solves the homogeneous `n`-th order linear ODE on any set `s`. -/
theorem isNthOrderLinearSolOn_zero (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (s : Set ℝ) :
    IsNthOrderLinearSolOn n a 0 s 0 :=
  ⟨fun _ _ ↦ contDiffAt_const, fun t _ ↦ nthOrderLinearOp_zero_fun a t⟩

/-- Superposition (additivity) of `n`-th order linear ODE solutions on `s`. -/
theorem IsNthOrderLinearSolOn.add (h₁ : IsNthOrderLinearSolOn n a f₁' s y₁)
    (h₂ : IsNthOrderLinearSolOn n a f₂' s y₂) :
    IsNthOrderLinearSolOn n a (f₁' + f₂') s (y₁ + y₂) :=
  ⟨fun t ht ↦ (h₁.1 t ht).add (h₂.1 t ht), fun t ht ↦ by
    rw [nthOrderLinearOp_add a (h₁.1 t ht) (h₂.1 t ht), h₁.2 t ht, h₂.2 t ht, Pi.add_apply]⟩

/-- Scalar multiplication of an `n`-th order linear ODE solution on `s`. -/
theorem IsNthOrderLinearSolOn.smul (h : IsNthOrderLinearSolOn n a f s y) (c : ℝ) :
    IsNthOrderLinearSolOn n a (c • f) s (c • y) :=
  ⟨fun t ht ↦ (h.1 t ht).const_smul c, fun t ht ↦ by
    rw [nthOrderLinearOp_smul, h.2 t ht, Pi.smul_apply, smul_eq_mul]⟩

/-- Subtraction of `n`-th order linear ODE solutions on `s`. -/
theorem IsNthOrderLinearSolOn.sub (h₁ : IsNthOrderLinearSolOn n a f₁' s y₁)
    (h₂ : IsNthOrderLinearSolOn n a f₂' s y₂) :
    IsNthOrderLinearSolOn n a (f₁' - f₂') s (y₁ - y₂) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using h₁.add (h₂.smul (-1))

/-- Finite-sum superposition of `n`-th order linear ODE solutions on `s`. -/
theorem IsNthOrderLinearSolOn.sum {ι : Type*} {fs ys : ι → ℝ → ℝ} (I : Finset ι)
    (h : ∀ i ∈ I, IsNthOrderLinearSolOn n a (fs i) s (ys i)) :
    IsNthOrderLinearSolOn n a (∑ i ∈ I, fs i) s (∑ i ∈ I, ys i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isNthOrderLinearSolOn_zero n a s
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i I)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Affine solution-space characterization on `s`**: given a particular solution `yₚ` of
`L_n(y) = f` on `s`, `y` solves `L_n(y) = f` on `s` iff `y - yₚ` solves `L_n(u) = 0` on `s`. -/
theorem isNthOrderLinearSolOn_iff_sub_homogeneous (hyₚ : IsNthOrderLinearSolOn n a f s yₚ) :
    IsNthOrderLinearSolOn n a f s y ↔ IsNthOrderLinearSolOn n a 0 s (y - yₚ) :=
  ⟨fun hy ↦ by simpa only [sub_self] using hy.sub hyₚ,
    fun hhom ↦ by simpa only [sub_add_cancel, zero_add] using hhom.add hyₚ⟩

/-- Global affine solution-space characterization for `L_n(y) = f` on `ℝ`. -/
theorem isNthOrderLinearSol_iff_sub_homogeneous (hyₚ : IsNthOrderLinearSol n a f yₚ) :
    IsNthOrderLinearSol n a f y ↔ IsNthOrderLinearSol n a 0 (y - yₚ) := by
  rw [isNthOrderLinearSol_iff_on_univ, isNthOrderLinearSol_iff_on_univ]
  exact isNthOrderLinearSolOn_iff_sub_homogeneous ((isNthOrderLinearSol_iff_on_univ ..).mp hyₚ)

/-- Second-order affine solution-space characterization on `s`. -/
theorem isSecondOrderLinearSolOn_iff_sub_homogeneous
    (hyₚ : IsSecondOrderLinearSolOn f₂ f₁ f₀ f s yₚ) :
    IsSecondOrderLinearSolOn f₂ f₁ f₀ f s y ↔ IsSecondOrderLinearSolOn f₂ f₁ f₀ 0 s (y - yₚ) := by
  rw [isSecondOrderLinearSolOn_iff_nthOrder, isSecondOrderLinearSolOn_iff_nthOrder]
  exact isNthOrderLinearSolOn_iff_sub_homogeneous
    ((isSecondOrderLinearSolOn_iff_nthOrder ..).mp hyₚ)

/-- Global second-order affine solution-space characterization on `ℝ`. -/
theorem isSecondOrderLinearSol_iff_sub_homogeneous (hyₚ : IsSecondOrderLinearSol f₂ f₁ f₀ f yₚ) :
    IsSecondOrderLinearSol f₂ f₁ f₀ f y ↔ IsSecondOrderLinearSol f₂ f₁ f₀ 0 (y - yₚ) := by
  rw [isSecondOrderLinearSol_iff_nthOrder, isSecondOrderLinearSol_iff_nthOrder]
  exact isNthOrderLinearSol_iff_sub_homogeneous ((isSecondOrderLinearSol_iff_nthOrder ..).mp hyₚ)
end SolClosure

section HomSubmodules
variable (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (f₂ f₁ f₀ : ℝ → ℝ) (s : Set ℝ) (y : ℝ → ℝ)
/-- The `ℝ`-submodule of `Cⁿ` homogeneous solutions of `L_n(y) = 0` on `s ⊆ ℝ`. -/
def nthOrderHomSolSubmoduleOn : Submodule ℝ (ℝ → ℝ) where
  carrier := {y | IsNthOrderLinearSolOn n a 0 s y}
  add_mem' {y₁ y₂} h₁ h₂ := by
    change IsNthOrderLinearSolOn n a 0 s (y₁ + y₂)
    simpa only [add_zero] using IsNthOrderLinearSolOn.add h₁ h₂
  zero_mem' := isNthOrderLinearSolOn_zero n a s
  smul_mem' c {y} h := by
    change IsNthOrderLinearSolOn n a 0 s (c • y)
    simpa only [smul_zero] using IsNthOrderLinearSolOn.smul h c

@[simp, grind =] theorem mem_nthOrderHomSolSubmoduleOn_iff :
    y ∈ nthOrderHomSolSubmoduleOn n a s ↔ IsNthOrderLinearSolOn n a 0 s y := Iff.rfl

/-- The `ℝ`-submodule of global `Cⁿ` homogeneous solutions of `L_n(y) = 0` on `ℝ`. -/
def nthOrderHomSolSubmodule : Submodule ℝ (ℝ → ℝ) :=
  (nthOrderHomSolSubmoduleOn n a Set.univ).copy {y | IsNthOrderLinearSol n a 0 y} <|
    Set.ext fun y ↦ isNthOrderLinearSol_iff_on_univ n a 0 y

@[simp, grind =] theorem mem_nthOrderHomSolSubmodule_iff :
    y ∈ nthOrderHomSolSubmodule n a ↔ IsNthOrderLinearSol n a 0 y := Iff.rfl

/-- The `ℝ`-submodule of `C²` homogeneous solutions of `L_2(y) = 0` on `s ⊆ ℝ`. -/
def secondOrderHomSolSubmoduleOn : Submodule ℝ (ℝ → ℝ) :=
  (nthOrderHomSolSubmoduleOn 2 ![f₀, f₁, f₂] s).copy
    {y | IsSecondOrderLinearSolOn f₂ f₁ f₀ 0 s y} <|
    Set.ext fun y ↦ isSecondOrderLinearSolOn_iff_nthOrder f₂ f₁ f₀ 0 s y

@[simp, grind =] theorem mem_secondOrderHomSolSubmoduleOn_iff :
    y ∈ secondOrderHomSolSubmoduleOn f₂ f₁ f₀ s ↔ IsSecondOrderLinearSolOn f₂ f₁ f₀ 0 s y := Iff.rfl

/-- The `ℝ`-submodule of global `C²` homogeneous solutions of `L_2(y) = 0` on `ℝ`. -/
def secondOrderHomSolSubmodule : Submodule ℝ (ℝ → ℝ) :=
  (secondOrderHomSolSubmoduleOn f₂ f₁ f₀ Set.univ).copy
    {y | IsSecondOrderLinearSol f₂ f₁ f₀ 0 y} <|
    Set.ext fun y ↦ isSecondOrderLinearSol_iff_on_univ f₂ f₁ f₀ 0 y

@[simp, grind =] theorem mem_secondOrderHomSolSubmodule_iff :
    y ∈ secondOrderHomSolSubmodule f₂ f₁ f₀ ↔ IsSecondOrderLinearSol f₂ f₁ f₀ 0 y := Iff.rfl
end HomSubmodules

private lemma iteratedDeriv_real_exp (k : ℕ) (t : ℝ) : iteratedDeriv k Real.exp t = Real.exp t := by
  simpa using congrFun (iteratedDeriv_exp_const_mul k 1) t

/-- Positive and negative witnesses for `ODE.IsNthOrderLinearSol`. -/
theorem exists_isNthOrderLinearSol_witnesses (n : ℕ) :
    let a : Fin (n + 1) → ℝ → ℝ := fun _ _ ↦ 1
    let f : ℝ → ℝ := fun t ↦ (n + 1 : ℝ) * Real.exp t
    (∃ y : ℝ → ℝ, y ≠ 0 ∧ IsNthOrderLinearSol n a f y) ∧
      ∃ y : ℝ → ℝ, ¬ IsNthOrderLinearSol n a f y := by
  refine ⟨⟨Real.exp, fun h0 ↦ Real.exp_ne_zero 0 (congrFun h0 0), Real.contDiff_exp,
    fun t ↦ by simp [nthOrderLinearOp_apply, iteratedDeriv_real_exp]⟩, ⟨0, fun h ↦ ?_⟩⟩
  have h0 := h.2 0; rw [nthOrderLinearOp_zero_fun] at h0
  linarith [show (0 : ℝ) < (n + 1 : ℝ) * Real.exp 0 by positivity]

/-- Positive and negative witnesses for `ODE.IsSecondOrderLinearSol`. -/
theorem exists_isSecondOrderLinearSol_witnesses :
    (∃ y : ℝ → ℝ, y ≠ 0 ∧ IsSecondOrderLinearSol (fun _ ↦ 1) 0 (fun _ ↦ -1) 0 y) ∧
      ∃ y : ℝ → ℝ, ¬ IsSecondOrderLinearSol (fun _ ↦ 1) 0 (fun _ ↦ -1) 0 y := by
  refine ⟨⟨Real.exp, fun h0 ↦ Real.exp_ne_zero 0 (congrFun h0 0), Real.contDiff_exp,
    fun t ↦ by simp [secondOrderLinearOp_apply, iteratedDeriv_real_exp]⟩, ⟨fun _ ↦ 1, fun h ↦ ?_⟩⟩
  have h0 := h.2 0; simp [secondOrderLinearOp_apply, iteratedDeriv_const] at h0
end SolutionPredicates

/-! ### 3. Second-Order Variation of Parameters via `TauCeti.scalarWronskian` -/

section VariationOfParameters
private lemma contDiffAt_deriv_of_succ {n : ℕ} {y : ℝ → ℝ} {t : ℝ}
    (hy : ContDiffAt ℝ (n + 1 : ℕ) y t) : ContDiffAt ℝ n (deriv y) t := by
  obtain ⟨f', ⟨u, hu, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hy
  exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp t hf'
    ).congr_of_eventuallyEq (eventually_of_mem hu fun τ hτ ↦ (hff' τ hτ).hasDerivAt.deriv)

private lemma contDiffAt_succ_of_hasDerivAt {n : ℕ} {v v' : ℝ → ℝ} {t : ℝ}
    (hv : ∀ᶠ τ in 𝓝 t, HasDerivAt v (v' τ) τ) (hv' : ContDiffAt ℝ n v' t) :
    ContDiffAt ℝ (n + 1 : ℕ) v t := by
  rcases eventually_iff_exists_mem.mp hv with ⟨u, hu, hvu⟩
  exact contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun τ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v' τ),
      ⟨u, hu, fun τ hτ ↦ (hvu τ hτ).hasFDerivAt⟩,
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ 1).contDiff.contDiffAt).comp t hv'⟩

private lemma hasDerivAt_deriv_of_contDiffAt_two {y : ℝ → ℝ} {t : ℝ} (hy : ContDiffAt ℝ 2 y t) :
    HasDerivAt (deriv y) (iteratedDeriv 2 y t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((contDiffAt_deriv_of_succ (n := 1) hy).differentiableAt (by decide)).hasDerivAt

private lemma eventually_hasDerivAt_of_contDiffAt_two {y : ℝ → ℝ} {t : ℝ}
    (hy : ContDiffAt ℝ 2 y t) : ∀ᶠ τ in 𝓝 t, HasDerivAt y (deriv y τ) τ :=
  (hy.eventually (by decide)).mono fun _ hτ ↦ (hτ.differentiableAt (by decide)).hasDerivAt

private lemma variation_deriv_eventuallyEq {y₁ y₂ v₁ v₂ v₁' v₂' : ℝ → ℝ} {t : ℝ}
    (hy₁ : ContDiffAt ℝ 2 y₁ t) (hy₂ : ContDiffAt ℝ 2 y₂ t)
    (hv₁ : ∀ᶠ τ in 𝓝 t, HasDerivAt v₁ (v₁' τ) τ) (hv₂ : ∀ᶠ τ in 𝓝 t, HasDerivAt v₂ (v₂' τ) τ)
    (horth : ∀ᶠ τ in 𝓝 t, v₁' τ * y₁ τ + v₂' τ * y₂ τ = 0) :
    deriv (fun τ ↦ v₁ τ * y₁ τ + v₂ τ * y₂ τ) =ᶠ[𝓝 t]
      fun τ ↦ v₁ τ * deriv y₁ τ + v₂ τ * deriv y₂ τ := by
  filter_upwards [hv₁, hv₂, eventually_hasDerivAt_of_contDiffAt_two hy₁,
    eventually_hasDerivAt_of_contDiffAt_two hy₂, horth] with τ h1 h2 hd1 hd2 ho
  rw [((h1.fun_mul hd1).fun_add (h2.fun_mul hd2)).deriv]; linear_combination ho

/-- First Cramer parameter derivative `-y₂(t) (f(t) / f₂(t)) / W(y₁, y₂)(t)`. -/
noncomputable def variationParamDeriv₁ (f₂ f y₁ y₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -y₂ t * (f t / f₂ t) / TauCeti.scalarWronskian y₁ (deriv y₁) y₂ (deriv y₂) t

theorem variationParamDeriv₁_def (f₂ f y₁ y₂ : ℝ → ℝ) : variationParamDeriv₁ f₂ f y₁ y₂ =
    fun t ↦ -y₂ t * (f t / f₂ t) / TauCeti.scalarWronskian y₁ (deriv y₁) y₂ (deriv y₂) t := rfl

/-- Second Cramer parameter derivative `y₁(t) (f(t) / f₂(t)) / W(y₁, y₂)(t)`. -/
noncomputable def variationParamDeriv₂ (f₂ f y₁ y₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  y₁ t * (f t / f₂ t) / TauCeti.scalarWronskian y₁ (deriv y₁) y₂ (deriv y₂) t

theorem variationParamDeriv₂_def (f₂ f y₁ y₂ : ℝ → ℝ) : variationParamDeriv₂ f₂ f y₁ y₂ =
    fun t ↦ y₁ t * (f t / f₂ t) / TauCeti.scalarWronskian y₁ (deriv y₁) y₂ (deriv y₂) t := rfl

section VarParamThms
variable {f₂ f₁ f₀ f y₁ y₂ v₁ v₂ v₁' v₂' : ℝ → ℝ}
/-- **Pointwise second-order variation of parameters** (without differentiating `v₁'` or `v₂'`). -/
theorem secondOrder_variationOfParameters {t : ℝ}
    (hy₁ : ContDiffAt ℝ 2 y₁ t) (hy₂ : ContDiffAt ℝ 2 y₂ t)
    (hsol₁ : secondOrderLinearOp f₂ f₁ f₀ y₁ t = 0) (hsol₂ : secondOrderLinearOp f₂ f₁ f₀ y₂ t = 0)
    (hv₁ : ∀ᶠ τ in 𝓝 t, HasDerivAt v₁ (v₁' τ) τ) (hv₂ : ∀ᶠ τ in 𝓝 t, HasDerivAt v₂ (v₂' τ) τ)
    (horth : ∀ᶠ τ in 𝓝 t, v₁' τ * y₁ τ + v₂' τ * y₂ τ = 0)
    (hforce : f₂ t * (v₁' t * deriv y₁ t + v₂' t * deriv y₂ t) = f t) :
    secondOrderLinearOp f₂ f₁ f₀ (fun τ ↦ v₁ τ * y₁ τ + v₂ τ * y₂ τ) t = f t := by
  have hev := variation_deriv_eventuallyEq hy₁ hy₂ hv₁ hv₂ horth
  have hd2t : iteratedDeriv 2 (fun τ ↦ v₁ τ * y₁ τ + v₂ τ * y₂ τ) t =
      v₁' t * deriv y₁ t + v₁ t * iteratedDeriv 2 y₁ t +
        (v₂' t * deriv y₂ t + v₂ t * iteratedDeriv 2 y₂ t) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    exact (((hv₁.self_of_nhds.fun_mul (hasDerivAt_deriv_of_contDiffAt_two hy₁)).fun_add
      (hv₂.self_of_nhds.fun_mul (hasDerivAt_deriv_of_contDiffAt_two hy₂)))).deriv
  simp only [secondOrderLinearOp_apply] at hsol₁ hsol₂ ⊢
  rw [hev.eq_of_nhds, hd2t]; linear_combination v₁ t * hsol₁ + v₂ t * hsol₂ + hforce

/-- **Open-set second-order variation of parameters** yielding a `C²` solution on open `s ⊆ ℝ`. -/
theorem isSecondOrderLinearSolOn_variationOfParameters {s : Set ℝ} (hs : IsOpen s)
    (h₁ : IsSecondOrderLinearSolOn f₂ f₁ f₀ 0 s y₁) (h₂ : IsSecondOrderLinearSolOn f₂ f₁ f₀ 0 s y₂)
    (hv₁ : ∀ t ∈ s, HasDerivAt v₁ (v₁' t) t) (hv₂ : ∀ t ∈ s, HasDerivAt v₂ (v₂' t) t)
    (hv₁' : ContinuousOn v₁' s) (hv₂' : ContinuousOn v₂' s)
    (horth : ∀ t ∈ s, v₁' t * y₁ t + v₂' t * y₂ t = 0)
    (hforce : ∀ t ∈ s, f₂ t * (v₁' t * deriv y₁ t + v₂' t * deriv y₂ t) = f t) :
    IsSecondOrderLinearSolOn f₂ f₁ f₀ f s (fun τ ↦ v₁ τ * y₁ τ + v₂ τ * y₂ τ) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ secondOrder_variationOfParameters (h₁.1 t ht) (h₂.1 t ht)
    (h₁.2 t ht) (h₂.2 t ht) (eventually_of_mem (hs.mem_nhds ht) hv₁)
    (eventually_of_mem (hs.mem_nhds ht) hv₂) (eventually_of_mem (hs.mem_nhds ht) horth)
    (hforce t ht)⟩
  have hmem := hs.mem_nhds ht
  have hv₁e := eventually_of_mem hmem hv₁; have hv₂e := eventually_of_mem hmem hv₂
  refine contDiffAt_succ_of_hasDerivAt (n := 1) ?_
    (((contDiffAt_succ_of_hasDerivAt (n := 0) hv₁e (contDiffAt_zero.mpr ⟨s, hmem, hv₁'⟩)).mul
      (contDiffAt_deriv_of_succ (n := 1) (h₁.1 t ht))).add
      ((contDiffAt_succ_of_hasDerivAt (n := 0) hv₂e (contDiffAt_zero.mpr ⟨s, hmem, hv₂'⟩)).mul
        (contDiffAt_deriv_of_succ (n := 1) (h₂.1 t ht))))
  filter_upwards [hv₁e, hv₂e, eventually_hasDerivAt_of_contDiffAt_two (h₁.1 t ht),
    eventually_hasDerivAt_of_contDiffAt_two (h₂.1 t ht),
    variation_deriv_eventuallyEq (h₁.1 t ht) (h₂.1 t ht) hv₁e hv₂e
      (eventually_of_mem hmem horth)] with τ h1 h2 hd1 hd2 hdv
  rw [← hdv]; exact ((h1.fun_mul hd1).fun_add (h2.fun_mul hd2)).differentiableAt.hasDerivAt

/-- Unconditional orthogonality `v₁'(t) y₁(t) + v₂'(t) y₂(t) = 0` of the Cramer derivatives. -/
theorem variationParamDeriv_orthogonality (f₂ f y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    variationParamDeriv₁ f₂ f y₁ y₂ t * y₁ t + variationParamDeriv₂ f₂ f y₁ y₂ t * y₂ t = 0 := by
  rw [variationParamDeriv₁_def, variationParamDeriv₂_def]; dsimp only; ring

/-- Whenever `f₂(t) ≠ 0` and `TauCeti.scalarWronskian y₁ (deriv y₁) y₂ (deriv y₂) t ≠ 0`, the
Cramer derivatives satisfy `f₂(t) (v₁'(t) y₁'(t) + v₂'(t) y₂'(t)) = f(t)`. -/
theorem variationParamDeriv_forcing {t : ℝ} (hf₂ : f₂ t ≠ 0)
    (hW : TauCeti.scalarWronskian y₁ (deriv y₁) y₂ (deriv y₂) t ≠ 0) :
    f₂ t * (variationParamDeriv₁ f₂ f y₁ y₂ t * deriv y₁ t +
      variationParamDeriv₂ f₂ f y₁ y₂ t * deriv y₂ t) = f t := by
  rw [variationParamDeriv₁_def, variationParamDeriv₂_def]; dsimp only
  set W := TauCeti.scalarWronskian y₁ (deriv y₁) y₂ (deriv y₂) t
  have hW' : y₁ t * deriv y₂ t - deriv y₁ t * y₂ t = W := (TauCeti.scalarWronskian_apply ..).symm
  field_simp [hf₂, hW]; linear_combination f t * hW'

/-- **Explicit Cramer variation of parameters** on an open set `s` where `f₂` and the Wronskian
`TauCeti.scalarWronskian y₁ (deriv y₁) y₂ (deriv y₂)` never vanish. -/
theorem isSecondOrderLinearSolOn_variationOfParameters_cramer {s : Set ℝ} (hs : IsOpen s)
    (h₁ : IsSecondOrderLinearSolOn f₂ f₁ f₀ 0 s y₁) (h₂ : IsSecondOrderLinearSolOn f₂ f₁ f₀ 0 s y₂)
    (hf₂ : ∀ t ∈ s, f₂ t ≠ 0)
    (hW : ∀ t ∈ s, TauCeti.scalarWronskian y₁ (deriv y₁) y₂ (deriv y₂) t ≠ 0)
    (hf₂c : ContinuousOn f₂ s) (hfc : ContinuousOn f s)
    (hv₁ : ∀ t ∈ s, HasDerivAt v₁ (variationParamDeriv₁ f₂ f y₁ y₂ t) t)
    (hv₂ : ∀ t ∈ s, HasDerivAt v₂ (variationParamDeriv₂ f₂ f y₁ y₂ t) t) :
    IsSecondOrderLinearSolOn f₂ f₁ f₀ f s (fun τ ↦ v₁ τ * y₁ τ + v₂ τ * y₂ τ) := by
  have hy₁c : ContinuousOn y₁ s := fun t ht ↦ (h₁.1 t ht).continuousAt.continuousWithinAt
  have hy₂c : ContinuousOn y₂ s := fun t ht ↦ (h₂.1 t ht).continuousAt.continuousWithinAt
  have hdy₁c : ContinuousOn (deriv y₁) s :=
    fun t ht ↦ (contDiffAt_deriv_of_succ (n := 1) (h₁.1 t ht)).continuousAt.continuousWithinAt
  have hdy₂c : ContinuousOn (deriv y₂) s :=
    fun t ht ↦ (contDiffAt_deriv_of_succ (n := 1) (h₂.1 t ht)).continuousAt.continuousWithinAt
  have hWc : ContinuousOn (TauCeti.scalarWronskian y₁ (deriv y₁) y₂ (deriv y₂)) s := by
    rw [TauCeti.scalarWronskian_def]; exact (hy₁c.mul hdy₂c).sub (hdy₁c.mul hy₂c)
  exact isSecondOrderLinearSolOn_variationOfParameters hs h₁ h₂ hv₁ hv₂
    (by rw [variationParamDeriv₁_def]; exact (hy₂c.neg.mul (hfc.div hf₂c hf₂)).div hWc hW)
    (by rw [variationParamDeriv₂_def]; exact (hy₁c.mul (hfc.div hf₂c hf₂)).div hWc hW)
    (fun t _ ↦ variationParamDeriv_orthogonality f₂ f y₁ y₂ t)
    (fun t ht ↦ variationParamDeriv_forcing (hf₂ t ht) (hW t ht))
end VarParamThms
end VariationOfParameters

/-! ### 4. Affine Interval Rescaling `[t₁, t₂] ↔ [-1, 1]` -/

section AffineRescaling

/-- Affine rescaling `[t₁, t₂] → [-1, 1]` defined by `t ↦ 2 * (t - t₁) / (t₂ - t₁) - 1`. -/
noncomputable def affineToUnit (t₁ t₂ t : ℝ) : ℝ := 2 * (t - t₁) / (t₂ - t₁) - 1

/-- Inverse affine rescaling `[-1, 1] → [t₁, t₂]` defined by `x ↦ t₁ + (t₂ - t₁) / 2 * (x + 1)`. -/
noncomputable def unitToAffine (t₁ t₂ x : ℝ) : ℝ := t₁ + (t₂ - t₁) / 2 * (x + 1)

section AffineBasic
variable (t₁ t₂ : ℝ)
theorem affineToUnit_def (t : ℝ) : affineToUnit t₁ t₂ t = 2 * (t - t₁) / (t₂ - t₁) - 1 := rfl

theorem unitToAffine_def (x : ℝ) : unitToAffine t₁ t₂ x = t₁ + (t₂ - t₁) / 2 * (x + 1) := rfl

@[simp, grind =] theorem affineToUnit_left : affineToUnit t₁ t₂ t₁ = -1 := by
  rw [affineToUnit_def]; simp

@[simp, grind =] theorem unitToAffine_neg_one : unitToAffine t₁ t₂ (-1) = t₁ := by
  rw [unitToAffine_def]; ring

@[simp, grind =] theorem unitToAffine_one : unitToAffine t₁ t₂ 1 = t₂ := by
  rw [unitToAffine_def]; ring

/-- Derivative of `ODE.affineToUnit t₁ t₂`. -/
theorem hasDerivAt_affineToUnit (t : ℝ) : HasDerivAt (affineToUnit t₁ t₂) (2 / (t₂ - t₁)) t := by
  change HasDerivAt (fun τ ↦ 2 * (τ - t₁) / (t₂ - t₁) - 1) (2 / (t₂ - t₁)) t
  simpa only [mul_one] using
    ((((hasDerivAt_id' t).sub_const t₁).const_mul 2).div_const (t₂ - t₁)).sub_const 1

/-- Derivative of `ODE.unitToAffine t₁ t₂`. -/
theorem hasDerivAt_unitToAffine (x : ℝ) : HasDerivAt (unitToAffine t₁ t₂) ((t₂ - t₁) / 2) x := by
  change HasDerivAt (fun u ↦ t₁ + (t₂ - t₁) / 2 * (u + 1)) ((t₂ - t₁) / 2) x
  simpa only [mul_one] using
    (((hasDerivAt_id' x).add_const 1).const_mul ((t₂ - t₁) / 2)).const_add t₁

/-- Smoothness of `ODE.affineToUnit t₁ t₂`. -/
theorem contDiff_affineToUnit {n : WithTop ℕ∞} : ContDiff ℝ n (affineToUnit t₁ t₂) :=
  ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const (t₂ - t₁)).sub contDiff_const

/-- Smoothness of `ODE.unitToAffine t₁ t₂`. -/
theorem contDiff_unitToAffine {n : WithTop ℕ∞} : ContDiff ℝ n (unitToAffine t₁ t₂) :=
  contDiff_const.add (contDiff_const.mul (contDiff_id.add contDiff_const))
end AffineBasic

/-- `ODE.affineToUnit` sends `t₂` to `1` whenever `t₁ ≠ t₂`. -/
theorem affineToUnit_right {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) : affineToUnit t₁ t₂ t₂ = 1 := by
  rw [affineToUnit_def]; have hd : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h.symm; field_simp [hd]; ring

/-- Left-inverse identity `affineToUnit t₁ t₂ (unitToAffine t₁ t₂ x) = x` for `t₁ ≠ t₂`. -/
theorem affineToUnit_unitToAffine {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (x : ℝ) :
    affineToUnit t₁ t₂ (unitToAffine t₁ t₂ x) = x := by
  rw [affineToUnit_def, unitToAffine_def]
  have hd : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h.symm; field_simp [hd]; ring

/-- Right-inverse identity `unitToAffine t₁ t₂ (affineToUnit t₁ t₂ t) = t` for `t₁ ≠ t₂`. -/
theorem unitToAffine_affineToUnit {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (t : ℝ) :
    unitToAffine t₁ t₂ (affineToUnit t₁ t₂ t) = t := by
  rw [unitToAffine_def, affineToUnit_def]
  have hd : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h.symm; field_simp [hd]; ring

/-- Interval membership equivalence for `ODE.affineToUnit` when `t₁ < t₂`. -/
theorem affineToUnit_mem_Icc_iff {t₁ t₂ t : ℝ} (h : t₁ < t₂) :
    affineToUnit t₁ t₂ t ∈ Set.Icc (-1 : ℝ) 1 ↔ t ∈ Set.Icc t₁ t₂ := by
  rw [affineToUnit_def, Set.mem_Icc, Set.mem_Icc]; have hd : 0 < t₂ - t₁ := sub_pos.mpr h
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨by linarith [(le_div_iff₀ hd).mp (show 0 ≤ 2 * (t - t₁) / (t₂ - t₁) by linarith)],
      by linarith [(div_le_iff₀ hd).mp (show 2 * (t - t₁) / (t₂ - t₁) ≤ 2 by linarith)]⟩
  · exact ⟨by linarith [div_nonneg (show 0 ≤ 2 * (t - t₁) by linarith) hd.le],
      by linarith [(div_le_iff₀ hd).mpr (show 2 * (t - t₁) ≤ 2 * (t₂ - t₁) by linarith)]⟩

/-- Interval membership equivalence for `ODE.unitToAffine` when `t₁ < t₂`. -/
theorem unitToAffine_mem_Icc_iff {t₁ t₂ x : ℝ} (h : t₁ < t₂) :
    unitToAffine t₁ t₂ x ∈ Set.Icc t₁ t₂ ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [← affineToUnit_mem_Icc_iff h, affineToUnit_unitToAffine h.ne]

/-- Explicit coordinate bijection `ℝ ≃ ℝ` mapping `[t₁, t₂]` to `[-1, 1]` for `t₁ ≠ t₂`. -/
noncomputable def affineToUnitEquiv {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) : ℝ ≃ ℝ :=
  ⟨affineToUnit t₁ t₂, unitToAffine t₁ t₂, unitToAffine_affineToUnit h, affineToUnit_unitToAffine h⟩

@[simp, grind =] theorem affineToUnitEquiv_apply {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (t : ℝ) :
    affineToUnitEquiv h t = affineToUnit t₁ t₂ t := rfl

@[simp, grind =] theorem affineToUnitEquiv_symm_apply {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (x : ℝ) :
    (affineToUnitEquiv h).symm x = unitToAffine t₁ t₂ x := rfl

private lemma deriv_comp_affine_line (a b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun τ ↦ g (a * τ + b)) t = a * deriv g (a * t + b) := by
  change deriv ((fun u ↦ g (u + b)) ∘ (a * ·)) t = _
  simpa only [Function.comp_def, deriv_comp_add_const, smul_eq_mul] using
    deriv_comp_mul_left a (f := fun u ↦ g (u + b)) (x := t)

private lemma iteratedDeriv_two_comp_affine_line (a b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 2 (fun τ ↦ g (a * τ + b)) t = a ^ 2 * iteratedDeriv 2 g (a * t + b) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun τ ↦ g (a * τ + b)) = fun τ ↦ a * deriv g (a * τ + b) from
      funext fun τ ↦ deriv_comp_affine_line a b g τ, deriv_const_mul_field']
  dsimp only; rw [deriv_comp_affine_line, iteratedDeriv_succ, iteratedDeriv_one]; ring

private lemma affineToUnit_eq_linear (t₁ t₂ τ : ℝ) :
    affineToUnit t₁ t₂ τ = (2 / (t₂ - t₁)) * τ + (-2 * t₁ / (t₂ - t₁) - 1) := by
  rw [affineToUnit_def]; ring

private lemma unitToAffine_eq_linear (t₁ t₂ u : ℝ) :
    unitToAffine t₁ t₂ u = ((t₂ - t₁) / 2) * u + (t₁ + (t₂ - t₁) / 2) := by
  rw [unitToAffine_def]; ring

/-- First-derivative chain rule for `Y ∘ ODE.affineToUnit t₁ t₂`. -/
theorem deriv_comp_affineToUnit (t₁ t₂ : ℝ) (Y : ℝ → ℝ) (t : ℝ) :
    deriv (fun τ ↦ Y (affineToUnit t₁ t₂ τ)) t =
      (2 / (t₂ - t₁)) * deriv Y (affineToUnit t₁ t₂ t) := by
  simp_rw [affineToUnit_eq_linear]; exact deriv_comp_affine_line _ _ Y t

/-- Second-derivative chain rule for `Y ∘ ODE.affineToUnit t₁ t₂`. -/
theorem iteratedDeriv_two_comp_affineToUnit (t₁ t₂ : ℝ) (Y : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 2 (fun τ ↦ Y (affineToUnit t₁ t₂ τ)) t =
      (4 / (t₂ - t₁) ^ 2) * iteratedDeriv 2 Y (affineToUnit t₁ t₂ t) := by
  simp_rw [affineToUnit_eq_linear]; rw [iteratedDeriv_two_comp_affine_line, div_pow]; norm_num

/-- First-derivative chain rule for `y ∘ ODE.unitToAffine t₁ t₂`. -/
theorem deriv_comp_unitToAffine (t₁ t₂ : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    deriv (fun u ↦ y (unitToAffine t₁ t₂ u)) x =
      ((t₂ - t₁) / 2) * deriv y (unitToAffine t₁ t₂ x) := by
  simp_rw [unitToAffine_eq_linear]; exact deriv_comp_affine_line _ _ y x

/-- Second-derivative chain rule for `y ∘ ODE.unitToAffine t₁ t₂`. -/
theorem iteratedDeriv_two_comp_unitToAffine (t₁ t₂ : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 (fun u ↦ y (unitToAffine t₁ t₂ u)) x =
      ((t₂ - t₁) ^ 2 / 4) * iteratedDeriv 2 y (unitToAffine t₁ t₂ x) := by
  simp_rw [unitToAffine_eq_linear]; rw [iteratedDeriv_two_comp_affine_line, div_pow]; norm_num

/-- The **rescaled second-order linear differential operator** on `[-1, 1]` corresponding to
`ODE.secondOrderLinearOp f₂ f₁ f₀` on `[t₁, t₂]`. -/
noncomputable def rescaledSecondOrderOp (t₁ t₂ : ℝ) (f₂ f₁ f₀ : ℝ → ℝ) (Y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (4 / (t₂ - t₁) ^ 2) * f₂ (unitToAffine t₁ t₂ x) * iteratedDeriv 2 Y x +
    (2 / (t₂ - t₁)) * f₁ (unitToAffine t₁ t₂ x) * deriv Y x + f₀ (unitToAffine t₁ t₂ x) * Y x

theorem rescaledSecondOrderOp_def (t₁ t₂ : ℝ) (f₂ f₁ f₀ Y : ℝ → ℝ) :
    rescaledSecondOrderOp t₁ t₂ f₂ f₁ f₀ Y =
      fun x ↦ (4 / (t₂ - t₁) ^ 2) * f₂ (unitToAffine t₁ t₂ x) * iteratedDeriv 2 Y x +
        (2 / (t₂ - t₁)) * f₁ (unitToAffine t₁ t₂ x) * deriv Y x +
        f₀ (unitToAffine t₁ t₂ x) * Y x := rfl

@[simp, grind =] theorem rescaledSecondOrderOp_apply (t₁ t₂ : ℝ) (f₂ f₁ f₀ Y : ℝ → ℝ) (x : ℝ) :
    rescaledSecondOrderOp t₁ t₂ f₂ f₁ f₀ Y x =
      (4 / (t₂ - t₁) ^ 2) * f₂ (unitToAffine t₁ t₂ x) * iteratedDeriv 2 Y x +
        (2 / (t₂ - t₁)) * f₁ (unitToAffine t₁ t₂ x) * deriv Y x +
        f₀ (unitToAffine t₁ t₂ x) * Y x := rfl

/-- Bridge expressing `ODE.rescaledSecondOrderOp` as an instance of `ODE.secondOrderLinearOp`. -/
theorem rescaledSecondOrderOp_eq_secondOrderLinearOp (t₁ t₂ : ℝ) (f₂ f₁ f₀ Y : ℝ → ℝ) (x : ℝ) :
    rescaledSecondOrderOp t₁ t₂ f₂ f₁ f₀ Y x =
      secondOrderLinearOp (fun u ↦ (4 / (t₂ - t₁) ^ 2) * f₂ (unitToAffine t₁ t₂ u))
        (fun u ↦ (2 / (t₂ - t₁)) * f₁ (unitToAffine t₁ t₂ u))
        (fun u ↦ f₀ (unitToAffine t₁ t₂ u)) Y x := rfl

/-- Pointwise pullback identity for `ODE.secondOrderLinearOp` under `ODE.affineToUnit`. -/
theorem secondOrderLinearOp_comp_affineToUnit {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (f₂ f₁ f₀ Y : ℝ → ℝ)
    (t : ℝ) : secondOrderLinearOp f₂ f₁ f₀ (fun τ ↦ Y (affineToUnit t₁ t₂ τ)) t =
      rescaledSecondOrderOp t₁ t₂ f₂ f₁ f₀ Y (affineToUnit t₁ t₂ t) := by
  simp only [secondOrderLinearOp_apply, rescaledSecondOrderOp_apply,
    iteratedDeriv_two_comp_affineToUnit, deriv_comp_affineToUnit, unitToAffine_affineToUnit h]; ring

/-- Pointwise pushforward identity for `ODE.rescaledSecondOrderOp` under `ODE.unitToAffine`. -/
theorem rescaledSecondOrderOp_comp_unitToAffine {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (f₂ f₁ f₀ y : ℝ → ℝ)
    (x : ℝ) : rescaledSecondOrderOp t₁ t₂ f₂ f₁ f₀ (fun u ↦ y (unitToAffine t₁ t₂ u)) x =
      secondOrderLinearOp f₂ f₁ f₀ y (unitToAffine t₁ t₂ x) := by
  simp only [rescaledSecondOrderOp_apply, secondOrderLinearOp_apply,
    iteratedDeriv_two_comp_unitToAffine, deriv_comp_unitToAffine]
  have hd : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h.symm; field_simp [hd]

/-- **Exact `C²` solution equivalence under affine interval rescaling `[t₁, t₂] ↔ [-1, 1]`**:
for `t₁ < t₂`, `y` solves `L_2(y) = f` on `[t₁, t₂]` iff `Y(x) = y(unitToAffine t₁ t₂ x)` is `C²`
on `[-1, 1]` and satisfies `rescaledSecondOrderOp t₁ t₂ f₂ f₁ f₀ Y x = f (unitToAffine t₁ t₂ x)`. -/
theorem isSecondOrderLinearSolOn_Icc_iff_rescaled {t₁ t₂ : ℝ} (h : t₁ < t₂)
    (f₂ f₁ f₀ f y : ℝ → ℝ) :
    IsSecondOrderLinearSolOn f₂ f₁ f₀ f (Set.Icc t₁ t₂) y ↔
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ 2 (fun u ↦ y (unitToAffine t₁ t₂ u)) x) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          rescaledSecondOrderOp t₁ t₂ f₂ f₁ f₀ (fun u ↦ y (unitToAffine t₁ t₂ u)) x =
            f (unitToAffine t₁ t₂ x) := by
  refine ⟨fun ⟨hC2, heq⟩ ↦ ⟨fun x hx ↦ (hC2 _ ((unitToAffine_mem_Icc_iff h).mpr hx)).comp x
      (contDiff_unitToAffine t₁ t₂).contDiffAt, fun x hx ↦ by
        rw [rescaledSecondOrderOp_comp_unitToAffine h.ne]
        exact heq _ ((unitToAffine_mem_Icc_iff h).mpr hx)⟩,
    fun ⟨hC2, heq⟩ ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have hid : (fun τ ↦ y (unitToAffine t₁ t₂ (affineToUnit t₁ t₂ τ))) = y :=
      funext fun τ ↦ by rw [unitToAffine_affineToUnit h.ne]
    simpa only [Function.comp_def, hid] using
      (hC2 _ ((affineToUnit_mem_Icc_iff h).mpr ht)).comp t (contDiff_affineToUnit t₁ t₂).contDiffAt
  · have hx := heq _ ((affineToUnit_mem_Icc_iff h).mpr ht)
    rwa [rescaledSecondOrderOp_comp_unitToAffine h.ne, unitToAffine_affineToUnit h.ne] at hx
end AffineRescaling

/-! ### 5. Exact Closed-Form Classifications of Constant-Coefficient and Cauchy–Euler ODEs -/

section SecondOrderClassification

private lemma hasDerivAt_exp_const_mul (r t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (r * s)) (Real.exp (r * t) * r) t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul r).exp

private lemma exp_mul_exp_neg_mul (r t a : ℝ) :
    Real.exp (r * t) * (Real.exp ((-r) * t) * a) = a := by
  rw [← mul_assoc, ← Real.exp_add, show r * t + -r * t = 0 by ring, Real.exp_zero, one_mul]

private lemma deriv_exp_mul_fun {r : ℝ} {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (t : ℝ) :
    deriv (fun s ↦ Real.exp (r * s) * y s) t = Real.exp (r * t) * (deriv y t + r * y t) := by
  rw [((hasDerivAt_exp_const_mul r t).fun_mul (hy.differentiable (by decide) t).hasDerivAt).deriv]
  ring

private lemma iteratedDeriv_two_exp_mul_fun {r : ℝ} {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.exp (r * s) * y s) t =
      Real.exp (r * t) * (iteratedDeriv 2 y t + 2 * r * deriv y t + r ^ 2 * y t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s ↦ Real.exp (r * s) * y s) = fun s ↦ Real.exp (r * s) * (deriv y s + r * y s)
      from funext fun s ↦ deriv_exp_mul_fun hy s,
    ((hasDerivAt_exp_const_mul r t).fun_mul
      ((hasDerivAt_deriv_of_contDiffAt_two (hy.contDiffAt (x := t))).fun_add
        ((hy.differentiable (by decide) t).hasDerivAt.const_mul r))).deriv]; ring

private lemma is_const_of_hasDerivAt_zero {g : ℝ → ℝ} (hg : ∀ t, HasDerivAt g 0 t) (t : ℝ) :
    g t = g 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0

private lemma isSol_const_exp (b c r : ℝ) (hr : r ^ 2 + b * r + c = 0) :
    IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b) (fun _ ↦ c) 0 (fun s ↦ Real.exp (r * s)) :=
  ⟨Real.contDiff_exp.comp (contDiff_const.mul contDiff_id), fun t ↦ by
    simp only [secondOrderLinearOp_apply, congrFun (iteratedDeriv_exp_const_mul 2 r) t,
      (hasDerivAt_exp_const_mul r t).deriv, Pi.zero_apply]
    linear_combination Real.exp (r * t) * hr⟩

/-- **Double real root classification**: `y` is a global `C²` solution of
`y'' - 2 r y' + r² y = 0` on `ℝ` iff `y(t) = (c₁ + c₂ t) exp(r t)` for some `c₁, c₂ ∈ ℝ`. -/
theorem isSecondOrderLinearSol_const_doubleRoot_iff (r : ℝ) (y : ℝ → ℝ) :
    IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ -(2 * r)) (fun _ ↦ r ^ 2) 0 y ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ, y t = (c₁ + c₂ * t) * Real.exp (r * t) := by
  constructor
  · rintro ⟨hy, heq⟩
    set u : ℝ → ℝ := fun s ↦ Real.exp ((-r) * s) * y s
    have huC2 : ContDiff ℝ 2 u :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hy
    have hu2 : ∀ t, iteratedDeriv 2 u t = 0 := fun t ↦ by
      rw [iteratedDeriv_two_exp_mul_fun hy t]
      have ht := heq t; simp only [secondOrderLinearOp_apply, Pi.zero_apply] at ht
      linear_combination Real.exp ((-r) * t) * ht
    have hdu : ∀ t, deriv u t = deriv u 0 := fun t ↦ is_const_of_hasDerivAt_zero (fun s ↦ by
      rw [← hu2 s]; exact hasDerivAt_deriv_of_contDiffAt_two huC2.contDiffAt) t
    refine ⟨u 0, deriv u 0, fun t ↦ ?_⟩
    have h0 := is_const_of_hasDerivAt_zero (g := fun τ ↦ u τ - deriv u 0 * τ) (fun s ↦ by
      have h1 : HasDerivAt u (deriv u 0) s := by
        rw [← hdu s]; exact (huC2.differentiable (by decide) s).hasDerivAt
      simpa only [mul_one, sub_self] using h1.fun_sub ((hasDerivAt_id' s).const_mul (deriv u 0))) t
    rw [← exp_mul_exp_neg_mul r t (y t)]; change Real.exp (r * t) * u t = _
    rw [show u t = u 0 + deriv u 0 * t by linarith, mul_comm]
  · rintro ⟨c₁, c₂, hy⟩
    rw [show y = fun t ↦ Real.exp (r * t) * (c₁ + c₂ * t) from
      funext fun t ↦ by rw [hy t, mul_comm]]
    have hlin : ContDiff ℝ 2 (fun t : ℝ ↦ c₁ + c₂ * t) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    refine ⟨(Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hlin, fun t ↦ ?_⟩
    simp only [secondOrderLinearOp_apply, Pi.zero_apply]
    rw [iteratedDeriv_two_exp_mul_fun hlin t, deriv_exp_mul_fun hlin t,
      show deriv (fun s ↦ c₁ + c₂ * s) t = c₂ by
        simpa only [mul_one] using (((hasDerivAt_id' t).const_mul c₂).const_add c₁).deriv,
      show iteratedDeriv 2 (fun s ↦ c₁ + c₂ * s) t = 0 by
        simpa only [smul_eq_mul, mul_comm _ c₂, Pi.zero_apply] using
          congrFun (TauCeti.iteratedDeriv_two_const_add_smul c₁ c₂) t]; ring

/-- **Distinct real roots classification**: for `r₁ ≠ r₂`, `y` is a global `C²` solution of
`y'' - (r₁ + r₂) y' + (r₁ r₂) y = 0` on `ℝ` iff `y(t) = c₁ exp(r₁ t) + c₂ exp(r₂ t)`. -/
theorem isSecondOrderLinearSol_const_distinctRoots_iff {r₁ r₂ : ℝ} (h : r₁ ≠ r₂) (y : ℝ → ℝ) :
    IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ -(r₁ + r₂)) (fun _ ↦ r₁ * r₂) 0 y ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ, y t = c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t) := by
  constructor
  · rintro ⟨hy, heq⟩
    set z : ℝ → ℝ := fun t ↦ deriv y t - r₁ * y t
    have hz : ∀ t, HasDerivAt z (r₂ * z t) t := fun t ↦
      ((hasDerivAt_deriv_of_contDiffAt_two (hy.contDiffAt (x := t))).fun_sub
        ((hy.differentiable (by decide) t).hasDerivAt.const_mul r₁)).congr_deriv <| by
          have ht := heq t; simp only [secondOrderLinearOp_apply, Pi.zero_apply] at ht
          dsimp only [z]; linarith
    have hzt : ∀ t, z t = z 0 * Real.exp (r₂ * t) := fun t ↦ by
      have hz0 : Real.exp ((-r₂) * t) * z t = z 0 := by
        simpa only [mul_zero, Real.exp_zero, one_mul] using is_const_of_hasDerivAt_zero (fun s ↦
          ((hasDerivAt_exp_const_mul (-r₂) s).fun_mul (hz s)).congr_deriv (by ring)) t
      rw [← exp_mul_exp_neg_mul r₂ t (z t), hz0, mul_comm]
    have hd : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h.symm
    set c₂ : ℝ := z 0 / (r₂ - r₁)
    set w : ℝ → ℝ := fun t ↦ Real.exp ((-r₁) * t) * y t - c₂ * Real.exp ((r₂ - r₁) * t)
    have hw : ∀ t, w t = w 0 := fun t ↦ is_const_of_hasDerivAt_zero (fun s ↦ by
      have h1 : HasDerivAt (fun τ ↦ Real.exp ((-r₁) * τ) * y τ) (Real.exp ((-r₁) * s) * z s) s :=
        ((hasDerivAt_exp_const_mul (-r₁) s).fun_mul
          (hy.differentiable (by decide) s).hasDerivAt).congr_deriv (by dsimp only [z]; ring)
      refine (h1.fun_sub ((hasDerivAt_exp_const_mul (r₂ - r₁) s).const_mul c₂)).congr_deriv ?_
      rw [hzt s, mul_left_comm, ← Real.exp_add, show (-r₁) * s + r₂ * s = (r₂ - r₁) * s by ring,
        show c₂ * (Real.exp ((r₂ - r₁) * s) * (r₂ - r₁)) =
          (c₂ * (r₂ - r₁)) * Real.exp ((r₂ - r₁) * s) by ring, div_mul_cancel₀ (z 0) hd, sub_self])
      t
    refine ⟨w 0, c₂, fun t ↦ ?_⟩
    rw [← exp_mul_exp_neg_mul r₁ t (y t),
      show Real.exp ((-r₁) * t) * y t = w 0 + c₂ * Real.exp ((r₂ - r₁) * t) by linarith [hw t],
      mul_add, mul_comm (Real.exp (r₁ * t)) (w 0), mul_left_comm, ← Real.exp_add,
      show r₁ * t + (r₂ - r₁) * t = r₂ * t by ring]
  · rintro ⟨c₁, c₂, hy⟩
    rw [show y = c₁ • (fun t ↦ Real.exp (r₁ * t)) + c₂ • (fun t ↦ Real.exp (r₂ * t)) from
      funext fun t ↦ by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hy t]
    exact (secondOrderHomSolSubmodule ..).add_mem
      ((secondOrderHomSolSubmodule ..).smul_mem c₁ (isSol_const_exp _ _ r₁ (by ring)))
      ((secondOrderHomSolSubmodule ..).smul_mem c₂ (isSol_const_exp _ _ r₂ (by ring)))

/-- **Complex conjugate roots classification**: for `ω ≠ 0`, `y` is a global `C²` solution of
`y'' - 2 α y' + (α² + ω²) y = 0` on `ℝ` iff `y(t) = exp(α t) (c₁ cos(ω t) + c₂ sin(ω t))`. -/
theorem isSecondOrderLinearSol_const_complexRoots_iff (α : ℝ) {ω : ℝ} (hω : ω ≠ 0) (y : ℝ → ℝ) :
    IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ -(2 * α)) (fun _ ↦ α ^ 2 + ω ^ 2) 0 y ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ,
        y t = Real.exp (α * t) * (c₁ * Real.cos (ω * t) + c₂ * Real.sin (ω * t)) := by
  constructor
  · rintro ⟨hy, heq⟩
    set u : ℝ → ℝ := fun s ↦ Real.exp ((-α) * s) * y s
    have hu : IsHarmonicOscillatorSol ω u := isHarmonicOscillatorSol_iff.mpr
      ⟨(Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hy, fun t ↦ by
        rw [iteratedDeriv_two_exp_mul_fun hy t, smul_eq_mul]
        have ht := heq t; simp only [secondOrderLinearOp_apply, Pi.zero_apply] at ht
        dsimp only [u]; linear_combination Real.exp ((-α) * t) * ht⟩
    obtain ⟨c₁, c₂, hc⟩ := (isHarmonicOscillatorSol_iff_exists_cos_sin hω).mp hu
    refine ⟨c₁, c₂, fun t ↦ ?_⟩
    rw [← exp_mul_exp_neg_mul α t (y t)]; change Real.exp (α * t) * u t = _
    simpa only [smul_eq_mul, mul_comm] using congrArg (Real.exp (α * t) * ·) (hc t)
  · rintro ⟨c₁, c₂, hy⟩
    set u : ℝ → ℝ := fun t ↦ c₁ * Real.cos (ω * t) + c₂ * Real.sin (ω * t)
    have hu := isHarmonicOscillatorSol_iff.mp <|
      (isHarmonicOscillatorSol_iff_exists_cos_sin (f := u) hω).mpr
        ⟨c₁, c₂, fun t ↦ by simp only [u, smul_eq_mul, mul_comm]⟩
    rw [show y = fun t ↦ Real.exp (α * t) * u t from funext hy]
    refine ⟨(Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hu.1, fun t ↦ ?_⟩
    simp only [secondOrderLinearOp_apply, Pi.zero_apply]
    rw [iteratedDeriv_two_exp_mul_fun hu.1 t, deriv_exp_mul_fun hu.1 t]
    have hu2 : iteratedDeriv 2 u t + ω ^ 2 * u t = 0 := by simpa only [smul_eq_mul] using hu.2 t
    linear_combination Real.exp (α * t) * hu2

/-- **Logarithmic Cauchy–Euler reduction on `(0, ∞)`**: `y` is a `C²` solution of
`t² y'' + b t y' + c y = 0` on `Set.Ioi 0` iff `v(s) = y(exp s)` solves
`v'' + (b - 1) v' + c v = 0` on `ℝ`. -/
theorem isSecondOrderLinearSolOn_Ioi_cauchyEuler_iff (b c : ℝ) (y : ℝ → ℝ) :
    IsSecondOrderLinearSolOn (fun t ↦ t ^ 2) (fun t ↦ b * t) (fun _ ↦ c) 0 (Set.Ioi 0) y ↔
      IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b - 1) (fun _ ↦ c) 0
        (fun s ↦ y (Real.exp s)) := by
  constructor
  · rintro ⟨hC2, heq⟩
    refine ⟨contDiff_iff_contDiffAt.mpr fun s ↦
      (hC2 (Real.exp s) (Real.exp_pos s)).comp s Real.contDiff_exp.contDiffAt, fun s ↦ ?_⟩
    have hexp : Real.exp s ∈ Set.Ioi (0 : ℝ) := Real.exp_pos s
    have hd1 : deriv (fun u ↦ y (Real.exp u)) s = Real.exp s * deriv y (Real.exp s) := by
      have h := ((hC2 _ hexp).differentiableAt (by decide)).hasDerivAt.comp s
        (Real.hasDerivAt_exp s)
      change deriv (y ∘ Real.exp) s = _; rw [h.deriv, mul_comm]
    have hd2 : iteratedDeriv 2 (fun u ↦ y (Real.exp u)) s =
        Real.exp s * deriv y (Real.exp s) + Real.exp s ^ 2 * iteratedDeriv 2 y (Real.exp s) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      exact TauCeti.deriv_deriv_comp_exp
        (hasDerivAt_deriv_of_contDiffAt_two (hC2 _ hexp)).differentiableAt
    have hsol := heq (Real.exp s) hexp
    simp only [secondOrderLinearOp_apply, Pi.zero_apply] at hsol ⊢
    rw [hd1, hd2]; linear_combination hsol
  · rintro ⟨hvC2, heq⟩
    set v : ℝ → ℝ := fun s ↦ y (Real.exp s)
    have hlog_eq : ∀ t ∈ Set.Ioi (0 : ℝ), y =ᶠ[𝓝 t] fun τ ↦ v (Real.log τ) := fun t ht ↦
      eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun τ hτ ↦ by simp only [v, Real.exp_log hτ]
    refine ⟨fun t ht ↦ (hvC2.contDiffAt.comp t
      (Real.contDiffAt_log.mpr (Set.mem_Ioi.mp ht).ne')).congr_of_eventuallyEq (hlog_eq t ht),
      fun t ht ↦ ?_⟩
    have htne : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    rw [secondOrderLinearOp_congr_nhds _ _ _ (hlog_eq t ht)]
    have hd1 := TauCeti.mul_deriv_comp_log (v := v) htne
    have hd2 : t ^ 2 * iteratedDeriv 2 (fun τ ↦ v (Real.log τ)) t =
        iteratedDeriv 2 v (Real.log t) - deriv v (Real.log t) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      exact TauCeti.sq_mul_deriv_deriv_comp_log
        (hasDerivAt_deriv_of_contDiffAt_two hvC2.contDiffAt).differentiableAt htne
    have hsol := heq (Real.log t); simp only [secondOrderLinearOp_apply, Pi.zero_apply] at hsol ⊢
    rw [hd2, mul_assoc b t, hd1]; linear_combination hsol

private lemma exp_mul_log_eq_rpow {t : ℝ} (ht : 0 < t) (r : ℝ) :
    Real.exp (r * Real.log t) = t ^ r := by rw [Real.rpow_def_of_pos ht, mul_comm]

private lemma exp_rpow_eq_exp_mul (s r : ℝ) : (Real.exp s) ^ r = Real.exp (r * s) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp, mul_comm]

/-- **Cauchy–Euler distinct real roots classification on `(0, ∞)`**: for `r₁ ≠ r₂`, `y` solves
`t² y'' + (1 - r₁ - r₂) t y' + (r₁ r₂) y = 0` on `Set.Ioi 0` iff `y(t) = c₁ t^{r₁} + c₂ t^{r₂}`. -/
theorem isSecondOrderLinearSolOn_Ioi_cauchyEuler_distinctRoots_iff {r₁ r₂ : ℝ} (h : r₁ ≠ r₂)
    (y : ℝ → ℝ) :
    IsSecondOrderLinearSolOn (fun t ↦ t ^ 2) (fun t ↦ (1 - r₁ - r₂) * t) (fun _ ↦ r₁ * r₂) 0
        (Set.Ioi 0) y ↔ ∃ c₁ c₂ : ℝ, ∀ t > 0, y t = c₁ * t ^ r₁ + c₂ * t ^ r₂ := by
  rw [isSecondOrderLinearSolOn_Ioi_cauchyEuler_iff,
    show (fun _ : ℝ ↦ (1 - r₁ - r₂) - 1) = fun _ ↦ -(r₁ + r₂) from funext fun _ ↦ by ring,
    isSecondOrderLinearSol_const_distinctRoots_iff h]
  refine ⟨fun ⟨c₁, c₂, hv⟩ ↦ ⟨c₁, c₂, fun t ht ↦ ?_⟩, fun ⟨c₁, c₂, hy⟩ ↦ ⟨c₁, c₂, fun s ↦ ?_⟩⟩
  · simpa only [Real.exp_log ht, exp_mul_log_eq_rpow ht] using hv (Real.log t)
  · simpa only [exp_rpow_eq_exp_mul] using hy (Real.exp s) (Real.exp_pos s)

/-- **Cauchy–Euler double real root classification on `(0, ∞)`**: `y` solves
`t² y'' + (1 - 2 r) t y' + r² y = 0` on `Set.Ioi 0` iff `y(t) = (c₁ + c₂ log t) t^r`. -/
theorem isSecondOrderLinearSolOn_Ioi_cauchyEuler_doubleRoot_iff (r : ℝ) (y : ℝ → ℝ) :
    IsSecondOrderLinearSolOn (fun t ↦ t ^ 2) (fun t ↦ (1 - 2 * r) * t) (fun _ ↦ r ^ 2) 0
        (Set.Ioi 0) y ↔ ∃ c₁ c₂ : ℝ, ∀ t > 0, y t = (c₁ + c₂ * Real.log t) * t ^ r := by
  rw [isSecondOrderLinearSolOn_Ioi_cauchyEuler_iff,
    show (fun _ : ℝ ↦ (1 - 2 * r) - 1) = fun _ ↦ -(2 * r) from funext fun _ ↦ by ring,
    isSecondOrderLinearSol_const_doubleRoot_iff r]
  refine ⟨fun ⟨c₁, c₂, hv⟩ ↦ ⟨c₁, c₂, fun t ht ↦ ?_⟩, fun ⟨c₁, c₂, hy⟩ ↦ ⟨c₁, c₂, fun s ↦ ?_⟩⟩
  · simpa only [Real.exp_log ht, exp_mul_log_eq_rpow ht] using hv (Real.log t)
  · simpa only [Real.log_exp, exp_rpow_eq_exp_mul] using hy (Real.exp s) (Real.exp_pos s)

/-- **Integer-power Cauchy–Euler equation `t² y'' - 2 t y' + 2 y = 0` on `(0, ∞)`**:
`y` is a `C²` solution on `Set.Ioi 0` iff `y(t) = c₁ t + c₂ t²` for all `t > 0`. -/
theorem isSecondOrderLinearSolOn_Ioi_cauchyEuler_one_two_iff (y : ℝ → ℝ) :
    IsSecondOrderLinearSolOn (fun t ↦ t ^ 2) (fun t ↦ -(2 * t)) (fun _ ↦ 2) 0 (Set.Ioi 0) y ↔
      ∃ c₁ c₂ : ℝ, ∀ t > 0, y t = c₁ * t + c₂ * t ^ 2 := by
  rw [show (fun t : ℝ ↦ -(2 * t)) = fun t ↦ (1 - (1 : ℝ) - 2) * t from funext fun t ↦ by ring,
    show (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ (1 : ℝ) * 2 from funext fun _ ↦ by ring,
    isSecondOrderLinearSolOn_Ioi_cauchyEuler_distinctRoots_iff (by norm_num)]
  constructor <;> rintro ⟨c₁, c₂, hy⟩ <;> exact ⟨c₁, c₂, fun t ht ↦ by
    simpa only [Real.rpow_one, Real.rpow_two] using hy t ht⟩

end SecondOrderClassification
end ODE
end
