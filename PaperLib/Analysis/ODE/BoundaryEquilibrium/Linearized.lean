/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.BoundaryEquilibrium.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized Boundary Equilibrium Persistence vs. Non-Smooth Fold Classification

First-order linearized boundary equilibrium bifurcation analysis (di Bernardo, Budd, Champneys, and
Kowalczyk, 2008), extending `PaperLib.Analysis.ODE.BoundaryEquilibrium.Basic`:

1. **Linearized regular and pseudo-equilibrium shifts and weights**: `ODE.linearizedRegularShift`,
   `ODE.linearizedAdmissibility`, `ODE.linearizedPseudoWeight`, `ODE.linearizedPseudoShift`,
   `ODE.isRegularAdmissible`, and `ODE.isRegularVirtual`, with `_def` and `@[simp, grind =]` APIs,
   plus unique solvability (`∃!`) of both linearized systems when `IsUnit N.det` and
   `C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0`.
2. **Side-aware persistence versus non-smooth fold classification**: the master identity
   `λ₁ = (C ⬝ᵥ (N⁻¹ *ᵥ E)) * α_P`, parameterized by `activePos : Bool` (`true` for the positive
   side `{H > 0}`, `false` for the negative side `{H < 0}`):
   - persistence (`0 < (if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E))`), where one admissible
     branch exists on each side of `μStar` (pseudo-equilibrium on one side, regular on the other);
   - non-smooth fold (`(if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0`), where two
     admissible branches collide and annihilate at `μStar` on one side and zero exist on the other;
   - the Filippov sliding bridge `ODE.linearizedPseudoWeight_filippovSliding` respecting `(F₁, F₂)`
     side polarity (`v_pos` on `{H > 0}`, `v_neg` on `{H < 0}`).
3. **Coordinate-chart criterion and concrete non-vacuity / sharpness witnesses**:
   `ODE.IsBoundaryEquilibriumBifurcation.of_equiv_matrix_hasFDerivAt` bridging arbitrary
   finite-dimensional real normed spaces `E ≃L[ℝ] (Fin n → ℝ)`, plus explicit `Fin 2` witnesses for
   persistence (`ODE.boundaryEquilibrium_persistence_witness_fin2`), non-smooth fold
   (`ODE.boundaryEquilibrium_fold_witness_fin2`), and degeneracy sharpness at `C ⬝ᵥ (N⁻¹ *ᵥ E) = 0`
   (`ODE.boundaryEquilibrium_degenerate_sharpness_witness_fin2`).

## Main declarations

* `ODE.linearizedRegularShift`, `ODE.linearizedAdmissibility`, `ODE.linearizedPseudoWeight`,
  `ODE.linearizedPseudoShift`, `ODE.isRegularAdmissible`, `ODE.isRegularVirtual`,
  `ODE.linearizedRegularSystem_unique`, `ODE.existsUnique_linearizedRegularSystem`,
  `ODE.linearizedPseudoSystem_unique`, `ODE.existsUnique_linearizedPseudoSystem`.
* `ODE.linearizedAdmissibility_eq_mul_linearizedPseudoWeight`,
  `ODE.linearizedBEB_persistence_mul_sign`, `ODE.linearizedBEB_persistence_admissible_iff`,
  `ODE.linearizedBEB_persistence_virtual_iff`, `ODE.linearizedBEB_persistence_dichotomy`,
  `ODE.linearizedBEB_persistence_Ioo_right`, `ODE.linearizedBEB_persistence_Ioo_left`,
  `ODE.linearizedBEB_persistence_interval`, `ODE.linearizedBEB_fold_mul_sign`,
  `ODE.linearizedBEB_fold_admissible_iff`, `ODE.linearizedBEB_fold_virtual_iff`,
  `ODE.linearizedBEB_fold_dichotomy`, `ODE.linearizedBEB_fold_Ioo_right`,
  `ODE.linearizedBEB_fold_Ioo_left`, `ODE.linearizedBEB_fold_interval`,
  `ODE.linearizedPseudoWeight_filippovSliding`.
* `ODE.IsBoundaryEquilibriumBifurcation.of_equiv_matrix_hasFDerivAt`,
  `ODE.boundaryEquilibrium_persistence_witness_fin2`,
  `ODE.boundaryEquilibrium_fold_witness_fin2`,
  `ODE.boundaryEquilibrium_degenerate_sharpness_witness_fin2`.

## References

* Bogna Jaszczak-Dyka, Łukasz Płociniczak, *A Unified Model for Blood and Lymph Flow with
  Coupled Nonsmooth Biochemical Dynamics*, arXiv:2603.00779 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace ODE

/-! ### 1. Linearized Equilibrium Shifts, Admissibility Polarity, and Uniqueness -/

section LinearizedBEB

/-- First-order regular equilibrium state shift `dx(μ) = (μ - μStar) • (-(N⁻¹ *ᵥ M))` solving
`N *ᵥ dx + (μ - μStar) • M = 0`. -/
noncomputable def linearizedRegularShift {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M : Fin n → ℝ) (μStar μ : ℝ) : Fin n → ℝ :=
  (μ - μStar) • (-(N⁻¹ *ᵥ M))

theorem linearizedRegularShift_def {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M : Fin n → ℝ) (μStar μ : ℝ) :
    linearizedRegularShift N M μStar μ = (μ - μStar) • (-(N⁻¹ *ᵥ M)) :=
  rfl

@[simp, grind =]
theorem linearizedRegularShift_apply {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M : Fin n → ℝ) (μStar μ : ℝ) (i : Fin n) :
    linearizedRegularShift N M μStar μ i = -((N⁻¹ *ᵥ M) i * (μ - μStar)) := by
  simp only [linearizedRegularShift_def, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- First-order switching-function admissibility scalar
`λ₁(μ) = (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) * (μ - μStar)` evaluated along the regular equilibrium branch. -/
noncomputable def linearizedAdmissibility {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M C : Fin n → ℝ) (D μStar μ : ℝ) : ℝ :=
  (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) * (μ - μStar)

theorem linearizedAdmissibility_def {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M C : Fin n → ℝ) (D μStar μ : ℝ) :
    linearizedAdmissibility N M C D μStar μ = (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) * (μ - μStar) :=
  rfl

@[simp, grind =]
theorem linearizedAdmissibility_at_param {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M C : Fin n → ℝ) (D μStar : ℝ) :
    linearizedAdmissibility N M C D μStar μStar = 0 := by
  simp only [linearizedAdmissibility_def, sub_self, mul_zero]

/-- Side-aware first-order admissibility of the linearized regular equilibrium branch:
on `{H > 0}` (`activePos = true`), admissibility requires `0 < λ₁`; on `{H < 0}`
(`activePos = false`), admissibility requires `λ₁ < 0`. -/
def isRegularAdmissible (activePos : Bool) (lam₁ : ℝ) : Prop :=
  if activePos then 0 < lam₁ else lam₁ < 0

theorem isRegularAdmissible_def (activePos : Bool) (lam₁ : ℝ) :
    isRegularAdmissible activePos lam₁ = (if activePos then 0 < lam₁ else lam₁ < 0) :=
  rfl

@[simp, grind =]
theorem isRegularAdmissible_iff (activePos : Bool) (lam₁ : ℝ) :
    isRegularAdmissible activePos lam₁ ↔ if activePos then 0 < lam₁ else lam₁ < 0 :=
  Iff.rfl

theorem isRegularAdmissible_true (lam₁ : ℝ) : isRegularAdmissible true lam₁ ↔ 0 < lam₁ :=
  Iff.rfl

theorem isRegularAdmissible_false (lam₁ : ℝ) : isRegularAdmissible false lam₁ ↔ lam₁ < 0 :=
  Iff.rfl

/-- Side-aware first-order virtuality of the linearized regular equilibrium branch:
on `{H > 0}` (`activePos = true`), virtuality requires `λ₁ < 0`; on `{H < 0}`
(`activePos = false`), virtuality requires `0 < λ₁`. -/
def isRegularVirtual (activePos : Bool) (lam₁ : ℝ) : Prop :=
  if activePos then lam₁ < 0 else 0 < lam₁

theorem isRegularVirtual_def (activePos : Bool) (lam₁ : ℝ) :
    isRegularVirtual activePos lam₁ = (if activePos then lam₁ < 0 else 0 < lam₁) :=
  rfl

@[simp, grind =]
theorem isRegularVirtual_iff (activePos : Bool) (lam₁ : ℝ) :
    isRegularVirtual activePos lam₁ ↔ if activePos then lam₁ < 0 else 0 < lam₁ :=
  Iff.rfl

theorem isRegularVirtual_true (lam₁ : ℝ) : isRegularVirtual true lam₁ ↔ lam₁ < 0 :=
  Iff.rfl

theorem isRegularVirtual_false (lam₁ : ℝ) : isRegularVirtual false lam₁ ↔ 0 < lam₁ :=
  Iff.rfl

theorem isRegularVirtual_iff_not_admissible (activePos : Bool) {lam₁ : ℝ} (h : lam₁ ≠ 0) :
    isRegularVirtual activePos lam₁ ↔ ¬ isRegularAdmissible activePos lam₁ := by
  cases activePos
  · simp only [isRegularVirtual_false, isRegularAdmissible_false, not_lt]
    exact ⟨fun hp ↦ hp.le, fun hle ↦ lt_of_le_of_ne hle h.symm⟩
  · simp only [isRegularVirtual_true, isRegularAdmissible_true, not_lt]
    exact ⟨fun hn ↦ hn.le, fun hle ↦ lt_of_le_of_ne hle h⟩

/-- First-order Filippov convex-combination weight
`α_P(μ) = ((D - C ⬝ᵥ (N⁻¹ *ᵥ M)) / (C ⬝ᵥ (N⁻¹ *ᵥ E))) * (μ - μStar)` along the linearized
pseudo-equilibrium branch (`1 - α_P` on the active field, `α_P` on the opposite field). -/
noncomputable def linearizedPseudoWeight {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ) (μStar μ : ℝ) : ℝ :=
  ((D - C ⬝ᵥ (N⁻¹ *ᵥ M)) / (C ⬝ᵥ (N⁻¹ *ᵥ E))) * (μ - μStar)

theorem linearizedPseudoWeight_def {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ) (μStar μ : ℝ) :
    linearizedPseudoWeight N M C D E μStar μ =
      ((D - C ⬝ᵥ (N⁻¹ *ᵥ M)) / (C ⬝ᵥ (N⁻¹ *ᵥ E))) * (μ - μStar) :=
  rfl

@[simp, grind =]
theorem linearizedPseudoWeight_at_param {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ) (μStar : ℝ) :
    linearizedPseudoWeight N M C D E μStar μStar = 0 := by
  simp only [linearizedPseudoWeight_def, sub_self, mul_zero]

/-- First-order pseudo-equilibrium state shift
`dx̃(μ) = (μ - μStar) • (-(N⁻¹ *ᵥ M)) - α_P(μ) • (N⁻¹ *ᵥ E)` solving
`N *ᵥ dx̃ + (μ - μStar) • M + α_P • E = 0` and `C ⬝ᵥ dx̃ + D * (μ - μStar) = 0`. -/
noncomputable def linearizedPseudoShift {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ) (μStar μ : ℝ) : Fin n → ℝ :=
  (μ - μStar) • (-(N⁻¹ *ᵥ M)) - (linearizedPseudoWeight N M C D E μStar μ) • (N⁻¹ *ᵥ E)

theorem linearizedPseudoShift_def {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ) (μStar μ : ℝ) :
    linearizedPseudoShift N M C D E μStar μ =
      (μ - μStar) • (-(N⁻¹ *ᵥ M)) - (linearizedPseudoWeight N M C D E μStar μ) • (N⁻¹ *ᵥ E) :=
  rfl

@[simp, grind =]
theorem linearizedPseudoShift_apply {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ) (μStar μ : ℝ) (i : Fin n) :
    linearizedPseudoShift N M C D E μStar μ i =
      -((N⁻¹ *ᵥ M) i * (μ - μStar)) -
        linearizedPseudoWeight N M C D E μStar μ * (N⁻¹ *ᵥ E) i := by
  simp only [linearizedPseudoShift_def, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

private theorem mulVec_inv_mulVec_of_isUnit {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : IsUnit N.det) (v : Fin n → ℝ) :
    N *ᵥ (N⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN, Matrix.one_mulVec]

private theorem inv_mulVec_mulVec_of_isUnit {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : IsUnit N.det) (v : Fin n → ℝ) :
    N⁻¹ *ᵥ (N *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN, Matrix.one_mulVec]

/-- `ODE.linearizedRegularShift` satisfies the linearized equilibrium equation
`N *ᵥ dx + (μ - μStar) • M = 0`. -/
theorem linearizedRegularShift_mulVec {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : IsUnit N.det) (M : Fin n → ℝ) (μStar μ : ℝ) :
    N *ᵥ linearizedRegularShift N M μStar μ + (μ - μStar) • M = 0 := by
  rw [linearizedRegularShift_def, Matrix.mulVec_smul, Matrix.mulVec_neg,
    mulVec_inv_mulVec_of_isUnit N hN, smul_neg, neg_add_cancel]

/-- `ODE.linearizedRegularShift` evaluates the linearized switching function to
`ODE.linearizedAdmissibility`. -/
theorem linearizedRegularShift_dotProduct {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M C : Fin n → ℝ) (D μStar μ : ℝ) :
    C ⬝ᵥ linearizedRegularShift N M μStar μ + D * (μ - μStar) =
      linearizedAdmissibility N M C D μStar μ := by
  rw [linearizedRegularShift_def, dotProduct_smul, dotProduct_neg, smul_eq_mul,
    linearizedAdmissibility_def]
  ring

/-- **Uniqueness of the linearized regular equilibrium solution**: if `IsUnit N.det`, then any pair
`(dx, lam₁)` solving `N *ᵥ dx + (μ - μStar) • M = 0` and `C ⬝ᵥ dx + D * (μ - μStar) = lam₁`
must equal `(linearizedRegularShift N M μStar μ, linearizedAdmissibility N M C D μStar μ)`. -/
theorem linearizedRegularSystem_unique {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsUnit N.det) {M C : Fin n → ℝ} {D μStar μ : ℝ}
    {dx : Fin n → ℝ} {lam₁ : ℝ}
    (hEq1 : N *ᵥ dx + (μ - μStar) • M = 0)
    (hEq2 : C ⬝ᵥ dx + D * (μ - μStar) = lam₁) :
    dx = linearizedRegularShift N M μStar μ ∧ lam₁ = linearizedAdmissibility N M C D μStar μ := by
  have hmul : N *ᵥ dx = (μ - μStar) • (-M) := by
    rw [eq_neg_of_add_eq_zero_left hEq1, smul_neg]
  have hdx : dx = linearizedRegularShift N M μStar μ := by
    calc
      dx = N⁻¹ *ᵥ (N *ᵥ dx) := (inv_mulVec_mulVec_of_isUnit N hN dx).symm
      _ = N⁻¹ *ᵥ ((μ - μStar) • (-M)) := by rw [hmul]
      _ = (μ - μStar) • (-(N⁻¹ *ᵥ M)) := by rw [Matrix.mulVec_smul, Matrix.mulVec_neg]
      _ = linearizedRegularShift N M μStar μ := rfl
  refine ⟨hdx, ?_⟩
  rw [← hEq2, hdx, linearizedRegularShift_dotProduct]

/-- Unique existence (`∃!`) of the solution `(dx, λ₁)` to the linearized regular equilibrium
system. -/
theorem existsUnique_linearizedRegularSystem {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : IsUnit N.det) (M C : Fin n → ℝ) (D μStar μ : ℝ) :
    ∃! p : (Fin n → ℝ) × ℝ,
      N *ᵥ p.1 + (μ - μStar) • M = 0 ∧ C ⬝ᵥ p.1 + D * (μ - μStar) = p.2 := by
  refine ⟨⟨linearizedRegularShift N M μStar μ, linearizedAdmissibility N M C D μStar μ⟩,
    ⟨linearizedRegularShift_mulVec N hN M μStar μ,
      linearizedRegularShift_dotProduct N M C D μStar μ⟩, ?_⟩
  rintro ⟨dx, lam₁⟩ ⟨h1, h2⟩
  obtain ⟨rfl, rfl⟩ := linearizedRegularSystem_unique hN h1 h2
  rfl

/-- `ODE.linearizedPseudoShift` and `ODE.linearizedPseudoWeight` satisfy the linearized Filippov
vector equation `N *ᵥ dx̃ + (μ - μStar) • M + α_P • E = 0`. -/
theorem linearizedPseudoShift_mulVec {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : IsUnit N.det) (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ) (μStar μ : ℝ) :
    N *ᵥ linearizedPseudoShift N M C D E μStar μ + (μ - μStar) • M +
      (linearizedPseudoWeight N M C D E μStar μ) • E = 0 := by
  rw [linearizedPseudoShift_def, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
    Matrix.mulVec_smul, mulVec_inv_mulVec_of_isUnit N hN, mulVec_inv_mulVec_of_isUnit N hN,
    smul_neg]
  abel

/-- `ODE.linearizedPseudoShift` satisfies the switching-surface tangency condition
`C ⬝ᵥ dx̃ + D * (μ - μStar) = 0` whenever `C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0`. -/
theorem linearizedPseudoShift_dotProduct {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ) (μStar μ : ℝ)
    (hCE : C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0) :
    C ⬝ᵥ linearizedPseudoShift N M C D E μStar μ + D * (μ - μStar) = 0 := by
  rw [linearizedPseudoShift_def, dotProduct_sub, dotProduct_smul, dotProduct_neg, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, linearizedPseudoWeight_def]
  field_simp [hCE]
  ring

/-- **Uniqueness of the linearized pseudo-equilibrium solution**: if `IsUnit N.det` and
`C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0`, then any pair `(dx̃, α_P)` solving
`N *ᵥ dx̃ + (μ - μStar) • M + α_P • E = 0` and `C ⬝ᵥ dx̃ + D * (μ - μStar) = 0` must equal
`(linearizedPseudoShift N M C D E μStar μ, linearizedPseudoWeight N M C D E μStar μ)`. -/
theorem linearizedPseudoSystem_unique {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsUnit N.det) {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ}
    (hCE : C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0) {μStar μ : ℝ}
    {dxTilde : Fin n → ℝ} {alphaP : ℝ}
    (hEq1 : N *ᵥ dxTilde + (μ - μStar) • M + alphaP • E = 0)
    (hEq2 : C ⬝ᵥ dxTilde + D * (μ - μStar) = 0) :
    dxTilde = linearizedPseudoShift N M C D E μStar μ ∧
      alphaP = linearizedPseudoWeight N M C D E μStar μ := by
  have hmul : N *ᵥ dxTilde = (μ - μStar) • (-M) - alphaP • E := by
    ext i
    have hi := congrFun hEq1 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linarith
  have hdx : dxTilde = (μ - μStar) • (-(N⁻¹ *ᵥ M)) - alphaP • (N⁻¹ *ᵥ E) := by
    calc
      dxTilde = N⁻¹ *ᵥ (N *ᵥ dxTilde) := (inv_mulVec_mulVec_of_isUnit N hN dxTilde).symm
      _ = N⁻¹ *ᵥ ((μ - μStar) • (-M) - alphaP • E) := by rw [hmul]
      _ = (μ - μStar) • (-(N⁻¹ *ᵥ M)) - alphaP • (N⁻¹ *ᵥ E) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.mulVec_smul]
  have hdot : C ⬝ᵥ dxTilde + D * (μ - μStar) =
      (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) * (μ - μStar) - (C ⬝ᵥ (N⁻¹ *ᵥ E)) * alphaP := by
    rw [hdx, dotProduct_sub, dotProduct_smul, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  have halpha : alphaP = linearizedPseudoWeight N M C D E μStar μ := by
    rw [linearizedPseudoWeight_def, div_mul_eq_mul_div, eq_div_iff hCE]
    linarith
  refine ⟨?_, halpha⟩
  rw [hdx, halpha, linearizedPseudoShift_def]

/-- Unique existence (`∃!`) of the solution `(dx̃, α_P)` to the linearized pseudo-equilibrium
system. -/
theorem existsUnique_linearizedPseudoSystem {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : IsUnit N.det) (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ)
    (hCE : C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0) (μStar μ : ℝ) :
    ∃! p : (Fin n → ℝ) × ℝ,
      N *ᵥ p.1 + (μ - μStar) • M + p.2 • E = 0 ∧ C ⬝ᵥ p.1 + D * (μ - μStar) = 0 := by
  refine ⟨⟨linearizedPseudoShift N M C D E μStar μ, linearizedPseudoWeight N M C D E μStar μ⟩,
    ⟨linearizedPseudoShift_mulVec N hN M C D E μStar μ,
      linearizedPseudoShift_dotProduct N M C D E μStar μ hCE⟩, ?_⟩
  rintro ⟨dxTilde, alphaP⟩ ⟨h1, h2⟩
  obtain ⟨rfl, rfl⟩ := linearizedPseudoSystem_unique hN hCE h1 h2
  rfl

/-- **Master linearized BEB identity**: whenever `C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0`, the regular admissibility
scalar `λ₁` and the pseudo-equilibrium weight `α_P` satisfy
`λ₁ = (C ⬝ᵥ (N⁻¹ *ᵥ E)) * α_P`. -/
theorem linearizedAdmissibility_eq_mul_linearizedPseudoWeight {n : ℕ}
    (N : Matrix (Fin n) (Fin n) ℝ) (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ)
    (μStar μ : ℝ) (hCE : C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0) :
    linearizedAdmissibility N M C D μStar μ =
      (C ⬝ᵥ (N⁻¹ *ᵥ E)) * linearizedPseudoWeight N M C D E μStar μ := by
  rw [linearizedAdmissibility_def, linearizedPseudoWeight_def]
  field_simp [hCE]

/-! ### 2. Side-Aware Persistence vs. Non-Smooth Fold Classification -/

private theorem sideSign_mul_ne_zero {activePos : Bool} {v : ℝ}
    (hv : (if activePos then (-1 : ℝ) else 1) * v ≠ 0) : v ≠ 0 := by
  cases activePos
  · simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using hv
  · simpa only [↓reduceIte, neg_mul, one_mul, neg_ne_zero] using hv

private theorem sideSign_mul_div_pos_iff {activePos : Bool} {γ κ : ℝ}
    (hγ : 0 < (if activePos then (-1 : ℝ) else 1) * γ) :
    0 < κ / γ ↔ 0 < (if activePos then (-1 : ℝ) else 1) * κ := by
  cases activePos
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hγ ⊢
    rw [div_pos_iff]
    exact ⟨fun h ↦ h.elim (fun p ↦ p.1) (fun p ↦ by linarith [p.2]), fun h ↦ Or.inl ⟨h, hγ⟩⟩
  · simp only [↓reduceIte, neg_mul, one_mul, neg_pos] at hγ ⊢
    rw [div_pos_iff]
    exact ⟨fun h ↦ h.elim (fun p ↦ by linarith [p.2]) (fun p ↦ p.1), fun h ↦ Or.inr ⟨h, hγ⟩⟩

private theorem sideSign_mul_div_neg_iff {activePos : Bool} {γ κ : ℝ}
    (hγ : 0 < (if activePos then (-1 : ℝ) else 1) * γ) :
    κ / γ < 0 ↔ (if activePos then (-1 : ℝ) else 1) * κ < 0 := by
  cases activePos
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hγ ⊢
    rw [div_neg_iff]
    exact ⟨fun h ↦ h.elim (fun p ↦ by linarith [p.2]) (fun p ↦ p.1), fun h ↦ Or.inr ⟨h, hγ⟩⟩
  · simp only [↓reduceIte, neg_mul, one_mul, neg_pos] at hγ
    simp only [↓reduceIte, neg_mul, one_mul, neg_lt_zero]
    rw [div_neg_iff]
    exact ⟨fun h ↦ h.elim (fun p ↦ p.1) (fun p ↦ by linarith [p.2]), fun h ↦ Or.inl ⟨h, hγ⟩⟩

private theorem fold_sideSign_mul_div_pos_iff {activePos : Bool} {γ κ : ℝ}
    (hγ : (if activePos then (-1 : ℝ) else 1) * γ < 0) :
    0 < κ / γ ↔ (if activePos then (-1 : ℝ) else 1) * κ < 0 := by
  cases activePos
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hγ ⊢
    rw [div_pos_iff]
    exact ⟨fun h ↦ h.elim (fun p ↦ by linarith [p.2]) (fun p ↦ p.1), fun h ↦ Or.inr ⟨h, hγ⟩⟩
  · simp only [↓reduceIte, neg_mul, one_mul, neg_lt_zero] at hγ ⊢
    rw [div_pos_iff]
    exact ⟨fun h ↦ h.elim (fun p ↦ p.1) (fun p ↦ by linarith [p.2]), fun h ↦ Or.inl ⟨h, hγ⟩⟩

private theorem fold_sideSign_mul_div_neg_iff {activePos : Bool} {γ κ : ℝ}
    (hγ : (if activePos then (-1 : ℝ) else 1) * γ < 0) :
    κ / γ < 0 ↔ 0 < (if activePos then (-1 : ℝ) else 1) * κ := by
  cases activePos
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hγ ⊢
    rw [div_neg_iff]
    exact ⟨fun h ↦ h.elim (fun p ↦ p.1) (fun p ↦ by linarith [p.2]), fun h ↦ Or.inl ⟨h, hγ⟩⟩
  · simp only [↓reduceIte, neg_mul, one_mul, neg_lt_zero] at hγ
    simp only [↓reduceIte, neg_mul, one_mul, neg_pos]
    rw [div_neg_iff]
    exact ⟨fun h ↦ h.elim (fun p ↦ by linarith [p.2]) (fun p ↦ p.1), fun h ↦ Or.inr ⟨h, hγ⟩⟩

/-- **Persistence sign law (signed product)**: when
`0 < (if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E))` and `D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0`,
`(if activePos then -1 else 1) * (λ₁ * α_P) > 0` for every `μ ≠ μStar` (so `λ₁` and `α_P` have
opposite signs on `{H > 0}` and the same sign on `{H < 0}`). -/
theorem linearizedBEB_persistence_mul_sign {n : ℕ} (activePos : Bool)
    {N : Matrix (Fin n) (Fin n) ℝ} {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ} {μStar μ : ℝ}
    (hCE : 0 < (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)))
    (hTrans : D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0) (hμ : μ ≠ μStar) :
    0 < (if activePos then (-1 : ℝ) else 1) *
      (linearizedAdmissibility N M C D μStar μ * linearizedPseudoWeight N M C D E μStar μ) := by
  have hCE_ne : C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0 := sideSign_mul_ne_zero (ne_of_gt hCE)
  have hmaster := linearizedAdmissibility_eq_mul_linearizedPseudoWeight N M C D E μStar μ hCE_ne
  have hα_ne : linearizedPseudoWeight N M C D E μStar μ ≠ 0 := by
    rw [linearizedPseudoWeight_def]
    exact mul_ne_zero (div_ne_zero hTrans hCE_ne) (sub_ne_zero.mpr hμ)
  rw [hmaster,
    show (if activePos then (-1 : ℝ) else 1) *
        ((C ⬝ᵥ (N⁻¹ *ᵥ E)) * linearizedPseudoWeight N M C D E μStar μ *
          linearizedPseudoWeight N M C D E μStar μ) =
      ((if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E))) *
        (linearizedPseudoWeight N M C D E μStar μ * linearizedPseudoWeight N M C D E μStar μ)
      by ring]
  exact mul_pos hCE (mul_self_pos.mpr hα_ne)

/-- **Persistence admissibility equivalence**: in the persistence regime
`0 < (if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E))`, the regular equilibrium is admissible iff
`α_P < 0` (the regular and pseudo-equilibrium branches lie on opposite sides of `μStar`). -/
theorem linearizedBEB_persistence_admissible_iff {n : ℕ} (activePos : Bool)
    {N : Matrix (Fin n) (Fin n) ℝ} {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ} {μStar μ : ℝ}
    (hCE : 0 < (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E))) :
    isRegularAdmissible activePos (linearizedAdmissibility N M C D μStar μ) ↔
      linearizedPseudoWeight N M C D E μStar μ < 0 := by
  have hCE_ne : C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0 := sideSign_mul_ne_zero (ne_of_gt hCE)
  rw [linearizedAdmissibility_eq_mul_linearizedPseudoWeight N M C D E μStar μ hCE_ne]
  cases activePos
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hCE
    simp only [isRegularAdmissible_false]
    constructor <;> intro h <;> nlinarith
  · simp only [↓reduceIte, neg_mul, one_mul, neg_pos] at hCE
    simp only [isRegularAdmissible_true]
    constructor <;> intro h <;> nlinarith

/-- **Persistence virtuality equivalence**: in the persistence regime
`0 < (if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E))`, the regular equilibrium is virtual iff
`0 < α_P` (so the pseudo-equilibrium branch replaces the regular branch across `μStar`). -/
theorem linearizedBEB_persistence_virtual_iff {n : ℕ} (activePos : Bool)
    {N : Matrix (Fin n) (Fin n) ℝ} {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ} {μStar μ : ℝ}
    (hCE : 0 < (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E))) :
    isRegularVirtual activePos (linearizedAdmissibility N M C D μStar μ) ↔
      0 < linearizedPseudoWeight N M C D E μStar μ := by
  have hCE_ne : C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0 := sideSign_mul_ne_zero (ne_of_gt hCE)
  rw [linearizedAdmissibility_eq_mul_linearizedPseudoWeight N M C D E μStar μ hCE_ne]
  cases activePos
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hCE
    simp only [isRegularVirtual_false]
    constructor <;> intro h <;> nlinarith
  · simp only [↓reduceIte, neg_mul, one_mul, neg_pos] at hCE
    simp only [isRegularVirtual_true]
    constructor <;> intro h <;> nlinarith

/-- **Persistence dichotomy**: whenever `0 < (if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E))`,
`D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0`, and `μ ≠ μStar`, exactly one linearized branch persists: either
`0 < α_P` with the regular equilibrium virtual, or `α_P < 0` with the regular equilibrium
admissible. -/
theorem linearizedBEB_persistence_dichotomy {n : ℕ} (activePos : Bool)
    {N : Matrix (Fin n) (Fin n) ℝ} {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ} {μStar μ : ℝ}
    (hCE : 0 < (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)))
    (hTrans : D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0) (hμ : μ ≠ μStar) :
    (0 < linearizedPseudoWeight N M C D E μStar μ ∧
        isRegularVirtual activePos (linearizedAdmissibility N M C D μStar μ)) ∨
      (linearizedPseudoWeight N M C D E μStar μ < 0 ∧
        isRegularAdmissible activePos (linearizedAdmissibility N M C D μStar μ)) := by
  have hCE_ne : C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0 := sideSign_mul_ne_zero (ne_of_gt hCE)
  have hα_ne : linearizedPseudoWeight N M C D E μStar μ ≠ 0 := by
    rw [linearizedPseudoWeight_def]
    exact mul_ne_zero (div_ne_zero hTrans hCE_ne) (sub_ne_zero.mpr hμ)
  rcases lt_or_gt_of_ne hα_ne with hneg | hpos
  · exact Or.inr ⟨hneg, (linearizedBEB_persistence_admissible_iff activePos hCE).mpr hneg⟩
  · exact Or.inl ⟨hpos, (linearizedBEB_persistence_virtual_iff activePos hCE).mpr hpos⟩

private theorem ratio_mul_sub_mem_Ioo_right {κ γ μStar μ : ℝ}
    (hpos : 0 < κ / γ) (hμ : μ ∈ Set.Ioo μStar (μStar + γ / κ)) :
    0 < (κ / γ) * (μ - μStar) ∧ (κ / γ) * (μ - μStar) < 1 := by
  have hsub_lt : μ - μStar < (κ / γ)⁻¹ := by
    rw [inv_div]
    exact sub_lt_iff_lt_add'.mpr hμ.2
  exact ⟨mul_pos hpos (sub_pos.mpr hμ.1),
    (mul_lt_mul_of_pos_left hsub_lt hpos).trans_eq (mul_inv_cancel₀ (ne_of_gt hpos))⟩

private theorem ratio_mul_sub_mem_Ioo_left {κ γ μStar μ : ℝ}
    (hneg : κ / γ < 0) (hμ : μ ∈ Set.Ioo (μStar + γ / κ) μStar) :
    0 < (κ / γ) * (μ - μStar) ∧ (κ / γ) * (μ - μStar) < 1 := by
  have hlt_sub : (κ / γ)⁻¹ < μ - μStar := by
    rw [inv_div]
    exact lt_sub_iff_add_lt'.mpr hμ.1
  exact ⟨mul_pos_of_neg_of_neg hneg (sub_neg.mpr hμ.2),
    (mul_lt_mul_of_neg_left hlt_sub hneg).trans_eq (mul_inv_cancel₀ (ne_of_lt hneg))⟩

/-- **Persistence one-sided admissible interval (right-hand)**: when
`0 < (if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E))` and
`0 < (if activePos then -1 else 1) * (D - C ⬝ᵥ (N⁻¹ *ᵥ M))`, on the nonempty right-hand interval
`Set.Ioo μStar (μStar + (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M)))` we have
`0 < α_P < 1` and the regular equilibrium is virtual (`isRegularVirtual activePos λ₁`). -/
theorem linearizedBEB_persistence_Ioo_right {n : ℕ} (activePos : Bool)
    {N : Matrix (Fin n) (Fin n) ℝ} {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ} {μStar μ : ℝ}
    (hCE : 0 < (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)))
    (hTrans : 0 < (if activePos then (-1 : ℝ) else 1) * (D - C ⬝ᵥ (N⁻¹ *ᵥ M)))
    (hμ : μ ∈ Set.Ioo μStar (μStar + (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M)))) :
    0 < linearizedPseudoWeight N M C D E μStar μ ∧
      linearizedPseudoWeight N M C D E μStar μ < 1 ∧
      isRegularVirtual activePos (linearizedAdmissibility N M C D μStar μ) := by
  have hpos : 0 < (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) / (C ⬝ᵥ (N⁻¹ *ᵥ E)) :=
    (sideSign_mul_div_pos_iff hCE).mpr hTrans
  obtain ⟨h0, h1⟩ := ratio_mul_sub_mem_Ioo_right hpos hμ
  exact ⟨h0, h1, (linearizedBEB_persistence_virtual_iff activePos hCE).mpr h0⟩

/-- **Persistence one-sided admissible interval (left-hand)**: when
`0 < (if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E))` and
`(if activePos then -1 else 1) * (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) < 0`, on the nonempty left-hand interval
`Set.Ioo (μStar + (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M))) μStar` we have
`0 < α_P < 1` and the regular equilibrium is virtual (`isRegularVirtual activePos λ₁`). -/
theorem linearizedBEB_persistence_Ioo_left {n : ℕ} (activePos : Bool)
    {N : Matrix (Fin n) (Fin n) ℝ} {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ} {μStar μ : ℝ}
    (hCE : 0 < (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)))
    (hTrans : (if activePos then (-1 : ℝ) else 1) * (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) < 0)
    (hμ : μ ∈ Set.Ioo (μStar + (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M))) μStar) :
    0 < linearizedPseudoWeight N M C D E μStar μ ∧
      linearizedPseudoWeight N M C D E μStar μ < 1 ∧
      isRegularVirtual activePos (linearizedAdmissibility N M C D μStar μ) := by
  have hneg : (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) / (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0 :=
    (sideSign_mul_div_neg_iff hCE).mpr hTrans
  obtain ⟨h0, h1⟩ := ratio_mul_sub_mem_Ioo_left hneg hμ
  exact ⟨h0, h1, (linearizedBEB_persistence_virtual_iff activePos hCE).mpr h0⟩

/-- **Persistence one-sided interval theorem**: when
`0 < (if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E))` and `D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0`, there
exists a nontrivial one-sided open interval adjacent to `μStar` on which `0 < α_P < 1` and
`isRegularVirtual activePos λ₁`. -/
theorem linearizedBEB_persistence_interval {n : ℕ} (activePos : Bool)
    (N : Matrix (Fin n) (Fin n) ℝ) (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ) (μStar : ℝ)
    (hCE : 0 < (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)))
    (hTrans : D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0) :
    ∃ a b : ℝ, a < b ∧ (a = μStar ∨ b = μStar) ∧
      ∀ μ ∈ Set.Ioo a b,
        0 < linearizedPseudoWeight N M C D E μStar μ ∧
        linearizedPseudoWeight N M C D E μStar μ < 1 ∧
        isRegularVirtual activePos (linearizedAdmissibility N M C D μStar μ) := by
  have hs_ne : (if activePos then (-1 : ℝ) else 1) * (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) ≠ 0 := by
    cases activePos
    · simpa using hTrans
    · simpa using neg_ne_zero.mpr hTrans
  rcases lt_or_gt_of_ne hs_ne with hneg | hpos
  · have hstep : (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) < 0 := by
      rw [← inv_div]
      exact inv_lt_zero.mpr ((sideSign_mul_div_neg_iff hCE).mpr hneg)
    refine ⟨μStar + (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M)), μStar,
      add_lt_of_neg_right _ hstep, Or.inr rfl, ?_⟩
    exact fun μ hμ ↦ linearizedBEB_persistence_Ioo_left activePos hCE hneg hμ
  · have hstep : 0 < (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) := by
      rw [← inv_div]
      exact inv_pos.mpr ((sideSign_mul_div_pos_iff hCE).mpr hpos)
    refine ⟨μStar, μStar + (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M)),
      lt_add_of_pos_right _ hstep, Or.inl rfl, ?_⟩
    exact fun μ hμ ↦ linearizedBEB_persistence_Ioo_right activePos hCE hpos hμ

/-- **Non-smooth fold sign law (signed product)**: when
`(if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0` and `D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0`,
`(if activePos then -1 else 1) * (λ₁ * α_P) < 0` for every `μ ≠ μStar` (so `λ₁` and `α_P` have
the same sign on `{H > 0}` and opposite signs on `{H < 0}`). -/
theorem linearizedBEB_fold_mul_sign {n : ℕ} (activePos : Bool)
    {N : Matrix (Fin n) (Fin n) ℝ} {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ} {μStar μ : ℝ}
    (hCE : (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0)
    (hTrans : D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0) (hμ : μ ≠ μStar) :
    (if activePos then (-1 : ℝ) else 1) *
      (linearizedAdmissibility N M C D μStar μ * linearizedPseudoWeight N M C D E μStar μ) < 0 := by
  have hCE_ne : C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0 := sideSign_mul_ne_zero (ne_of_lt hCE)
  have hmaster := linearizedAdmissibility_eq_mul_linearizedPseudoWeight N M C D E μStar μ hCE_ne
  have hα_ne : linearizedPseudoWeight N M C D E μStar μ ≠ 0 := by
    rw [linearizedPseudoWeight_def]
    exact mul_ne_zero (div_ne_zero hTrans hCE_ne) (sub_ne_zero.mpr hμ)
  rw [hmaster,
    show (if activePos then (-1 : ℝ) else 1) *
        ((C ⬝ᵥ (N⁻¹ *ᵥ E)) * linearizedPseudoWeight N M C D E μStar μ *
          linearizedPseudoWeight N M C D E μStar μ) =
      ((if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E))) *
        (linearizedPseudoWeight N M C D E μStar μ * linearizedPseudoWeight N M C D E μStar μ)
      by ring]
  exact mul_neg_of_neg_of_pos hCE (mul_self_pos.mpr hα_ne)

/-- **Non-smooth fold admissibility equivalence**: in the fold regime
`(if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0`, admissibility of the regular equilibrium
holds iff `0 < α_P` (so the regular and pseudo-equilibrium branches coexist on the same side of
`μStar` and collide at `μStar`). -/
theorem linearizedBEB_fold_admissible_iff {n : ℕ} (activePos : Bool)
    {N : Matrix (Fin n) (Fin n) ℝ} {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ} {μStar μ : ℝ}
    (hCE : (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0) :
    isRegularAdmissible activePos (linearizedAdmissibility N M C D μStar μ) ↔
      0 < linearizedPseudoWeight N M C D E μStar μ := by
  have hCE_ne : C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0 := sideSign_mul_ne_zero (ne_of_lt hCE)
  rw [linearizedAdmissibility_eq_mul_linearizedPseudoWeight N M C D E μStar μ hCE_ne]
  cases activePos
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hCE
    simp only [isRegularAdmissible_false]
    constructor <;> intro h <;> nlinarith
  · simp only [↓reduceIte, neg_mul, one_mul, neg_lt_zero] at hCE
    simp only [isRegularAdmissible_true]
    constructor <;> intro h <;> nlinarith

/-- **Non-smooth fold virtuality equivalence**: in the fold regime
`(if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0`, virtuality of the regular equilibrium
holds iff `α_P < 0` (neither the regular branch nor the pseudo-equilibrium branch is admissible).
-/
theorem linearizedBEB_fold_virtual_iff {n : ℕ} (activePos : Bool)
    {N : Matrix (Fin n) (Fin n) ℝ} {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ} {μStar μ : ℝ}
    (hCE : (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0) :
    isRegularVirtual activePos (linearizedAdmissibility N M C D μStar μ) ↔
      linearizedPseudoWeight N M C D E μStar μ < 0 := by
  have hCE_ne : C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0 := sideSign_mul_ne_zero (ne_of_lt hCE)
  rw [linearizedAdmissibility_eq_mul_linearizedPseudoWeight N M C D E μStar μ hCE_ne]
  cases activePos
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hCE
    simp only [isRegularVirtual_false]
    constructor <;> intro h <;> nlinarith
  · simp only [↓reduceIte, neg_mul, one_mul, neg_lt_zero] at hCE
    simp only [isRegularVirtual_true]
    constructor <;> intro h <;> nlinarith

/-- **Non-smooth fold dichotomy**: whenever
`(if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0`, `D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0`, and
`μ ≠ μStar`, either both branches exist on the same side (`0 < α_P` and
`isRegularAdmissible activePos λ₁`) or neither exists (`α_P < 0` and
`isRegularVirtual activePos λ₁`). -/
theorem linearizedBEB_fold_dichotomy {n : ℕ} (activePos : Bool)
    {N : Matrix (Fin n) (Fin n) ℝ} {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ} {μStar μ : ℝ}
    (hCE : (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0)
    (hTrans : D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0) (hμ : μ ≠ μStar) :
    (0 < linearizedPseudoWeight N M C D E μStar μ ∧
        isRegularAdmissible activePos (linearizedAdmissibility N M C D μStar μ)) ∨
      (linearizedPseudoWeight N M C D E μStar μ < 0 ∧
        isRegularVirtual activePos (linearizedAdmissibility N M C D μStar μ)) := by
  have hCE_ne : C ⬝ᵥ (N⁻¹ *ᵥ E) ≠ 0 := sideSign_mul_ne_zero (ne_of_lt hCE)
  have hα_ne : linearizedPseudoWeight N M C D E μStar μ ≠ 0 := by
    rw [linearizedPseudoWeight_def]
    exact mul_ne_zero (div_ne_zero hTrans hCE_ne) (sub_ne_zero.mpr hμ)
  rcases lt_or_gt_of_ne hα_ne with hneg | hpos
  · exact Or.inr ⟨hneg, (linearizedBEB_fold_virtual_iff activePos hCE).mpr hneg⟩
  · exact Or.inl ⟨hpos, (linearizedBEB_fold_admissible_iff activePos hCE).mpr hpos⟩

/-- **Non-smooth fold one-sided admissible interval (right-hand)**: when
`(if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0` and
`(if activePos then -1 else 1) * (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) < 0`, on the nonempty right-hand interval
`Set.Ioo μStar (μStar + (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M)))` we have
`0 < α_P < 1` together with `isRegularAdmissible activePos λ₁`. -/
theorem linearizedBEB_fold_Ioo_right {n : ℕ} (activePos : Bool)
    {N : Matrix (Fin n) (Fin n) ℝ} {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ} {μStar μ : ℝ}
    (hCE : (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0)
    (hTrans : (if activePos then (-1 : ℝ) else 1) * (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) < 0)
    (hμ : μ ∈ Set.Ioo μStar (μStar + (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M)))) :
    0 < linearizedPseudoWeight N M C D E μStar μ ∧
      linearizedPseudoWeight N M C D E μStar μ < 1 ∧
      isRegularAdmissible activePos (linearizedAdmissibility N M C D μStar μ) := by
  have hpos : 0 < (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) / (C ⬝ᵥ (N⁻¹ *ᵥ E)) :=
    (fold_sideSign_mul_div_pos_iff hCE).mpr hTrans
  obtain ⟨h0, h1⟩ := ratio_mul_sub_mem_Ioo_right hpos hμ
  exact ⟨h0, h1, (linearizedBEB_fold_admissible_iff activePos hCE).mpr h0⟩

/-- **Non-smooth fold one-sided admissible interval (left-hand)**: when
`(if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0` and
`0 < (if activePos then -1 else 1) * (D - C ⬝ᵥ (N⁻¹ *ᵥ M))`, on the nonempty left-hand interval
`Set.Ioo (μStar + (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M))) μStar` we have
`0 < α_P < 1` together with `isRegularAdmissible activePos λ₁`. -/
theorem linearizedBEB_fold_Ioo_left {n : ℕ} (activePos : Bool)
    {N : Matrix (Fin n) (Fin n) ℝ} {M C : Fin n → ℝ} {D : ℝ} {E : Fin n → ℝ} {μStar μ : ℝ}
    (hCE : (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0)
    (hTrans : 0 < (if activePos then (-1 : ℝ) else 1) * (D - C ⬝ᵥ (N⁻¹ *ᵥ M)))
    (hμ : μ ∈ Set.Ioo (μStar + (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M))) μStar) :
    0 < linearizedPseudoWeight N M C D E μStar μ ∧
      linearizedPseudoWeight N M C D E μStar μ < 1 ∧
      isRegularAdmissible activePos (linearizedAdmissibility N M C D μStar μ) := by
  have hneg : (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) / (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0 :=
    (fold_sideSign_mul_div_neg_iff hCE).mpr hTrans
  obtain ⟨h0, h1⟩ := ratio_mul_sub_mem_Ioo_left hneg hμ
  exact ⟨h0, h1, (linearizedBEB_fold_admissible_iff activePos hCE).mpr h0⟩

/-- **Non-smooth fold one-sided interval theorem**: when
`(if activePos then -1 else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0` and `D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0`, there
exists a nontrivial one-sided open interval adjacent to `μStar` on which `0 < α_P < 1` and
`isRegularAdmissible activePos λ₁` (both regular and pseudo-equilibrium branches coexist and
collide at `μStar`). -/
theorem linearizedBEB_fold_interval {n : ℕ} (activePos : Bool)
    (N : Matrix (Fin n) (Fin n) ℝ) (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ) (μStar : ℝ)
    (hCE : (if activePos then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0)
    (hTrans : D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0) :
    ∃ a b : ℝ, a < b ∧ (a = μStar ∨ b = μStar) ∧
      ∀ μ ∈ Set.Ioo a b,
        0 < linearizedPseudoWeight N M C D E μStar μ ∧
        linearizedPseudoWeight N M C D E μStar μ < 1 ∧
        isRegularAdmissible activePos (linearizedAdmissibility N M C D μStar μ) := by
  have hs_ne : (if activePos then (-1 : ℝ) else 1) * (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) ≠ 0 := by
    cases activePos
    · simpa using hTrans
    · simpa using neg_ne_zero.mpr hTrans
  rcases lt_or_gt_of_ne hs_ne with hneg | hpos
  · have hstep : 0 < (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) := by
      rw [← inv_div]
      exact inv_pos.mpr ((fold_sideSign_mul_div_pos_iff hCE).mpr hneg)
    refine ⟨μStar, μStar + (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M)),
      lt_add_of_pos_right _ hstep, Or.inl rfl, ?_⟩
    exact fun μ hμ ↦ linearizedBEB_fold_Ioo_right activePos hCE hneg hμ
  · have hstep : (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M)) < 0 := by
      rw [← inv_div]
      exact inv_lt_zero.mpr ((fold_sideSign_mul_div_neg_iff hCE).mpr hpos)
    refine ⟨μStar + (C ⬝ᵥ (N⁻¹ *ᵥ E)) / (D - C ⬝ᵥ (N⁻¹ *ᵥ M)), μStar,
      add_lt_of_neg_right _ hstep, Or.inr rfl, ?_⟩
    exact fun μ hμ ↦ linearizedBEB_fold_Ioo_left activePos hCE hpos hμ

/-- **Side-aware Filippov sliding bridge for linearized pseudo-equilibria**: whenever `0 < α_P < 1`
(with `α_P = linearizedPseudoWeight N M C D E μStar μ`) and `C ⬝ᵥ E ≠ 0`, setting the positive-side
and negative-side linearized vectors to
`v_pos = if activePos then -(α_P / (1 - α_P)) • E else E` and
`v_neg = if activePos then E else -(α_P / (1 - α_P)) • E` places `(v_pos, v_neg)` in the Filippov
sliding regime relative to `ν v := C ⬝ᵥ v`, recovers weight `α_P` on the opposite field
(`1 - filippovWeight ν v_pos v_neg` for `activePos = true`, `filippovWeight ν v_pos v_neg` for
`activePos = false`), yields `filippovSlidingVec ν v_pos v_neg = 0`, and characterizes attracting
vs. escaping sliding via `(if activePos then 1 else -1) * (C ⬝ᵥ E)`. -/
theorem linearizedPseudoWeight_filippovSliding {n : ℕ} (activePos : Bool)
    (N : Matrix (Fin n) (Fin n) ℝ) (M C : Fin n → ℝ) (D : ℝ) (E : Fin n → ℝ) (μStar μ : ℝ)
    (h0 : 0 < linearizedPseudoWeight N M C D E μStar μ)
    (h1 : linearizedPseudoWeight N M C D E μStar μ < 1)
    (hCE : C ⬝ᵥ E ≠ 0) :
    let α := linearizedPseudoWeight N M C D E μStar μ
    let ν : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ C ⬝ᵥ v
        map_add' := dotProduct_add C
        map_smul' := fun r v ↦ dotProduct_smul r C v }
    let v_pos : Fin n → ℝ := if activePos then -(α / (1 - α)) • E else E
    let v_neg : Fin n → ℝ := if activePos then E else -(α / (1 - α)) • E
    IsFilippovSliding ν v_pos v_neg ∧
      (if activePos then 1 - filippovWeight ν v_pos v_neg else filippovWeight ν v_pos v_neg) =
        α ∧
      filippovSlidingVec ν v_pos v_neg = 0 ∧
      (IsFilippovAttracting ν v_pos v_neg ↔ 0 < (if activePos then (1 : ℝ) else -1) * (C ⬝ᵥ E)) ∧
      (IsFilippovEscaping ν v_pos v_neg ↔ (if activePos then (1 : ℝ) else -1) * (C ⬝ᵥ E) < 0) := by
  intro α ν v_pos v_neg
  have h1m : 0 < 1 - α := sub_pos.mpr h1
  have h1m_ne : 1 - α ≠ 0 := ne_of_gt h1m
  have hratio : 0 < α / (1 - α) := div_pos h0 h1m
  cases activePos
  · have hν_pos : ν v_pos = C ⬝ᵥ E := rfl
    have hν_neg : ν v_neg = -(α / (1 - α)) * (C ⬝ᵥ E) := by
      simp only [ν, v_neg, Bool.false_eq_true, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk,
        dotProduct_smul, smul_eq_mul]
    have hprod : ν v_pos * ν v_neg = -(α / (1 - α)) * ((C ⬝ᵥ E) * (C ⬝ᵥ E)) := by
      rw [hν_pos, hν_neg]; ring
    have hslid : IsFilippovSliding ν v_pos v_neg := by
      rw [isFilippovSliding_iff, hprod]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hratio) (mul_self_pos.mpr hCE)
    have hwt : (if false then 1 - filippovWeight ν v_pos v_neg else filippovWeight ν v_pos v_neg) =
        α := by
      simp only [Bool.false_eq_true, ↓reduceIte, filippovWeight_def, hν_pos, hν_neg]
      field_simp [h1m_ne, hCE]
      ring
    have hvec : filippovSlidingVec ν v_pos v_neg = 0 := by
      rw [filippovSlidingVec_def]
      have hwt' : filippovWeight ν v_pos v_neg = α := hwt
      rw [hwt']
      dsimp only [v_pos, v_neg]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [smul_smul, mul_neg, mul_div_cancel₀ _ h1m_ne, neg_smul, add_neg_cancel]
    have hattr : IsFilippovAttracting ν v_pos v_neg ↔
        0 < (if false then (1 : ℝ) else -1) * (C ⬝ᵥ E) := by
      rw [isFilippovAttracting_iff, hν_pos, hν_neg]
      simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_pos]
      refine ⟨fun h ↦ h.1, fun hlt ↦ ⟨hlt, ?_⟩⟩
      nlinarith
    have hesc : IsFilippovEscaping ν v_pos v_neg ↔
        (if false then (1 : ℝ) else -1) * (C ⬝ᵥ E) < 0 := by
      rw [isFilippovEscaping_iff, hν_pos, hν_neg]
      simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_lt_zero]
      refine ⟨fun h ↦ h.1, fun hgt ↦ ⟨hgt, ?_⟩⟩
      nlinarith
    exact ⟨hslid, hwt, hvec, hattr, hesc⟩
  · have hν_neg : ν v_neg = C ⬝ᵥ E := rfl
    have hν_pos : ν v_pos = -(α / (1 - α)) * (C ⬝ᵥ E) := by
      simp only [ν, v_pos, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_smul,
        smul_eq_mul]
    have hprod : ν v_pos * ν v_neg = -(α / (1 - α)) * ((C ⬝ᵥ E) * (C ⬝ᵥ E)) := by
      rw [hν_pos, hν_neg]; ring
    have hslid : IsFilippovSliding ν v_pos v_neg := by
      rw [isFilippovSliding_iff, hprod]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hratio) (mul_self_pos.mpr hCE)
    have hwt : (if true then 1 - filippovWeight ν v_pos v_neg else filippovWeight ν v_pos v_neg) =
        α := by
      simp only [↓reduceIte, one_sub_filippovWeight hslid.map_ne, hν_pos, hν_neg]
      field_simp [h1m_ne, hCE]
      ring
    have hvec : filippovSlidingVec ν v_pos v_neg = 0 := by
      rw [filippovSlidingVec_def]
      have hwt' : filippovWeight ν v_pos v_neg = 1 - α := by
        simp only [↓reduceIte] at hwt
        linarith
      rw [hwt', sub_sub_cancel]
      dsimp only [v_pos, v_neg]
      simp only [↓reduceIte]
      rw [smul_smul, mul_neg, mul_div_cancel₀ _ h1m_ne, neg_smul, neg_add_cancel]
    have hattr : IsFilippovAttracting ν v_pos v_neg ↔
        0 < (if true then (1 : ℝ) else -1) * (C ⬝ᵥ E) := by
      rw [isFilippovAttracting_iff, hν_pos, hν_neg]
      simp only [↓reduceIte, one_mul]
      refine ⟨fun h ↦ h.2, fun hgt ↦ ⟨?_, hgt⟩⟩
      nlinarith
    have hesc : IsFilippovEscaping ν v_pos v_neg ↔
        (if true then (1 : ℝ) else -1) * (C ⬝ᵥ E) < 0 := by
      rw [isFilippovEscaping_iff, hν_pos, hν_neg]
      simp only [↓reduceIte, one_mul]
      refine ⟨fun h ↦ h.2, fun hlt ↦ ⟨?_, hlt⟩⟩
      nlinarith
    exact ⟨hslid, hwt, hvec, hattr, hesc⟩

end LinearizedBEB

/-! ### 3. Coordinate-Chart Matrix Criterion and Planar Witnesses -/

section ChartAndWitnesses

/-- Coordinate-chart matrix criterion for `ODE.IsBoundaryEquilibriumBifurcation` on an arbitrary
real normed space `E` equipped with a continuous linear isomorphism `e : E ≃L[ℝ] (Fin n → ℝ)`. -/
theorem IsBoundaryEquilibriumBifurcation.of_equiv_matrix_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ))
    {F₁ F₂ : E → ℝ → E} {H : E → ℝ → ℝ}
    {activePos : Bool} {xStar : E} {μStar : ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (M C : Fin n → ℝ) (D : ℝ) (hN : IsUnit N.det)
    (hC_ne : C ≠ 0)
    (hact : (if activePos then F₁ else F₂) xStar μStar = 0)
    (hopp : (if activePos then F₂ else F₁) xStar μStar ≠ 0)
    (hH : H xStar μStar = 0)
    (hFx : HasFDerivAt (fun x ↦ (if activePos then F₁ else F₂) x μStar)
      ((e.symm : (Fin n → ℝ) →L[ℝ] E).comp
        (N.mulVecLin.toContinuousLinearMap.comp (e : E →L[ℝ] (Fin n → ℝ)))) xStar)
    (hFμ : HasDerivAt (fun μ ↦ (if activePos then F₁ else F₂) xStar μ) (e.symm M) μStar)
    (Hx' : E →L[ℝ] ℝ)
    (hHx : HasFDerivAt (fun x ↦ H x μStar) Hx' xStar)
    (hC : ∀ v, Hx' v = C ⬝ᵥ e v)
    (hHμ : HasDerivAt (fun μ ↦ H xStar μ) D μStar)
    (hTrans : D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0) :
    IsBoundaryEquilibriumBifurcation F₁ F₂ H activePos xStar μStar := by
  rw [← isBoundaryEquilibriumBifurcation_conj_iff e]
  set F_act := if activePos then F₁ else F₂
  set F_act' : (Fin n → ℝ) → ℝ → (Fin n → ℝ) :=
    if activePos then (fun y μ ↦ e (F₁ (e.symm y) μ)) else (fun y μ ↦ e (F₂ (e.symm y) μ))
  set F_opp' : (Fin n → ℝ) → ℝ → (Fin n → ℝ) :=
    if activePos then (fun y μ ↦ e (F₂ (e.symm y) μ)) else (fun y μ ↦ e (F₁ (e.symm y) μ))
  have hF_act' : ∀ y μ, F_act' y μ = e (F_act (e.symm y) μ) := fun y μ ↦ by
    cases activePos <;> rfl
  have hF_opp' : ∀ y μ, F_opp' y μ = e ((if activePos then F₂ else F₁) (e.symm y) μ) :=
    fun y μ ↦ by cases activePos <;> rfl
  have he_inv : e.symm (e xStar) = xStar := e.symm_apply_apply xStar
  have hact' : F_act' (e xStar) μStar = 0 := by rw [hF_act', he_inv, hact, map_zero]
  have hopp' : F_opp' (e xStar) μStar ≠ 0 := by
    rw [hF_opp', he_inv]
    intro hz
    exact hopp (e.injective (hz.trans (map_zero e).symm))
  have hH' : H (e.symm (e xStar)) μStar = 0 := by rw [he_inv]; exact hH
  have hFx_at : HasFDerivAt (fun x ↦ F_act x μStar)
      ((e.symm : (Fin n → ℝ) →L[ℝ] E).comp
        (N.mulVecLin.toContinuousLinearMap.comp (e : E →L[ℝ] (Fin n → ℝ))))
      (e.symm (e xStar)) := by
    rw [he_inv]; exact hFx
  have hF_act_fun : (fun y ↦ F_act' y μStar) =
      (e : E →L[ℝ] (Fin n → ℝ)) ∘ (fun x ↦ F_act x μStar) ∘ (e.symm : (Fin n → ℝ) →L[ℝ] E) :=
    funext fun y ↦ hF_act' y μStar
  have hFx' : HasFDerivAt (fun y ↦ F_act' y μStar) N.mulVecLin.toContinuousLinearMap (e xStar) := by
    rw [hF_act_fun]
    have hcomp := e.hasFDerivAt.comp (e xStar) (hFx_at.comp (e xStar) e.symm.hasFDerivAt)
    refine hcomp.congr_fderiv ?_
    ext v i
    simp [ContinuousLinearMap.comp_apply, e.apply_symm_apply]
  have hFμ_fun : (fun μ ↦ F_act' (e xStar) μ) =
      (e : E →L[ℝ] (Fin n → ℝ)) ∘ (fun μ ↦ F_act xStar μ) :=
    funext fun μ ↦ by rw [hF_act', he_inv]; rfl
  have hFμ' : HasDerivAt (fun μ ↦ F_act' (e xStar) μ) M μStar := by
    rw [hFμ_fun]
    have hcomp := e.hasFDerivAt.comp_hasDerivAt μStar hFμ
    simpa only [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] using hcomp
  have hHx_at : HasFDerivAt (fun x ↦ H x μStar) Hx' (e.symm (e xStar)) := by
    rw [he_inv]; exact hHx
  have hHx' : HasFDerivAt (fun y ↦ H (e.symm y) μStar)
      (Hx'.comp (e.symm : (Fin n → ℝ) →L[ℝ] E)) (e xStar) :=
    hHx_at.comp (e xStar) e.symm.hasFDerivAt
  have hC' : ∀ v, (Hx'.comp (e.symm : (Fin n → ℝ) →L[ℝ] E)) v = C ⬝ᵥ v := fun v ↦ by
    rw [ContinuousLinearMap.comp_apply]
    simpa only [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] using hC (e.symm v)
  have hHμ_fun : (fun μ ↦ H (e.symm (e xStar)) μ) = fun μ ↦ H xStar μ :=
    funext fun μ ↦ by rw [he_inv]
  have hHμ' : HasDerivAt (fun μ ↦ H (e.symm (e xStar)) μ) D μStar := by
    rw [hHμ_fun]; exact hHμ
  exact IsBoundaryEquilibriumBifurcation.of_matrix_hasFDerivAt N M C D hN hC_ne hact' hopp' hH'
    hFx' hFμ' _ hHx' hC' hHμ' hTrans

private theorem hasFDerivAt_proj_fin2 (i : Fin 2) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun v : Fin 2 → ℝ ↦ v i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt

private noncomputable def witnessDiagMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (-1 : ℝ) else -2 else 0

private theorem witnessDiagMat_det : witnessDiagMat.det = 2 := by
  rw [Matrix.det_fin_two]
  simp only [witnessDiagMat, Matrix.of_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
    mul_zero, sub_zero]
  norm_num

private theorem witnessDiagMat_isUnit : IsUnit witnessDiagMat.det := by
  rw [witnessDiagMat_det]
  norm_num

private theorem witnessDiagMat_inv_mulVec (v : Fin 2 → ℝ) :
    witnessDiagMat⁻¹ *ᵥ v = fun i : Fin 2 ↦ if i = 0 then -v 0 else -(1 / 2 : ℝ) * v 1 := by
  have hmul : witnessDiagMat *ᵥ
      (fun i : Fin 2 ↦ if i = 0 then -v 0 else -(1 / 2 : ℝ) * v 1) = v := by
    ext i
    fin_cases i <;> simp [witnessDiagMat, Matrix.mulVec, dotProduct]
  calc
    witnessDiagMat⁻¹ *ᵥ v
      = witnessDiagMat⁻¹ *ᵥ (witnessDiagMat *ᵥ
          (fun i : Fin 2 ↦ if i = 0 then -v 0 else -(1 / 2 : ℝ) * v 1)) := by rw [hmul]
    _ = fun i : Fin 2 ↦ if i = 0 then -v 0 else -(1 / 2 : ℝ) * v 1 :=
      inv_mulVec_mulVec_of_isUnit witnessDiagMat witnessDiagMat_isUnit _

private noncomputable def witnessActiveField (x : Fin 2 → ℝ) (μ : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then -x 0 + μ else -2 * x 1

private theorem witnessActiveField_hasFDerivAt_x :
    HasFDerivAt (fun x ↦ witnessActiveField x 0)
      witnessDiagMat.mulVecLin.toContinuousLinearMap 0 := by
  have h0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ -x 0 + 0)
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) 0 :=
    (hasFDerivAt_proj_fin2 0 0).neg.add_const 0
  have h1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (-2 : ℝ) * x 1)
      ((-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) 0 :=
    (hasFDerivAt_proj_fin2 1 0).const_smul (-2 : ℝ)
  have hpi : HasFDerivAt (fun x : Fin 2 → ℝ ↦ witnessActiveField x 0)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
        else (-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) 0 := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact h0
    · exact h1
  convert hpi using 1
  ext v i
  fin_cases i <;> simp [witnessDiagMat, Matrix.mulVec, dotProduct]

private theorem witnessActiveField_hasDerivAt_mu :
    HasDerivAt (fun μ ↦ witnessActiveField 0 μ)
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) 0 := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · simpa [witnessActiveField] using (hasDerivAt_id (0 : ℝ)).const_add (0 : ℝ)
  · simpa [witnessActiveField] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

private theorem witnessDiagMat_dot_inv_mulVec (c₀ e₀ e₁ : ℝ) :
    (fun i : Fin 2 ↦ if i = 0 then c₀ else 0) ⬝ᵥ
      (witnessDiagMat⁻¹ *ᵥ (fun i : Fin 2 ↦ if i = 0 then e₀ else e₁)) = -c₀ * e₀ := by
  rw [witnessDiagMat_inv_mulVec]
  simp [dotProduct]

private theorem witnessActiveField_beb
    (F₂ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (H : (Fin 2 → ℝ) → ℝ → ℝ)
    (C : Fin 2 → ℝ) (D : ℝ) (hC_ne : C ≠ 0)
    (hopp : F₂ 0 0 ≠ 0) (hH0 : H 0 0 = 0)
    (Hx' : (Fin 2 → ℝ) →L[ℝ] ℝ) (hHx : HasFDerivAt (fun x ↦ H x 0) Hx' 0)
    (hC : ∀ v, Hx' v = C ⬝ᵥ v) (hHμ : HasDerivAt (fun μ ↦ H 0 μ) D 0)
    (hTrans : D - C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)) ≠ 0) :
    IsBoundaryEquilibriumBifurcation witnessActiveField F₂ H true 0 0 := by
  have hact : witnessActiveField 0 0 = 0 := by
    ext i
    fin_cases i <;> simp [witnessActiveField]
  exact IsBoundaryEquilibriumBifurcation.of_matrix_hasFDerivAt witnessDiagMat
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) C D witnessDiagMat_isUnit hC_ne
    hact hopp hH0 witnessActiveField_hasFDerivAt_x witnessActiveField_hasDerivAt_mu
    Hx' hHx hC hHμ hTrans

/-- Concrete `Fin 2` witness of a boundary equilibrium bifurcation on `{H > 0}` (`activePos = true`)
undergoing **persistence** (`C ⬝ᵥ (N⁻¹ *ᵥ E) = -1 < 0`): one admissible equilibrium exists on each
side of `μ = 0` — on `(-1, 0)` a pseudo-equilibrium (`0 < α_P < 1`) with virtual regular branch
(`λ₁ < 0`), and on `(0, 1)` an admissible regular branch (`λ₁ > 0`) with `α_P < 0`. -/
theorem boundaryEquilibrium_persistence_witness_fin2 :
    let F₁ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) :=
      fun x μ i ↦ if i = 0 then -x 0 + μ else -2 * x 1
    let F₂ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ i ↦ if i = 0 then 1 else 0
    let H : (Fin 2 → ℝ) → ℝ → ℝ := fun x _ ↦ x 0
    let N : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (-1 : ℝ) else -2 else 0
    let M : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let E : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let C : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let D : ℝ := 0
    IsBoundaryEquilibriumBifurcation F₁ F₂ H true 0 0 ∧
    0 < (if true then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) ∧
    (∀ μ ≠ 0,
      (if true then (-1 : ℝ) else 1) *
        (linearizedAdmissibility N M C D 0 μ * linearizedPseudoWeight N M C D E 0 μ) > 0) ∧
    (∀ μ ∈ Set.Ioo (-1) 0,
      0 < linearizedPseudoWeight N M C D E 0 μ ∧
      linearizedPseudoWeight N M C D E 0 μ < 1 ∧
      isRegularVirtual true (linearizedAdmissibility N M C D 0 μ)) ∧
    (∀ μ ∈ Set.Ioo 0 1,
      linearizedPseudoWeight N M C D E 0 μ < 0 ∧
      isRegularAdmissible true (linearizedAdmissibility N M C D 0 μ)) := by
  intro F₁ F₂ H N M E C D
  change IsBoundaryEquilibriumBifurcation witnessActiveField F₂ H true 0 0 ∧
    0 < (if true then (-1 : ℝ) else 1) * (C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ E)) ∧
    (∀ μ ≠ 0,
      (if true then (-1 : ℝ) else 1) *
        (linearizedAdmissibility witnessDiagMat M C D 0 μ *
          linearizedPseudoWeight witnessDiagMat M C D E 0 μ) > 0) ∧
    (∀ μ ∈ Set.Ioo (-1) 0,
      0 < linearizedPseudoWeight witnessDiagMat M C D E 0 μ ∧
      linearizedPseudoWeight witnessDiagMat M C D E 0 μ < 1 ∧
      isRegularVirtual true (linearizedAdmissibility witnessDiagMat M C D 0 μ)) ∧
    (∀ μ ∈ Set.Ioo 0 1,
      linearizedPseudoWeight witnessDiagMat M C D E 0 μ < 0 ∧
      isRegularAdmissible true (linearizedAdmissibility witnessDiagMat M C D 0 μ))
  have hC_ne : C ≠ 0 := fun h ↦ by simpa [C] using congrFun h 0
  have hopp : F₂ 0 0 ≠ 0 := fun h ↦ by simpa [F₂] using congrFun h 0
  have hC : ∀ v : Fin 2 → ℝ,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) v = C ⬝ᵥ v :=
    fun v ↦ by simp [C, dotProduct]
  have hHμ : HasDerivAt (fun μ ↦ H 0 μ) D 0 :=
    hasDerivAt_const 0 ((0 : Fin 2 → ℝ) 0)
  have hCE : C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ E) = -1 := by
    simpa [C, E] using witnessDiagMat_dot_inv_mulVec 1 1 0
  have hTrans : D - C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ M) = 1 := by
    dsimp only [D]
    rw [show C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ M) = -1 by
      simpa [C, M] using witnessDiagMat_dot_inv_mulVec 1 1 0]
    norm_num
  have hbeb := witnessActiveField_beb F₂ H C D hC_ne hopp (by simp [H])
    _ (hasFDerivAt_proj_fin2 0 0) hC hHμ (ne_of_eq_of_ne hTrans one_ne_zero)
  have hCE_pers : 0 < (if true then (-1 : ℝ) else 1) * (C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ E)) := by
    rw [hCE]; norm_num
  have hTrans_neg : (if true then (-1 : ℝ) else 1) * (D - C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ M)) < 0 := by
    rw [hTrans]; norm_num
  have hIoo : Set.Ioo (-1 : ℝ) 0 =
      Set.Ioo (0 + C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ E) / (D - C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ M))) 0 := by
    rw [hTrans, hCE]
    norm_num
  refine ⟨hbeb, hCE_pers,
    fun μ hμ ↦ linearizedBEB_persistence_mul_sign true hCE_pers
      (ne_of_eq_of_ne hTrans one_ne_zero) hμ,
    fun μ hμ ↦ linearizedBEB_persistence_Ioo_left true hCE_pers hTrans_neg (hIoo ▸ hμ),
    fun μ hμ ↦ ?_⟩
  have hlam : 0 < linearizedAdmissibility witnessDiagMat M C D 0 μ := by
    rw [linearizedAdmissibility_def,
      show D - C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ M) = 1 from hTrans]
    linarith [hμ.1]
  exact ⟨(linearizedBEB_persistence_admissible_iff true hCE_pers).mp hlam, hlam⟩

/-- Concrete `Fin 2` witness of a boundary equilibrium bifurcation on `{H > 0}` (`activePos = true`)
undergoing a **non-smooth fold** (`C ⬝ᵥ (N⁻¹ *ᵥ E) = 1 > 0`): zero admissible equilibria exist for
`μ ∈ (-1, 0)`, while two admissible equilibria (`0 < α_P < 1` pseudo-equilibrium and `0 < λ₁`
regular equilibrium) coexist and collide at `μ = 0` on `(0, 1)`. -/
theorem boundaryEquilibrium_fold_witness_fin2 :
    let F₁ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) :=
      fun x μ i ↦ if i = 0 then -x 0 + μ else -2 * x 1
    let F₂ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ i ↦ if i = 0 then 1 else 0
    let H : (Fin 2 → ℝ) → ℝ → ℝ := fun x μ ↦ -x 0 + 2 * μ
    let N : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (-1 : ℝ) else -2 else 0
    let M : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let E : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let C : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
    let D : ℝ := 2
    IsBoundaryEquilibriumBifurcation F₁ F₂ H true 0 0 ∧
    (if true then (-1 : ℝ) else 1) * (C ⬝ᵥ (N⁻¹ *ᵥ E)) < 0 ∧
    (∀ μ ≠ 0,
      (if true then (-1 : ℝ) else 1) *
        (linearizedAdmissibility N M C D 0 μ * linearizedPseudoWeight N M C D E 0 μ) < 0) ∧
    (∀ μ ∈ Set.Ioo 0 1,
      0 < linearizedPseudoWeight N M C D E 0 μ ∧
      linearizedPseudoWeight N M C D E 0 μ < 1 ∧
      isRegularAdmissible true (linearizedAdmissibility N M C D 0 μ)) ∧
    (∀ μ ∈ Set.Ioo (-1) 0,
      linearizedPseudoWeight N M C D E 0 μ < 0 ∧
      isRegularVirtual true (linearizedAdmissibility N M C D 0 μ)) := by
  intro F₁ F₂ H N M E C D
  change IsBoundaryEquilibriumBifurcation witnessActiveField F₂ H true 0 0 ∧
    (if true then (-1 : ℝ) else 1) * (C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ E)) < 0 ∧
    (∀ μ ≠ 0,
      (if true then (-1 : ℝ) else 1) *
        (linearizedAdmissibility witnessDiagMat M C D 0 μ *
          linearizedPseudoWeight witnessDiagMat M C D E 0 μ) < 0) ∧
    (∀ μ ∈ Set.Ioo 0 1,
      0 < linearizedPseudoWeight witnessDiagMat M C D E 0 μ ∧
      linearizedPseudoWeight witnessDiagMat M C D E 0 μ < 1 ∧
      isRegularAdmissible true (linearizedAdmissibility witnessDiagMat M C D 0 μ)) ∧
    (∀ μ ∈ Set.Ioo (-1) 0,
      linearizedPseudoWeight witnessDiagMat M C D E 0 μ < 0 ∧
      isRegularVirtual true (linearizedAdmissibility witnessDiagMat M C D 0 μ))
  have hC_ne : C ≠ 0 := fun h ↦ by simpa [C] using congrFun h 0
  have hopp : F₂ 0 0 ≠ 0 := fun h ↦ by simpa [F₂] using congrFun h 0
  have hHx : HasFDerivAt (fun x ↦ H x 0)
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) 0 := by
    simpa [H] using (hasFDerivAt_proj_fin2 0 0).neg.add_const (2 * (0 : ℝ))
  have hC : ∀ v : Fin 2 → ℝ,
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) v = C ⬝ᵥ v :=
    fun v ↦ by simp [C, dotProduct]
  have hHμ : HasDerivAt (fun μ ↦ H 0 μ) D 0 := by
    simpa [H, D] using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (-(0 : Fin 2 → ℝ) 0)
  have hCE : C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ E) = 1 := by
    simpa [C, E] using witnessDiagMat_dot_inv_mulVec (-1) 1 0
  have hTrans : D - C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ M) = 1 := by
    dsimp only [D]
    rw [show C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ M) = 1 by
      simpa [C, M] using witnessDiagMat_dot_inv_mulVec (-1) 1 0]
    norm_num
  have hbeb := witnessActiveField_beb F₂ H C D hC_ne hopp (by simp [H])
    _ hHx hC hHμ (ne_of_eq_of_ne hTrans one_ne_zero)
  have hCE_fold : (if true then (-1 : ℝ) else 1) * (C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ E)) < 0 := by
    rw [hCE]; norm_num
  have hTrans_neg : (if true then (-1 : ℝ) else 1) * (D - C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ M)) < 0 := by
    rw [hTrans]; norm_num
  have hIoo : Set.Ioo (0 : ℝ) 1 =
      Set.Ioo 0 (0 + C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ E) / (D - C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ M))) := by
    rw [hTrans, hCE]
    norm_num
  refine ⟨hbeb, hCE_fold,
    fun μ hμ ↦ linearizedBEB_fold_mul_sign true hCE_fold (ne_of_eq_of_ne hTrans one_ne_zero) hμ,
    fun μ hμ ↦ linearizedBEB_fold_Ioo_right true hCE_fold hTrans_neg (hIoo ▸ hμ),
    fun μ hμ ↦ ?_⟩
  have hlam : linearizedAdmissibility witnessDiagMat M C D 0 μ < 0 := by
    rw [linearizedAdmissibility_def,
      show D - C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ M) = 1 from hTrans]
    linarith [hμ.2]
  exact ⟨(linearizedBEB_fold_virtual_iff true hCE_fold).mp hlam, hlam⟩

/-- Concrete `Fin 2` **sharpness witness** for the degeneracy `C ⬝ᵥ (N⁻¹ *ᵥ E) = 0`:
even when `ODE.IsBoundaryEquilibriumBifurcation` holds (`D - C ⬝ᵥ (N⁻¹ *ᵥ M) = 1 ≠ 0` and
`E = (0, 1) ≠ 0`), if `C ⬝ᵥ (N⁻¹ *ᵥ E) = 0`, then the linearized pseudo-equilibrium system
has **no solution** for `μ = 1` and **infinitely many solutions** (non-uniqueness) for
`μ = 0`. -/
theorem boundaryEquilibrium_degenerate_sharpness_witness_fin2 :
    let F₁ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) :=
      fun x μ i ↦ if i = 0 then -x 0 + μ else -2 * x 1
    let F₂ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ i ↦ if i = 0 then 0 else 1
    let H : (Fin 2 → ℝ) → ℝ → ℝ := fun x _ ↦ x 0
    let N : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (-1 : ℝ) else -2 else 0
    let M : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let E : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let C : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let D : ℝ := 0
    IsBoundaryEquilibriumBifurcation F₁ F₂ H true 0 0 ∧
    C ⬝ᵥ (N⁻¹ *ᵥ E) = 0 ∧
    (¬ ∃ (dxTilde : Fin 2 → ℝ) (alphaP : ℝ),
      N *ᵥ dxTilde + (1 - (0 : ℝ)) • M + alphaP • E = 0 ∧
      C ⬝ᵥ dxTilde + D * (1 - (0 : ℝ)) = 0) ∧
    (∃ (dx₁ dx₂ : Fin 2 → ℝ) (α₁ α₂ : ℝ), α₁ ≠ α₂ ∧
      (N *ᵥ dx₁ + (0 - (0 : ℝ)) • M + α₁ • E = 0 ∧ C ⬝ᵥ dx₁ + D * (0 - (0 : ℝ)) = 0) ∧
      (N *ᵥ dx₂ + (0 - (0 : ℝ)) • M + α₂ • E = 0 ∧ C ⬝ᵥ dx₂ + D * (0 - (0 : ℝ)) = 0)) := by
  intro F₁ F₂ H N M E C D
  change IsBoundaryEquilibriumBifurcation witnessActiveField F₂ H true 0 0 ∧
    C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ E) = 0 ∧
    (¬ ∃ (dxTilde : Fin 2 → ℝ) (alphaP : ℝ),
      witnessDiagMat *ᵥ dxTilde + (1 - (0 : ℝ)) • M + alphaP • E = 0 ∧
      C ⬝ᵥ dxTilde + D * (1 - (0 : ℝ)) = 0) ∧
    (∃ (dx₁ dx₂ : Fin 2 → ℝ) (α₁ α₂ : ℝ), α₁ ≠ α₂ ∧
      (witnessDiagMat *ᵥ dx₁ + (0 - (0 : ℝ)) • M + α₁ • E = 0 ∧
        C ⬝ᵥ dx₁ + D * (0 - (0 : ℝ)) = 0) ∧
      (witnessDiagMat *ᵥ dx₂ + (0 - (0 : ℝ)) • M + α₂ • E = 0 ∧
        C ⬝ᵥ dx₂ + D * (0 - (0 : ℝ)) = 0))
  have hC_ne : C ≠ 0 := fun h ↦ by simpa [C] using congrFun h 0
  have hopp : F₂ 0 0 ≠ 0 := fun h ↦ by simpa [F₂] using congrFun h 1
  have hC : ∀ v : Fin 2 → ℝ,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) v = C ⬝ᵥ v :=
    fun v ↦ by simp [C, dotProduct]
  have hHμ : HasDerivAt (fun μ ↦ H 0 μ) D 0 :=
    hasDerivAt_const 0 ((0 : Fin 2 → ℝ) 0)
  have hCE : C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ E) = 0 := by
    simpa [C, E] using witnessDiagMat_dot_inv_mulVec 1 0 1
  have hTrans : D - C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ M) = 1 := by
    dsimp only [D]
    rw [show C ⬝ᵥ (witnessDiagMat⁻¹ *ᵥ M) = -1 by
      simpa [C, M] using witnessDiagMat_dot_inv_mulVec 1 1 0]
    norm_num
  have hbeb := witnessActiveField_beb F₂ H C D hC_ne hopp (by simp [H])
    _ (hasFDerivAt_proj_fin2 0 0) hC hHμ (ne_of_eq_of_ne hTrans one_ne_zero)
  have hno_sol : ¬ ∃ (dxTilde : Fin 2 → ℝ) (alphaP : ℝ),
      witnessDiagMat *ᵥ dxTilde + (1 - (0 : ℝ)) • M + alphaP • E = 0 ∧
      C ⬝ᵥ dxTilde + D * (1 - (0 : ℝ)) = 0 := by
    rintro ⟨dxTilde, alphaP, h1, h2⟩
    have hdx0 : dxTilde 0 = 0 := by
      simpa [C, D, dotProduct] using h2
    have hrow0 := congrFun h1 0
    simp [witnessDiagMat, M, E, Matrix.mulVec, dotProduct, hdx0] at hrow0
  have hnon_uniq : ∃ (dx₁ dx₂ : Fin 2 → ℝ) (α₁ α₂ : ℝ), α₁ ≠ α₂ ∧
      (witnessDiagMat *ᵥ dx₁ + (0 - (0 : ℝ)) • M + α₁ • E = 0 ∧
        C ⬝ᵥ dx₁ + D * (0 - (0 : ℝ)) = 0) ∧
      (witnessDiagMat *ᵥ dx₂ + (0 - (0 : ℝ)) • M + α₂ • E = 0 ∧
        C ⬝ᵥ dx₂ + D * (0 - (0 : ℝ)) = 0) := by
    refine ⟨0, (fun i : Fin 2 ↦ if i = 0 then 0 else (1 / 2 : ℝ)), 0, 1, zero_ne_one, ?_, ?_⟩
    · constructor
      · ext i
        fin_cases i <;> simp [witnessDiagMat, M, E]
      · simp [C, D]
    · constructor
      · ext i
        fin_cases i <;> simp [witnessDiagMat, M, E, Matrix.mulVec, dotProduct]
      · simp [C, D, dotProduct]
  exact ⟨hbeb, hCE, hno_sol, hnon_uniq⟩

end ChartAndWitnesses

end ODE
