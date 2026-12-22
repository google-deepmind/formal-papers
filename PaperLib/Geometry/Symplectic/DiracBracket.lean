module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Prod.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Dirac Brackets and Maskawa–Nakajima Graph-Gauge Reduction

This module develops the constraint-matrix and Dirac-bracket formalism on finite-dimensional
symplectic vector spaces, product-space Poisson decompositions, the two-constraint formula,
and the Maskawa–Nakajima graph-gauge-fixing theorem.

## Main declarations

- Product symplectic splits: `TauCeti.SymplecticForm.hamiltonianVectorField_prod`,
  `TauCeti.SymplecticForm.poissonBracket_prod`, `_fst`, `_snd`, `_fst_snd`.
- Constraint matrix & Dirac objects: `TauCeti.SymplecticForm.constraintMatrix`,
  `TauCeti.SymplecticForm.diracBracket`, `TauCeti.SymplecticForm.diracVectorField`.
- Algebraic properties, constraint elimination & dynamics: `diracBracket_antisymm`,
  `diracBracket_constraint_left`/`_right`, `diracBracket_eq_fderiv`,
  `hasDerivAt_comp_of_diracVectorField`, `diracBracket_two_constraints`.
- Maskawa–Nakajima theorems: `diracBracket_prod_graph_gauge_eq`,
  `diracVectorField_prod_graph_gauge_eq`, `_real_graph_gauge_eq`.
- Witnesses: `SymplecticGeometry.diracBracket_quad_witness`,
  `SymplecticGeometry.diracBracket_firstClass_nonunit_witness`.

## References

* Mauricio Valenzuela, *Quantization of counterexamples to Dirac's conjecture*, arXiv:2306.03080
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace TauCeti.SymplecticForm

section ProductPoisson

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- On a direct-sum symplectic space `V × W`, the Hamiltonian vector field of a function
differentiable at `(v, w)` splits into the Hamiltonian vector fields of its two coordinate
slices. -/
theorem hamiltonianVectorField_prod (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W)
    {H : V × W → ℝ} {v : V} {w : W} (hH : DifferentiableAt ℝ H (v, w)) :
    (ω₁.prod ω₂).hamiltonianVectorField H (v, w) =
      (ω₁.hamiltonianVectorField (fun x ↦ H (x, w)) v,
        ω₂.hamiltonianVectorField (fun y ↦ H (v, y)) w) := by
  rw [eq_comm, eq_hamiltonianVectorField_iff]
  intro ⟨δv, δw⟩
  rw [prod_apply, apply_hamiltonianVectorField, apply_hamiltonianVectorField,
    TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hH]

/-- On a direct-sum symplectic space `V × W`, the Poisson bracket of functions differentiable at
`(v, w)` is the sum of the factorwise Poisson brackets of their coordinate slices. -/
theorem poissonBracket_prod (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W)
    {F G : V × W → ℝ} {v : V} {w : W}
    (hF : DifferentiableAt ℝ F (v, w)) (hG : DifferentiableAt ℝ G (v, w)) :
    (ω₁.prod ω₂).poissonBracket F G (v, w) =
      ω₁.poissonBracket (fun x ↦ F (x, w)) (fun x ↦ G (x, w)) v +
        ω₂.poissonBracket (fun y ↦ F (v, y)) (fun y ↦ G (v, y)) w := by
  simp only [poissonBracket_def, ω₁.hamiltonianVectorField_prod ω₂ hF,
    ω₁.hamiltonianVectorField_prod ω₂ hG, prod_apply]

/-- Pullbacks of differentiable functions along `Prod.fst` preserve Poisson brackets. -/
theorem poissonBracket_prod_fst (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W)
    {f g : V → ℝ} {v : V} {w : W} (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    (ω₁.prod ω₂).poissonBracket (f ∘ Prod.fst) (g ∘ Prod.fst) (v, w) =
      ω₁.poissonBracket f g v := by
  rw [ω₁.poissonBracket_prod ω₂ (hf.comp (v, w) differentiableAt_fst)
    (hg.comp (v, w) differentiableAt_fst)]; simp

/-- Pullbacks of differentiable functions along `Prod.snd` preserve Poisson brackets. -/
theorem poissonBracket_prod_snd (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W)
    {f g : W → ℝ} {v : V} {w : W} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    (ω₁.prod ω₂).poissonBracket (f ∘ Prod.snd) (g ∘ Prod.snd) (v, w) =
      ω₂.poissonBracket f g w := by
  rw [ω₁.poissonBracket_prod ω₂ (hf.comp (v, w) differentiableAt_snd)
    (hg.comp (v, w) differentiableAt_snd)]; simp

/-- Pullbacks from opposite factors of `V × W` Poisson-commute under `ω₁.prod ω₂`. -/
theorem poissonBracket_prod_fst_snd (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W)
    {f : V → ℝ} {g : W → ℝ} {v : V} {w : W}
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g w) :
    (ω₁.prod ω₂).poissonBracket (f ∘ Prod.fst) (g ∘ Prod.snd) (v, w) = 0 := by
  rw [ω₁.poissonBracket_prod ω₂ (hf.comp (v, w) differentiableAt_fst)
    (hg.comp (v, w) differentiableAt_snd)]; simp

end ProductPoisson

section DiracDefinitions

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The constraint Poisson matrix `Cᵢⱼ = {χᵢ, χⱼ}(x)` associated with `χ` at `x`. -/
noncomputable def constraintMatrix (ω : SymplecticForm V) (χ : ι → V → ℝ) (x : V) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ω.poissonBracket (χ i) (χ j) x

/-- Defining formula for `constraintMatrix`. -/
theorem constraintMatrix_def (ω : SymplecticForm V) (χ : ι → V → ℝ) (x : V) :
    ω.constraintMatrix χ x = Matrix.of fun i j ↦ ω.poissonBracket (χ i) (χ j) x := by rfl

/-- Entrywise evaluation of `constraintMatrix`. -/
@[simp]
theorem constraintMatrix_apply (ω : SymplecticForm V) (χ : ι → V → ℝ) (x : V) (i j : ι) :
    ω.constraintMatrix χ x i j = ω.poissonBracket (χ i) (χ j) x := by rfl

/-- The constraint matrix is skew-symmetric: `Cᵀ = -C`. -/
theorem constraintMatrix_transpose (ω : SymplecticForm V) (χ : ι → V → ℝ) (x : V) :
    (ω.constraintMatrix χ x)ᵀ = -ω.constraintMatrix χ x := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, constraintMatrix_apply, constraintMatrix_apply,
    ← ω.neg_poissonBracket]

/-- Every diagonal entry of `constraintMatrix` vanishes. -/
theorem constraintMatrix_diag (ω : SymplecticForm V) (χ : ι → V → ℝ) (x : V) (i : ι) :
    ω.constraintMatrix χ x i i = 0 := by rw [constraintMatrix_apply, poissonBracket_self]

/-- The determinant of `constraintMatrix` is a unit if and only if the matrix is a unit. -/
theorem isUnit_det_constraintMatrix_iff_isUnit [Fintype ι] [DecidableEq ι]
    (ω : SymplecticForm V) (χ : ι → V → ℝ) (x : V) :
    IsUnit (ω.constraintMatrix χ x).det ↔ IsUnit (ω.constraintMatrix χ x) :=
  (Matrix.isUnit_iff_isUnit_det _).symm

private theorem constraintMatrix_inv_transpose [Fintype ι] [DecidableEq ι]
    (ω : SymplecticForm V) (χ : ι → V → ℝ) (x : V) :
    ((ω.constraintMatrix χ x)⁻¹)ᵀ = -(ω.constraintMatrix χ x)⁻¹ := by
  set C := ω.constraintMatrix χ x
  by_cases hC : IsUnit C.det
  · have hneg : (-C) * (-C⁻¹) = 1 := by simpa [neg_mul, mul_neg] using C.mul_nonsing_inv hC
    rw [Matrix.transpose_nonsing_inv, ω.constraintMatrix_transpose, Matrix.inv_eq_right_inv hneg]
  · simp [Matrix.inv_def, Ring.inverse_non_unit _ hC]

/-- The **Dirac bracket** `{F, G}_D(x) = {F, G}(x) - ∑ i j, {F, χᵢ}(x) C⁻¹ᵢⱼ {χⱼ, G}(x)`.
Where `C` is not invertible, `C⁻¹ = 0` by totalization. -/
noncomputable def diracBracket [Fintype ι] [DecidableEq ι]
    (ω : SymplecticForm V) (χ : ι → V → ℝ) (F G : V → ℝ) (x : V) : ℝ :=
  ω.poissonBracket F G x -
    ∑ i, ∑ j, ω.poissonBracket F (χ i) x * ((ω.constraintMatrix χ x)⁻¹ i j) *
      ω.poissonBracket (χ j) G x

/-- Defining formula for `diracBracket`. -/
theorem diracBracket_def [Fintype ι] [DecidableEq ι]
    (ω : SymplecticForm V) (χ : ι → V → ℝ) (F G : V → ℝ) (x : V) :
    ω.diracBracket χ F G x =
      ω.poissonBracket F G x -
        ∑ i, ∑ j, ω.poissonBracket F (χ i) x * ((ω.constraintMatrix χ x)⁻¹ i j) *
          ω.poissonBracket (χ j) G x := by rfl

/-- The **Dirac vector field** `X_H^D(x) = X_H(x) - ∑ i j, (C⁻¹ᵢⱼ {χⱼ, H}(x)) • X_{χᵢ}(x)`. -/
noncomputable def diracVectorField [Fintype ι] [DecidableEq ι]
    (ω : SymplecticForm V) (χ : ι → V → ℝ) (H : V → ℝ) (x : V) : V :=
  ω.hamiltonianVectorField H x -
    ∑ i, ∑ j, ((ω.constraintMatrix χ x)⁻¹ i j * ω.poissonBracket (χ j) H x) •
      ω.hamiltonianVectorField (χ i) x

/-- Defining formula for `diracVectorField`. -/
theorem diracVectorField_def [Fintype ι] [DecidableEq ι]
    (ω : SymplecticForm V) (χ : ι → V → ℝ) (H : V → ℝ) (x : V) :
    ω.diracVectorField χ H x =
      ω.hamiltonianVectorField H x -
        ∑ i, ∑ j, ((ω.constraintMatrix χ x)⁻¹ i j * ω.poissonBracket (χ j) H x) •
          ω.hamiltonianVectorField (χ i) x := by rfl

end DiracDefinitions

section DiracAlgebra

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [DecidableEq ι]

private lemma poissonBracket_add_left (ω : SymplecticForm V) {F F' : V → ℝ} (G : V → ℝ) {x : V}
    (hF : DifferentiableAt ℝ F x) (hF' : DifferentiableAt ℝ F' x) :
    ω.poissonBracket (F + F') G x = ω.poissonBracket F G x + ω.poissonBracket F' G x := by
  simp only [poissonBracket_eq_fderiv, fderiv_add hF hF', add_apply]

/-- The Dirac bracket is antisymmetric. -/
theorem diracBracket_antisymm (ω : SymplecticForm V) (χ : ι → V → ℝ) (F G : V → ℝ) (x : V) :
    ω.diracBracket χ F G x = -ω.diracBracket χ G F x := by
  rw [diracBracket_def, diracBracket_def, ← ω.neg_poissonBracket F G x]
  have hsum : ∑ i, ∑ j, ω.poissonBracket G (χ i) x * (ω.constraintMatrix χ x)⁻¹ i j *
      ω.poissonBracket (χ j) F x = -(∑ i, ∑ j, ω.poissonBracket F (χ i) x *
        (ω.constraintMatrix χ x)⁻¹ i j * ω.poissonBracket (χ j) G x) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinv := congrFun (congrFun (ω.constraintMatrix_inv_transpose χ x) i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hinv
    rw [← ω.neg_poissonBracket (χ j) G x, ← ω.neg_poissonBracket F (χ i) x, hinv]; ring
  rw [hsum]; ring

/-- The Dirac bracket of any function with itself vanishes. -/
@[simp]
theorem diracBracket_self (ω : SymplecticForm V) (χ : ι → V → ℝ) (F : V → ℝ) (x : V) :
    ω.diracBracket χ F F x = 0 := by linarith [ω.diracBracket_antisymm χ F F x]

/-- The Dirac bracket with a constant on the left vanishes. -/
@[simp]
theorem diracBracket_const_left (ω : SymplecticForm V) (χ : ι → V → ℝ) (c : ℝ) (G : V → ℝ)
    (x : V) : ω.diracBracket χ (fun _ ↦ c) G x = 0 := by simp [diracBracket_def]

/-- The Dirac bracket with a constant on the right vanishes. -/
@[simp]
theorem diracBracket_const_right (ω : SymplecticForm V) (χ : ι → V → ℝ) (F : V → ℝ) (c : ℝ)
    (x : V) : ω.diracBracket χ F (fun _ ↦ c) x = 0 := by simp [diracBracket_def]

/-- The Dirac bracket is homogeneous in its first argument. -/
@[simp]
theorem diracBracket_const_mul_left (ω : SymplecticForm V) (χ : ι → V → ℝ) (c : ℝ)
    (F G : V → ℝ) (x : V) :
    ω.diracBracket χ (fun y ↦ c * F y) G x = c * ω.diracBracket χ F G x := by
  simp only [diracBracket_def, poissonBracket_const_mul_left, mul_assoc, ← Finset.mul_sum,
    ← mul_sub]

/-- The Dirac bracket is homogeneous in its second argument. -/
@[simp]
theorem diracBracket_const_mul_right (ω : SymplecticForm V) (χ : ι → V → ℝ) (F : V → ℝ)
    (c : ℝ) (G : V → ℝ) (x : V) :
    ω.diracBracket χ F (fun y ↦ c * G y) x = c * ω.diracBracket χ F G x := by
  rw [ω.diracBracket_antisymm, ω.diracBracket_const_mul_left, ω.diracBracket_antisymm χ F G x]
  ring

/-- Negating the first argument negates the Dirac bracket. -/
@[simp]
theorem diracBracket_neg_left (ω : SymplecticForm V) (χ : ι → V → ℝ) (F G : V → ℝ) (x : V) :
    ω.diracBracket χ (-F) G x = -ω.diracBracket χ F G x := by
  simp only [diracBracket_def, poissonBracket_neg_left, neg_mul, Finset.sum_neg_distrib]; ring

/-- Negating the second argument negates the Dirac bracket. -/
@[simp]
theorem diracBracket_neg_right (ω : SymplecticForm V) (χ : ι → V → ℝ) (F G : V → ℝ) (x : V) :
    ω.diracBracket χ F (-G) x = -ω.diracBracket χ F G x := by
  simp only [diracBracket_def, poissonBracket_neg_right, mul_neg, Finset.sum_neg_distrib]; ring

/-- The Dirac bracket is additive in its first argument on differentiable observables. -/
theorem diracBracket_add_left (ω : SymplecticForm V) (χ : ι → V → ℝ) {F F' : V → ℝ} (G : V → ℝ)
    {x : V} (hF : DifferentiableAt ℝ F x) (hF' : DifferentiableAt ℝ F' x) :
    ω.diracBracket χ (F + F') G x = ω.diracBracket χ F G x + ω.diracBracket χ F' G x := by
  simp only [diracBracket_def, ω.poissonBracket_add_left _ hF hF', add_mul,
    Finset.sum_add_distrib]; ring

/-- The Dirac bracket is additive in its second argument on differentiable observables. -/
theorem diracBracket_add_right (ω : SymplecticForm V) (χ : ι → V → ℝ) (F : V → ℝ) {G G' : V → ℝ}
    {x : V} (hG : DifferentiableAt ℝ G x) (hG' : DifferentiableAt ℝ G' x) :
    ω.diracBracket χ F (G + G') x = ω.diracBracket χ F G x + ω.diracBracket χ F G' x := by
  rw [ω.diracBracket_antisymm, ω.diracBracket_add_left χ F hG hG', neg_add,
    ← ω.diracBracket_antisymm, ← ω.diracBracket_antisymm]

/-- The Dirac bracket is subtractive in its first argument on differentiable observables. -/
theorem diracBracket_sub_left (ω : SymplecticForm V) (χ : ι → V → ℝ) {F F' : V → ℝ} (G : V → ℝ)
    {x : V} (hF : DifferentiableAt ℝ F x) (hF' : DifferentiableAt ℝ F' x) :
    ω.diracBracket χ (F - F') G x = ω.diracBracket χ F G x - ω.diracBracket χ F' G x := by
  simp only [diracBracket_def, ω.poissonBracket_sub_left _ hF hF', sub_mul,
    Finset.sum_sub_distrib]; ring

/-- The Dirac bracket is subtractive in its second argument on differentiable observables. -/
theorem diracBracket_sub_right (ω : SymplecticForm V) (χ : ι → V → ℝ) (F : V → ℝ) {G G' : V → ℝ}
    {x : V} (hG : DifferentiableAt ℝ G x) (hG' : DifferentiableAt ℝ G' x) :
    ω.diracBracket χ F (G - G') x = ω.diracBracket χ F G x - ω.diracBracket χ F G' x := by
  rw [ω.diracBracket_antisymm, ω.diracBracket_sub_left χ F hG hG',
    ω.diracBracket_antisymm χ F G, ω.diracBracket_antisymm χ F G']; ring

/-- Every constraint function is a Casimir on the left when the constraint matrix is invertible. -/
theorem diracBracket_constraint_left (ω : SymplecticForm V) (χ : ι → V → ℝ) (G : V → ℝ) {x : V}
    (hdet : IsUnit (ω.constraintMatrix χ x).det) (i : ι) :
    ω.diracBracket χ (χ i) G x = 0 := by
  rw [diracBracket_def, Finset.sum_comm]
  have hmul := Matrix.mul_nonsing_inv (ω.constraintMatrix χ x) hdet
  have hsum :
      ∑ j, ∑ k, ω.poissonBracket (χ i) (χ k) x * (ω.constraintMatrix χ x)⁻¹ k j *
          ω.poissonBracket (χ j) G x = ω.poissonBracket (χ i) G x := by
    calc ∑ j, ∑ k, ω.poissonBracket (χ i) (χ k) x * (ω.constraintMatrix χ x)⁻¹ k j *
            ω.poissonBracket (χ j) G x
        = ∑ j, ((ω.constraintMatrix χ x * (ω.constraintMatrix χ x)⁻¹) i j) *
            ω.poissonBracket (χ j) G x := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mul_apply, constraintMatrix_apply, Finset.sum_mul]
      _ = ω.poissonBracket (χ i) G x := by simp [hmul, Matrix.one_apply]
  rw [hsum, sub_self]

/-- Every constraint function is a Casimir on the right when the constraint matrix is invertible. -/
theorem diracBracket_constraint_right (ω : SymplecticForm V) (χ : ι → V → ℝ) (F : V → ℝ) {x : V}
    (hdet : IsUnit (ω.constraintMatrix χ x).det) (i : ι) :
    ω.diracBracket χ F (χ i) x = 0 := by
  rw [ω.diracBracket_antisymm, ω.diracBracket_constraint_left χ F hdet i, neg_zero]

/-- `{F, H}_D(x)` equals `dF(x)(X_H^D x)` along the Dirac vector field of `H`. -/
theorem diracBracket_eq_fderiv (ω : SymplecticForm V) (χ : ι → V → ℝ) (F H : V → ℝ) (x : V) :
    ω.diracBracket χ F H x = fderiv ℝ F x (ω.diracVectorField χ H x) := by
  rw [diracBracket_def, diracVectorField_def, map_sub, map_sum, ← ω.poissonBracket_eq_fderiv]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_sum, map_smul, smul_eq_mul, ← ω.poissonBracket_eq_fderiv, mul_left_comm,
    mul_comm, mul_assoc]

/-- Along an integral curve of `X_H^D`, `d/dt (F ∘ γ)(t) = {F, H}_D(γ t)`. -/
theorem hasDerivAt_comp_of_diracVectorField (ω : SymplecticForm V) (χ : ι → V → ℝ)
    {H F : V → ℝ} {γ : ℝ → V} {t : ℝ}
    (hγ : HasDerivAt γ (ω.diracVectorField χ H (γ t)) t) (hF : DifferentiableAt ℝ F (γ t)) :
    HasDerivAt (F ∘ γ) (ω.diracBracket χ F H (γ t)) t := by
  rw [ω.diracBracket_eq_fderiv χ F H (γ t)]
  exact hF.hasFDerivAt.comp_hasDerivAt t hγ

end DiracAlgebra

section TwoConstraints

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Explicit Dirac bracket formula for two constraints `χ₀, χ₁` with `{χ₀, χ₁}(x) ≠ 0`. -/
theorem diracBracket_two_constraints (ω : SymplecticForm V) (χ₀ χ₁ F G : V → ℝ) (x : V)
    (hχ : ω.poissonBracket χ₀ χ₁ x ≠ 0) :
    ω.diracBracket ![χ₀, χ₁] F G x =
      ω.poissonBracket F G x +
        (ω.poissonBracket F χ₀ x * ω.poissonBracket χ₁ G x -
          ω.poissonBracket F χ₁ x * ω.poissonBracket χ₀ G x) /
          ω.poissonBracket χ₀ χ₁ x := by
  set c := ω.poissonBracket χ₀ χ₁ x
  have h10 : ω.poissonBracket χ₁ χ₀ x = -c := (ω.neg_poissonBracket χ₁ χ₀ x).symm
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -c⁻¹ else if i = 1 ∧ j = 0 then c⁻¹ else 0
  have hCB : (ω.constraintMatrix ![χ₀, χ₁] x) * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, B, h10, c, mul_inv_cancel₀ hχ]
  rw [diracBracket_def, Matrix.inv_eq_right_inv hCB, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [B, c, div_eq_mul_inv]; ring

end TwoConstraints

section MaskawaNakajima

private theorem constraintMatrix_reindex_inv {V ι ι' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (ω : SymplecticForm V) (e : ι' ≃ ι) (χ : ι → V → ℝ) (x : V) :
    (ω.constraintMatrix (χ ∘ e) x)⁻¹ = ((ω.constraintMatrix χ x)⁻¹).reindex e.symm e.symm := by
  have hC : ω.constraintMatrix (χ ∘ e) x = (ω.constraintMatrix χ x).reindex e.symm e.symm := by
    ext i j; simp [Matrix.reindex_apply]
  ext i j; simp [hC, Matrix.inv_def, Matrix.reindex_apply]

private theorem diracBracket_reindex {V ι ι' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (ω : SymplecticForm V) (e : ι' ≃ ι) (χ : ι → V → ℝ) (F G : V → ℝ) (x : V) :
    ω.diracBracket (χ ∘ e) F G x = ω.diracBracket χ F G x := by
  rw [diracBracket_def, diracBracket_def, ω.constraintMatrix_reindex_inv e χ x]
  congr 1; rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e]; simp [Matrix.reindex_apply]

private theorem diracVectorField_reindex {V ι ι' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (ω : SymplecticForm V) (e : ι' ≃ ι) (χ : ι → V → ℝ) (H : V → ℝ) (x : V) :
    ω.diracVectorField (χ ∘ e) H x = ω.diracVectorField χ H x := by
  rw [diracVectorField_def, diracVectorField_def, ω.constraintMatrix_reindex_inv e χ x]
  congr 1; rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e]; simp [Matrix.reindex_apply]

section GeneralW

variable {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem graphPos_differentiableAt {a : V → W} {v : V} (ha : DifferentiableAt ℝ a v)
    (y p u : W) : DifferentiableAt ℝ (fun z : V × (W × W) ↦ ⟪u, z.2.1 - a z.1⟫_ℝ) (v, y, p) :=
  (innerSL ℝ u).differentiableAt.comp (v, y, p)
    ((differentiableAt_fst.comp (v, y, p) differentiableAt_snd).sub
      (ha.comp (v, y, p) differentiableAt_fst))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem graphMom_differentiableAt (v : V) (y p u : W) :
    DifferentiableAt ℝ (fun z : V × (W × W) ↦ ⟪u, z.2.2⟫_ℝ) (v, y, p) :=
  (innerSL ℝ u).differentiableAt.comp (v, y, p)
    (differentiableAt_snd.comp (v, y, p) differentiableAt_snd)

private theorem hamiltonianVectorField_graphPos (ω₁ : SymplecticForm V) (a : V → W)
    {v : V} (ha : DifferentiableAt ℝ a v) (y p u : W) :
    (ω₁.prod (stdSymplecticForm (V := W))).hamiltonianVectorField
        (fun z : V × (W × W) ↦ ⟪u, z.2.1 - a z.1⟫_ℝ) (v, y, p) =
      (ω₁.hamiltonianVectorField (fun x ↦ ⟪u, y - a x⟫_ℝ) v, (0, -u)) := by
  rw [ω₁.hamiltonianVectorField_prod (stdSymplecticForm (V := W))
    (graphPos_differentiableAt ha y p u)]
  congr 1
  refine stdSymplecticForm_hamiltonianVectorField ?_
  have h1 : HasFDerivAt (fun w : W × W ↦ ⟪u, w.1⟫_ℝ - ⟪u, a v⟫_ℝ)
      ((innerSL ℝ u).coprod (innerSL ℝ (0 : W))) (y, p) := by
    refine (((innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ W W)).hasFDerivAt (x := (y, p))
      |>.sub_const ⟪u, a v⟫_ℝ).congr_fderiv ?_
    ext <;> simp
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp [inner_sub_right])

private theorem hamiltonianVectorField_graphMom (ω₁ : SymplecticForm V) (v : V) (y p u : W) :
    (ω₁.prod (stdSymplecticForm (V := W))).hamiltonianVectorField
        (fun z : V × (W × W) ↦ ⟪u, z.2.2⟫_ℝ) (v, y, p) = (0, (u, 0)) := by
  rw [ω₁.hamiltonianVectorField_prod (stdSymplecticForm (V := W))
    (graphMom_differentiableAt v y p u)]
  have hconst : ω₁.hamiltonianVectorField (fun _ ↦ ⟪u, p⟫_ℝ) v = 0 := by simp
  have hslice : (stdSymplecticForm (V := W)).hamiltonianVectorField
      (fun w : W × W ↦ ⟪u, w.2⟫_ℝ) (y, p) = (u, 0) := by
    rw [stdSymplecticForm_hamiltonianVectorField (a := 0) (b := u) ?_, neg_zero]
    refine ((innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ W W)).hasFDerivAt.congr_fderiv ?_
    ext <;> simp
  rw [hconst, hslice]

private theorem constraintMatrix_graphGauge_inv (ω₁ : SymplecticForm V)
    (b : OrthonormalBasis ι ℝ W) (a : V → W) {v : V} (ha : DifferentiableAt ℝ a v) (y p : W) :
    let χ : ι ⊕ ι → V × (W × W) → ℝ :=
      Sum.elim (fun i z ↦ ⟪b i, z.2.1 - a z.1⟫_ℝ) (fun i z ↦ ⟪b i, z.2.2⟫_ℝ)
    let Ω := ω₁.prod (stdSymplecticForm (V := W))
    let A : Matrix ι ι ℝ :=
      Matrix.of fun i j ↦ Ω.poissonBracket (χ (Sum.inl i)) (χ (Sum.inl j)) (v, y, p)
    (Ω.constraintMatrix χ (v, y, p))⁻¹ = Matrix.fromBlocks 0 (-1) 1 A := by
  intro χ Ω A
  have hC : Ω.constraintMatrix χ (v, y, p) = Matrix.fromBlocks A 1 (-1) 0 := by
    ext (i | i) (j | j)
    · rfl
    · simp only [constraintMatrix_apply, Matrix.fromBlocks_apply₁₂, χ, Sum.elim_inl, Sum.elim_inr]
      rw [poissonBracket_def, hamiltonianVectorField_graphPos ω₁ a ha y p (b i),
        hamiltonianVectorField_graphMom ω₁ v y p (b j), prod_apply, stdSymplecticForm_apply]
      simp [orthonormal_iff_ite.mp b.orthonormal i j, Matrix.one_apply]
    · simp only [constraintMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
      rw [← Ω.neg_poissonBracket]; simp only [χ, Sum.elim_inl, Sum.elim_inr]
      rw [poissonBracket_def, hamiltonianVectorField_graphPos ω₁ a ha y p (b j),
        hamiltonianVectorField_graphMom ω₁ v y p (b i), prod_apply, stdSymplecticForm_apply]
      simp [orthonormal_iff_ite.mp b.orthonormal j i, Matrix.one_apply, eq_comm]
    · simp only [constraintMatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, χ,
        Sum.elim_inr]
      rw [poissonBracket_def, hamiltonianVectorField_graphMom ω₁ v y p (b i),
        hamiltonianVectorField_graphMom ω₁ v y p (b j), prod_apply, stdSymplecticForm_apply]; simp
  have hmul : Ω.constraintMatrix χ (v, y, p) * Matrix.fromBlocks 0 (-1) 1 A = 1 := by
    rw [hC, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  exact Matrix.inv_eq_right_inv hmul

private theorem poissonBracket_graphMom_comp_fst (ω₁ : SymplecticForm V)
    (v : V) (y p u : W) {h : V → ℝ} (hh : DifferentiableAt ℝ h v) :
    (ω₁.prod (stdSymplecticForm (V := W))).poissonBracket
        (fun z : V × (W × W) ↦ ⟪u, z.2.2⟫_ℝ) (h ∘ Prod.fst) (v, y, p) = 0 := by
  rw [poissonBracket_def, hamiltonianVectorField_graphMom,
    ω₁.hamiltonianVectorField_prod (stdSymplecticForm (V := W))
      (hh.comp (v, y, p) differentiableAt_fst), prod_apply]
  dsimp only [Function.comp_apply]; simp [stdSymplecticForm_apply]

private theorem poissonBracket_graphPos_comp_fst (ω₁ : SymplecticForm V) (a : V → W)
    {v : V} (ha : DifferentiableAt ℝ a v) (y p u : W)
    {h : V → ℝ} (hh : DifferentiableAt ℝ h v) :
    (ω₁.prod (stdSymplecticForm (V := W))).poissonBracket
        (fun z : V × (W × W) ↦ ⟪u, z.2.1 - a z.1⟫_ℝ) (h ∘ Prod.fst) (v, y, p) =
      -⟪u, fderiv ℝ a v (ω₁.hamiltonianVectorField h v)⟫_ℝ := by
  rw [poissonBracket_eq_fderiv,
    ω₁.hamiltonianVectorField_prod (stdSymplecticForm (V := W))
      (hh.comp (v, y, p) differentiableAt_fst)]
  dsimp only [Function.comp_apply]; simp only [hamiltonianVectorField_const, Pi.zero_apply]
  have hd : HasFDerivAt (fun z : V × (W × W) ↦ ⟪u, z.2.1 - a z.1⟫_ℝ)
      ((innerSL ℝ u).comp
        (((ContinuousLinearMap.fst ℝ W W).comp (ContinuousLinearMap.snd ℝ V (W × W))) -
          (fderiv ℝ a v).comp (ContinuousLinearMap.fst ℝ V (W × W)))) (v, y, p) :=
    (innerSL ℝ u).hasFDerivAt.comp (v, y, p)
      ((hasFDerivAt_fst.comp (v, y, p) hasFDerivAt_snd).sub
        (ha.hasFDerivAt.comp (v, y, p) hasFDerivAt_fst))
  rw [hd.fderiv]; simp

/-- **Maskawa–Nakajima graph-gauge-fixing theorem (Dirac bracket).**
Imposing graph constraints `y - a(v) = 0` and `p = 0` on `V × (W × W)` reduces the Dirac bracket
of differentiable observables depending only on `v` to the `ω₁`-Poisson bracket on `V`. -/
theorem diracBracket_prod_graph_gauge_eq (ω₁ : SymplecticForm V) (b : OrthonormalBasis ι ℝ W)
    (a : V → W) {v : V} (ha : DifferentiableAt ℝ a v) (y p : W)
    {f g : V → ℝ} (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    (ω₁.prod (stdSymplecticForm (V := W))).diracBracket
      (Sum.elim (fun i z ↦ ⟪b i, z.2.1 - a z.1⟫_ℝ) (fun i z ↦ ⟪b i, z.2.2⟫_ℝ))
      (f ∘ Prod.fst) (g ∘ Prod.fst) (v, y, p) =
      ω₁.poissonBracket f g v := by
  let χ : ι ⊕ ι → V × (W × W) → ℝ :=
    Sum.elim (fun i z ↦ ⟪b i, z.2.1 - a z.1⟫_ℝ) (fun i z ↦ ⟪b i, z.2.2⟫_ℝ)
  let Ω := ω₁.prod (stdSymplecticForm (V := W))
  let A : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ Ω.poissonBracket (χ (Sum.inl i)) (χ (Sum.inl j)) (v, y, p)
  rw [diracBracket_def, constraintMatrix_graphGauge_inv ω₁ b a ha y p]
  have hf' : ∀ i, Ω.poissonBracket (f ∘ Prod.fst) (χ (Sum.inr i)) (v, y, p) = 0 := fun i ↦ by
    rw [← Ω.neg_poissonBracket]; simp [χ, Ω, poissonBracket_graphMom_comp_fst ω₁ v y p (b i) hf]
  have hg' : ∀ j, Ω.poissonBracket (χ (Sum.inr j)) (g ∘ Prod.fst) (v, y, p) = 0 :=
    fun j ↦ poissonBracket_graphMom_comp_fst ω₁ v y p (b j) hg
  have hsum : ∑ k₁ : ι ⊕ ι, ∑ k₂ : ι ⊕ ι, Ω.poissonBracket (f ∘ Prod.fst) (χ k₁) (v, y, p) *
      (Matrix.fromBlocks 0 (-1) 1 A) k₁ k₂ * Ω.poissonBracket (χ k₂) (g ∘ Prod.fst) (v, y, p) =
      0 := by simp [Fintype.sum_sum_type, hf', hg']
  rw [hsum, sub_zero]
  exact ω₁.poissonBracket_prod_fst (stdSymplecticForm (V := W)) hf hg

/-- **Maskawa–Nakajima graph-gauge-fixing theorem (Dirac vector field).**
Under graph constraints `y = a(v)` and `p = 0`, the Dirac vector field of `H ∘ Prod.fst` at
`(v, y, p)` is `(X_H(v), (da_v(X_H(v)), 0))`. -/
theorem diracVectorField_prod_graph_gauge_eq (ω₁ : SymplecticForm V)
    (b : OrthonormalBasis ι ℝ W) (a : V → W) {v : V} (ha : DifferentiableAt ℝ a v) (y p : W)
    {H : V → ℝ} (hH : DifferentiableAt ℝ H v) :
    (ω₁.prod (stdSymplecticForm (V := W))).diracVectorField
      (Sum.elim (fun i z ↦ ⟪b i, z.2.1 - a z.1⟫_ℝ) (fun i z ↦ ⟪b i, z.2.2⟫_ℝ))
      (H ∘ Prod.fst) (v, y, p) =
      (ω₁.hamiltonianVectorField H v, (fderiv ℝ a v (ω₁.hamiltonianVectorField H v), 0)) := by
  let χ : ι ⊕ ι → V × (W × W) → ℝ :=
    Sum.elim (fun i z ↦ ⟪b i, z.2.1 - a z.1⟫_ℝ) (fun i z ↦ ⟪b i, z.2.2⟫_ℝ)
  let Ω := ω₁.prod (stdSymplecticForm (V := W))
  let A : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ Ω.poissonBracket (χ (Sum.inl i)) (χ (Sum.inl j)) (v, y, p)
  rw [diracVectorField_def, constraintMatrix_graphGauge_inv ω₁ b a ha y p]
  have hXH : Ω.hamiltonianVectorField (H ∘ Prod.fst) (v, y, p) =
      (ω₁.hamiltonianVectorField H v, 0) := by
    rw [ω₁.hamiltonianVectorField_prod _ (hH.comp (v, y, p) differentiableAt_fst)]
    dsimp only [Function.comp_apply]; simp
  have hmom : ∀ j, Ω.poissonBracket (χ (Sum.inr j)) (H ∘ Prod.fst) (v, y, p) = 0 :=
    fun j ↦ poissonBracket_graphMom_comp_fst ω₁ v y p (b j) hH
  have hpos : ∀ j, Ω.poissonBracket (χ (Sum.inl j)) (H ∘ Prod.fst) (v, y, p) =
      -⟪b j, fderiv ℝ a v (ω₁.hamiltonianVectorField H v)⟫_ℝ :=
    fun j ↦ poissonBracket_graphPos_comp_fst ω₁ a ha y p (b j) hH
  have hXmom : ∀ i, Ω.hamiltonianVectorField (χ (Sum.inr i)) (v, y, p) = (0, (b i, 0)) :=
    fun i ↦ hamiltonianVectorField_graphMom ω₁ v y p (b i)
  have hsum : ∑ k₁ : ι ⊕ ι, ∑ k₂ : ι ⊕ ι, ((Matrix.fromBlocks 0 (-1) 1 A) k₁ k₂ *
      Ω.poissonBracket (χ k₂) (H ∘ Prod.fst) (v, y, p)) •
      Ω.hamiltonianVectorField (χ k₁) (v, y, p) =
      ((0 : V), (-fderiv ℝ a v (ω₁.hamiltonianVectorField H v), (0 : W))) := by
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, Matrix.one_apply, hmom, hpos, hXmom, mul_zero, zero_mul, zero_smul,
      add_zero, Finset.sum_const_zero, ite_mul, one_mul]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_neg_distrib, b.sum_repr']
  rw [hXH, hsum]; ext <;> simp

end GeneralW

private theorem graph_real_constraints_eq {V : Type*} (a : V → ℝ) :
    (![fun z : V × (ℝ × ℝ) ↦ z.2.1 - a z.1, fun z : V × (ℝ × ℝ) ↦ z.2.2] ∘
        finSumFinEquiv) =
      Sum.elim (fun i : Fin 1 ↦ fun z : V × (ℝ × ℝ) ↦
          ⟪OrthonormalBasis.singleton (Fin 1) ℝ i, z.2.1 - a z.1⟫_ℝ)
        (fun i : Fin 1 ↦ fun z : V × (ℝ × ℝ) ↦
          ⟪OrthonormalBasis.singleton (Fin 1) ℝ i, z.2.2⟫_ℝ) := by
  funext x; rcases x with i | i <;> fin_cases i <;> simp [OrthonormalBasis.singleton_apply] <;> rfl

section RealW

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Scalar `W = ℝ` specialization of the Maskawa–Nakajima Dirac bracket reduction. -/
theorem diracBracket_prod_real_graph_gauge_eq (ω₁ : SymplecticForm V) (a : V → ℝ)
    {v : V} (ha : DifferentiableAt ℝ a v) (y p : ℝ)
    {f g : V → ℝ} (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    (ω₁.prod (stdSymplecticForm (V := ℝ))).diracBracket
      ![fun z ↦ z.2.1 - a z.1, fun z ↦ z.2.2]
      (f ∘ Prod.fst) (g ∘ Prod.fst) (v, y, p) =
      ω₁.poissonBracket f g v := by
  rw [← (ω₁.prod (stdSymplecticForm (V := ℝ))).diracBracket_reindex
    (finSumFinEquiv (m := 1) (n := 1))
    ![fun z : V × (ℝ × ℝ) ↦ z.2.1 - a z.1, fun z : V × (ℝ × ℝ) ↦ z.2.2],
    graph_real_constraints_eq a]
  exact diracBracket_prod_graph_gauge_eq ω₁ (OrthonormalBasis.singleton (Fin 1) ℝ) a ha y p hf hg

/-- Scalar `W = ℝ` specialization of the Maskawa–Nakajima Dirac vector field formula. -/
theorem diracVectorField_prod_real_graph_gauge_eq (ω₁ : SymplecticForm V) (a : V → ℝ)
    {v : V} (ha : DifferentiableAt ℝ a v) (y p : ℝ)
    {H : V → ℝ} (hH : DifferentiableAt ℝ H v) :
    (ω₁.prod (stdSymplecticForm (V := ℝ))).diracVectorField
      ![fun z ↦ z.2.1 - a z.1, fun z ↦ z.2.2]
      (H ∘ Prod.fst) (v, y, p) =
      (ω₁.hamiltonianVectorField H v, (fderiv ℝ a v (ω₁.hamiltonianVectorField H v), 0)) := by
  rw [← (ω₁.prod (stdSymplecticForm (V := ℝ))).diracVectorField_reindex
    (finSumFinEquiv (m := 1) (n := 1))
    ![fun z : V × (ℝ × ℝ) ↦ z.2.1 - a z.1, fun z : V × (ℝ × ℝ) ↦ z.2.2],
    graph_real_constraints_eq a]
  exact diracVectorField_prod_graph_gauge_eq ω₁ (OrthonormalBasis.singleton (Fin 1) ℝ) a ha y p hH

end RealW

end MaskawaNakajima

end TauCeti.SymplecticForm

namespace SymplecticGeometry

open TauCeti

private lemma std_hamiltonianVectorField_snd (w : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField Prod.snd w = (1, 0) := by
  rw [stdSymplecticForm_hamiltonianVectorField (a := 0) (b := 1) ?_, neg_zero]
  refine hasFDerivAt_snd.congr_fderiv ?_; ext <;> simp

/-- Concrete non-degenerate quadratic graph-gauge witness on `(ℝ × ℝ) × (ℝ × ℝ)`: with
`χ₀(x, p_x, y, p_y) = y - x^2` and `χ₁(x, p_x, y, p_y) = p_y`, the constraint matrix has
determinant `1` (hence is invertible), annihilates the constraints, gives `{x, p_x}_D = 1` and
`X_{p_x}^D = ((1, 0), (2 x, 0))`, and reduces `(x, p_x)` observables to `ℝ × ℝ`. -/
theorem diracBracket_quad_witness (q p y py : ℝ) :
    let Ω := (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))
    let χ : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := ![fun z ↦ z.2.1 - z.1.1 ^ 2, fun z ↦ z.2.2]
    let z : (ℝ × ℝ) × (ℝ × ℝ) := ((q, p), (y, py))
    (Ω.constraintMatrix χ z).det = 1 ∧
      IsUnit (Ω.constraintMatrix χ z).det ∧
      (∀ (i : Fin 2) (f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ), Ω.diracBracket χ (χ i) f z = 0) ∧
      Ω.diracBracket χ (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) z = 1 ∧
      Ω.diracVectorField χ (Prod.snd ∘ Prod.fst) z = ((1, 0), (2 * q, 0)) ∧
      (∀ (f g : ℝ × ℝ → ℝ), DifferentiableAt ℝ f (q, p) → DifferentiableAt ℝ g (q, p) →
        Ω.diracBracket χ (f ∘ Prod.fst) (g ∘ Prod.fst) z =
          (stdSymplecticForm (V := ℝ)).poissonBracket f g (q, p)) := by
  intro Ω χ z
  let a : ℝ × ℝ → ℝ := fun qp ↦ qp.1 ^ 2
  have ha : DifferentiableAt ℝ a (q, p) := differentiableAt_fst.pow 2
  have hp01 : Ω.poissonBracket (χ 0) (χ 1) z = 1 := by
    have h0 : DifferentiableAt ℝ (χ 0) z :=
      (differentiableAt_fst.comp z differentiableAt_snd).sub
        ((differentiableAt_fst.comp z differentiableAt_fst).pow 2)
    have h1 : DifferentiableAt ℝ (χ 1) z :=
      (differentiableAt_snd.comp z differentiableAt_snd :
        DifferentiableAt ℝ (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.2.2) z)
    rw [SymplecticForm.poissonBracket_prod _ _ h0 h1]
    have hslice0 : (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun w : ℝ × ℝ ↦ w.1 - q ^ 2) (y, py) = (0, -1) := by
      refine stdSymplecticForm_hamiltonianVectorField ?_
      refine (hasFDerivAt_fst.sub_const (q ^ 2)).congr_fderiv ?_; ext <;> simp
    have hconst1 : (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun _ : ℝ × ℝ ↦ py) (q, p) = 0 := by simp
    simp [SymplecticForm.poissonBracket_def, χ, hconst1, hslice0, std_hamiltonianVectorField_snd]
  have hdet : (Ω.constraintMatrix χ z).det = 1 := by
    rw [Matrix.det_fin_two]; simp [hp01, ← Ω.neg_poissonBracket]
  have hunit : IsUnit (Ω.constraintMatrix χ z).det := by rw [hdet]; exact isUnit_one
  have hred : ∀ (f g : ℝ × ℝ → ℝ), DifferentiableAt ℝ f (q, p) → DifferentiableAt ℝ g (q, p) →
      Ω.diracBracket χ (f ∘ Prod.fst) (g ∘ Prod.fst) z =
        (stdSymplecticForm (V := ℝ)).poissonBracket f g (q, p) :=
    fun f g hf hg ↦ SymplecticForm.diracBracket_prod_real_graph_gauge_eq _ a ha y py hf hg
  have hxp : Ω.diracBracket χ (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) z = 1 := by
    rw [hred Prod.fst Prod.snd differentiableAt_fst differentiableAt_snd]
    have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ)
        ((innerSL ℝ (1 : ℝ)).coprod (innerSL ℝ (0 : ℝ))) (q, p) := by
      refine hasFDerivAt_fst.congr_fderiv ?_; ext <;> simp
    have hg : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ)
        ((innerSL ℝ (0 : ℝ)).coprod (innerSL ℝ (1 : ℝ))) (q, p) := by
      refine hasFDerivAt_snd.congr_fderiv ?_; ext <;> simp
    simp [stdSymplecticForm_poissonBracket hf hg]
  have hvec : Ω.diracVectorField χ (Prod.snd ∘ Prod.fst) z = ((1, 0), (2 * q, 0)) := by
    rw [SymplecticForm.diracVectorField_prod_real_graph_gauge_eq
      _ a ha y py differentiableAt_snd, std_hamiltonianVectorField_snd]
    have hd : HasFDerivAt a ((2 * q) • ContinuousLinearMap.fst ℝ ℝ ℝ) (q, p) := by
      simpa [a] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (q, p))).pow 2
    rw [hd.fderiv]; simp
  exact ⟨hdet, hunit, fun i f ↦ Ω.diracBracket_constraint_left χ f hunit i, hxp, hvec, hred⟩

/-- Concrete degenerate first-class witness on `(ℝ × ℝ) × (ℝ × ℝ)`: for `χ₀ = p_x` and
`χ₁ = p_y`, both Hamiltonian vector fields are nonzero, yet `constraintMatrix = 0` and fails to
be invertible. -/
theorem diracBracket_firstClass_nonunit_witness (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    let Ω := (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))
    let χ : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := ![fun w ↦ w.1.2, fun w ↦ w.2.2]
    Ω.hamiltonianVectorField (χ 0) z ≠ 0 ∧
      Ω.hamiltonianVectorField (χ 1) z ≠ 0 ∧
      Ω.constraintMatrix χ z = 0 ∧
      ¬ IsUnit (Ω.constraintMatrix χ z).det := by
  intro Ω χ
  have hχ0 : χ 0 = Prod.snd ∘ Prod.fst := rfl
  have hχ1 : χ 1 = Prod.snd ∘ Prod.snd := rfl
  have hX0 : Ω.hamiltonianVectorField (χ 0) z = ((1, 0), (0, 0)) := by
    rw [hχ0, SymplecticForm.hamiltonianVectorField_prod _ _
      (differentiableAt_snd.comp z differentiableAt_fst)]
    dsimp only [Function.comp_apply]
    rw [std_hamiltonianVectorField_snd,
      congrFun ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField_const z.1.2) z.2]; rfl
  have hX1 : Ω.hamiltonianVectorField (χ 1) z = ((0, 0), (1, 0)) := by
    rw [hχ1, SymplecticForm.hamiltonianVectorField_prod _ _
      (differentiableAt_snd.comp z differentiableAt_snd)]
    dsimp only [Function.comp_apply]
    rw [std_hamiltonianVectorField_snd,
      congrFun ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField_const z.2.2) z.1]; rfl
  have hp01 : Ω.poissonBracket (χ 0) (χ 1) z = 0 := by
    rw [hχ0, hχ1]
    exact SymplecticForm.poissonBracket_prod_fst_snd _ _ differentiableAt_snd differentiableAt_snd
  have hC : Ω.constraintMatrix χ z = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hp01, ← Ω.neg_poissonBracket]
  exact ⟨by simp [hX0], by simp [hX1], hC, by simp [hC]⟩

end SymplecticGeometry
