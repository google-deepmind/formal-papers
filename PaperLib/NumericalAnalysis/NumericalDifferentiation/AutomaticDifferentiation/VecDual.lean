/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Vector Dual Numbers, Forward-Mode AD, and Forward-over-Reverse Second-Order Adjoints

This module develops the algebraic and analytic theory of vector forward-mode automatic
differentiation and forward-over-reverse second-order adjoints in
`namespace PaperLib.NumericalDifferentiation`, proved under standard Lean axioms:

1. **Vector dual rings (`VecDual`)**: `VecDual R ρ := TrivSqZeroExt R (ρ → R)`, primal and
   tangent projections (`vecDualSeed`, `vecDualExtract`), coordinate projection algebra
   homomorphisms `vecDualCoordHom : VecDual R ρ →ₐ[R] DualNumber R`, and exact matrix-vector
   propagation across `L.map TrivSqZeroExt.inl` (`mulVec_map_inl_vecDualSeed_extract`).
2. **Exact polynomial vector dual evaluation**: evaluating `p : ι → MvPolynomial σ R` at
   `vecDualSeed v D` yields primal values `MvPolynomial.eval v (p i)` and extracted tangents
   `TauCeti.jacobiMatrixAt p v * D` (`aeval_vecDualSeed_extract`).
3. **Smooth vector forward-mode AD and chain rule**: coordinate Jacobian matrix `coordJacobian`,
   vector forward-mode operator `forwardAD`, primal and tangent extraction
   (`vecDualExtract_forwardAD`), and exact composition (`forwardAD_comp`).
4. **Reverse-mode adjoint and forward-over-reverse second-order derivatives**:
   `reverseAdjoint`, `forwardOverReverseAD`, and the exact second-order formula
   `forwardOverReverseAD_apply` recovering weighted Hessian-vector products
   `∑ i, y i * fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) x (Pi.single j 1) dx` and Hessian-matrix
   products (`forwardOverReverseAD_matrix`).
5. **Concrete `Fin 2` witnesses**: explicit quadratic maps on `Fin 2 → ℝ` realizing
   both forward-mode Jacobian-matrix multiplication (`forwardAD_quadWitness_extract`) and
   forward-over-reverse Hessian-vector contraction (`forwardOverReverseAD_quadWitness_matrix`).

## Main declarations

- **Vector dual algebra**: `PaperLib.NumericalDifferentiation.VecDual`,
  `PaperLib.NumericalDifferentiation.vecDualSeed`,
  `PaperLib.NumericalDifferentiation.vecDualSeed_def`,
  `PaperLib.NumericalDifferentiation.vecDualSeed_apply`,
  `PaperLib.NumericalDifferentiation.vecDualExtract`,
  `PaperLib.NumericalDifferentiation.vecDualExtract_def`,
  `PaperLib.NumericalDifferentiation.vecDualExtract_apply`,
  `PaperLib.NumericalDifferentiation.vecDualExtract_vecDualSeed`,
  `PaperLib.NumericalDifferentiation.vecDualCoordHom`,
  `PaperLib.NumericalDifferentiation.vecDualCoordHom_apply`,
  `PaperLib.NumericalDifferentiation.vecDualCoordHom_vecDualSeed`,
  `PaperLib.NumericalDifferentiation.fst_mulVec_map_inl`,
  `PaperLib.NumericalDifferentiation.vecDualExtract_mulVec_map_inl`,
  `PaperLib.NumericalDifferentiation.mulVec_map_inl_vecDualSeed_extract`,
  `PaperLib.NumericalDifferentiation.map_inl_mul_vecDual`,
  `PaperLib.NumericalDifferentiation.fst_aeval_vecDualSeed`,
  `PaperLib.NumericalDifferentiation.aeval_vecDualSeed_snd`,
  `PaperLib.NumericalDifferentiation.aeval_vecDualSeed_extract`.
- **Smooth forward-mode AD & chain rule**:
  `PaperLib.NumericalDifferentiation.coordJacobian`,
  `PaperLib.NumericalDifferentiation.coordJacobian_def`,
  `PaperLib.NumericalDifferentiation.coordJacobian_apply`,
  `PaperLib.NumericalDifferentiation.coordJacobian_comp`,
  `PaperLib.NumericalDifferentiation.forwardAD`,
  `PaperLib.NumericalDifferentiation.forwardAD_def`,
  `PaperLib.NumericalDifferentiation.forwardAD_apply`,
  `PaperLib.NumericalDifferentiation.fst_forwardAD`,
  `PaperLib.NumericalDifferentiation.vecDualExtract_forwardAD`,
  `PaperLib.NumericalDifferentiation.forwardAD_comp`.
- **Forward-over-reverse second-order AD**:
  `PaperLib.NumericalDifferentiation.reverseAdjoint`,
  `PaperLib.NumericalDifferentiation.reverseAdjoint_def`,
  `PaperLib.NumericalDifferentiation.reverseAdjoint_apply`,
  `PaperLib.NumericalDifferentiation.reverseAdjoint_eq_transpose_mulVec`,
  `PaperLib.NumericalDifferentiation.forwardOverReverseAD`,
  `PaperLib.NumericalDifferentiation.forwardOverReverseAD_def`,
  `PaperLib.NumericalDifferentiation.differentiableAt_reverseAdjoint`,
  `PaperLib.NumericalDifferentiation.forwardOverReverseAD_apply`,
  `PaperLib.NumericalDifferentiation.forwardOverReverseAD_zero_right`,
  `PaperLib.NumericalDifferentiation.forwardOverReverseAD_matrix`.
- **Concrete `Fin 2` witnesses**:
  `PaperLib.NumericalDifferentiation.quadWitnessMap`,
  `PaperLib.NumericalDifferentiation.quadWitnessMap_coordJacobian`,
  `PaperLib.NumericalDifferentiation.forwardAD_quadWitness_extract`,
  `PaperLib.NumericalDifferentiation.forwardOverReverseAD_quadWitness_matrix`.

## References

- A. Griewank and A. Walther, *Evaluating Derivatives: Principles and Techniques of Algorithmic
  Differentiation*, 2nd ed., SIAM, Philadelphia, PA, 2008, doi:10.1137/1.9780898717761,
  ISBN 978-0-89871-659-7.
* François Pacaud, Michel Schanen, Sungho Shin, Daniel Adrian Maldonado, Mihai Anitescu,
  *Parallel Interior-Point Solver for Block-Structured Nonlinear Programs on SIMD/GPU
  Architectures*, arXiv:2301.04869 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumericalDifferentiation

open MvPolynomial
open scoped Matrix Topology

/-! ### 1. Vector dual ring, seeding, linear propagation, and polynomial evaluation -/

section VectorDualAlgebra

/-- The vector dual ring `𝔻_ρ(R) := TrivSqZeroExt R (ρ → R)` storing a primal scalar in `R`
together with `ρ`-indexed tangent perturbations in `ρ → R`. -/
abbrev VecDual (R ρ : Type*) : Type _ :=
  TrivSqZeroExt R (ρ → R)

/-- Seed a primal vector `x : n → R` and tangent matrix `D : Matrix n ρ R` into a vector of
vector dual numbers `j ↦ inl (x j) + inr (D j)`. -/
@[expose] def vecDualSeed {R n ρ : Type*} [Add R] [Zero R] (x : n → R) (D : Matrix n ρ R) :
    n → VecDual R ρ :=
  fun j ↦ TrivSqZeroExt.inl (M := ρ → R) (x j) + TrivSqZeroExt.inr (R := R) (D j)

theorem vecDualSeed_def {R n ρ : Type*} [Add R] [Zero R] (x : n → R) (D : Matrix n ρ R) :
    vecDualSeed x D =
      fun j ↦ TrivSqZeroExt.inl (M := ρ → R) (x j) + TrivSqZeroExt.inr (R := R) (D j) :=
  rfl

@[simp, grind =] theorem vecDualSeed_apply {R n ρ : Type*} [Add R] [Zero R] (x : n → R)
    (D : Matrix n ρ R) (j : n) :
    vecDualSeed x D j =
      TrivSqZeroExt.inl (M := ρ → R) (x j) + TrivSqZeroExt.inr (R := R) (D j) :=
  rfl

@[grind =] theorem fst_vecDualSeed {R n ρ : Type*} [AddZeroClass R] (x : n → R)
    (D : Matrix n ρ R) (j : n) :
    (vecDualSeed x D j).fst = x j := by
  simp [vecDualSeed]

@[grind =] theorem snd_vecDualSeed {R n ρ : Type*} [AddZeroClass R] (x : n → R)
    (D : Matrix n ρ R) (j : n) (k : ρ) :
    (vecDualSeed x D j).snd k = D j k := by
  simp [vecDualSeed]

/-- Extract the `m × ρ` tangent matrix from a vector of vector dual numbers `y : m → VecDual R ρ`,
with `(i, k)` entry `(y i).snd k`. -/
@[expose] def vecDualExtract {R m ρ : Type*} (y : m → VecDual R ρ) : Matrix m ρ R :=
  Matrix.of fun i k ↦ (y i).snd k

theorem vecDualExtract_def {R m ρ : Type*} (y : m → VecDual R ρ) :
    vecDualExtract y = Matrix.of fun i k ↦ (y i).snd k :=
  rfl

@[simp, grind =] theorem vecDualExtract_apply {R m ρ : Type*} (y : m → VecDual R ρ)
    (i : m) (k : ρ) :
    vecDualExtract y i k = (y i).snd k :=
  rfl

@[simp, grind =] theorem vecDualExtract_vecDualSeed {R n ρ : Type*} [AddZeroClass R]
    (x : n → R) (D : Matrix n ρ R) :
    vecDualExtract (vecDualSeed x D) = D := by
  ext i k
  simp [vecDualSeed_apply]

/-- Coordinate evaluation `VecDual R ρ →ₐ[R] DualNumber R` projecting onto the `k`-th tangent
direction `(a, w) ↦ (a, w k)`. -/
@[expose] def vecDualCoordHom {R ρ : Type*} [CommSemiring R] (k : ρ) :
    VecDual R ρ →ₐ[R] DualNumber R :=
  TrivSqZeroExt.liftEquivOfComm
    ⟨TrivSqZeroExt.inrHom R R ∘ₗ (LinearMap.proj k : (ρ → R) →ₗ[R] R),
      fun _ _ ↦ TrivSqZeroExt.inr_mul_inr _ _ _⟩

@[simp, grind =] theorem vecDualCoordHom_apply {R ρ : Type*} [CommSemiring R] (k : ρ)
    (z : VecDual R ρ) :
    vecDualCoordHom k z =
      TrivSqZeroExt.inl (M := R) z.fst + TrivSqZeroExt.inr (R := R) (z.snd k) := by
  simp [vecDualCoordHom, TrivSqZeroExt.lift_def, TrivSqZeroExt.algebraMap_eq_inl]

@[grind =] theorem fst_vecDualCoordHom {R ρ : Type*} [CommSemiring R] (k : ρ)
    (z : VecDual R ρ) :
    (vecDualCoordHom k z).fst = z.fst := by
  simp

@[grind =] theorem snd_vecDualCoordHom {R ρ : Type*} [CommSemiring R] (k : ρ)
    (z : VecDual R ρ) :
    (vecDualCoordHom k z).snd = z.snd k := by
  simp

@[grind =] theorem vecDualCoordHom_vecDualSeed {R n ρ : Type*} [CommSemiring R] (k : ρ)
    (x : n → R) (D : Matrix n ρ R) (j : n) :
    vecDualCoordHom k (vecDualSeed x D j) =
      TrivSqZeroExt.inl (M := R) (x j) + TrivSqZeroExt.inr (R := R) (D j k) := by
  simp

/-- Primal projection commutes with matrix multiplication by `L.map TrivSqZeroExt.inl`. -/
@[simp, grind =] theorem fst_mulVec_map_inl {R m n ρ : Type*} [CommSemiring R] [Fintype n]
    (L : Matrix m n R) (v : n → VecDual R ρ) (i : m) :
    ((L.map (TrivSqZeroExt.inl : R → VecDual R ρ) *ᵥ v) i).fst =
      (L *ᵥ fun j ↦ (v j).fst) i := by
  simp [Matrix.mulVec, dotProduct, TrivSqZeroExt.fst_sum]

/-- Tangent extraction commutes with matrix multiplication by `L.map TrivSqZeroExt.inl`. -/
@[simp, grind =] theorem vecDualExtract_mulVec_map_inl {R m n ρ : Type*} [CommSemiring R]
    [Fintype n] (L : Matrix m n R) (v : n → VecDual R ρ) :
    vecDualExtract (L.map (TrivSqZeroExt.inl : R → VecDual R ρ) *ᵥ v) =
      L * vecDualExtract v := by
  ext i k
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, TrivSqZeroExt.snd_sum, Pi.smul_apply,
    smul_eq_mul, TrivSqZeroExt.inl_mul_eq_smul]

/-- Propagating `vecDualSeed x D` through a constant primal matrix `L` extracts `L * D`. -/
theorem mulVec_map_inl_vecDualSeed_extract {R m n ρ : Type*} [CommSemiring R] [Fintype n]
    (L : Matrix m n R) (x : n → R) (D : Matrix n ρ R) :
    vecDualExtract (L.map (TrivSqZeroExt.inl : R → VecDual R ρ) *ᵥ vecDualSeed x D) =
      L * D := by
  simp

/-- Batched SpMM propagation for a matrix of vector dual numbers `V : Matrix n β (VecDual R ρ)`:
both primal entries and `k`-th tangent columns commute with left multiplication by
`L.map TrivSqZeroExt.inl`. -/
theorem map_inl_mul_vecDual {R m n β ρ : Type*} [CommSemiring R] [Fintype n]
    (L : Matrix m n R) (V : Matrix n β (VecDual R ρ)) (i : m) (b : β) :
    ((L.map (TrivSqZeroExt.inl : R → VecDual R ρ) * V) i b).fst =
      (L * V.map TrivSqZeroExt.fst) i b ∧
    ∀ k : ρ, ((L.map (TrivSqZeroExt.inl : R → VecDual R ρ) * V) i b).snd k =
      (L * Matrix.of (fun j b' ↦ (V j b').snd k)) i b := by
  constructor
  · simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum]
  · intro k
    simp [Matrix.mul_apply, TrivSqZeroExt.snd_sum, TrivSqZeroExt.inl_mul_eq_smul]

/-- Primal evaluation of a polynomial family at `vecDualSeed v D` returns
`MvPolynomial.eval v p`. -/
@[simp, grind =] theorem fst_aeval_vecDualSeed {R σ ρ : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) (v : σ → R) (D : Matrix σ ρ R) :
    (aeval (vecDualSeed v D) p).fst = eval v p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, vecDualSeed_apply]

/-- Tangent coordinate `k` of `aeval (vecDualSeed v D) (p i)` equals the `k`-th tangent action
of `TauCeti.jacobiMatrixAt p v` on column `k` of `D`. -/
theorem aeval_vecDualSeed_snd {R σ ι ρ : Type*} [CommSemiring R] [Fintype σ]
    (p : ι → MvPolynomial σ R) (v : σ → R) (D : Matrix σ ρ R) (i : ι) (k : ρ) :
    (aeval (vecDualSeed v D) (p i)).snd k =
      (TauCeti.jacobiMatrixAt p v *ᵥ (fun j ↦ D j k)) i := by
  have hcomp :
      (vecDualCoordHom (R := R) k).comp (aeval (vecDualSeed v D)) =
        aeval (fun j ↦
          TrivSqZeroExt.inl (M := R) (v j) + TrivSqZeroExt.inr (R := R) (D j k)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  have hk := AlgHom.congr_fun hcomp (p i)
  have hsnd := congrArg TrivSqZeroExt.snd hk
  rw [AlgHom.comp_apply, snd_vecDualCoordHom,
    ← TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval] at hsnd
  exact hsnd

/-- **Polynomial vector forward-mode identity**: evaluating `p : ι → MvPolynomial σ R` at
`vecDualSeed v D` yields `TauCeti.jacobiMatrixAt p v * D` upon tangent extraction. -/
theorem aeval_vecDualSeed_extract {R σ ι ρ : Type*} [CommSemiring R] [Fintype σ]
    (p : ι → MvPolynomial σ R) (v : σ → R) (D : Matrix σ ρ R) :
    vecDualExtract (fun i ↦ aeval (vecDualSeed v D) (p i)) =
      TauCeti.jacobiMatrixAt p v * D := by
  ext i k
  rw [vecDualExtract_apply, aeval_vecDualSeed_snd, Matrix.mul_apply, Matrix.mulVec, dotProduct]

end VectorDualAlgebra

/-! ### 2. Smooth vector forward-mode AD and Fréchet chain rule -/

section SmoothForwardAD

/-- Coordinate Jacobian matrix `J_f(x) : Matrix ι σ ℝ` of `f : (σ → ℝ) → (ι → ℝ)` at `x`,
with `(i, j)` entry `(fderiv ℝ f x (Pi.single j 1)) i`. -/
@[expose] noncomputable def coordJacobian {σ ι : Type*} [DecidableEq σ]
    (f : (σ → ℝ) → (ι → ℝ)) (x : σ → ℝ) : Matrix ι σ ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f x (Pi.single j 1) i

theorem coordJacobian_def {σ ι : Type*} [DecidableEq σ]
    (f : (σ → ℝ) → (ι → ℝ)) (x : σ → ℝ) :
    coordJacobian f x = Matrix.of fun i j ↦ fderiv ℝ f x (Pi.single j 1) i :=
  rfl

@[simp, grind =] theorem coordJacobian_apply {σ ι : Type*} [DecidableEq σ]
    (f : (σ → ℝ) → (ι → ℝ)) (x : σ → ℝ) (i : ι) (j : σ) :
    coordJacobian f x i j = fderiv ℝ f x (Pi.single j 1) i :=
  rfl

/-- Applying `fderiv ℝ f x` to a tangent vector `v : σ → ℝ` agrees with matrix-vector
multiplication by `coordJacobian f x`. -/
theorem coordJacobian_mulVec {σ ι : Type*} [Fintype σ] [DecidableEq σ]
    {f : (σ → ℝ) → (ι → ℝ)} (x v : σ → ℝ) :
    coordJacobian f x *ᵥ v = fderiv ℝ f x v := by
  have hv : v = ∑ j : σ, v j • Pi.single j (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  calc
    (coordJacobian f x *ᵥ v) i
        = ∑ j : σ, (fderiv ℝ f x (Pi.single j 1) i) * v j := rfl
    _ = ∑ j : σ, v j * fderiv ℝ f x (Pi.single j 1) i := by
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = (∑ j : σ, v j • fderiv ℝ f x (Pi.single j 1)) i := by
      simp [Finset.sum_apply, smul_eq_mul]
    _ = fderiv ℝ f x (∑ j : σ, v j • Pi.single j (1 : ℝ)) i := by
      simp [map_sum, map_smul]
    _ = fderiv ℝ f x v i := by rw [← hv]

/-- Coordinate Jacobian of a composition `g ∘ f` equals the matrix product
`coordJacobian g (f x) * coordJacobian f x`. -/
theorem coordJacobian_comp {σ ι κ : Type*} [Finite σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] [Finite κ] {f : (σ → ℝ) → (ι → ℝ)} {g : (ι → ℝ) → (κ → ℝ)}
    {x : σ → ℝ} (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    coordJacobian (g ∘ f) x = coordJacobian g (f x) * coordJacobian f x := by
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite κ
  ext k j
  rw [coordJacobian_apply, fderiv_comp x hg hf, ContinuousLinearMap.comp_apply,
    ← coordJacobian_mulVec (f := g) (f x) (fderiv ℝ f x (Pi.single j 1)),
    Matrix.mul_apply]
  rfl

/-- Vector forward-mode automatic differentiation operator evaluating `f` and its directional
derivatives along the columns of `D : Matrix σ ρ ℝ`, returning `ι → VecDual ℝ ρ`. -/
@[expose] noncomputable def forwardAD {σ ι ρ : Type*}
    (f : (σ → ℝ) → (ι → ℝ)) (x : σ → ℝ) (D : Matrix σ ρ ℝ) : ι → VecDual ℝ ρ :=
  fun i ↦
    TrivSqZeroExt.inl (M := ρ → ℝ) (f x i) +
      TrivSqZeroExt.inr (R := ℝ) fun k ↦ fderiv ℝ f x (fun j ↦ D j k) i

theorem forwardAD_def {σ ι ρ : Type*}
    (f : (σ → ℝ) → (ι → ℝ)) (x : σ → ℝ) (D : Matrix σ ρ ℝ) :
    forwardAD f x D = fun i ↦
      TrivSqZeroExt.inl (M := ρ → ℝ) (f x i) +
        TrivSqZeroExt.inr (R := ℝ) fun k ↦ fderiv ℝ f x (fun j ↦ D j k) i :=
  rfl

@[simp, grind =] theorem forwardAD_apply {σ ι ρ : Type*}
    (f : (σ → ℝ) → (ι → ℝ)) (x : σ → ℝ) (D : Matrix σ ρ ℝ) (i : ι) :
    forwardAD f x D i =
      TrivSqZeroExt.inl (M := ρ → ℝ) (f x i) +
        TrivSqZeroExt.inr (R := ℝ) fun k ↦ fderiv ℝ f x (fun j ↦ D j k) i :=
  rfl

/-- Primal part of `forwardAD f x D` equals `f x`. -/
@[grind =] theorem fst_forwardAD {σ ι ρ : Type*}
    (f : (σ → ℝ) → (ι → ℝ)) (x : σ → ℝ) (D : Matrix σ ρ ℝ) (i : ι) :
    (forwardAD f x D i).fst = f x i := by
  simp [forwardAD]

/-- Tangent extraction of `forwardAD f x D` equals `coordJacobian f x * D`. -/
theorem vecDualExtract_forwardAD {σ ι ρ : Type*} [Fintype σ] [DecidableEq σ]
    (f : (σ → ℝ) → (ι → ℝ)) (x : σ → ℝ) (D : Matrix σ ρ ℝ) :
    vecDualExtract (forwardAD f x D) = coordJacobian f x * D := by
  ext i k
  rw [vecDualExtract_apply, forwardAD_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    zero_add, TrivSqZeroExt.snd_inr, ← coordJacobian_mulVec (f := f) x (fun j ↦ D j k)]
  rfl

/-- **Smooth vector forward-mode chain rule**: propagating `(x, D)` through `g ∘ f` equals
propagating `(f x, vecDualExtract (forwardAD f x D))` through `g`. -/
theorem forwardAD_comp {σ ι κ ρ : Type*} [Finite σ] [Finite ι]
    {f : (σ → ℝ) → (ι → ℝ)} {g : (ι → ℝ) → (κ → ℝ)} {x : σ → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) (D : Matrix σ ρ ℝ) :
    forwardAD (g ∘ f) x D = forwardAD g (f x) (vecDualExtract (forwardAD f x D)) := by
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite ι
  ext l k
  · simp [Function.comp_apply]
  · simp only [forwardAD_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add,
      TrivSqZeroExt.snd_inr, vecDualExtract_apply]
    rw [fderiv_comp x hg hf, ContinuousLinearMap.comp_apply]

end SmoothForwardAD

/-! ### 3. Reverse-mode adjoint and forward-over-reverse second-order adjoints -/

section ForwardOverReverseAD

/-- Reverse-mode adjoint operator `(x, y) ↦ J_f(x)ᵀ y` mapping `(σ → ℝ) × (ι → ℝ)` to `σ → ℝ`. -/
@[expose] noncomputable def reverseAdjoint {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : (σ → ℝ) → (ι → ℝ)) (p : (σ → ℝ) × (ι → ℝ)) : σ → ℝ :=
  fun j ↦ ∑ i : ι, p.2 i * fderiv ℝ f p.1 (Pi.single j 1) i

theorem reverseAdjoint_def {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : (σ → ℝ) → (ι → ℝ)) (p : (σ → ℝ) × (ι → ℝ)) :
    reverseAdjoint f p = fun j ↦ ∑ i : ι, p.2 i * fderiv ℝ f p.1 (Pi.single j 1) i :=
  rfl

@[simp, grind =] theorem reverseAdjoint_apply {σ ι : Type*} [DecidableEq σ]
    [Fintype ι] (f : (σ → ℝ) → (ι → ℝ)) (x : σ → ℝ) (y : ι → ℝ) (j : σ) :
    reverseAdjoint f (x, y) j = ∑ i : ι, y i * fderiv ℝ f x (Pi.single j 1) i :=
  rfl

/-- `reverseAdjoint f (x, y)` equals `(coordJacobian f x)ᵀ *ᵥ y`. -/
theorem reverseAdjoint_eq_transpose_mulVec {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : (σ → ℝ) → (ι → ℝ)) (x : σ → ℝ) (y : ι → ℝ) :
    reverseAdjoint f (x, y) = (coordJacobian f x)ᵀ *ᵥ y := by
  ext j
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Forward-over-reverse second-order operator: the Fréchet derivative of `reverseAdjoint f` at
`(x, y)` evaluated on `(dx, dy)`. -/
@[expose] noncomputable def forwardOverReverseAD {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : (σ → ℝ) → (ι → ℝ)) (x : σ → ℝ) (y : ι → ℝ) (dx : σ → ℝ) (dy : ι → ℝ) : σ → ℝ :=
  fderiv ℝ (reverseAdjoint f) (x, y) (dx, dy)

theorem forwardOverReverseAD_def {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : (σ → ℝ) → (ι → ℝ)) (x : σ → ℝ) (y : ι → ℝ) (dx : σ → ℝ) (dy : ι → ℝ) :
    forwardOverReverseAD f x y dx dy = fderiv ℝ (reverseAdjoint f) (x, y) (dx, dy) :=
  rfl

private lemma differentiableAt_fderiv_coord_single {σ ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype ι] {f : (σ → ℝ) → (ι → ℝ)} {x : σ → ℝ} (hf : ContDiffAt ℝ 2 f x) (i : ι) (j : σ) :
    DifferentiableAt ℝ (fun z : σ → ℝ ↦ fderiv ℝ f z (Pi.single j 1) i) x := by
  have h1 : DifferentiableAt ℝ (fun z : σ → ℝ ↦ fderiv ℝ f z (Pi.single j 1)) x :=
    (hf.fderiv_right (by norm_num) |>.differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (Pi.single j 1))
  exact (differentiableAt_apply i (fderiv ℝ f x (Pi.single j 1))).comp x h1

private lemma differentiableAt_snd_coord {σ ι : Type*} [Finite ι]
    (x : σ → ℝ) (y : ι → ℝ) (i : ι) :
    DifferentiableAt ℝ (fun p : (σ → ℝ) × (ι → ℝ) ↦ p.2 i) (x, y) :=
  let := Fintype.ofFinite ι
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (σ → ℝ) (ι → ℝ))).differentiableAt

private lemma differentiableAt_fst_fderiv_coord {σ ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype ι] {f : (σ → ℝ) → (ι → ℝ)} {x : σ → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (y : ι → ℝ) (i : ι) (j : σ) :
    DifferentiableAt ℝ
      (fun p : (σ → ℝ) × (ι → ℝ) ↦ fderiv ℝ f p.1 (Pi.single j 1) i) (x, y) :=
  (differentiableAt_fderiv_coord_single hf i j).comp
    (g := fun z : σ → ℝ ↦ fderiv ℝ f z (Pi.single j 1) i) (x, y) differentiableAt_fst

/-- If `f` is `C^2` at `x`, then `reverseAdjoint f` is Fréchet differentiable at `(x, y)`. -/
theorem differentiableAt_reverseAdjoint {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : (σ → ℝ) → (ι → ℝ)} {x : σ → ℝ} (hf : ContDiffAt ℝ 2 f x) (y : ι → ℝ) :
    DifferentiableAt ℝ (reverseAdjoint f) (x, y) := by
  refine differentiableAt_pi.mpr fun j ↦ DifferentiableAt.fun_sum fun i _ ↦ ?_
  exact (differentiableAt_snd_coord x y i).mul (differentiableAt_fst_fderiv_coord hf y i j)

private lemma fderiv_coord_single_apply {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : (σ → ℝ) → (ι → ℝ)} {x : σ → ℝ} (hf : ContDiffAt ℝ 2 f x) (i : ι) (j : σ)
    (dx : σ → ℝ) :
    fderiv ℝ (fun z : σ → ℝ ↦ fderiv ℝ f z (Pi.single j 1) i) x dx =
      fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) x (Pi.single j 1) dx := by
  have hfi : ContDiffAt ℝ 2 (fun z ↦ f z i) x :=
    (contDiffAt_apply ℝ (fun _ : ι ↦ ℝ) i (f x)).comp x hf
  have hsym : fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) x dx (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) x (Pi.single j 1) dx :=
    (hfi.isSymmSndFDerivAt (minSmoothness_of_isRCLikeNormedField.le)).eq dx (Pi.single j 1)
  have hfn : ∀ᶠ z in 𝓝 x,
      fderiv ℝ f z (Pi.single j 1) i = fderiv ℝ (fun w ↦ f w i) z (Pi.single j 1) := by
    have hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
      (hf.eventually (by decide)).mono fun z hz ↦ hz.differentiableAt two_ne_zero
    filter_upwards [hdiff] with z hz
    rw [fderiv_apply hz i, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  have hfd_eq : fderiv ℝ (fun z : σ → ℝ ↦ fderiv ℝ f z (Pi.single j 1) i) x =
      fderiv ℝ (fun z : σ → ℝ ↦ fderiv ℝ (fun w ↦ f w i) z (Pi.single j 1)) x :=
    Filter.EventuallyEq.fderiv_eq hfn
  have hd_inner : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ f w i)) x :=
    (hfi.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  rw [hfd_eq, fderiv_clm_apply hd_inner (differentiableAt_const (Pi.single j 1))]
  simp [hsym]

/-- **Forward-over-reverse second-order formula**: if `f` is `C^2` at `x`, then
`forwardOverReverseAD f x y dx dy j` equals the weighted Hessian bilinear contraction
`∑ i, y i * fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) x (Pi.single j 1) dx` plus
`((coordJacobian f x)ᵀ *ᵥ dy) j`. -/
theorem forwardOverReverseAD_apply {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : (σ → ℝ) → (ι → ℝ)} {x : σ → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (y dy : ι → ℝ) (dx : σ → ℝ) (j : σ) :
    forwardOverReverseAD f x y dx dy j =
      ∑ i : ι, y i * fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) x (Pi.single j 1) dx +
        ((coordJacobian f x)ᵀ *ᵥ dy) j := by
  have hdiff_comp : ∀ i : ι,
      DifferentiableAt ℝ (fun p : (σ → ℝ) × (ι → ℝ) ↦
        p.2 i * fderiv ℝ f p.1 (Pi.single j 1) i) (x, y) := fun i ↦
    (differentiableAt_snd_coord x y i).mul (differentiableAt_fst_fderiv_coord hf y i j)
  have hcoord :
      fderiv ℝ (fun p : (σ → ℝ) × (ι → ℝ) ↦ reverseAdjoint f p j) (x, y) (dx, dy) =
        ∑ i : ι, fderiv ℝ (fun p : (σ → ℝ) × (ι → ℝ) ↦
          p.2 i * fderiv ℝ f p.1 (Pi.single j 1) i) (x, y) (dx, dy) := by
    change fderiv ℝ (fun p : (σ → ℝ) × (ι → ℝ) ↦
      ∑ i : ι, p.2 i * fderiv ℝ f p.1 (Pi.single j 1) i) (x, y) (dx, dy) = _
    rw [fderiv_fun_sum (u := Finset.univ) fun i _ ↦ hdiff_comp i, FunLike.coe_sum,
      Finset.sum_apply]
  have hrev_j :
      fderiv ℝ (reverseAdjoint f) (x, y) (dx, dy) j =
        fderiv ℝ (fun p : (σ → ℝ) × (ι → ℝ) ↦ reverseAdjoint f p j) (x, y) (dx, dy) := by
    rw [fderiv_apply (differentiableAt_reverseAdjoint hf y) j, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
  rw [forwardOverReverseAD_def, hrev_j, hcoord]
  have hterm : ∀ i : ι,
      fderiv ℝ (fun p : (σ → ℝ) × (ι → ℝ) ↦
          p.2 i * fderiv ℝ f p.1 (Pi.single j 1) i) (x, y) (dx, dy) =
        y i * fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) x (Pi.single j 1) dx +
          dy i * coordJacobian f x i j := fun i ↦ by
    rw [fderiv_fun_mul (differentiableAt_snd_coord x y i)
      (differentiableAt_fst_fderiv_coord hf y i j)]
    have hfy : fderiv ℝ (fun p : (σ → ℝ) × (ι → ℝ) ↦ p.2 i) (x, y) (dx, dy) = dy i := by
      have hpr : (fun p : (σ → ℝ) × (ι → ℝ) ↦ p.2 i) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
            (ContinuousLinearMap.snd ℝ (σ → ℝ) (ι → ℝ)) :=
        rfl
      rw [hpr, ContinuousLinearMap.fderiv]
      rfl
    have hff : fderiv ℝ
        (fun p : (σ → ℝ) × (ι → ℝ) ↦ fderiv ℝ f p.1 (Pi.single j 1) i) (x, y) (dx, dy) =
        fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) x (Pi.single j 1) dx := by
      change fderiv ℝ ((fun z ↦ fderiv ℝ f z (Pi.single j 1) i) ∘ Prod.fst) (x, y) (dx, dy) = _
      rw [fderiv_comp (x, y) (differentiableAt_fderiv_coord_single hf i j) differentiableAt_fst,
        ContinuousLinearMap.comp_apply, fderiv_fst, ContinuousLinearMap.coe_fst',
        fderiv_coord_single_apply hf i j dx]
    simp only [add_apply, smul_apply, smul_eq_mul, hfy, hff, coordJacobian_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Forward-over-reverse derivative with zero adjoint tangent `dy = 0` contracts the weighted
Hessian against `dx`. -/
theorem forwardOverReverseAD_zero_right {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : (σ → ℝ) → (ι → ℝ)} {x : σ → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (y : ι → ℝ) (dx : σ → ℝ) (j : σ) :
    forwardOverReverseAD f x y dx 0 j =
      ∑ i : ι, y i * fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) x (Pi.single j 1) dx := by
  rw [forwardOverReverseAD_apply hf]
  simp [Matrix.mulVec, dotProduct]

/-- Forward-over-reverse Hessian-matrix product: evaluating `forwardOverReverseAD f x y (V · k) 0`
across columns of `V : Matrix σ ρ ℝ` returns the matrix product of the weighted Hessian and `V`. -/
theorem forwardOverReverseAD_matrix {σ ι ρ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : (σ → ℝ) → (ι → ℝ)} {x : σ → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (y : ι → ℝ) (V : Matrix σ ρ ℝ) (j : σ) (k : ρ) :
    forwardOverReverseAD f x y (fun l ↦ V l k) 0 j =
      ((∑ i : ι, y i • Matrix.of fun a b ↦
          fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) x (Pi.single a 1) (Pi.single b 1)) * V) j k := by
  rw [forwardOverReverseAD_zero_right hf, Matrix.mul_apply]
  have hcol : (fun l ↦ V l k) = ∑ b : σ, V b k • Pi.single b (1 : ℝ) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ i : ι,
      fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) x (Pi.single j 1) (fun l ↦ V l k) =
        ∑ b : σ, V b k * fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) x (Pi.single j 1) (Pi.single b 1) :=
    fun i ↦ by
      conv_lhs => rw [hcol]
      simp [map_sum, map_smul]
  simp_rw [hlin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

end ForwardOverReverseAD

/-! ### 4. Concrete `Fin 2` forward-mode and forward-over-reverse witnesses -/

section ConcreteWitnesses

/-- Quadratic test map `f(x₀, x₁) = (x₀² + 2 x₀ x₁, 3 x₁²)` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def quadWitnessMap (x : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => x 0 ^ 2 + 2 * x 0 * x 1
  | 1 => 3 * x 1 ^ 2

private lemma quadWitnessMap_contDiff : ContDiff ℝ 2 quadWitnessMap := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
      (((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)).mul
        (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)))
  · exact contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)

private lemma hasFDerivAt_quadWitnessMap (x : Fin 2 → ℝ) :
    HasFDerivAt quadWitnessMap
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        match i with
        | 0 => (2 * x 0 + 2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
            (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
        | 1 => (6 * x 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x := by
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · have hx0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0)
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x :=
      hasFDerivAt_apply (0 : Fin 2) x
    have hx1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1)
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x :=
      hasFDerivAt_apply (1 : Fin 2) x
    have h0 := (hx0.mul hx0).add ((hx0.const_mul (2 : ℝ)).mul hx1)
    convert h0 using 1
    · ext z
      simp [quadWitnessMap, sq]
    · ext v
      simp
      ring
  · have hx1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1)
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x :=
      hasFDerivAt_apply (1 : Fin 2) x
    have h1 := (hx1.mul hx1).const_mul (3 : ℝ)
    convert h1 using 1
    · ext z
      simp [quadWitnessMap, sq]
    · ext v
      simp
      ring

/-- Explicit coordinate Jacobian of `quadWitnessMap` at `x`: `[[2 x₀ + 2 x₁, 2 x₀], [0, 6 x₁]]`. -/
theorem quadWitnessMap_coordJacobian (x : Fin 2 → ℝ) :
    coordJacobian quadWitnessMap x =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 2 * x 0 + 2 * x 1
        | 0, 1 => 2 * x 0
        | 1, 0 => 0
        | 1, 1 => 6 * x 1 := by
  ext i j
  rw [coordJacobian_apply, (hasFDerivAt_quadWitnessMap x).fderiv]
  fin_cases i <;> fin_cases j <;> simp

/-- Concrete `Fin 2` forward-mode Jacobian-matrix witness on `quadWitnessMap`. -/
theorem forwardAD_quadWitness_extract (x : Fin 2 → ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    vecDualExtract (forwardAD quadWitnessMap x D) =
      (Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 2 * x 0 + 2 * x 1
        | 0, 1 => 2 * x 0
        | 1, 0 => 0
        | 1, 1 => 6 * x 1) * D := by
  rw [vecDualExtract_forwardAD, quadWitnessMap_coordJacobian]

private lemma quadWitnessMap_hess0 (x : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ (fun z : Fin 2 → ℝ ↦ quadWitnessMap z 0)) x =
      ContinuousLinearMap.smulRight
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
        ContinuousLinearMap.smulRight
          ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) := by
  have hfd : fderiv ℝ (fun z : Fin 2 → ℝ ↦ quadWitnessMap z 0) =
      fun z : Fin 2 → ℝ ↦
        (2 * z 0 + 2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (2 * z 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
    funext z
    have hz : HasFDerivAt (fun w : Fin 2 → ℝ ↦ quadWitnessMap w 0)
        ((2 * z 0 + 2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (2 * z 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
      have h0 := (hasFDerivAt_pi' (Φ := quadWitnessMap)).mp (hasFDerivAt_quadWitnessMap z) 0
      convert h0 using 1
      ext w
      simp
    exact hz.fderiv
  rw [hfd]
  have hd0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦
      (2 * z 0 + 2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
      (ContinuousLinearMap.smulRight
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) x := by
    have ha : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 2 * z 0 + 2 * z 1)
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
      have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x).const_mul (2 : ℝ)
      have h1 := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).const_mul (2 : ℝ)
      exact h0.add h1
    exact ha.smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
  have hd1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦
      (2 * z 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
      (ContinuousLinearMap.smulRight
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) x :=
    ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x).const_mul (2 : ℝ)).smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
  exact (hd0.add hd1).fderiv

private lemma quadWitnessMap_hess1 (x : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ (fun z : Fin 2 → ℝ ↦ quadWitnessMap z 1)) x =
      ContinuousLinearMap.smulRight
        ((6 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) := by
  have hfd : fderiv ℝ (fun z : Fin 2 → ℝ ↦ quadWitnessMap z 1) =
      fun z : Fin 2 → ℝ ↦
        (6 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
    funext z
    have hz : HasFDerivAt (fun w : Fin 2 → ℝ ↦ quadWitnessMap w 1)
        ((6 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
      have h1 := (hasFDerivAt_pi' (Φ := quadWitnessMap)).mp (hasFDerivAt_quadWitnessMap z) 1
      convert h1 using 1
      ext w
      simp
    exact hz.fderiv
  rw [hfd]
  have hd : HasFDerivAt (fun z : Fin 2 → ℝ ↦
      (6 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
      (ContinuousLinearMap.smulRight
        ((6 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) x :=
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).const_mul (6 : ℝ)).smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
  exact hd.fderiv

/-- Concrete `Fin 2` forward-over-reverse witness: multiplying the weighted Hessian
`y₀ [[2, 2], [2, 0]] + y₁ [[0, 0], [0, 6]]` against a direction matrix `V`. -/
theorem forwardOverReverseAD_quadWitness_matrix (x y : Fin 2 → ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ)
    (j k : Fin 2) :
    forwardOverReverseAD quadWitnessMap x y (fun l ↦ V l k) 0 j =
      ((y 0 • (Matrix.of fun a b : Fin 2 ↦
          match a, b with | 0, 0 => (2 : ℝ) | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 0) +
        y 1 • (Matrix.of fun a b : Fin 2 ↦
          match a, b with | 1, 1 => (6 : ℝ) | _, _ => 0)) * V) j k := by
  rw [forwardOverReverseAD_matrix quadWitnessMap_contDiff.contDiffAt y V j k]
  rw [Fin.sum_univ_two]
  have h0 :
      (Matrix.of fun a b : Fin 2 ↦
        fderiv ℝ (fderiv ℝ (fun z ↦ quadWitnessMap z 0)) x (Pi.single a 1) (Pi.single b 1)) =
        Matrix.of fun a b : Fin 2 ↦
          match a, b with | 0, 0 => (2 : ℝ) | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 0 := by
    ext a b
    rw [Matrix.of_apply, quadWitnessMap_hess0]
    fin_cases a <;> fin_cases b <;> simp
  have h1 :
      (Matrix.of fun a b : Fin 2 ↦
        fderiv ℝ (fderiv ℝ (fun z ↦ quadWitnessMap z 1)) x (Pi.single a 1) (Pi.single b 1)) =
        Matrix.of fun a b : Fin 2 ↦
          match a, b with | 1, 1 => (6 : ℝ) | _, _ => 0 := by
    ext a b
    rw [Matrix.of_apply, quadWitnessMap_hess1]
    fin_cases a <;> fin_cases b <;> simp
  rw [h0, h1]

end ConcreteWitnesses

end PaperLib.NumericalDifferentiation
