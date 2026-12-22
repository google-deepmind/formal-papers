/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.FirstInstability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Generalized Lotka–Volterra Systems and MacArthur Stability

Dynamical systems and stability theory for the generalized Lotka–Volterra ODE
$$
  \frac{dx_i}{dt} = x_i \left(r_i + \sum_{j \in \iota} C_{ij} x_j\right)
$$
with intrinsic growth vector $r : \iota \to \mathbb{R}$ and interaction matrix
$C : \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$ on a finite species index type $\iota$:
core definitions, smooth calculus, rescaling/permutation symmetries, face equilibria and block
Jacobian splitting, MacArthur's real-spectrum theorem, weighted Lyapunov Hurwitz stability,
nonlinear Lyapunov and local asymptotic stability (stated directly on canonical
`ODE.IsLyapunovStable` and `ODE.IsLocallyAsymptoticallyStable`), local exponential attractivity
with global forward continuation, first-instability criteria (extinct positive-growth invaders and
interior equilibria failing negative semidefiniteness), and concrete `Fin 2`/`Fin 3` witnesses.

## Main declarations

* `PaperLib.Dynamics.lotkaVolterraField` (`_def`, `_apply`, `_zero`),
  `PaperLib.Dynamics.lotkaVolterraJacobian` (`_def`, `_apply`),
  `PaperLib.Dynamics.IsLotkaVolterraEquilibrium` (`_def`, `_iff`),
  `PaperLib.Dynamics.lotkaVolterraField_eq_zero_iff`,
  `PaperLib.Dynamics.continuous_lotkaVolterraField`,
  `PaperLib.Dynamics.hasFDerivAt_lotkaVolterraField`,
  `PaperLib.Dynamics.contDiff_lotkaVolterraField`.
* `PaperLib.Dynamics.lotkaVolterraField_smul_smul`,
  `PaperLib.Dynamics.hasDerivWithinAt_lotkaVolterra_comp_smul`,
  `PaperLib.Dynamics.hasDerivWithinAt_lotkaVolterra_rescaled_inv`,
  `PaperLib.Dynamics.lotkaVolterraField_comp_perm`,
  `PaperLib.Dynamics.hasDerivWithinAt_lotkaVolterra_comp_perm`.
* `PaperLib.Dynamics.lotkaVolterra_faceEquilibrium_iff`,
  `PaperLib.Dynamics.submatrix_mulVec_eq_neg_of_faceEquilibrium`,
  `PaperLib.Dynamics.eq_on_compl_of_faceEquilibrium`,
  `PaperLib.Dynamics.existsUnique_face_root_of_isUnit`,
  `PaperLib.Dynamics.det_lotkaVolterraJacobian_eq`,
  `PaperLib.Dynamics.charpoly_lotkaVolterraJacobian_eq`,
  `PaperLib.Dynamics.isHurwitzStable_lotkaVolterraJacobian_iff`.
* `PaperLib.Dynamics.im_eq_zero_of_aeval_charpoly_lotkaVolterraJacobian_eq_zero`,
  `PaperLib.Dynamics.lotkaVolterraJacobian_eigenvalue_im_eq_zero_of_isSymm_of_nonneg`,
  `PaperLib.Dynamics.isHurwitzStable_diagonal_mul_of_posDef` (`_of_neg_posDef`),
  `PaperLib.Dynamics.isHurwitzStable_lotkaVolterraJacobian_of_neg_posDef`,
  `PaperLib.Dynamics.exists_ball_localExpDecay_lotkaVolterra_of_isHurwitzStable`
  (`_of_neg_posDef`),
  `PaperLib.Dynamics.exists_ball_globalForwardODESol_and_expDecay_lotkaVolterra_of_isHurwitzStable`,
  `PaperLib.Dynamics.isLocallyAsymptoticallyStable_lotkaVolterraField_of_isHurwitzStable`
  (`_of_neg_posDef`),
  `PaperLib.Dynamics.isLyapunovStable_lotkaVolterraField_of_isHurwitzStable` (`_of_neg_posDef`),
  `PaperLib.Dynamics.transpose_lotkaVolterraJacobian_mulVec_single_of_eq_zero`,
  `PaperLib.Dynamics.exists_rightEigenvector_lotkaVolterraJacobian_of_extinct`,
  `PaperLib.Dynamics.not_isHurwitzStable_and_not_isLyapunovStable_of_exists_pos_eigenvalue`,
  `PaperLib.Dynamics.not_linearizedLyapunovStable_of_extinct_pos_growth`
  (`_of_not_posSemidef_neg`),
  `PaperLib.Dynamics.not_isLyapunovStable_lotkaVolterraField_of_extinct_pos_growth`
  (`_of_not_posSemidef_neg`),
  `PaperLib.Dynamics.not_isHurwitzStable_and_not_lyapunovStable_of_extinct_pos_growth`
  (`_of_not_posSemidef_neg`),
  `PaperLib.Dynamics.exists_pos_eigenvalue_of_not_posSemidef_neg`.

## References

* L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics,
  vol. 7, Springer-Verlag, New York, 2001. DOI: `10.1007/978-1-4613-0003-8`.
* Y. Takeuchi, *Global Dynamical Properties of Lotka-Volterra Systems*, World Scientific, 1996.
  DOI: `10.1142/9789812830548`.
* B.-S. Goh, *Global Stability in Many-Species Systems*, The American Naturalist (1977).
  DOI: `10.1086/283144`.
* Andrus Giraldo, Deok-Sun Lee, *Bifurcations and multistability in empirical mutualistic
  networks*, arXiv:2406.06897 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Polynomial Set
open scoped Topology ComplexOrder

namespace PaperLib.Dynamics

/-! ### 1. Core Definitions and Smooth Calculus -/

section CoreDefs

/-- The **generalized Lotka–Volterra vector field** for `r : ι → ℝ` and `C : Matrix ι ι ℝ`. -/
def lotkaVolterraField {ι : Type*} [Fintype ι] (r : ι → ℝ) (C : Matrix ι ι ℝ)
    (x : ι → ℝ) : ι → ℝ := fun i ↦ x i * (r i + (C *ᵥ x) i)

/-- Definitional unfolding of `PaperLib.Dynamics.lotkaVolterraField`. -/
theorem lotkaVolterraField_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (C : Matrix ι ι ℝ)
    (x : ι → ℝ) : lotkaVolterraField r C x = fun i ↦ x i * (r i + (C *ᵥ x) i) := by rfl

/-- Coordinatewise evaluation of `PaperLib.Dynamics.lotkaVolterraField`. -/
@[simp, grind =]
theorem lotkaVolterraField_apply {ι : Type*} [Fintype ι] (r : ι → ℝ) (C : Matrix ι ι ℝ)
    (x : ι → ℝ) (i : ι) : lotkaVolterraField r C x i = x i * (r i + (C *ᵥ x) i) := by rfl

/-- The origin `0 : ι → ℝ` is annihilated by `PaperLib.Dynamics.lotkaVolterraField`. -/
@[simp]
theorem lotkaVolterraField_zero {ι : Type*} [Fintype ι] (r : ι → ℝ) (C : Matrix ι ι ℝ) :
    lotkaVolterraField r C 0 = 0 := by ext i; simp

/-- The **Lotka–Volterra Jacobian matrix** `Matrix.diagonal x * C + Matrix.diagonal (r + C *ᵥ x)`.
-/
def lotkaVolterraJacobian {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    (C : Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal x * C + Matrix.diagonal (r + C *ᵥ x)

/-- Definitional unfolding of `PaperLib.Dynamics.lotkaVolterraJacobian`. -/
theorem lotkaVolterraJacobian_def {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    (C : Matrix ι ι ℝ) (x : ι → ℝ) :
    lotkaVolterraJacobian r C x = Matrix.diagonal x * C + Matrix.diagonal (r + C *ᵥ x) := by rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.lotkaVolterraJacobian`. -/
@[simp, grind =]
theorem lotkaVolterraJacobian_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    (C : Matrix ι ι ℝ) (x : ι → ℝ) (i j : ι) :
    lotkaVolterraJacobian r C x i j =
      x i * C i j + if i = j then r i + (C *ᵥ x) i else 0 := by
  simp [lotkaVolterraJacobian_def, Matrix.diagonal_mul, Matrix.diagonal_apply]

/-- Predicate expressing that `x : ι → ℝ` is an **equilibrium** of `lotkaVolterraField r C`. -/
def IsLotkaVolterraEquilibrium {ι : Type*} [Fintype ι] (r : ι → ℝ) (C : Matrix ι ι ℝ)
    (x : ι → ℝ) : Prop := lotkaVolterraField r C x = 0

/-- Definitional unfolding of `PaperLib.Dynamics.IsLotkaVolterraEquilibrium`. -/
theorem isLotkaVolterraEquilibrium_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (C : Matrix ι ι ℝ)
    (x : ι → ℝ) : IsLotkaVolterraEquilibrium r C x = (lotkaVolterraField r C x = 0) := by rfl

/-- Equational characterization of `PaperLib.Dynamics.IsLotkaVolterraEquilibrium`. -/
@[simp, grind =]
theorem isLotkaVolterraEquilibrium_iff {ι : Type*} [Fintype ι] {r : ι → ℝ} {C : Matrix ι ι ℝ}
    {x : ι → ℝ} : IsLotkaVolterraEquilibrium r C x ↔ lotkaVolterraField r C x = 0 := Iff.rfl

/-- Coordinatewise characterization of zeros of `PaperLib.Dynamics.lotkaVolterraField`. -/
theorem lotkaVolterraField_eq_zero_iff {ι : Type*} [Fintype ι] (r : ι → ℝ) (C : Matrix ι ι ℝ)
    (x : ι → ℝ) : lotkaVolterraField r C x = 0 ↔ ∀ i, x i = 0 ∨ r i + (C *ᵥ x) i = 0 := by
  simp [funext_iff, mul_eq_zero]

private noncomputable def mulVecCoordCLM {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) (i : ι) :
    (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj i).comp C.mulVecLin)

private lemma mulVecCoordCLM_apply {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) (i : ι)
    (x : ι → ℝ) : mulVecCoordCLM C i x = (C *ᵥ x) i := rfl

/-- The generalized Lotka–Volterra vector field `lotkaVolterraField r C` is globally continuous. -/
theorem continuous_lotkaVolterraField {ι : Type*} [Fintype ι] (r : ι → ℝ) (C : Matrix ι ι ℝ) :
    Continuous (lotkaVolterraField r C) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun a : ι → ℝ ↦ a i * (r i + mulVecCoordCLM C i a)
  exact (continuous_apply i).mul (continuous_const.add (mulVecCoordCLM C i).continuous)

/-- **Fréchet derivative of the Lotka–Volterra vector field.** At every state `x : ι → ℝ`,
`lotkaVolterraField r C` has Fréchet derivative `lotkaVolterraJacobian r C x`. -/
theorem hasFDerivAt_lotkaVolterraField {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    (C : Matrix ι ι ℝ) (x : ι → ℝ) :
    HasFDerivAt (lotkaVolterraField r C)
      (LinearMap.toContinuousLinearMap (lotkaVolterraJacobian r C x).mulVecLin) x := by
  have hcoord : ∀ i : ι, HasFDerivAt (fun y : ι → ℝ ↦ y i * (r i + (C *ᵥ y) i))
      ((r i + (C *ᵥ x) i) • ContinuousLinearMap.proj (R := ℝ) i +
        x i • mulVecCoordCLM C i) x := fun i ↦ by
    have hx :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt (x := x)
    have hlin : HasFDerivAt (fun y : ι → ℝ ↦ r i + (C *ᵥ y) i) (mulVecCoordCLM C i) x := by
      simpa only [zero_add, mulVecCoordCLM_apply] using
        (hasFDerivAt_const (r i) x).fun_add (mulVecCoordCLM C i).hasFDerivAt
    simpa only [add_comm, mulVecCoordCLM_apply, ContinuousLinearMap.proj_apply] using
      hx.fun_mul hlin
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, smul_eq_mul,
    mulVecCoordCLM_apply, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, lotkaVolterraJacobian_apply,
    Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ ↦ show (x i * C i j + if i = j then r i +
      ∑ k, C i k * x k else 0) * v j = x i * (C i j * v j) +
      if i = j then (r i + ∑ k, C i k * x k) * v j else 0 by split_ifs <;> ring]
  simp [Finset.sum_add_distrib]; ring

/-- The generalized Lotka–Volterra vector field `lotkaVolterraField r C` is `C^n` smooth. -/
theorem contDiff_lotkaVolterraField {ι : Type*} [Fintype ι] (r : ι → ℝ) (C : Matrix ι ι ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (lotkaVolterraField r C) := by
  refine contDiff_pi' fun i ↦ ?_
  simpa only [lotkaVolterraField_apply, mulVecCoordCLM_apply] using
    (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).mul (contDiff_const.add (mulVecCoordCLM C i).contDiff)

end CoreDefs

/-! ### 2. Growth/Time Rescaling and Permutation Equivariance -/

section Symmetries

/-- **Homogeneous quadratic scaling identity**. -/
theorem lotkaVolterraField_smul_smul {ι : Type*} [Fintype ι] (α : ℝ) (r : ι → ℝ)
    (C : Matrix ι ι ℝ) (x : ι → ℝ) :
    lotkaVolterraField (α • r) C (α • x) = (α ^ 2) • lotkaVolterraField r C x := by
  ext i; simp only [lotkaVolterraField_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]; ring

/-- **Time-and-state rescaling of Lotka–Volterra solutions**. -/
theorem hasDerivWithinAt_lotkaVolterra_comp_smul {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {C : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {s s' : Set ℝ} {α : ℝ}
    (hs : Set.MapsTo (fun t ↦ α * t) s' s)
    (hx : ∀ t ∈ s, HasDerivWithinAt x (lotkaVolterraField r C (x t)) s t) :
    ∀ t ∈ s', HasDerivWithinAt (fun τ ↦ α • x (α * τ))
      (lotkaVolterraField (α • r) C (α • x (α * t))) s' t := fun t ht ↦ by
  have hlin : HasDerivWithinAt (fun τ : ℝ ↦ α * τ) α s' t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul α).hasDerivWithinAt
  refine (((hx (α * t) (hs ht)).scomp t hlin hs).const_smul α).congr_deriv ?_
  rw [smul_smul, ← sq, ← lotkaVolterraField_smul_smul]

/-- **Inverse rescaling of Lotka–Volterra solutions**. -/
theorem hasDerivWithinAt_lotkaVolterra_rescaled_inv {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {C : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {s s' : Set ℝ} {α : ℝ} (hα : α ≠ 0)
    (hs : Set.MapsTo (fun t ↦ α⁻¹ * t) s' s)
    (hx : ∀ t ∈ s, HasDerivWithinAt x (lotkaVolterraField (α • r) C (x t)) s t) :
    ∀ t ∈ s', HasDerivWithinAt (fun τ ↦ α⁻¹ • x (α⁻¹ * τ))
      (lotkaVolterraField r C (α⁻¹ • x (α⁻¹ * t))) s' t := by
  simpa only [inv_smul_smul₀ hα] using hasDerivWithinAt_lotkaVolterra_comp_smul hs hx

/-- **Permutation equivariance of `lotkaVolterraField`**. -/
theorem lotkaVolterraField_comp_perm {ι : Type*} [Fintype ι] {r : ι → ℝ} {C : Matrix ι ι ℝ}
    (σ : Equiv.Perm ι) (hr : ∀ i, r (σ i) = r i) (hC : ∀ i j, C (σ i) (σ j) = C i j)
    (x : ι → ℝ) (i : ι) :
    lotkaVolterraField r C (fun k ↦ x (σ k)) i = lotkaVolterraField r C x (σ i) := by
  simp only [lotkaVolterraField_apply, Matrix.mulVec, dotProduct]
  have hsum : (∑ j : ι, C i j * x (σ j)) = ∑ k : ι, C (σ i) k * x k :=
    (Finset.sum_congr rfl fun j _ ↦ by rw [hC i j]).trans
      (Equiv.sum_comp σ (fun k ↦ C (σ i) k * x k))
  rw [hr i, hsum]

/-- **Permutation invariance of Lotka–Volterra solutions**. -/
theorem hasDerivWithinAt_lotkaVolterra_comp_perm {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {C : Matrix ι ι ℝ} (σ : Equiv.Perm ι) (hr : ∀ i, r (σ i) = r i)
    (hC : ∀ i j, C (σ i) (σ j) = C i j) {x : ℝ → ι → ℝ} {s : Set ℝ}
    (hx : ∀ t ∈ s, HasDerivWithinAt x (lotkaVolterraField r C (x t)) s t) :
    ∀ t ∈ s, HasDerivWithinAt (fun τ i ↦ x τ (σ i))
      (lotkaVolterraField r C (fun i ↦ x t (σ i))) s t := fun t ht ↦ by
  rw [hasDerivWithinAt_pi]; intro i; rw [lotkaVolterraField_comp_perm σ hr hC]
  exact (hasDerivWithinAt_pi.mp (hx t ht)) (σ i)

end Symmetries

/-! ### 3. Boundary/Face Equilibria and Block Jacobian Splitting -/

section FaceEquilibria

private lemma submatrix_mulVec_eq_of_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (J : Finset ι) {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0)
    (i : {i : ι // i ∉ J}) :
    ((C.submatrix (Subtype.val : {k : ι // k ∉ J} → ι) Subtype.val) *ᵥ
      (fun j : {k : ι // k ∉ J} ↦ x j.val)) i = (C *ᵥ x) i.val := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]; simp only [Matrix.submatrix_apply]
  have h0 : ∑ j ∈ J, C i.val j * x j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hxJ j hj, mul_zero]
  rw [← Finset.sum_sdiff (Finset.subset_univ J), h0, add_zero]
  symm; exact Finset.sum_subtype (Finset.univ \ J) (by simp) (fun j ↦ C i.val j * x j)

/-- **Face equilibrium characterization**: for `x : ι → ℝ` vanishing on `J : Finset ι`,
`IsLotkaVolterraEquilibrium r C x` holds iff on `S := {i : ι // i ∉ J}` each coordinate
vanishes or satisfies `r i + (C_S *ᵥ x_S) i = 0`. -/
theorem lotkaVolterra_faceEquilibrium_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}
    {C : Matrix ι ι ℝ} (J : Finset ι) {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0) :
    IsLotkaVolterraEquilibrium r C x ↔
      ∀ i : {i : ι // i ∉ J}, x i.val = 0 ∨
        r i.val + ((C.submatrix (Subtype.val : {k : ι // k ∉ J} → ι) Subtype.val) *ᵥ
          (fun j : {k : ι // k ∉ J} ↦ x j.val)) i = 0 := by
  rw [isLotkaVolterraEquilibrium_iff, lotkaVolterraField_eq_zero_iff]
  refine ⟨fun h i ↦ by simpa only [submatrix_mulVec_eq_of_eq_zero C J hxJ i] using h i.val,
    fun h i ↦ if hi : i ∈ J then Or.inl (hxJ i hi) else by
      simpa only [submatrix_mulVec_eq_of_eq_zero C J hxJ ⟨i, hi⟩] using h ⟨i, hi⟩⟩

/-- If `x` is a face equilibrium on `S := {i : ι // i ∉ J}` vanishing on `J` and nonzero on
`S`, then `x_S` solves `C_S *ᵥ x_S = -r_S`. -/
theorem submatrix_mulVec_eq_neg_of_faceEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {C : Matrix ι ι ℝ} (J : Finset ι) {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0)
    (hx_eq : IsLotkaVolterraEquilibrium r C x) (hxS : ∀ i ∉ J, x i ≠ 0) :
    (C.submatrix (Subtype.val : {k : ι // k ∉ J} → ι) Subtype.val) *ᵥ
        (fun i : {k : ι // k ∉ J} ↦ x i.val) = -(fun i : {k : ι // k ∉ J} ↦ r i.val) := by
  ext i; exact eq_neg_of_add_eq_zero_right
    (((lotkaVolterra_faceEquilibrium_iff J hxJ).mp hx_eq i).resolve_left (hxS i.val i.property))

/-- **Uniqueness on an invertible species face**. -/
theorem eq_on_compl_of_faceEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}
    {C : Matrix ι ι ℝ} (J : Finset ι)
    (hunit : IsUnit (C.submatrix (Subtype.val : {k : ι // k ∉ J} → ι)
      (Subtype.val : {k : ι // k ∉ J} → ι)))
    {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0) (hgS : ∀ i ∉ J, r i + (C *ᵥ x) i = 0) :
    (fun i : {k : ι // k ∉ J} ↦ x i.val) =
      -((C.submatrix (Subtype.val : {k : ι // k ∉ J} → ι) Subtype.val)⁻¹ *ᵥ
        (fun i : {k : ι // k ∉ J} ↦ r i.val)) := by
  let C_S : Matrix {k : ι // k ∉ J} {k : ι // k ∉ J} ℝ := C.submatrix Subtype.val Subtype.val
  have hmul : C_S *ᵥ (fun i : {k : ι // k ∉ J} ↦ x i.val) = -(fun i ↦ r i.val) := by
    ext i; rw [submatrix_mulVec_eq_of_eq_zero C J hxJ i]
    exact eq_neg_of_add_eq_zero_right (hgS i.val i.property)
  let _ : Invertible C_S := hunit.invertible
  calc (fun i : {k : ι // k ∉ J} ↦ x i.val)
      = (C_S⁻¹ * C_S) *ᵥ (fun i : {k : ι // k ∉ J} ↦ x i.val) := by
        rw [Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
    _ = C_S⁻¹ *ᵥ (C_S *ᵥ (fun i : {k : ι // k ∉ J} ↦ x i.val)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = C_S⁻¹ *ᵥ (-(fun i : {k : ι // k ∉ J} ↦ r i.val)) := by rw [hmul]
    _ = -(C_S⁻¹ *ᵥ (fun i : {k : ι // k ∉ J} ↦ r i.val)) := Matrix.mulVec_neg _ _

/-- **Existence and uniqueness of the face equilibrium root**. -/
theorem existsUnique_face_root_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    {C : Matrix ι ι ℝ} (J : Finset ι)
    (hunit : IsUnit (C.submatrix (Subtype.val : {k : ι // k ∉ J} → ι)
      (Subtype.val : {k : ι // k ∉ J} → ι))) :
    ∃! x : ι → ℝ, (∀ i ∈ J, x i = 0) ∧ (∀ i ∉ J, r i + (C *ᵥ x) i = 0) := by
  let C_S : Matrix {k : ι // k ∉ J} {k : ι // k ∉ J} ℝ := C.submatrix Subtype.val Subtype.val
  let xS : {k : ι // k ∉ J} → ℝ := -(C_S⁻¹ *ᵥ (fun i : {k : ι // k ∉ J} ↦ r i.val))
  let x : ι → ℝ := fun i ↦ if hi : i ∈ J then 0 else xS ⟨i, hi⟩
  have hxJ : ∀ i ∈ J, x i = 0 := fun i hi ↦ by dsimp only [x]; split_ifs; rfl
  have hxS_eq : (fun i : {k : ι // k ∉ J} ↦ x i.val) = xS := funext fun i ↦ by
    dsimp only [x]; split_ifs with h
    · exact (i.property h).elim
    · rfl
  have hgS : ∀ i ∉ J, r i + (C *ᵥ x) i = 0 := fun i hi ↦ by
    let _ : Invertible C_S := hunit.invertible
    have hmul : (C *ᵥ x) i = (C_S *ᵥ xS) ⟨i, hi⟩ := by
      rw [← hxS_eq, submatrix_mulVec_eq_of_eq_zero C J hxJ ⟨i, hi⟩]
    have hcancel : C_S *ᵥ xS = -(fun k : {k : ι // k ∉ J} ↦ r k.val) := by
      dsimp only [xS]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
        Matrix.one_mulVec]
    rw [hmul, hcancel, Pi.neg_apply, add_neg_cancel]
  refine ⟨x, ⟨hxJ, hgS⟩, fun y ⟨hyJ, hygS⟩ ↦ ?_⟩
  have hyS := eq_on_compl_of_faceEquilibrium J hunit hyJ hygS
  ext i; by_cases hi : i ∈ J
  · rw [hyJ i hi, hxJ i hi]
  · exact congrFun (hyS.trans hxS_eq.symm) ⟨i, hi⟩

private lemma reindex_lotkaVolterraJacobian_eq_fromBlocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (C : Matrix ι ι ℝ) (J : Finset ι) {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0)
    (hgS : ∀ i ∉ J, r i + (C *ᵥ x) i = 0) :
    let e : {i : ι // i ∈ J} ⊕ {i : ι // i ∉ J} ≃ ι := Equiv.sumCompl (fun i : ι ↦ i ∈ J)
    let D₁ : Matrix {i : ι // i ∈ J} {i : ι // i ∈ J} ℝ :=
      Matrix.diagonal fun i ↦ r i.val + (C *ᵥ x) i.val
    let B : Matrix {i : ι // i ∉ J} {i : ι // i ∈ J} ℝ :=
        Matrix.of fun i j ↦ x i.val * C i.val j.val
    let M₂ : Matrix {i : ι // i ∉ J} {i : ι // i ∉ J} ℝ :=
      Matrix.diagonal (fun i : {i : ι // i ∉ J} ↦ x i.val) *
        C.submatrix (Subtype.val : {i : ι // i ∉ J} → ι) Subtype.val
    Matrix.reindex e.symm e.symm (lotkaVolterraJacobian r C x) = Matrix.fromBlocks D₁ 0 B M₂ := by
  intro e D₁ B M₂; ext (i | i) (j | j)
  · change lotkaVolterraJacobian r C x i.val j.val = D₁ i j; dsimp only [D₁]
    by_cases hij : i = j
    · subst hij; rw [lotkaVolterraJacobian_apply, hxJ i.val i.property, zero_mul, zero_add]; simp
    · have hij' : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
      rw [lotkaVolterraJacobian_apply, hxJ i.val i.property, zero_mul, zero_add,
        ite_eq_right_iff.mpr fun h ↦ (hij' h).elim, Matrix.diagonal_apply_ne _ hij]
  · have hne : i.val ≠ j.val := fun h ↦ j.property (h ▸ i.property)
    change lotkaVolterraJacobian r C x i.val j.val = 0
    rw [lotkaVolterraJacobian_apply, hxJ i.val i.property, zero_mul, zero_add,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  · have hne : i.val ≠ j.val := fun h ↦ i.property (h ▸ j.property)
    change lotkaVolterraJacobian r C x i.val j.val = B i j
    rw [lotkaVolterraJacobian_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, add_zero]; rfl
  · change lotkaVolterraJacobian r C x i.val j.val = M₂ i j; dsimp only [M₂]
    rw [lotkaVolterraJacobian_apply, Matrix.diagonal_mul, Matrix.submatrix_apply,
      ite_eq_right_iff.mpr fun _ ↦ hgS i.val i.property, add_zero]

/-- **Block determinant formula at a face equilibrium**. -/
theorem det_lotkaVolterraJacobian_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    (C : Matrix ι ι ℝ) (J : Finset ι) {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0)
    (hgS : ∀ i ∉ J, r i + (C *ᵥ x) i = 0) :
    (lotkaVolterraJacobian r C x).det =
      (∏ i : {i : ι // i ∈ J}, (r i.val + (C *ᵥ x) i.val)) *
        (∏ i : {i : ι // i ∉ J}, x i.val) *
        (C.submatrix (Subtype.val : {i : ι // i ∉ J} → ι) Subtype.val).det := by
  let e : {i : ι // i ∈ J} ⊕ {i : ι // i ∉ J} ≃ ι := Equiv.sumCompl (fun i : ι ↦ i ∈ J)
  rw [← Matrix.det_reindex_self e.symm (lotkaVolterraJacobian r C x),
    reindex_lotkaVolterraJacobian_eq_fromBlocks r C J hxJ hgS, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_diagonal, Matrix.det_mul, Matrix.det_diagonal, mul_assoc]

/-- **Block characteristic polynomial formula at a face equilibrium**. -/
theorem charpoly_lotkaVolterraJacobian_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    (C : Matrix ι ι ℝ) (J : Finset ι) {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0)
    (hgS : ∀ i ∉ J, r i + (C *ᵥ x) i = 0) :
    (lotkaVolterraJacobian r C x).charpoly =
      (∏ i : {i : ι // i ∈ J}, (Polynomial.X - Polynomial.C (r i.val + (C *ᵥ x) i.val))) *
        (Matrix.diagonal (fun i : {i : ι // i ∉ J} ↦ x i.val) *
          C.submatrix (Subtype.val : {i : ι // i ∉ J} → ι) Subtype.val).charpoly := by
  let e : {i : ι // i ∈ J} ⊕ {i : ι // i ∉ J} ≃ ι := Equiv.sumCompl (fun i : ι ↦ i ∈ J)
  rw [← Matrix.charpoly_reindex e.symm (lotkaVolterraJacobian r C x),
    reindex_lotkaVolterraJacobian_eq_fromBlocks r C J hxJ hgS, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_diagonal]

/-- **Hurwitz stability splitting at a face equilibrium**. -/
theorem isHurwitzStable_lotkaVolterraJacobian_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (C : Matrix ι ι ℝ) (J : Finset ι) {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0)
    (hgS : ∀ i ∉ J, r i + (C *ᵥ x) i = 0) :
    (lotkaVolterraJacobian r C x).IsHurwitzStable ↔
      (∀ i ∈ J, r i + (C *ᵥ x) i < 0) ∧
        (Matrix.diagonal (fun i : {i : ι // i ∉ J} ↦ x i.val) *
          C.submatrix (Subtype.val : {i : ι // i ∉ J} → ι) Subtype.val).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, charpoly_lotkaVolterraJacobian_eq r C J hxJ hgS]
  simp only [map_mul, map_prod, map_sub, aeval_X, aeval_C, mul_eq_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, sub_eq_zero, Complex.coe_algebraMap, or_imp, forall_and]
  exact ⟨fun ⟨hJ, hS⟩ ↦ ⟨fun i hi ↦ by simpa using hJ ((r i + (C *ᵥ x) i : ℝ) : ℂ) ⟨⟨i, hi⟩, rfl⟩,
    Matrix.isHurwitzStable_iff.mpr hS⟩,
    fun ⟨hJ, hS⟩ ↦ ⟨by rintro z ⟨⟨i, hi⟩, rfl⟩; simpa using hJ i hi,
      Matrix.isHurwitzStable_iff.mp hS⟩⟩

end FaceEquilibria

/-! ### 4. MacArthur's Real-Spectrum Theorem, Lyapunov Stability, and Instability -/

section MacArthurSpectrum

/-- **MacArthur's real-spectrum theorem (characteristic polynomial root form)**. -/
theorem im_eq_zero_of_aeval_charpoly_lotkaVolterraJacobian_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ}
    (hC : C.IsSymm) (hx : ∀ i, 0 ≤ x i) (hx0 : lotkaVolterraField r C x = 0) {z : ℂ}
    (hz : aeval z (lotkaVolterraJacobian r C x).charpoly = 0) : z.im = 0 := by
  let J : Finset ι := Finset.univ.filter fun i ↦ x i = 0
  have hxJ : ∀ i ∈ J, x i = 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hgS : ∀ i ∉ J, r i + (C *ᵥ x) i = 0 := fun i hi ↦
    ((lotkaVolterraField_eq_zero_iff r C x).mp hx0 i).resolve_left
      fun h0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
  rw [charpoly_lotkaVolterraJacobian_eq r C J hxJ hgS, map_mul, mul_eq_zero] at hz
  rcases hz with hlin | hS
  · simp only [map_prod, map_sub, aeval_X, aeval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
      true_and, sub_eq_zero, Complex.coe_algebraMap] at hlin
    rcases hlin with ⟨i, rfl⟩; exact Complex.ofReal_im _
  · let S := {i : ι // i ∉ J}; let d : S → ℝ := fun i ↦ x i.val
    have hd_pos : ∀ i : S, 0 < d i := fun i ↦
      lt_of_le_of_ne (hx i.val) (Ne.symm fun h0 ↦ i.property
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
    let s : S → ℝ := fun i ↦ Real.sqrt (d i); let D_s : Matrix S S ℝ := Matrix.diagonal s
    let C_S : Matrix S S ℝ := C.submatrix Subtype.val Subtype.val
    let H : Matrix S S ℝ := D_s * C_S * D_s
    have hD_s_det : D_s.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (hd_pos i)).ne'
    have hconj : (Matrix.diagonal d * C_S) * D_s = D_s * H := by
      have hds : Matrix.diagonal d = D_s * D_s := by
        ext i j; by_cases hij : i = j <;> simp [D_s, s, hij, Real.mul_self_sqrt (hd_pos _).le]
      dsimp only [H]; rw [hds, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have hH_symm : H.IsSymm := by
      dsimp only [Matrix.IsSymm, H]; rw [Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.diagonal_transpose, hC.submatrix Subtype.val, Matrix.mul_assoc]
    have hH_herm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH_symm
    rw [Matrix.charpoly_eq_of_mul_eq_mul hD_s_det hconj, hH_herm.charpoly_eq] at hS
    simp only [map_prod, map_sub, aeval_X, aeval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
      true_and, sub_eq_zero, Complex.coe_algebraMap] at hS
    rcases hS with ⟨k, rfl⟩; exact Complex.ofReal_im _

/-- **MacArthur's real-spectrum theorem (eigenvector form)**. -/
theorem lotkaVolterraJacobian_eigenvalue_im_eq_zero_of_isSymm_of_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ}
    (hC : C.IsSymm) (hx : ∀ i, 0 ≤ x i) (hx0 : lotkaVolterraField r C x = 0)
    {z : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hmv : ((lotkaVolterraJacobian r C x).map (algebraMap ℝ ℂ)) *ᵥ v = z • v) : z.im = 0 := by
  have hroot : aeval z (lotkaVolterraJacobian r C x).charpoly = 0 := by
    have haeval : aeval z (lotkaVolterraJacobian r C x).charpoly =
        ((lotkaVolterraJacobian r C x).map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    simp only [Complex.coe_algebraMap] at hmv; simp [Matrix.sub_mulVec, Matrix.scalar_apply, hmv]
  exact im_eq_zero_of_aeval_charpoly_lotkaVolterraJacobian_eq_zero hC hx hx0 hroot

end MacArthurSpectrum

section LyapunovStabilityCriteria

/-- **Weighted Lyapunov Hurwitz criterion**. -/
theorem isHurwitzStable_diagonal_mul_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {d w : ι → ℝ} (hd : ∀ i, 0 < d i) (hw : ∀ i, 0 < w i)
    (hQ : (-(Matrix.diagonal w * M + Mᵀ * Matrix.diagonal w)).PosDef) :
    (Matrix.diagonal d * M).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
  let p : ι → ℝ := fun i ↦ w i / d i; let P : Matrix ι ι ℝ := Matrix.diagonal p
  have hP : P.PosDef := Matrix.PosDef.diagonal fun i ↦ div_pos (hw i) (hd i)
  let A : Matrix ι ι ℝ := Matrix.diagonal d * M
  have hPA : P * A = Matrix.diagonal w * M := by
    dsimp only [A]; rw [← Matrix.mul_assoc]; congr 1; ext i j; by_cases hij : i = j
    · subst hij; simp [P, p, div_mul_cancel₀ _ (hd _).ne']
    · simp [P, hij]
  have hATP : Aᵀ * P = Mᵀ * Matrix.diagonal w := by
    dsimp only [A]; rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]; congr 1
    ext i j; by_cases hij : i = j
    · subst hij; simp [P, p, mul_div_cancel₀ _ (hd _).ne']
    · simp [P, hij]
  let a : ι → ℝ := fun i ↦ (v i).re; let b : ι → ℝ := fun i ↦ (v i).im
  have hAa : A *ᵥ a = z.re • a - z.im • b := by
    ext i; simpa [A, Matrix.mulVec, dotProduct, Complex.coe_algebraMap, a, b] using
      congrArg Complex.re (congrFun hmv i)
  have hAb : A *ᵥ b = z.im • a + z.re • b := by
    ext i; simpa [A, Matrix.mulVec, dotProduct, Complex.coe_algebraMap, a, b, add_comm] using
      congrArg Complex.im (congrFun hmv i)
  have hPsymm : Pᵀ = P := Matrix.diagonal_transpose p
  have hP_ab : a ⬝ᵥ P *ᵥ b = b ⬝ᵥ P *ᵥ a := calc
    a ⬝ᵥ P *ᵥ b = (a ᵥ* P) ⬝ᵥ b := Matrix.dotProduct_mulVec a P b
    _ = (Pᵀ *ᵥ a) ⬝ᵥ b := by rw [Matrix.mulVec_transpose]
    _ = (P *ᵥ a) ⬝ᵥ b := by rw [hPsymm]
    _ = b ⬝ᵥ P *ᵥ a := dotProduct_comm _ _
  have hquad_rhs : a ⬝ᵥ P *ᵥ (A *ᵥ a) + b ⬝ᵥ P *ᵥ (A *ᵥ b) =
      z.re * (a ⬝ᵥ P *ᵥ a + b ⬝ᵥ P *ᵥ b) := by
    rw [hAa, hAb, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hP_ab]; ring
  have hquad_lhs (u : ι → ℝ) : 2 * (u ⬝ᵥ P *ᵥ (A *ᵥ u)) =
      -(u ⬝ᵥ (-(Matrix.diagonal w * M + Mᵀ * Matrix.diagonal w)) *ᵥ u) := by
    have h1 : u ⬝ᵥ P *ᵥ (A *ᵥ u) = u ⬝ᵥ (P * A) *ᵥ u := by rw [Matrix.mulVec_mulVec]
    have h2 : u ⬝ᵥ (Aᵀ * P) *ᵥ u = u ⬝ᵥ (P * A) *ᵥ u := calc
      u ⬝ᵥ (Aᵀ * P) *ᵥ u = u ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ u)) := by rw [Matrix.mulVec_mulVec]
      _ = (A *ᵥ u) ⬝ᵥ (P *ᵥ u) := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = (P *ᵥ u) ⬝ᵥ (A *ᵥ u) := dotProduct_comm _ _
      _ = (u ᵥ* Pᵀ) ⬝ᵥ (A *ᵥ u) := by rw [← Matrix.vecMul_transpose P u]
      _ = u ⬝ᵥ (Pᵀ *ᵥ (A *ᵥ u)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = u ⬝ᵥ (P * A) *ᵥ u := by rw [hPsymm, Matrix.mulVec_mulVec]
    rw [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add, ← hPA, ← hATP, h1, h2]
    ring
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hv
    ext i; exact Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i)
  have pair_pos {K : Matrix ι ι ℝ} (hK : K.PosDef) : 0 < a ⬝ᵥ K *ᵥ a + b ⬝ᵥ K *ᵥ b := by
    rcases hab_ne with ha | hb
    · exact add_pos_of_pos_of_nonneg (by simpa using hK.dotProduct_mulVec_pos ha)
        (by simpa using hK.posSemidef.dotProduct_mulVec_nonneg b)
    · exact add_pos_of_nonneg_of_pos (by simpa using hK.posSemidef.dotProduct_mulVec_nonneg a)
        (by simpa using hK.dotProduct_mulVec_pos hb)
  nlinarith [hquad_rhs, hquad_lhs a, hquad_lhs b, pair_pos hP, pair_pos hQ]

/-- **Negative-definite diagonal-product Hurwitz criterion** (symmetry of `M` follows from
`(-M).PosDef`). -/
theorem isHurwitzStable_diagonal_mul_of_neg_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {d : ι → ℝ} (hM : (-M).PosDef) (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d * M).IsHurwitzStable := by
  have hMs : M.IsSymm := by
    have h := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
    simpa [Matrix.IsSymm, Matrix.transpose_neg] using h
  have hQ : (-(Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) * M +
      Mᵀ * Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)))).PosDef := by
    have hdiag : Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have htwo : -(1 * M + Mᵀ * 1) = (2 : ℝ) • (-M) := by
      rw [Matrix.one_mul, Matrix.mul_one, hMs.eq, smul_neg, two_smul, neg_add]
    rw [hdiag, htwo]; exact hM.smul zero_lt_two
  exact isHurwitzStable_diagonal_mul_of_posDef hd (fun _ ↦ zero_lt_one) hQ

/-- **MacArthur face-equilibrium Hurwitz stability theorem**. -/
theorem isHurwitzStable_lotkaVolterraJacobian_of_neg_posDef {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} (J : Finset ι) {x : ι → ℝ}
    (hxJ : ∀ i ∈ J, x i = 0) (hxS : ∀ i ∉ J, 0 < x i) (hgS : ∀ i ∉ J, r i + (C *ᵥ x) i = 0)
    (hgJ : ∀ i ∈ J, r i + (C *ᵥ x) i < 0)
    (hneg : (-(C.submatrix (Subtype.val : {i : ι // i ∉ J} → ι) Subtype.val)).PosDef) :
    (lotkaVolterraJacobian r C x).IsHurwitzStable := by
  rw [isHurwitzStable_lotkaVolterraJacobian_iff r C J hxJ hgS]
  exact ⟨hgJ, isHurwitzStable_diagonal_mul_of_neg_posDef hneg fun i ↦ hxS i.val i.property⟩

/-- **Local exponential stability at any Hurwitz-stable Lotka–Volterra equilibrium**. -/
theorem exists_ball_localExpDecay_lotkaVolterra_of_isHurwitzStable {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hx0 : lotkaVolterraField r C x = 0) (hJ : (lotkaVolterraJacobian r C x).IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → ι → ℝ, ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y (lotkaVolterraField r C (y t)) (Set.Ici 0) t) →
        ‖y 0 - x‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖y t - x‖ < ρ ∧
          ‖y t - x‖ ≤ K * Real.exp (-α * t) * ‖y 0 - x‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hρ hx0
    (hasFDerivAt_lotkaVolterraField r C x) hJ

/-- **Local exponential decay at a MacArthur-stable face equilibrium**. -/
theorem exists_ball_localExpDecay_lotkaVolterra_of_neg_posDef {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {C : Matrix ι ι ℝ} (J : Finset ι) {x : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hxJ : ∀ i ∈ J, x i = 0) (hxS : ∀ i ∉ J, 0 < x i) (hgS : ∀ i ∉ J, r i + (C *ᵥ x) i = 0)
    (hgJ : ∀ i ∈ J, r i + (C *ᵥ x) i < 0)
    (hneg : (-(C.submatrix (Subtype.val : {i : ι // i ∉ J} → ι)
      (Subtype.val : {i : ι // i ∉ J} → ι))).PosDef) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → ι → ℝ, ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y (lotkaVolterraField r C (y t)) (Set.Ici 0) t) →
        ‖y 0 - x‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖y t - x‖ < ρ ∧
          ‖y t - x‖ ≤ K * Real.exp (-α * t) * ‖y 0 - x‖ := by
  classical
  have hx0 : lotkaVolterraField r C x = 0 := (lotkaVolterraField_eq_zero_iff r C x).mpr fun i ↦
    if hi : i ∈ J then Or.inl (hxJ i hi) else Or.inr (hgS i hi)
  exact exists_ball_localExpDecay_lotkaVolterra_of_isHurwitzStable hρ hx0
    (isHurwitzStable_lotkaVolterraJacobian_of_neg_posDef J hxJ hxS hgS hgJ hneg)

/-- **Indirect Lyapunov local asymptotic stability at any Hurwitz-stable Lotka–Volterra
equilibrium** (`ODE.IsLocallyAsymptoticallyStable`). -/
theorem isLocallyAsymptoticallyStable_lotkaVolterraField_of_isHurwitzStable {ι : Type*}
    [Fintype ι] [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx0 : lotkaVolterraField r C x = 0) (hJ : (lotkaVolterraJacobian r C x).IsHurwitzStable) :
    ODE.IsLocallyAsymptoticallyStable (lotkaVolterraField r C) x :=
  PaperLib.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable hx0
    (hasFDerivAt_lotkaVolterraField r C x) hJ

/-- **MacArthur local asymptotic stability at a face equilibrium**. -/
theorem isLocallyAsymptoticallyStable_lotkaVolterraField_of_neg_posDef {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {C : Matrix ι ι ℝ} (J : Finset ι) {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0)
    (hxS : ∀ i ∉ J, 0 < x i) (hgS : ∀ i ∉ J, r i + (C *ᵥ x) i = 0)
    (hgJ : ∀ i ∈ J, r i + (C *ᵥ x) i < 0)
    (hneg : (-(C.submatrix (Subtype.val : {i : ι // i ∉ J} → ι)
      (Subtype.val : {i : ι // i ∉ J} → ι))).PosDef) :
    ODE.IsLocallyAsymptoticallyStable (lotkaVolterraField r C) x := by
  classical
  have hx0 : lotkaVolterraField r C x = 0 := (lotkaVolterraField_eq_zero_iff r C x).mpr fun i ↦
    if hi : i ∈ J then Or.inl (hxJ i hi) else Or.inr (hgS i hi)
  exact isLocallyAsymptoticallyStable_lotkaVolterraField_of_isHurwitzStable hx0
    (isHurwitzStable_lotkaVolterraJacobian_of_neg_posDef J hxJ hxS hgS hgJ hneg)

/-- **Indirect Lyapunov stability at any Hurwitz-stable Lotka–Volterra equilibrium**
(`ODE.IsLyapunovStable`). -/
theorem isLyapunovStable_lotkaVolterraField_of_isHurwitzStable {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx0 : lotkaVolterraField r C x = 0) (hJ : (lotkaVolterraJacobian r C x).IsHurwitzStable) :
    ODE.IsLyapunovStable (lotkaVolterraField r C) x :=
  (isLocallyAsymptoticallyStable_lotkaVolterraField_of_isHurwitzStable hx0 hJ).isLyapunovStable

/-- **MacArthur nonlinear Lyapunov stability corollary** (`ODE.IsLyapunovStable`). -/
theorem isLyapunovStable_lotkaVolterraField_of_neg_posDef {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {C : Matrix ι ι ℝ} (J : Finset ι) {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0)
    (hxS : ∀ i ∉ J, 0 < x i) (hgS : ∀ i ∉ J, r i + (C *ᵥ x) i = 0)
    (hgJ : ∀ i ∈ J, r i + (C *ᵥ x) i < 0)
    (hneg : (-(C.submatrix (Subtype.val : {i : ι // i ∉ J} → ι)
      (Subtype.val : {i : ι // i ∉ J} → ι))).PosDef) :
    ODE.IsLyapunovStable (lotkaVolterraField r C) x :=
  (isLocallyAsymptoticallyStable_lotkaVolterraField_of_neg_posDef J hxJ hxS hgS hgJ
    hneg).isLyapunovStable

private lemma locallyLipschitzOn_lotkaVolterraField {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (C : Matrix ι ι ℝ) (Ω : Set (ι → ℝ)) : LocallyLipschitzOn Ω (lotkaVolterraField r C) :=
  (contDiff_lotkaVolterraField r C (n := 1)).locallyLipschitz.locallyLipschitzOn

/-- **Local global forward existence, uniqueness, and exponential attractivity at a Hurwitz-stable
Lotka–Volterra equilibrium**: for every `ρ > 0` there exist `δ ∈ (0, ρ)`, `K ≥ 1`, and `α > 0`
such that every initial state `y₀` with `‖y₀ - x‖ < δ` admits a unique global forward ODE solution
`y` on `[0, ∞)` staying inside `Metric.ball x ρ`, decaying exponentially as
`‖y t - x‖ ≤ K * Real.exp (-α * t) * ‖y₀ - x‖`, and converging to `x` as `t → +∞`. -/
theorem exists_ball_globalForwardODESol_and_expDecay_lotkaVolterra_of_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hx0 : lotkaVolterraField r C x = 0)
    (hJ : (lotkaVolterraJacobian r C x).IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y₀ : ι → ℝ, ‖y₀ - x‖ < δ →
        ∃ y : ℝ → ι → ℝ, ODE.IsGlobalForwardODESol (lotkaVolterraField r C) Set.univ y₀ y ∧
          (∀ z : ℝ → ι → ℝ, ODE.IsGlobalForwardODESol (lotkaVolterraField r C) Set.univ y₀ z →
            Set.EqOn z y (Set.Ici 0)) ∧
          (∀ t ≥ (0 : ℝ), ‖y t - x‖ < ρ ∧
            ‖y t - x‖ ≤ K * Real.exp (-α * t) * ‖y₀ - x‖) ∧
          Tendsto y atTop (𝓝 x) := by
  obtain ⟨δ₁, hδ₁, K, hK, α, hα, hdec⟩ :=
    exists_ball_localExpDecay_lotkaVolterra_of_isHurwitzStable hρ hx0 hJ
  have hstab := isLyapunovStable_lotkaVolterraField_of_isHurwitzStable hx0 hJ
  obtain ⟨δ₂, hδ₂, hlyap⟩ := hstab.2 (ρ / 2) (half_pos hρ)
  let δ : ℝ := min δ₁ (min δ₂ (ρ / 2))
  have hδ_pos : 0 < δ := lt_min hδ₁.1 (lt_min hδ₂ (half_pos hρ))
  have hδ_lt_ρ : δ < ρ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  refine ⟨δ, ⟨hδ_pos, hδ_lt_ρ⟩, K, hK, α, hα, fun y₀ hy₀ ↦ ?_⟩
  have hy₀_lt₁ : ‖y₀ - x‖ < δ₁ := hy₀.trans_le (min_le_left _ _)
  have hy₀_lt₂ : ‖y₀ - x‖ < δ₂ := hy₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hy₀_mem : y₀ ∈ Metric.closedBall x (ρ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hy₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have htrap : ∀ T ≥ (0 : ℝ), ∀ y : ℝ → ι → ℝ,
      ODE.IsLocalForwardODESol (lotkaVolterraField r C) Set.univ y₀ T y →
      ∀ t ∈ Set.Icc 0 T, y t ∈ Metric.closedBall x (ρ / 2) := fun T hT y hy t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hlyap T hT y (by simpa [hy.apply_zero] using hy)
      (by simpa [hy.apply_zero] using hy₀_lt₂) t ht).le
  obtain ⟨y, hy, _, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_lotkaVolterraField r C Set.univ) (isCompact_closedBall x (ρ / 2))
    (Set.subset_univ _) hy₀_mem htrap
  have hbound : ∀ t ≥ (0 : ℝ), ‖y t - x‖ < ρ ∧
      ‖y t - x‖ ≤ K * Real.exp (-α * t) * ‖y₀ - x‖ := by
    have h0 := hdec y hy.continuousOn (fun t ht ↦ hy.hasDerivWithinAt ht)
      (by simpa [hy.apply_zero] using hy₀_lt₁)
    simpa [hy.apply_zero] using h0
  have htend : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖y₀ - x‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hbound t ht).2
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖y₀ - x‖
  exact ⟨y, hy, huniq, hbound, htend⟩

end LyapunovStabilityCriteria

section InstabilityCriteria

/-- **Extinct-species coordinate eigenvector of `(lotkaVolterraJacobian r C x)ᵀ`**. -/
theorem transpose_lotkaVolterraJacobian_mulVec_single_of_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (r : ι → ℝ) (C : Matrix ι ι ℝ) {x : ι → ℝ} {i : ι} (hxi : x i = 0) :
    (lotkaVolterraJacobian r C x)ᵀ *ᵥ Pi.single i (1 : ℝ) =
      (r i + (C *ᵥ x) i) • Pi.single i (1 : ℝ) := by
  ext j; by_cases hij : i = j
  · subst hij; simp [lotkaVolterraJacobian_apply, hxi]
  · simp [lotkaVolterraJacobian_apply, hxi, hij]

/-- **Right eigenvector for an extinct species**. -/
theorem exists_rightEigenvector_lotkaVolterraJacobian_of_extinct {ι : Type*} [Fintype ι]
    [DecidableEq ι] (r : ι → ℝ) (C : Matrix ι ι ℝ) {x : ι → ℝ} {i : ι} (hxi : x i = 0) :
    ∃ v : ι → ℝ, v ≠ 0 ∧
      (lotkaVolterraJacobian r C x) *ᵥ v = (r i + (C *ᵥ x) i) • v := by
  let J := lotkaVolterraJacobian r C x; let lam : ℝ := r i + (C *ᵥ x) i
  have hsingle_ne : (Pi.single i (1 : ℝ) : ι → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h i; simp at h0
  have hdetT : (Matrix.scalar ι lam - Jᵀ).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨Pi.single i 1, hsingle_ne, ?_⟩
    rw [Matrix.sub_mulVec, transpose_lotkaVolterraJacobian_mulVec_single_of_eq_zero r C hxi]
    ext j; by_cases hij : j = i <;> simp [Matrix.scalar_apply, hij, lam]
  have hdet : (Matrix.scalar ι lam - J).det = 0 := by
    rw [← Matrix.eval_charpoly J, ← Matrix.charpoly_transpose J, Matrix.eval_charpoly]; exact hdetT
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact ⟨v, hv_ne, by
    simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm, lam] using hv_eq⟩

private lemma not_isHurwitzStable_of_exists_pos_eigenvalue {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} {lam : ℝ} {v : ι → ℝ} (hlam : 0 < lam) (hv : v ≠ 0)
    (hmv : M *ᵥ v = lam • v) : ¬ M.IsHurwitzStable := by
  intro hM; rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hM
  let vc : ι → ℂ := fun j ↦ (v j : ℂ)
  have hvc : vc ≠ 0 := fun h ↦ hv (funext fun j ↦ Complex.ofReal_injective (congrFun h j))
  have hmvc : (M.map (algebraMap ℝ ℂ)) *ᵥ vc = (lam : ℂ) • vc := by
    ext j; simpa [vc, Matrix.mulVec, dotProduct, Complex.coe_algebraMap] using
      congrArg (fun t : ℝ ↦ (t : ℂ)) (congrFun hmv j)
  have hre := hM (lam : ℂ) vc hvc hmvc; rw [Complex.ofReal_re] at hre; linarith

private lemma aeval_charpoly_eq_zero_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {lam : ℝ} {v : ι → ℝ} (hv : v ≠ 0) (hmv : M *ᵥ v = lam • v) :
    aeval (lam : ℂ) M.charpoly = 0 := by
  have hdet : (Matrix.scalar ι lam - M).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, hmv]
  have heval : M.charpoly.eval lam = 0 := by rwa [Matrix.eval_charpoly]
  change aeval (algebraMap ℝ ℂ lam) M.charpoly = 0
  rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id, heval, map_zero]

/-- **First-instability criterion for Lotka–Volterra systems**: if `lotkaVolterraJacobian r C x`
admits a positive real eigenvalue `lam > 0`, then it is not Hurwitz stable and `x` is not Lyapunov
stable (`ODE.IsLyapunovStable`). -/
theorem not_isHurwitzStable_and_not_isLyapunovStable_of_exists_pos_eigenvalue {ι : Type*}
    [Fintype ι] [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ}
    {lam : ℝ} {v : ι → ℝ} (hlam : 0 < lam) (hv : v ≠ 0)
    (hmv : (lotkaVolterraJacobian r C x) *ᵥ v = lam • v) :
    ¬ (lotkaVolterraJacobian r C x).IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (lotkaVolterraField r C) x :=
  ⟨not_isHurwitzStable_of_exists_pos_eigenvalue hlam hv hmv, fun hstab ↦
    PaperLib.ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_re_pos hstab.apply_eq_zero
      (contDiff_lotkaVolterraField r C (n := 1)).contDiffAt
      (hasFDerivAt_lotkaVolterraField r C x)
      ⟨(lam : ℂ), aeval_charpoly_eq_zero_of_mulVec_eq_smul hv hmv, by simpa using hlam⟩ hstab⟩

private lemma not_linearizedLyapunovStable_of_exists_pos_eigenvalue {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {lam : ℝ} {v : ι → ℝ} (x : ι → ℝ) (hlam : 0 < lam)
    (hv : v ≠ 0) (hmv : M *ᵥ v = lam • v) :
    ∀ t₀ : ℝ, ∀ {δ : ℝ}, 0 < δ →
      ∃ y : ℝ → ι → ℝ,
        ODE.IsLinearSol (LinearMap.toContinuousLinearMap M.mulVecLin)
          (fun _ ↦ -(LinearMap.toContinuousLinearMap M.mulVecLin x)) y ∧
        ‖y t₀ - x‖ < δ ∧ ∃ t ≥ t₀, 1 ≤ ‖y t - x‖ := by
  let A : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
  have hx : ODE.IsLinearSol A (fun _ ↦ -(A x)) (fun _ ↦ x) :=
    ODE.isLinearSol_iff.mpr fun t ↦ by simpa [add_neg_cancel] using hasDerivAt_const t x
  intro t₀ δ hδ
  exact ODE.not_lyapunov_stable_at_of_exists_pos_eigenvalue hx ⟨lam, v, hlam, hv, hmv⟩ t₀ hδ

/-- **Linearized instability at an extinct invading species**. -/
theorem not_linearizedLyapunovStable_of_extinct_pos_growth {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ} {i : ι}
    (hxi : x i = 0) (hgi : 0 < r i + (C *ᵥ x) i) :
    ∀ t₀ : ℝ, ∀ {δ : ℝ}, 0 < δ →
      ∃ y : ℝ → ι → ℝ,
        ODE.IsLinearSol
          (LinearMap.toContinuousLinearMap (lotkaVolterraJacobian r C x).mulVecLin)
          (fun _ ↦ -(LinearMap.toContinuousLinearMap (lotkaVolterraJacobian r C x).mulVecLin x))
          y ∧ ‖y t₀ - x‖ < δ ∧ ∃ t ≥ t₀, 1 ≤ ‖y t - x‖ := by
  obtain ⟨v, hv, hmv⟩ := exists_rightEigenvector_lotkaVolterraJacobian_of_extinct r C hxi
  exact not_linearizedLyapunovStable_of_exists_pos_eigenvalue x hgi hv hmv

/-- **Nonlinear Lyapunov instability at an extinct invading species** (`ODE.IsLyapunovStable`). -/
theorem not_isLyapunovStable_lotkaVolterraField_of_extinct_pos_growth {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ} {i : ι}
    (hxi : x i = 0) (hgi : 0 < r i + (C *ᵥ x) i) :
    ¬ ODE.IsLyapunovStable (lotkaVolterraField r C) x := by
  classical
  obtain ⟨v, hv, hmv⟩ := exists_rightEigenvector_lotkaVolterraJacobian_of_extinct r C hxi
  exact (not_isHurwitzStable_and_not_isLyapunovStable_of_exists_pos_eigenvalue hgi hv hmv).2

/-- **Instability at an extinct invading species with positive net growth**. -/
theorem not_isHurwitzStable_and_not_lyapunovStable_of_extinct_pos_growth
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ}
    {i : ι} (hxi : x i = 0) (hgi : 0 < r i + (C *ᵥ x) i) :
    ¬ (lotkaVolterraJacobian r C x).IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (lotkaVolterraField r C) x := by
  obtain ⟨v, hv, hmv⟩ := exists_rightEigenvector_lotkaVolterraJacobian_of_extinct r C hxi
  exact not_isHurwitzStable_and_not_isLyapunovStable_of_exists_pos_eigenvalue hgi hv hmv

private lemma diag_sqrt_mul_diag_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (x i)) * Matrix.diagonal (fun i ↦ Real.sqrt (x i)) =
      Matrix.diagonal x := by
  ext i j
  by_cases hij : i = j <;> [(subst hij; simp [Real.mul_self_sqrt (hx _).le]); simp [hij]]

private lemma diag_sqrt_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (x i)) *
      Matrix.diagonal (fun i ↦ (Real.sqrt (x i))⁻¹) = 1 := by
  ext i j
  by_cases hij : i = j <;> [(subst hij; simp [(Real.sqrt_pos.mpr (hx _)).ne']); simp [hij]]

private lemma diag_inv_mul_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) :
    Matrix.diagonal (fun i ↦ (Real.sqrt (x i))⁻¹) *
      Matrix.diagonal (fun i ↦ Real.sqrt (x i)) = 1 := by
  ext i j
  by_cases hij : i = j <;> [(subst hij; simp [(Real.sqrt_pos.mpr (hx _)).ne']); simp [hij]]

private lemma exists_pos_eigenvalue_diag_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} {x : ι → ℝ} (hC : C.IsSymm) (hx : ∀ i, 0 < x i)
    (hu : ∃ u : ι → ℝ, 0 < u ⬝ᵥ C *ᵥ u) :
    let S := Matrix.diagonal fun i ↦ Real.sqrt (x i)
    let H := S * C * S
    ∃ hH : H.IsHermitian, ∃ k : ι, 0 < hH.eigenvalues k := by
  intro S H; let Sinv := Matrix.diagonal fun i ↦ (Real.sqrt (x i))⁻¹
  have hH_symm : H.IsSymm := by
    dsimp only [Matrix.IsSymm, H]; rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, hC.eq, Matrix.mul_assoc]
  have hH_herm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH_symm
  obtain ⟨u, hu_pos⟩ := hu; let w : ι → ℝ := Sinv *ᵥ u
  have hSw : S *ᵥ w = u := by
    dsimp only [w, S, Sinv]; rw [Matrix.mulVec_mulVec, diag_sqrt_mul_inv hx, Matrix.one_mulVec]
  have hw_pos : 0 < w ⬝ᵥ H *ᵥ w := by
    have heq : w ⬝ᵥ H *ᵥ w = u ⬝ᵥ C *ᵥ u := calc
      w ⬝ᵥ (S * C * S) *ᵥ w = w ⬝ᵥ S *ᵥ (C *ᵥ (S *ᵥ w)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (w ᵥ* S) ⬝ᵥ (C *ᵥ (S *ᵥ w)) := Matrix.dotProduct_mulVec _ _ _
      _ = (Sᵀ *ᵥ w) ⬝ᵥ (C *ᵥ (S *ᵥ w)) := by rw [Matrix.mulVec_transpose]
      _ = (S *ᵥ w) ⬝ᵥ (C *ᵥ (S *ᵥ w)) := by dsimp only [S]; rw [Matrix.diagonal_transpose]
      _ = u ⬝ᵥ C *ᵥ u := by rw [hSw]
    rwa [heq]
  refine ⟨hH_herm, ?_⟩; by_contra hle; push Not at hle
  have hspec : -H = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hH_herm.eigenvectorUnitary
      (Matrix.diagonal fun k ↦ -hH_herm.eigenvalues k) := by
    conv_lhs => rw [hH_herm.spectral_theorem]
    rw [← map_neg, Matrix.diagonal_neg]
    simp [RCLike.ofReal_real_eq_id]
  have hneg_psd : (-H).PosSemidef := by
    rw [hspec]; exact (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff).mpr
      (Matrix.posSemidef_diagonal_iff.mpr fun k ↦ neg_nonneg.mpr (hle k))
  have hnonneg : 0 ≤ w ⬝ᵥ (-H) *ᵥ w := by simpa using hneg_psd.dotProduct_mulVec_nonneg w
  rw [Matrix.neg_mulVec, dotProduct_neg] at hnonneg; linarith

/-- **Positive-eigenvalue instability when `-C` fails positive semidefiniteness**. -/
theorem exists_pos_eigenvalue_of_not_posSemidef_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} {x : ι → ℝ} (hC : C.IsSymm) (hx : ∀ i, 0 < x i)
    (hu : ∃ u : ι → ℝ, 0 < u ⬝ᵥ C *ᵥ u) :
    ∃ (lam : ℝ) (v : ι → ℝ), 0 < lam ∧ v ≠ 0 ∧ (Matrix.diagonal x * C) *ᵥ v = lam • v := by
  let S := Matrix.diagonal fun i ↦ Real.sqrt (x i)
  let Sinv := Matrix.diagonal fun i ↦ (Real.sqrt (x i))⁻¹; let H := S * C * S
  obtain ⟨hH, k₀, hk₀⟩ := exists_pos_eigenvalue_diag_conj hC hx hu
  let e₀ : ι → ℝ := ⇑(hH.eigenvectorBasis k₀)
  have he₀_ne : e₀ ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero k₀)
  let v : ι → ℝ := S *ᵥ e₀
  have hv_ne : v ≠ 0 := fun h ↦ by
    apply he₀_ne; have hmul := congrArg (Sinv *ᵥ ·) h; dsimp only [v, S, Sinv] at hmul
    rwa [Matrix.mulVec_mulVec, diag_inv_mul_sqrt hx, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  have hmv : (Matrix.diagonal x * C) *ᵥ v = (hH.eigenvalues k₀) • v := calc
    (Matrix.diagonal x * C) *ᵥ (S *ᵥ e₀)
        = (S * S * C) *ᵥ (S *ᵥ e₀) := by rw [diag_sqrt_mul_diag_sqrt hx]
    _ = S *ᵥ (H *ᵥ e₀) := by
        dsimp only [H]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
    _ = S *ᵥ ((hH.eigenvalues k₀) • e₀) := by rw [hH.mulVec_eigenvectorBasis k₀]
    _ = (hH.eigenvalues k₀) • v := by rw [Matrix.mulVec_smul]
  exact ⟨hH.eigenvalues k₀, v, hk₀, hv_ne, hmv⟩

private lemma lotkaVolterraJacobian_eq_diagonal_mul_of_pos_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx0 : lotkaVolterraField r C x = 0) (hx : ∀ i, 0 < x i) :
    lotkaVolterraJacobian r C x = Matrix.diagonal x * C := by
  have hg : r + C *ᵥ x = 0 := by
    ext i; exact ((lotkaVolterraField_eq_zero_iff r C x).mp hx0 i).resolve_left (hx i).ne'
  rw [lotkaVolterraJacobian_def, hg]; simp

/-- **Linearized instability at an interior equilibrium failing negative semidefiniteness**. -/
theorem not_linearizedLyapunovStable_of_not_posSemidef_neg {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx0 : lotkaVolterraField r C x = 0) (hC : C.IsSymm) (hx : ∀ i, 0 < x i)
    (hu : ∃ u : ι → ℝ, 0 < u ⬝ᵥ C *ᵥ u) :
    ∀ t₀ : ℝ, ∀ {δ : ℝ}, 0 < δ →
      ∃ y : ℝ → ι → ℝ,
        ODE.IsLinearSol
          (LinearMap.toContinuousLinearMap (lotkaVolterraJacobian r C x).mulVecLin)
          (fun _ ↦ -(LinearMap.toContinuousLinearMap (lotkaVolterraJacobian r C x).mulVecLin x))
          y ∧ ‖y t₀ - x‖ < δ ∧ ∃ t ≥ t₀, 1 ≤ ‖y t - x‖ := by
  obtain ⟨lam, v, hlam, hv, hmv⟩ := exists_pos_eigenvalue_of_not_posSemidef_neg hC hx hu
  rw [← lotkaVolterraJacobian_eq_diagonal_mul_of_pos_eq hx0 hx] at hmv
  exact not_linearizedLyapunovStable_of_exists_pos_eigenvalue x hlam hv hmv

/-- **Nonlinear Lyapunov instability at an interior symmetric equilibrium failing negative
semidefiniteness** (`ODE.IsLyapunovStable`). -/
theorem not_isLyapunovStable_lotkaVolterraField_of_not_posSemidef_neg {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx0 : lotkaVolterraField r C x = 0) (hC : C.IsSymm) (hx : ∀ i, 0 < x i)
    (hu : ∃ u : ι → ℝ, 0 < u ⬝ᵥ C *ᵥ u) :
    ¬ ODE.IsLyapunovStable (lotkaVolterraField r C) x := by
  classical
  obtain ⟨lam, v, hlam, hv, hmv⟩ := exists_pos_eigenvalue_of_not_posSemidef_neg hC hx hu
  rw [← lotkaVolterraJacobian_eq_diagonal_mul_of_pos_eq hx0 hx] at hmv
  exact (not_isHurwitzStable_and_not_isLyapunovStable_of_exists_pos_eigenvalue hlam hv hmv).2

/-- **MacArthur instability theorem for interior symmetric equilibria failing negative
semidefiniteness**. -/
theorem not_isHurwitzStable_and_not_lyapunovStable_of_not_posSemidef_neg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ} {C : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx0 : lotkaVolterraField r C x = 0) (hC : C.IsSymm) (hx : ∀ i, 0 < x i)
    (hu : ∃ u : ι → ℝ, 0 < u ⬝ᵥ C *ᵥ u) :
    ¬ (lotkaVolterraJacobian r C x).IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (lotkaVolterraField r C) x := by
  obtain ⟨lam, v, hlam, hv, hmv⟩ := exists_pos_eigenvalue_of_not_posSemidef_neg hC hx hu
  rw [← lotkaVolterraJacobian_eq_diagonal_mul_of_pos_eq hx0 hx] at hmv
  exact not_isHurwitzStable_and_not_isLyapunovStable_of_exists_pos_eigenvalue hlam hv hmv

end InstabilityCriteria

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma neg_two_neg_one_posDef :
    (-(Matrix.of ![![(-2 : ℝ), -1], ![-1, -2]])).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hq : star u ⬝ᵥ (-(Matrix.of ![![(-2 : ℝ), -1], ![-1, -2]])) *ᵥ u =
        (u 0 + u 1) ^ 2 + u 0 ^ 2 + u 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    by_contra hle; rw [hq] at hle
    have h0 : u 0 = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 0), sq_nonneg (u 1)])
    have h1 : u 1 = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 0), sq_nonneg (u 1)])
    exact hu (by ext i; fin_cases i <;> simp [h0, h1])

private lemma neg_finThree_comp_posDef :
    (-(Matrix.of ![![(-2 : ℝ), -1, -1], ![-1, -2, -1], ![-1, -1, -2]])).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hq :
        star u ⬝ᵥ (-(Matrix.of ![![(-2 : ℝ), -1, -1], ![-1, -2, -1], ![-1, -1, -2]])) *ᵥ u =
          (u 0 + u 1 + u 2) ^ 2 + u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    by_contra hle; rw [hq] at hle
    have hs : u 0 ^ 2 = 0 ∧ u 1 ^ 2 = 0 ∧ u 2 ^ 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg (u 0 + u 1 + u 2), sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    exact hu (by ext i; fin_cases i <;> simp [sq_eq_zero_iff.mp hs.1, sq_eq_zero_iff.mp hs.2.1,
      sq_eq_zero_iff.mp hs.2.2])

/-- **Interior MacArthur stability witness (`Fin 2`)**. -/
private theorem lotkaVolterra_macArthur_stable_finTwo_witness :
    let r : Fin 2 → ℝ := ![4, 5]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, -1], ![-1, -2]]
    let x : Fin 2 → ℝ := ![1, 2]
    C.IsSymm ∧ IsLotkaVolterraEquilibrium r C x ∧
      (∀ i, 0 < x i) ∧ (-C).PosDef ∧
      (lotkaVolterraJacobian r C x).IsHurwitzStable ∧
      ODE.IsLyapunovStable (lotkaVolterraField r C) x := by
  intro r C x
  have hC : C.IsSymm := by rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hg : ∀ i, r i + (C *ᵥ x) i = 0 := fun i ↦ by
    fin_cases i <;> norm_num [r, C, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx0 : IsLotkaVolterraEquilibrium r C x :=
    (lotkaVolterraField_eq_zero_iff r C x).mpr fun i ↦ Or.inr (hg i)
  have hJ : (lotkaVolterraJacobian r C x).IsHurwitzStable :=
    isHurwitzStable_lotkaVolterraJacobian_of_neg_posDef (∅ : Finset (Fin 2))
      (fun _ hi ↦ (Finset.notMem_empty _ hi).elim) (fun i _ ↦ hx_pos i) (fun i _ ↦ hg i)
      (fun _ hi ↦ (Finset.notMem_empty _ hi).elim)
      (neg_two_neg_one_posDef.submatrix Subtype.val_injective)
  exact ⟨hC, hx0, hx_pos, neg_two_neg_one_posDef, hJ,
    isLyapunovStable_lotkaVolterraField_of_isHurwitzStable hx0 hJ⟩

/-- **Boundary/face equilibrium witness (`Fin 3`)**. -/
private theorem lotkaVolterra_faceEquilibrium_finThree_witness :
    let r : Fin 3 → ℝ := ![4, 5, 2]
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-2, -1, -1], ![-1, -2, -1], ![-1, -1, -2]]
    let x : Fin 3 → ℝ := ![1, 2, 0]
    IsLotkaVolterraEquilibrium r C x ∧
      (lotkaVolterraJacobian r C x).IsHurwitzStable ∧
      ODE.IsLyapunovStable (lotkaVolterraField r C) x := by
  intro r C x; let J : Finset (Fin 3) := {2}
  have hxJ : ∀ i ∈ J, x i = 0 := fun i hi ↦ by
    rcases Finset.mem_singleton.mp hi with rfl; norm_num [x]
  have hxS : ∀ i ∉ J, 0 < x i := fun i hi ↦ by
    fin_cases i <;> [norm_num [x]; norm_num [x]; exact (hi (by dsimp only [J]; decide)).elim]
  have hgS : ∀ i ∉ J, r i + (C *ᵥ x) i = 0 := fun i hi ↦ by
    fin_cases i <;> [norm_num [r, C, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three];
      norm_num [r, C, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three];
      exact (hi (by dsimp only [J]; decide)).elim]
  have hgJ : ∀ i ∈ J, r i + (C *ᵥ x) i < 0 := fun i hi ↦ by
    rcases Finset.mem_singleton.mp hi with rfl
    norm_num [r, C, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hx0 : IsLotkaVolterraEquilibrium r C x := (lotkaVolterraField_eq_zero_iff r C x).mpr fun i ↦
    if hi : i ∈ J then Or.inl (hxJ i hi) else Or.inr (hgS i hi)
  have hJ : (lotkaVolterraJacobian r C x).IsHurwitzStable :=
    isHurwitzStable_lotkaVolterraJacobian_of_neg_posDef J hxJ hxS hgS hgJ
      (neg_finThree_comp_posDef.submatrix Subtype.val_injective)
  exact ⟨hx0, hJ, isLyapunovStable_lotkaVolterraField_of_isHurwitzStable hx0 hJ⟩

/-- **Extinct positive-growth instability sharpness witness (`Fin 3`)**. -/
private theorem lotkaVolterra_extinct_posGrowth_unstable_finThree_witness :
    let r : Fin 3 → ℝ := ![4, 5, 4]
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-2, -1, -1], ![-1, -2, -1], ![-1, -1, -2]]
    let x : Fin 3 → ℝ := ![1, 2, 0]
    IsLotkaVolterraEquilibrium r C x ∧
      ¬ (lotkaVolterraJacobian r C x).IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (lotkaVolterraField r C) x := by
  intro r C x; have hx2 : x 2 = 0 := by norm_num [x]
  have h2_pos : 0 < r 2 + (C *ᵥ x) 2 := by
    norm_num [r, C, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hx0 : IsLotkaVolterraEquilibrium r C x :=
    (lotkaVolterraField_eq_zero_iff r C x).mpr fun i ↦ by
      fin_cases i <;> first | exact Or.inl hx2 | exact Or.inr (by
        norm_num [r, C, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  exact ⟨hx0, not_isHurwitzStable_and_not_lyapunovStable_of_extinct_pos_growth hx2 h2_pos⟩

/-- **Positive-quadratic-form instability witness (`Fin 2`)**. -/
private theorem lotkaVolterra_posQuadForm_unstable_finTwo_witness :
    let r : Fin 2 → ℝ := ![-1, -1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 2], ![2, -1]]
    let x : Fin 2 → ℝ := ![1, 1]
    C.IsSymm ∧ IsLotkaVolterraEquilibrium r C x ∧
      ¬ (lotkaVolterraJacobian r C x).IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (lotkaVolterraField r C) x := by
  intro r C x
  have hC : C.IsSymm := by rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx0 : IsLotkaVolterraEquilibrium r C x :=
    (lotkaVolterraField_eq_zero_iff r C x).mpr fun i ↦ Or.inr (by
      fin_cases i <;> norm_num [r, C, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hu : ∃ u : Fin 2 → ℝ, 0 < u ⬝ᵥ C *ᵥ u := ⟨![1, 1], by
    norm_num [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  exact ⟨hC, hx0, not_isHurwitzStable_and_not_lyapunovStable_of_not_posSemidef_neg hx0 hC hx_pos hu⟩

end Witnesses

end PaperLib.Dynamics
