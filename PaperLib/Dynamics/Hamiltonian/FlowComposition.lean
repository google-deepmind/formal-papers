/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import PaperLib.Dynamics.Hamiltonian.CanonicalTransform
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Hamiltonian Flows, Symplectic Volume Preservation, and Flow Composition

Foundational results for Hamiltonian dynamics on Euclidean phase space `V × V` with the standard
symplectic form `TauCeti.stdSymplecticForm`,
$\omega_0((q_1, p_1), (q_2, p_2)) = \langle q_1, p_2 \rangle - \langle p_1, q_2 \rangle$.
All theorems are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.Hamiltonian.symplecticJ`: canonical Poisson operator
  $\mathbf{J}(q, p) = (p, -q)$.
* `PaperLib.Dynamics.Hamiltonian.phaseGrad`: phase-space gradient $\nabla H$ on $V \times V$.
* `PaperLib.Dynamics.Hamiltonian.hamiltonianGradField`: Hamiltonian vector field
  $\mathbf{J}\nabla H$.
* `PaperLib.Dynamics.Hamiltonian.IsSymplecticLinearMap`,
  `PaperLib.Dynamics.Hamiltonian.IsSymplecticMap`: symplectic linear and differentiable maps on
  $V \times V$.
* `PaperLib.Dynamics.Hamiltonian.IsAutonomousHamiltonianFlow`: exact autonomous Hamiltonian flow
  $\frac{\mathrm{d}}{\mathrm{d}t}\phi_t(x) = \mathbf{J}\nabla H(\phi_t(x))$ with
  $\phi_0 = \mathrm{id}$.
* `PaperLib.Dynamics.Hamiltonian.IsExactHamiltonianFlow`,
  `PaperLib.Dynamics.Hamiltonian.compFlow`, `PaperLib.Dynamics.Hamiltonian.composedHamiltonian`:
  exact time-dependent Hamiltonian flows, pointwise flow composition, and composed Hamiltonian.

## Main results

* `PaperLib.Dynamics.Hamiltonian.hamiltonianGradField_eq_hamiltonianVectorField`: unconditional
  identification $\mathbf{J}\nabla H = \omega_0.\mathrm{hamiltonianVectorField}\,H$.
* `PaperLib.Dynamics.Hamiltonian.isSymplecticLinearMap_iff_toMatrix_mem_symplecticGroup`,
  `PaperLib.Dynamics.Hamiltonian.det_eq_one_of_isSymplecticLinearMap`: bridge to
  `Matrix.symplecticGroup` and $\det A = 1$.
* `PaperLib.Dynamics.Hamiltonian.addHaar_image_of_isSymplecticLinearMap`,
  `PaperLib.Dynamics.Hamiltonian.addHaar_image_of_isSymplecticMap`,
  `PaperLib.Dynamics.Hamiltonian.measurePreserving_of_isSymplecticMap`: linear and nonlinear
  Liouville volume preservation.
* `PaperLib.Dynamics.Hamiltonian.IsAutonomousHamiltonianFlow.energy_conserved`,
  `PaperLib.Dynamics.Hamiltonian.isAutonomousHamiltonianFlow_of_lipschitz`: energy conservation and
  global Lipschitz flow existence.
* `PaperLib.Dynamics.Hamiltonian.isSymplecticMap_of_contDiff_hamiltonian_flow`: Poincaré's
  symplecticity theorem for $C^2$ Hamiltonian flows.
* `PaperLib.Dynamics.Hamiltonian.isExactHamiltonianFlow_compFlow`,
  `PaperLib.Dynamics.Hamiltonian.isExactHamiltonianFlow_compFlow_of_contDiff2_ode`: Polterovich's
  flow composition formula.
* `PaperLib.Dynamics.Hamiltonian.eq_add_const_of_isExactHamiltonianFlow_eq`: uniqueness of the
  generating Hamiltonian up to a time-dependent spatial constant.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Graduate Texts in Mathematics 60,
  Springer, 1989 (doi:10.1007/978-1-4757-2063-1).
* H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994
  (doi:10.1007/978-3-0348-8540-9).
* L. Polterovich, *The Geometry of the Group of Symplectic Diffeomorphisms*, Lectures in
  Mathematics ETH Zürich, Birkhäuser, 2001 (Proposition 1.4.D).
* E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration*, Springer Series in
  Computational Mathematics 31, Springer, 2002 (doi:10.1007/978-3-662-05018-7).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017 (doi:10.1093/oso/9780198794899.001.0001).
-/

public section
noncomputable section

namespace PaperLib.Dynamics.Hamiltonian

open ContinuousLinearMap InnerProductSpace MeasureTheory TauCeti
open scoped ContDiff Gradient InnerProductSpace

/-! ### 1. Canonical Skew-Symmetric Poisson Operator $\mathbf{J}$ -/

section SymplecticJ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The canonical skew-symmetric continuous linear equivalence
$\mathbf{J} : V \times V \simeq_L V \times V$ given by $\mathbf{J}(q, p) = (p, -q)$. -/
def symplecticJ : (V × V) ≃L[ℝ] (V × V) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((snd ℝ V V).prod (-fst ℝ V V))
    ((-snd ℝ V V).prod (fst ℝ V V))
    (by ext x <;> simp)
    (by ext x <;> simp)

theorem symplecticJ_def :
    (symplecticJ (V := V)).toContinuousLinearMap = (snd ℝ V V).prod (-fst ℝ V V) := by rfl

@[simp, grind =]
theorem symplecticJ_apply (x : V × V) : symplecticJ x = (x.2, -x.1) := by rfl

@[simp, grind =]
theorem symplecticJ_symm_apply (x : V × V) : symplecticJ.symm x = (-x.2, x.1) := by rfl

@[simp, grind =]
theorem coe_symplecticJ_apply (x : V × V) :
    (symplecticJ (V := V) : (V × V) →L[ℝ] (V × V)) x = (x.2, -x.1) := by rfl

/-- $\mathbf{J}$ is the negative of the standard product almost complex structure $J_0$. -/
theorem symplecticJ_eq_neg_product (x : V × V) :
    symplecticJ x = -AlmostComplexStructure.product V x := by ext <;> simp

/-- Pointwise identity $\mathbf{J}(\mathbf{J}(x)) = -x$ on $V \times V$. -/
@[grind =]
theorem symplecticJ_symplecticJ (x : V × V) : symplecticJ (symplecticJ x) = -x := by ext <;> simp

/-- Operator identity $\mathbf{J} \circ \mathbf{J} = -\mathrm{id}$ on $V \times V$. -/
theorem symplecticJ_comp_self :
    (symplecticJ (V := V) : (V × V) →L[ℝ] (V × V)).comp
      (symplecticJ (V := V) : (V × V) →L[ℝ] (V × V)) = -ContinuousLinearMap.id ℝ (V × V) := by
  ext x <;> simp

/-- $\omega_0(u, w) = \langle u_1, (\mathbf{J} w)_1 \rangle +
\langle u_2, (\mathbf{J} w)_2 \rangle$. -/
theorem stdSymplecticForm_eq_inner_symplecticJ (u w : V × V) :
    stdSymplecticForm u w = ⟪u.1, (symplecticJ w).1⟫_ℝ + ⟪u.2, (symplecticJ w).2⟫_ℝ := by
  simp [inner_neg_right, sub_eq_add_neg]

/-- Skew-symmetry: $\langle (\mathbf{J} u)_1, w_1 \rangle + \langle (\mathbf{J} u)_2, w_2 \rangle
= -\omega_0(u, w)$. -/
theorem inner_symplecticJ_left (u w : V × V) :
    ⟪(symplecticJ u).1, w.1⟫_ℝ + ⟪(symplecticJ u).2, w.2⟫_ℝ = -stdSymplecticForm u w := by
  simp [inner_neg_left, sub_eq_add_neg]

/-- Every vector $x \in V \times V$ is orthogonal to $\mathbf{J} x$. -/
theorem inner_symplecticJ_self (x : V × V) :
    ⟪x.1, (symplecticJ x).1⟫_ℝ + ⟪x.2, (symplecticJ x).2⟫_ℝ = 0 := by
  rw [← stdSymplecticForm_eq_inner_symplecticJ, SymplecticForm.self_eq_zero]

/-- Invariance of $\omega_0$ under $\mathbf{J}$:
$\omega_0(\mathbf{J} u, \mathbf{J} w) = \omega_0(u, w)$. -/
theorem stdSymplecticForm_symplecticJ (u w : V × V) :
    stdSymplecticForm (symplecticJ u) (symplecticJ w) = stdSymplecticForm u w := by
  simp [sub_eq_add_neg, add_comm]

end SymplecticJ

/-! ### 2. Phase-Space Gradient and Hamiltonian Vector Field -/

section PhaseGradient

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The phase-space gradient $\nabla H(x) = (\nabla_q H(x), \nabla_p H(x)) \in V \times V$ of a
Hamiltonian $H : V \times V \to \mathbb{R}$ with respect to the componentwise inner product on
$V \times V$. -/
def phaseGrad (H : V × V → ℝ) (x : V × V) : V × V :=
  ((toDual ℝ V).symm ((fderiv ℝ H x).comp (inl ℝ V V)),
   (toDual ℝ V).symm ((fderiv ℝ H x).comp (inr ℝ V V)))

theorem phaseGrad_def (H : V × V → ℝ) (x : V × V) :
    phaseGrad H x =
      ((toDual ℝ V).symm ((fderiv ℝ H x).comp (inl ℝ V V)),
       (toDual ℝ V).symm ((fderiv ℝ H x).comp (inr ℝ V V))) := by rfl

/-- Pairing `phaseGrad H x` with $v = (v_1, v_2)$ recovers the Fréchet derivative $dH(x) v$. -/
@[simp]
theorem inner_phaseGrad_eq_fderiv (H : V × V → ℝ) (x v : V × V) :
    ⟪(phaseGrad H x).1, v.1⟫_ℝ + ⟪(phaseGrad H x).2, v.2⟫_ℝ = fderiv ℝ H x v := by
  have h1 : ⟪(phaseGrad H x).1, v.1⟫_ℝ = fderiv ℝ H x (v.1, 0) := by
    change toDual ℝ V (phaseGrad H x).1 v.1 = _; simp [phaseGrad_def]
  have h2 : ⟪(phaseGrad H x).2, v.2⟫_ℝ = fderiv ℝ H x (0, v.2) := by
    change toDual ℝ V (phaseGrad H x).2 v.2 = _; simp [phaseGrad_def]
  rw [h1, h2, ← map_add]; simp

/-- At any differentiability point $x = (q, p)$, `phaseGrad H x` equals the pair of partial
gradients $(\nabla_q H(q, p), \nabla_p H(q, p))$. -/
theorem phaseGrad_eq_partial_gradients {H : V × V → ℝ} {x : V × V}
    (hH : DifferentiableAt ℝ H x) :
    phaseGrad H x = (∇ (fun q ↦ H (q, x.2)) x.1, ∇ (fun p ↦ H (x.1, p)) x.2) := by
  have hq : HasFDerivAt (fun q ↦ H (q, x.2)) ((fderiv ℝ H x).comp (inl ℝ V V)) x.1 :=
    hH.hasFDerivAt.comp x.1 (hasFDerivAt_prodMk_left x.1 x.2)
  have hp : HasFDerivAt (fun p ↦ H (x.1, p)) ((fderiv ℝ H x).comp (inr ℝ V V)) x.2 :=
    hH.hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)
  rw [phaseGrad_def, gradient, gradient, hq.fderiv, hp.fderiv]

/-- The canonical Hamiltonian vector field $X_H(x) = \mathbf{J}\nabla H(x)$ on $V \times V$. -/
def hamiltonianGradField (H : V × V → ℝ) (x : V × V) : V × V :=
  symplecticJ (phaseGrad H x)

theorem hamiltonianGradField_def (H : V × V → ℝ) (x : V × V) :
    hamiltonianGradField H x = symplecticJ (phaseGrad H x) := by rfl

/-- Unconditional identification $\mathbf{J}\nabla H(x) =
\omega_0.\mathrm{hamiltonianVectorField}\,H\,x$. -/
theorem hamiltonianGradField_eq_hamiltonianVectorField (H : V × V → ℝ) (x : V × V) :
    hamiltonianGradField H x = (stdSymplecticForm (V := V)).hamiltonianVectorField H x := by
  rw [SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [hamiltonianGradField_def, stdSymplecticForm_apply, symplecticJ_apply]
  simp only [inner_neg_left, sub_neg_eq_add]
  rw [add_comm, inner_phaseGrad_eq_fderiv]

/-- At a differentiability point, $\mathbf{J}\nabla H(q, p) = (\nabla_p H, -\nabla_q H)$. -/
theorem hamiltonianGradField_eq_of_differentiableAt {H : V × V → ℝ} {x : V × V}
    (hH : DifferentiableAt ℝ H x) :
    hamiltonianGradField H x =
      (∇ (fun p ↦ H (x.1, p)) x.2, -∇ (fun q ↦ H (q, x.2)) x.1) := by
  rw [hamiltonianGradField_def, phaseGrad_eq_partial_gradients hH, symplecticJ_apply]

/-- If $H$ has partial gradients $\nabla_q H = a$ and $\nabla_p H = b$ at $x$, then
$\mathbf{J}\nabla H(x) = (b, -a)$. -/
theorem hamiltonianGradField_of_hasFDerivAt {H : V × V → ℝ} {x : V × V} {a b : V}
    (hH : HasFDerivAt H ((innerSL ℝ a).coprod (innerSL ℝ b)) x) :
    hamiltonianGradField H x = (b, -a) := by
  rw [hamiltonianGradField_eq_hamiltonianVectorField, stdSymplecticForm_hamiltonianVectorField hH]

/-- Position-only Hamiltonian: $\mathbf{J}\nabla (h \circ \mathrm{fst})(q, p) =
(0, -\nabla h(q))$. -/
@[simp]
theorem hamiltonianGradField_comp_fst (h : V → ℝ) (x : V × V) :
    hamiltonianGradField (fun y : V × V ↦ h y.1) x = (0, -∇ h x.1) := by
  rw [hamiltonianGradField_eq_hamiltonianVectorField,
    stdSymplecticForm_hamiltonianVectorField_comp_fst]

/-- Momentum-only Hamiltonian: $\mathbf{J}\nabla (h \circ \mathrm{snd})(q, p) =
(\nabla h(p), 0)$. -/
@[simp]
theorem hamiltonianGradField_comp_snd (h : V → ℝ) (x : V × V) :
    hamiltonianGradField (fun y : V × V ↦ h y.2) x = (∇ h x.2, 0) := by
  by_cases hh : DifferentiableAt ℝ h x.2
  · have hcomp : HasFDerivAt (fun y : V × V ↦ h y.2)
        ((fderiv ℝ h x.2).comp (ContinuousLinearMap.snd ℝ V V)) x :=
      hh.hasFDerivAt.comp x hasFDerivAt_snd
    rw [hamiltonianGradField_eq_hamiltonianVectorField]
    refine (stdSymplecticForm_hamiltonianVectorField (a := 0) (b := ∇ h x.2) ?_).trans (by simp)
    exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [inner_gradient_left])
  · have hd : ¬ DifferentiableAt ℝ (fun y : V × V ↦ h y.2) x := fun hd ↦ hh <|
      DifferentiableAt.comp (g := fun y : V × V ↦ h y.2) (f := fun p : V ↦ (x.1, p)) x.2 hd
        ((differentiableAt_const x.1).prodMk differentiableAt_id)
    rw [gradient_eq_zero_of_not_differentiableAt hh,
      hamiltonianGradField_eq_hamiltonianVectorField,
      (SymplecticForm.hamiltonianVectorField_eq_zero_iff _ _ _).2
        (fderiv_zero_of_not_differentiableAt hd)]
    rfl

/-- Adding a spatially constant offset $c$ leaves $\mathbf{J}\nabla H$ unchanged. -/
@[simp]
theorem hamiltonianGradField_add_const (H : V × V → ℝ) (c : ℝ) (x : V × V) :
    hamiltonianGradField (fun y ↦ H y + c) x = hamiltonianGradField H x := by
  rw [hamiltonianGradField_eq_hamiltonianVectorField,
    hamiltonianGradField_eq_hamiltonianVectorField,
    SymplecticForm.hamiltonianVectorField_add_const]

end PhaseGradient

/-! ### 3. Symplectic Linear Maps, `Matrix.symplecticGroup`, and Liouville's Theorem -/

section SymplecticMaps

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A continuous linear map $A : V \times V \to_L V \times V$ is symplectic if it preserves the
standard symplectic form: $\omega_0(A u, A w) = \omega_0(u, w)$ for all $u, w \in V \times V$. -/
def IsSymplecticLinearMap (A : (V × V) →L[ℝ] (V × V)) : Prop :=
  ∀ u w : V × V, stdSymplecticForm (A u) (A w) = stdSymplecticForm u w

theorem isSymplecticLinearMap_iff (A : (V × V) →L[ℝ] (V × V)) :
    IsSymplecticLinearMap A ↔
      ∀ u w : V × V, stdSymplecticForm (A u) (A w) = stdSymplecticForm u w := Iff.rfl

/-- Operator transpose form $A^\top \mathbf{J} A = \mathbf{J}$ of `IsSymplecticLinearMap`. -/
theorem isSymplecticLinearMap_iff_inner_symplecticJ (A : (V × V) →L[ℝ] (V × V)) :
    IsSymplecticLinearMap A ↔
      ∀ u w : V × V,
        ⟪(A u).1, (symplecticJ (A w)).1⟫_ℝ + ⟪(A u).2, (symplecticJ (A w)).2⟫_ℝ =
          ⟪u.1, (symplecticJ w).1⟫_ℝ + ⟪u.2, (symplecticJ w).2⟫_ℝ := by
  simp_rw [isSymplecticLinearMap_iff, ← stdSymplecticForm_eq_inner_symplecticJ]

@[simp]
theorem IsSymplecticLinearMap.id :
    IsSymplecticLinearMap (ContinuousLinearMap.id ℝ (V × V)) := fun _ _ ↦ rfl

theorem IsSymplecticLinearMap.comp {A B : (V × V) →L[ℝ] (V × V)}
    (hA : IsSymplecticLinearMap A) (hB : IsSymplecticLinearMap B) :
    IsSymplecticLinearMap (A.comp B) := fun u w ↦ (hA (B u) (B w)).trans (hB u w)

private lemma stdSymplecticForm_basis_prod {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V)
    (i j : Fin d ⊕ Fin d) :
    stdSymplecticForm (b.toBasis.prod b.toBasis i) (b.toBasis.prod b.toBasis j) =
      -(Matrix.J (Fin d) ℝ i j) := by
  have horth := orthonormal_iff_ite.mp b.orthonormal
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Module.Basis.prod_apply, Matrix.J, horth, Matrix.one_apply]

private lemma stdSymplecticForm_apply_basis_prod {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V)
    (A : (V × V) →L[ℝ] (V × V)) (i j : Fin d ⊕ Fin d) :
    let B := b.toBasis.prod b.toBasis
    let M := LinearMap.toMatrix B B A.toLinearMap
    stdSymplecticForm (A (B i)) (A (B j)) = -(M.transpose * Matrix.J (Fin d) ℝ * M) i j := by
  intro B M
  have hrepr (k : Fin d ⊕ Fin d) : A (B k) = ∑ r, M r k • B r :=
    (B.sum_repr (A (B k))).symm.trans <| Finset.sum_congr rfl fun r _ ↦ by
      dsimp only [M]; rw [LinearMap.toMatrix_apply]; rfl
  rw [hrepr i, hrepr j]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hkl : stdSymplecticForm.toBilinForm (B l) (B k) = -(Matrix.J (Fin d) ℝ l k) :=
    stdSymplecticForm_basis_prod b l k
  rw [hkl]; ring

/-- **Bridge to `Matrix.symplecticGroup`**: in the product basis `b.toBasis.prod b.toBasis` of any
orthonormal basis `b`, $A$ is symplectic iff its matrix lies in `Matrix.symplecticGroup`. -/
theorem isSymplecticLinearMap_iff_toMatrix_mem_symplecticGroup {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ V) (A : (V × V) →L[ℝ] (V × V)) :
    IsSymplecticLinearMap A ↔
      LinearMap.toMatrix (b.toBasis.prod b.toBasis) (b.toBasis.prod b.toBasis) A.toLinearMap ∈
        Matrix.symplecticGroup (Fin d) ℝ := by
  let B := b.toBasis.prod b.toBasis
  let M := LinearMap.toMatrix B B A.toLinearMap
  rw [SymplecticGroup.mem_iff']
  constructor
  · intro hA; ext i j
    have h1 := stdSymplecticForm_apply_basis_prod b A i j
    have h2 := stdSymplecticForm_basis_prod b i j
    have h3 := hA (B i) (B j)
    dsimp only [B, M] at h1 h3 ⊢; linarith
  · intro hM u w
    rw [← B.sum_repr u, ← B.sum_repr w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ <| Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : stdSymplecticForm.toBilinForm (A (B j)) (A (B i)) =
        -(M.transpose * Matrix.J (Fin d) ℝ * M) j i := stdSymplecticForm_apply_basis_prod b A j i
    have h2 : stdSymplecticForm.toBilinForm (B j) (B i) = -(Matrix.J (Fin d) ℝ j i) :=
      stdSymplecticForm_basis_prod b j i
    rw [h1, h2, congrFun (congrFun hM j) i]

/-- Every symplectic linear map on finite-dimensional phase space $V \times V$ has $\det A = 1$. -/
theorem det_eq_one_of_isSymplecticLinearMap [FiniteDimensional ℝ V]
    {A : (V × V) →L[ℝ] (V × V)} (hA : IsSymplecticLinearMap A) :
    LinearMap.det A.toLinearMap = 1 := by
  let b := stdOrthonormalBasis ℝ V
  let B := b.toBasis.prod b.toBasis
  rw [← LinearMap.det_toMatrix B A.toLinearMap]
  exact SymplecticGroup.det_eq_one
    ((isSymplecticLinearMap_iff_toMatrix_mem_symplecticGroup b A).mp hA)

/-- **Linear Liouville theorem**: every symplectic linear map preserves every additive Haar
measure $\mu$ on $V \times V$. -/
theorem addHaar_image_of_isSymplecticLinearMap [FiniteDimensional ℝ V]
    [MeasurableSpace (V × V)] [BorelSpace (V × V)]
    {μ : Measure (V × V)} [μ.IsAddHaarMeasure]
    {A : (V × V) →L[ℝ] (V × V)} (hA : IsSymplecticLinearMap A) (s : Set (V × V)) :
    μ (A '' s) = μ s := by
  change μ (A.toLinearMap '' s) = μ s
  rw [Measure.addHaar_image_linearMap, det_eq_one_of_isSymplecticLinearMap hA]; simp

/-- A differentiable map $\phi : V \times V \to V \times V$ is symplectic if it is canonical
with respect to the standard symplectic form (`_root_.Dynamics.IsCanonicalMap`). -/
@[expose]
def IsSymplecticMap (φ : V × V → V × V) : Prop :=
  _root_.Dynamics.IsCanonicalMap φ

theorem isSymplecticMap_eq_isCanonicalMap (φ : V × V → V × V) :
    IsSymplecticMap φ = _root_.Dynamics.IsCanonicalMap φ := rfl

theorem isSymplecticMap_iff_isCanonicalMap (φ : V × V → V × V) :
    IsSymplecticMap φ ↔ _root_.Dynamics.IsCanonicalMap φ := Iff.rfl

theorem isSymplecticMap_iff (φ : V × V → V × V) :
    IsSymplecticMap φ ↔
      Differentiable ℝ φ ∧ ∀ x : V × V, IsSymplecticLinearMap (fderiv ℝ φ x) := by
  rw [isSymplecticMap_iff_isCanonicalMap, _root_.Dynamics.isCanonicalMap_iff]
  rfl

@[simp]
theorem IsSymplecticMap.id : IsSymplecticMap (id : V × V → V × V) :=
  _root_.Dynamics.isCanonicalMap_id

theorem IsSymplecticMap.comp {φ₂ φ₁ : V × V → V × V}
    (h₂ : IsSymplecticMap φ₂) (h₁ : IsSymplecticMap φ₁) :
    IsSymplecticMap (φ₂ ∘ φ₁) :=
  _root_.Dynamics.IsCanonicalMap.comp h₂ h₁

theorem IsSymplecticMap.iterate {φ : V × V → V × V} (hφ : IsSymplecticMap φ) (k : ℕ) :
    IsSymplecticMap (φ^[k]) :=
  _root_.Dynamics.IsCanonicalMap.iterate hφ k

/-- **Nonlinear Liouville volume preservation**: if $\phi$ is symplectic and injective on a
measurable set $s$, then $\mu(\phi(s)) = \mu(s)$ for every additive Haar measure $\mu$. -/
theorem addHaar_image_of_isSymplecticMap [FiniteDimensional ℝ V]
    [MeasurableSpace (V × V)] [BorelSpace (V × V)]
    {μ : Measure (V × V)} [μ.IsAddHaarMeasure]
    {φ : V × V → V × V} (hφ : IsSymplecticMap φ)
    {s : Set (V × V)} (hs : MeasurableSet s) (hinj : Set.InjOn φ s) :
    μ (φ '' s) = μ s := by
  have hlin := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs
    (fun x _ ↦ (hφ.differentiable x).hasFDerivAt.hasFDerivWithinAt) hinj (fun _ ↦ 1)
  simp only [setLIntegral_one, mul_one] at hlin
  rw [hlin]
  have hdet (x : V × V) : ENNReal.ofReal |(fderiv ℝ φ x).det| = 1 := by
    change ENNReal.ofReal |LinearMap.det (fderiv ℝ φ x).toLinearMap| = 1
    rw [det_eq_one_of_isSymplecticLinearMap (hφ.apply x)]; simp
  simp_rw [hdet]
  exact setLIntegral_one s

/-- **Liouville's theorem for symplectic bijections**: every symplectic bijection
$\phi : V \times V \simeq V \times V$ preserves every additive Haar measure $\mu$. -/
theorem measurePreserving_of_isSymplecticMap [FiniteDimensional ℝ V]
    [MeasurableSpace (V × V)] [BorelSpace (V × V)]
    {μ : Measure (V × V)} [μ.IsAddHaarMeasure]
    {φ : V × V ≃ V × V} (hφ : IsSymplecticMap φ) :
    MeasurePreserving φ μ μ := by
  have hmeas : Measurable φ := hφ.differentiable.continuous.measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs]
  have himg := addHaar_image_of_isSymplecticMap (μ := μ) hφ (hmeas hs) φ.injective.injOn
  rw [Equiv.image_preimage] at himg
  exact himg.symm

end SymplecticMaps

/-! ### 4. Autonomous Flows, Energy Conservation, and Poincaré's Symplecticity Theorem -/

section AutonomousAndPoincare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An exact autonomous Hamiltonian flow $\phi : \mathbb{R} \to V \times V \to V \times V$ solving
$\frac{\mathrm{d}}{\mathrm{d}t}\phi_t(x) = \mathbf{J}\nabla H(\phi_t(x))$ with
$\phi_0(x) = x$. -/
structure IsAutonomousHamiltonianFlow (H : V × V → ℝ) (φ : ℝ → V × V → V × V) : Prop where
  /-- Orbits satisfy $\frac{\mathrm{d}}{\mathrm{d}t}\phi_t(x) = \mathbf{J}\nabla H(\phi_t(x))$. -/
  hasDerivAt : ∀ (t : ℝ) (x : V × V),
    HasDerivAt (fun s ↦ φ s x) (hamiltonianGradField H (φ t x)) t
  /-- Initial condition $\phi_0(x) = x$. -/
  apply_zero : ∀ x : V × V, φ 0 x = x

/-- **Conservation of energy**: $H(\phi_t(x)) = H(x)$ along any autonomous Hamiltonian flow. -/
theorem IsAutonomousHamiltonianFlow.energy_conserved {H : V × V → ℝ} {φ : ℝ → V × V → V × V}
    (hφ : IsAutonomousHamiltonianFlow H φ) (hH : Differentiable ℝ H) (t : ℝ) (x : V × V) :
    H (φ t x) = H x := by
  have hcurve : ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun u ↦ φ u x)
        ((stdSymplecticForm (V := V)).hamiltonianVectorField H (φ s x)) Set.univ s := fun s _ ↦ by
    rw [← hamiltonianGradField_eq_hamiltonianVectorField]
    exact (hφ.hasDerivAt s x).hasDerivWithinAt
  have heq := (stdSymplecticForm (V := V)).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    isPreconnected_univ hcurve (fun s _ ↦ hH (φ s x)) (Set.mem_univ 0) (Set.mem_univ t)
  rwa [hφ.apply_zero x] at heq

/-- Any global Lipschitz Hamiltonian vector field generates an exact autonomous Hamiltonian flow
via `TauCeti.SymplecticForm.hamiltonianFlow`. -/
theorem isAutonomousHamiltonianFlow_of_lipschitz {H : V × V → ℝ} {K : NNReal}
    (hX : LipschitzWith K ((stdSymplecticForm (V := V)).hamiltonianVectorField H)) :
    IsAutonomousHamiltonianFlow H
      (fun t x ↦ (stdSymplecticForm (V := V)).hamiltonianFlow H hX t x) where
  hasDerivAt t x := by
    rw [hamiltonianGradField_eq_hamiltonianVectorField]
    exact (stdSymplecticForm (V := V)).hasDerivAt_hamiltonianFlow H hX x t
  apply_zero x :=
    congrFun ((stdSymplecticForm (V := V)).hamiltonianFlow H hX).map_zero x

/-- **Poincaré's symplecticity theorem**: every jointly $C^2$ flow of a spatially $C^2$
time-dependent Hamiltonian $H_t$ has symplectic time-slices $\phi_t$. -/
theorem isSymplecticMap_of_contDiff_hamiltonian_flow
    {H : ℝ → V × V → ℝ} {φ : ℝ → V × V → V × V}
    (hH : ∀ t, ContDiff ℝ 2 (H t))
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hode : ∀ t x, HasDerivAt (fun s ↦ φ s x) (hamiltonianGradField (H t) (φ t x)) t)
    (hzero : ∀ x, φ 0 x = x) (t : ℝ) :
    IsSymplecticMap (φ t) := by
  have hφ_slice (s : ℝ) : Differentiable ℝ (φ s) :=
    (hφ.comp (contDiff_prodMk_right s)).differentiable (by decide)
  refine (isSymplecticMap_iff (φ t)).mpr ⟨hφ_slice t, fun x u w ↦ ?_⟩
  let ω₀ := stdSymplecticForm (V := V)
  have hd (s : ℝ) : HasDerivAt
      (fun r ↦ ω₀ (fderiv ℝ (φ r) x u) (fderiv ℝ (φ r) x w)) 0 s := by
    -- Step 1: Differentiate `r ↦ fderiv ℝ (φ r) x` via mixed partials of `φ`.
    have hG : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry φ) (s, x) := by
      simpa [minSmoothness_of_isRCLikeNormedField] using hφ.contDiffAt
    have hvel : ∀ᶠ z in nhds x, HasDerivAt (fun r ↦ Function.uncurry φ (r, z))
        (ω₀.hamiltonianVectorField (H s) (φ s z)) s :=
      Filter.Eventually.of_forall fun z ↦ by
        simpa [hamiltonianGradField_eq_hamiltonianVectorField] using hode s z
    have hDf : HasDerivAt (fun r ↦ fderiv ℝ (φ r) x)
        (fderiv ℝ (fun z ↦ ω₀.hamiltonianVectorField (H s) (φ s z)) x) s :=
      hG.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt hvel
    have hX_diff : DifferentiableAt ℝ (ω₀.hamiltonianVectorField (H s)) (φ s x) :=
      ((ω₀.contDiff_hamiltonianVectorField (n := 1)
        (by simpa only [one_add_one_eq_two] using hH s)).differentiable one_ne_zero) (φ s x)
    have hcomp_fderiv : fderiv ℝ (fun z ↦ ω₀.hamiltonianVectorField (H s) (φ s z)) x =
        (fderiv ℝ (ω₀.hamiltonianVectorField (H s)) (φ s x)).comp (fderiv ℝ (φ s) x) :=
      fderiv_comp x hX_diff (hφ_slice s x)
    rw [hcomp_fderiv] at hDf
    -- Step 2: Apply bilinear product rule and Hessian symmetry of `H s`.
    have hu : HasDerivAt (fun r ↦ fderiv ℝ (φ r) x u)
        (fderiv ℝ (ω₀.hamiltonianVectorField (H s)) (φ s x) (fderiv ℝ (φ s) x u)) s := by
      simpa using hDf.clm_apply (hasDerivAt_const s u)
    have hw : HasDerivAt (fun r ↦ fderiv ℝ (φ r) x w)
        (fderiv ℝ (ω₀.hamiltonianVectorField (H s)) (φ s x) (fderiv ℝ (φ s) x w)) s := by
      simpa using hDf.clm_apply (hasDerivAt_const s w)
    refine (ω₀.hasDerivAt_apply_comp hu hw).congr_deriv ?_
    exact ω₀.apply_fderiv_hamiltonianVectorField_add (hH s).contDiffAt
      (fderiv ℝ (φ s) x u) (fderiv ℝ (φ s) x w)
  -- Step 3: Conclude constancy from `t` back to `s = 0` where `φ 0 = id`.
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  have hφ0 : φ 0 = fun y ↦ y := funext hzero
  rw [hφ0, fderiv_fun_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at hconst
  exact hconst

end AutonomousAndPoincare

/-! ### 5. Exact Time-Dependent Hamiltonian Flows and Polterovich's Composition Formula -/

section FlowCompositionDefs

variable {V : Type*}

/-- Pointwise composition $\psi_t = \phi_{2, t} \circ \phi_{1, t}$ of two flow families. -/
def compFlow (φ₂ φ₁ : ℝ → V × V ≃ V × V) (t : ℝ) : V × V ≃ V × V :=
  (φ₁ t).trans (φ₂ t)

@[simp, grind =]
theorem compFlow_apply (φ₂ φ₁ : ℝ → V × V ≃ V × V) (t : ℝ) (x : V × V) :
    compFlow φ₂ φ₁ t x = φ₂ t (φ₁ t x) := by rfl

@[simp, grind =]
theorem compFlow_symm (φ₂ φ₁ : ℝ → V × V ≃ V × V) (t : ℝ) :
    (compFlow φ₂ φ₁ t).symm = (φ₂ t).symm.trans (φ₁ t).symm := by rfl

@[grind =]
theorem compFlow_symm_apply (φ₂ φ₁ : ℝ → V × V ≃ V × V) (t : ℝ) (x : V × V) :
    (compFlow φ₂ φ₁ t).symm x = (φ₁ t).symm ((φ₂ t).symm x) := by rfl

/-- The composed Hamiltonian $H_t^3(x) = H_t^2(x) + H_t^1(\phi_{2, t}^{-1}(x))$ generating
$\phi_{2, t} \circ \phi_{1, t}$ (Polterovich 2001, Proposition 1.4.D). -/
def composedHamiltonian (H₂ H₁ : ℝ → V × V → ℝ) (φ₂ : ℝ → V × V ≃ V × V)
    (t : ℝ) (x : V × V) : ℝ :=
  H₂ t x + H₁ t ((φ₂ t).symm x)

@[grind =]
theorem composedHamiltonian_apply (H₂ H₁ : ℝ → V × V → ℝ) (φ₂ : ℝ → V × V ≃ V × V)
    (t : ℝ) (x : V × V) :
    composedHamiltonian H₂ H₁ φ₂ t x = H₂ t x + H₁ t ((φ₂ t).symm x) := by rfl

end FlowCompositionDefs

section FlowComposition

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An exact time-dependent Hamiltonian flow $\phi : \mathbb{R} \to (V \times V \simeq V \times V)$
(starting from time $0$) of the time-dependent Hamiltonian $H : \mathbb{R} \to V \times V \to
\mathbb{R}$:
$$\frac{\mathrm{d}}{\mathrm{d}t}\phi_t(x) = \mathbf{J}\nabla H_t(\phi_t(x)),
\qquad \phi_0(x) = x,$$
where each fixed-time slice $\phi_t$ is a symplectic diffeomorphism of phase space
$V \times V$. -/
structure IsExactHamiltonianFlow (H : ℝ → V × V → ℝ) (φ : ℝ → V × V ≃ V × V) : Prop where
  /-- Initial condition at $t = 0$: $\phi_0(x) = x$. -/
  apply_zero : ∀ x : V × V, φ 0 x = x
  /-- Time evolution equation:
  $\frac{\mathrm{d}}{\mathrm{d}t}\phi_t(x) = \mathbf{J}\nabla H_t(\phi_t(x))$. -/
  hasDerivAt : ∀ (t : ℝ) (x : V × V),
    HasDerivAt (fun s ↦ φ s x) (hamiltonianGradField (H t) (φ t x)) t
  /-- Joint differentiability of $(t, x) \mapsto \phi_t(x)$. -/
  differentiable_uncurry : Differentiable ℝ (fun p : ℝ × (V × V) ↦ φ p.1 p.2)
  /-- Spatial differentiability of each inverse flow map $\phi_t^{-1}$. -/
  differentiable_symm : ∀ t : ℝ, Differentiable ℝ (φ t).symm
  /-- Symplecticity of each time-slice Jacobian $D\phi_t(x)$. -/
  isSymplectic : ∀ (t : ℝ) (x : V × V), IsSymplecticLinearMap (fderiv ℝ (φ t) x)

/-- Every fixed-time slice $\phi_t$ of an exact Hamiltonian flow is differentiable. -/
theorem IsExactHamiltonianFlow.differentiable_apply {H : ℝ → V × V → ℝ}
    {φ : ℝ → V × V ≃ V × V} (hφ : IsExactHamiltonianFlow H φ) (t : ℝ) :
    Differentiable ℝ (φ t) :=
  hφ.differentiable_uncurry.comp (differentiable_const t |>.prodMk differentiable_id)

/-- Every fixed-time slice $\phi_t$ of an exact Hamiltonian flow is a symplectic map. -/
theorem IsExactHamiltonianFlow.isSymplecticMap {H : ℝ → V × V → ℝ}
    {φ : ℝ → V × V ≃ V × V} (hφ : IsExactHamiltonianFlow H φ) (t : ℝ) :
    IsSymplecticMap (φ t) :=
  (isSymplecticMap_iff (φ t)).mpr ⟨hφ.differentiable_apply t, hφ.isSymplectic t⟩

/-- At any point $z \in V \times V$, $D\phi_t(\phi_t^{-1}(z)) \circ D(\phi_t^{-1})(z) =
\mathrm{id}$. -/
theorem IsExactHamiltonianFlow.fderiv_comp_fderiv_symm {H : ℝ → V × V → ℝ}
    {φ : ℝ → V × V ≃ V × V} (hφ : IsExactHamiltonianFlow H φ) (t : ℝ) (z w : V × V) :
    fderiv ℝ (φ t) ((φ t).symm z) (fderiv ℝ (φ t).symm z w) = w := by
  have hcomp : (φ t) ∘ (φ t).symm = id := funext (φ t).apply_symm_apply
  have hd := fderiv_comp z (hφ.differentiable_apply t ((φ t).symm z)) (hφ.differentiable_symm t z)
  rw [hcomp, fderiv_id] at hd
  exact congrArg (fun L : (V × V) →L[ℝ] (V × V) ↦ L w) hd.symm

/-- Adding a purely time-dependent offset $c(t)$ to a Hamiltonian does not change its exact
flow. -/
theorem IsExactHamiltonianFlow.add_time_const {H : ℝ → V × V → ℝ}
    {φ : ℝ → V × V ≃ V × V} (hφ : IsExactHamiltonianFlow H φ) (c : ℝ → ℝ) :
    IsExactHamiltonianFlow (fun t x ↦ H t x + c t) φ where
  apply_zero := hφ.apply_zero
  hasDerivAt t x := by
    rw [hamiltonianGradField_add_const]
    exact hφ.hasDerivAt t x
  differentiable_uncurry := hφ.differentiable_uncurry
  differentiable_symm := hφ.differentiable_symm
  isSymplectic := hφ.isSymplectic

/-- Every fixed-time slice $\phi_t$ of an exact Hamiltonian flow preserves every additive Haar
measure $\mu$ on phase space $V \times V$. -/
theorem IsExactHamiltonianFlow.measurePreserving {H : ℝ → V × V → ℝ}
    {φ : ℝ → V × V ≃ V × V} [MeasurableSpace (V × V)] [BorelSpace (V × V)]
    {μ : Measure (V × V)} [μ.IsAddHaarMeasure]
    (hφ : IsExactHamiltonianFlow H φ) (t : ℝ) :
    MeasurePreserving (φ t) μ μ :=
  measurePreserving_of_isSymplecticMap (hφ.isSymplecticMap t)

/-- Constructor for `IsExactHamiltonianFlow` from pure $C^2$ ODE data: symplecticity of every
time-slice is derived automatically via Poincaré's symplecticity theorem. -/
theorem IsExactHamiltonianFlow.of_contDiff {H : ℝ → V × V → ℝ} {φ : ℝ → V × V ≃ V × V}
    (hH : ∀ t, ContDiff ℝ 2 (H t))
    (hφ : ContDiff ℝ 2 (fun p : ℝ × (V × V) ↦ φ p.1 p.2))
    (hinv : ∀ t, Differentiable ℝ (φ t).symm)
    (hzero : ∀ x, φ 0 x = x)
    (hode : ∀ t x, HasDerivAt (fun s ↦ φ s x) (hamiltonianGradField (H t) (φ t x)) t) :
    IsExactHamiltonianFlow H φ where
  apply_zero := hzero
  hasDerivAt := hode
  differentiable_uncurry := hφ.differentiable (by decide)
  differentiable_symm := hinv
  isSymplectic t x :=
    ((isSymplecticMap_of_contDiff_hamiltonian_flow (φ := fun s y ↦ φ s y)
      hH hφ hode hzero t).apply x)

/-- If $H_1$ and $H_2$ are spatially differentiable at time $t$ and $\phi_2$ is an exact
Hamiltonian flow, then the composed Hamiltonian $H_t^3$ is spatially differentiable at time $t$. -/
theorem differentiable_composedHamiltonian {H₂ H₁ : ℝ → V × V → ℝ} {φ₂ : ℝ → V × V ≃ V × V}
    {t : ℝ} (hH₂ : Differentiable ℝ (H₂ t)) (hH₁ : Differentiable ℝ (H₁ t))
    (hφ₂ : IsExactHamiltonianFlow H₂ φ₂) :
    Differentiable ℝ (composedHamiltonian H₂ H₁ φ₂ t) :=
  hH₂.add (hH₁.comp (hφ₂.differentiable_symm t))

/-- **Composition of time-dependent Hamiltonian flows (Polterovich 2001 Proposition 1.4.D).**
If $H_1, H_2 : \mathbb{R} \to V \times V \to \mathbb{R}$ are spatially differentiable at each time
$t$ and $\phi_1, \phi_2$ are exact Hamiltonian flows of $H_1, H_2$, then the pointwise composition
$\psi_t = \phi_{2, t} \circ \phi_{1, t}$ is an exact Hamiltonian flow of
$H_t^3(x) = H_t^2(x) + H_t^1(\phi_{2, t}^{-1}(x))$. -/
theorem isExactHamiltonianFlow_compFlow {H₁ H₂ : ℝ → V × V → ℝ}
    {φ₁ φ₂ : ℝ → V × V ≃ V × V}
    (hH₁ : ∀ t, Differentiable ℝ (H₁ t))
    (hH₂ : ∀ t, Differentiable ℝ (H₂ t))
    (hφ₁ : IsExactHamiltonianFlow H₁ φ₁)
    (hφ₂ : IsExactHamiltonianFlow H₂ φ₂) :
    IsExactHamiltonianFlow (composedHamiltonian H₂ H₁ φ₂) (compFlow φ₂ φ₁) where
  apply_zero x := by
    simp [compFlow_apply, hφ₁.apply_zero, hφ₂.apply_zero]
  hasDerivAt t x := by
    -- Step 1: Apply the multivariable chain rule to `s ↦ φ₂ s (φ₁ s x)`.
    set F₂ : ℝ × (V × V) → V × V := fun p ↦ φ₂ p.1 p.2
    have hchain := TauCeti.hasDerivAt_comp_prodMk (F := F₂) (γ := fun s ↦ φ₁ s x)
      (hφ₂.differentiable_uncurry (t, φ₁ t x)) (hφ₁.hasDerivAt t x)
    refine hchain.congr_deriv ?_
    have htime : timeFDeriv F₂ t (φ₁ t x) =
        hamiltonianGradField (H₂ t) (φ₂ t (φ₁ t x)) := by
      have hp := hasDerivAt_parameterCurve (F := F₂) (hφ₂.differentiable_uncurry (t, φ₁ t x))
      exact hp.unique (hφ₂.hasDerivAt t (φ₁ t x))
    have hspat : spatialFDeriv (𝕜 := ℝ) F₂ (φ₁ t x) t = fderiv ℝ (φ₂ t) (φ₁ t x) :=
      (fderiv_timeSlice (hφ₂.differentiable_uncurry (t, φ₁ t x))).symm
    rw [htime, hspat]
    -- Step 2: Pair with an arbitrary tangent vector `w` using symplecticity of `D(φ₂ t)`.
    set y := φ₁ t x
    set z := φ₂ t y
    have hyz : (φ₂ t).symm z = y := (φ₂ t).symm_apply_apply y
    rw [hamiltonianGradField_eq_hamiltonianVectorField,
      hamiltonianGradField_eq_hamiltonianVectorField,
      hamiltonianGradField_eq_hamiltonianVectorField,
      SymplecticForm.eq_hamiltonianVectorField_iff]
    intro w
    have hadd : stdSymplecticForm
        ((stdSymplecticForm (V := V)).hamiltonianVectorField (H₂ t) z +
          fderiv ℝ (φ₂ t) y ((stdSymplecticForm (V := V)).hamiltonianVectorField (H₁ t) y)) w =
        stdSymplecticForm ((stdSymplecticForm (V := V)).hamiltonianVectorField (H₂ t) z) w +
          stdSymplecticForm
            (fderiv ℝ (φ₂ t) y
              ((stdSymplecticForm (V := V)).hamiltonianVectorField (H₁ t) y)) w := by
      simp
    rw [hadd, SymplecticForm.apply_hamiltonianVectorField]
    have hsymp : stdSymplecticForm
        (fderiv ℝ (φ₂ t) y ((stdSymplecticForm (V := V)).hamiltonianVectorField (H₁ t) y)) w =
        fderiv ℝ (H₁ t) y (fderiv ℝ (φ₂ t).symm z w) := by
      have hw : w = fderiv ℝ (φ₂ t) y (fderiv ℝ (φ₂ t).symm z w) := by
        simpa [hyz] using (hφ₂.fderiv_comp_fderiv_symm t z w).symm
      conv_lhs => rw [hw]
      rw [hφ₂.isSymplectic t y, SymplecticForm.apply_hamiltonianVectorField]
    rw [hsymp]
    -- Step 3: Identify the sum with the Fréchet derivative of `composedHamiltonian`.
    have hd₃ : HasFDerivAt (composedHamiltonian H₂ H₁ φ₂ t)
        (fderiv ℝ (H₂ t) z + (fderiv ℝ (H₁ t) y).comp (fderiv ℝ (φ₂ t).symm z)) z := by
      have h1 : HasFDerivAt (H₂ t) (fderiv ℝ (H₂ t) z) z := (hH₂ t z).hasFDerivAt
      have h2 : HasFDerivAt (fun x' ↦ H₁ t ((φ₂ t).symm x'))
          ((fderiv ℝ (H₁ t) ((φ₂ t).symm z)).comp (fderiv ℝ (φ₂ t).symm z)) z :=
        (hH₁ t ((φ₂ t).symm z)).hasFDerivAt.comp z (hφ₂.differentiable_symm t z).hasFDerivAt
      rw [hyz] at h2
      exact h1.add h2
    change _ = fderiv ℝ (composedHamiltonian H₂ H₁ φ₂ t) z w
    rw [hd₃.fderiv]
    rfl
  differentiable_uncurry := by
    have hpair : Differentiable ℝ (fun p : ℝ × (V × V) ↦ (p.1, φ₁ p.1 p.2)) :=
      differentiable_fst.prodMk hφ₁.differentiable_uncurry
    exact hφ₂.differentiable_uncurry.comp hpair
  differentiable_symm t :=
    (hφ₁.differentiable_symm t).comp (hφ₂.differentiable_symm t)
  isSymplectic t x :=
    ((hφ₂.isSymplecticMap t).comp (hφ₁.isSymplecticMap t)).apply x

/-- Composition of time-dependent Hamiltonian flows under joint $C^1$ regularity of $H_1$ and
$H_2$. -/
theorem isExactHamiltonianFlow_compFlow_of_contDiff {H₁ H₂ : ℝ → V × V → ℝ}
    {φ₁ φ₂ : ℝ → V × V ≃ V × V}
    (hH₁ : ContDiff ℝ 1 (Function.uncurry H₁))
    (hH₂ : ContDiff ℝ 1 (Function.uncurry H₂))
    (hφ₁ : IsExactHamiltonianFlow H₁ φ₁)
    (hφ₂ : IsExactHamiltonianFlow H₂ φ₂) :
    IsExactHamiltonianFlow (composedHamiltonian H₂ H₁ φ₂) (compFlow φ₂ φ₁) :=
  isExactHamiltonianFlow_compFlow
    (fun t ↦ (hH₁.comp (contDiff_prodMk_right t)).differentiable one_ne_zero)
    (fun t ↦ (hH₂.comp (contDiff_prodMk_right t)).differentiable one_ne_zero)
    hφ₁ hφ₂

/-- Composition of time-dependent $C^2$ Hamiltonian flows directly from ODE data, without
assuming symplecticity of the factor flows. -/
theorem isExactHamiltonianFlow_compFlow_of_contDiff2_ode {H₁ H₂ : ℝ → V × V → ℝ}
    {φ₁ φ₂ : ℝ → V × V ≃ V × V}
    (hH₁ : ∀ t, ContDiff ℝ 2 (H₁ t))
    (hH₂ : ∀ t, ContDiff ℝ 2 (H₂ t))
    (hφ₁ : ContDiff ℝ 2 (fun p : ℝ × (V × V) ↦ φ₁ p.1 p.2))
    (hφ₂ : ContDiff ℝ 2 (fun p : ℝ × (V × V) ↦ φ₂ p.1 p.2))
    (hinv₁ : ∀ t, Differentiable ℝ (φ₁ t).symm)
    (hinv₂ : ∀ t, Differentiable ℝ (φ₂ t).symm)
    (hzero₁ : ∀ x, φ₁ 0 x = x)
    (hzero₂ : ∀ x, φ₂ 0 x = x)
    (hode₁ : ∀ t x, HasDerivAt (fun s ↦ φ₁ s x) (hamiltonianGradField (H₁ t) (φ₁ t x)) t)
    (hode₂ : ∀ t x, HasDerivAt (fun s ↦ φ₂ s x) (hamiltonianGradField (H₂ t) (φ₂ t x)) t) :
    IsExactHamiltonianFlow (composedHamiltonian H₂ H₁ φ₂) (compFlow φ₂ φ₁) :=
  isExactHamiltonianFlow_compFlow
    (fun t ↦ (hH₁ t).differentiable (by decide))
    (fun t ↦ (hH₂ t).differentiable (by decide))
    (IsExactHamiltonianFlow.of_contDiff hH₁ hφ₁ hinv₁ hzero₁ hode₁)
    (IsExactHamiltonianFlow.of_contDiff hH₂ hφ₂ hinv₂ hzero₂ hode₂)

/-- **Uniqueness of generating Hamiltonian up to a time-dependent spatial constant**: any two
spatially differentiable time-dependent Hamiltonians generating the same exact flow on $V \times V$
differ at each time $t$ by at most a spatial constant. -/
theorem eq_add_const_of_isExactHamiltonianFlow_eq {H₁ H₂ : ℝ → V × V → ℝ}
    {φ : ℝ → V × V ≃ V × V}
    (hH₁ : ∀ t, Differentiable ℝ (H₁ t))
    (hH₂ : ∀ t, Differentiable ℝ (H₂ t))
    (hφ₁ : IsExactHamiltonianFlow H₁ φ)
    (hφ₂ : IsExactHamiltonianFlow H₂ φ) (t : ℝ) (x y : V × V) :
    H₁ t x - H₂ t x = H₁ t y - H₂ t y := by
  have hfderiv_zero (z : V × V) : fderiv ℝ (fun w ↦ H₁ t w - H₂ t w) z = 0 := by
    obtain ⟨x₀, rfl⟩ := (φ t).surjective z
    have hveq : hamiltonianGradField (H₁ t) (φ t x₀) =
        hamiltonianGradField (H₂ t) (φ t x₀) :=
      (hφ₁.hasDerivAt t x₀).unique (hφ₂.hasDerivAt t x₀)
    rw [hamiltonianGradField_eq_hamiltonianVectorField,
      hamiltonianGradField_eq_hamiltonianVectorField] at hveq
    have hsub :
        (stdSymplecticForm (V := V)).hamiltonianVectorField (H₁ t - H₂ t) (φ t x₀) = 0 := by
      rw [(stdSymplecticForm (V := V)).hamiltonianVectorField_sub
        (hH₁ t (φ t x₀)) (hH₂ t (φ t x₀)), hveq, sub_self]
    rwa [SymplecticForm.hamiltonianVectorField_eq_zero_iff] at hsub
  exact is_const_of_fderiv_eq_zero ((hH₁ t).sub (hH₂ t)) hfderiv_zero x y

end FlowComposition

/- Non-vacuity check: free-particle kinetic Hamiltonian `H(q, p) = p^2 / 2` generates the
symplectic shear flow `φ_t(q, p) = (q + t * p, p)` on `ℝ × ℝ`. -/
example :
    IsExactHamiltonianFlow (V := ℝ) (fun _ x ↦ (1 / 2 : ℝ) * x.2 ^ 2)
      (fun t ↦
        ⟨fun x ↦ (x.1 + t * x.2, x.2), fun x ↦ (x.1 - t * x.2, x.2),
          fun x ↦ by simp, fun x ↦ by simp⟩) := by
  refine IsExactHamiltonianFlow.of_contDiff (fun _ ↦ by fun_prop) ?_ ?_ (fun _ ↦ by simp) ?_
  · dsimp; fun_prop
  · intro t; dsimp; fun_prop
  · intro t x
    have hgrad :
        hamiltonianGradField (V := ℝ) (fun y ↦ (1 / 2 : ℝ) * y.2 ^ 2)
          (x.1 + t * x.2, x.2) = (x.2, 0) := by
      have hderiv :
          HasFDerivAt (fun y : ℝ × ℝ ↦ (1 / 2 : ℝ) * y.2 ^ 2)
            ((innerSL ℝ (0 : ℝ)).coprod (innerSL ℝ x.2)) (x.1 + t * x.2, x.2) := by
        have hp : HasDerivAt (fun p : ℝ ↦ (1 / 2 : ℝ) * p ^ 2) x.2 x.2 := by
          simpa using ((hasDerivAt_pow 2 x.2).const_mul (1 / 2 : ℝ))
        exact (hp.hasFDerivAt.comp (x.1 + t * x.2, x.2)
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_fderiv
            (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp)
      simpa using hamiltonianGradField_of_hasFDerivAt hderiv
    dsimp
    rw [hgrad]
    simpa using (((hasDerivAt_id t).mul_const x.2).const_add x.1).prodMk (hasDerivAt_const t x.2)

end PaperLib.Dynamics.Hamiltonian
end
end
