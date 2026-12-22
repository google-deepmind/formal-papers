module

public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.HenonLayer

import PaperLib.Algebra.OptimalFactorizationsSymplectic.OptimalShear
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Ridge Hamiltonian Flows and Five-Shear Hénon Realization

Exact closed-form Hamiltonian flows of scalar ridge Hamiltonians `z ↦ α ⟪ξ, z⟫^d` on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`, global symplectic conjugation of ridge flows into compositions
of at most `11` smooth coordinate potential shears via the universal five-shear factorization of
`Sp(2n, ℝ)`, and exact bounded-ball realization by at most `11` compactly supported smooth four-fold
Hénon layers.

## Main declarations

- `Dynamics.ridgeHamiltonian`, `Dynamics.ridgeHamiltonianFlow`,
  `Dynamics.ridgeHamiltonianFlowEquiv`: ridge Hamiltonians `z ↦ α ⟪ξ, z⟫^d` and their exact
  closed-form global symplectic flows `z ↦ z + (t * (α * d * ⟪ξ, z⟫^(d - 1))) • J_{2n} ξ`.
- `Dynamics.inner_xi_ridgeHamiltonianFlow`, `Dynamics.gradient_ridgeHamiltonian`,
  `Dynamics.hamiltonianVectorField_ridgeHamiltonian`, `Dynamics.hasDerivAt_ridgeHamiltonianFlow`,
  `Dynamics.isSymplecticMap_ridgeHamiltonianFlow`: invariance of `⟪ξ, ·⟫` along ridge trajectories,
  explicit Euclidean gradient and Hamiltonian vector field formulas, exact differential flow
  identity, and global symplecticity.
- `Dynamics.potentialShearComp`, `Dynamics.exists_potentialShearComp_eq_ridgeHamiltonianFlow`,
  `Dynamics.exists_henonComp_eq_ridgeHamiltonianFlow_on_closedBall`: global decomposition of any
  ridge Hamiltonian flow into at most `11` smooth upper/lower potential shears and exact realization
  on `Metric.closedBall 0 R` by at most `11` compactly supported smooth four-fold Hénon layers.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function InnerProductSpace Matrix Metric Set
open scoped ContDiff Gradient NNReal RealInnerProductSpace Topology

/-! ### Ridge Hamiltonians and exact closed-form flows -/

section RidgeFlow

variable {n : ℕ}

/-- The scalar ridge Hamiltonian `h(z) = α * ⟪ξ, z⟫_ℝ ^ d` on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def ridgeHamiltonian (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ := α * ⟪ξ, z⟫_ℝ ^ d

/-- The exact closed-form time-`t` Hamiltonian flow
`z + (t * (α * d * ⟪ξ, z⟫_ℝ ^ (d - 1))) • J_{2n} ξ` of `ridgeHamiltonian α ξ d`. -/
noncomputable def ridgeHamiltonianFlow (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  z + (t * (α * (d : ℝ) * ⟪ξ, z⟫_ℝ ^ (d - 1))) • Matrix.toEuclideanLin (poissonMatrix n) ξ

theorem ridgeHamiltonian_def (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) :
    ridgeHamiltonian α ξ d = fun z ↦ α * ⟪ξ, z⟫_ℝ ^ d := by rfl

@[simp, grind =] theorem ridgeHamiltonian_apply (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (d : ℕ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ridgeHamiltonian α ξ d z = α * ⟪ξ, z⟫_ℝ ^ d := by rfl

theorem ridgeHamiltonianFlow_def (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (t : ℝ) :
    ridgeHamiltonianFlow α ξ d t = fun z ↦
      z + (t * (α * (d : ℝ) * ⟪ξ, z⟫_ℝ ^ (d - 1))) • Matrix.toEuclideanLin (poissonMatrix n) ξ := by
  rfl

theorem ridgeHamiltonianFlow_apply (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ridgeHamiltonianFlow α ξ d t z =
      z + (t * (α * (d : ℝ) * ⟪ξ, z⟫_ℝ ^ (d - 1))) • Matrix.toEuclideanLin (poissonMatrix n) ξ := by
  rfl

@[simp, grind =] theorem ridgeHamiltonianFlow_zero_time (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ridgeHamiltonianFlow α ξ d 0 z = z := by simp [ridgeHamiltonianFlow_apply]

@[simp, grind =] theorem ridgeHamiltonianFlow_zero_alpha (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (d : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ridgeHamiltonianFlow 0 ξ d t z = z := by simp [ridgeHamiltonianFlow_apply]

@[simp, grind =] theorem ridgeHamiltonianFlow_zero_xi (α : ℝ) (d : ℕ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ridgeHamiltonianFlow α (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) d t z = z := by
  simp [ridgeHamiltonianFlow_apply]

@[simp, grind =] theorem ridgeHamiltonianFlow_zero_deg (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (t : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ridgeHamiltonianFlow α ξ 0 t z = z := by simp [ridgeHamiltonianFlow_apply]

/-- The linear pairing `⟪ξ, ·⟫_ℝ` is invariant along trajectories of `ridgeHamiltonianFlow`. -/
@[simp, grind =] theorem inner_xi_ridgeHamiltonianFlow (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪ξ, ridgeHamiltonianFlow α ξ d t z⟫_ℝ = ⟪ξ, z⟫_ℝ := by
  rw [ridgeHamiltonianFlow_apply, inner_add_right, inner_smul_right,
    inner_toEuclideanLin_poissonMatrix_self, mul_zero, add_zero]

/-- One-parameter additive group law `φ_{s + t} = φ_s ∘ φ_t` for `ridgeHamiltonianFlow`. -/
theorem ridgeHamiltonianFlow_add_time (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ)
    (s t : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ridgeHamiltonianFlow α ξ d (s + t) z =
      ridgeHamiltonianFlow α ξ d s (ridgeHamiltonianFlow α ξ d t z) := by
  rw [ridgeHamiltonianFlow_apply α ξ d s, inner_xi_ridgeHamiltonianFlow,
    ridgeHamiltonianFlow_apply α ξ d t, ridgeHamiltonianFlow_apply α ξ d (s + t), add_assoc,
    ← add_smul]
  congr 2; ring

/-- Time-reversal left-inverse identity `φ_{-t}(φ_t(z)) = z` for `ridgeHamiltonianFlow`. -/
@[simp, grind =] theorem ridgeHamiltonianFlow_neg_time (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ridgeHamiltonianFlow α ξ d (-t) (ridgeHamiltonianFlow α ξ d t z) = z := by
  rw [← ridgeHamiltonianFlow_add_time, neg_add_cancel, ridgeHamiltonianFlow_zero_time]

/-- Time-reversal right-inverse identity `φ_t(φ_{-t}(z)) = z` for `ridgeHamiltonianFlow`. -/
@[simp, grind =] theorem ridgeHamiltonianFlow_self_neg_time (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ridgeHamiltonianFlow α ξ d t (ridgeHamiltonianFlow α ξ d (-t) z) = z := by
  rw [← ridgeHamiltonianFlow_add_time, add_neg_cancel, ridgeHamiltonianFlow_zero_time]

/-- Bundled phase-space permutation induced by `ridgeHamiltonianFlow α ξ d t`. -/
noncomputable def ridgeHamiltonianFlowEquiv (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ)
    (t : ℝ) : Equiv.Perm (EuclideanSpace ℝ (Fin n ⊕ Fin n)) where
  toFun := ridgeHamiltonianFlow α ξ d t
  invFun := ridgeHamiltonianFlow α ξ d (-t)
  left_inv := ridgeHamiltonianFlow_neg_time α ξ d t
  right_inv := ridgeHamiltonianFlow_self_neg_time α ξ d t

@[simp, grind =] theorem ridgeHamiltonianFlowEquiv_apply (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ridgeHamiltonianFlowEquiv α ξ d t z = ridgeHamiltonianFlow α ξ d t z := by rfl

@[simp, grind =] theorem ridgeHamiltonianFlowEquiv_symm_apply (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (ridgeHamiltonianFlowEquiv α ξ d t).symm z = ridgeHamiltonianFlow α ξ d (-t) z := by rfl

/-- Every ridge Hamiltonian `ridgeHamiltonian α ξ d` is `C^m` for every smoothness order `m`. -/
theorem contDiff_ridgeHamiltonian {m : WithTop ℕ∞} (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) : ContDiff ℝ m (ridgeHamiltonian α ξ d) := by
  rw [ridgeHamiltonian_def]; exact contDiff_const.mul ((contDiff_const.inner ℝ contDiff_id).pow d)

/-- Every ridge Hamiltonian flow `ridgeHamiltonianFlow α ξ d t` is `C^m` for every order `m`. -/
theorem contDiff_ridgeHamiltonianFlow {m : WithTop ℕ∞} (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (t : ℝ) :
    ContDiff ℝ m (ridgeHamiltonianFlow α ξ d t) := by
  rw [ridgeHamiltonianFlow_def]
  exact contDiff_id.add
    ((contDiff_const.mul (contDiff_const.mul ((contDiff_const.inner ℝ contDiff_id).pow _))).smul
      contDiff_const)

private lemma hasGradientAt_const_mul_inner_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (α : ℝ) (u : E) (d : ℕ) (x : E) :
    HasGradientAt (fun y : E ↦ α * ⟪u, y⟫_ℝ ^ d) ((α * (d : ℝ) * ⟪u, x⟫_ℝ ^ (d - 1)) • u) x := by
  have hcomp : HasFDerivAt (fun y : E ↦ α * ⟪u, y⟫_ℝ ^ d)
      ((α * ((d : ℝ) * ⟪u, x⟫_ℝ ^ (d - 1))) • innerSL ℝ u) x :=
    ((hasDerivAt_pow d ⟪u, x⟫_ℝ).const_mul α).comp_hasFDerivAt x (innerSL ℝ u).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, toDual_apply_apply, inner_smul_left,
    starRingEnd_apply, star_trivial]; ring

private lemma gradient_const_mul_inner_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (α : ℝ) (u : E) (d : ℕ) (x : E) :
    gradient (fun y : E ↦ α * ⟪u, y⟫_ℝ ^ d) x = (α * (d : ℝ) * ⟪u, x⟫_ℝ ^ (d - 1)) • u :=
  (hasGradientAt_const_mul_inner_pow α u d x).gradient

/-- Euclidean gradient formula `∇h(z) = (α * d * ⟪ξ, z⟫_ℝ ^ (d - 1)) • ξ` for a ridge
Hamiltonian, valid uniformly for all `d : ℕ` (including `d = 0`). -/
@[simp, grind =] theorem gradient_ridgeHamiltonian (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (d : ℕ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gradient (ridgeHamiltonian α ξ d) z = (α * (d : ℝ) * ⟪ξ, z⟫_ℝ ^ (d - 1)) • ξ := by
  rw [ridgeHamiltonian_def]; exact gradient_const_mul_inner_pow α ξ d z

/-- Canonical Hamiltonian vector field `X_h(z) = (α * d * ⟪ξ, z⟫_ℝ ^ (d - 1)) • J_{2n} ξ` of
`ridgeHamiltonian α ξ d`, valid uniformly for all `d : ℕ`. -/
@[simp, grind =] theorem hamiltonianVectorField_ridgeHamiltonian (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (canonicalSymplecticForm n).hamiltonianVectorField (ridgeHamiltonian α ξ d) z =
      (α * (d : ℝ) * ⟪ξ, z⟫_ℝ ^ (d - 1)) • Matrix.toEuclideanLin (poissonMatrix n) ξ := by
  rw [hamiltonianVectorField_canonicalSymplecticForm, gradient_ridgeHamiltonian, map_smul]

/-- Exact one-step Euler/flow identity `φ_t^h(z) = z + t • X_h(z)` for ridge Hamiltonians. -/
theorem ridgeHamiltonianFlow_eq_add_smul_hamiltonianVectorField (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ridgeHamiltonianFlow α ξ d t z =
      z + t • (canonicalSymplecticForm n).hamiltonianVectorField (ridgeHamiltonian α ξ d) z := by
  rw [ridgeHamiltonianFlow_apply, hamiltonianVectorField_ridgeHamiltonian, smul_smul]

/-- Trajectories `s ↦ ridgeHamiltonianFlow α ξ d s z` solve Hamilton's differential equation for
`ridgeHamiltonian α ξ d` at every time `t : ℝ`. -/
theorem hasDerivAt_ridgeHamiltonianFlow (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    HasDerivAt (fun s ↦ ridgeHamiltonianFlow α ξ d s z)
      ((canonicalSymplecticForm n).hamiltonianVectorField (ridgeHamiltonian α ξ d)
        (ridgeHamiltonianFlow α ξ d t z)) t := by
  rw [hamiltonianVectorField_ridgeHamiltonian, inner_xi_ridgeHamiltonianFlow]
  have h1 : HasDerivAt (fun s : ℝ ↦ s * (α * (d : ℝ) * ⟪ξ, z⟫_ℝ ^ (d - 1)))
      (α * (d : ℝ) * ⟪ξ, z⟫_ℝ ^ (d - 1)) t := by simpa using (hasDerivAt_id t).mul_const _
  exact (h1.smul_const (Matrix.toEuclideanLin (poissonMatrix n) ξ)).const_add z

private lemma canonicalSymplecticForm_poissonMatrix_right
    (u ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    canonicalSymplecticForm n u (Matrix.toEuclideanLin (poissonMatrix n) ξ) = -⟪ξ, u⟫_ℝ := by
  rw [canonicalSymplecticForm_apply]
  have hsq : Matrix.toEuclideanLin (poissonMatrix n) (Matrix.toEuclideanLin (poissonMatrix n) ξ) =
      -ξ := WithLp.ofLp_injective 2 <| by
    change poissonMatrix n *ᵥ (poissonMatrix n *ᵥ ξ.ofLp) = -ξ.ofLp
    rw [mulVec_mulVec, poissonMatrix_mul_self, neg_mulVec, one_mulVec]
  rw [hsq, inner_neg_right, real_inner_comm]

private lemma canonicalSymplecticForm_poissonMatrix_left
    (ξ v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    canonicalSymplecticForm n (Matrix.toEuclideanLin (poissonMatrix n) ξ) v = ⟪ξ, v⟫_ℝ := by
  rw [← (canonicalSymplecticForm n).neg_eq, canonicalSymplecticForm_poissonMatrix_right, neg_neg]

/-- For every `α, t : ℝ`, `d : ℕ`, and `ξ`, `ridgeHamiltonianFlow α ξ d t` is a global symplectic
map on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
theorem isSymplecticMap_ridgeHamiltonianFlow (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (d : ℕ) (t : ℝ) : IsSymplecticMap (ridgeHamiltonianFlow α ξ d t) := by
  rw [isSymplecticMap_iff_forall_canonicalSymplecticForm_fderiv
    ((contDiff_ridgeHamiltonianFlow (m := 1) α ξ d t).differentiable one_ne_zero)]
  intro z u v
  let g : ℝ → ℝ := fun s ↦ t * (α * (d : ℝ) * s ^ (d - 1))
  have hg : DifferentiableAt ℝ g ⟪ξ, z⟫_ℝ := ((contDiff_const.mul (contDiff_const.mul
    (contDiff_id.pow (d - 1))) : ContDiff ℝ 1 g).differentiable one_ne_zero) ⟪ξ, z⟫_ℝ
  have hφ : HasFDerivAt (ridgeHamiltonianFlow α ξ d t) (ContinuousLinearMap.id ℝ _ +
      ((deriv g ⟪ξ, z⟫_ℝ • innerSL ℝ ξ).smulRight
        (Matrix.toEuclideanLin (poissonMatrix n) ξ))) z :=
    (hasFDerivAt_id z).add ((hg.hasDerivAt.comp_hasFDerivAt z
      (innerSL ℝ ξ).hasFDerivAt).smul_const (Matrix.toEuclideanLin (poissonMatrix n) ξ))
  rw [hφ.fderiv]
  set c : ℝ := deriv g ⟪ξ, z⟫_ℝ
  set wξ : EuclideanSpace ℝ (Fin n ⊕ Fin n) := Matrix.toEuclideanLin (poissonMatrix n) ξ
  change canonicalSymplecticForm n (u + (c * ⟪ξ, u⟫_ℝ) • wξ) (v + (c * ⟪ξ, v⟫_ℝ) • wξ) =
    canonicalSymplecticForm n u v
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    (canonicalSymplecticForm n).self_eq_zero, mul_zero, add_zero, wξ,
    canonicalSymplecticForm_poissonMatrix_left, canonicalSymplecticForm_poissonMatrix_right]
  ring

end RidgeFlow

/-! ### Symplectic five-shear conjugation and 11-layer Hénon realization -/

section ShearConjugation

variable {n : ℕ}

/-- Ordered composition of coordinate potential shears specified by a list of pairs `(isUpper, W)`,
applying the head of the list first: `(true, W)` acts as `upperPotentialShear W` and `(false, W)`
acts as `lowerPotentialShear W`. -/
noncomputable def potentialShearComp :
    List (Bool × (EuclideanSpace ℝ (Fin n) → ℝ)) →
      EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)
  | [] => id
  | (true, W) :: rest => potentialShearComp rest ∘ upperPotentialShear W
  | (false, W) :: rest => potentialShearComp rest ∘ lowerPotentialShear W

@[simp, grind =] theorem potentialShearComp_nil :
    potentialShearComp ([] : List (Bool × (EuclideanSpace ℝ (Fin n) → ℝ))) = id := by rfl

@[simp, grind =] theorem potentialShearComp_cons_true (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (rest : List (Bool × (EuclideanSpace ℝ (Fin n) → ℝ))) :
    potentialShearComp ((true, W) :: rest) = potentialShearComp rest ∘ upperPotentialShear W := by
  rfl

@[simp, grind =] theorem potentialShearComp_cons_false (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (rest : List (Bool × (EuclideanSpace ℝ (Fin n) → ℝ))) :
    potentialShearComp ((false, W) :: rest) = potentialShearComp rest ∘ lowerPotentialShear W := by
  rfl

@[simp, grind =] theorem potentialShearComp_append
    (l₁ l₂ : List (Bool × (EuclideanSpace ℝ (Fin n) → ℝ))) :
    potentialShearComp (l₁ ++ l₂) = potentialShearComp l₂ ∘ potentialShearComp l₁ := by
  induction l₁ with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨_ | _, W⟩ <;> simp [ih, Function.comp_assoc]

private noncomputable def quadShearPotential (B : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ := (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin B u, u⟫_ℝ

private lemma contDiff_quadShearPotential (B : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (quadShearPotential B) :=
  contDiff_const.mul
    (((Matrix.toEuclideanLin B).toContinuousLinearMap).contDiff.inner ℝ contDiff_id)

private lemma inner_toEuclideanLin_symm {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin B u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin B v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq]

private lemma gradient_quadShearPotential {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (u : EuclideanSpace ℝ (Fin n)) :
    gradient (quadShearPotential B) u = Matrix.toEuclideanLin B u := by
  let L := (Matrix.toEuclideanLin B).toContinuousLinearMap
  have hquad := ((L.hasFDerivAt (x := u)).inner ℝ (hasFDerivAt_id u)).const_mul (1 / 2 : ℝ)
  refine (hasGradientAt_iff_hasFDerivAt.mpr
    (hquad.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_))).gradient
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_eq_mul, toDual_apply_apply,
    L, LinearMap.coe_toContinuousLinearMap']
  linarith [real_inner_comm (Matrix.toEuclideanLin B v) u, inner_toEuclideanLin_symm hB u v]

private lemma upperPotentialShear_quadShearPotential {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    upperPotentialShear (quadShearPotential B) z =
      Matrix.toEuclideanLin (Matrix.upperSymplecticShear B) z := by
  conv_rhs => rw [← phasePair_phaseQ_phaseP z]
  rw [Matrix.upperSymplecticShear_def, toEuclideanLin_fromBlocks_phasePair,
    upperPotentialShear_def, gradient_quadShearPotential hB]; simp

private lemma lowerPotentialShear_quadShearPotential {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    lowerPotentialShear (quadShearPotential C) z =
      Matrix.toEuclideanLin (Matrix.lowerSymplecticShear C) z := by
  conv_rhs => rw [← phasePair_phaseQ_phaseP z]
  rw [Matrix.lowerSymplecticShear_def, toEuclideanLin_fromBlocks_phasePair,
    lowerPotentialShear_def, gradient_quadShearPotential hC]; simp [add_comm]

private lemma exists_five_potentialShears_of_mem_symplecticGroup
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    ∃ shears : List (Bool × (EuclideanSpace ℝ (Fin n) → ℝ)),
      shears.length = 5 ∧ (∀ p ∈ shears, ContDiff ℝ ∞ p.2) ∧
        ∀ z, potentialShearComp shears z = Matrix.toEuclideanLin M z := by
  obtain ⟨B₁, C₁, B₂, C₂, B₃, hB₁, hC₁, hB₂, hC₂, hB₃, hfac⟩ :=
    SymplecticGroup.exists_five_shear_ululu hM
  refine ⟨[(true, quadShearPotential B₃), (false, quadShearPotential C₂),
      (true, quadShearPotential B₂), (false, quadShearPotential C₁),
      (true, quadShearPotential B₁)], rfl, ?_, fun z ↦ ?_⟩
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact contDiff_quadShearPotential _
  · simp only [potentialShearComp_cons_true, potentialShearComp_cons_false, potentialShearComp_nil,
      Function.comp_apply, id_eq, upperPotentialShear_quadShearPotential hB₃,
      lowerPotentialShear_quadShearPotential hC₂, upperPotentialShear_quadShearPotential hB₂,
      lowerPotentialShear_quadShearPotential hC₁, upperPotentialShear_quadShearPotential hB₁, hfac,
      Matrix.toLpLin_apply, mulVec_mulVec, Matrix.mul_assoc]

private lemma exists_henonComp_eq_potentialShearComp_on_closedBall :
    ∀ (shears : List (Bool × (EuclideanSpace ℝ (Fin n) → ℝ))),
      (∀ p ∈ shears, ContDiff ℝ ∞ p.2) → ∀ {R : ℝ}, 0 ≤ R →
      ∃ layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)),
        layers.length = shears.length ∧
          (∀ q ∈ layers, ContDiff ℝ ∞ q.1 ∧ HasCompactSupport q.1) ∧
          ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R,
            henonComp layers z = potentialShearComp shears z
  | [], _, _, _ => ⟨[], rfl, by simp, fun _ _ ↦ by simp⟩
  | (b, W) :: rest, hsmooth, R, hR => by
    have hW : ContDiff ℝ ∞ W := hsmooth (b, W) List.mem_cons_self
    let Φ := if b then upperPotentialShear W else lowerPotentialShear W
    have hΦ_cont : Continuous Φ := by
      cases b <;> [exact (contDiff_lowerPotentialShear (k := ∞) hW).continuous;
        exact (contDiff_upperPotentialShear (k := ∞) hW).continuous]
    have hlayer₁ : ∃ (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)),
        ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
          ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R,
            henonLayer V η z = Φ z := by
      cases b <;> [exact exists_henonLayer_eq_lowerPotentialShear_on_closedBall hR hW;
        exact exists_henonLayer_eq_upperPotentialShear_on_closedBall hR hW]
    obtain ⟨V, η, hVs, hVc, hVz⟩ := hlayer₁
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R).image
      hΦ_cont).isBounded.subset_closedBall 0
    obtain ⟨restLayers, hlen, hrest_props, hrest_eq⟩ :=
      exists_henonComp_eq_potentialShearComp_on_closedBall rest
        (fun p hp ↦ hsmooth p (List.mem_cons_of_mem _ hp)) (le_max_left 0 B)
    refine ⟨(V, η) :: restLayers, by simp [hlen], ?_, fun z hz ↦ ?_⟩
    · intro q hq
      exact (List.mem_cons.mp hq).elim (fun h ↦ h ▸ ⟨hVs, hVc⟩) (hrest_props q)
    · have hΦz : Φ z ∈ Metric.closedBall 0 (max 0 B) :=
        closedBall_subset_closedBall (le_max_right 0 B) (hB (mem_image_of_mem Φ hz))
      rw [henonComp_cons, Function.comp_apply, hVz z hz, hrest_eq (Φ z) hΦz]
      cases b <;> rfl

/-- **Global symplectic conjugation of ridge flows into potential shears**: for any `n, d : ℕ`,
`α, t : ℝ`, and `ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)`, `ridgeHamiltonianFlow α ξ d t` coincides
globally on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` with a composition of at most `11` smooth coordinate
upper and lower potential shears. -/
theorem exists_potentialShearComp_eq_ridgeHamiltonianFlow (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (t : ℝ) :
    ∃ shears : List (Bool × (EuclideanSpace ℝ (Fin n) → ℝ)),
      shears.length ≤ 11 ∧ (∀ p ∈ shears, ContDiff ℝ ∞ p.2) ∧
        ∀ z, potentialShearComp shears z = ridgeHamiltonianFlow α ξ d t z := by
  by_cases hξ : ξ = 0
  · subst hξ
    exact ⟨[], Nat.zero_le 11, by simp, fun z ↦ (ridgeHamiltonianFlow_zero_xi α d t z).symm⟩
  · cases n with
    | zero => exact absurd (Subsingleton.elim ξ 0) hξ
    | succ m =>
      let u₁ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
      let e₁ : EuclideanSpace ℝ (Fin (m + 1) ⊕ Fin (m + 1)) := phasePair u₁ 0
      have he₁_ne : e₁.ofLp ≠ 0 := fun h0 ↦ one_ne_zero (α := ℝ) <| by
        have hq : phaseQ e₁ = 0 := by ext i; simpa [phaseQ_apply] using congrFun h0 (Sum.inl i)
        rw [phaseQ_phasePair] at hq
        simpa [u₁] using congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v.ofLp 0) hq
      obtain ⟨M, hMfac, hMe₁⟩ :=
        Matrix.exists_hasSymplecticTransvectionFactorization_two_mulVec_eq he₁_ne
          (fun h0 ↦ hξ (WithLp.ofLp_injective 2 h0))
      set S := Mᵀ
      have hS : S ∈ Matrix.symplecticGroup (Fin (m + 1)) ℝ :=
        SymplecticGroup.transpose_mem hMfac.mem_symplecticGroup
      have hSte₁ : Sᵀ *ᵥ e₁.ofLp = ξ.ofLp := by simpa [S] using hMe₁
      have hSinv : S⁻¹ ∈ Matrix.symplecticGroup (Fin (m + 1)) ℝ := by
        rw [mem_symplecticGroup_iff_mul_poissonMatrix_mul_transpose, poissonMatrix_def,
          ← Matrix.symplecticPseudoInv_eq_inv_of_mem_symplecticGroup hS]
        exact Matrix.symplecticPseudoInv_mul_neg_J_mul_transpose_of_mem
          (Matrix.mem_symplecticStiefelSet_iff.mpr (SymplecticGroup.mem_iff'.mp hS))
      have hSinv_mul : S⁻¹ * S = 1 :=
        Matrix.nonsing_inv_mul S (SymplecticGroup.symplectic_det hS)
      have hinner_S : ∀ z, ⟪ξ, z⟫_ℝ = ⟪u₁, phaseQ (Matrix.toEuclideanLin S z)⟫_ℝ := fun z ↦ by
        have h1 : ⟪ξ, z⟫_ℝ = ⟪e₁, Matrix.toEuclideanLin S z⟫_ℝ := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
            ← hSte₁]
          rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
        rw [h1, inner_eq_phaseQ_add_phaseP]; simp [e₁]
      have hSJξ : Matrix.toEuclideanLin S (Matrix.toEuclideanLin (poissonMatrix (m + 1)) ξ) =
          phasePair 0 (-u₁) := by
        have hSJSt := mem_symplecticGroup_iff_mul_poissonMatrix_mul_transpose.mp hS
        have hvec : Matrix.toEuclideanLin S (Matrix.toEuclideanLin (poissonMatrix (m + 1)) ξ) =
            Matrix.toEuclideanLin (poissonMatrix (m + 1)) e₁ := WithLp.ofLp_injective 2 <| by
          change S *ᵥ (poissonMatrix (m + 1) *ᵥ ξ.ofLp) = poissonMatrix (m + 1) *ᵥ e₁.ofLp
          rw [← hSte₁, mulVec_mulVec, mulVec_mulVec, hSJSt]
        rw [hvec]; exact toEuclideanLin_poissonMatrix_phasePair u₁ 0
      let W₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ -(t * α) * ⟪u₁, x⟫_ℝ ^ d
      have hW₀_smooth : ContDiff ℝ ∞ W₀ :=
        contDiff_const.mul ((contDiff_const.inner ℝ contDiff_id).pow d)
      have hconj : ∀ z, Matrix.toEuclideanLin S (ridgeHamiltonianFlow α ξ d t z) =
          lowerPotentialShear W₀ (Matrix.toEuclideanLin S z) := fun z ↦ by
        rw [ridgeHamiltonianFlow_apply, map_add, map_smul, hSJξ, hinner_S, lowerPotentialShear_def]
        set w := Matrix.toEuclideanLin S z
        have hgrad := gradient_const_mul_inner_pow (-(t * α)) u₁ d (phaseQ w)
        conv_lhs => rw [← phasePair_phaseQ_phaseP w]
        rw [phaseQ_phasePair, phasePair_smul, smul_zero, smul_neg, phasePair_add, add_zero, hgrad]
        congr 2; rw [← neg_smul]; congr 1; ring
      obtain ⟨shearsS, hlenS, hsmS, heqS⟩ := exists_five_potentialShears_of_mem_symplecticGroup hS
      obtain ⟨shearsInv, hlenInv, hsmInv, heqInv⟩ :=
        exists_five_potentialShears_of_mem_symplecticGroup hSinv
      refine ⟨shearsS ++ [(false, W₀)] ++ shearsInv, by simp [hlenS, hlenInv], ?_, fun z ↦ ?_⟩
      · intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with (hp | rfl) | hp
        · exact hsmS p hp
        · exact hW₀_smooth
        · exact hsmInv p hp
      · simp only [potentialShearComp_append, potentialShearComp_cons_false,
          potentialShearComp_nil, Function.comp_apply, id_eq]
        rw [heqS, ← hconj, heqInv]
        apply WithLp.ofLp_injective 2
        change S⁻¹ *ᵥ (S *ᵥ (ridgeHamiltonianFlow α ξ d t z).ofLp) = _
        rw [mulVec_mulVec, hSinv_mul, one_mulVec]

/-- **Exact bounded-ball 11-layer Hénon realization of ridge Hamiltonian flows**: for every
`n, d : ℕ`, `α, t : ℝ`, `ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)`, and `R ≥ 0`, there exists a list of
at most `11` smooth compactly supported four-fold Hénon layers coinciding identically with
`ridgeHamiltonianFlow α ξ d t` on `Metric.closedBall 0 R`. -/
theorem exists_henonComp_eq_ridgeHamiltonianFlow_on_closedBall (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℕ) (t : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)),
      layers.length ≤ 11 ∧
        (∀ p ∈ layers, ContDiff ℝ ∞ p.1 ∧ HasCompactSupport p.1) ∧
        ∀ z ∈ Metric.closedBall 0 R, henonComp layers z = ridgeHamiltonianFlow α ξ d t z := by
  obtain ⟨shears, hlen, hsmooth, heq⟩ := exists_potentialShearComp_eq_ridgeHamiltonianFlow α ξ d t
  obtain ⟨layers, hlen_eq, hprops, hball⟩ :=
    exists_henonComp_eq_potentialShearComp_on_closedBall shears hsmooth hR
  exact ⟨layers, hlen_eq ▸ hlen, hprops, fun z hz ↦ (hball z hz).trans (heq z)⟩

end ShearConjugation

end Dynamics
