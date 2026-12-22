module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Coordinate Poisson Maps, Jacobian Pushforwards, and Trajectory Conservation Laws

Under standard Lean axioms, rectangular coordinate Jacobians, coordinate Poisson maps, the
Jacobian congruence criterion, pushforward of non-canonical Poisson operator fields and Casimir
invariants, and integral-curve conservation laws on Euclidean spaces `Fin m → ℝ` and `Fin n → ℝ`.

## Main declarations

- **Rectangular Jacobians & chain rules**: `PaperLib.Dynamics.coordJacobianMatrixOf`,
  `PaperLib.Dynamics.coordJacobianMatrixOf_eq_coordJacobianMatrix`,
  `PaperLib.Dynamics.coordJacobianMatrixOf_id`,
  `PaperLib.Dynamics.fderiv_apply_eq_coordJacobianMatrixOf_mulVec`,
  `PaperLib.Dynamics.grad_comp_eq_transpose_mulVec`, `PaperLib.Dynamics.coordJacobianMatrixOf_comp`,
  `PaperLib.Dynamics.coordJacobianMatrix_comp`.
- **Coordinate Poisson maps & congruence**: `PaperLib.Dynamics.IsPoissonMap`,
  `PaperLib.Dynamics.isPoissonMap_id`,
  `PaperLib.Dynamics.IsPoissonMap.comp`, `PaperLib.Dynamics.noncanonicalBracket_coord`,
  `PaperLib.Dynamics.IsPoissonMap.coordJacobianMatrixOf_mul_transpose`,
  `PaperLib.Dynamics.isPoissonMap_of_coordJacobianMatrixOf`,
  `PaperLib.Dynamics.isPoissonMap_iff_coordJacobianMatrixOf`,
  `PaperLib.Dynamics.isPoissonMap_iff_coordJacobianMatrix`,
  `PaperLib.Dynamics.IsPoissonMap.coordJacobianMatrixOf_mulVec_hamiltonianVec`,
  `PaperLib.Dynamics.IsPoissonMap.coordJacobianMatrix_mulVec_hamiltonianVec`.
- **Operator pushforward, Casimirs & trajectory conservation**:
  `PaperLib.Dynamics.differentiable_noncanonicalBracket`,
  `PaperLib.Dynamics.IsSkewSymmetricOperatorField.of_isPoissonMap_surjective`,
  `PaperLib.Dynamics.IsPoissonOperatorField.of_isPoissonMap_surjective`,
  `PaperLib.Dynamics.IsPoissonOperatorField.of_coordJacobianMatrixOf_surjective`,
  `PaperLib.Dynamics.IsPoissonMap.isCasimirInvariant_of_comp`,
  `PaperLib.Dynamics.IsPoissonMap.symm_of_inverse`,
  `PaperLib.Dynamics.IsPoissonMap.isCasimirInvariant_comp_iff`,
  `PaperLib.Dynamics.hasDerivAt_comp_noncanonicalHamiltonianVec`,
  `PaperLib.Dynamics.IsCasimirInvariant.eq_of_hasDerivAt`,
  `PaperLib.Dynamics.IsSkewSymmetricOperatorField.hamiltonian_eq_of_hasDerivAt`.
- **Witnesses**: `PaperLib.Dynamics.symplecticShear2D`,
  `PaperLib.Dynamics.isPoissonMap_symplecticShear2D`,
  `PaperLib.Dynamics.not_isPoissonMap_two_smul_stdSymplecticMatrix2D`,
  `PaperLib.Dynamics.exists_nonconst_isPoissonOperatorField_pushforward`.

## References

* Christopher Eldred, François Gay-Balmaz, Sofiia Huraka, Vakhtang Putkaradze, *Lie-Poisson
  Neural Networks (LPNets): Data-Based Computing of Hamiltonian Systems with Symmetries*,
  arXiv:2308.15349 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix Topology

/-! ### Rectangular coordinate Jacobian matrix and chain rules -/

section RectangularJacobian

variable {m n p : ℕ}

/-- The rectangular coordinate Jacobian matrix of `φ : (Fin m → ℝ) → Fin n → ℝ` at `x`:
`(i, j) ↦ ∂_j φ_i(x)`. -/
@[expose]
noncomputable def coordJacobianMatrixOf (φ : (Fin m → ℝ) → Fin n → ℝ) (x : Fin m → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ partialDeriv j (fun y ↦ φ y i) x

theorem coordJacobianMatrixOf_def (φ : (Fin m → ℝ) → Fin n → ℝ) (x : Fin m → ℝ) :
    coordJacobianMatrixOf φ x = Matrix.of fun i j ↦ partialDeriv j (fun y ↦ φ y i) x := by rfl

@[simp, grind =] theorem coordJacobianMatrixOf_apply (φ : (Fin m → ℝ) → Fin n → ℝ)
    (x : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    coordJacobianMatrixOf φ x i j = partialDeriv j (fun y ↦ φ y i) x := by rfl

/-- The `i`-th row of `coordJacobianMatrixOf φ x` is `grad (fun y ↦ φ y i) x`. -/
theorem coordJacobianMatrixOf_row (φ : (Fin m → ℝ) → Fin n → ℝ) (x : Fin m → ℝ) (i : Fin n) :
    coordJacobianMatrixOf φ x i = grad (fun y ↦ φ y i) x := by rfl

/-- On equal source and target dimensions, `coordJacobianMatrixOf` coincides with
`coordJacobianMatrix`. -/
@[simp] theorem coordJacobianMatrixOf_eq_coordJacobianMatrix
    (φ : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    coordJacobianMatrixOf φ x = coordJacobianMatrix φ x := by rfl

/-- The rectangular coordinate Jacobian of a constant map vanishes. -/
@[simp] theorem coordJacobianMatrixOf_const (c : Fin n → ℝ) (x : Fin m → ℝ) :
    coordJacobianMatrixOf (fun _ : Fin m → ℝ ↦ c) x = 0 := by
  ext i j; exact partialDeriv_const j (c i) x

/-- The coordinate Jacobian of the identity map on `Fin n → ℝ` is the identity matrix. -/
theorem coordJacobianMatrixOf_id (x : Fin n → ℝ) :
    coordJacobianMatrixOf (id : (Fin n → ℝ) → Fin n → ℝ) x = 1 := by
  ext i j
  rw [coordJacobianMatrixOf_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simpa only [id_eq, ↓reduceIte] using partialDeriv_coord_self i x
  · simpa only [id_eq, hij, ↓reduceIte] using partialDeriv_coord_of_ne (Ne.symm hij) x

/-- For `φ` differentiable at `x`, `fderiv ℝ φ x v` equals `(coordJacobianMatrixOf φ x).mulVec v`.
-/
theorem fderiv_apply_eq_coordJacobianMatrixOf_mulVec {φ : (Fin m → ℝ) → Fin n → ℝ}
    {x : Fin m → ℝ} (hφ : DifferentiableAt ℝ φ x) (v : Fin m → ℝ) :
    fderiv ℝ φ x v = (coordJacobianMatrixOf φ x).mulVec v := by
  ext i
  have hcomp : HasFDerivAt (fun y ↦ φ y i)
      ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ φ x)) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) i (φ x)).comp x hφ.hasFDerivAt
  have hmul : (coordJacobianMatrixOf φ x).mulVec v i = coordJacobianMatrixOf φ x i ⬝ᵥ v := rfl
  rw [hmul, coordJacobianMatrixOf_row, ← fderiv_apply_eq_dotProduct_grad, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- Gradient pullback identity: $\nabla(g \circ \varphi)(x) = \mathrm{D}\varphi(x)^\top
\nabla g(\varphi(x))$ when `g` is differentiable at `φ x` and `φ` is differentiable at `x`. -/
theorem grad_comp_eq_transpose_mulVec {g : (Fin n → ℝ) → ℝ} {φ : (Fin m → ℝ) → Fin n → ℝ}
    {x : Fin m → ℝ} (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    grad (g ∘ φ) x = (coordJacobianMatrixOf φ x).transpose.mulVec (grad g (φ x)) := by
  ext j
  rw [grad_apply, partialDeriv_comp_vec hg hφ j]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coordJacobianMatrixOf_apply,
    grad_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Multivariate chain rule for rectangular coordinate Jacobian matrices:
$\mathrm{D}(\psi \circ \varphi)(x) = \mathrm{D}\psi(\varphi(x))\,\mathrm{D}\varphi(x)$. -/
theorem coordJacobianMatrixOf_comp {ψ : (Fin n → ℝ) → Fin p → ℝ} {φ : (Fin m → ℝ) → Fin n → ℝ}
    {x : Fin m → ℝ} (hψ : DifferentiableAt ℝ ψ (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    coordJacobianMatrixOf (ψ ∘ φ) x =
      coordJacobianMatrixOf ψ (φ x) * coordJacobianMatrixOf φ x := by
  ext i j
  rw [coordJacobianMatrixOf_apply, Matrix.mul_apply]
  simpa only [Function.comp_def, coordJacobianMatrixOf_apply] using
    partialDeriv_comp_vec (differentiableAt_pi.mp hψ i) hφ j

/-- Square-matrix specialization of `coordJacobianMatrixOf_comp` for self-maps of `Fin n → ℝ`. -/
theorem coordJacobianMatrix_comp {ψ φ : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hψ : DifferentiableAt ℝ ψ (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    coordJacobianMatrix (ψ ∘ φ) x = coordJacobianMatrix ψ (φ x) * coordJacobianMatrix φ x := by
  simpa only [← coordJacobianMatrixOf_eq_coordJacobianMatrix] using
    coordJacobianMatrixOf_comp hψ hφ

end RectangularJacobian

/-! ### Coordinate Poisson maps and the Jacobian congruence criterion -/

section PoissonMapDefs

variable {m n p : ℕ}

/-- A map `φ : (Fin m → ℝ) → Fin n → ℝ` is a coordinate Poisson map from `J₁` to `J₂` if it
intertwines the brackets of all differentiable observables:
$\{f, g\}_{J_2}(\varphi(x)) = \{f \circ \varphi, g \circ \varphi\}_{J_1}(x)$. -/
@[expose]
def IsPoissonMap (J₁ : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (J₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (φ : (Fin m → ℝ) → Fin n → ℝ) : Prop :=
  ∀ f g : (Fin n → ℝ) → ℝ, Differentiable ℝ f → Differentiable ℝ g →
    ∀ x : Fin m → ℝ, noncanonicalBracket J₂ f g (φ x) = noncanonicalBracket J₁ (f ∘ φ) (g ∘ φ) x

theorem isPoissonMap_def (J₁ : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (J₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (φ : (Fin m → ℝ) → Fin n → ℝ) :
    IsPoissonMap J₁ J₂ φ =
      (∀ f g : (Fin n → ℝ) → ℝ, Differentiable ℝ f → Differentiable ℝ g →
        ∀ x : Fin m → ℝ,
          noncanonicalBracket J₂ f g (φ x) = noncanonicalBracket J₁ (f ∘ φ) (g ∘ φ) x) := by rfl

@[grind =] theorem isPoissonMap_iff {J₁ : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {J₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {φ : (Fin m → ℝ) → Fin n → ℝ} :
    IsPoissonMap J₁ J₂ φ ↔
      ∀ f g : (Fin n → ℝ) → ℝ, Differentiable ℝ f → Differentiable ℝ g →
        ∀ x : Fin m → ℝ,
          noncanonicalBracket J₂ f g (φ x) = noncanonicalBracket J₁ (f ∘ φ) (g ∘ φ) x := by rfl

/-- The identity map on `Fin n → ℝ` is a Poisson map for any operator field `J`. -/
theorem isPoissonMap_id (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    IsPoissonMap J J id := fun _ _ _ _ _ ↦ rfl

/-- Composition of coordinate Poisson maps: if `φ` is a differentiable Poisson map from `J₂` to
`J₃` and `ψ` is a Poisson map from `J₁` to `J₂`, then `φ ∘ ψ` is a Poisson map from `J₁` to `J₃`. -/
theorem IsPoissonMap.comp {J₁ : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {J₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {J₃ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    {φ : (Fin n → ℝ) → Fin p → ℝ} {ψ : (Fin m → ℝ) → Fin n → ℝ}
    (hφ : IsPoissonMap J₂ J₃ φ) (hψ : IsPoissonMap J₁ J₂ ψ) (hdφ : Differentiable ℝ φ) :
    IsPoissonMap J₁ J₃ (φ ∘ ψ) := fun f g hf hg x ↦ by
  rw [Function.comp_apply, hφ f g hf hg (ψ x), hψ (f ∘ φ) (g ∘ φ) (hf.comp hdφ) (hg.comp hdφ) x]
  rfl

/-- The bracket of coordinate projections `y ↦ y i` and `y ↦ y j` extracts entry `J x i j`. -/
theorem noncanonicalBracket_coord (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (x : Fin n → ℝ) :
    noncanonicalBracket J (fun y ↦ y i) (fun y ↦ y j) x = J x i j := by
  rw [noncanonicalBracket_apply, grad_coord, grad_coord]
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

end PoissonMapDefs

section Congruence

variable {m n : ℕ} {J₁ : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
  {J₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {φ : (Fin m → ℝ) → Fin n → ℝ}

/-- Necessary Jacobian congruence condition: every Poisson map satisfies
$\mathrm{D}\varphi(x)\,J_1(x)\,\mathrm{D}\varphi(x)^\top = J_2(\varphi(x))$ pointwise. -/
theorem IsPoissonMap.coordJacobianMatrixOf_mul_transpose (hP : IsPoissonMap J₁ J₂ φ)
    (x : Fin m → ℝ) :
    coordJacobianMatrixOf φ x * J₁ x * (coordJacobianMatrixOf φ x).transpose = J₂ (φ x) := by
  ext i j
  have hcoord := hP (fun y ↦ y i) (fun y ↦ y j) (differentiable_apply i) (differentiable_apply j) x
  rw [noncanonicalBracket_coord] at hcoord
  rw [hcoord, noncanonicalBracket_apply, Function.comp_def, Function.comp_def, Matrix.mul_assoc,
    Matrix.mul_apply]
  simp only [dotProduct, Matrix.mulVec, grad_apply, Matrix.mul_apply, Matrix.transpose_apply,
    coordJacobianMatrixOf_apply]

/-- Sufficient Jacobian congruence condition: a differentiable map `φ` satisfying
$\mathrm{D}\varphi(x)\,J_1(x)\,\mathrm{D}\varphi(x)^\top = J_2(\varphi(x))$ everywhere is a
coordinate Poisson map. -/
theorem isPoissonMap_of_coordJacobianMatrixOf (hφ : Differentiable ℝ φ)
    (hmat : ∀ x : Fin m → ℝ,
      coordJacobianMatrixOf φ x * J₁ x * (coordJacobianMatrixOf φ x).transpose = J₂ (φ x)) :
    IsPoissonMap J₁ J₂ φ := fun f g hf hg x ↦ by
  rw [noncanonicalBracket_apply, noncanonicalBracket_apply,
    grad_comp_eq_transpose_mulVec (hf (φ x)) (hφ x),
    grad_comp_eq_transpose_mulVec (hg (φ x)) (hφ x), Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat x]

/-- **Jacobian congruence theorem** for coordinate Poisson maps: a differentiable map `φ` is a
Poisson map from `J₁` to `J₂` if and only if
$\mathrm{D}\varphi(x)\,J_1(x)\,\mathrm{D}\varphi(x)^\top = J_2(\varphi(x))$ for every `x`. -/
theorem isPoissonMap_iff_coordJacobianMatrixOf (hφ : Differentiable ℝ φ) :
    IsPoissonMap J₁ J₂ φ ↔
      ∀ x : Fin m → ℝ,
        coordJacobianMatrixOf φ x * J₁ x * (coordJacobianMatrixOf φ x).transpose = J₂ (φ x) :=
  ⟨fun hP ↦ hP.coordJacobianMatrixOf_mul_transpose, isPoissonMap_of_coordJacobianMatrixOf hφ⟩

/-- Square-matrix specialization of `isPoissonMap_iff_coordJacobianMatrixOf` when `m = n`. -/
theorem isPoissonMap_iff_coordJacobianMatrix {J₁' J₂' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {φ' : (Fin n → ℝ) → Fin n → ℝ} (hφ : Differentiable ℝ φ') :
    IsPoissonMap J₁' J₂' φ' ↔
      ∀ x : Fin n → ℝ,
        coordJacobianMatrix φ' x * J₁' x * (coordJacobianMatrix φ' x).transpose = J₂' (φ' x) := by
  simpa only [coordJacobianMatrixOf_eq_coordJacobianMatrix] using
    isPoissonMap_iff_coordJacobianMatrixOf (J₁ := J₁') (J₂ := J₂') hφ

/-- Hamiltonian vector field pushforward: a differentiable Poisson map `φ` carries the Hamiltonian
vector field of `H ∘ φ` under `J₁` to the Hamiltonian vector field of `H` under `J₂` at `φ x`. -/
theorem IsPoissonMap.coordJacobianMatrixOf_mulVec_hamiltonianVec {H : (Fin n → ℝ) → ℝ}
    (hP : IsPoissonMap J₁ J₂ φ) (hφ : Differentiable ℝ φ) (hH : Differentiable ℝ H)
    (x : Fin m → ℝ) :
    (coordJacobianMatrixOf φ x).mulVec (noncanonicalHamiltonianVec J₁ (H ∘ φ) x) =
      noncanonicalHamiltonianVec J₂ H (φ x) := by
  rw [noncanonicalHamiltonianVec_def, noncanonicalHamiltonianVec_def,
    grad_comp_eq_transpose_mulVec (hH (φ x)) (hφ x), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hP.coordJacobianMatrixOf_mul_transpose x]

/-- Square-matrix specialization of `IsPoissonMap.coordJacobianMatrixOf_mulVec_hamiltonianVec`. -/
theorem IsPoissonMap.coordJacobianMatrix_mulVec_hamiltonianVec
    {J₁' J₂' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {φ' : (Fin n → ℝ) → Fin n → ℝ}
    {H : (Fin n → ℝ) → ℝ} (hP : IsPoissonMap J₁' J₂' φ') (hφ : Differentiable ℝ φ')
    (hH : Differentiable ℝ H) (x : Fin n → ℝ) :
    (coordJacobianMatrix φ' x).mulVec (noncanonicalHamiltonianVec J₁' (H ∘ φ') x) =
      noncanonicalHamiltonianVec J₂' H (φ' x) := by
  simpa only [coordJacobianMatrixOf_eq_coordJacobianMatrix] using
    hP.coordJacobianMatrixOf_mulVec_hamiltonianVec hφ hH x

end Congruence

/-! ### Pushforward of Poisson operator fields, Casimirs, and trajectory conservation -/

section Pushforward

variable {m n : ℕ} {J₁ : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
  {J₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {φ : (Fin m → ℝ) → Fin n → ℝ}

/-- When every matrix entry `y ↦ J y i j` is differentiable and `g, h` are `C^2`, the bracket
`noncanonicalBracket J g h` is globally differentiable. -/
theorem differentiable_noncanonicalBracket {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {g h : (Fin n → ℝ) → ℝ} (hJ : ∀ i j : Fin n, Differentiable ℝ (fun y ↦ J y i j))
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    Differentiable ℝ (noncanonicalBracket J g h) := by
  have hfn : noncanonicalBracket J g h =
      fun y ↦ ∑ i : Fin n, ∑ j : Fin n, J y i j * (partialDeriv i g y * partialDeriv j h y) :=
    funext fun y ↦ by
      simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec, grad_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfn]
  exact fun y ↦ DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    (hJ i j y).mul ((differentiable_partialDeriv hg i y).mul (differentiable_partialDeriv hh j y))

/-- Pushforward of skew-symmetry along a surjective coordinate Poisson map. -/
theorem IsSkewSymmetricOperatorField.of_isPoissonMap_surjective
    (hJ₁ : IsSkewSymmetricOperatorField J₁) (hP : IsPoissonMap J₁ J₂ φ)
    (hsurj : Function.Surjective φ) : IsSkewSymmetricOperatorField J₂ := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [← hP.coordJacobianMatrixOf_mul_transpose x, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, hJ₁ x, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Pushforward of `IsPoissonOperatorField` along a surjective `C^2` coordinate Poisson map onto
an operator field `J₂` with differentiable entries. -/
theorem IsPoissonOperatorField.of_isPoissonMap_surjective (hJ₁ : IsPoissonOperatorField J₁)
    (hP : IsPoissonMap J₁ J₂ φ) (hφ : ContDiff ℝ 2 φ) (hsurj : Function.Surjective φ)
    (hJ₂ : ∀ i j : Fin n, Differentiable ℝ (fun y ↦ J₂ y i j)) :
    IsPoissonOperatorField J₂ := by
  refine ⟨hJ₁.1.of_isPoissonMap_surjective hP hsurj, fun f g h hf hg hh y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  have hpull : ∀ a b c : (Fin n → ℝ) → ℝ,
      ContDiff ℝ 2 a → ContDiff ℝ 2 b → ContDiff ℝ 2 c →
      noncanonicalBracket J₂ a (noncanonicalBracket J₂ b c) (φ x) =
        noncanonicalBracket J₁ (a ∘ φ) (noncanonicalBracket J₁ (b ∘ φ) (c ∘ φ)) x :=
    fun a b c ha hb hc ↦ by
      have hbc : (noncanonicalBracket J₂ b c) ∘ φ = noncanonicalBracket J₁ (b ∘ φ) (c ∘ φ) :=
        funext fun z ↦ hP b c (hb.differentiable (by norm_num))
          (hc.differentiable (by norm_num)) z
      rw [hP a (noncanonicalBracket J₂ b c) (ha.differentiable (by norm_num))
        (differentiable_noncanonicalBracket hJ₂ hb hc) x, hbc]
  rw [jacobiator_apply, hpull f g h hf hg hh, hpull g h f hg hh hf, hpull h f g hh hf hg,
    ← jacobiator_apply]
  exact hJ₁.2 (f ∘ φ) (g ∘ φ) (h ∘ φ) (hf.comp hφ) (hg.comp hφ) (hh.comp hφ) x

/-- Matrix-congruence version of `IsPoissonOperatorField.of_isPoissonMap_surjective` for a
surjective `C^2` map `φ` and `C^1` target operator entries `J₂`. -/
theorem IsPoissonOperatorField.of_coordJacobianMatrixOf_surjective
    (hJ₁ : IsPoissonOperatorField J₁) (hφ : ContDiff ℝ 2 φ) (hsurj : Function.Surjective φ)
    (hmat : ∀ x : Fin m → ℝ,
      coordJacobianMatrixOf φ x * J₁ x * (coordJacobianMatrixOf φ x).transpose = J₂ (φ x))
    (hJ₂ : ∀ i j : Fin n, ContDiff ℝ 1 (fun y ↦ J₂ y i j)) :
    IsPoissonOperatorField J₂ :=
  hJ₁.of_isPoissonMap_surjective
    (isPoissonMap_of_coordJacobianMatrixOf (hφ.differentiable (by norm_num)) hmat)
    hφ hsurj fun i j ↦ (hJ₂ i j).differentiable one_ne_zero

private lemma differentiable_dotProduct_const (v : Fin n → ℝ) :
    Differentiable ℝ (fun z : Fin n → ℝ ↦ dotProduct v z) :=
  fun x ↦ DifferentiableAt.fun_sum fun k _ ↦ (differentiableAt_apply k x).const_mul (v k)

private lemma grad_dotProduct_const (v x : Fin n → ℝ) :
    grad (fun z : Fin n → ℝ ↦ dotProduct v z) x = v := by
  ext i
  have hsum : (fun z : Fin n → ℝ ↦ dotProduct v z) = fun z ↦ ∑ k : Fin n, v k * z k := by rfl
  rw [grad_apply, hsum, partialDeriv_finset_sum Finset.univ i
    (fun k _ ↦ (differentiableAt_apply k x).const_mul (v k))]
  have hcongr : (∑ k : Fin n, partialDeriv i (fun z : Fin n → ℝ ↦ v k * z k) x) =
      ∑ k : Fin n, v k * (Pi.single k (1 : ℝ) : Fin n → ℝ) i :=
    Finset.sum_congr rfl fun k _ ↦ by rw [partialDeriv_const_mul, ← grad_apply, grad_coord]
  rw [hcongr]
  simp [Pi.single_apply]

/-- Descent of Casimir invariants along a surjective coordinate Poisson map: if `C` is
differentiable and `C ∘ φ` is a Casimir invariant of `J₁`, then `C` is a Casimir invariant of
`J₂`. -/
theorem IsPoissonMap.isCasimirInvariant_of_comp (hP : IsPoissonMap J₁ J₂ φ)
    (hsurj : Function.Surjective φ) {C : (Fin n → ℝ) → ℝ} (hC : Differentiable ℝ C)
    (hCφ : IsCasimirInvariant J₁ (C ∘ φ)) : IsCasimirInvariant J₂ C := by
  intro H y
  obtain ⟨x, rfl⟩ := hsurj y
  let Hlin : (Fin n → ℝ) → ℝ := fun z ↦ dotProduct (grad H (φ x)) z
  have hbr : noncanonicalBracket J₂ C H (φ x) = noncanonicalBracket J₂ C Hlin (φ x) := by
    rw [noncanonicalBracket_apply, noncanonicalBracket_apply, grad_dotProduct_const]
  rw [hbr, hP C Hlin hC (differentiable_dotProduct_const (grad H (φ x))) x]
  exact hCφ (Hlin ∘ φ) x

/-- If `φ` is a differentiable coordinate Poisson map admitting a differentiable two-sided inverse
`ψ`, then `ψ` is also a coordinate Poisson map. -/
theorem IsPoissonMap.symm_of_inverse {ψ : (Fin n → ℝ) → Fin m → ℝ}
    (hP : IsPoissonMap J₁ J₂ φ) (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (hleft : ψ ∘ φ = id) (hright : φ ∘ ψ = id) : IsPoissonMap J₂ J₁ ψ := by
  refine isPoissonMap_of_coordJacobianMatrixOf hψ fun y ↦ ?_
  have hφψ : φ (ψ y) = y := congrFun hright y
  have hBA : coordJacobianMatrixOf ψ (φ (ψ y)) * coordJacobianMatrixOf φ (ψ y) = 1 := by
    rw [← coordJacobianMatrixOf_comp (hψ (φ (ψ y))) (hφ (ψ y)), hleft, coordJacobianMatrixOf_id]
  rw [hφψ] at hBA
  calc coordJacobianMatrixOf ψ y * J₂ y * (coordJacobianMatrixOf ψ y).transpose
      = coordJacobianMatrixOf ψ y * J₂ (φ (ψ y)) * (coordJacobianMatrixOf ψ y).transpose := by
          rw [hφψ]
    _ = coordJacobianMatrixOf ψ y *
          (coordJacobianMatrixOf φ (ψ y) * J₁ (ψ y) * (coordJacobianMatrixOf φ (ψ y)).transpose) *
          (coordJacobianMatrixOf ψ y).transpose := by
          rw [hP.coordJacobianMatrixOf_mul_transpose (ψ y)]
    _ = (coordJacobianMatrixOf ψ y * coordJacobianMatrixOf φ (ψ y)) * J₁ (ψ y) *
          (coordJacobianMatrixOf ψ y * coordJacobianMatrixOf φ (ψ y)).transpose := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = J₁ (ψ y) := by rw [hBA, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]

/-- Under a differentiable bijection `φ` with differentiable inverse `ψ`, a differentiable
observable `C` is a Casimir invariant of `J₂` if and only if `C ∘ φ` is a Casimir invariant of
`J₁`. -/
theorem IsPoissonMap.isCasimirInvariant_comp_iff {ψ : (Fin n → ℝ) → Fin m → ℝ}
    (hP : IsPoissonMap J₁ J₂ φ) (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (hleft : ψ ∘ φ = id) (hright : φ ∘ ψ = id) {C : (Fin n → ℝ) → ℝ} (hC : Differentiable ℝ C) :
    IsCasimirInvariant J₂ C ↔ IsCasimirInvariant J₁ (C ∘ φ) := by
  refine ⟨fun hC₂ ↦ ?_, hP.isCasimirInvariant_of_comp (fun y ↦ ⟨ψ y, congrFun hright y⟩) hC⟩
  have hPψ : IsPoissonMap J₂ J₁ ψ := hP.symm_of_inverse hφ hψ hleft hright
  have hcomp : (C ∘ φ) ∘ ψ = C := by rw [Function.comp_assoc, hright, Function.comp_id]
  exact hPψ.isCasimirInvariant_of_comp (fun x ↦ ⟨φ x, congrFun hleft x⟩) (hC.comp hφ)
    (hcomp.symm ▸ hC₂)

end Pushforward

section TrajectoryConservation

variable {n : ℕ} {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}

/-- Time derivative of a differentiable observable `F` along an integral curve `γ` of the
Hamiltonian vector field $X_H(x) = J(x)\,\nabla H(x)$ equals $\{F, H\}_J(\gamma(t))$. -/
theorem hasDerivAt_comp_noncanonicalHamiltonianVec {H F : (Fin n → ℝ) → ℝ}
    {γ : ℝ → Fin n → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ F (γ t))
    (hγ : HasDerivAt γ (noncanonicalHamiltonianVec J H (γ t)) t) :
    HasDerivAt (F ∘ γ) (noncanonicalBracket J F H (γ t)) t := by
  have hd := hF.hasFDerivAt.comp_hasDerivAt t hγ
  rwa [fderiv_apply_eq_dotProduct_grad, ← hamiltonianLieDeriv_apply,
    hamiltonianLieDeriv_eq_noncanonicalBracket] at hd

/-- **Casimir trajectory conservation**: every differentiable Casimir invariant `C` of `J` is
constant along every integral curve `γ : ℝ → (Fin n → ℝ)` of `noncanonicalHamiltonianVec J H`. -/
theorem IsCasimirInvariant.eq_of_hasDerivAt {C H : (Fin n → ℝ) → ℝ} {γ : ℝ → Fin n → ℝ}
    (hC : IsCasimirInvariant J C) (hCd : Differentiable ℝ C)
    (hγ : ∀ t : ℝ, HasDerivAt γ (noncanonicalHamiltonianVec J H (γ t)) t) (t : ℝ) :
    C (γ t) = C (γ 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (C ∘ γ) 0 s := fun s ↦ by
    simpa only [hC H (γ s)] using hasDerivAt_comp_noncanonicalHamiltonianVec (hCd (γ s)) (hγ s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- **Hamiltonian energy conservation along trajectories**: for any skew-symmetric operator field
`J`, every differentiable Hamiltonian `H` is constant along every integral curve `γ` of
`noncanonicalHamiltonianVec J H`. -/
theorem IsSkewSymmetricOperatorField.hamiltonian_eq_of_hasDerivAt {H : (Fin n → ℝ) → ℝ}
    {γ : ℝ → Fin n → ℝ} (hJ : IsSkewSymmetricOperatorField J) (hHd : Differentiable ℝ H)
    (hγ : ∀ t : ℝ, HasDerivAt γ (noncanonicalHamiltonianVec J H (γ t)) t) (t : ℝ) :
    H (γ t) = H (γ 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (H ∘ γ) 0 s := fun s ↦ by
    simpa only [hJ.noncanonicalBracket_self H (γ s)] using
      hasDerivAt_comp_noncanonicalHamiltonianVec (hHd (γ s)) (hγ s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

end TrajectoryConservation

/-! ### Symplectic shear, scaling sharpness, and nonlinear parabolic pushforward witnesses -/

section Witnesses

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i :=
  fun i ↦ by fin_cases i; exacts [h0, h1]

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  fun i ↦ by fin_cases i; exacts [h0, h1, h2]

/-- Planar symplectic shear `(x₀, x₁) ↦ (x₀ + a x₁, x₁)` on `Fin 2 → ℝ`. -/
@[expose]
def symplecticShear2D (a : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then x 0 + a * x 1 else x 1

theorem symplecticShear2D_def (a : ℝ) (x : Fin 2 → ℝ) :
    symplecticShear2D a x = fun i ↦ if i = 0 then x 0 + a * x 1 else x 1 := by rfl

@[simp, grind =] theorem symplecticShear2D_apply (a : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    symplecticShear2D a x i = if i = 0 then x 0 + a * x 1 else x 1 := by rfl

/-- Positive witness: for every shear parameter `a : ℝ`, `symplecticShear2D a` is a coordinate
Poisson map for the canonical symplectic structure `stdSymplecticMatrix2D` on `Fin 2 → ℝ`. -/
theorem isPoissonMap_symplecticShear2D (a : ℝ) :
    IsPoissonMap (fun _ ↦ stdSymplecticMatrix2D) (fun _ ↦ stdSymplecticMatrix2D)
      (symplecticShear2D a) := by
  have hd : Differentiable ℝ (symplecticShear2D a) :=
    differentiable_pi.mpr <| forall_fin_two
      (by change Differentiable ℝ fun y : Fin 2 → ℝ ↦ y 0 + a * y 1; fun_prop)
      (by change Differentiable ℝ fun y : Fin 2 → ℝ ↦ y 1; fun_prop)
  rw [isPoissonMap_iff_coordJacobianMatrix hd]
  intro x
  have hjac : coordJacobianMatrix (symplecticShear2D a) x =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then a else if i = j then 1 else 0 := by
    refine Matrix.ext <| forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_)
    · change partialDeriv 0 (fun y : Fin 2 → ℝ ↦ y 0 + a * y 1) x = 1
      rw [partialDeriv_add 0 (differentiableAt_apply 0 x) (by fun_prop), partialDeriv_coord_self,
        partialDeriv_const_mul, partialDeriv_coord_of_ne (by decide)]; ring
    · change partialDeriv 1 (fun y : Fin 2 → ℝ ↦ y 0 + a * y 1) x = a
      rw [partialDeriv_add 1 (differentiableAt_apply 0 x) (by fun_prop),
        partialDeriv_coord_of_ne (by decide), partialDeriv_const_mul, partialDeriv_coord_self]; ring
    · exact partialDeriv_coord_of_ne (by decide) x
    · exact partialDeriv_coord_self 1 x
  rw [hjac]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, stdSymplecticMatrix2D_apply]

/-- Negative witness: uniform dilation `x ↦ (2 : ℝ) • x` on `Fin 2 → ℝ` is not a Poisson map for
`stdSymplecticMatrix2D` (it scales the Poisson bracket by $4 \neq 1$). -/
theorem not_isPoissonMap_two_smul_stdSymplecticMatrix2D :
    ¬ IsPoissonMap (fun _ ↦ stdSymplecticMatrix2D) (fun _ ↦ stdSymplecticMatrix2D)
      (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) := by
  intro hP
  have hmat := congrFun (congrFun (hP.coordJacobianMatrixOf_mul_transpose 0) 1) 0
  have hd0 : partialDeriv (0 : Fin 2) (fun y : Fin 2 → ℝ ↦ 2 * y 0) 0 = 2 := by
    rw [partialDeriv_const_mul, partialDeriv_coord_self, mul_one]
  have hd1 : partialDeriv (1 : Fin 2) (fun y : Fin 2 → ℝ ↦ 2 * y 1) 0 = 2 := by
    rw [partialDeriv_const_mul, partialDeriv_coord_self, mul_one]
  have hd01 : partialDeriv (1 : Fin 2) (fun y : Fin 2 → ℝ ↦ 2 * y 0) 0 = 0 := by
    rw [partialDeriv_const_mul, partialDeriv_coord_of_ne (by decide), mul_zero]
  have hd10 : partialDeriv (0 : Fin 2) (fun y : Fin 2 → ℝ ↦ 2 * y 1) 0 = 0 := by
    rw [partialDeriv_const_mul, partialDeriv_coord_of_ne (by decide), mul_zero]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    coordJacobianMatrixOf_apply, Pi.smul_apply, smul_eq_mul, stdSymplecticMatrix2D_apply,
    hd0, hd1, hd01, hd10] at hmat
  norm_num at hmat

private def rank2PoissonMatrix3D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

private theorem rank2PoissonMatrix3D_apply (i j : Fin 3) :
    rank2PoissonMatrix3D i j =
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by rfl

private def parabolicPoissonLift3D (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then x 0 else if i = 1 then x 1 else x 0 ^ 2 + x 1 ^ 2 + x 2

private theorem parabolicPoissonLift3D_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    parabolicPoissonLift3D x i =
      if i = 0 then x 0 else if i = 1 then x 1 else x 0 ^ 2 + x 1 ^ 2 + x 2 := by rfl

private def parabolicPoissonInv3D (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then y 0 else if i = 1 then y 1 else y 2 - y 0 ^ 2 - y 1 ^ 2

private def affinePoissonField3D (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1 else if i = 0 ∧ j = 2 then -2 * y 1
    else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then 2 * y 0
    else if i = 2 ∧ j = 0 then 2 * y 1 else if i = 2 ∧ j = 1 then -2 * y 0 else 0

private theorem affinePoissonField3D_apply (y : Fin 3 → ℝ) (i j : Fin 3) :
    affinePoissonField3D y i j =
      if i = 0 ∧ j = 1 then -1 else if i = 0 ∧ j = 2 then -2 * y 1
      else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then 2 * y 0
      else if i = 2 ∧ j = 0 then 2 * y 1 else if i = 2 ∧ j = 1 then -2 * y 0 else 0 := by rfl

private lemma contDiff_parabolicPoissonLift3D : ContDiff ℝ 2 parabolicPoissonLift3D :=
  contDiff_pi.mpr <| forall_fin_three
    (by change ContDiff ℝ 2 fun y : Fin 3 → ℝ ↦ y 0; fun_prop)
    (by change ContDiff ℝ 2 fun y : Fin 3 → ℝ ↦ y 1; fun_prop)
    (by change ContDiff ℝ 2 fun y : Fin 3 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2 + y 2; fun_prop)

private lemma differentiable_parabolicPoissonInv3D : Differentiable ℝ parabolicPoissonInv3D :=
  differentiable_pi.mpr <| forall_fin_three
    (by change Differentiable ℝ fun y : Fin 3 → ℝ ↦ y 0; fun_prop)
    (by change Differentiable ℝ fun y : Fin 3 → ℝ ↦ y 1; fun_prop)
    (by change Differentiable ℝ fun y : Fin 3 → ℝ ↦ y 2 - y 0 ^ 2 - y 1 ^ 2; fun_prop)

private lemma parabolicPoissonInv3D_comp_lift :
    parabolicPoissonInv3D ∘ parabolicPoissonLift3D = id :=
  funext fun x ↦ funext <| forall_fin_three rfl rfl
    (by change (x 0 ^ 2 + x 1 ^ 2 + x 2) - x 0 ^ 2 - x 1 ^ 2 = x 2; ring)

private lemma parabolicPoissonLift3D_comp_inv :
    parabolicPoissonLift3D ∘ parabolicPoissonInv3D = id :=
  funext fun y ↦ funext <| forall_fin_three rfl rfl
    (by change y 0 ^ 2 + y 1 ^ 2 + (y 2 - y 0 ^ 2 - y 1 ^ 2) = y 2; ring)

private theorem isPoissonMap_parabolicPoissonLift3D :
    IsPoissonMap (fun _ ↦ rank2PoissonMatrix3D) affinePoissonField3D parabolicPoissonLift3D := by
  rw [isPoissonMap_iff_coordJacobianMatrix
    (contDiff_parabolicPoissonLift3D.differentiable (by norm_num))]
  intro x
  have hsq : ∀ a : Fin 3, partialDeriv a (fun y : Fin 3 → ℝ ↦ y a ^ 2) x = 2 * x a := fun a ↦ by
    have hpow : (fun y : Fin 3 → ℝ ↦ y a ^ 2) = fun y ↦ y a * y a := funext fun y ↦ sq (y a)
    rw [hpow, partialDeriv_mul a (differentiableAt_apply a x) (differentiableAt_apply a x),
      partialDeriv_coord_self]; ring
  have hsq_ne : ∀ {a b : Fin 3}, a ≠ b → partialDeriv a (fun y : Fin 3 → ℝ ↦ y b ^ 2) x = 0 :=
    fun {a b} hab ↦ by
      have hpow : (fun y : Fin 3 → ℝ ↦ y b ^ 2) = fun y ↦ y b * y b := funext fun y ↦ sq (y b)
      rw [hpow, partialDeriv_mul a (differentiableAt_apply b x) (differentiableAt_apply b x),
        partialDeriv_coord_of_ne hab]; ring
  have hjac : coordJacobianMatrix parabolicPoissonLift3D x = Matrix.of fun i j : Fin 3 ↦
      if i = 2 ∧ j = 0 then 2 * x 0 else if i = 2 ∧ j = 1 then 2 * x 1
      else if i = j then 1 else 0 := by
    refine Matrix.ext <| forall_fin_three
      (forall_fin_three (partialDeriv_coord_self 0 x)
        (partialDeriv_coord_of_ne (by decide) x) (partialDeriv_coord_of_ne (by decide) x))
      (forall_fin_three (partialDeriv_coord_of_ne (by decide) x)
        (partialDeriv_coord_self 1 x) (partialDeriv_coord_of_ne (by decide) x))
      (forall_fin_three ?_ ?_ ?_)
    · change partialDeriv 0 (fun y : Fin 3 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2 + y 2) x = 2 * x 0
      rw [partialDeriv_add 0 (by fun_prop) (differentiableAt_apply 2 x),
        partialDeriv_add 0 (by fun_prop) (by fun_prop), hsq 0, hsq_ne (by decide),
        partialDeriv_coord_of_ne (by decide)]; ring
    · change partialDeriv 1 (fun y : Fin 3 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2 + y 2) x = 2 * x 1
      rw [partialDeriv_add 1 (by fun_prop) (differentiableAt_apply 2 x),
        partialDeriv_add 1 (by fun_prop) (by fun_prop), hsq_ne (by decide), hsq 1,
        partialDeriv_coord_of_ne (by decide)]; ring
    · change partialDeriv 2 (fun y : Fin 3 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2 + y 2) x = 1
      rw [partialDeriv_add 2 (by fun_prop) (differentiableAt_apply 2 x),
        partialDeriv_add 2 (by fun_prop) (by fun_prop), hsq_ne (by decide), hsq_ne (by decide),
        partialDeriv_coord_self]; ring
  rw [hjac]
  refine Matrix.ext <| forall_fin_three (forall_fin_three ?_ ?_ ?_)
    (forall_fin_three ?_ ?_ ?_) (forall_fin_three ?_ ?_ ?_) <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, rank2PoissonMatrix3D_apply,
      affinePoissonField3D_apply, parabolicPoissonLift3D_apply]
  ring

private theorem isPoissonOperatorField_affinePoissonField3D :
    IsPoissonOperatorField affinePoissonField3D := by
  have hconst : IsPoissonOperatorField (fun _ : Fin 3 → ℝ ↦ rank2PoissonMatrix3D) :=
    isPoissonOperatorField_const_of_transpose_eq_neg (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rank2PoissonMatrix3D_apply])
  have hsurj : Function.Surjective parabolicPoissonLift3D :=
    fun y ↦ ⟨parabolicPoissonInv3D y, congrFun parabolicPoissonLift3D_comp_inv y⟩
  have hdiff : ∀ i j : Fin 3, Differentiable ℝ (fun y ↦ affinePoissonField3D y i j) :=
    forall_fin_three
      (forall_fin_three
        (by change Differentiable ℝ fun _ : Fin 3 → ℝ ↦ (0 : ℝ); fun_prop)
        (by change Differentiable ℝ fun _ : Fin 3 → ℝ ↦ (-1 : ℝ); fun_prop)
        (by change Differentiable ℝ fun y : Fin 3 → ℝ ↦ -2 * y 1; fun_prop))
      (forall_fin_three
        (by change Differentiable ℝ fun _ : Fin 3 → ℝ ↦ (1 : ℝ); fun_prop)
        (by change Differentiable ℝ fun _ : Fin 3 → ℝ ↦ (0 : ℝ); fun_prop)
        (by change Differentiable ℝ fun y : Fin 3 → ℝ ↦ 2 * y 0; fun_prop))
      (forall_fin_three
        (by change Differentiable ℝ fun y : Fin 3 → ℝ ↦ 2 * y 1; fun_prop)
        (by change Differentiable ℝ fun y : Fin 3 → ℝ ↦ -2 * y 0; fun_prop)
        (by change Differentiable ℝ fun _ : Fin 3 → ℝ ↦ (0 : ℝ); fun_prop))
  exact hconst.of_isPoissonMap_surjective isPoissonMap_parabolicPoissonLift3D
    contDiff_parabolicPoissonLift3D hsurj hdiff

private theorem isCasimirInvariant_parabolicCasimir_affinePoissonField3D :
    IsCasimirInvariant affinePoissonField3D (fun y : Fin 3 → ℝ ↦ y 2 - y 0 ^ 2 - y 1 ^ 2) := by
  have hskew : IsSkewSymmetricOperatorField (fun _ : Fin 3 → ℝ ↦ rank2PoissonMatrix3D) :=
    fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [rank2PoissonMatrix3D_apply]
  have hcas₁ : IsCasimirInvariant (fun _ : Fin 3 → ℝ ↦ rank2PoissonMatrix3D) (fun x ↦ x 2) :=
    hskew.isCasimirInvariant_of_grad_isKernelField fun x ↦ by
      rw [grad_coord]
      ext i; fin_cases i <;> simp [rank2PoissonMatrix3D_apply, Matrix.mulVec, dotProduct]
  have hcomp : ((fun y : Fin 3 → ℝ ↦ y 2 - y 0 ^ 2 - y 1 ^ 2) ∘ parabolicPoissonLift3D) =
      fun x ↦ x 2 := funext fun x ↦ by
    change (x 0 ^ 2 + x 1 ^ 2 + x 2) - x 0 ^ 2 - x 1 ^ 2 = x 2; ring
  have hC : Differentiable ℝ (fun y : Fin 3 → ℝ ↦ y 2 - y 0 ^ 2 - y 1 ^ 2) := by fun_prop
  exact (isPoissonMap_parabolicPoissonLift3D.isCasimirInvariant_comp_iff
    (contDiff_parabolicPoissonLift3D.differentiable (by norm_num))
    differentiable_parabolicPoissonInv3D parabolicPoissonInv3D_comp_lift
    parabolicPoissonLift3D_comp_inv hC).mpr (hcomp.symm ▸ hcas₁)

/-- Combined non-vacuity witness: there exists a non-constant Poisson operator field on
`Fin 3 → ℝ` obtained as the pushforward of a constant Poisson operator along a nonlinear
diffeomorphism, together with a non-constant smooth Casimir invariant. -/
theorem exists_nonconst_isPoissonOperatorField_pushforward :
    ∃ (J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (C : (Fin 3 → ℝ) → ℝ),
      IsPoissonOperatorField J ∧ (∃ x y, J x ≠ J y) ∧
        IsCasimirInvariant J C ∧ (∃ x y, C x ≠ C y) := by
  refine ⟨affinePoissonField3D, fun y ↦ y 2 - y 0 ^ 2 - y 1 ^ 2,
    isPoissonOperatorField_affinePoissonField3D, ⟨0, Pi.single 0 1, fun h ↦ ?_⟩,
    isCasimirInvariant_parabolicCasimir_affinePoissonField3D, ⟨0, Pi.single 2 1, by simp⟩⟩
  have h12 := congrFun (congrFun h 1) 2
  simp [affinePoissonField3D_apply] at h12

end Witnesses

end PaperLib.Dynamics
