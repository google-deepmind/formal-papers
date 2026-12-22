module

public import PaperLib.Analysis.Metaplectic.TimeFrequencyShift
public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Canonical Symplectic Transformations of Hamiltonian ODEs

Reusable infrastructure (under standard Lean axioms) for symplectic coordinate transformations of
Hamiltonian ODEs on finite-dimensional phase spaces `E × E` and coordinate phase spaces
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Phase-space Jacobian**: `Dynamics.phaseJacobian`,
  `Dynamics.toEuclideanCLM_phaseJacobian`, `Dynamics.toEuclideanCLM_phaseJacobian_apply`,
  `Dynamics.phaseJacobian_apply`, `Dynamics.phaseJacobian_id`, `Dynamics.phaseJacobian_comp`,
  `Dynamics.phaseJacobian_transpose_mul_stdSymplecticMatrix_mul_iff` (reusing
  `Metaplectic.stdSymplecticMatrix`, `Metaplectic.phaseSpaceEquiv`,
  `Metaplectic.symplecticForm`, and
  `Metaplectic.mem_symplecticGroup_iff_transpose_mul_stdSymplecticMatrix`).
- **Symplectic maps on open sets**: `Dynamics.IsCanonicalMapOn`, `Dynamics.IsCanonicalMap`,
  `Dynamics.isCanonicalMapOn_iff`, `Dynamics.isCanonicalMap_iff`,
  `Dynamics.isCanonicalMapOn_univ`, `Dynamics.IsCanonicalMapOn.mono`,
  `Dynamics.isCanonicalMapOn_id`, `Dynamics.IsCanonicalMapOn.comp`,
  `Dynamics.IsCanonicalMapOn.symm`, `Dynamics.isCanonicalMapOn_iff_of_invOn`,
  `Dynamics.isCanonicalMapOn_iff_jacobian_transpose_mul_J_mul`,
  `Dynamics.isCanonicalMapOn_iff_phaseJacobian_mem_symplecticGroup`.
- **Hamiltonian ODEs & Theorem VI.2.8**: `Dynamics.IsHamiltonianODECurveOn`,
  `Dynamics.isHamiltonianODECurveOn_iff`,
  `Dynamics.stdSymplecticForm_hamiltonianVectorField_eq_gradient`,
  `Dynamics.phaseSpaceEquiv_symm_hamiltonianVectorField`,
  `Dynamics.isHamiltonianODECurveOn_iff_hasDerivAt_gradient`,
  `Dynamics.IsHamiltonianODECurveOn.comp_of_isCanonicalMapOn`,
  `Dynamics.IsHamiltonianODECurveOn.comp_symm_of_isCanonicalMapOn`,
  `Dynamics.isHamiltonianODECurveOn_comp_iff_of_isCanonicalMapOn`,
  `Dynamics.isHamiltonianODECurveOn_comp_iff_of_continuousAt`,
  `Dynamics.isHamiltonianODECurveOn_comp_iff_of_contDiffOn`,
  `Dynamics.isHamiltonianODECurveOn_comp_iff_of_isOpen`,
  `Dynamics.isHamiltonianODECurveOn_comp_iff_of_isCanonicalMap`,
  `Dynamics.isCanonicalMapOn_of_preserves_hamiltonianODECurveOn`,
  `Dynamics.isCanonicalMapOn_iff_preserves_hamiltonianODECurveOn`.
- **Position-independent reduction**: `Dynamics.isHamiltonianODECurveOn_comp_affine_of_eqOn`.
- **Witnesses**: `Dynamics.isCanonicalMap_shear`,
  `Dynamics.isHamiltonianODECurveOn_shear_harmonic`, `Dynamics.not_isCanonicalMap_scaling`,
  `Dynamics.exists_not_preserves_hamiltonianODECurveOn_scaling`.

## References

* Tingwei Meng, Zhen Zhang, Jérôme Darbon, George Em Karniadakis, *SympOCnet: Solving Optimal
  Control Problems with Applications to High-Dimensional Multiagent Path Planning Problems*,
  arXiv:2201.05475 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Set
open scoped InnerProductSpace Matrix Topology

/-! ### Phase-Space Jacobian -/

section SymplecticMatrix

/-- The $(2n) \times (2n)$ Jacobian matrix of a map `φ` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` at `z` via
`Metaplectic.phaseSpaceEquiv (Fin n)` in the orthonormal basis
`EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ`. -/
noncomputable def phaseJacobian {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ)
    ((Metaplectic.phaseSpaceEquiv (Fin n)).symm.toContinuousLinearMap.comp
      ((fderiv ℝ φ z).comp
        (Metaplectic.phaseSpaceEquiv (Fin n)).toContinuousLinearMap)).toLinearMap

/-- Definitional equation for `Dynamics.phaseJacobian`. -/
lemma phaseJacobian_def {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    phaseJacobian φ z =
      LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ)
        ((Metaplectic.phaseSpaceEquiv (Fin n)).symm.toContinuousLinearMap.comp
          ((fderiv ℝ φ z).comp
            (Metaplectic.phaseSpaceEquiv (Fin n)).toContinuousLinearMap)).toLinearMap := by
  rfl

/-- The continuous linear map associated to `Dynamics.phaseJacobian φ z` is `fderiv ℝ φ z`
conjugated by `Metaplectic.phaseSpaceEquiv (Fin n)`. -/
@[simp]
lemma toEuclideanCLM_phaseJacobian {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (phaseJacobian φ z) =
      (Metaplectic.phaseSpaceEquiv (Fin n)).symm.toContinuousLinearMap.comp
        ((fderiv ℝ φ z).comp (Metaplectic.phaseSpaceEquiv (Fin n)).toContinuousLinearMap) := by
  ext1 w
  simp [Matrix.toEuclideanCLM, phaseJacobian_def]

/-- Applying `Matrix.toEuclideanCLM (𝕜 := ℝ) (phaseJacobian φ z)` to
`(Metaplectic.phaseSpaceEquiv (Fin n)).symm v` gives
`(Metaplectic.phaseSpaceEquiv (Fin n)).symm (fderiv ℝ φ z v)`. -/
lemma toEuclideanCLM_phaseJacobian_apply {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (phaseJacobian φ z)
        ((Metaplectic.phaseSpaceEquiv (Fin n)).symm v) =
      (Metaplectic.phaseSpaceEquiv (Fin n)).symm (fderiv ℝ φ z v) := by
  simp [toEuclideanCLM_phaseJacobian]

/-- Entrywise formula for `Dynamics.phaseJacobian` in
`EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ`. -/
lemma phaseJacobian_apply {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i j : Fin n ⊕ Fin n) :
    phaseJacobian φ z i j =
      ⟪EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ i,
        (Metaplectic.phaseSpaceEquiv (Fin n)).symm (fderiv ℝ φ z
          (Metaplectic.phaseSpaceEquiv (Fin n)
            (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ j)))⟫_ℝ := by
  rw [phaseJacobian_def, LinearMap.toMatrixOrthonormal_apply_apply]; rfl

/-- The Jacobian matrix of the identity map is the identity matrix. -/
@[simp]
lemma phaseJacobian_id {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    phaseJacobian id z = 1 := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n ⊕ Fin n))
  ext1 w
  simp [toEuclideanCLM_phaseJacobian]

/-- Chain rule for `Dynamics.phaseJacobian`. -/
lemma phaseJacobian_comp {n : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ (ψ z)) (hψ : DifferentiableAt ℝ ψ z) :
    phaseJacobian (φ ∘ ψ) z = phaseJacobian φ (ψ z) * phaseJacobian ψ z := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n ⊕ Fin n))
  rw [map_mul]
  ext1 w
  simp [ContinuousLinearMap.mul_def, fderiv_comp z hφ hψ]

/-- The matrix equation `J_φᵀ J J_φ = J` at `z` is equivalent to preservation of
`TauCeti.stdSymplecticForm` by `fderiv ℝ φ z`. -/
theorem phaseJacobian_transpose_mul_stdSymplecticMatrix_mul_iff {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (phaseJacobian φ z)ᵀ * Metaplectic.stdSymplecticMatrix (Fin n) * phaseJacobian φ z =
        Metaplectic.stdSymplecticMatrix (Fin n) ↔
      ∀ u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) =
          TauCeti.stdSymplecticForm u v := by
  have hstd : ∀ u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ⟪(Metaplectic.phaseSpaceEquiv (Fin n)).symm u,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Metaplectic.stdSymplecticMatrix (Fin n))
          ((Metaplectic.phaseSpaceEquiv (Fin n)).symm v)⟫_ℝ =
        TauCeti.stdSymplecticForm u v := fun u v ↦ by
    change ⟪(Metaplectic.phaseSpaceEquiv (Fin n)).symm u,
      Matrix.toEuclideanLin (Metaplectic.stdSymplecticMatrix (Fin n))
        ((Metaplectic.phaseSpaceEquiv (Fin n)).symm v)⟫_ℝ = _
    rw [← Metaplectic.symplecticForm_eq_inner_stdSymplecticMatrix]
    simp only [Metaplectic.phaseSpaceEquiv_symm_apply, Metaplectic.symplecticForm_phaseSpaceMk,
      TauCeti.stdSymplecticForm_apply]
  have hpair : ∀ u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ⟪(Metaplectic.phaseSpaceEquiv (Fin n)).symm u, Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((phaseJacobian φ z)ᵀ * Metaplectic.stdSymplecticMatrix (Fin n) * phaseJacobian φ z)
        ((Metaplectic.phaseSpaceEquiv (Fin n)).symm v)⟫_ℝ =
        TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) := by
    intro u v
    have hstar : Matrix.toEuclideanCLM (𝕜 := ℝ) ((phaseJacobian φ z)ᵀ) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (phaseJacobian φ z)).adjoint := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose, map_star]
      rfl
    rw [map_mul, map_mul, hstar]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, toEuclideanCLM_phaseJacobian_apply]
    exact hstd (fderiv ℝ φ z u) (fderiv ℝ φ z v)
  constructor
  · intro h u v; rw [← hpair u v, h, hstd u v]
  · intro h
    apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n ⊕ Fin n))
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
    obtain ⟨u, rfl⟩ := (Metaplectic.phaseSpaceEquiv (Fin n)).symm.surjective x
    obtain ⟨v, rfl⟩ := (Metaplectic.phaseSpaceEquiv (Fin n)).symm.surjective y
    rw [hpair u v, h u v, hstd u v]

end SymplecticMatrix

/-! ### Symplectic Maps on Open Sets -/

section SymplecticMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A map `φ : E × E → E × E` is symplectic on a set `U` if it is differentiable at every point of
`U` and its Fréchet derivative preserves `TauCeti.stdSymplecticForm` at every point of `U`. -/
def IsCanonicalMapOn (φ : E × E → E × E) (U : Set (E × E)) : Prop :=
  (∀ z ∈ U, DifferentiableAt ℝ φ z) ∧ ∀ z ∈ U, ∀ u v : E × E,
    TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) = TauCeti.stdSymplecticForm u v

/-- Definitional equation for `Dynamics.IsCanonicalMapOn`. -/
lemma isCanonicalMapOn_def (φ : E × E → E × E) (U : Set (E × E)) :
    IsCanonicalMapOn φ U = ((∀ z ∈ U, DifferentiableAt ℝ φ z) ∧ ∀ z ∈ U, ∀ u v : E × E,
      TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) =
        TauCeti.stdSymplecticForm u v) := by rfl

@[simp, grind =] lemma isCanonicalMapOn_iff {φ : E × E → E × E} {U : Set (E × E)} :
    IsCanonicalMapOn φ U ↔ (∀ z ∈ U, DifferentiableAt ℝ φ z) ∧ ∀ z ∈ U, ∀ u v : E × E,
      TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) =
        TauCeti.stdSymplecticForm u v := Iff.rfl

/-- A map `φ : E × E → E × E` is globally symplectic if it is symplectic on `Set.univ`. -/
def IsCanonicalMap (φ : E × E → E × E) : Prop := IsCanonicalMapOn φ Set.univ

/-- Definitional equation for `Dynamics.IsCanonicalMap`. -/
lemma isCanonicalMap_def (φ : E × E → E × E) :
    IsCanonicalMap φ = IsCanonicalMapOn φ Set.univ := by rfl

/-- Global symplecticity coincides with symplecticity on `Set.univ`. -/
lemma isCanonicalMapOn_univ {φ : E × E → E × E} :
    IsCanonicalMapOn φ Set.univ ↔ IsCanonicalMap φ := Iff.rfl

@[simp, grind =] lemma isCanonicalMap_iff {φ : E × E → E × E} :
    IsCanonicalMap φ ↔ Differentiable ℝ φ ∧ ∀ z u v : E × E,
      TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) =
        TauCeti.stdSymplecticForm u v := by
  simp [IsCanonicalMap, Differentiable]

lemma IsCanonicalMapOn.differentiableAt {φ : E × E → E × E} {U : Set (E × E)}
    (hφ : IsCanonicalMapOn φ U) {z : E × E} (hz : z ∈ U) : DifferentiableAt ℝ φ z :=
  hφ.1 z hz

lemma IsCanonicalMapOn.apply {φ : E × E → E × E} {U : Set (E × E)}
    (hφ : IsCanonicalMapOn φ U) {z : E × E} (hz : z ∈ U) (u v : E × E) :
    TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) = TauCeti.stdSymplecticForm u v :=
  hφ.2 z hz u v

lemma IsCanonicalMap.differentiable {φ : E × E → E × E} (hφ : IsCanonicalMap φ) :
    Differentiable ℝ φ :=
  fun z ↦ hφ.1 z (mem_univ z)

lemma IsCanonicalMap.apply {φ : E × E → E × E} (hφ : IsCanonicalMap φ) (z u v : E × E) :
    TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) = TauCeti.stdSymplecticForm u v :=
  hφ.2 z (mem_univ z) u v

lemma IsCanonicalMap.isCanonicalMapOn {φ : E × E → E × E} (hφ : IsCanonicalMap φ)
    (U : Set (E × E)) : IsCanonicalMapOn φ U :=
  ⟨fun z _ ↦ hφ.1 z (mem_univ z), fun z _ u v ↦ hφ.2 z (mem_univ z) u v⟩

lemma IsCanonicalMapOn.mono {φ : E × E → E × E} {U₁ U₂ : Set (E × E)}
    (hφ : IsCanonicalMapOn φ U₂) (hsub : U₁ ⊆ U₂) : IsCanonicalMapOn φ U₁ :=
  ⟨fun z hz ↦ hφ.1 z (hsub hz), fun z hz u v ↦ hφ.2 z (hsub hz) u v⟩

/-- The identity map is symplectic on every set `U`. -/
theorem isCanonicalMapOn_id (U : Set (E × E)) : IsCanonicalMapOn (id : E × E → E × E) U :=
  ⟨fun _ _ ↦ differentiableAt_id, fun _ _ u v ↦ by simp⟩

/-- The identity map is globally symplectic. -/
theorem isCanonicalMap_id : IsCanonicalMap (id : E × E → E × E) :=
  isCanonicalMapOn_id Set.univ

/-- Composition of symplectic maps is symplectic on the domain. -/
theorem IsCanonicalMapOn.comp {φ₁ φ₂ : E × E → E × E} {U V : Set (E × E)}
    (hφ₂ : IsCanonicalMapOn φ₂ V) (hφ₁ : IsCanonicalMapOn φ₁ U) (hUV : MapsTo φ₁ U V) :
    IsCanonicalMapOn (φ₂ ∘ φ₁) U := by
  refine ⟨fun z hz ↦ (hφ₂.differentiableAt (hUV hz)).comp z (hφ₁.differentiableAt hz),
    fun z hz u v ↦ ?_⟩
  rw [fderiv_comp z (hφ₂.differentiableAt (hUV hz)) (hφ₁.differentiableAt hz)]
  exact (hφ₂.apply (hUV hz) _ _).trans (hφ₁.apply hz u v)

/-- Composition of globally symplectic maps is globally symplectic. -/
theorem IsCanonicalMap.comp {φ₁ φ₂ : E × E → E × E}
    (hφ₂ : IsCanonicalMap φ₂) (hφ₁ : IsCanonicalMap φ₁) : IsCanonicalMap (φ₂ ∘ φ₁) :=
  IsCanonicalMapOn.comp hφ₂ hφ₁ (mapsTo_univ _ _)

/-- Finite iterates of a globally symplectic map are globally symplectic. -/
theorem IsCanonicalMap.iterate {φ : E × E → E × E} (hφ : IsCanonicalMap φ) (k : ℕ) :
    IsCanonicalMap (φ^[k]) := by
  induction k with
  | zero => exact isCanonicalMap_id
  | succ m ih => rw [Function.iterate_succ']; exact hφ.comp ih

/-- For differentiable maps satisfying `ψ (φ x) = x` on an open set `U`, the composition of their
Fréchet derivatives at `z ∈ U` is the identity operator. -/
lemma fderiv_comp_eq_id_of_invOn {φ ψ : E × E → E × E} {U : Set (E × E)}
    (hU : IsOpen U) (hl : LeftInvOn ψ φ U) {z : E × E} (hz : z ∈ U)
    (hφd : DifferentiableAt ℝ φ z) (hψd : DifferentiableAt ℝ ψ (φ z)) :
    (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z) = ContinuousLinearMap.id ℝ (E × E) := by
  have hev : ψ ∘ φ =ᶠ[𝓝 z] id := Filter.Eventually.mono (hU.mem_nhds hz) fun _ hx ↦ hl hx
  rw [← fderiv_comp z hψd hφd, hev.fderiv_eq, fderiv_id]

/-- The inverse of a differentiable symplectic map between open sets is symplectic on the target
open set. -/
theorem IsCanonicalMapOn.symm {φ ψ : E × E → E × E} {U V : Set (E × E)}
    (hV : IsOpen V) (hψφ : MapsTo ψ V U) (hr : RightInvOn ψ φ V)
    (hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w) (hφ : IsCanonicalMapOn φ U) :
    IsCanonicalMapOn ψ V := by
  refine ⟨hψd, fun w hw u v ↦ ?_⟩
  have hcomp : (fderiv ℝ φ (ψ w)).comp (fderiv ℝ ψ w) = ContinuousLinearMap.id ℝ (E × E) :=
    fderiv_comp_eq_id_of_invOn hV hr hw (hψd w hw) (hφ.differentiableAt (hψφ hw))
  have hinv : ∀ x : E × E, fderiv ℝ φ (ψ w) (fderiv ℝ ψ w x) = x := fun x ↦
    congrArg (fun L : (E × E) →L[ℝ] (E × E) ↦ L x) hcomp
  calc
    TauCeti.stdSymplecticForm (fderiv ℝ ψ w u) (fderiv ℝ ψ w v)
        = TauCeti.stdSymplecticForm
            (fderiv ℝ φ (ψ w) (fderiv ℝ ψ w u)) (fderiv ℝ φ (ψ w) (fderiv ℝ ψ w v)) :=
          (hφ.apply (hψφ hw) _ _).symm
    _ = TauCeti.stdSymplecticForm u v := by rw [hinv u, hinv v]

/-- Mutual differentiable inverses between open sets `U` and `V` are symplectic simultaneously. -/
theorem isCanonicalMapOn_iff_of_invOn {φ ψ : E × E → E × E} {U V : Set (E × E)}
    (hU : IsOpen U) (hV : IsOpen V) (hφψ : MapsTo φ U V) (hψφ : MapsTo ψ V U)
    (hl : LeftInvOn ψ φ U) (hr : RightInvOn ψ φ V)
    (hφd : ∀ z ∈ U, DifferentiableAt ℝ φ z) (hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w) :
    IsCanonicalMapOn φ U ↔ IsCanonicalMapOn ψ V :=
  ⟨fun hφ ↦ hφ.symm hV hψφ hr hψd, fun hψ ↦ hψ.symm hU hφψ hl hφd⟩

/-- The global inverse of a differentiable globally symplectic map is globally symplectic. -/
theorem IsCanonicalMap.symm {φ ψ : E × E → E × E}
    (hr : Function.RightInverse ψ φ) (hψd : Differentiable ℝ ψ) (hφ : IsCanonicalMap φ) :
    IsCanonicalMap ψ :=
  IsCanonicalMapOn.symm isOpen_univ (mapsTo_univ _ _) (fun w _ ↦ hr w) (fun w _ ↦ hψd w) hφ

/-- A map on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` is symplectic on `U` iff it is
differentiable on `U` and its Jacobian matrix satisfies `J_φᵀ J J_φ = J` on `U`. -/
theorem isCanonicalMapOn_iff_jacobian_transpose_mul_J_mul {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    IsCanonicalMapOn φ U ↔ (∀ z ∈ U, DifferentiableAt ℝ φ z) ∧ ∀ z ∈ U,
      (phaseJacobian φ z)ᵀ * Metaplectic.stdSymplecticMatrix (Fin n) * phaseJacobian φ z =
        Metaplectic.stdSymplecticMatrix (Fin n) := by
  simp only [isCanonicalMapOn_iff, phaseJacobian_transpose_mul_stdSymplecticMatrix_mul_iff]

/-- A map on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` is symplectic on `U` iff it is
differentiable on `U` and its Jacobian matrix lies in `Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem isCanonicalMapOn_iff_phaseJacobian_mem_symplecticGroup {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    IsCanonicalMapOn φ U ↔ (∀ z ∈ U, DifferentiableAt ℝ φ z) ∧
      ∀ z ∈ U, phaseJacobian φ z ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  simp only [isCanonicalMapOn_iff_jacobian_transpose_mul_J_mul,
    Metaplectic.mem_symplecticGroup_iff_transpose_mul_stdSymplecticMatrix]

end SymplecticMap

/-! ### Hamiltonian ODEs and Canonical Coordinate Changes -/

section HamiltonianODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A curve `z : ℝ → E × E` is a Hamiltonian ODE solution curve for `H` on a time set `I` if at
every `s ∈ I`, `z` has derivative `(TauCeti.stdSymplecticForm).hamiltonianVectorField H (z s)`. -/
def IsHamiltonianODECurveOn (H : E × E → ℝ) (z : ℝ → E × E) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, HasDerivAt z ((TauCeti.stdSymplecticForm (V := E)).hamiltonianVectorField H (z s)) s

/-- Definitional equation for `Dynamics.IsHamiltonianODECurveOn`. -/
lemma isHamiltonianODECurveOn_def (H : E × E → ℝ) (z : ℝ → E × E) (I : Set ℝ) :
    IsHamiltonianODECurveOn H z I = (∀ s ∈ I,
      HasDerivAt z ((TauCeti.stdSymplecticForm (V := E)).hamiltonianVectorField H (z s)) s) := by
  rfl

@[simp, grind =] lemma isHamiltonianODECurveOn_iff {H : E × E → ℝ} {z : ℝ → E × E} {I : Set ℝ} :
    IsHamiltonianODECurveOn H z I ↔ ∀ s ∈ I,
      HasDerivAt z ((TauCeti.stdSymplecticForm (V := E)).hamiltonianVectorField H (z s)) s :=
  Iff.rfl

lemma IsHamiltonianODECurveOn.mono {H : E × E → ℝ} {z : ℝ → E × E} {I₁ I₂ : Set ℝ}
    (hz : IsHamiltonianODECurveOn H z I₂) (hsub : I₁ ⊆ I₂) :
    IsHamiltonianODECurveOn H z I₁ := fun s hs ↦ hz s (hsub hs)

/-- Where `H : E × E → ℝ` is differentiable at `z`, its standard Hamiltonian vector field equals
`(∇_p H(z), -∇_x H(z))`. -/
theorem stdSymplecticForm_hamiltonianVectorField_eq_gradient {H : E × E → ℝ} {z : E × E}
    (hH : DifferentiableAt ℝ H z) :
    (TauCeti.stdSymplecticForm (V := E)).hamiltonianVectorField H z =
      (gradient (fun p ↦ H (z.1, p)) z.2, -gradient (fun q ↦ H (q, z.2)) z.1) := by
  have hf1 : HasFDerivAt (fun q ↦ H (q, z.2))
      ((fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ E E)) z.1 :=
    hH.hasFDerivAt.comp z.1 (hasFDerivAt_id z.1 |>.prodMk (hasFDerivAt_const z.2 z.1))
  have hf2 : HasFDerivAt (fun p ↦ H (z.1, p))
      ((fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ E E)) z.2 :=
    hH.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  refine TauCeti.stdSymplecticForm_hamiltonianVectorField ?_
  convert hH.hasFDerivAt using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = ContinuousLinearMap.inl ℝ E E v.1 + ContinuousLinearMap.inr ℝ E E v.2 := by
    ext <;> simp
  rw [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, innerSL_apply_apply,
    inner_gradient_left, inner_gradient_left, hf1.fderiv, hf2.fderiv]
  conv_rhs => rw [hv]
  simp only [ContinuousLinearMap.comp_apply, map_add]

/-- On `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`, the standard Hamiltonian vector
field equals `J ∇H(z)` under `(Metaplectic.phaseSpaceEquiv (Fin n)).symm`. -/
theorem phaseSpaceEquiv_symm_hamiltonianVectorField {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hH : DifferentiableAt ℝ H z) :
    (Metaplectic.phaseSpaceEquiv (Fin n)).symm
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField H z) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Metaplectic.stdSymplecticMatrix (Fin n))
        (Metaplectic.phaseSpaceMk
          (gradient (fun q ↦ H (q, z.2)) z.1) (gradient (fun p ↦ H (z.1, p)) z.2)) := by
  change _ = Matrix.toEuclideanLin (Metaplectic.stdSymplecticMatrix (Fin n)) _
  rw [stdSymplecticForm_hamiltonianVectorField_eq_gradient hH,
    Metaplectic.toEuclideanLin_stdSymplecticMatrix]
  simp

/-- Along points where `H` is differentiable, `Dynamics.IsHamiltonianODECurveOn H z I` is
equivalent to Hamilton's equations `x'(s) = ∇_p H(x(s), p(s))`, `p'(s) = -∇_x H(x(s), p(s))`. -/
theorem isHamiltonianODECurveOn_iff_hasDerivAt_gradient {H : E × E → ℝ} {z : ℝ → E × E}
    {I : Set ℝ} (hH : ∀ s ∈ I, DifferentiableAt ℝ H (z s)) :
    IsHamiltonianODECurveOn H z I ↔ ∀ s ∈ I,
      HasDerivAt (fun t ↦ (z t).1) (gradient (fun p ↦ H ((z s).1, p)) (z s).2) s ∧
        HasDerivAt (fun t ↦ (z t).2) (-gradient (fun q ↦ H (q, (z s).2)) (z s).1) s := by
  refine forall₂_congr fun s hs ↦ ?_
  rw [stdSymplecticForm_hamiltonianVectorField_eq_gradient (hH s hs)]
  exact ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun h ↦ h.1.prodMk h.2⟩

/-- Pointwise pushforward of any Hamiltonian vector field by a symplectic coordinate change
between open sets `U` and `V`, with no differentiability assumption on `H`. -/
theorem fderiv_comp_hamiltonianVectorField_of_isCanonicalMapOn {φ ψ : E × E → E × E}
    {U V : Set (E × E)} (hU : IsOpen U) (hV : IsOpen V) (hφψ : MapsTo φ U V)
    (hl : LeftInvOn ψ φ U) (hr : RightInvOn ψ φ V)
    (hφ : IsCanonicalMapOn φ U) (hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w)
    (H : E × E → ℝ) {z : E × E} (hz : z ∈ U) :
    fderiv ℝ φ z ((TauCeti.stdSymplecticForm (V := E)).hamiltonianVectorField H z) =
      (TauCeti.stdSymplecticForm (V := E)).hamiltonianVectorField (H ∘ ψ) (φ z) := by
  have hφd : DifferentiableAt ℝ φ z := hφ.differentiableAt hz
  have hψφd : DifferentiableAt ℝ ψ (φ z) := hψd (φ z) (hφψ hz)
  have hφ_at : DifferentiableAt ℝ φ (ψ (φ z)) := by rwa [hl hz]
  have hAB : (fderiv ℝ φ z).comp (fderiv ℝ ψ (φ z)) = ContinuousLinearMap.id ℝ (E × E) := by
    simpa [hl hz] using fderiv_comp_eq_id_of_invOn hV hr (hφψ hz) hψφd hφ_at
  have hevH : (H ∘ ψ) ∘ φ =ᶠ[𝓝 z] H :=
    Filter.Eventually.mono (hU.mem_nhds hz) fun _ hx ↦ by simp only [Function.comp_apply, hl hx]
  have hfderiv : fderiv ℝ H z = (fderiv ℝ (H ∘ ψ) (φ z)).comp (fderiv ℝ φ z) := by
    by_cases hHz : DifferentiableAt ℝ H z
    · have hHψ : DifferentiableAt ℝ (H ∘ ψ) (φ z) :=
        DifferentiableAt.comp (φ z) (by rwa [hl hz]) hψφd
      rw [← fderiv_comp z hHψ hφd, hevH.fderiv_eq]
    · have hHψ : ¬ DifferentiableAt ℝ (H ∘ ψ) (φ z) := fun hHψ ↦
        hHz ((hHψ.comp z hφd).congr_of_eventuallyEq hevH.symm)
      rw [fderiv_zero_of_not_differentiableAt hHz, fderiv_zero_of_not_differentiableAt hHψ,
        ContinuousLinearMap.zero_comp]
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  have hv : v = fderiv ℝ φ z (fderiv ℝ ψ (φ z) v) :=
    (congrArg (fun L : (E × E) →L[ℝ] (E × E) ↦ L v) hAB).symm
  conv_lhs => rw [hv]
  rw [hφ.apply hz, TauCeti.SymplecticForm.apply_hamiltonianVectorField, hfderiv,
    ContinuousLinearMap.comp_apply, ← hv]

/-- **Forward coordinate transformation of Hamiltonian ODEs**: if `φ : U → V` is symplectic with
differentiable inverse `ψ : V → U` on open sets `U, V`, then any solution curve `z` in `U` of
`H` maps to a solution curve `φ ∘ z` of `H ∘ ψ`. -/
theorem IsHamiltonianODECurveOn.comp_of_isCanonicalMapOn {φ ψ : E × E → E × E}
    {U V : Set (E × E)} (hU : IsOpen U) (hV : IsOpen V) (hφψ : MapsTo φ U V)
    (hl : LeftInvOn ψ φ U) (hr : RightInvOn ψ φ V)
    (hφ : IsCanonicalMapOn φ U) (hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w)
    {H : E × E → ℝ} {z : ℝ → E × E} {I : Set ℝ} (hz : MapsTo z I U)
    (hode : IsHamiltonianODECurveOn H z I) :
    IsHamiltonianODECurveOn (H ∘ ψ) (φ ∘ z) I := by
  intro s hs
  have hcomp := (hφ.differentiableAt (hz hs)).hasFDerivAt.comp_hasDerivAt s (hode s hs)
  rwa [fderiv_comp_hamiltonianVectorField_of_isCanonicalMapOn
    hU hV hφψ hl hr hφ hψd H (hz hs)] at hcomp

/-- **Pullback coordinate transformation of Hamiltonian ODEs**: if `φ : U → V` is symplectic with
differentiable inverse `ψ : V → U` on open sets `U, V`, then any solution curve `w` in `V` of
`H ∘ ψ` pulls back to a solution curve `ψ ∘ w` of `H`. -/
theorem IsHamiltonianODECurveOn.comp_symm_of_isCanonicalMapOn {φ ψ : E × E → E × E}
    {U V : Set (E × E)} (hU : IsOpen U) (hV : IsOpen V)
    (hψφ : MapsTo ψ V U) (hl : LeftInvOn ψ φ U) (hr : RightInvOn ψ φ V)
    (hφ : IsCanonicalMapOn φ U) (hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w)
    {H : E × E → ℝ} {w : ℝ → E × E} {I : Set ℝ} (hw : MapsTo w I V)
    (hode : IsHamiltonianODECurveOn (H ∘ ψ) w I) :
    IsHamiltonianODECurveOn H (ψ ∘ w) I := by
  have hψ : IsCanonicalMapOn ψ V := hφ.symm hV hψφ hr hψd
  have hback :=
    hode.comp_of_isCanonicalMapOn hV hU hψφ hr hl hψ (fun _ hz ↦ hφ.differentiableAt hz) hw
  intro s hs
  have hev : (H ∘ ψ) ∘ φ =ᶠ[𝓝 (ψ (w s))] H :=
    Filter.Eventually.mono (hU.mem_nhds (hψφ (hw hs))) fun _ hx ↦ by
      simp only [Function.comp_apply, hl hx]
  have hs0 := hback s hs
  change HasDerivAt (ψ ∘ w)
    ((TauCeti.stdSymplecticForm (V := E)).hamiltonianVectorField ((H ∘ ψ) ∘ φ) (ψ (w s))) s at hs0
  rwa [TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hev] at hs0

/-- **Coordinate invariance of Hamiltonian ODEs (forward direction of Hairer–Lubich–Wanner
Theorem VI.2.8)**: when `z` stays in `U` on a neighborhood of each `s ∈ I`, `z` solves the
Hamiltonian ODE for `H` on `I` iff `φ ∘ z` solves the Hamiltonian ODE for `H ∘ ψ` on `I`. -/
theorem isHamiltonianODECurveOn_comp_iff_of_isCanonicalMapOn {φ ψ : E × E → E × E}
    {U V : Set (E × E)} (hU : IsOpen U) (hV : IsOpen V) (hφψ : MapsTo φ U V)
    (hψφ : MapsTo ψ V U) (hl : LeftInvOn ψ φ U) (hr : RightInvOn ψ φ V)
    (hφ : IsCanonicalMapOn φ U) (hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w)
    {H : E × E → ℝ} {z : ℝ → E × E} {I : Set ℝ}
    (hzu : ∀ s ∈ I, ∀ᶠ t in 𝓝 s, z t ∈ U) :
    IsHamiltonianODECurveOn H z I ↔ IsHamiltonianODECurveOn (H ∘ ψ) (φ ∘ z) I := by
  have hz : MapsTo z I U := fun s hs ↦ (hzu s hs).self_of_nhds
  refine ⟨fun hode ↦ hode.comp_of_isCanonicalMapOn hU hV hφψ hl hr hφ hψd hz,
    fun hode s hs ↦ ?_⟩
  have hback := hode.comp_symm_of_isCanonicalMapOn hU hV hψφ hl hr hφ hψd
    (fun _ ht ↦ hφψ (hz ht)) s hs
  have hback' :
      HasDerivAt (ψ ∘ fun x ↦ φ (z x))
        ((TauCeti.stdSymplecticForm (V := E)).hamiltonianVectorField H (z s)) s := by
    simpa [Function.comp_apply, hl (hz hs)] using hback
  have hev : (ψ ∘ fun x ↦ φ (z x)) =ᶠ[𝓝 s] z := (hzu s hs).mono fun _ ht ↦ hl ht
  exact hback'.congr_of_eventuallyEq hev.symm

/-- Corollary of `Dynamics.isHamiltonianODECurveOn_comp_iff_of_isCanonicalMapOn` when `z` maps
`I` into `U` and is continuous at every point of `I`. -/
theorem isHamiltonianODECurveOn_comp_iff_of_continuousAt {φ ψ : E × E → E × E}
    {U V : Set (E × E)} (hU : IsOpen U) (hV : IsOpen V) (hφψ : MapsTo φ U V)
    (hψφ : MapsTo ψ V U) (hl : LeftInvOn ψ φ U) (hr : RightInvOn ψ φ V)
    (hφ : IsCanonicalMapOn φ U) (hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w)
    {H : E × E → ℝ} {z : ℝ → E × E} {I : Set ℝ}
    (hz : MapsTo z I U) (hzc : ∀ s ∈ I, ContinuousAt z s) :
    IsHamiltonianODECurveOn H z I ↔ IsHamiltonianODECurveOn (H ∘ ψ) (φ ∘ z) I :=
  isHamiltonianODECurveOn_comp_iff_of_isCanonicalMapOn hU hV hφψ hψφ hl hr hφ hψd
    fun s hs ↦ (hzc s hs).preimage_mem_nhds (hU.mem_nhds (hz hs))

/-- Corollary of `Dynamics.isHamiltonianODECurveOn_comp_iff_of_isCanonicalMapOn` for an open
time set `I` and `MapsTo z I U`. -/
theorem isHamiltonianODECurveOn_comp_iff_of_isOpen {φ ψ : E × E → E × E}
    {U V : Set (E × E)} (hU : IsOpen U) (hV : IsOpen V) (hφψ : MapsTo φ U V)
    (hψφ : MapsTo ψ V U) (hl : LeftInvOn ψ φ U) (hr : RightInvOn ψ φ V)
    (hφ : IsCanonicalMapOn φ U) (hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w)
    {H : E × E → ℝ} {z : ℝ → E × E} {I : Set ℝ} (hI : IsOpen I) (hz : MapsTo z I U) :
    IsHamiltonianODECurveOn H z I ↔ IsHamiltonianODECurveOn (H ∘ ψ) (φ ∘ z) I :=
  isHamiltonianODECurveOn_comp_iff_of_isCanonicalMapOn hU hV hφψ hψφ hl hr hφ hψd
    fun _ hs ↦ Filter.Eventually.mono (hI.mem_nhds hs) fun _ ht ↦ hz ht

/-- Textbook `ContDiffOn ℝ 1` corollary for coordinate invariance of Hamiltonian ODEs under
a $C^1$-diffeomorphic symplectic coordinate change between open sets `U` and `V`. -/
theorem isHamiltonianODECurveOn_comp_iff_of_contDiffOn {φ ψ : E × E → E × E}
    {U V : Set (E × E)} (hU : IsOpen U) (hV : IsOpen V) (hφψ : MapsTo φ U V)
    (hψφ : MapsTo ψ V U) (hl : LeftInvOn ψ φ U) (hr : RightInvOn ψ φ V)
    (hφ1 : ContDiffOn ℝ 1 φ U) (hψ1 : ContDiffOn ℝ 1 ψ V)
    (hsymp : ∀ z ∈ U, ∀ u v : E × E,
      TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) = TauCeti.stdSymplecticForm u v)
    {H : E × E → ℝ} {z : ℝ → E × E} {I : Set ℝ}
    (hz : MapsTo z I U) (hzc : ∀ s ∈ I, ContinuousAt z s) :
    IsHamiltonianODECurveOn H z I ↔ IsHamiltonianODECurveOn (H ∘ ψ) (φ ∘ z) I :=
  isHamiltonianODECurveOn_comp_iff_of_continuousAt hU hV hφψ hψφ hl hr
    ⟨fun _ hmem ↦ (hφ1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hmem), hsymp⟩
    (fun _ hmem ↦ (hψ1.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hmem))
    hz hzc

/-- Global version of coordinate invariance of Hamiltonian ODEs on `E × E`. -/
theorem isHamiltonianODECurveOn_comp_iff_of_isCanonicalMap {φ ψ : E × E → E × E}
    (hl : Function.LeftInverse ψ φ) (hr : Function.RightInverse ψ φ)
    (hφ : IsCanonicalMap φ) (hψd : Differentiable ℝ ψ)
    (H : E × E → ℝ) (z : ℝ → E × E) (I : Set ℝ) :
    IsHamiltonianODECurveOn H z I ↔ IsHamiltonianODECurveOn (H ∘ ψ) (φ ∘ z) I :=
  isHamiltonianODECurveOn_comp_iff_of_isCanonicalMapOn isOpen_univ isOpen_univ
    (mapsTo_univ _ _) (mapsTo_univ _ _) (fun x _ ↦ hl x) (fun y _ ↦ hr y)
    hφ (fun w _ ↦ hψd w) (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ mem_univ _)

/-- **Converse of Hairer–Lubich–Wanner Theorem VI.2.8**: if a differentiable map `φ : U → V`
with differentiable left inverse `ψ` on `U` sends every integral curve on a small ball around `0`
of every `C^∞` Hamiltonian `H` to an integral curve of `H ∘ ψ`, then `φ` is symplectic on `U`. -/
theorem isCanonicalMapOn_of_preserves_hamiltonianODECurveOn {φ ψ : E × E → E × E}
    {U V : Set (E × E)} (hU : IsOpen U) (hφψ : MapsTo φ U V) (hl : LeftInvOn ψ φ U)
    (hφd : ∀ z ∈ U, DifferentiableAt ℝ φ z) (hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w)
    (hpres : ∀ (H : E × E → ℝ), ContDiff ℝ ⊤ H → ∀ (r : ℝ), 0 < r → ∀ (z : ℝ → E × E),
      MapsTo z (Metric.ball (0 : ℝ) r) U → IsHamiltonianODECurveOn H z (Metric.ball 0 r) →
      IsHamiltonianODECurveOn (H ∘ ψ) (φ ∘ z) (Metric.ball 0 r)) :
    IsCanonicalMapOn φ U := by
  refine ⟨hφd, fun z₀ hz₀ u v ↦ ?_⟩
  let H : E × E → ℝ := fun y ↦ TauCeti.stdSymplecticForm (V := E) u y
  have hH_clm : H = (TauCeti.stdSymplecticForm (V := E)).toBilinForm.toContinuousBilinearMap u :=
    rfl
  have hH_smooth : ContDiff ℝ ⊤ H := by rw [hH_clm]; exact ContinuousLinearMap.contDiff _
  let z : ℝ → E × E := fun s ↦ z₀ + s • u
  have hz_cont : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have h0_mem : (0 : ℝ) ∈ z ⁻¹' U := by simpa [z] using hz₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hU.preimage hz_cont) 0 h0_mem
  have hz_ode : IsHamiltonianODECurveOn H z (Metric.ball 0 r) := fun s _ ↦ by
    have hderiv : HasDerivAt z u s := by
      simpa [z] using ((hasDerivAt_id' s).smul_const u).const_add z₀
    dsimp only [H]
    rw [TauCeti.SymplecticForm.hamiltonianVectorField_apply_left]
    exact hderiv
  have hphi_ode := hpres H hH_smooth r hr_pos z (fun _ hs ↦ hr_sub hs) hz_ode
  have hderiv_phi0 : HasDerivAt (φ ∘ z) (fderiv ℝ φ z₀ u) 0 := by
    have hderiv0 : HasDerivAt z u 0 := by
      simpa [z] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z₀
    have hfz0 : z 0 = z₀ := by simp [z]
    have hφz0 : DifferentiableAt ℝ φ (z 0) := by simpa [hfz0] using hφd z₀ hz₀
    simpa [hfz0] using hφz0.hasFDerivAt.comp_hasDerivAt 0 hderiv0
  have hvec_eq : fderiv ℝ φ z₀ u =
      (TauCeti.stdSymplecticForm (V := E)).hamiltonianVectorField (H ∘ ψ) (φ z₀) := by
    have h0 := hphi_ode 0 (Metric.mem_ball_self hr_pos)
    have hfz0 : z 0 = z₀ := by simp [z]
    rw [Function.comp_apply, hfz0] at h0
    exact hderiv_phi0.unique h0
  have hψφd : DifferentiableAt ℝ ψ (φ z₀) := hψd (φ z₀) (hφψ hz₀)
  have hH_diff : DifferentiableAt ℝ H z₀ := by
    rw [hH_clm]; exact ContinuousLinearMap.differentiableAt _
  have hBA : (fderiv ℝ ψ (φ z₀)).comp (fderiv ℝ φ z₀) = ContinuousLinearMap.id ℝ (E × E) :=
    fderiv_comp_eq_id_of_invOn hU hl hz₀ (hφd z₀ hz₀) hψφd
  calc
    TauCeti.stdSymplecticForm (fderiv ℝ φ z₀ u) (fderiv ℝ φ z₀ v)
        = TauCeti.stdSymplecticForm
            ((TauCeti.stdSymplecticForm (V := E)).hamiltonianVectorField (H ∘ ψ) (φ z₀))
            (fderiv ℝ φ z₀ v) := by rw [hvec_eq]
    _ = fderiv ℝ (H ∘ ψ) (φ z₀) (fderiv ℝ φ z₀ v) :=
          TauCeti.SymplecticForm.apply_hamiltonianVectorField _ _ _ _
    _ = ((fderiv ℝ H (ψ (φ z₀))).comp (fderiv ℝ ψ (φ z₀))) (fderiv ℝ φ z₀ v) := by
          rw [fderiv_comp (φ z₀) (by rw [hl hz₀]; exact hH_diff) hψφd]
    _ = fderiv ℝ H z₀ (((fderiv ℝ ψ (φ z₀)).comp (fderiv ℝ φ z₀)) v) := by
          rw [hl hz₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    _ = fderiv ℝ H z₀ v := by rw [hBA, ContinuousLinearMap.id_apply]
    _ = TauCeti.stdSymplecticForm u v := by rw [hH_clm, ContinuousLinearMap.fderiv]; rfl

/-- **Hairer–Lubich–Wanner Theorem VI.2.8**: a differentiable coordinate change `φ : U → V` with
differentiable inverse `ψ : V → U` between open sets `U, V` is symplectic on `U` iff for every
`C^∞` Hamiltonian `H`, every `r > 0`, and every integral curve `z` of `H` on `Metric.ball 0 r`
inside `U`, `φ ∘ z` is an integral curve of `H ∘ ψ` on `Metric.ball 0 r`. -/
theorem isCanonicalMapOn_iff_preserves_hamiltonianODECurveOn {φ ψ : E × E → E × E}
    {U V : Set (E × E)} (hU : IsOpen U) (hV : IsOpen V) (hφψ : MapsTo φ U V)
    (hl : LeftInvOn ψ φ U) (hr : RightInvOn ψ φ V)
    (hφd : ∀ z ∈ U, DifferentiableAt ℝ φ z) (hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w) :
    IsCanonicalMapOn φ U ↔
      ∀ (H : E × E → ℝ), ContDiff ℝ ⊤ H → ∀ (r : ℝ), 0 < r → ∀ (z : ℝ → E × E),
        MapsTo z (Metric.ball (0 : ℝ) r) U → IsHamiltonianODECurveOn H z (Metric.ball 0 r) →
        IsHamiltonianODECurveOn (H ∘ ψ) (φ ∘ z) (Metric.ball 0 r) :=
  ⟨fun hφ _ _ _ _ _ hz hode ↦ hode.comp_of_isCanonicalMapOn hU hV hφψ hl hr hφ hψd hz,
    fun hpres ↦ isCanonicalMapOn_of_preserves_hamiltonianODECurveOn hU hφψ hl hφd hψd hpres⟩

end HamiltonianODE

/-! ### Position-Independent / Integrable Hamiltonian ODE Reduction -/

section IntegrableReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Combined symplectic coordinate reduction: if `φ : U → V` is symplectic with differentiable
inverse `ψ : V → U` on open sets `U, V` and `H ∘ ψ` agrees with
`Dynamics.integrableHamiltonian H₀` on `V`, then any curve `s ↦ (y₀ + s • gradient H₀ q₀, q₀)`
mapping `I` into `V` pulls back via `ψ` to a solution curve of `H` on `I`. -/
theorem isHamiltonianODECurveOn_comp_affine_of_eqOn {φ ψ : E × E → E × E}
    {U V : Set (E × E)} (hU : IsOpen U) (hV : IsOpen V)
    (hψφ : MapsTo ψ V U) (hl : LeftInvOn ψ φ U) (hr : RightInvOn ψ φ V)
    (hφ : IsCanonicalMapOn φ U) (hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w)
    {H : E × E → ℝ} {H₀ : E → ℝ} (hH_eq : EqOn (H ∘ ψ) (integrableHamiltonian H₀) V)
    {y₀ q₀ : E} {I : Set ℝ} (hw : MapsTo (fun s ↦ (y₀ + s • gradient H₀ q₀, q₀)) I V) :
    IsHamiltonianODECurveOn H (fun s ↦ ψ (y₀ + s • gradient H₀ q₀, q₀)) I := by
  have hode_comp :
      IsHamiltonianODECurveOn (H ∘ ψ) (fun s ↦ (y₀ + s • gradient H₀ q₀, q₀)) I := by
    intro s hs
    have hev : (H ∘ ψ) =ᶠ[𝓝 (y₀ + s • gradient H₀ q₀, q₀)] integrableHamiltonian H₀ :=
      Filter.Eventually.mono (hV.mem_nhds (hw hs)) fun _ hp ↦ hH_eq hp
    have hs0 := hasDerivAt_unperturbedOrbit H₀ y₀ q₀ s
    rwa [← TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hev] at hs0
  exact hode_comp.comp_symm_of_isCanonicalMapOn hU hV hψφ hl hr hφ hψd hw

end IntegrableReduction

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma hasFDerivAt_half_norm_sq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : E × E) :
    HasFDerivAt (fun x : E × E ↦ (1 / 2 : ℝ) * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2))
      ((innerSL ℝ w.1).coprod (innerSL ℝ w.2)) w := by
  have hfst : HasFDerivAt (fun x : E × E ↦ ‖x.1‖ ^ 2)
      (((2 : ℕ) • innerSL ℝ w.1).comp (ContinuousLinearMap.fst ℝ E E)) w :=
    (hasStrictFDerivAt_norm_sq w.1).hasFDerivAt.comp w (hasFDerivAt_fst (𝕜 := ℝ))
  have hsnd : HasFDerivAt (fun x : E × E ↦ ‖x.2‖ ^ 2)
      (((2 : ℕ) • innerSL ℝ w.2).comp (ContinuousLinearMap.snd ℝ E E)) w :=
    (hasStrictFDerivAt_norm_sq w.2).hasFDerivAt.comp w (hasFDerivAt_snd (𝕜 := ℝ))
  convert (hfst.add hsnd).const_mul (1 / 2 : ℝ) using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

/-- Non-vacuity witness: the linear shear `(x, p) ↦ (x, p + c • x)` is globally symplectic on
`E × E` for every scalar `c : ℝ`. -/
theorem isCanonicalMap_shear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) : IsCanonicalMap (fun z : E × E ↦ (z.1, z.2 + c • z.1)) := by
  let L : (E × E) →L[ℝ] (E × E) :=
    (ContinuousLinearMap.fst ℝ E E).prod
      (ContinuousLinearMap.snd ℝ E E + c • ContinuousLinearMap.fst ℝ E E)
  have hL : ∀ z : E × E, fderiv ℝ (fun w : E × E ↦ (w.1, w.2 + c • w.1)) z = L := fun z ↦
    (L.hasFDerivAt (x := z)).fderiv
  refine ⟨fun z _ ↦ L.differentiableAt (x := z), fun z _ u v ↦ ?_⟩
  rw [hL z]
  simp only [L, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    TauCeti.stdSymplecticForm_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm v.1 u.1]
  ring

/-- Non-vacuity witness: the linear shear `(x, p) ↦ (x, p + c • x)` transforms
`H(x, p) = (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ‖p‖ ^ 2` into
`Htilde(y, q) = (1 / 2) * ‖y‖ ^ 2 + (1 / 2) * ‖q - c • y‖ ^ 2`, preserving Hamiltonian ODE
solutions on any time set `I`. -/
theorem isHamiltonianODECurveOn_shear_harmonic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (c : ℝ) (z : ℝ → E × E) (I : Set ℝ) :
    IsHamiltonianODECurveOn
        (fun w : E × E ↦ (1 / 2 : ℝ) * ‖w.1‖ ^ 2 + (1 / 2 : ℝ) * ‖w.2‖ ^ 2) z I ↔
      IsHamiltonianODECurveOn
        (fun w : E × E ↦ (1 / 2 : ℝ) * ‖w.1‖ ^ 2 + (1 / 2 : ℝ) * ‖w.2 - c • w.1‖ ^ 2)
        (fun s ↦ ((z s).1, (z s).2 + c • (z s).1)) I := by
  let φ : E × E → E × E := fun w ↦ (w.1, w.2 + c • w.1)
  let ψ : E × E → E × E := fun w ↦ (w.1, w.2 - c • w.1)
  have hl : Function.LeftInverse ψ φ := fun w ↦ Prod.ext rfl (by simp [φ, ψ])
  have hr : Function.RightInverse ψ φ := fun w ↦ Prod.ext rfl (by simp [φ, ψ])
  have hψd : Differentiable ℝ ψ :=
    ((ContinuousLinearMap.fst ℝ E E).prod
      (ContinuousLinearMap.snd ℝ E E - c • ContinuousLinearMap.fst ℝ E E)).differentiable
  have hcomp :
      (fun w : E × E ↦ (1 / 2 : ℝ) * ‖w.1‖ ^ 2 + (1 / 2 : ℝ) * ‖w.2‖ ^ 2) ∘ ψ =
        (fun w : E × E ↦ (1 / 2 : ℝ) * ‖w.1‖ ^ 2 + (1 / 2 : ℝ) * ‖w.2 - c • w.1‖ ^ 2) := rfl
  rw [← hcomp]
  exact isHamiltonianODECurveOn_comp_iff_of_isCanonicalMap hl hr
    (isCanonicalMap_shear c) hψd _ z I

/-- Sharpness witness: the scaling `(x, p) ↦ ((2 : ℝ) • x, p)` on
`EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)` is not symplectic. -/
theorem not_isCanonicalMap_scaling :
    ¬ IsCanonicalMap
        (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ ((2 : ℝ) • z.1, z.2)) := by
  intro hsymp
  let E1 := EuclideanSpace ℝ (Fin 1)
  let L : (E1 × E1) →L[ℝ] (E1 × E1) :=
    ((2 : ℝ) • ContinuousLinearMap.fst ℝ E1 E1).prod (ContinuousLinearMap.snd ℝ E1 E1)
  have hL : fderiv ℝ (fun z : E1 × E1 ↦ ((2 : ℝ) • z.1, z.2)) 0 = L :=
    (L.hasFDerivAt (x := (0 : E1 × E1))).fderiv
  let e₀ : E1 := EuclideanSpace.single 0 1
  have hform := hsymp.2 0 (mem_univ _) (e₀, 0) (0, e₀)
  rw [hL] at hform
  simp only [L, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', TauCeti.stdSymplecticForm_apply, inner_zero_right, sub_zero,
    inner_smul_left, e₀, EuclideanSpace.inner_single_left, PiLp.single_apply,
    map_one, conj_trivial] at hform
  norm_num at hform

/-- Sharpness counterexample for the converse of Hairer–Lubich–Wanner Theorem VI.2.8: the
non-symplectic scaling `φ(x, p) = ((2 : ℝ) • x, p)` fails to preserve the Hamiltonian ODE of
`H(x, p) = (1 / 2) * (‖x‖ ^ 2 + ‖p‖ ^ 2)`. -/
theorem exists_not_preserves_hamiltonianODECurveOn_scaling :
    ∃ (H : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (z : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ⊤ H ∧ IsHamiltonianODECurveOn H z Set.univ ∧
        ¬ IsHamiltonianODECurveOn (H ∘ fun w ↦ ((1 / 2 : ℝ) • w.1, w.2))
          ((fun w ↦ ((2 : ℝ) • w.1, w.2)) ∘ z) (Metric.ball 0 1) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let H : E1 × E1 → ℝ := fun w ↦ (1 / 2 : ℝ) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
  let e₀ : E1 := EuclideanSpace.single 0 1
  let z : ℝ → E1 × E1 := fun s ↦ (Real.cos s • e₀, -Real.sin s • e₀)
  refine ⟨H, z, ?_, ?_, ?_⟩
  · have hH_inner : H = fun w : E1 × E1 ↦ (1 / 2 : ℝ) * (⟪w.1, w.1⟫_ℝ + ⟪w.2, w.2⟫_ℝ) := by
      ext w; simp [H]
    rw [hH_inner]
    have h1 : ContDiff ℝ ⊤ (fun w : E1 × E1 ↦ ⟪w.1, w.1⟫_ℝ) :=
      (innerSL ℝ : E1 →L[ℝ] E1 →L[ℝ] ℝ).isBoundedBilinearMap.contDiff.comp
        (contDiff_fst.prodMk contDiff_fst)
    have h2 : ContDiff ℝ ⊤ (fun w : E1 × E1 ↦ ⟪w.2, w.2⟫_ℝ) :=
      (innerSL ℝ : E1 →L[ℝ] E1 →L[ℝ] ℝ).isBoundedBilinearMap.contDiff.comp
        (contDiff_snd.prodMk contDiff_snd)
    exact contDiff_const.mul (h1.add h2)
  · intro s _
    have hvf :
        (TauCeti.stdSymplecticForm (V := E1)).hamiltonianVectorField H (z s) =
          (-Real.sin s • e₀, -Real.cos s • e₀) := by
      rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_half_norm_sq_sum (z s))]
      simp [z]
    rw [hvf]
    exact ((Real.hasDerivAt_cos s).smul_const e₀).prodMk
      (by simpa using (Real.hasDerivAt_sin s).neg.smul_const e₀)
  · intro hode
    have h0 := hode 0 (Metric.mem_ball_self zero_lt_one)
    let ψ : E1 × E1 → E1 × E1 := fun w ↦ ((1 / 2 : ℝ) • w.1, w.2)
    let ψL : (E1 × E1) →L[ℝ] (E1 × E1) :=
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ E1 E1).prod (ContinuousLinearMap.snd ℝ E1 E1)
    have hH0 : HasFDerivAt (H ∘ ψ)
        ((innerSL ℝ ((1 / 2 : ℝ) • e₀)).coprod (innerSL ℝ (0 : E1))) ((2 : ℝ) • e₀, 0) := by
      have hψ_val : ψ ((2 : ℝ) • e₀, 0) = (e₀, 0) := by ext i <;> simp [ψ, smul_smul]
      have hH_at : HasFDerivAt H
          ((innerSL ℝ e₀).coprod (innerSL ℝ (0 : E1))) (ψ ((2 : ℝ) • e₀, 0)) := by
        rw [hψ_val]; exact hasFDerivAt_half_norm_sq_sum (e₀, (0 : E1))
      have hcomp := hH_at.comp ((2 : ℝ) • e₀, (0 : E1))
        (ψL.hasFDerivAt (x := ((2 : ℝ) • e₀, (0 : E1))))
      have hclm : (((innerSL ℝ e₀).coprod (innerSL ℝ (0 : E1))).comp ψL) =
          (innerSL ℝ ((1 / 2 : ℝ) • e₀)).coprod (innerSL ℝ (0 : E1)) := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
          ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', innerSL_apply_apply, inner_smul_left, inner_smul_right,
          conj_trivial, ψL]
      rwa [hclm] at hcomp
    have hvf0 :
        (TauCeti.stdSymplecticForm (V := E1)).hamiltonianVectorField
          (H ∘ fun w ↦ ((1 / 2 : ℝ) • w.1, w.2)) (((fun w ↦ ((2 : ℝ) • w.1, w.2)) ∘ z) 0) =
          (0, -((1 / 2 : ℝ) • e₀)) := by
      have hz0 : ((fun w : E1 × E1 ↦ ((2 : ℝ) • w.1, w.2)) ∘ z) 0 = ((2 : ℝ) • e₀, 0) := by
        simp [z]
      rw [hz0]
      exact TauCeti.stdSymplecticForm_hamiltonianVectorField hH0
    have hderiv0 :
        HasDerivAt ((fun w : E1 × E1 ↦ ((2 : ℝ) • w.1, w.2)) ∘ z) (0, -e₀) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) • (Real.cos s • e₀)) 0 0 := by
        have h1' : (fun s : ℝ ↦ (2 : ℝ) • (Real.cos s • e₀)) =
            fun s : ℝ ↦ (2 * Real.cos s) • e₀ := by ext s; rw [mul_smul]
        rw [h1']
        simpa using ((Real.hasDerivAt_cos 0).const_mul 2).smul_const e₀
      have h2 : HasDerivAt (fun s : ℝ ↦ -Real.sin s • e₀) (-e₀) 0 := by
        simpa using (Real.hasDerivAt_sin 0).neg.smul_const e₀
      exact h1.prodMk h2
    rw [hvf0] at h0
    have heq : ((0 : E1), -e₀) = (0, -((1 / 2 : ℝ) • e₀)) := hderiv0.unique h0
    have hsnd := congrArg (fun p : E1 × E1 ↦ ⟪e₀, p.2⟫_ℝ) heq
    have he0 : ⟪e₀, e₀⟫_ℝ = 1 := by
      rw [EuclideanSpace.inner_single_left]
      simp [e₀]
    simp only [inner_neg_right, inner_smul_right, he0] at hsnd
    norm_num at hsnd

end Witnesses

end Dynamics
