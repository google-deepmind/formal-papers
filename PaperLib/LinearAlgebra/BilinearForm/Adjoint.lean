module

public import PaperLib.LinearAlgebra.BilinearForm.Reflexive
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import TauCeti.LinearAlgebra.Charpoly.Dual
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# Adjoint Anti-Automorphisms and Riehm's Canonical Asymmetry Operator

For a perfect pairing `B : LinearMap.BilinForm R M` without symmetry or skew-symmetry assumptions,
every endomorphism `f : Module.End R M` admits distinct left and right adjoints governed by Riehm's
canonical isometric asymmetry automorphism `B.asymmetry : M ≃ₗ[R] M` (also called the Nakayama
automorphism of `B`). This module develops the algebraic calculus of left and right adjoints,
Riehm's asymmetry operator, symmetry/skew-symmetry/center criteria, isometry equivariance,
Gram-matrix formulas, determinant-one membership in `B.specialIsometryGroup`, and the reciprocal
characteristic polynomial identity for `B.asymmetry`.

## Main declarations

* `LinearMap.BilinForm.isPerfPair_iff_nondegenerate`,
  `LinearMap.BilinForm.Nondegenerate.isPerfPair`, `LinearMap.BilinForm.toPerfPair_eq_toDual`:
  equivalence between `B.IsPerfPair` and `B.Nondegenerate` on finite-dimensional vector spaces.
* `LinearMap.BilinForm.leftAdjoint`, `LinearMap.BilinForm.rightAdjoint`,
  `LinearMap.BilinForm.asymmetry`: left adjoint, right adjoint, and Riehm's canonical asymmetry
  automorphism `B.toPerfPair.trans B.flip.toPerfPair.symm` of a perfect pairing `B`.
* `LinearMap.BilinForm.leftAdjointAlgEquiv`, `LinearMap.BilinForm.rightAdjointAlgEquiv`,
  `LinearMap.BilinForm.asymmetryIsometryEquiv`: mutually inverse `R`-algebra anti-isomorphisms
  `Module.End R M ≃ₐ[R] (Module.End R M)ᵐᵒᵖ` and self-isometry equivalence `B.IsometryEquiv B`.
* `LinearMap.BilinForm.asymmetry_eq_refl_iff`,
  `LinearMap.BilinForm.asymmetry_toLinearMap_eq_neg_id_iff`,
  `LinearMap.BilinForm.forall_leftAdjoint_eq_rightAdjoint_iff_mem_center`,
  `LinearMap.BilinForm.autCongr_asymmetry`: symmetry, skew-symmetry, endomorphism-center, and
  isometry-equivariance characterizations of `B.asymmetry`.
* `LinearMap.BilinForm.isUnit_toMatrix`, `LinearMap.BilinForm.toMatrix_mul_toMatrix_asymmetry`,
  `LinearMap.BilinForm.det_asymmetry`, `LinearMap.BilinForm.asymmetry_mem_specialIsometryGroup`,
  `LinearMap.BilinForm.charpoly_asymmetry_symm`: Gram-matrix formula `G * Θ = Gᵀ`, determinant one,
  membership in `B.specialIsometryGroup`, isometric invariance of `det`/`trace`/`charpoly`, and
  the reciprocal characteristic polynomial identity on finite free modules.
* `LinearMap.BilinForm.upperTriBilinFinTwo`, `LinearMap.BilinForm.dotBilinFinTwo`,
  `LinearMap.BilinForm.exists_not_isPerfPair`: explicit asymmetric, symmetric, and non-perfect
  pairing witnesses.

## References

* Andrey P. Jivkov, Muhammad Azeem, Aneirin Griffiths, Pieter D. Boom, *Incidence-based
  Combinatorial Geometry on Cell Complexes*, arXiv:2608.05186 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section
namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module Matrix

section FieldBridge

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On a finite-dimensional vector space `V` over a field `K`, a bilinear form `B` is a perfect
pairing if and only if `B` is nondegenerate. -/
theorem isPerfPair_iff_nondegenerate {B : BilinForm K V} : B.IsPerfPair ↔ B.Nondegenerate :=
  ⟨fun h ↦ h.nondegenerate, fun h ↦
    LinearMap.IsPerfPair.of_injective (LinearMap.ker_eq_bot.mp h.ker_eq_bot)
      (LinearMap.ker_eq_bot.mp h.flip.ker_eq_bot)⟩

/-- Every nondegenerate bilinear form on a finite-dimensional vector space is a perfect pairing. -/
theorem Nondegenerate.isPerfPair {B : BilinForm K V} (hB : B.Nondegenerate) : B.IsPerfPair :=
  isPerfPair_iff_nondegenerate.mpr hB

/-- On a finite-dimensional vector space, `B.toPerfPair` coincides with `B.toDual hB`. -/
theorem toPerfPair_eq_toDual (B : BilinForm K V) [B.IsPerfPair] (hB : B.Nondegenerate) :
    B.toPerfPair = B.toDual hB := by ext x y; rfl

end FieldBridge
section DefsAndAlgebraicCalculus

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Flipping a perfect pairing `B : BilinForm R M` via `BilinForm.flip` preserves `IsPerfPair`. -/
instance instIsPerfPairFlip {B : BilinForm R M} [B.IsPerfPair] : B.flip.IsPerfPair :=
  inferInstanceAs (LinearMap.flip B).IsPerfPair

/-- The **left adjoint** `R`-linear map `Module.End R M →ₗ[R] Module.End R M` of a perfect pairing
`B`, sending `f` to `B.toPerfPair.symm ∘ₗ f.dualMap ∘ₗ B.toPerfPair`. -/
noncomputable def leftAdjoint (B : BilinForm R M) [B.IsPerfPair] :
    Module.End R M →ₗ[R] Module.End R M where
  toFun f := B.toPerfPair.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ B.toPerfPair.toLinearMap
  map_add' f g := by have h : (f + g).dualMap = f.dualMap + g.dualMap := by ext; simp
                     ext x; simp [h]
  map_smul' c f := by have h : (c • f).dualMap = c • f.dualMap := by ext; simp
                      ext x; simp [h]

/-- Explicit definition of `LinearMap.BilinForm.leftAdjoint` via `B.toPerfPair` and `dualMap`. -/
theorem leftAdjoint_def (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) :
    B.leftAdjoint f = B.toPerfPair.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ B.toPerfPair.toLinearMap := rfl

/-- Evaluating `B.leftAdjoint f` on `x` yields `B.toPerfPair.symm (f.dualMap (B.toPerfPair x))`.
-/
theorem leftAdjoint_apply_eq (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) (x : M) :
    B.leftAdjoint f x = B.toPerfPair.symm (f.dualMap (B.toPerfPair x)) := rfl

/-- Conjugating `f.dualMap` by `B.toPerfPair.symm` produces `B.leftAdjoint f`. -/
theorem toPerfPair_symm_conj_dualMap (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) :
    B.toPerfPair.symm.conj f.dualMap = B.leftAdjoint f := by ext x; rfl

/-- Fundamental left-adjoint identity `B (B.leftAdjoint f x) y = B x (f y)`. -/
@[simp, grind =] theorem apply_leftAdjoint_left (B : BilinForm R M) [B.IsPerfPair]
    (f : Module.End R M) (x y : M) : B (B.leftAdjoint f x) y = B x (f y) := by
  simp [leftAdjoint_apply_eq]

/-- For every `f : Module.End R M`, `(B.leftAdjoint f, f)` is an adjoint pair for `B`. -/
theorem isAdjointPair_leftAdjoint (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) :
    LinearMap.IsAdjointPair B B (B.leftAdjoint f) f := B.apply_leftAdjoint_left f

/-- Uniqueness characterization of `B.leftAdjoint f` via `LinearMap.IsAdjointPair`. -/
@[grind =] theorem isAdjointPair_iff_eq_leftAdjoint {B : BilinForm R M} [B.IsPerfPair]
    {g f : Module.End R M} : LinearMap.IsAdjointPair B B g f ↔ g = B.leftAdjoint f := by
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ B.toPerfPair.injective (LinearMap.ext fun y ↦ ?_),
    fun h ↦ h ▸ B.isAdjointPair_leftAdjoint f⟩
  simpa using (h x y).trans (B.apply_leftAdjoint_left f x y).symm

/-- `g = B.leftAdjoint f` if and only if `B (g x) y = B x (f y)` for all `x, y : M`. -/
theorem eq_leftAdjoint_iff {B : BilinForm R M} [B.IsPerfPair] {g f : Module.End R M} :
    g = B.leftAdjoint f ↔ ∀ x y, B (g x) y = B x (f y) := isAdjointPair_iff_eq_leftAdjoint.symm

/-- The **right adjoint** `R`-linear map `Module.End R M →ₗ[R] Module.End R M` of a perfect pairing
`B`, sending `f` to `B.flip.toPerfPair.symm ∘ₗ f.dualMap ∘ₗ B.flip.toPerfPair`. -/
noncomputable def rightAdjoint (B : BilinForm R M) [B.IsPerfPair] :
    Module.End R M →ₗ[R] Module.End R M where
  toFun f := B.flip.toPerfPair.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ B.flip.toPerfPair.toLinearMap
  map_add' f g := by have h : (f + g).dualMap = f.dualMap + g.dualMap := by ext; simp
                     ext x; simp [h]
  map_smul' c f := by have h : (c • f).dualMap = c • f.dualMap := by ext; simp
                      ext x; simp [h]

/-- Explicit definition of `LinearMap.BilinForm.rightAdjoint` via `B.flip.toPerfPair`. -/
theorem rightAdjoint_def (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) :
    B.rightAdjoint f =
      B.flip.toPerfPair.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ B.flip.toPerfPair.toLinearMap := rfl

/-- Evaluating `B.rightAdjoint f` on `x` yields
`B.flip.toPerfPair.symm (f.dualMap (B.flip.toPerfPair x))`. -/
theorem rightAdjoint_apply_eq (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) (x : M) :
    B.rightAdjoint f x = B.flip.toPerfPair.symm (f.dualMap (B.flip.toPerfPair x)) := rfl

/-- Conjugating `f.dualMap` by `B.flip.toPerfPair.symm` produces `B.rightAdjoint f`. -/
theorem toPerfPair_flip_symm_conj_dualMap (B : BilinForm R M) [B.IsPerfPair]
    (f : Module.End R M) : B.flip.toPerfPair.symm.conj f.dualMap = B.rightAdjoint f := by
  ext x; rfl

/-- Fundamental right-adjoint identity `B x (B.rightAdjoint f y) = B (f x) y`. -/
@[simp, grind =] theorem apply_rightAdjoint_right (B : BilinForm R M) [B.IsPerfPair]
    (f : Module.End R M) (x y : M) : B x (B.rightAdjoint f y) = B (f x) y :=
  congr($(B.flip.apply_symm_toPerfPair_self (f.dualMap (B.flip.toPerfPair y))) x)

/-- For every `f : Module.End R M`, `(f, B.rightAdjoint f)` is an adjoint pair for `B`. -/
theorem isAdjointPair_rightAdjoint (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) :
    LinearMap.IsAdjointPair B B f (B.rightAdjoint f) :=
  fun x y ↦ (B.apply_rightAdjoint_right f x y).symm

/-- Uniqueness characterization of `B.rightAdjoint f` via `LinearMap.IsAdjointPair`. -/
@[grind =] theorem isAdjointPair_iff_eq_rightAdjoint {B : BilinForm R M} [B.IsPerfPair]
    {f g : Module.End R M} : LinearMap.IsAdjointPair B B f g ↔ g = B.rightAdjoint f := by
  refine ⟨fun h ↦ LinearMap.ext fun y ↦ B.flip.toPerfPair.injective (LinearMap.ext fun x ↦ ?_),
    fun h ↦ h ▸ B.isAdjointPair_rightAdjoint f⟩
  simpa using (h x y).symm.trans (B.apply_rightAdjoint_right f x y).symm

/-- `g = B.rightAdjoint f` if and only if `B (f x) y = B x (g y)` for all `x, y : M`. -/
theorem eq_rightAdjoint_iff {B : BilinForm R M} [B.IsPerfPair] {g f : Module.End R M} :
    g = B.rightAdjoint f ↔ ∀ x y, B (f x) y = B x (g y) := isAdjointPair_iff_eq_rightAdjoint.symm

/-- The left adjoint of `B.flip` coincides with `B.rightAdjoint`. -/
@[simp, grind =] theorem leftAdjoint_flip (B : BilinForm R M) [B.IsPerfPair] :
    B.flip.leftAdjoint = B.rightAdjoint := rfl

/-- The right adjoint of `B.flip` coincides with `B.leftAdjoint`. -/
@[simp, grind =] theorem rightAdjoint_flip (B : BilinForm R M) [B.IsPerfPair] :
    B.flip.rightAdjoint = B.leftAdjoint := by
  ext f x; refine B.toPerfPair.injective (LinearMap.ext fun y ↦ ?_)
  simp only [toPerfPair_apply, apply_leftAdjoint_left]
  exact B.flip.apply_rightAdjoint_right f y x

/-- **Riehm's canonical asymmetry operator** (or **Nakayama automorphism**) of a perfect pairing
`B`, defined as `B.toPerfPair.trans B.flip.toPerfPair.symm : M ≃ₗ[R] M`. -/
noncomputable def asymmetry (B : BilinForm R M) [B.IsPerfPair] : M ≃ₗ[R] M :=
  B.toPerfPair.trans B.flip.toPerfPair.symm

/-- Explicit definition of `LinearMap.BilinForm.asymmetry`. -/
theorem asymmetry_def (B : BilinForm R M) [B.IsPerfPair] :
    B.asymmetry = B.toPerfPair.trans B.flip.toPerfPair.symm := rfl

/-- Evaluating `B.asymmetry` at `y` yields `B.flip.toPerfPair.symm (B.toPerfPair y)`. -/
theorem asymmetry_apply_eq (B : BilinForm R M) [B.IsPerfPair] (y : M) :
    B.asymmetry y = B.flip.toPerfPair.symm (B.toPerfPair y) := rfl

/-- Explicit definition of `B.asymmetry.symm`. -/
theorem asymmetry_symm_def (B : BilinForm R M) [B.IsPerfPair] :
    B.asymmetry.symm = B.flip.toPerfPair.trans B.toPerfPair.symm := rfl

/-- Fundamental asymmetry identity `B x (B.asymmetry y) = B y x`. -/
@[simp, grind =] theorem apply_asymmetry_right (B : BilinForm R M) [B.IsPerfPair] (x y : M) :
    B x (B.asymmetry y) = B y x :=
  congr($(B.flip.apply_symm_toPerfPair_self (B.toPerfPair y)) x)

/-- Fundamental inverse asymmetry identity `B (B.asymmetry.symm x) y = B y x`. -/
@[simp, grind =] theorem apply_asymmetry_symm_left (B : BilinForm R M) [B.IsPerfPair] (x y : M) :
    B (B.asymmetry.symm x) y = B y x :=
  congr($(B.apply_symm_toPerfPair_self (B.flip.toPerfPair x)) y)

/-- The asymmetry operator of `B.flip` equals `B.asymmetry.symm`. -/
@[simp, grind =] theorem asymmetry_flip (B : BilinForm R M) [B.IsPerfPair] :
    B.flip.asymmetry = B.asymmetry.symm := by
  ext x; refine B.toPerfPair.injective (LinearMap.ext fun y ↦ ?_)
  simp only [toPerfPair_apply, apply_asymmetry_symm_left]
  exact B.flip.apply_asymmetry_right y x

/-- The inverse of `B.asymmetry` is `B.flip.asymmetry`. -/
theorem asymmetry_symm (B : BilinForm R M) [B.IsPerfPair] :
    B.asymmetry.symm = B.flip.asymmetry := B.asymmetry_flip.symm

/-- Uniqueness characterization of `B.asymmetry` among linear equivalences `M ≃ₗ[R] M`. -/
theorem eq_asymmetry_iff {B : BilinForm R M} [B.IsPerfPair] {e : M ≃ₗ[R] M} :
    e = B.asymmetry ↔ ∀ x y, B x (e y) = B y x := by
  refine ⟨fun h ↦ h ▸ B.apply_asymmetry_right, fun h ↦ LinearEquiv.ext fun y ↦ ?_⟩
  exact B.flip.toPerfPair.injective (LinearMap.ext fun x ↦ by simpa using h x y)

/-- Uniqueness characterization of `(B.asymmetry : M →ₗ[R] M)` among linear endomorphisms. -/
theorem eq_asymmetry_toLinearMap_iff {B : BilinForm R M} [B.IsPerfPair] {f : Module.End R M} :
    f = (B.asymmetry : M →ₗ[R] M) ↔ ∀ x y, B x (f y) = B y x := by
  refine ⟨fun h x y ↦ by simp [h], fun h ↦ LinearMap.ext fun y ↦ ?_⟩
  exact B.flip.toPerfPair.injective (LinearMap.ext fun x ↦ by simpa using h x y)

/-! ### Mutually inverse algebra anti-isomorphisms -/
/-- Left adjoint fixes the identity linear map `LinearMap.id`. -/
@[simp, grind =] theorem leftAdjoint_id (B : BilinForm R M) [B.IsPerfPair] :
    B.leftAdjoint LinearMap.id = LinearMap.id :=
  (isAdjointPair_iff_eq_leftAdjoint.mp fun _ _ ↦ rfl).symm

/-- Left adjoint fixes `1` in `Module.End R M`. -/
@[simp, grind =] theorem leftAdjoint_one (B : BilinForm R M) [B.IsPerfPair] :
    B.leftAdjoint 1 = 1 := B.leftAdjoint_id

/-- Right adjoint fixes the identity linear map `LinearMap.id`. -/
@[simp, grind =] theorem rightAdjoint_id (B : BilinForm R M) [B.IsPerfPair] :
    B.rightAdjoint LinearMap.id = LinearMap.id :=
  (isAdjointPair_iff_eq_rightAdjoint.mp fun _ _ ↦ rfl).symm

/-- Right adjoint fixes `1` in `Module.End R M`. -/
@[simp, grind =] theorem rightAdjoint_one (B : BilinForm R M) [B.IsPerfPair] :
    B.rightAdjoint 1 = 1 := B.rightAdjoint_id

/-- Left adjoint reverses composition: `(f ∘ₗ g)^{\dagger_L} = g^{\dagger_L} ∘ₗ f^{\dagger_L}`. -/
theorem leftAdjoint_comp (B : BilinForm R M) [B.IsPerfPair] (f g : Module.End R M) :
    B.leftAdjoint (f ∘ₗ g) = B.leftAdjoint g ∘ₗ B.leftAdjoint f :=
  (isAdjointPair_iff_eq_leftAdjoint.mp fun x y ↦ by simp).symm

/-- Left adjoint reverses multiplication in `Module.End R M`. -/
theorem leftAdjoint_mul (B : BilinForm R M) [B.IsPerfPair] (f g : Module.End R M) :
    B.leftAdjoint (f * g) = B.leftAdjoint g * B.leftAdjoint f := B.leftAdjoint_comp f g

/-- Right adjoint reverses composition: `(f ∘ₗ g)^{\dagger_R} = g^{\dagger_R} ∘ₗ f^{\dagger_R}`. -/
theorem rightAdjoint_comp (B : BilinForm R M) [B.IsPerfPair] (f g : Module.End R M) :
    B.rightAdjoint (f ∘ₗ g) = B.rightAdjoint g ∘ₗ B.rightAdjoint f :=
  (isAdjointPair_iff_eq_rightAdjoint.mp fun x y ↦ by simp).symm

/-- Right adjoint reverses multiplication in `Module.End R M`. -/
theorem rightAdjoint_mul (B : BilinForm R M) [B.IsPerfPair] (f g : Module.End R M) :
    B.rightAdjoint (f * g) = B.rightAdjoint g * B.rightAdjoint f := B.rightAdjoint_comp f g

/-- Right adjoint is a left inverse to left adjoint: `(f^{\dagger_L})^{\dagger_R} = f`. -/
@[simp, grind =] theorem rightAdjoint_leftAdjoint (B : BilinForm R M) [B.IsPerfPair]
    (f : Module.End R M) : B.rightAdjoint (B.leftAdjoint f) = f :=
  (isAdjointPair_iff_eq_rightAdjoint.mp (B.isAdjointPair_leftAdjoint f)).symm

/-- Left adjoint is a left inverse to right adjoint: `(f^{\dagger_R})^{\dagger_L} = f`. -/
@[simp, grind =] theorem leftAdjoint_rightAdjoint (B : BilinForm R M) [B.IsPerfPair]
    (f : Module.End R M) : B.leftAdjoint (B.rightAdjoint f) = f :=
  (isAdjointPair_iff_eq_leftAdjoint.mp (B.isAdjointPair_rightAdjoint f)).symm

/-- Composing `B.rightAdjoint` with `B.leftAdjoint` yields the identity on `Module.End R M`. -/
@[simp, grind =] theorem rightAdjoint_comp_leftAdjoint (B : BilinForm R M) [B.IsPerfPair] :
    B.rightAdjoint ∘ₗ B.leftAdjoint = LinearMap.id := by ext f x; simp

/-- Composing `B.leftAdjoint` with `B.rightAdjoint` yields the identity on `Module.End R M`. -/
@[simp, grind =] theorem leftAdjoint_comp_rightAdjoint (B : BilinForm R M) [B.IsPerfPair] :
    B.leftAdjoint ∘ₗ B.rightAdjoint = LinearMap.id := by ext f x; simp

/-- `B.leftAdjoint` is bijective on `Module.End R M`. -/
theorem leftAdjoint_bijective (B : BilinForm R M) [B.IsPerfPair] :
    Function.Bijective B.leftAdjoint :=
  ⟨Function.LeftInverse.injective B.rightAdjoint_leftAdjoint,
    Function.RightInverse.surjective B.leftAdjoint_rightAdjoint⟩

/-- `B.rightAdjoint` is bijective on `Module.End R M`. -/
theorem rightAdjoint_bijective (B : BilinForm R M) [B.IsPerfPair] :
    Function.Bijective B.rightAdjoint :=
  ⟨Function.LeftInverse.injective B.leftAdjoint_rightAdjoint,
    Function.RightInverse.surjective B.rightAdjoint_leftAdjoint⟩

/-- Bundled `R`-algebra isomorphism `Module.End R M ≃ₐ[R] (Module.End R M)ᵐᵒᵖ` sending `f` to
`MulOpposite.op (B.leftAdjoint f)` with inverse `op g ↦ B.rightAdjoint g`. -/
noncomputable def leftAdjointAlgEquiv (B : BilinForm R M) [B.IsPerfPair] :
    Module.End R M ≃ₐ[R] (Module.End R M)ᵐᵒᵖ :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap ((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ B.leftAdjoint)
      (B.rightAdjoint ∘ₗ (MulOpposite.opLinearEquiv R).symm.toLinearMap)
      (by ext f; exact MulOpposite.unop_injective (B.leftAdjoint_rightAdjoint f.unop))
      (by ext f x; simp))
    (fun f g ↦ by simp [leftAdjoint_mul, ← MulOpposite.op_mul])

/-- Applying `B.leftAdjointAlgEquiv` returns `MulOpposite.op (B.leftAdjoint f)`. -/
@[simp, grind =] theorem leftAdjointAlgEquiv_apply (B : BilinForm R M) [B.IsPerfPair]
    (f : Module.End R M) : B.leftAdjointAlgEquiv f = MulOpposite.op (B.leftAdjoint f) := rfl

/-- Applying the inverse of `B.leftAdjointAlgEquiv` returns `B.rightAdjoint f.unop`. -/
@[simp, grind =] theorem leftAdjointAlgEquiv_symm_apply (B : BilinForm R M) [B.IsPerfPair]
    (f : (Module.End R M)ᵐᵒᵖ) : B.leftAdjointAlgEquiv.symm f = B.rightAdjoint f.unop := rfl

/-- Bundled `R`-algebra isomorphism `Module.End R M ≃ₐ[R] (Module.End R M)ᵐᵒᵖ` sending `f` to
`MulOpposite.op (B.rightAdjoint f)` with inverse `op g ↦ B.leftAdjoint g`. -/
noncomputable def rightAdjointAlgEquiv (B : BilinForm R M) [B.IsPerfPair] :
    Module.End R M ≃ₐ[R] (Module.End R M)ᵐᵒᵖ :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap ((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ B.rightAdjoint)
      (B.leftAdjoint ∘ₗ (MulOpposite.opLinearEquiv R).symm.toLinearMap)
      (by ext f; exact MulOpposite.unop_injective (B.rightAdjoint_leftAdjoint f.unop))
      (by ext f x; simp))
    (fun f g ↦ by simp [rightAdjoint_mul, ← MulOpposite.op_mul])

/-- Applying `B.rightAdjointAlgEquiv` returns `MulOpposite.op (B.rightAdjoint f)`. -/
@[simp, grind =] theorem rightAdjointAlgEquiv_apply (B : BilinForm R M) [B.IsPerfPair]
    (f : Module.End R M) : B.rightAdjointAlgEquiv f = MulOpposite.op (B.rightAdjoint f) := rfl

/-- Applying the inverse of `B.rightAdjointAlgEquiv` returns `B.leftAdjoint f.unop`. -/
@[simp, grind =] theorem rightAdjointAlgEquiv_symm_apply (B : BilinForm R M) [B.IsPerfPair]
    (f : (Module.End R M)ᵐᵒᵖ) : B.rightAdjointAlgEquiv.symm f = B.leftAdjoint f.unop := rfl

/-- Inverse relation between `leftAdjointAlgEquiv` and `rightAdjointAlgEquiv`. -/
theorem leftAdjointAlgEquiv_symm_op (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) :
    B.leftAdjointAlgEquiv.symm (MulOpposite.op f) = (B.rightAdjointAlgEquiv f).unop := rfl

/-- Inverse relation between `rightAdjointAlgEquiv` and `leftAdjointAlgEquiv`. -/
theorem rightAdjointAlgEquiv_symm_op (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) :
    B.rightAdjointAlgEquiv.symm (MulOpposite.op f) = (B.leftAdjointAlgEquiv f).unop := rfl

/-! ### Self-isometry and double-adjoint conjugation -/
/-- Riehm's asymmetry operator preserves `B`: `B (B.asymmetry x) (B.asymmetry y) = B x y`. -/
theorem asymmetry_apply_asymmetry (B : BilinForm R M) [B.IsPerfPair] (x y : M) :
    B (B.asymmetry x) (B.asymmetry y) = B x y := by simp

/-- `(B.asymmetry : M →ₗ[R] M)` is an isometry of `B`. -/
theorem isIsometry_asymmetry (B : BilinForm R M) [B.IsPerfPair] :
    TauCeti.BilinForm.IsIsometry B (B.asymmetry : M →ₗ[R] M) :=
  TauCeti.BilinForm.isIsometry_iff.mpr B.asymmetry_apply_asymmetry

/-- Riehm's asymmetry operator belongs to the isometry group `B.isometryGroup`. -/
theorem asymmetry_mem_isometryGroup (B : BilinForm R M) [B.IsPerfPair] :
    B.asymmetry ∈ B.isometryGroup := mem_isometryGroup_iff.mpr B.asymmetry_apply_asymmetry

/-- Riehm's asymmetry operator packaged as a bundled self-isometry `B.IsometryEquiv B`. -/
noncomputable def asymmetryIsometryEquiv (B : BilinForm R M) [B.IsPerfPair] :
    B.IsometryEquiv B where
  toLinearEquiv := B.asymmetry
  map_app' := B.asymmetry_apply_asymmetry

/-- Underlying linear equivalence of `B.asymmetryIsometryEquiv`. -/
@[simp, grind =] theorem toLinearEquiv_asymmetryIsometryEquiv (B : BilinForm R M) [B.IsPerfPair] :
    B.asymmetryIsometryEquiv.toLinearEquiv = B.asymmetry := rfl

/-- Applying `B.asymmetryIsometryEquiv` agrees with `B.asymmetry`. -/
@[simp, grind =] theorem asymmetryIsometryEquiv_apply (B : BilinForm R M) [B.IsPerfPair] (x : M) :
    B.asymmetryIsometryEquiv x = B.asymmetry x := rfl

/-- Applying `B.asymmetryIsometryEquiv.symm` agrees with `B.asymmetry.symm`. -/
@[simp, grind =] theorem asymmetryIsometryEquiv_symm_apply (B : BilinForm R M) [B.IsPerfPair]
    (x : M) : B.asymmetryIsometryEquiv.symm x = B.asymmetry.symm x := rfl

/-- Intertwining identity `B.asymmetry (B.leftAdjoint f x) = B.rightAdjoint f (B.asymmetry x)`. -/
theorem asymmetry_leftAdjoint_apply (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M)
    (x : M) : B.asymmetry (B.leftAdjoint f x) = B.rightAdjoint f (B.asymmetry x) := by
  refine B.toPerfPair.injective (LinearMap.ext fun y ↦ ?_)
  obtain ⟨z, rfl⟩ := B.asymmetry.surjective y
  calc
    B (B.asymmetry (B.leftAdjoint f x)) (B.asymmetry z)
        = B (B.leftAdjoint f x) z := B.asymmetry_apply_asymmetry _ _
    _ = B x (f z) := B.apply_leftAdjoint_left f x z
    _ = B (f z) (B.asymmetry x) := (B.apply_asymmetry_right (f z) x).symm
    _ = B z (B.rightAdjoint f (B.asymmetry x)) := (B.apply_rightAdjoint_right f z _).symm
    _ = B (B.rightAdjoint f (B.asymmetry x)) (B.asymmetry z) :=
      (B.apply_asymmetry_right _ z).symm

/-- Conjugation relation `B.leftAdjoint f = B.asymmetry.symm ∘ₗ B.rightAdjoint f ∘ₗ B.asymmetry`. -/
theorem leftAdjoint_eq_asymmetry_symm_comp_rightAdjoint_comp_asymmetry (B : BilinForm R M)
    [B.IsPerfPair] (f : Module.End R M) :
    B.leftAdjoint f = B.asymmetry.symm.toLinearMap ∘ₗ B.rightAdjoint f ∘ₗ B.asymmetry.toLinearMap :=
  LinearMap.ext fun x ↦ by
    simpa using congr_arg B.asymmetry.symm (B.asymmetry_leftAdjoint_apply f x)

/-- Conjugation relation `B.rightAdjoint f = B.asymmetry ∘ₗ B.leftAdjoint f ∘ₗ B.asymmetry.symm`.
-/
theorem rightAdjoint_eq_asymmetry_comp_leftAdjoint_comp_asymmetry_symm (B : BilinForm R M)
    [B.IsPerfPair] (f : Module.End R M) :
    B.rightAdjoint f =
      B.asymmetry.toLinearMap ∘ₗ B.leftAdjoint f ∘ₗ B.asymmetry.symm.toLinearMap :=
  LinearMap.ext fun x ↦ by simpa using (B.asymmetry_leftAdjoint_apply f (B.asymmetry.symm x)).symm

/-- Double left-adjoint formula:
`B.leftAdjoint (B.leftAdjoint f) = B.asymmetry.symm ∘ₗ f ∘ₗ B.asymmetry`. -/
theorem leftAdjoint_leftAdjoint (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) :
    B.leftAdjoint (B.leftAdjoint f) =
      B.asymmetry.symm.toLinearMap ∘ₗ f ∘ₗ B.asymmetry.toLinearMap := by
  rw [B.leftAdjoint_eq_asymmetry_symm_comp_rightAdjoint_comp_asymmetry (B.leftAdjoint f),
    B.rightAdjoint_leftAdjoint]

/-- Double right-adjoint formula:
`B.rightAdjoint (B.rightAdjoint f) = B.asymmetry ∘ₗ f ∘ₗ B.asymmetry.symm`. -/
theorem rightAdjoint_rightAdjoint (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) :
    B.rightAdjoint (B.rightAdjoint f) =
      B.asymmetry.toLinearMap ∘ₗ f ∘ₗ B.asymmetry.symm.toLinearMap := by
  rw [B.rightAdjoint_eq_asymmetry_comp_leftAdjoint_comp_asymmetry_symm (B.rightAdjoint f),
    B.leftAdjoint_rightAdjoint]

/-- Left adjoint of `(B.asymmetry : M →ₗ[R] M)` equals `(B.asymmetry.symm : M →ₗ[R] M)`. -/
@[simp, grind =] theorem leftAdjoint_asymmetry (B : BilinForm R M) [B.IsPerfPair] :
    B.leftAdjoint (B.asymmetry : M →ₗ[R] M) = (B.asymmetry.symm : M →ₗ[R] M) :=
  (isAdjointPair_iff_eq_leftAdjoint.mp fun x y ↦ by simp).symm

/-- Right adjoint of `(B.asymmetry : M →ₗ[R] M)` equals `(B.asymmetry.symm : M →ₗ[R] M)`. -/
@[simp, grind =] theorem rightAdjoint_asymmetry (B : BilinForm R M) [B.IsPerfPair] :
    B.rightAdjoint (B.asymmetry : M →ₗ[R] M) = (B.asymmetry.symm : M →ₗ[R] M) :=
  (isAdjointPair_iff_eq_rightAdjoint.mp fun x y ↦ by
    simpa using B.asymmetry_apply_asymmetry x (B.asymmetry.symm y)).symm

/-- Left adjoint of `(B.asymmetry.symm : M →ₗ[R] M)` equals `(B.asymmetry : M →ₗ[R] M)`. -/
@[simp, grind =] theorem leftAdjoint_asymmetry_symm (B : BilinForm R M) [B.IsPerfPair] :
    B.leftAdjoint (B.asymmetry.symm : M →ₗ[R] M) = (B.asymmetry : M →ₗ[R] M) := by
  rw [← B.rightAdjoint_asymmetry, B.leftAdjoint_rightAdjoint]

/-- Right adjoint of `(B.asymmetry.symm : M →ₗ[R] M)` equals `(B.asymmetry : M →ₗ[R] M)`. -/
@[simp, grind =] theorem rightAdjoint_asymmetry_symm (B : BilinForm R M) [B.IsPerfPair] :
    B.rightAdjoint (B.asymmetry.symm : M →ₗ[R] M) = (B.asymmetry : M →ₗ[R] M) := by
  rw [← B.leftAdjoint_asymmetry, B.rightAdjoint_leftAdjoint]

/-! ### Symmetry and center criteria -/
/-- Riehm's asymmetry operator equals `LinearEquiv.refl R M` if and only if `B` is symmetric. -/
theorem asymmetry_eq_refl_iff {B : BilinForm R M} [B.IsPerfPair] :
    B.asymmetry = LinearEquiv.refl R M ↔ B.IsSymm := by
  rw [eq_comm, eq_asymmetry_iff, isSymm_def]; rfl

/-- Riehm's asymmetry operator equals `1 : M ≃ₗ[R] M` if and only if `B` is symmetric. -/
theorem asymmetry_eq_one_iff {B : BilinForm R M} [B.IsPerfPair] :
    B.asymmetry = 1 ↔ B.IsSymm := asymmetry_eq_refl_iff

/-- `(B.asymmetry : M →ₗ[R] M) = LinearMap.id` if and only if `B` is symmetric. -/
theorem asymmetry_toLinearMap_eq_id_iff {B : BilinForm R M} [B.IsPerfPair] :
    (B.asymmetry : M →ₗ[R] M) = LinearMap.id ↔ B.IsSymm := by
  rw [← asymmetry_eq_refl_iff]
  exact ⟨fun h ↦ LinearEquiv.toLinearMap_inj.mp h, fun h ↦ congr_arg LinearEquiv.toLinearMap h⟩

/-- For a symmetric perfect pairing, `B.asymmetry = LinearEquiv.refl R M`. -/
theorem IsSymm.asymmetry_eq_refl {B : BilinForm R M} [B.IsPerfPair] (hB : B.IsSymm) :
    B.asymmetry = LinearEquiv.refl R M := asymmetry_eq_refl_iff.mpr hB

/-- For a symmetric perfect pairing, left and right adjoints coincide. -/
theorem IsSymm.leftAdjoint_eq_rightAdjoint {B : BilinForm R M} [B.IsPerfPair] (hB : B.IsSymm) :
    B.leftAdjoint = B.rightAdjoint := by
  ext f x
  rw [B.leftAdjoint_eq_asymmetry_symm_comp_rightAdjoint_comp_asymmetry f, hB.asymmetry_eq_refl]; rfl

/-- For a symmetric perfect pairing, `B.leftAdjoint` is an involution. -/
theorem IsSymm.leftAdjoint_leftAdjoint {B : BilinForm R M} [B.IsPerfPair] (hB : B.IsSymm)
    (f : Module.End R M) : B.leftAdjoint (B.leftAdjoint f) = f := by
  rw [B.leftAdjoint_leftAdjoint f, hB.asymmetry_eq_refl]; rfl

/-- For a symmetric perfect pairing, `B.rightAdjoint` is an involution. -/
theorem IsSymm.rightAdjoint_rightAdjoint {B : BilinForm R M} [B.IsPerfPair] (hB : B.IsSymm)
    (f : Module.End R M) : B.rightAdjoint (B.rightAdjoint f) = f := by
  rw [B.rightAdjoint_rightAdjoint f, hB.asymmetry_eq_refl]; rfl

/-- Left and right adjoints coincide for all `f : Module.End R M` if and only if `B.asymmetry`
lies in `Subalgebra.center R (Module.End R M)`. -/
theorem forall_leftAdjoint_eq_rightAdjoint_iff_mem_center {B : BilinForm R M} [B.IsPerfPair] :
    (∀ f, B.leftAdjoint f = B.rightAdjoint f) ↔
      (B.asymmetry : Module.End R M) ∈ Subalgebra.center R (Module.End R M) := by
  rw [Subalgebra.mem_center_iff]
  refine ⟨fun h g ↦ ?_, fun h f ↦ ?_⟩
  · have hg := h (B.leftAdjoint g)
    rw [B.rightAdjoint_leftAdjoint] at hg
    have hconj := (B.leftAdjoint_leftAdjoint g).symm.trans hg
    ext x; simpa [mul_apply_eq_comp] using congr_arg B.asymmetry congr($hconj x)
  · rw [B.leftAdjoint_eq_asymmetry_symm_comp_rightAdjoint_comp_asymmetry f]
    have hf := h (B.rightAdjoint f)
    ext x; simpa [mul_apply_eq_comp] using congr_arg B.asymmetry.symm congr($hf x)

/-- `B.leftAdjoint = B.rightAdjoint` if and only if `(B.asymmetry : Module.End R M)` lies in the
`R`-subalgebra center of `Module.End R M`. -/
theorem leftAdjoint_eq_rightAdjoint_iff_mem_center {B : BilinForm R M} [B.IsPerfPair] :
    B.leftAdjoint = B.rightAdjoint ↔
      (B.asymmetry : Module.End R M) ∈ Subalgebra.center R (Module.End R M) :=
  LinearMap.ext_iff.trans forall_leftAdjoint_eq_rightAdjoint_iff_mem_center

/-- `B.leftAdjoint` is involutive on `Module.End R M` if and only if `B.asymmetry` lies in the
`R`-subalgebra center of `Module.End R M`. -/
theorem forall_leftAdjoint_leftAdjoint_eq_iff_mem_center {B : BilinForm R M} [B.IsPerfPair] :
    (∀ f, B.leftAdjoint (B.leftAdjoint f) = f) ↔
      (B.asymmetry : Module.End R M) ∈ Subalgebra.center R (Module.End R M) := by
  rw [← forall_leftAdjoint_eq_rightAdjoint_iff_mem_center]
  refine ⟨fun h f ↦ by simpa using congr_arg B.rightAdjoint (h f), fun h f ↦ ?_⟩
  rw [h (B.leftAdjoint f), B.rightAdjoint_leftAdjoint]

/-! ### Isometry equivariance -/

section Equivariance

variable {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  {B₁ : BilinForm R M₁} {B₂ : BilinForm R M₂} [B₁.IsPerfPair] [B₂.IsPerfPair]
/-- Any isometric equivalence `φ : B₁.IsometryEquiv B₂` between perfect pairings intertwines their
asymmetry operators: `φ (B₁.asymmetry y) = B₂.asymmetry (φ y)`. -/
theorem map_asymmetry (φ : B₁.IsometryEquiv B₂) (y : M₁) :
    φ (B₁.asymmetry y) = B₂.asymmetry (φ y) := by
  refine B₂.flip.toPerfPair.injective (LinearMap.ext fun x ↦ ?_)
  obtain ⟨u, rfl⟩ := (φ : M₁ ≃ₗ[R] M₂).surjective x
  calc
    B₂.flip (φ (B₁.asymmetry y)) (φ u) = B₂ (φ u) (φ (B₁.asymmetry y)) := rfl
    _ = B₁ u (B₁.asymmetry y) := φ.map_app _ _
    _ = B₁ y u := B₁.apply_asymmetry_right u y
    _ = B₂ (φ y) (φ u) := (φ.map_app u y).symm
    _ = B₂ (φ u) (B₂.asymmetry (φ y)) := (B₂.apply_asymmetry_right (φ u) (φ y)).symm

/-- Conjugating `B₁.asymmetry` along `φ : B₁.IsometryEquiv B₂` via `LinearEquiv.autCongr` yields
`B₂.asymmetry`. -/
theorem autCongr_asymmetry (φ : B₁.IsometryEquiv B₂) :
    LinearEquiv.autCongr (φ : M₁ ≃ₗ[R] M₂) B₁.asymmetry = B₂.asymmetry := by
  ext x
  rw [LinearEquiv.autCongr_apply_apply]
  have h := map_asymmetry φ ((φ : M₁ ≃ₗ[R] M₂).symm x)
  rwa [← IsometryEquiv.coe_toLinearEquiv φ, LinearEquiv.apply_symm_apply] at h

/-- Explicit `LinearEquiv.trans` conjugation formula for `B₂.asymmetry` under
`φ : B₁.IsometryEquiv B₂`. -/
theorem asymmetry_eq_symm_trans_asymmetry_trans (φ : B₁.IsometryEquiv B₂) :
    B₂.asymmetry = (φ : M₁ ≃ₗ[R] M₂).symm.trans (B₁.asymmetry.trans (φ : M₁ ≃ₗ[R] M₂)) := by
  rw [← autCongr_asymmetry φ, LinearEquiv.autCongr_apply, LinearEquiv.trans_assoc]

/-- Conjugating `(B₁.asymmetry : M₁ →ₗ[R] M₁)` by `φ : B₁.IsometryEquiv B₂` yields
`(B₂.asymmetry : M₂ →ₗ[R] M₂)`. -/
theorem conj_asymmetry_of_isometryEquiv (φ : B₁.IsometryEquiv B₂) :
    (φ : M₁ ≃ₗ[R] M₂).conj (B₁.asymmetry : M₁ →ₗ[R] M₁) = (B₂.asymmetry : M₂ →ₗ[R] M₂) := by
  ext x
  have h := map_asymmetry φ ((φ : M₁ ≃ₗ[R] M₂).symm x)
  rw [← IsometryEquiv.coe_toLinearEquiv φ, LinearEquiv.apply_symm_apply] at h
  exact h

end Equivariance

/-- Every self-isometry `g ∈ B.isometryGroup` commutes with `B.asymmetry`. -/
theorem mul_asymmetry_of_mem_isometryGroup {B : BilinForm R M} [B.IsPerfPair] {g : M ≃ₗ[R] M}
    (hg : g ∈ B.isometryGroup) : g * B.asymmetry = B.asymmetry * g := by
  let φ : B.IsometryEquiv B := ⟨g, mem_isometryGroup_iff.mp hg⟩
  ext x; exact map_asymmetry φ x

/-- Every `g ∈ B.isometryGroup` commutes with `B.asymmetry` via `Commute`. -/
theorem commute_asymmetry_of_mem_isometryGroup {B : BilinForm R M} [B.IsPerfPair] {g : M ≃ₗ[R] M}
    (hg : g ∈ B.isometryGroup) : Commute g B.asymmetry := mul_asymmetry_of_mem_isometryGroup hg

/-- Riehm's asymmetry operator lies in the center of the isometry group `B.isometryGroup`. -/
theorem asymmetry_mem_center_isometryGroup (B : BilinForm R M) [B.IsPerfPair] :
    (⟨B.asymmetry, B.asymmetry_mem_isometryGroup⟩ : B.isometryGroup) ∈
      Subgroup.center B.isometryGroup := by
  rw [Subgroup.mem_center_iff]
  exact fun g ↦ Subtype.ext (mul_asymmetry_of_mem_isometryGroup g.property)

end DefsAndAlgebraicCalculus
section FieldLeftAdjointBridge

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On a finite-dimensional vector space, `B.leftAdjoint` agrees with
`B.leftAdjointOfNondegenerate`. -/
theorem leftAdjoint_eq_leftAdjointOfNondegenerate (B : BilinForm K V) [B.IsPerfPair]
    (hB : B.Nondegenerate) (f : Module.End K V) :
    B.leftAdjoint f = B.leftAdjointOfNondegenerate hB f :=
  (B.isAdjointPair_iff_eq_of_nondegenerate hB (B.leftAdjoint f) f).mp
    (B.isAdjointPair_leftAdjoint f)

/-- On a finite-dimensional vector space, `B.rightAdjoint` agrees with
`B.flip.leftAdjointOfNondegenerate`. -/
theorem rightAdjoint_eq_leftAdjointOfNondegenerate_flip (B : BilinForm K V) [B.IsPerfPair]
    (hB : B.Nondegenerate) (f : Module.End K V) :
    B.rightAdjoint f = B.flip.leftAdjointOfNondegenerate hB.flip f :=
  B.flip.leftAdjoint_eq_leftAdjointOfNondegenerate hB.flip f

end FieldLeftAdjointBridge
section SkewSymmAndSubringCenter

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Riehm's asymmetry operator equals `-LinearMap.id` as an `R`-linear endomorphism if and only if
`B` is skew-symmetric. -/
theorem asymmetry_toLinearMap_eq_neg_id_iff {B : BilinForm R M} [B.IsPerfPair] :
    (B.asymmetry : M →ₗ[R] M) = -LinearMap.id ↔ B.IsSkewSymm := by
  rw [eq_comm, eq_asymmetry_toLinearMap_iff, isSkewSymm_iff]
  refine forall₂_congr fun x y ↦ ?_
  simp only [LinearMap.neg_apply, LinearMap.id_apply, map_neg]
  exact ⟨fun h ↦ neg_eq_iff_eq_neg.mp h, fun h ↦ neg_eq_iff_eq_neg.mpr h⟩

/-- `(B.asymmetry : Module.End R M) = -1` if and only if `B` is skew-symmetric. -/
theorem asymmetry_toLinearMap_eq_neg_one_iff {B : BilinForm R M} [B.IsPerfPair] :
    (B.asymmetry : Module.End R M) = -1 ↔ B.IsSkewSymm := asymmetry_toLinearMap_eq_neg_id_iff

/-- For a skew-symmetric perfect pairing, `(B.asymmetry : M →ₗ[R] M) = -LinearMap.id`. -/
theorem IsSkewSymm.asymmetry_toLinearMap_eq_neg_id {B : BilinForm R M} [B.IsPerfPair]
    (hB : B.IsSkewSymm) : (B.asymmetry : M →ₗ[R] M) = -LinearMap.id :=
  asymmetry_toLinearMap_eq_neg_id_iff.mpr hB

/-- For a skew-symmetric perfect pairing, `B.asymmetry x = -x` for all `x : M`. -/
theorem IsSkewSymm.asymmetry_apply {B : BilinForm R M} [B.IsPerfPair] (hB : B.IsSkewSymm)
    (x : M) : B.asymmetry x = -x := congr($(hB.asymmetry_toLinearMap_eq_neg_id) x)

/-- For a skew-symmetric perfect pairing, `(B.asymmetry.symm : M →ₗ[R] M) = -LinearMap.id`. -/
theorem IsSkewSymm.asymmetry_symm_toLinearMap_eq_neg_id {B : BilinForm R M} [B.IsPerfPair]
    (hB : B.IsSkewSymm) : (B.asymmetry.symm : M →ₗ[R] M) = -LinearMap.id := by
  rw [asymmetry_symm]; exact hB.flip.asymmetry_toLinearMap_eq_neg_id

/-- For a skew-symmetric perfect pairing, left and right adjoints coincide. -/
theorem IsSkewSymm.leftAdjoint_eq_rightAdjoint {B : BilinForm R M} [B.IsPerfPair]
    (hB : B.IsSkewSymm) : B.leftAdjoint = B.rightAdjoint := by
  ext f x
  rw [B.leftAdjoint_eq_asymmetry_symm_comp_rightAdjoint_comp_asymmetry f,
    hB.asymmetry_toLinearMap_eq_neg_id, hB.asymmetry_symm_toLinearMap_eq_neg_id]
  simp

/-- For a skew-symmetric perfect pairing, `B.leftAdjoint` is an involution. -/
theorem IsSkewSymm.leftAdjoint_leftAdjoint {B : BilinForm R M} [B.IsPerfPair] (hB : B.IsSkewSymm)
    (f : Module.End R M) : B.leftAdjoint (B.leftAdjoint f) = f := by
  rw [B.leftAdjoint_leftAdjoint f, hB.asymmetry_toLinearMap_eq_neg_id,
    hB.asymmetry_symm_toLinearMap_eq_neg_id]; ext x; simp

/-- For a skew-symmetric perfect pairing, `B.rightAdjoint` is an involution. -/
theorem IsSkewSymm.rightAdjoint_rightAdjoint {B : BilinForm R M} [B.IsPerfPair] (hB : B.IsSkewSymm)
    (f : Module.End R M) : B.rightAdjoint (B.rightAdjoint f) = f := by
  rw [B.rightAdjoint_rightAdjoint f, hB.asymmetry_toLinearMap_eq_neg_id,
    hB.asymmetry_symm_toLinearMap_eq_neg_id]; ext x; simp

/-- For any symmetric or skew-symmetric perfect pairing, left and right adjoints coincide. -/
theorem leftAdjoint_eq_rightAdjoint_of_isSymm_or_isSkewSymm {B : BilinForm R M} [B.IsPerfPair]
    (hB : B.IsSymm ∨ B.IsSkewSymm) : B.leftAdjoint = B.rightAdjoint :=
  hB.elim IsSymm.leftAdjoint_eq_rightAdjoint IsSkewSymm.leftAdjoint_eq_rightAdjoint

/-- For any symmetric or skew-symmetric perfect pairing, `B.leftAdjoint` is an involution. -/
theorem leftAdjoint_leftAdjoint_of_isSymm_or_isSkewSymm {B : BilinForm R M} [B.IsPerfPair]
    (hB : B.IsSymm ∨ B.IsSkewSymm) (f : Module.End R M) : B.leftAdjoint (B.leftAdjoint f) = f :=
  hB.elim (fun h ↦ h.leftAdjoint_leftAdjoint f) (fun h ↦ h.leftAdjoint_leftAdjoint f)

/-- Left and right adjoints coincide for all `f : Module.End R M` if and only if `B.asymmetry`
lies in `Subring.center (Module.End R M)`. -/
theorem forall_leftAdjoint_eq_rightAdjoint_iff_mem_subringCenter {B : BilinForm R M}
    [B.IsPerfPair] :
    (∀ f, B.leftAdjoint f = B.rightAdjoint f) ↔
      (B.asymmetry : Module.End R M) ∈ Subring.center (Module.End R M) := by
  rw [forall_leftAdjoint_eq_rightAdjoint_iff_mem_center, Subalgebra.mem_center_iff,
    Subring.mem_center_iff]

/-- `B.leftAdjoint = B.rightAdjoint` if and only if `(B.asymmetry : Module.End R M)` lies in
`Subring.center (Module.End R M)`. -/
theorem leftAdjoint_eq_rightAdjoint_iff_mem_subringCenter {B : BilinForm R M} [B.IsPerfPair] :
    B.leftAdjoint = B.rightAdjoint ↔
      (B.asymmetry : Module.End R M) ∈ Subring.center (Module.End R M) :=
  LinearMap.ext_iff.trans forall_leftAdjoint_eq_rightAdjoint_iff_mem_subringCenter

end SkewSymmAndSubringCenter
section MatrixDetCharpoly

section ExplicitBasis

variable {I R M : Type*} [Fintype I] [DecidableEq I] [CommRing R] [AddCommGroup M] [Module R M]

/-- In a finite basis `b`, `B` is a perfect pairing iff `BilinForm.toMatrix b B` is a unit. -/
theorem isPerfPair_iff_isUnit_toMatrix {B : BilinForm R M} (b : Module.Basis I R M) :
    B.IsPerfPair ↔ IsUnit (BilinForm.toMatrix b B) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact ⟨fun h ↦ b.isUnit_det_of_isPerfPair b B h, fun h ↦ b.isPerfPair_of_isUnit_det b B h⟩

/-- The Gram matrix `BilinForm.toMatrix b B` of a perfect pairing `B` in any finite basis `b` is a
unit in `Matrix I I R`. -/
theorem isUnit_toMatrix (B : BilinForm R M) [B.IsPerfPair] (b : Module.Basis I R M) :
    IsUnit (BilinForm.toMatrix b B) := (isPerfPair_iff_isUnit_toMatrix b).mp ‹_›

/-- **Matrix formula for Riehm's asymmetry operator**: `G * Θ = Gᵀ` in any finite basis `b`. -/
theorem toMatrix_mul_toMatrix_asymmetry (B : BilinForm R M) [B.IsPerfPair]
    (b : Module.Basis I R M) :
    BilinForm.toMatrix b B * LinearMap.toMatrix b b (B.asymmetry : M →ₗ[R] M) =
      (BilinForm.toMatrix b B)ᵀ := by
  rw [← BilinForm.toMatrix_compRight]; ext i j; simp

/-- In any finite basis `b`, the matrix of `B.asymmetry` has determinant `1`. -/
theorem det_toMatrix_asymmetry (B : BilinForm R M) [B.IsPerfPair] (b : Module.Basis I R M) :
    (LinearMap.toMatrix b b (B.asymmetry : M →ₗ[R] M)).det = 1 := by
  have hdet := congr_arg Matrix.det (B.toMatrix_mul_toMatrix_asymmetry b)
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet
  exact (b.isUnit_det_of_isPerfPair b B ‹_›).mul_left_cancel (hdet.trans (mul_one _).symm)

/-- **Matrix conjugation identity for `B.asymmetry`**: `G * Θ * G⁻¹ = (Θ⁻¹)ᵀ` in any finite basis
`b`. -/
theorem toMatrix_mul_toMatrix_asymmetry_mul_inv (B : BilinForm R M) [B.IsPerfPair]
    (b : Module.Basis I R M) :
    BilinForm.toMatrix b B * LinearMap.toMatrix b b (B.asymmetry : M →ₗ[R] M) *
        (BilinForm.toMatrix b B)⁻¹ =
      (LinearMap.toMatrix b b (B.asymmetry.symm : M →ₗ[R] M))ᵀ := by
  set G := BilinForm.toMatrix b B
  set Θ := LinearMap.toMatrix b b (B.asymmetry : M →ₗ[R] M)
  set Θinv := LinearMap.toMatrix b b (B.asymmetry.symm : M →ₗ[R] M)
  have hGdet : IsUnit G.det := b.isUnit_det_of_isPerfPair b B ‹_›
  have hiso : Θᵀ * G * Θ = G :=
    (TauCeti.BilinForm.isIsometry_iff_toMatrix b).mp B.isIsometry_asymmetry
  have hmul : Θ * Θinv = 1 := by
    rw [← LinearMap.toMatrix_comp]
    have hcomp : (B.asymmetry : M →ₗ[R] M) ∘ₗ (B.asymmetry.symm : M →ₗ[R] M) = LinearMap.id := by
      ext x; simp
    simp [hcomp]
  have hmulT : Θinvᵀ * Θᵀ = 1 := by rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
  have hΘinvG : Θinvᵀ * G = G * Θ := by
    calc
      Θinvᵀ * G = Θinvᵀ * (Θᵀ * G * Θ) := by rw [hiso]
      _ = (Θinvᵀ * Θᵀ) * (G * Θ) := by simp [Matrix.mul_assoc]
      _ = G * Θ := by rw [hmulT, Matrix.one_mul]
  calc
    G * Θ * G⁻¹ = (Θinvᵀ * G) * G⁻¹ := by rw [hΘinvG]
    _ = Θinvᵀ * (G * G⁻¹) := by rw [Matrix.mul_assoc]
    _ = Θinvᵀ := by rw [Matrix.mul_nonsing_inv G hGdet, Matrix.mul_one]

/-- In any finite basis `b`, the matrices of `B.asymmetry.symm` and `B.asymmetry` have equal
characteristic polynomial. -/
theorem charpoly_toMatrix_asymmetry_symm (B : BilinForm R M) [B.IsPerfPair]
    (b : Module.Basis I R M) :
    (LinearMap.toMatrix b b (B.asymmetry.symm : M →ₗ[R] M)).charpoly =
      (LinearMap.toMatrix b b (B.asymmetry : M →ₗ[R] M)).charpoly := by
  have hconj := congr_arg Matrix.charpoly (B.toMatrix_mul_toMatrix_asymmetry_mul_inv b)
  have hGdet : IsUnit (BilinForm.toMatrix b B).det := b.isUnit_det_of_isPerfPair b B ‹_›
  rw [Matrix.charpoly_transpose, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hGdet, Matrix.one_mul] at hconj
  exact hconj.symm

end ExplicitBasis
section FiniteFree

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]
/-- On a finite free `R`-module `M`, `LinearMap.det (B.asymmetry : M →ₗ[R] M) = 1`. -/
@[simp, grind =] theorem det_asymmetry_toLinearMap (B : BilinForm R M) [B.IsPerfPair] :
    LinearMap.det (B.asymmetry : M →ₗ[R] M) = 1 := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [← LinearMap.det_toMatrix b]; exact B.det_toMatrix_asymmetry b

/-- On a finite free `R`-module `M`, `LinearEquiv.det B.asymmetry = 1`. -/
@[simp, grind =] theorem det_asymmetry (B : BilinForm R M) [B.IsPerfPair] :
    LinearEquiv.det B.asymmetry = 1 := by
  ext; rw [LinearEquiv.coe_det, Units.val_one, B.det_asymmetry_toLinearMap]

/-- On a finite free `R`-module `M`, `B.asymmetry` belongs to `B.specialIsometryGroup`. -/
theorem asymmetry_mem_specialIsometryGroup (B : BilinForm R M) [B.IsPerfPair] :
    B.asymmetry ∈ B.specialIsometryGroup :=
  mem_specialIsometryGroup_iff.mpr ⟨B.asymmetry_mem_isometryGroup, B.det_asymmetry⟩

/-- **Reciprocal characteristic polynomial identity**: on a finite free `R`-module `M`,
`LinearMap.charpoly (B.asymmetry.symm : M →ₗ[R] M) = LinearMap.charpoly (B.asymmetry : M →ₗ[R] M)`.
-/
theorem charpoly_asymmetry_symm (B : BilinForm R M) [B.IsPerfPair] :
    LinearMap.charpoly (B.asymmetry.symm : M →ₗ[R] M) =
      LinearMap.charpoly (B.asymmetry : M →ₗ[R] M) := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [← LinearMap.charpoly_toMatrix (B.asymmetry.symm : M →ₗ[R] M) b,
    ← LinearMap.charpoly_toMatrix (B.asymmetry : M →ₗ[R] M) b]
  exact B.charpoly_toMatrix_asymmetry_symm b

/-- On a finite free `R`-module `M`, the inverse asymmetry operator has the same trace as
`B.asymmetry`. -/
theorem trace_asymmetry_symm (B : BilinForm R M) [B.IsPerfPair] :
    LinearMap.trace R M (B.asymmetry.symm : M →ₗ[R] M) =
      LinearMap.trace R M (B.asymmetry : M →ₗ[R] M) := by
  classical
  let b := Module.Free.chooseBasis R M
  have hconj := congr_arg Matrix.trace (B.toMatrix_mul_toMatrix_asymmetry_mul_inv b)
  have hGdet : IsUnit (BilinForm.toMatrix b B).det := b.isUnit_det_of_isPerfPair b B ‹_›
  rw [Matrix.trace_transpose, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hGdet, Matrix.one_mul, ← LinearMap.trace_eq_matrix_trace R b,
    ← LinearMap.trace_eq_matrix_trace R b] at hconj
  exact hconj.symm

/-- On a finite free `R`-module `M`, `B.leftAdjoint f` has the same characteristic polynomial as
`f`. -/
@[simp, grind =] theorem charpoly_leftAdjoint (B : BilinForm R M) [B.IsPerfPair]
    (f : Module.End R M) : (B.leftAdjoint f).charpoly = f.charpoly := by
  rw [← B.toPerfPair_symm_conj_dualMap f, LinearEquiv.charpoly_conj, LinearMap.charpoly_dualMap]

/-- On a finite free `R`-module `M`, `B.rightAdjoint f` has the same characteristic polynomial as
`f`. -/
@[simp, grind =] theorem charpoly_rightAdjoint (B : BilinForm R M) [B.IsPerfPair]
    (f : Module.End R M) : (B.rightAdjoint f).charpoly = f.charpoly := B.flip.charpoly_leftAdjoint f

/-- On a finite free `R`-module `M`, `B.leftAdjoint f` has the same trace as `f`. -/
@[simp, grind =] theorem trace_leftAdjoint (B : BilinForm R M) [B.IsPerfPair]
    (f : Module.End R M) : LinearMap.trace R M (B.leftAdjoint f) = LinearMap.trace R M f := by
  rw [← B.toPerfPair_symm_conj_dualMap f, LinearMap.trace_conj']
  exact congr($(LinearMap.trace_transpose R M) f)

/-- On a finite free `R`-module `M`, `B.rightAdjoint f` has the same trace as `f`. -/
@[simp, grind =] theorem trace_rightAdjoint (B : BilinForm R M) [B.IsPerfPair]
    (f : Module.End R M) : LinearMap.trace R M (B.rightAdjoint f) = LinearMap.trace R M f :=
  B.flip.trace_leftAdjoint f

end FiniteFree
section IsometryDetTrace

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] {B₁ : BilinForm R M₁} {B₂ : BilinForm R M₂}
  [B₁.IsPerfPair] [B₂.IsPerfPair]
/-- Isometric perfect pairings have asymmetry endomorphisms with equal determinant. -/
theorem det_asymmetry_toLinearMap_eq_of_isometryEquiv (φ : B₁.IsometryEquiv B₂) :
    LinearMap.det (B₁.asymmetry : M₁ →ₗ[R] M₁) = LinearMap.det (B₂.asymmetry : M₂ →ₗ[R] M₂) := by
  rw [← conj_asymmetry_of_isometryEquiv φ]
  exact (LinearMap.det_conj (B₁.asymmetry : M₁ →ₗ[R] M₁) (φ : M₁ ≃ₗ[R] M₂)).symm

/-- Isometric perfect pairings have asymmetry automorphisms with equal unit determinant. -/
theorem det_asymmetry_eq_of_isometryEquiv (φ : B₁.IsometryEquiv B₂) :
    LinearEquiv.det B₁.asymmetry = LinearEquiv.det B₂.asymmetry := by
  ext; simpa only [LinearEquiv.coe_det] using det_asymmetry_toLinearMap_eq_of_isometryEquiv φ

/-- Isometric perfect pairings have asymmetry operators with equal trace. -/
theorem trace_asymmetry_eq_of_isometryEquiv (φ : B₁.IsometryEquiv B₂) :
    LinearMap.trace R M₁ (B₁.asymmetry : M₁ →ₗ[R] M₁) =
      LinearMap.trace R M₂ (B₂.asymmetry : M₂ →ₗ[R] M₂) := by
  rw [← conj_asymmetry_of_isometryEquiv φ, LinearMap.trace_conj']

end IsometryDetTrace
section IsometryCharpoly

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [Module.Free R M₁] [Module.Finite R M₁] [AddCommGroup M₂] [Module R M₂]
  [Module.Free R M₂] [Module.Finite R M₂]
  {B₁ : BilinForm R M₁} {B₂ : BilinForm R M₂} [B₁.IsPerfPair] [B₂.IsPerfPair]
/-- Isometric perfect pairings on finite free `R`-modules have asymmetry operators with identical
characteristic polynomial. -/
theorem charpoly_asymmetry_eq_of_isometryEquiv (φ : B₁.IsometryEquiv B₂) :
    LinearMap.charpoly (B₁.asymmetry : M₁ →ₗ[R] M₁) =
      LinearMap.charpoly (B₂.asymmetry : M₂ →ₗ[R] M₂) := by
  rw [← conj_asymmetry_of_isometryEquiv φ, LinearEquiv.charpoly_conj]

end IsometryCharpoly
end MatrixDetCharpoly
section Witnesses

variable (R : Type*) [CommRing R]

/-- Asymmetric upper-triangular perfect pairing `x 0 * y 0 + x 0 * y 1 + x 1 * y 1` on `Fin 2 → R`.
-/
def upperTriBilinFinTwo : BilinForm R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun x y : Fin 2 → R ↦ x 0 * y 0 + x 0 * y 1 + x 1 * y 1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

/-- Explicit `LinearMap.mk₂` definition of `upperTriBilinFinTwo R`. -/
theorem upperTriBilinFinTwo_def :
    upperTriBilinFinTwo R =
      LinearMap.mk₂ R (fun x y : Fin 2 → R ↦ x 0 * y 0 + x 0 * y 1 + x 1 * y 1)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring) := rfl

/-- Evaluating `upperTriBilinFinTwo R` on `x, y : Fin 2 → R` gives
`x 0 * y 0 + x 0 * y 1 + x 1 * y 1`. -/
@[simp, grind =] theorem upperTriBilinFinTwo_apply (x y : Fin 2 → R) :
    upperTriBilinFinTwo R x y = x 0 * y 0 + x 0 * y 1 + x 1 * y 1 := rfl

/-- `upperTriBilinFinTwo R` is a perfect pairing over every commutative ring `R`. -/
instance instIsPerfPairUpperTriBilinFinTwo : (upperTriBilinFinTwo R).IsPerfPair := by
  refine (Pi.basisFun R (Fin 2)).isPerfPair_of_isUnit_det (Pi.basisFun R (Fin 2))
    (upperTriBilinFinTwo R) ?_
  rw [Matrix.det_fin_two]; simp [LinearMap.toMatrix₂_apply]

/-- Explicit formula `(upperTriBilinFinTwo R).asymmetry y = ![-y 1, y 0 + y 1]`. -/
theorem asymmetry_upperTriBilinFinTwo_apply (y : Fin 2 → R) :
    (upperTriBilinFinTwo R).asymmetry y = ![-y 1, y 0 + y 1] := by
  refine (upperTriBilinFinTwo R).flip.toPerfPair.injective (LinearMap.ext fun x ↦ ?_)
  change upperTriBilinFinTwo R x ((upperTriBilinFinTwo R).asymmetry y) =
    upperTriBilinFinTwo R x ![-y 1, y 0 + y 1]
  rw [apply_asymmetry_right]
  simp only [upperTriBilinFinTwo_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Standard symmetric dot-product perfect pairing `x 0 * y 0 + x 1 * y 1` on `Fin 2 → R`. -/
def dotBilinFinTwo : BilinForm R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun x y : Fin 2 → R ↦ x 0 * y 0 + x 1 * y 1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

/-- Explicit `LinearMap.mk₂` definition of `dotBilinFinTwo R`. -/
theorem dotBilinFinTwo_def :
    dotBilinFinTwo R =
      LinearMap.mk₂ R (fun x y : Fin 2 → R ↦ x 0 * y 0 + x 1 * y 1)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring) := rfl

/-- Evaluating `dotBilinFinTwo R` on `x, y : Fin 2 → R` gives `x 0 * y 0 + x 1 * y 1`. -/
@[simp, grind =] theorem dotBilinFinTwo_apply (x y : Fin 2 → R) :
    dotBilinFinTwo R x y = x 0 * y 0 + x 1 * y 1 := rfl

/-- `dotBilinFinTwo R` is a perfect pairing over every commutative ring `R`. -/
instance instIsPerfPairDotBilinFinTwo : (dotBilinFinTwo R).IsPerfPair := by
  refine (Pi.basisFun R (Fin 2)).isPerfPair_of_isUnit_det (Pi.basisFun R (Fin 2))
    (dotBilinFinTwo R) ?_
  rw [Matrix.det_fin_two]; simp [LinearMap.toMatrix₂_apply]

/-- `dotBilinFinTwo R` is symmetric. -/
theorem isSymm_dotBilinFinTwo : (dotBilinFinTwo R).IsSymm := ⟨fun x y ↦ by simp [mul_comm]⟩

/-- The asymmetry operator of `dotBilinFinTwo R` is the identity equivalence. -/
@[simp, grind =] theorem asymmetry_dotBilinFinTwo :
    (dotBilinFinTwo R).asymmetry = LinearEquiv.refl R (Fin 2 → R) :=
  (isSymm_dotBilinFinTwo R).asymmetry_eq_refl

/-- Left and right adjoints of `dotBilinFinTwo R` coincide. -/
theorem leftAdjoint_dotBilinFinTwo_eq_rightAdjoint :
    (dotBilinFinTwo R).leftAdjoint = (dotBilinFinTwo R).rightAdjoint :=
  (isSymm_dotBilinFinTwo R).leftAdjoint_eq_rightAdjoint

/-- `skewSymmFinTwo R` is a perfect pairing over every commutative ring `R`. -/
instance instIsPerfPairSkewSymmFinTwo : (skewSymmFinTwo R).IsPerfPair := by
  refine (Pi.basisFun R (Fin 2)).isPerfPair_of_isUnit_det (Pi.basisFun R (Fin 2))
    (skewSymmFinTwo R) ?_
  rw [Matrix.det_fin_two]; simp [LinearMap.toMatrix₂_apply]

/-- The asymmetry operator of `skewSymmFinTwo R` acts as `-LinearMap.id`. -/
@[simp, grind =] theorem asymmetry_toLinearMap_skewSymmFinTwo :
    ((skewSymmFinTwo R).asymmetry : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) = -LinearMap.id :=
  (isSkewSymm_skewSymmFinTwo R).asymmetry_toLinearMap_eq_neg_id

section Nontrivial

variable [Nontrivial R]

/-- Over `[Nontrivial R]`, `dotBilinFinTwo R` is nonzero. -/
theorem dotBilinFinTwo_ne_zero : dotBilinFinTwo R ≠ 0 := fun h0 ↦ by
  have h1 : dotBilinFinTwo R ![1, 0] ![1, 0] = 0 := by rw [h0]; rfl
  simp at h1

/-- Over `[Nontrivial R]`, `upperTriBilinFinTwo R` is not symmetric. -/
theorem not_isSymm_upperTriBilinFinTwo : ¬ (upperTriBilinFinTwo R).IsSymm := fun h ↦ by
  have h01 := h.eq ![1, 0] ![0, 1]; simp at h01

/-- Over `[Nontrivial R]`, `upperTriBilinFinTwo R` is not skew-symmetric. -/
theorem not_isSkewSymm_upperTriBilinFinTwo : ¬ (upperTriBilinFinTwo R).IsSkewSymm := fun h ↦ by
  have h01 := h ![1, 0] ![0, 1]; simp at h01

/-- Over `[Nontrivial R]`, `(upperTriBilinFinTwo R).asymmetry ≠ LinearEquiv.refl`. -/
theorem asymmetry_upperTriBilinFinTwo_ne_refl :
    (upperTriBilinFinTwo R).asymmetry ≠ LinearEquiv.refl R (Fin 2 → R) :=
  mt asymmetry_eq_refl_iff.mp (not_isSymm_upperTriBilinFinTwo R)

/-- Over `[Nontrivial R]`, `((upperTriBilinFinTwo R).asymmetry : Module.End R _) ≠ -LinearMap.id`.
-/
theorem asymmetry_toLinearMap_upperTriBilinFinTwo_ne_neg_id :
    ((upperTriBilinFinTwo R).asymmetry : Module.End R (Fin 2 → R)) ≠ -LinearMap.id :=
  mt asymmetry_toLinearMap_eq_neg_id_iff.mp (not_isSkewSymm_upperTriBilinFinTwo R)

/-- Over `[Nontrivial R]`, `upperTriBilinFinTwo R` admits an explicit endomorphism whose left and
right adjoints differ. -/
theorem exists_leftAdjoint_ne_rightAdjoint_upperTriBilinFinTwo :
    ∃ f : Module.End R (Fin 2 → R),
      (upperTriBilinFinTwo R).leftAdjoint f ≠ (upperTriBilinFinTwo R).rightAdjoint f := by
  let f : Module.End R (Fin 2 → R) :=
    (LinearMap.single R (fun _ : Fin 2 ↦ R) 0).comp (LinearMap.proj 0)
  refine ⟨f, fun h ↦ zero_ne_one (α := R) ?_⟩
  have hL0 : (upperTriBilinFinTwo R).leftAdjoint f ![0, 1] = 0 := by
    refine (upperTriBilinFinTwo R).toPerfPair.injective (LinearMap.ext fun y ↦ ?_)
    change upperTriBilinFinTwo R ((upperTriBilinFinTwo R).leftAdjoint f ![0, 1]) y =
      upperTriBilinFinTwo R 0 y
    rw [apply_leftAdjoint_left]; simp [f]
  have hval := congr_arg (fun g : Module.End R (Fin 2 → R) ↦
    upperTriBilinFinTwo R ![1, 0] (g ![0, 1])) h
  change upperTriBilinFinTwo R ![1, 0] ((upperTriBilinFinTwo R).leftAdjoint f ![0, 1]) =
    upperTriBilinFinTwo R ![1, 0] ((upperTriBilinFinTwo R).rightAdjoint f ![0, 1]) at hval
  rw [hL0, map_zero, apply_rightAdjoint_right] at hval
  simp [f] at hval

/-- Non-vacuity witness: over `[Nontrivial R]`, `Fin 2 → R` carries a perfect pairing that is
neither symmetric nor skew-symmetric. -/
theorem exists_isPerfPair_not_isSymm_and_not_isSkewSymm :
    ∃ B : BilinForm R (Fin 2 → R), B.IsPerfPair ∧ ¬ B.IsSymm ∧ ¬ B.IsSkewSymm :=
  ⟨upperTriBilinFinTwo R, inferInstance, not_isSymm_upperTriBilinFinTwo R,
    not_isSkewSymm_upperTriBilinFinTwo R⟩

/-- Non-vacuity witness: over `[Nontrivial R]`, `Fin 2 → R` carries a nonzero symmetric perfect
pairing. -/
theorem exists_isPerfPair_isSymm_ne_zero :
    ∃ B : BilinForm R (Fin 2 → R), B.IsPerfPair ∧ B.IsSymm ∧ B ≠ 0 :=
  ⟨dotBilinFinTwo R, inferInstance, isSymm_dotBilinFinTwo R, dotBilinFinTwo_ne_zero R⟩

/-- Negative non-vacuity witness: over `[Nontrivial R]`, `0 : BilinForm R R` is not a perfect
pairing. -/
theorem exists_not_isPerfPair : ∃ B : BilinForm R R, ¬ B.IsPerfPair :=
  ⟨0, fun h ↦ one_ne_zero (h.separatingLeft 1 fun _ ↦ rfl)⟩

end Nontrivial
end Witnesses
end LinearMap.BilinForm
