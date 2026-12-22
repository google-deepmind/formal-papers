module

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.Algebra.Lie.InvariantForm.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hom-Lie Algebras, Centroid Twist Maps, and Quadratic Lie and Hom-Lie Algebras

Algebraic foundations for Hom-Lie algebras, their morphisms and isomorphisms, centroid
(equivariant) twist endomorphisms, quadratic Hom-Lie algebras, and quadratic Lie forms over
commutative rings and fields, proved under standard Lean axioms.

## Main declarations

- **Hom-Lie algebras and morphisms**:
  - `HomLie.Algebra`, `HomLie.Algebra.bracket_self`, `HomLie.Algebra.bracket_anticomm`,
    `HomLie.Algebra.bracket_swap`, `HomLie.Algebra.hom_jacobi`, `HomLie.Algebra.ad`,
    `HomLie.Algebra.ofLieAlgebra`.
  - `HomLie.Hom`, `HomLie.Hom.id`, `HomLie.Hom.comp`, `HomLie.Equiv`, `HomLie.Equiv.toHom`,
    `HomLie.Equiv.refl`, `HomLie.Equiv.symm`, `HomLie.Equiv.trans`.
- **Centroid (equivariant) twist maps**:
  - `HomLie.Algebra.IsCentroidTwist`, `HomLie.Algebra.isCentroidTwist_def`,
    `HomLie.Algebra.isCentroidTwist_iff`,
    `HomLie.Algebra.IsCentroidTwist.twist_bracket_right`,
    `HomLie.Algebra.IsCentroidTwist.bracket_twist_left_eq_right`,
    `HomLie.Algebra.IsCentroidTwist.jacobi_of_injective`,
    `HomLie.Algebra.IsCentroidTwist.jacobi_of_bijective`,
    `HomLie.Equiv.isCentroidTwist_iff`, `HomLie.IsCentroidTwist`.
- **Quadratic Hom-Lie algebras**:
  - `HomLie.QuadraticAlgebra`, `HomLie.QuadraticAlgebra.ker_twist_eq_orthogonal_range`,
    `HomLie.QuadraticAlgebra.range_twist_eq_orthogonal_ker`,
    `HomLie.QuadraticAlgebra.finrank_range_twist_add_finrank_ker_twist`,
    `HomLie.QuadraticAlgebra.prod`, `HomLie.QuadraticAlgebra.instIsCentroidTwistProd`.
- **Quadratic Lie forms**:
  - `LinearMap.BilinForm.IsQuadraticLie`, `LinearMap.BilinForm.isQuadraticLie_def`,
    `LinearMap.BilinForm.isQuadraticLie_iff`,
    `LinearMap.BilinForm.IsQuadraticLie.toQuadraticHomLie`,
    `LinearMap.BilinForm.IsQuadraticLie.orthogonal_derived_eq_center`,
    `LinearMap.BilinForm.IsQuadraticLie.orthogonal_center_eq_derived`,
    `LinearMap.BilinForm.IsQuadraticLie.finrank_derived_add_finrank_center`,
    `LinearMap.BilinForm.IsQuadraticLie.two_le_finrank_derived_of_not_isLieAbelian`.
- **Concrete benchmarks**:
  - `HomLie.threeDimNonLie`, `HomLie.threeDimNonLie_twist_ne_zero`,
    `HomLie.threeDimNonLie_jacobi_ne_zero`,
    `LinearMap.BilinForm.isQuadraticLie_iff_of_isLieAbelian`,
    `LinearMap.BilinForm.isQuadraticLie_mul`, `LinearMap.BilinForm.not_isQuadraticLie_zero`.

## References

* R. García-Delgado, G. Salgado, O. A. Sánchez-Valenzuela, *On quadratic Hom-Lie algebras with
  twist maps in their centroids and their relationship with quadratic Lie algebras*,
  arXiv:2212.13584 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace HomLie

/-! ### Hom-Lie algebras and morphisms -/

/-- A Hom-Lie algebra `(L, μ, T)` over a commutative ring `R` consists of an `R`-module `L`,
an alternating `R`-bilinear bracket `μ : L →ₗ[R] L →ₗ[R] L`, and an `R`-linear twist endomorphism
`T : L →ₗ[R] L` satisfying the cyclic Hom-Jacobi identity
`μ(T(x), μ(y, z)) + μ(T(y), μ(z, x)) + μ(T(z), μ(x, y)) = 0`. -/
@[ext]
structure Algebra (R : Type*) (L : Type*) [CommRing R] [AddCommGroup L] [Module R L] where
  /-- The alternating bilinear Hom-Lie product `μ`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- The linear twist endomorphism `T`. -/
  twist : L →ₗ[R] L
  /-- Alternating property `μ(x, x) = 0`. -/
  bracket_self' : ∀ x : L, bracket x x = 0
  /-- The cyclic Hom-Jacobi identity
  `μ(T(x), μ(y, z)) + μ(T(y), μ(z, x)) + μ(T(z), μ(x, y)) = 0`. -/
  hom_jacobi' : ∀ x y z : L,
    bracket (twist x) (bracket y z) + bracket (twist y) (bracket z x) +
      bracket (twist z) (bracket x y) = 0

namespace Algebra

section CommRing

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

@[simp, grind =]
theorem bracket_self (H : Algebra R L) (x : L) : H.bracket x x = 0 :=
  H.bracket_self' x

/-- Polarizing `μ(x + y, x + y) = 0` yields `μ(x, y) + μ(y, x) = 0`. -/
theorem bracket_anticomm (H : Algebra R L) (x y : L) :
    H.bracket x y + H.bracket y x = 0 := by
  have h := H.bracket_self (x + y)
  simp only [map_add, LinearMap.add_apply, bracket_self, zero_add, add_zero] at h
  rwa [add_comm] at h

/-- Skew-symmetry `μ(x, y) = -μ(y, x)` of the Hom-Lie bracket. -/
theorem bracket_swap (H : Algebra R L) (x y : L) :
    H.bracket x y = -H.bracket y x :=
  eq_neg_of_add_eq_zero_left (H.bracket_anticomm x y)

/-- The cyclic Hom-Jacobi identity for a Hom-Lie algebra `H`. -/
theorem hom_jacobi (H : Algebra R L) (x y z : L) :
    H.bracket (H.twist x) (H.bracket y z) + H.bracket (H.twist y) (H.bracket z x) +
      H.bracket (H.twist z) (H.bracket x y) = 0 :=
  H.hom_jacobi' x y z

/-- The Hom-Lie adjoint map `x ↦ μ(x, ·)` viewed as an `R`-linear map into `L →ₗ[R] L`. -/
def ad (H : Algebra R L) : L →ₗ[R] L →ₗ[R] L :=
  H.bracket

theorem ad_def (H : Algebra R L) : H.ad = H.bracket := by
  rfl

@[simp, grind =]
theorem ad_apply (H : Algebra R L) (x y : L) : H.ad x y = H.bracket x y := by
  rfl

end CommRing

section OfLieAlgebra

/-- Every Lie algebra `L` over `R` defines a Hom-Lie algebra with bracket `⁅x, y⁆` and identity
twist map `LinearMap.id`. -/
def ofLieAlgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : Algebra R L where
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⁅x, y⁆
          map_add' := lie_add x
          map_smul' := fun r y ↦ lie_smul r x y }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ add_lie x y z
      map_smul' := fun r x ↦ LinearMap.ext fun z ↦ smul_lie r x z }
  twist := LinearMap.id
  bracket_self' := lie_self
  hom_jacobi' := lie_jacobi

@[simp, grind =]
theorem ofLieAlgebra_bracket_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) : (ofLieAlgebra R L).bracket x y = ⁅x, y⁆ := by
  rfl

@[simp, grind =]
theorem ofLieAlgebra_twist (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (ofLieAlgebra R L).twist = LinearMap.id := by
  rfl

end OfLieAlgebra

end Algebra

/-- A morphism of Hom-Lie algebras `(L₁, μ₁, T₁) → (L₂, μ₂, T₂)` is an `R`-linear map `ψ`
satisfying `ψ(μ₁(x, y)) = μ₂(ψ(x), ψ(y))` and `ψ(T₁(x)) = T₂(ψ(x))`. -/
structure Hom {R L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (H₁ : Algebra R L₁) (H₂ : Algebra R L₂) where
  /-- The underlying `R`-linear map. -/
  toLinearMap : L₁ →ₗ[R] L₂
  /-- Compatibility with the Hom-Lie brackets. -/
  map_bracket' : ∀ x y : L₁,
    toLinearMap (H₁.bracket x y) = H₂.bracket (toLinearMap x) (toLinearMap y)
  /-- Intertwining property `ψ ∘ T₁ = T₂ ∘ ψ` for the twist maps. -/
  map_twist' : ∀ x : L₁, toLinearMap (H₁.twist x) = H₂.twist (toLinearMap x)

namespace Hom

section Morphisms

variable {R L₁ L₂ L₃ : Type*} [CommRing R]
  [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₂] [Module R L₂]
  [AddCommGroup L₃] [Module R L₃]
  {H₁ : Algebra R L₁} {H₂ : Algebra R L₂} {H₃ : Algebra R L₃}

/-- `FunLike` instance coercing a Hom-Lie morphism to a function. -/
instance instFunLike : FunLike (Hom H₁ H₂) L₁ L₂ where
  coe f := f.toLinearMap
  coe_injective f₁ f₂ h := by
    cases f₁
    cases f₂
    congr
    exact DFunLike.coe_injective h

/-- `LinearMapClass` instance for Hom-Lie morphisms. -/
instance instLinearMapClass : LinearMapClass (Hom H₁ H₂) R L₁ L₂ where
  map_add f := f.toLinearMap.map_add'
  map_smulₛₗ f := f.toLinearMap.map_smul'

@[ext]
theorem ext {f₁ f₂ : Hom H₁ H₂} (h : ∀ x, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp, grind =]
theorem toLinearMap_apply (f : Hom H₁ H₂) (x : L₁) : f.toLinearMap x = f x := by
  rfl

@[simp, grind =]
theorem mk_apply (f : L₁ →ₗ[R] L₂) (hb : ∀ x y, f (H₁.bracket x y) = H₂.bracket (f x) (f y))
    (ht : ∀ x, f (H₁.twist x) = H₂.twist (f x)) (x : L₁) :
    (⟨f, hb, ht⟩ : Hom H₁ H₂) x = f x := by
  rfl

@[simp, grind =]
theorem map_bracket (f : Hom H₁ H₂) (x y : L₁) :
    f (H₁.bracket x y) = H₂.bracket (f x) (f y) :=
  f.map_bracket' x y

@[simp, grind =]
theorem map_twist (f : Hom H₁ H₂) (x : L₁) :
    f (H₁.twist x) = H₂.twist (f x) :=
  f.map_twist' x

/-- The identity morphism on a Hom-Lie algebra `H`. -/
def id (H : Algebra R L₁) : Hom H H where
  toLinearMap := LinearMap.id
  map_bracket' _ _ := rfl
  map_twist' _ := rfl

@[simp, grind =]
theorem id_apply (H : Algebra R L₁) (x : L₁) : Hom.id H x = x := by
  rfl

@[simp, grind =]
theorem id_toLinearMap (H : Algebra R L₁) : (Hom.id H).toLinearMap = LinearMap.id := by
  rfl

/-- Composition of Hom-Lie morphisms. -/
def comp (g : Hom H₂ H₃) (f : Hom H₁ H₂) : Hom H₁ H₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_bracket' x y := by simp only [LinearMap.comp_apply, toLinearMap_apply, map_bracket]
  map_twist' x := by simp only [LinearMap.comp_apply, toLinearMap_apply, map_twist]

@[simp, grind =]
theorem comp_apply (g : Hom H₂ H₃) (f : Hom H₁ H₂) (x : L₁) :
    g.comp f x = g (f x) := by
  rfl

@[simp, grind =]
theorem comp_toLinearMap (g : Hom H₂ H₃) (f : Hom H₁ H₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by
  rfl

end Morphisms

end Hom

/-- An isomorphism of Hom-Lie algebras `(L₁, μ₁, T₁) ≃ (L₂, μ₂, T₂)` is an `R`-linear equivalence
preserving both the Hom-Lie brackets and the twist maps. -/
structure Equiv {R L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (H₁ : Algebra R L₁) (H₂ : Algebra R L₂) where
  /-- The underlying `R`-linear equivalence. -/
  toLinearEquiv : L₁ ≃ₗ[R] L₂
  /-- Compatibility with the Hom-Lie brackets. -/
  map_bracket' : ∀ x y : L₁,
    toLinearEquiv (H₁.bracket x y) = H₂.bracket (toLinearEquiv x) (toLinearEquiv y)
  /-- Compatibility with the twist maps. -/
  map_twist' : ∀ x : L₁, toLinearEquiv (H₁.twist x) = H₂.twist (toLinearEquiv x)

namespace Equiv

section Equivs

variable {R L₁ L₂ L₃ : Type*} [CommRing R]
  [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₂] [Module R L₂]
  [AddCommGroup L₃] [Module R L₃]
  {H₁ : Algebra R L₁} {H₂ : Algebra R L₂} {H₃ : Algebra R L₃}

/-- `EquivLike` instance for Hom-Lie isomorphisms. -/
instance instEquivLike : EquivLike (Equiv H₁ H₂) L₁ L₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁
    cases e₂
    congr
    exact DFunLike.coe_injective h

/-- `LinearEquivClass` instance for Hom-Lie isomorphisms. -/
instance instLinearEquivClass : LinearEquivClass (Equiv H₁ H₂) R L₁ L₂ where
  map_add e := e.toLinearEquiv.map_add'
  map_smulₛₗ e := e.toLinearEquiv.map_smul'

@[ext]
theorem ext {e₁ e₂ : Equiv H₁ H₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- View a Hom-Lie isomorphism as a Hom-Lie morphism. -/
def toHom (e : Equiv H₁ H₂) : Hom H₁ H₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_bracket' := e.map_bracket'
  map_twist' := e.map_twist'

@[simp, grind =]
theorem toLinearEquiv_apply (e : Equiv H₁ H₂) (x : L₁) : e.toLinearEquiv x = e x := by
  rfl

@[simp, grind =]
theorem toHom_apply (e : Equiv H₁ H₂) (x : L₁) : e.toHom x = e x := by
  rfl

@[simp, grind =]
theorem mk_apply (e : L₁ ≃ₗ[R] L₂) (hb : ∀ x y, e (H₁.bracket x y) = H₂.bracket (e x) (e y))
    (ht : ∀ x, e (H₁.twist x) = H₂.twist (e x)) (x : L₁) :
    (⟨e, hb, ht⟩ : Equiv H₁ H₂) x = e x := by
  rfl

@[simp, grind =]
theorem map_bracket (e : Equiv H₁ H₂) (x y : L₁) :
    e (H₁.bracket x y) = H₂.bracket (e x) (e y) :=
  e.map_bracket' x y

@[simp, grind =]
theorem map_twist (e : Equiv H₁ H₂) (x : L₁) :
    e (H₁.twist x) = H₂.twist (e x) :=
  e.map_twist' x

/-- The identity isomorphism on a Hom-Lie algebra `H`. -/
def refl (H : Algebra R L₁) : Equiv H H where
  toLinearEquiv := LinearEquiv.refl R L₁
  map_bracket' _ _ := rfl
  map_twist' _ := rfl

@[simp, grind =]
theorem refl_apply (H : Algebra R L₁) (x : L₁) : Equiv.refl H x = x := by
  rfl

/-- Inverse of a Hom-Lie isomorphism. -/
def symm (e : Equiv H₁ H₂) : Equiv H₂ H₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_bracket' x y := by
    apply e.toLinearEquiv.injective
    rw [e.toLinearEquiv.apply_symm_apply, toLinearEquiv_apply, map_bracket]
    simp only [← toLinearEquiv_apply, LinearEquiv.apply_symm_apply]
  map_twist' x := by
    apply e.toLinearEquiv.injective
    rw [e.toLinearEquiv.apply_symm_apply, toLinearEquiv_apply, map_twist]
    simp only [← toLinearEquiv_apply, LinearEquiv.apply_symm_apply]

@[simp, grind =]
theorem symm_toLinearEquiv (e : Equiv H₁ H₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := by
  rfl

@[simp, grind =]
theorem symm_apply_apply (e : Equiv H₁ H₂) (x : L₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply (e : Equiv H₁ H₂) (y : L₂) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

@[simp, grind =]
theorem symm_symm (e : Equiv H₁ H₂) : e.symm.symm = e := by
  ext x
  rfl

/-- Composition of Hom-Lie isomorphisms. -/
def trans (e₁ : Equiv H₁ H₂) (e₂ : Equiv H₂ H₃) : Equiv H₁ H₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_bracket' x y := by simp only [LinearEquiv.trans_apply, toLinearEquiv_apply, map_bracket]
  map_twist' x := by simp only [LinearEquiv.trans_apply, toLinearEquiv_apply, map_twist]

@[simp, grind =]
theorem trans_apply (e₁ : Equiv H₁ H₂) (e₂ : Equiv H₂ H₃) (x : L₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := by
  rfl

end Equivs

end Equiv

/-! ### Centroid (equivariant) twist maps and the invertible-twist bridge -/

namespace Algebra

section CentroidTwist

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The twist map `T` of a Hom-Lie algebra `(L, μ, T)` lies in the centroid of `μ` (is
`μ`-equivariant) if `T(μ(x, y)) = μ(T(x), y)` for all `x, y ∈ L`. -/
def IsCentroidTwist (H : Algebra R L) : Prop :=
  ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) y

theorem isCentroidTwist_def (H : Algebra R L) :
    H.IsCentroidTwist = ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) y := by
  rfl

theorem isCentroidTwist_iff {H : Algebra R L} :
    H.IsCentroidTwist ↔ ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) y := by
  rfl

/-- Skew-symmetry transfers centroid equivariance from the first argument to the second:
`T(μ(x, y)) = μ(x, T(y))`. -/
theorem IsCentroidTwist.twist_bracket_right {H : Algebra R L} (hEq : H.IsCentroidTwist)
    (x y : L) : H.twist (H.bracket x y) = H.bracket x (H.twist y) := by
  rw [H.bracket_swap x y, map_neg, hEq y x, ← H.bracket_swap x (H.twist y)]

/-- For a centroid twist map, `μ(T(x), y) = μ(x, T(y))` for all `x, y ∈ L`. -/
theorem IsCentroidTwist.bracket_twist_left_eq_right {H : Algebra R L} (hEq : H.IsCentroidTwist)
    (x y : L) : H.bracket (H.twist x) y = H.bracket x (H.twist y) :=
  (hEq x y).symm.trans (hEq.twist_bracket_right x y)

/-- If the twist map `T` of a Hom-Lie algebra `(L, μ, T)` lies in the centroid of `μ` and is
injective, then `μ` satisfies the untwisted Jacobi identity. -/
theorem IsCentroidTwist.jacobi_of_injective {H : Algebra R L} (hEq : H.IsCentroidTwist)
    (hInj : Function.Injective H.twist) (x y z : L) :
    H.bracket x (H.bracket y z) + H.bracket y (H.bracket z x) +
      H.bracket z (H.bracket x y) = 0 := by
  apply hInj
  rw [map_zero, map_add, map_add, hEq x (H.bracket y z), hEq y (H.bracket z x),
    hEq z (H.bracket x y)]
  exact H.hom_jacobi x y z

/-- If the twist map `T` of a Hom-Lie algebra `(L, μ, T)` lies in the centroid of `μ` and is
bijective, then `μ` satisfies the untwisted Jacobi identity. -/
theorem IsCentroidTwist.jacobi_of_bijective {H : Algebra R L} (hEq : H.IsCentroidTwist)
    (hBij : Function.Bijective H.twist) (x y z : L) :
    H.bracket x (H.bracket y z) + H.bracket y (H.bracket z x) +
      H.bracket z (H.bracket x y) = 0 :=
  hEq.jacobi_of_injective hBij.injective x y z

end CentroidTwist

end Algebra

/-- Hom-Lie isomorphisms preserve the centroid twist property. -/
theorem Equiv.isCentroidTwist_iff {R L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : Algebra R L₁} {H₂ : Algebra R L₂} (e : Equiv H₁ H₂) :
    H₁.IsCentroidTwist ↔ H₂.IsCentroidTwist := by
  constructor
  · intro h x y
    have hxy := congrArg e (h (e.symm x) (e.symm y))
    simpa only [Equiv.map_twist, Equiv.map_bracket, Equiv.apply_symm_apply] using hxy
  · intro h x y
    apply e.toLinearEquiv.injective
    simpa only [Equiv.toLinearEquiv_apply, Equiv.map_twist, Equiv.map_bracket] using h (e x) (e y)

/-- Mixin typeclass witnessing that the twist map of a Hom-Lie algebra `H` lies in the centroid of
its Hom-Lie bracket: `T(μ(x, y)) = μ(T(x), y)` for all `x, y`. -/
class IsCentroidTwist {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (H : Algebra R L) : Prop where
  /-- Left centroid equivariance `T(μ(x, y)) = μ(T(x), y)` of the twist map. -/
  twist_bracket : ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) y

section IsCentroidTwistAPI

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

@[simp, grind =]
theorem isCentroidTwist_iff {H : Algebra R L} :
    IsCentroidTwist H ↔ H.IsCentroidTwist :=
  ⟨fun h ↦ h.twist_bracket, fun h ↦ ⟨h⟩⟩

/-- Extracts `HomLie.Algebra.IsCentroidTwist` from `[HomLie.IsCentroidTwist H]`. -/
theorem Algebra.isCentroidTwist_of_inst (H : Algebra R L) [HomLie.IsCentroidTwist H] :
    H.IsCentroidTwist :=
  HomLie.IsCentroidTwist.twist_bracket

theorem Algebra.twist_bracket_left (H : Algebra R L) [HomLie.IsCentroidTwist H] (x y : L) :
    H.twist (H.bracket x y) = H.bracket (H.twist x) y :=
  HomLie.IsCentroidTwist.twist_bracket x y

theorem Algebra.twist_bracket_right (H : Algebra R L) [HomLie.IsCentroidTwist H] (x y : L) :
    H.twist (H.bracket x y) = H.bracket x (H.twist y) :=
  (H.isCentroidTwist_of_inst).twist_bracket_right x y

theorem Algebra.bracket_twist_left_eq_right (H : Algebra R L) [HomLie.IsCentroidTwist H]
    (x y : L) : H.bracket (H.twist x) y = H.bracket x (H.twist y) :=
  (H.isCentroidTwist_of_inst).bracket_twist_left_eq_right x y

end IsCentroidTwistAPI

/-- Every ordinary Lie algebra viewed as a Hom-Lie algebra via `HomLie.Algebra.ofLieAlgebra` has
an equivariant (centroid) twist map (`LinearMap.id`). -/
instance Algebra.instIsCentroidTwistOfLieAlgebra
    (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    HomLie.IsCentroidTwist (Algebra.ofLieAlgebra R L) where
  twist_bracket _ _ := rfl

/-! ### Quadratic Hom-Lie algebras -/

/-- A quadratic Hom-Lie algebra `(L, μ, T, B)` over a commutative ring `R` is a Hom-Lie algebra
equipped with a symmetric, non-degenerate `R`-bilinear form `B` that is `μ`-invariant
(`B(μ(x, y), z) = B(x, μ(y, z))`) and makes the twist map `T` self-adjoint
(`B(T(x), y) = B(x, T(y))`). -/
@[ext]
structure QuadraticAlgebra (R : Type*) (L : Type*)
    [CommRing R] [AddCommGroup L] [Module R L] extends Algebra R L where
  /-- The symmetric non-degenerate `μ`-invariant bilinear metric `B`. -/
  metric : LinearMap.BilinForm R L
  /-- Symmetry of `B`. -/
  metric_isSymm' : metric.IsSymm
  /-- Non-degeneracy of `B`. -/
  metric_nondegenerate' : metric.Nondegenerate
  /-- Invariance of `B` under the Hom-Lie bracket: `B(μ(x, y), z) = B(x, μ(y, z))`. -/
  metric_invariant' : ∀ x y z : L, metric (bracket x y) z = metric x (bracket y z)
  /-- Self-adjointness of the twist map `T` with respect to `B`: `B(T(x), y) = B(x, T(y))`. -/
  twist_isSelfAdjoint' : ∀ x y : L, metric (twist x) y = metric x (twist y)

namespace QuadraticAlgebra

section CommRing

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The metric of a quadratic Hom-Lie algebra is symmetric. -/
theorem metric_isSymm (Q : QuadraticAlgebra R L) : Q.metric.IsSymm :=
  Q.metric_isSymm'

/-- The metric of a quadratic Hom-Lie algebra is reflexive. -/
theorem metric_isRefl (Q : QuadraticAlgebra R L) : Q.metric.IsRefl :=
  Q.metric_isSymm.isRefl

theorem metric_symm (Q : QuadraticAlgebra R L) (x y : L) :
    Q.metric x y = Q.metric y x :=
  Q.metric_isSymm.eq x y

/-- The metric of a quadratic Hom-Lie algebra is non-degenerate. -/
theorem metric_nondegenerate (Q : QuadraticAlgebra R L) : Q.metric.Nondegenerate :=
  Q.metric_nondegenerate'

/-- Associativity/invariance `B(μ(x, y), z) = B(x, μ(y, z))` of the metric. -/
theorem metric_invariant (Q : QuadraticAlgebra R L) (x y z : L) :
    Q.metric (Q.bracket x y) z = Q.metric x (Q.bracket y z) :=
  Q.metric_invariant' x y z

/-- Skew-adjointness `B(μ(x, y), z) = -B(y, μ(x, z))` of `ad_μ(x)` with respect to `B`. -/
theorem metric_bracket_skew (Q : QuadraticAlgebra R L) (x y z : L) :
    Q.metric (Q.bracket x y) z = -Q.metric y (Q.bracket x z) := by
  rw [Q.bracket_swap x y, map_neg, LinearMap.neg_apply, Q.metric_invariant y x z]

/-- Orthogonality `B(x, μ(x, y)) = 0` following from `B(μ(x, x), y) = 0` and `μ`-invariance. -/
@[simp, grind =]
theorem metric_bracket_self_right (Q : QuadraticAlgebra R L) (x y : L) :
    Q.metric x (Q.bracket x y) = 0 := by
  rw [← Q.metric_invariant x x y, Q.bracket_self, map_zero, LinearMap.zero_apply]

@[simp, grind =]
theorem metric_bracket_self_left_right (Q : QuadraticAlgebra R L) (x y : L) :
    Q.metric x (Q.bracket y x) = 0 := by
  rw [Q.bracket_swap y x, map_neg, metric_bracket_self_right, neg_zero]

@[simp, grind =]
theorem metric_bracket_right_self (Q : QuadraticAlgebra R L) (x y : L) :
    Q.metric (Q.bracket x y) x = 0 := by
  rw [Q.metric_symm, metric_bracket_self_right]

/-- Self-adjointness `B(T(x), y) = B(x, T(y))` of the twist map with respect to `B`. -/
theorem twist_isSelfAdjoint (Q : QuadraticAlgebra R L) (x y : L) :
    Q.metric (Q.twist x) y = Q.metric x (Q.twist y) :=
  Q.twist_isSelfAdjoint' x y

/-- Because `T` is `B`-self-adjoint and `B` is non-degenerate, `ker T` equals the `B`-orthogonal
complement of `range T`. -/
theorem ker_twist_eq_orthogonal_range (Q : QuadraticAlgebra R L) :
    LinearMap.ker Q.twist = Q.metric.orthogonal (LinearMap.range Q.twist) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · rintro hx _ ⟨y, rfl⟩
    rw [Q.twist_isSelfAdjoint, hx, map_zero]
  · intro hx
    apply Q.metric_nondegenerate.2
    intro y
    rw [← Q.twist_isSelfAdjoint]
    exact hx (Q.twist y) ⟨y, rfl⟩

end CommRing

section FiniteDimensional

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]

/-- In finite dimension over a field, `range T` equals the `B`-orthogonal complement of `ker T`. -/
theorem range_twist_eq_orthogonal_ker (Q : QuadraticAlgebra K L) :
    LinearMap.range Q.twist = Q.metric.orthogonal (LinearMap.ker Q.twist) := by
  rw [Q.ker_twist_eq_orthogonal_range,
    LinearMap.BilinForm.orthogonal_orthogonal Q.metric_nondegenerate Q.metric_isRefl]

/-- Rank-nullity dimension identity `dim(range T) + dim(ker T) = dim L` for the twist map. -/
theorem finrank_range_twist_add_finrank_ker_twist (Q : QuadraticAlgebra K L) :
    Module.finrank K (LinearMap.range Q.twist) + Module.finrank K (LinearMap.ker Q.twist) =
      Module.finrank K L :=
  LinearMap.finrank_range_add_finrank_ker Q.twist

end FiniteDimensional

section OrthogonalProd

variable {R L₁ L₂ : Type*} [CommRing R]
  [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]

/-- Orthogonal direct sum of two quadratic Hom-Lie algebras `(L₁, μ₁, T₁, B₁)` and
`(L₂, μ₂, T₂, B₂)` over a commutative ring `R`. -/
def prod (Q₁ : QuadraticAlgebra R L₁) (Q₂ : QuadraticAlgebra R L₂) :
    QuadraticAlgebra R (L₁ × L₂) where
  bracket :=
    { toFun := fun p ↦
        { toFun := fun q ↦ (Q₁.bracket p.1 q.1, Q₂.bracket p.2 q.2)
          map_add' := fun q₁ q₂ ↦
            Prod.ext (map_add (Q₁.bracket p.1) q₁.1 q₂.1) (map_add (Q₂.bracket p.2) q₁.2 q₂.2)
          map_smul' := fun c q ↦
            Prod.ext (map_smul (Q₁.bracket p.1) c q.1) (map_smul (Q₂.bracket p.2) c q.2) }
      map_add' := fun _ _ ↦ by ext q <;> simp
      map_smul' := fun _ _ ↦ by ext q <;> simp }
  twist := LinearMap.prodMap Q₁.twist Q₂.twist
  bracket_self' := by rintro ⟨x, s⟩; exact Prod.ext (Q₁.bracket_self x) (Q₂.bracket_self s)
  hom_jacobi' := by
    rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ ⟨x₃, s₃⟩
    exact Prod.ext (Q₁.hom_jacobi x₁ x₂ x₃) (Q₂.hom_jacobi s₁ s₂ s₃)
  metric :=
    Q₁.metric.compl₁₂ (LinearMap.fst R L₁ L₂) (LinearMap.fst R L₁ L₂) +
      Q₂.metric.compl₁₂ (LinearMap.snd R L₁ L₂) (LinearMap.snd R L₁ L₂)
  metric_isSymm' := by
    refine ⟨fun ⟨x, s⟩ ⟨y, t⟩ ↦ ?_⟩
    change Q₁.metric x y + Q₂.metric s t = Q₁.metric y x + Q₂.metric t s
    rw [Q₁.metric_symm, Q₂.metric_symm]
  metric_nondegenerate' := by
    constructor
    · rintro ⟨x, s⟩ h0
      refine Prod.ext (Q₁.metric_nondegenerate.1 x fun y ↦ ?_)
        (Q₂.metric_nondegenerate.1 s fun t ↦ ?_)
      · simpa using h0 (y, 0)
      · simpa using h0 (0, t)
    · rintro ⟨y, t⟩ h0
      refine Prod.ext (Q₁.metric_nondegenerate.2 y fun x ↦ ?_)
        (Q₂.metric_nondegenerate.2 t fun s ↦ ?_)
      · simpa using h0 (x, 0)
      · simpa using h0 (0, s)
  metric_invariant' := by
    rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ ⟨x₃, s₃⟩
    change Q₁.metric (Q₁.bracket x₁ x₂) x₃ + Q₂.metric (Q₂.bracket s₁ s₂) s₃ =
      Q₁.metric x₁ (Q₁.bracket x₂ x₃) + Q₂.metric s₁ (Q₂.bracket s₂ s₃)
    rw [Q₁.metric_invariant, Q₂.metric_invariant]
  twist_isSelfAdjoint' := by
    rintro ⟨x, s⟩ ⟨y, t⟩
    change Q₁.metric (Q₁.twist x) y + Q₂.metric (Q₂.twist s) t =
      Q₁.metric x (Q₁.twist y) + Q₂.metric s (Q₂.twist t)
    rw [Q₁.twist_isSelfAdjoint, Q₂.twist_isSelfAdjoint]

@[simp, grind =]
theorem prod_bracket_apply (Q₁ : QuadraticAlgebra R L₁) (Q₂ : QuadraticAlgebra R L₂)
    (x y : L₁) (s t : L₂) :
    (Q₁.prod Q₂).bracket (x, s) (y, t) = (Q₁.bracket x y, Q₂.bracket s t) := by
  rfl

@[simp, grind =]
theorem prod_twist_apply (Q₁ : QuadraticAlgebra R L₁) (Q₂ : QuadraticAlgebra R L₂)
    (x : L₁) (s : L₂) :
    (Q₁.prod Q₂).twist (x, s) = (Q₁.twist x, Q₂.twist s) := by
  rfl

@[simp, grind =]
theorem prod_metric_apply (Q₁ : QuadraticAlgebra R L₁) (Q₂ : QuadraticAlgebra R L₂)
    (x y : L₁) (s t : L₂) :
    (Q₁.prod Q₂).metric (x, s) (y, t) = Q₁.metric x y + Q₂.metric s t := by
  rfl

/-- Centroid equivariance of the twist map is preserved under orthogonal direct sums. -/
instance instIsCentroidTwistProd (Q₁ : QuadraticAlgebra R L₁) (Q₂ : QuadraticAlgebra R L₂)
    [IsCentroidTwist Q₁.toAlgebra] [IsCentroidTwist Q₂.toAlgebra] :
    IsCentroidTwist (Q₁.prod Q₂).toAlgebra where
  twist_bracket := by
    rintro ⟨x, s⟩ ⟨y, t⟩
    exact Prod.ext (Q₁.toAlgebra.twist_bracket_left x y) (Q₂.toAlgebra.twist_bracket_left s t)

end OrthogonalProd

end QuadraticAlgebra

/-! ### Concrete 3-dimensional non-Lie Hom-Lie algebra benchmark -/

section Benchmark

variable (R : Type*) [CommRing R]

/-- Explicit alternating bilinear bracket on `Fin 3 → R` defined on the standard basis by
`μ(e₀, e₁) = e₁`, `μ(e₁, e₂) = e₂`, and `μ(e₀, e₂) = 0`. -/
def threeDimNonLieBracket : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun u :=
    { toFun := fun v ↦ ![0, u 0 * v 1 - u 1 * v 0, u 1 * v 2 - u 2 * v 1]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp; all_goals ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp; all_goals ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp; all_goals ring
  map_smul' c u := LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp; all_goals ring

/-- Nonzero nilpotent twist endomorphism `T(u₀, u₁, u₂) = (0, 0, u₀)` (`T(e₀) = e₂`) on
`Fin 3 → R`. -/
def threeDimNonLieTwist : (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun u := ![0, 0, u 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c u := by ext i; fin_cases i <;> simp

/-- Concrete `3`-dimensional Hom-Lie algebra `(R³, μ, T)` with nonzero twist map whose bracket
does not satisfy the untwisted Jacobi identity over any nontrivial commutative ring `R`. -/
def threeDimNonLie : Algebra R (Fin 3 → R) where
  bracket := threeDimNonLieBracket R
  twist := threeDimNonLieTwist R
  bracket_self' u := by ext i; fin_cases i <;> simp [threeDimNonLieBracket]; all_goals ring
  hom_jacobi' u v w := by
    ext i; fin_cases i <;> simp [threeDimNonLieBracket, threeDimNonLieTwist]; ring

/-- Over any nontrivial commutative ring `R`, `threeDimNonLie R` has a nonzero twist map. -/
theorem threeDimNonLie_twist_ne_zero [Nontrivial R] : (threeDimNonLie R).twist ≠ 0 := by
  intro h
  have h2 := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 2
  simp [threeDimNonLie, threeDimNonLieTwist] at h2

/-- Over any nontrivial commutative ring `R`, the bracket of `threeDimNonLie R` violates the
untwisted Jacobi identity on `![1, 0, 0], ![0, 1, 0], ![0, 0, 1]`. -/
theorem threeDimNonLie_jacobi_ne_zero [Nontrivial R] :
    (threeDimNonLie R).bracket ![1, 0, 0] ((threeDimNonLie R).bracket ![0, 1, 0] ![0, 0, 1]) +
      (threeDimNonLie R).bracket ![0, 1, 0] ((threeDimNonLie R).bracket ![0, 0, 1] ![1, 0, 0]) +
      (threeDimNonLie R).bracket ![0, 0, 1] ((threeDimNonLie R).bracket ![1, 0, 0] ![0, 1, 0]) ≠
      0 := by
  intro h
  have h2 := congrFun h 2
  simp [threeDimNonLie, threeDimNonLieBracket] at h2

end Benchmark

end HomLie

/-! ### Quadratic Lie forms on Lie algebras -/

namespace LinearMap.BilinForm

/-- A bilinear form `B` on a Lie algebra `L` over `R` is a *quadratic Lie form* (making `(L, B)` a
quadratic Lie algebra) if `B` is symmetric, non-degenerate, and Lie-invariant. -/
def IsQuadraticLie {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (B : LinearMap.BilinForm R L) : Prop :=
  B.IsSymm ∧ B.Nondegenerate ∧ B.lieInvariant L

theorem isQuadraticLie_def {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (B : LinearMap.BilinForm R L) :
    B.IsQuadraticLie = (B.IsSymm ∧ B.Nondegenerate ∧ B.lieInvariant L) := by
  rfl

@[simp, grind =]
theorem isQuadraticLie_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {B : LinearMap.BilinForm R L} :
    B.IsQuadraticLie ↔ B.IsSymm ∧ B.Nondegenerate ∧ B.lieInvariant L := by
  rfl

namespace IsQuadraticLie

section CommRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {B : LinearMap.BilinForm R L}

theorem isSymm (hB : B.IsQuadraticLie) : B.IsSymm :=
  hB.1

theorem isRefl (hB : B.IsQuadraticLie) : B.IsRefl :=
  hB.isSymm.isRefl

theorem symm (hB : B.IsQuadraticLie) (x y : L) : B x y = B y x :=
  hB.isSymm.eq x y

theorem nondegenerate (hB : B.IsQuadraticLie) : B.Nondegenerate :=
  hB.2.1

theorem lieInvariant (hB : B.IsQuadraticLie) : B.lieInvariant L :=
  hB.2.2

/-- Associative invariance `B ⁅x, y⁆ z = B x ⁅y, z⁆` of a quadratic Lie form. -/
theorem apply_lie_eq (hB : B.IsQuadraticLie) (x y z : L) :
    B ⁅x, y⁆ z = B x ⁅y, z⁆ := by
  rw [← lie_skew x y, map_neg, LinearMap.neg_apply, hB.lieInvariant y x z, neg_neg]

/-- Constructs `B.IsQuadraticLie` from symmetry, non-degeneracy, and the associative invariance
identity `∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆`. -/
theorem of_apply_lie_eq (hSymm : B.IsSymm) (hNondeg : B.Nondegenerate)
    (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) : B.IsQuadraticLie := by
  refine ⟨hSymm, hNondeg, fun x y z ↦ ?_⟩
  rw [← lie_skew x y, map_neg, LinearMap.neg_apply, hInv y x z]

/-- Every quadratic Lie algebra `(L, B)` defines a quadratic Hom-Lie algebra with identity twist
map. -/
def toQuadraticHomLie (hB : B.IsQuadraticLie) : HomLie.QuadraticAlgebra R L where
  __ := HomLie.Algebra.ofLieAlgebra R L
  metric := B
  metric_isSymm' := hB.isSymm
  metric_nondegenerate' := hB.nondegenerate
  metric_invariant' := hB.apply_lie_eq
  twist_isSelfAdjoint' _ _ := rfl

@[simp, grind =]
theorem toQuadraticHomLie_toAlgebra (hB : B.IsQuadraticLie) :
    hB.toQuadraticHomLie.toAlgebra = HomLie.Algebra.ofLieAlgebra R L := by
  rfl

@[simp, grind =]
theorem toQuadraticHomLie_metric (hB : B.IsQuadraticLie) :
    hB.toQuadraticHomLie.metric = B := by
  rfl

/-- For a quadratic Lie form `B` on `L`, the `B`-orthogonal complement of the derived ideal
`[L, L]` equals the center `Z(L)`. -/
theorem orthogonal_derived_eq_center (hB : B.IsQuadraticLie) :
    B.orthogonal (LieAlgebra.derivedSeries R L 1).toSubmodule =
      (LieAlgebra.center R L).toSubmodule := by
  have h := LinearMap.BilinForm.orthogonal_derivedSeries_one_eq_center
    B hB.nondegenerate.2 hB.lieInvariant
  exact congrArg LieSubmodule.toSubmodule h

end CommRing

section FiniteDimensional

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {B : LinearMap.BilinForm K L}

/-- For a finite-dimensional quadratic Lie algebra `(L, B)` over a field, the `B`-orthogonal
complement of the center `Z(L)` equals the derived ideal `[L, L]`. -/
theorem orthogonal_center_eq_derived (hB : B.IsQuadraticLie) :
    B.orthogonal (LieAlgebra.center K L).toSubmodule =
      (LieAlgebra.derivedSeries K L 1).toSubmodule := by
  rw [← hB.orthogonal_derived_eq_center,
    LinearMap.BilinForm.orthogonal_orthogonal hB.nondegenerate hB.isRefl]

/-- Dimension complementarity `dim [L, L] + dim Z(L) = dim L` in a finite-dimensional quadratic Lie
algebra. -/
theorem finrank_derived_add_finrank_center (hB : B.IsQuadraticLie) :
    Module.finrank K (LieAlgebra.derivedSeries K L 1) +
      Module.finrank K (LieAlgebra.center K L) = Module.finrank K L := by
  change Module.finrank K (LieAlgebra.derivedSeries K L 1).toSubmodule +
      Module.finrank K (LieAlgebra.center K L).toSubmodule = Module.finrank K L
  rw [← hB.orthogonal_derived_eq_center]
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := B) (LieAlgebra.derivedSeries K L 1).toSubmodule
  rw [hB.nondegenerate.ker_eq_bot, inf_bot_eq, finrank_bot K L, add_zero] at h
  exact h

/-- Every non-abelian finite-dimensional quadratic Lie algebra over a field has derived ideal of
dimension at least `2` (since `dim(L / Z(L)) = dim [L, L] ≤ 1` forces `L` to be abelian). -/
theorem two_le_finrank_derived_of_not_isLieAbelian (hB : B.IsQuadraticLie)
    (hAb : ¬IsLieAbelian L) :
    2 ≤ Module.finrank K (LieAlgebra.derivedSeries K L 1) := by
  by_contra! h_lt
  apply hAb
  let Z : Submodule K L := (LieAlgebra.center K L).toSubmodule
  have hquot : Module.finrank K (L ⧸ Z) ≤ 1 := by
    have h1 := Submodule.finrank_quotient_add_finrank Z
    have h2 := hB.finrank_derived_add_finrank_center
    change Module.finrank K (LieAlgebra.derivedSeries K L 1).toSubmodule +
      Module.finrank K Z = Module.finrank K L at h2
    change Module.finrank K (LieAlgebra.derivedSeries K L 1).toSubmodule < 2 at h_lt
    lia
  have hex : ∃ u : L, ∀ x : L, ∃ c : K, x - c • u ∈ LieAlgebra.center K L := by
    by_cases htriv : ∀ q : L ⧸ Z, q = 0
    · refine ⟨0, fun x ↦ ⟨0, ?_⟩⟩
      have hx : Z.mkQ x = 0 := htriv (Z.mkQ x)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      change x - 0 • (0 : L) ∈ Z
      rwa [zero_smul, sub_zero]
    · push Not at htriv
      obtain ⟨q₀, hq₀⟩ := htriv
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective Z q₀
      have hspan_one : Module.finrank K (K ∙ Z.mkQ u) = 1 := finrank_span_singleton hq₀
      have htop_le : Module.finrank K (⊤ : Submodule K (L ⧸ Z)) ≤
          Module.finrank K (K ∙ Z.mkQ u) := by
        rw [finrank_top, hspan_one]
        exact hquot
      have htop : (K ∙ Z.mkQ u) = ⊤ :=
        Submodule.eq_of_le_of_finrank_le le_top htop_le
      refine ⟨u, fun x ↦ ?_⟩
      have hx : Z.mkQ x ∈ (K ∙ Z.mkQ u) := by
        rw [htop]
        exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
      refine ⟨c, ?_⟩
      have hmk : Z.mkQ (x - c • u) = 0 := by
        rw [map_sub, map_smul, hc, sub_self]
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
  obtain ⟨u, hu⟩ := hex
  refine LieModule.IsTrivial.mk fun x y ↦ ?_
  obtain ⟨a, ha⟩ := hu x
  obtain ⟨b, hb⟩ := hu y
  rw [LieModule.mem_maxTrivSubmodule] at ha hb
  have hx : x = (x - a • u) + a • u := (sub_add_cancel x (a • u)).symm
  have hy : y = (y - b • u) + b • u := (sub_add_cancel y (b • u)).symm
  have h1 : ⁅x - a • u, (y - b • u) + b • u⁆ = 0 := by
    rw [← lie_skew (x - a • u), ha, neg_zero]
  rw [hx, hy, add_lie, h1, zero_add, lie_add, smul_lie, hb, smul_zero, zero_add,
    smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

end FiniteDimensional

end IsQuadraticLie

section QuadraticLieBenchmarks

/-- On an abelian Lie algebra `L`, a bilinear form `B` is a quadratic Lie form if and only if `B`
is symmetric and non-degenerate. -/
theorem isQuadraticLie_iff_of_isLieAbelian {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [IsLieAbelian L] {B : LinearMap.BilinForm R L} :
    B.IsQuadraticLie ↔ B.IsSymm ∧ B.Nondegenerate :=
  ⟨fun h ↦ ⟨h.1, h.2.1⟩,
    fun h ↦ ⟨h.1, h.2, fun x y z ↦ by simp [LieModule.IsTrivial.trivial]⟩⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Over any field `K`, multiplication `(x, y) ↦ x * y` is a quadratic Lie form on the
`1`-dimensional abelian Lie algebra `K`. -/
theorem isQuadraticLie_mul (K : Type*) [Field K] :
    IsQuadraticLie (LinearMap.mul K K : LinearMap.BilinForm K K) := by
  refine IsQuadraticLie.of_apply_lie_eq ⟨fun x y ↦ mul_comm x y⟩ ⟨?_, ?_⟩ ?_
  · intro x hx
    simpa using hx 1
  · intro y hy
    simpa using hy 1
  · intro x y z
    simp [LieRing.of_associative_ring_bracket, mul_comm x y, mul_comm y z]

/-- The zero bilinear form on any nontrivial Lie algebra `L` is not a quadratic Lie form. -/
theorem not_isQuadraticLie_zero {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [Nontrivial L] : ¬(0 : LinearMap.BilinForm R L).IsQuadraticLie := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  exact hx (h.nondegenerate.1 x fun _ ↦ rfl)

end QuadraticLieBenchmarks

end LinearMap.BilinForm
