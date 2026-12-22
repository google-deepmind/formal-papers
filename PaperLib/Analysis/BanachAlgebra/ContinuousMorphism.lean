module

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Analysis.Normed.Algebra.UnitizationL1
public import Mathlib.Topology.Algebra.Algebra.Equiv

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Algebra.Unitization.Basic

/-!
# Continuous Non-Unital Algebra Morphisms and Topological Equivalences

This module develops bundled continuous non-unital `R`-algebra homomorphisms
(`ContinuousNonUnitalAlgHom`, denoted `A →ₙA[R] B` in scope `PaperLib.ContinuousNonUnitalAlg`)
and topological non-unital `R`-algebra isomorphisms (`ContinuousNonUnitalAlgEquiv`, denoted
`A ≃ₙA[R] B` in scope `PaperLib.ContinuousNonUnitalAlg`), extending `NonUnitalAlgHom`
(`A →ₙₐ[R] B`) and `NonUnitalAlgEquiv` (`A ≃ₙₐ[R] B`) with continuity and homeomorphism structure.

We establish the Banach Bounded Inverse constructor (`ContinuousNonUnitalAlgEquiv.ofBijective`)
upgrading bijective continuous non-unital algebra morphisms between Banach algebras to topological
algebra isomorphisms, closed-range and corestriction constructors for isometric non-unital algebra
embeddings (`ContinuousNonUnitalAlgHom.isClosed_range_of_isometry` and
`ContinuousNonUnitalAlgEquiv.ofIsometry`), coordinatewise direct-product and closed-subalgebra
equivalences, and functoriality of the external $\ell^1$-unitization
(`WithLp.unitizationContinuousAlgHom` and `WithLp.unitizationContinuousAlgEquivCongr`).

## Main declarations

- `ContinuousNonUnitalAlgHom` (`A →ₙA[R] B`): bundled continuous non-unital `R`-algebra
  homomorphisms with `FunLike`, `NonUnitalAlgHomClass`, and `ContinuousMapClass` instances.
- `ContinuousNonUnitalAlgHom.isClosed_range_of_isometry`: the range of an isometric non-unital
  algebra homomorphism out of a complete space into a normed algebra is closed.
- `ContinuousNonUnitalAlgEquiv` (`A ≃ₙA[R] B`): bundled topological non-unital `R`-algebra
  isomorphisms extending `A ≃ₙₐ[R] B` and `A ≃ₜ B`.
- `ContinuousNonUnitalAlgEquiv.ofBijective`: Banach Bounded Inverse Theorem constructor for
  bijective continuous non-unital algebra homomorphisms between complete normed algebras.
- `ContinuousNonUnitalAlgEquiv.ofIsometry`: corestriction of an isometric non-unital algebra
  homomorphism onto its range as an isometric `ContinuousNonUnitalAlgEquiv`.
- `ContinuousNonUnitalAlgEquiv.prodCongr`, `ContinuousNonUnitalAlgEquiv.subalgebraMap`:
  coordinatewise direct-product congruence and subalgebra image equivalence.
- `WithLp.unitizationContinuousAlgHom`, `WithLp.unitizationContinuousAlgEquivCongr`: functoriality
  of the external $\ell^1$-unitization `WithLp 1 (Unitization 𝕜 A)`.

## References

* Yemon Choi, *Triviality of the generalized Lau product associated to a Banach algebra
  homomorphism*, arXiv:1511.07868 (2015) (source licensed under CC BY 4.0).
-/

public section

open Set Topology
open scoped NonUnitalAlgEquiv

/-! ### Continuous non-unital algebra homomorphisms -/

/-- A continuous non-unital `R`-algebra homomorphism from `A` to `B` (denoted `A →ₙA[R] B`) is a
non-unital algebra homomorphism `A →ₙₐ[R] B` whose underlying function is continuous. -/
structure ContinuousNonUnitalAlgHom (R A B : Type*) [Monoid R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [DistribMulAction R B]
    extends A →ₙₐ[R] B where
  /-- Continuity of a bundled non-unital topological algebra homomorphism. -/
  cont : Continuous toFun := by fun_prop

/-- Reinterpret a `ContinuousNonUnitalAlgHom` as a `NonUnitalAlgHom` by forgetting continuity. -/
add_decl_doc ContinuousNonUnitalAlgHom.toNonUnitalAlgHom

/-- Scoped notation `A →ₙA[R] B` for continuous non-unital `R`-algebra homomorphisms from `A` to
`B`. -/
scoped[PaperLib.ContinuousNonUnitalAlg] notation:25 A " →ₙA[" R "] " B =>
  ContinuousNonUnitalAlgHom R A B

open scoped PaperLib.ContinuousNonUnitalAlg

namespace ContinuousNonUnitalAlgHom

section Basic

variable {R A B C : Type*} [Monoid R]
  [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [DistribMulAction R A]
  [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [DistribMulAction R B]
  [NonUnitalNonAssocSemiring C] [TopologicalSpace C] [DistribMulAction R C]

/-- `ContinuousNonUnitalAlgHom` coerces to functions via `FunLike`. -/
@[macro_inline]
instance instFunLike : FunLike (A →ₙA[R] B) A B where
  coe f := f.toNonUnitalAlgHom
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- `ContinuousNonUnitalAlgHom` satisfies `NonUnitalAlgHomClass`. -/
@[expose]
instance instNonUnitalAlgHomClass : NonUnitalAlgHomClass (A →ₙA[R] B) R A B where
  map_smulₛₗ f := map_smul f.toNonUnitalAlgHom
  map_add f := map_add f.toNonUnitalAlgHom
  map_zero f := map_zero f.toNonUnitalAlgHom
  map_mul f := map_mul f.toNonUnitalAlgHom

/-- `ContinuousNonUnitalAlgHom` satisfies `ContinuousMapClass`. -/
@[expose]
instance instContinuousMapClass : ContinuousMapClass (A →ₙA[R] B) A B where
  map_continuous f := f.cont

@[simp, grind =]
theorem coe_toNonUnitalAlgHom (f : A →ₙA[R] B) : ⇑f.toNonUnitalAlgHom = f := rfl

@[simp]
theorem coe_mk (f : A →ₙₐ[R] B) (hf : Continuous f) : ⇑(mk f hf) = f := rfl

@[simp, grind =]
theorem toNonUnitalAlgHom_apply (f : A →ₙA[R] B) (a : A) : f.toNonUnitalAlgHom a = f a := rfl

/-- Forgetting continuity from `A →ₙA[R] B` to `A →ₙₐ[R] B` is injective. -/
theorem toNonUnitalAlgHom_injective :
    Function.Injective (toNonUnitalAlgHom : (A →ₙA[R] B) → A →ₙₐ[R] B) := by
  rintro ⟨f, _⟩ ⟨g, _⟩ rfl
  rfl

/-- Two continuous non-unital algebra homomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : A →ₙA[R] B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Continuity of `f : A →ₙA[R] B`. -/
@[fun_prop]
protected theorem continuous (f : A →ₙA[R] B) : Continuous f := f.cont

variable (R A) in
/-- The identity map as a continuous non-unital `R`-algebra homomorphism. -/
@[expose]
protected def id : A →ₙA[R] A where
  toNonUnitalAlgHom := NonUnitalAlgHom.id R A
  cont := continuous_id

/-- `A →ₙA[R] A` is inhabited by the identity morphism. -/
instance instInhabitedId : Inhabited (A →ₙA[R] A) := ⟨ContinuousNonUnitalAlgHom.id R A⟩

@[simp]
theorem coe_id : ⇑(ContinuousNonUnitalAlgHom.id R A) = _root_.id := rfl

@[grind =]
theorem id_apply (a : A) : ContinuousNonUnitalAlgHom.id R A a = a := rfl

/-- Composition of continuous non-unital `R`-algebra homomorphisms. -/
@[expose]
def comp (g : B →ₙA[R] C) (f : A →ₙA[R] B) : A →ₙA[R] C where
  toNonUnitalAlgHom := g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom
  cont := g.continuous.comp f.continuous

@[simp]
theorem coe_comp (g : B →ₙA[R] C) (f : A →ₙA[R] B) : ⇑(g.comp f) = g ∘ f := rfl

@[grind =]
theorem comp_apply (g : B →ₙA[R] C) (f : A →ₙA[R] B) (a : A) : g.comp f a = g (f a) := rfl

@[simp, grind =]
theorem id_comp (f : A →ₙA[R] B) : (ContinuousNonUnitalAlgHom.id R B).comp f = f :=
  ext fun _ ↦ rfl

@[simp, grind =]
theorem comp_id (f : A →ₙA[R] B) : f.comp (ContinuousNonUnitalAlgHom.id R A) = f :=
  ext fun _ ↦ rfl

/-- The zero morphism between topological non-unital `R`-algebras. -/
instance instZero : Zero (A →ₙA[R] B) where
  zero :=
    { toFun := 0
      map_smul' := fun _ _ ↦ (smul_zero _).symm
      map_zero' := rfl
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_mul' := fun _ _ ↦ (mul_zero 0).symm
      cont := continuous_const }

@[simp, grind =]
theorem zero_apply (a : A) : (0 : A →ₙA[R] B) a = 0 := rfl

@[simp]
theorem coe_zero : ⇑(0 : A →ₙA[R] B) = 0 := rfl

variable (R A B) in
/-- First coordinate projection from a product of topological non-unital `R`-algebras. -/
@[expose]
def fst : A × B →ₙA[R] A where
  toNonUnitalAlgHom := NonUnitalAlgHom.fst R A B
  cont := continuous_fst

variable (R A B) in
/-- Second coordinate projection from a product of topological non-unital `R`-algebras. -/
@[expose]
def snd : A × B →ₙA[R] B where
  toNonUnitalAlgHom := NonUnitalAlgHom.snd R A B
  cont := continuous_snd

@[simp, grind =]
theorem fst_apply (x : A × B) : fst R A B x = x.1 := rfl

@[simp, grind =]
theorem snd_apply (x : A × B) : snd R A B x = x.2 := rfl

/-- Coordinatewise product of two continuous non-unital `R`-algebra homomorphisms. -/
@[expose]
def prod (f : A →ₙA[R] B) (g : A →ₙA[R] C) : A →ₙA[R] B × C where
  toNonUnitalAlgHom := f.toNonUnitalAlgHom.prod g.toNonUnitalAlgHom
  cont := f.continuous.prodMk g.continuous

@[simp, grind =]
theorem prod_apply (f : A →ₙA[R] B) (g : A →ₙA[R] C) (a : A) : f.prod g a = (f a, g a) := rfl

end Basic

section Module

variable {R A B : Type*} [Semiring R]
  [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module R A]
  [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [Module R B]

/-- Reinterpret a continuous non-unital `R`-algebra homomorphism as a continuous linear map. -/
@[expose]
def toContinuousLinearMap (f : A →ₙA[R] B) : A →L[R] B where
  toFun := f
  map_add' := map_add f
  map_smul' := map_smul f
  cont := f.cont

theorem toContinuousLinearMap_def (f : A →ₙA[R] B) :
    f.toContinuousLinearMap =
      { toFun := f, map_add' := map_add f, map_smul' := map_smul f, cont := f.cont } :=
  rfl

@[simp]
theorem coe_toContinuousLinearMap (f : A →ₙA[R] B) : ⇑f.toContinuousLinearMap = f := rfl

@[grind =]
theorem toContinuousLinearMap_apply (f : A →ₙA[R] B) (a : A) : f.toContinuousLinearMap a = f a :=
  rfl

end Module

section Subalgebra

variable {R A B : Type*} [CommSemiring R]
  [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module R A]
  [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [Module R B]

/-- Corestrict a continuous non-unital `R`-algebra homomorphism onto a non-unital subalgebra
containing its image. -/
@[expose]
def codRestrict (f : A →ₙA[R] B) (S : NonUnitalSubalgebra R B) (hf : ∀ a, f a ∈ S) :
    A →ₙA[R] S where
  toFun a := ⟨f a, hf a⟩
  map_smul' r a := Subtype.ext (map_smul f r a)
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x y)
  map_mul' x y := Subtype.ext (map_mul f x y)
  cont := f.continuous.subtype_mk hf

@[simp, grind =]
theorem coe_codRestrict_apply (f : A →ₙA[R] B) (S : NonUnitalSubalgebra R B) (hf : ∀ a, f a ∈ S)
    (a : A) : (f.codRestrict S hf a : B) = f a := rfl

end Subalgebra

section Isometry

variable {R A B : Type*} [CommSemiring R]
  [NonUnitalSeminormedRing A] [Module R A] [CompleteSpace A]
  [NonUnitalNormedRing B] [Module R B]

/-- If `f : A →ₙA[R] B` is an isometric non-unital algebra homomorphism from a complete space `A`
into a normed algebra `B`, then its range is a closed non-unital subalgebra of `B`. -/
theorem isClosed_range_of_isometry (f : A →ₙA[R] B) (hf : Isometry f) :
    IsClosed (f.toNonUnitalAlgHom.range : Set B) := by
  have hrange : (f.toNonUnitalAlgHom.range : Set B) = Set.range f := rfl
  rw [hrange]
  exact ((completeSpace_iff_isComplete_range hf.isUniformInducing).mp inferInstance).isClosed

end Isometry

end ContinuousNonUnitalAlgHom

/-- Forget unit preservation on a `ContinuousAlgHom` to obtain a `ContinuousNonUnitalAlgHom`. -/
@[expose]
def ContinuousAlgHom.toContinuousNonUnitalAlgHom {R A B : Type*} [CommSemiring R]
    [Semiring A] [TopologicalSpace A] [Algebra R A]
    [Semiring B] [TopologicalSpace B] [Algebra R B] (f : A →A[R] B) : A →ₙA[R] B where
  toNonUnitalAlgHom := f.toAlgHom.toNonUnitalAlgHom
  cont := f.continuous

@[simp]
theorem ContinuousAlgHom.coe_toContinuousNonUnitalAlgHom {R A B : Type*} [CommSemiring R]
    [Semiring A] [TopologicalSpace A] [Algebra R A]
    [Semiring B] [TopologicalSpace B] [Algebra R B] (f : A →A[R] B) :
    ⇑f.toContinuousNonUnitalAlgHom = f := rfl

@[grind =]
theorem ContinuousAlgHom.toContinuousNonUnitalAlgHom_apply {R A B : Type*} [CommSemiring R]
    [Semiring A] [TopologicalSpace A] [Algebra R A]
    [Semiring B] [TopologicalSpace B] [Algebra R B] (f : A →A[R] B) (a : A) :
    f.toContinuousNonUnitalAlgHom a = f a := rfl

/-- The subtype inclusion of a non-unital subalgebra as a continuous non-unital algebra
homomorphism. -/
@[expose]
def NonUnitalSubalgebra.subtypeContinuous {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module R A]
    (S : NonUnitalSubalgebra R A) : S →ₙA[R] A where
  toNonUnitalAlgHom := NonUnitalSubalgebraClass.subtype S
  cont := continuous_subtypeVal

@[simp, grind =]
theorem NonUnitalSubalgebra.subtypeContinuous_apply {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module R A]
    (S : NonUnitalSubalgebra R A) (x : S) : S.subtypeContinuous x = (x : A) := rfl

/-! ### Topological non-unital algebra isomorphisms -/

/-- A topological non-unital `R`-algebra isomorphism between `A` and `B` (denoted `A ≃ₙA[R] B`) is a
bijection that is both a `NonUnitalAlgEquiv` and a `Homeomorph`. -/
structure ContinuousNonUnitalAlgEquiv (R A B : Type*) [Add A] [Add B] [Mul A] [Mul B]
    [SMul R A] [SMul R B] [TopologicalSpace A] [TopologicalSpace B]
    extends A ≃ₙₐ[R] B, A ≃ₜ B

/-- Reinterpret a `ContinuousNonUnitalAlgEquiv` as a `NonUnitalAlgEquiv`. -/
add_decl_doc ContinuousNonUnitalAlgEquiv.toNonUnitalAlgEquiv

/-- Reinterpret a `ContinuousNonUnitalAlgEquiv` as a `Homeomorph`. -/
add_decl_doc ContinuousNonUnitalAlgEquiv.toHomeomorph

/-- Scoped notation `A ≃ₙA[R] B` for topological non-unital `R`-algebra isomorphisms between `A`
and `B`. -/
scoped[PaperLib.ContinuousNonUnitalAlg] notation:50 A " ≃ₙA[" R "] " B =>
  ContinuousNonUnitalAlgEquiv R A B

namespace ContinuousNonUnitalAlgEquiv

section Basic

variable {R A B C : Type*} [Add A] [Add B] [Add C] [Mul A] [Mul B] [Mul C]
  [SMul R A] [SMul R B] [SMul R C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- `ContinuousNonUnitalAlgEquiv` is an `EquivLike` structure. -/
@[macro_inline]
instance instEquivLike : EquivLike (A ≃ₙA[R] B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    rcases e₁ with ⟨⟨⟨⟨_, _, _, _⟩, _, _⟩, _⟩, _, _⟩
    rcases e₂ with ⟨⟨⟨⟨_, _, _, _⟩, _, _⟩, _⟩, _, _⟩
    congr

/-- `ContinuousNonUnitalAlgEquiv` satisfies `AlgEquivClass`. -/
@[expose]
instance instNonUnitalAlgEquivClass : AlgEquivClass (A ≃ₙA[R] B) R A B where
  map_mul e := e.map_mul'
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

/-- `ContinuousNonUnitalAlgEquiv` satisfies `HomeomorphClass`. -/
@[expose]
instance instHomeomorphClass : HomeomorphClass (A ≃ₙA[R] B) A B where
  map_continuous e := e.continuous_toFun
  inv_continuous e := e.continuous_invFun

/-- Direct `FunLike` instance on `A ≃ₙA[R] B`. -/
@[macro_inline]
instance instFunLike : FunLike (A ≃ₙA[R] B) A B where
  coe e := e.toFun
  coe_injective := DFunLike.coe_injective

@[simp, grind =]
theorem coe_toNonUnitalAlgEquiv (e : A ≃ₙA[R] B) : ⇑e.toNonUnitalAlgEquiv = e := rfl

@[simp, grind =]
theorem coe_toHomeomorph (e : A ≃ₙA[R] B) : ⇑e.toHomeomorph = e := rfl

@[simp]
theorem coe_mk (e : A ≃ₙₐ[R] B) (h₁ h₂) : ⇑(mk e h₁ h₂) = e := rfl

/-- Two topological non-unital algebra isomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : A ≃ₙA[R] B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Continuity of `e : A ≃ₙA[R] B`. -/
@[fun_prop]
protected theorem continuous (e : A ≃ₙA[R] B) : Continuous e := e.continuous_toFun

@[simp]
theorem isClosed_image (e : A ≃ₙA[R] B) {s : Set A} : IsClosed (e '' s) ↔ IsClosed s :=
  e.toHomeomorph.isClosed_image

variable (R A) in
/-- The identity map as a topological non-unital `R`-algebra isomorphism. -/
@[expose, refl]
protected def refl : A ≃ₙA[R] A where
  toNonUnitalAlgEquiv := NonUnitalAlgEquiv.refl R A
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- `A ≃ₙA[R] A` is inhabited by `ContinuousNonUnitalAlgEquiv.refl R A`. -/
instance instInhabited : Inhabited (A ≃ₙA[R] A) := ⟨ContinuousNonUnitalAlgEquiv.refl R A⟩

@[simp]
theorem coe_refl : ⇑(ContinuousNonUnitalAlgEquiv.refl R A) = id := rfl

@[grind =]
theorem refl_apply (a : A) : ContinuousNonUnitalAlgEquiv.refl R A a = a := rfl

/-- The inverse of a topological non-unital `R`-algebra isomorphism. -/
@[expose, symm]
nonrec def symm (e : A ≃ₙA[R] B) : B ≃ₙA[R] A where
  toNonUnitalAlgEquiv := e.toNonUnitalAlgEquiv.symm
  continuous_toFun := e.continuous_invFun
  continuous_invFun := e.continuous_toFun

@[simp]
theorem invFun_eq_symm (e : A ≃ₙA[R] B) : EquivLike.inv e = e.symm := rfl

@[simp, grind =]
theorem symm_symm (e : A ≃ₙA[R] B) : e.symm.symm = e := rfl

@[simp, grind =]
theorem toNonUnitalAlgEquiv_symm (e : A ≃ₙA[R] B) :
    e.symm.toNonUnitalAlgEquiv = e.toNonUnitalAlgEquiv.symm := rfl

@[simp, grind =]
theorem apply_symm_apply (e : A ≃ₙA[R] B) (b : B) : e (e.symm b) = b :=
  e.toNonUnitalAlgEquiv.apply_symm_apply b

@[simp, grind =]
theorem symm_apply_apply (e : A ≃ₙA[R] B) (a : A) : e.symm (e a) = a :=
  e.toNonUnitalAlgEquiv.symm_apply_apply a

/-- Continuity of `e.symm`. -/
@[fun_prop]
theorem continuous_symm (e : A ≃ₙA[R] B) : Continuous e.symm := e.continuous_invFun

/-- Composition of topological non-unital `R`-algebra isomorphisms. -/
@[expose, trans]
def trans (e₁ : A ≃ₙA[R] B) (e₂ : B ≃ₙA[R] C) : A ≃ₙA[R] C where
  toNonUnitalAlgEquiv := e₁.toNonUnitalAlgEquiv.trans e₂.toNonUnitalAlgEquiv
  continuous_toFun := e₂.continuous.comp e₁.continuous
  continuous_invFun := e₁.continuous_symm.comp e₂.continuous_symm

@[simp]
theorem coe_trans (e₁ : A ≃ₙA[R] B) (e₂ : B ≃ₙA[R] C) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

@[grind =]
theorem trans_apply (e₁ : A ≃ₙA[R] B) (e₂ : B ≃ₙA[R] C) (a : A) : e₁.trans e₂ a = e₂ (e₁ a) := rfl

@[simp, grind =]
theorem symm_trans_apply (e₁ : A ≃ₙA[R] B) (e₂ : B ≃ₙA[R] C) (c : C) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

end Basic

section HomAndLinear

variable {R A B : Type*}

/-- Reinterpret a topological non-unital `R`-algebra isomorphism as a
`ContinuousNonUnitalAlgHom`. -/
@[expose]
def toContinuousNonUnitalAlgHom [Monoid R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [DistribMulAction R B]
    (e : A ≃ₙA[R] B) : A →ₙA[R] B where
  toNonUnitalAlgHom := e.toNonUnitalAlgEquiv.toNonUnitalAlgHom
  cont := e.continuous

@[simp]
theorem coe_toContinuousNonUnitalAlgHom [Monoid R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [DistribMulAction R B]
    (e : A ≃ₙA[R] B) : ⇑e.toContinuousNonUnitalAlgHom = e := rfl

@[grind =]
theorem toContinuousNonUnitalAlgHom_apply [Monoid R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [DistribMulAction R B]
    (e : A ≃ₙA[R] B) (a : A) : e.toContinuousNonUnitalAlgHom a = e a := rfl

/-- Reinterpret a topological non-unital `R`-algebra isomorphism as a `ContinuousLinearEquiv`. -/
@[expose]
def toContinuousLinearEquiv [Semiring R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [Module R B]
    (e : A ≃ₙA[R] B) : A ≃L[R] B where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_add' := map_add e
  map_smul' := map_smul e
  continuous_toFun := e.continuous
  continuous_invFun := e.continuous_symm

@[simp]
theorem coe_toContinuousLinearEquiv [Semiring R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [Module R B]
    (e : A ≃ₙA[R] B) : ⇑e.toContinuousLinearEquiv = e := rfl

@[simp, grind =]
theorem toContinuousLinearEquiv_apply [Semiring R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [Module R B]
    (e : A ≃ₙA[R] B) (a : A) : e.toContinuousLinearEquiv a = e a := rfl

@[simp, grind =]
theorem toContinuousLinearEquiv_symm_apply [Semiring R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [Module R B]
    (e : A ≃ₙA[R] B) (b : B) : e.toContinuousLinearEquiv.symm b = e.symm b := rfl

/-- Construct a `ContinuousNonUnitalAlgEquiv` from two mutually inverse continuous non-unital
`R`-algebra homomorphisms. -/
@[expose]
def ofContinuousNonUnitalAlgHom [Monoid R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [DistribMulAction R B]
    (f : A →ₙA[R] B) (g : B →ₙA[R] A)
    (h_left : ∀ a, g (f a) = a) (h_right : ∀ b, f (g b) = b) : A ≃ₙA[R] B where
  toFun := f
  invFun := g
  left_inv := h_left
  right_inv := h_right
  map_mul' := map_mul f
  map_add' := map_add f
  map_smul' := map_smul f
  continuous_toFun := f.continuous
  continuous_invFun := g.continuous

@[simp, grind =]
theorem ofContinuousNonUnitalAlgHom_apply [Monoid R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [DistribMulAction R B]
    (f : A →ₙA[R] B) (g : B →ₙA[R] A) (h_left h_right) (a : A) :
    ofContinuousNonUnitalAlgHom f g h_left h_right a = f a := rfl

@[simp, grind =]
theorem ofContinuousNonUnitalAlgHom_symm_apply [Monoid R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [DistribMulAction R B]
    (f : A →ₙA[R] B) (g : B →ₙA[R] A) (h_left h_right) (b : B) :
    (ofContinuousNonUnitalAlgHom f g h_left h_right).symm b = g b := rfl

end HomAndLinear

section Constructors

/-- **Banach Bounded Inverse Theorem for non-unital Banach algebras**: any bijective continuous
non-unital `𝕜`-algebra homomorphism between complete normed algebras over a nontrivially normed
field `𝕜` has a continuous inverse and therefore defines a `ContinuousNonUnitalAlgEquiv`. -/
@[expose]
noncomputable def ofBijective {𝕜 A B : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [CompleteSpace A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [CompleteSpace B]
    (f : A →ₙA[𝕜] B) (hf : Function.Bijective f) : A ≃ₙA[𝕜] B :=
  let eqv : A ≃ B := Equiv.ofBijective f hf
  { toFun := f
    invFun := eqv.symm
    left_inv := eqv.left_inv
    right_inv := eqv.right_inv
    map_mul' := map_mul f
    map_add' := map_add f
    map_smul' := map_smul f
    continuous_toFun := f.continuous
    continuous_invFun := by
      let le : A ≃ₗ[𝕜] B :=
        { eqv with
          map_add' := map_add f
          map_smul' := map_smul f }
      exact LinearEquiv.continuous_symm (𝕜 := 𝕜) (𝕜' := 𝕜) (E := A) (F := B) le f.continuous }

@[simp, grind =]
theorem ofBijective_apply {𝕜 A B : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [CompleteSpace A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [CompleteSpace B]
    (f : A →ₙA[𝕜] B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := rfl

/-- Corestrict an isometric non-unital `R`-algebra homomorphism `f : A →ₙA[R] B` between normed
algebras onto its range `f.toNonUnitalAlgHom.range`, yielding an isometric topological non-unital
algebra isomorphism. -/
@[expose]
noncomputable def ofIsometry {R A B : Type*} [CommSemiring R]
    [NonUnitalNormedRing A] [Module R A]
    [NonUnitalNormedRing B] [Module R B]
    (f : A →ₙA[R] B) (hf : Isometry f) : A ≃ₙA[R] f.toNonUnitalAlgHom.range :=
  let e : A ≃ f.toNonUnitalAlgHom.range :=
    Equiv.ofBijective (fun a ↦ ⟨f a, a, rfl⟩)
      ⟨fun x y h ↦ hf.injective (congrArg Subtype.val h),
        fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  have he_coe (a : A) : (e a : B) = f a := rfl
  have hsymm_iso : Isometry e.symm := fun x y ↦ by
    rw [← hf.edist_eq, ← he_coe, ← he_coe, e.apply_symm_apply, e.apply_symm_apply]
    rfl
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_mul' x y := Subtype.ext (map_mul f x y)
    map_add' x y := Subtype.ext (map_add f x y)
    map_smul' r x := Subtype.ext (map_smul f r x)
    continuous_toFun := f.continuous.subtype_mk _
    continuous_invFun := hsymm_iso.continuous }

@[simp, grind =]
theorem coe_ofIsometry_apply {R A B : Type*} [CommSemiring R]
    [NonUnitalNormedRing A] [Module R A]
    [NonUnitalNormedRing B] [Module R B]
    (f : A →ₙA[R] B) (hf : Isometry f) (a : A) :
    (ofIsometry f hf a : B) = f a := rfl

/-- The topological algebra equivalence `ofIsometry f hf` onto `f.toNonUnitalAlgHom.range` is an
isometry. -/
theorem isometry_ofIsometry {R A B : Type*} [CommSemiring R]
    [NonUnitalNormedRing A] [Module R A]
    [NonUnitalNormedRing B] [Module R B]
    (f : A →ₙA[R] B) (hf : Isometry f) : Isometry (ofIsometry f hf) :=
  fun x y ↦ hf x y

/-- Coordinatewise product congruence of two topological non-unital `R`-algebra isomorphisms. -/
@[expose]
def prodCongr {R A₁ B₁ A₂ B₂ : Type*}
    [Add A₁] [Add B₁] [Add A₂] [Add B₂] [Mul A₁] [Mul B₁] [Mul A₂] [Mul B₂]
    [SMul R A₁] [SMul R B₁] [SMul R A₂] [SMul R B₂]
    [TopologicalSpace A₁] [TopologicalSpace B₁] [TopologicalSpace A₂] [TopologicalSpace B₂]
    (e₁ : A₁ ≃ₙA[R] B₁) (e₂ : A₂ ≃ₙA[R] B₂) : (A₁ × A₂) ≃ₙA[R] (B₁ × B₂) where
  toFun x := (e₁ x.1, e₂ x.2)
  invFun y := (e₁.symm y.1, e₂.symm y.2)
  left_inv x := Prod.ext (e₁.symm_apply_apply x.1) (e₂.symm_apply_apply x.2)
  right_inv y := Prod.ext (e₁.apply_symm_apply y.1) (e₂.apply_symm_apply y.2)
  map_mul' x y := Prod.ext (map_mul e₁ x.1 y.1) (map_mul e₂ x.2 y.2)
  map_add' x y := Prod.ext (map_add e₁ x.1 y.1) (map_add e₂ x.2 y.2)
  map_smul' r x := Prod.ext (map_smul e₁ r x.1) (map_smul e₂ r x.2)
  continuous_toFun := (e₁.continuous.comp continuous_fst).prodMk (e₂.continuous.comp continuous_snd)
  continuous_invFun :=
    (e₁.continuous_symm.comp continuous_fst).prodMk (e₂.continuous_symm.comp continuous_snd)

@[simp, grind =]
theorem prodCongr_apply {R A₁ B₁ A₂ B₂ : Type*}
    [Add A₁] [Add B₁] [Add A₂] [Add B₂] [Mul A₁] [Mul B₁] [Mul A₂] [Mul B₂]
    [SMul R A₁] [SMul R B₁] [SMul R A₂] [SMul R B₂]
    [TopologicalSpace A₁] [TopologicalSpace B₁] [TopologicalSpace A₂] [TopologicalSpace B₂]
    (e₁ : A₁ ≃ₙA[R] B₁) (e₂ : A₂ ≃ₙA[R] B₂) (x : A₁ × A₂) :
    e₁.prodCongr e₂ x = (e₁ x.1, e₂ x.2) := rfl

@[simp, grind =]
theorem prodCongr_symm_apply {R A₁ B₁ A₂ B₂ : Type*}
    [Add A₁] [Add B₁] [Add A₂] [Add B₂] [Mul A₁] [Mul B₁] [Mul A₂] [Mul B₂]
    [SMul R A₁] [SMul R B₁] [SMul R A₂] [SMul R B₂]
    [TopologicalSpace A₁] [TopologicalSpace B₁] [TopologicalSpace A₂] [TopologicalSpace B₂]
    (e₁ : A₁ ≃ₙA[R] B₁) (e₂ : A₂ ≃ₙA[R] B₂) (y : B₁ × B₂) :
    (e₁.prodCongr e₂).symm y = (e₁.symm y.1, e₂.symm y.2) := rfl

/-- Restrict a topological non-unital `R`-algebra isomorphism `e : A ≃ₙA[R] B` to a non-unital
subalgebra `S : NonUnitalSubalgebra R A` onto its image `S.map e` in `B`. -/
@[expose]
def subalgebraMap {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [Module R B]
    (e : A ≃ₙA[R] B) (S : NonUnitalSubalgebra R A) :
    S ≃ₙA[R] S.map e.toNonUnitalAlgEquiv.toNonUnitalAlgHom where
  toFun x := ⟨e x, x, x.property, rfl⟩
  invFun y := ⟨e.symm y, by
    rcases y.property with ⟨x, hx, hxy⟩
    have hval : e.symm (y : B) = x := by
      rw [← hxy]
      exact e.symm_apply_apply x
    exact hval ▸ hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul e (x : A) (y : A))
  map_add' x y := Subtype.ext (map_add e (x : A) (y : A))
  map_smul' r x := Subtype.ext (map_smul e r (x : A))
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.continuous_symm.comp continuous_subtypeVal).subtype_mk _

@[simp, grind =]
theorem coe_subalgebraMap_apply {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [Module R B]
    (e : A ≃ₙA[R] B) (S : NonUnitalSubalgebra R A) (x : S) :
    (e.subalgebraMap S x : B) = e x := rfl

/-- The image of a non-unital subalgebra `S` under `e : A ≃ₙA[R] B` is closed in `B` if and only if
`S` is closed in `A`. -/
theorem isClosed_subalgebraMap_iff {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module R A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [Module R B]
    (e : A ≃ₙA[R] B) (S : NonUnitalSubalgebra R A) :
    IsClosed ((S.map e.toNonUnitalAlgEquiv.toNonUnitalAlgHom : NonUnitalSubalgebra R B) : Set B) ↔
      IsClosed (S : Set A) := by
  have hset :
      ((S.map e.toNonUnitalAlgEquiv.toNonUnitalAlgHom : NonUnitalSubalgebra R B) : Set B) =
        e '' (S : Set A) := rfl
  rw [hset, e.isClosed_image]

end Constructors

end ContinuousNonUnitalAlgEquiv

/-- Forget unit preservation on a `ContinuousAlgEquiv` to obtain a `ContinuousNonUnitalAlgEquiv`. -/
@[expose]
def ContinuousAlgEquiv.toContinuousNonUnitalAlgEquiv {R A B : Type*} [CommSemiring R]
    [Semiring A] [TopologicalSpace A] [Algebra R A]
    [Semiring B] [TopologicalSpace B] [Algebra R B] (e : A ≃A[R] B) : A ≃ₙA[R] B where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_mul' := map_mul e
  map_add' := map_add e
  map_smul' := map_smul e
  continuous_toFun := e.continuous
  continuous_invFun := e.symm.continuous

@[simp]
theorem ContinuousAlgEquiv.coe_toContinuousNonUnitalAlgEquiv {R A B : Type*} [CommSemiring R]
    [Semiring A] [TopologicalSpace A] [Algebra R A]
    [Semiring B] [TopologicalSpace B] [Algebra R B] (e : A ≃A[R] B) :
    ⇑e.toContinuousNonUnitalAlgEquiv = e := rfl

@[simp, grind =]
theorem ContinuousAlgEquiv.toContinuousNonUnitalAlgEquiv_apply {R A B : Type*} [CommSemiring R]
    [Semiring A] [TopologicalSpace A] [Algebra R A]
    [Semiring B] [TopologicalSpace B] [Algebra R B] (e : A ≃A[R] B) (a : A) :
    e.toContinuousNonUnitalAlgEquiv a = e a := rfl

@[simp, grind =]
theorem ContinuousAlgEquiv.toContinuousNonUnitalAlgEquiv_symm_apply {R A B : Type*} [CommSemiring R]
    [Semiring A] [TopologicalSpace A] [Algebra R A]
    [Semiring B] [TopologicalSpace B] [Algebra R B] (e : A ≃A[R] B) (b : B) :
    e.toContinuousNonUnitalAlgEquiv.symm b = e.symm b := rfl

/-! ### Functoriality of the external $\ell^1$-unitization -/

namespace WithLp

section UnitizationFunctor

variable {𝕜 A B : Type*} [NormedField 𝕜]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

/-- Lift a continuous non-unital `𝕜`-algebra homomorphism `f : A →ₙA[𝕜] B` to a continuous unital
`𝕜`-algebra homomorphism between the external $\ell^1$-unitizations. -/
@[expose]
noncomputable def unitizationContinuousAlgHom (f : A →ₙA[𝕜] B) :
    WithLp 1 (Unitization 𝕜 A) →A[𝕜] WithLp 1 (Unitization 𝕜 B) where
  toFun u := toLp 1 (Unitization.inl (ofLp u).fst + (f (ofLp u).snd : Unitization 𝕜 B))
  map_one' := by
    apply (unitizationAlgEquiv 𝕜).injective
    simp
  map_mul' u v := by
    apply (unitizationAlgEquiv 𝕜).injective
    ext <;> simp [map_add, map_smul, map_mul]
  map_zero' := by
    apply (unitizationAlgEquiv 𝕜).injective
    simp
  map_add' u v := by
    apply (unitizationAlgEquiv 𝕜).injective
    ext <;> simp [map_add]
  commutes' r := by
    apply (unitizationAlgEquiv 𝕜).injective
    ext <;> simp [Unitization.algebraMap_eq_inl]
  cont := by
    have h_eq : (fun u : WithLp 1 (Unitization 𝕜 A) ↦
        toLp 1 (Unitization.inl (ofLp u).fst + (f (ofLp u).snd : Unitization 𝕜 B))) =
        fun u ↦ unitizationFstA 𝕜 A u • (1 : WithLp 1 (Unitization 𝕜 B)) +
          unitizationInrL 𝕜 B (f (unitizationSndL 𝕜 A u)) := by
      ext1 u
      apply (unitizationAlgEquiv 𝕜).injective
      ext <;> simp [← Algebra.algebraMap_eq_smul_one, Unitization.algebraMap_eq_inl]
    rw [h_eq]
    exact ((unitizationFstA 𝕜 A).continuous.smul continuous_const).add
      ((unitizationInrL 𝕜 B).continuous.comp (f.continuous.comp (unitizationSndL 𝕜 A).continuous))

@[simp, grind =]
theorem unitizationContinuousAlgHom_apply (f : A →ₙA[𝕜] B) (u : WithLp 1 (Unitization 𝕜 A)) :
    unitizationContinuousAlgHom f u =
      toLp 1 (Unitization.inl (ofLp u).fst + (f (ofLp u).snd : Unitization 𝕜 B)) := rfl

/-- First coordinate of `unitizationContinuousAlgHom f u`. -/
@[grind =]
theorem fst_ofLp_unitizationContinuousAlgHom (f : A →ₙA[𝕜] B) (u : WithLp 1 (Unitization 𝕜 A)) :
    (ofLp (unitizationContinuousAlgHom f u)).fst = (ofLp u).fst := by
  simp

/-- Second coordinate of `unitizationContinuousAlgHom f u`. -/
@[grind =]
theorem snd_ofLp_unitizationContinuousAlgHom (f : A →ₙA[𝕜] B) (u : WithLp 1 (Unitization 𝕜 A)) :
    (ofLp (unitizationContinuousAlgHom f u)).snd = f (ofLp u).snd := by
  simp

/-- Functoriality of the external $\ell^1$-unitization under topological non-unital `𝕜`-algebra
isomorphisms: `e : A ≃ₙA[𝕜] B` lifts to
`WithLp 1 (Unitization 𝕜 A) ≃A[𝕜] WithLp 1 (Unitization 𝕜 B)`. -/
@[expose]
noncomputable def unitizationContinuousAlgEquivCongr (e : A ≃ₙA[𝕜] B) :
    WithLp 1 (Unitization 𝕜 A) ≃A[𝕜] WithLp 1 (Unitization 𝕜 B) :=
  let fwd := unitizationContinuousAlgHom e.toContinuousNonUnitalAlgHom
  let inv := unitizationContinuousAlgHom e.symm.toContinuousNonUnitalAlgHom
  { toFun := fwd
    invFun := inv
    left_inv u := by
      apply (unitizationAlgEquiv 𝕜).injective
      ext <;> simp [fwd, inv, Unitization.inl_fst_add_inr_snd_eq]
    right_inv v := by
      apply (unitizationAlgEquiv 𝕜).injective
      ext <;> simp [fwd, inv, Unitization.inl_fst_add_inr_snd_eq]
    map_mul' := map_mul fwd
    map_add' := map_add fwd
    map_smul' := map_smul fwd
    continuous_toFun := fwd.continuous
    continuous_invFun := inv.continuous }

@[simp, grind =]
theorem unitizationContinuousAlgEquivCongr_apply (e : A ≃ₙA[𝕜] B)
    (u : WithLp 1 (Unitization 𝕜 A)) :
    unitizationContinuousAlgEquivCongr e u =
      toLp 1 (Unitization.inl (ofLp u).fst + (e (ofLp u).snd : Unitization 𝕜 B)) := rfl

@[simp, grind =]
theorem unitizationContinuousAlgEquivCongr_symm_apply (e : A ≃ₙA[𝕜] B)
    (v : WithLp 1 (Unitization 𝕜 B)) :
    (unitizationContinuousAlgEquivCongr e).symm v =
      toLp 1 (Unitization.inl (ofLp v).fst + (e.symm (ofLp v).snd : Unitization 𝕜 A)) := rfl

end UnitizationFunctor

end WithLp
