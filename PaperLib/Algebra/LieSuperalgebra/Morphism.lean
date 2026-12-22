module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Morphisms, Subalgebras, Modules, and Classical Matrix Lie Superalgebras

Extends `PaperLib.Algebra.LieSuperalgebra.Basic` with bundled morphisms and isomorphisms of
Lie superalgebras, graded Lie subsuperalgebras and generated subalgebras, graded modules and
irreducibility, even-part Lie algebras, and the classical matrix Lie superalgebras
$\mathfrak{gl}(m|n)$, $\mathfrak{sl}(m|n)$, and $\mathfrak{osp}(V, F)$ over commutative rings.

## Main declarations

- `LieSuperalgebra.Hom` (`ℒ →ₗₛ[R] ℒ'`), `LieSuperalgebra.Equiv` (`ℒ ≃ₗₛ[R] ℒ'`): parity- and
  bracket-preserving `R`-linear maps and isomorphisms, graded kernels/ranges, `Equiv.ofBijective`.
- `LieSuperalgebra.Subalgebra`, `LieSuperalgebra.lieSpan`: graded Lie subsuperalgebras, lattice
  structure, `Subalgebra.toLieSuperalgebra`, and generated subalgebras.
- `LieSuperalgebra.Module`, `LieSuperalgebra.LieSupermodule`, `LieSuperalgebra.IsIrreducible`,
  `LieSuperalgebra.evenLieRing`, `LieSuperalgebra.evenLieAlgebra`: graded representations,
  irreducibility, and the even Lie algebra on `ℒ 0`.
- `Superalgebra.blockMatrixGrading`, `Superalgebra.IsEvenSupersymmetricBilin`,
  `Superalgebra.orthosymplecticBilin`, `LieSuperalgebra.glMatrixEquivEnd`,
  `LieSuperalgebra.conjByEvenGL`, `LieSuperalgebra.matrixSupertrace`,
  `LieSuperalgebra.slMatrixSubalgebra`, `LieSuperalgebra.evenLieEquivProd`,
  `LieSuperalgebra.ospSubalgebra`: canonical block-matrix realizations of $\mathfrak{gl}(m|n)$,
  $\mathfrak{sl}(m|n)$, and $\mathfrak{osp}(V, F)$, plus concrete witnesses over `ℚ`.

## Source correspondence

- Standard textbook references: V. G. Kac, *Lie superalgebras*, Adv. Math. 26 (1977), 8–96;
  S.-J. Cheng and W. Wang, *Dualities and Representations of Lie Superalgebras*, AMS (2012).

## References

* Junseo Ko, *Odd nilpotent element and $\mathfrak{osp}(1|2)$-subalgebra in
  $\mathfrak{gl}(m|n)$*, arXiv:2510.21477 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LieSuperalgebra

open Superalgebra

/-! ### Lie superalgebra homomorphisms and isomorphisms -/
section HomDef
/-- A homomorphism of `R`-Lie superalgebras `f : (L, ℒ) →ₗₛ[R] (L', ℒ')` is an `R`-linear
map preserving both the `ZMod 2`-grading and the superbracket. -/
structure Hom (R : Type*) {L L' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup L'] [Module R L'] (ℒ : ZMod 2 → Submodule R L)
    (ℒ' : ZMod 2 → Submodule R L') [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℒ']
    [LieSuperalgebra R ℒ] [LieSuperalgebra R ℒ'] extends L →ₗ[R] L' where
  /-- A homomorphism of Lie superalgebras maps `ℒ i` into `ℒ' i`. -/
  map_mem' : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → toFun x ∈ ℒ' i
  /-- A homomorphism of Lie superalgebras preserves the superbracket. -/
  map_bracket' : ∀ x y : L, toFun (bracket ℒ x y) = bracket ℒ' (toFun x) (toFun y)
/-- Scoped notation for Lie superalgebra homomorphisms. -/
scoped notation:25 ℒ " →ₗₛ[" R:25 "] " ℒ':0 => Hom R ℒ ℒ'
end HomDef
namespace Hom
section HomCtor
/-- The identity Lie superalgebra homomorphism. -/
def id (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    ℒ →ₗₛ[R] ℒ where
  __ := LinearMap.id
  map_mem' _ _ hx := hx
  map_bracket' _ _ := rfl
/-- Zero homomorphism of Lie superalgebras. -/
def zero (R : Type*) {L L' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup L'] [Module R L'] (ℒ : ZMod 2 → Submodule R L)
    (ℒ' : ZMod 2 → Submodule R L') [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℒ']
    [LieSuperalgebra R ℒ] [LieSuperalgebra R ℒ'] : ℒ →ₗₛ[R] ℒ' where
  __ := (0 : L →ₗ[R] L')
  map_mem' _ _ _ := Submodule.zero_mem _
  map_bracket' _ _ := by simp
end HomCtor
section Basic
variable {R L L' L'' : Type*} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
variable [AddCommGroup L''] [Module R L'']
variable {ℒ : ZMod 2 → Submodule R L} {ℒ' : ZMod 2 → Submodule R L'}
variable {ℒ'' : ZMod 2 → Submodule R L''}
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℒ'] [DirectSum.Decomposition ℒ'']
variable [LieSuperalgebra R ℒ] [LieSuperalgebra R ℒ'] [LieSuperalgebra R ℒ'']
instance : FunLike (ℒ →ₗₛ[R] ℒ') L L' where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨f, _, _⟩; rcases g with ⟨g, _, _⟩; congr; exact DFunLike.coe_injective h
instance : LinearMapClass (ℒ →ₗₛ[R] ℒ') R L L' where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'
@[ext] theorem ext {f g : ℒ →ₗₛ[R] ℒ'} (h : ∀ x : L, f x = g x) : f = g := DFunLike.ext f g h
/-- Forgetful map from `ℒ →ₗₛ[R] ℒ'` to `L →ₗ[R] L'`. -/
def toLinearMap' (f : ℒ →ₗₛ[R] ℒ') : L →ₗ[R] L' := f.toLinearMap
@[simp, grind =] theorem coe_toLinearMap' (f : ℒ →ₗₛ[R] ℒ') (x : L) : f.toLinearMap' x = f x := rfl
/-- A Lie superalgebra homomorphism maps homogeneous elements of parity `i` into `ℒ' i`. -/
theorem map_mem (f : ℒ →ₗₛ[R] ℒ') {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) : f x ∈ ℒ' i := f.map_mem' hx
/-- A Lie superalgebra homomorphism preserves the superbracket. -/
@[simp, grind =] theorem map_bracket (f : ℒ →ₗₛ[R] ℒ') (x y : L) :
    f (bracket ℒ x y) = bracket ℒ' (f x) (f y) := f.map_bracket' x y
/-- A Lie superalgebra homomorphism commutes with the homogeneous projections `proj`. -/
@[simp, grind =] theorem map_proj (f : ℒ →ₗₛ[R] ℒ') (i : ZMod 2) (x : L) :
    f (proj ℒ i x) = proj ℒ' i (f x) := by
  have hx : f (proj ℒ 0 x) + f (proj ℒ 1 x) = f x := by rw [← map_add, proj_zero_add_proj_one]
  have h0 : f (proj ℒ 0 x) ∈ ℒ' 0 := f.map_mem (proj_mem ℒ 0 x)
  have h1 : f (proj ℒ 1 x) ∈ ℒ' 1 := f.map_mem (proj_mem ℒ 1 x)
  conv_rhs => rw [← hx, map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same ℒ' h0, proj_of_mem_ne ℒ' h1 (by decide), add_zero]
  · rw [proj_of_mem_ne ℒ' h0 (by decide), proj_of_mem_same ℒ' h1, zero_add]
@[simp, grind =] theorem id_apply (x : L) : (id R ℒ) x = x := rfl
/-- Composition of Lie superalgebra homomorphisms. -/
def comp (g : ℒ' →ₗₛ[R] ℒ'') (f : ℒ →ₗₛ[R] ℒ') : ℒ →ₗₛ[R] ℒ'' where
  __ := g.toLinearMap.comp f.toLinearMap
  map_mem' _ _ hx := g.map_mem (f.map_mem hx)
  map_bracket' x y := by
    change g (f (bracket ℒ x y)) = bracket ℒ'' (g (f x)) (g (f y))
    rw [f.map_bracket, g.map_bracket]
@[simp, grind =] theorem comp_apply (g : ℒ' →ₗₛ[R] ℒ'') (f : ℒ →ₗₛ[R] ℒ') (x : L) :
    (g.comp f) x = g (f x) := rfl
@[simp] theorem comp_id (f : ℒ →ₗₛ[R] ℒ') : f.comp (id R ℒ) = f := ext fun _ ↦ rfl
@[simp] theorem id_comp (f : ℒ →ₗₛ[R] ℒ') : (id R ℒ').comp f = f := ext fun _ ↦ rfl
/-- Composition of Lie superalgebra homomorphisms is associative. -/
theorem comp_assoc {L''' : Type*} [AddCommGroup L'''] [Module R L''']
    {ℒ''' : ZMod 2 → Submodule R L'''} [DirectSum.Decomposition ℒ'''] [LieSuperalgebra R ℒ''']
    (h : ℒ'' →ₗₛ[R] ℒ''') (g : ℒ' →ₗₛ[R] ℒ'') (f : ℒ →ₗₛ[R] ℒ') :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl
instance : Zero (ℒ →ₗₛ[R] ℒ') := ⟨zero R ℒ ℒ'⟩
@[simp, grind =] theorem zero_apply (x : L) : (0 : ℒ →ₗₛ[R] ℒ') x = 0 := rfl
/-- The kernel `Submodule` of a Lie superalgebra homomorphism. -/
def kerSubmodule (f : ℒ →ₗₛ[R] ℒ') : _root_.Submodule R L := LinearMap.ker f.toLinearMap
@[simp, grind =] theorem mem_kerSubmodule_iff (f : ℒ →ₗₛ[R] ℒ') {x : L} :
    x ∈ f.kerSubmodule ↔ f x = 0 := LinearMap.mem_ker
/-- The kernel of a Lie superalgebra homomorphism is a graded submodule. -/
theorem isGradedSubmodule_kerSubmodule (f : ℒ →ₗₛ[R] ℒ') : IsGradedSubmodule ℒ f.kerSubmodule :=
  fun i _ hx ↦ by rw [mem_kerSubmodule_iff, f.map_proj, (mem_kerSubmodule_iff f).mp hx, map_zero]
/-- The kernel of a Lie superalgebra homomorphism is closed under the superbracket. -/
theorem bracket_mem_kerSubmodule (f : ℒ →ₗₛ[R] ℒ') {x y : L} (hx : x ∈ f.kerSubmodule) :
    bracket ℒ x y ∈ f.kerSubmodule := by
  rw [mem_kerSubmodule_iff, f.map_bracket, (mem_kerSubmodule_iff f).mp hx, map_zero,
    LinearMap.zero_apply]
/-- The range `Submodule` of a Lie superalgebra homomorphism. -/
def rangeSubmodule (f : ℒ →ₗₛ[R] ℒ') : _root_.Submodule R L' := LinearMap.range f.toLinearMap
@[simp, grind =] theorem mem_rangeSubmodule_iff (f : ℒ →ₗₛ[R] ℒ') {y : L'} :
    y ∈ f.rangeSubmodule ↔ ∃ x : L, f x = y := LinearMap.mem_range
/-- The range of a Lie superalgebra homomorphism is a graded submodule. -/
theorem isGradedSubmodule_rangeSubmodule (f : ℒ →ₗₛ[R] ℒ') :
    IsGradedSubmodule ℒ' f.rangeSubmodule := by
  intro i y hy; obtain ⟨x, rfl⟩ := (mem_rangeSubmodule_iff f).mp hy
  exact (mem_rangeSubmodule_iff f).mpr ⟨proj ℒ i x, f.map_proj i x⟩
end Basic
end Hom
section EquivDef
/-- An isomorphism of `R`-Lie superalgebras `e : (L, ℒ) ≃ₗₛ[R] (L', ℒ')` is an `R`-linear
equivalence preserving both the `ZMod 2`-grading and the superbracket. -/
structure Equiv (R : Type*) {L L' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup L'] [Module R L'] (ℒ : ZMod 2 → Submodule R L)
    (ℒ' : ZMod 2 → Submodule R L') [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℒ']
    [LieSuperalgebra R ℒ] [LieSuperalgebra R ℒ'] extends L ≃ₗ[R] L' where
  /-- An isomorphism of Lie superalgebras maps `ℒ i` into `ℒ' i`. -/
  map_mem' : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → toFun x ∈ ℒ' i
  /-- An isomorphism of Lie superalgebras preserves the superbracket. -/
  map_bracket' : ∀ x y : L, toFun (bracket ℒ x y) = bracket ℒ' (toFun x) (toFun y)
/-- Scoped notation for Lie superalgebra isomorphisms. -/
scoped notation:25 ℒ " ≃ₗₛ[" R:25 "] " ℒ':0 => Equiv R ℒ ℒ'
end EquivDef
namespace Equiv
/-- Identity equivalence of a Lie superalgebra. -/
def refl (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    ℒ ≃ₗₛ[R] ℒ where
  __ := LinearEquiv.refl R L
  map_mem' _ _ hx := hx
  map_bracket' _ _ := rfl
section Basic
variable {R L L' L'' : Type*} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
variable [AddCommGroup L''] [Module R L'']
variable {ℒ : ZMod 2 → Submodule R L} {ℒ' : ZMod 2 → Submodule R L'}
variable {ℒ'' : ZMod 2 → Submodule R L''}
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℒ'] [DirectSum.Decomposition ℒ'']
variable [LieSuperalgebra R ℒ] [LieSuperalgebra R ℒ'] [LieSuperalgebra R ℒ'']
instance : EquivLike (ℒ ≃ₗₛ[R] ℒ') L L' where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e f h₁ _ := by
    rcases e with ⟨e, _, _⟩; rcases f with ⟨f, _, _⟩; congr; exact DFunLike.coe_injective h₁
instance : LinearEquivClass (ℒ ≃ₗₛ[R] ℒ') R L L' where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'
@[ext] theorem ext {e₁ e₂ : ℒ ≃ₗₛ[R] ℒ'} (h : ∀ x : L, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Underlying homomorphism `ℒ →ₗₛ[R] ℒ'` of a Lie superalgebra equivalence. -/
def toHom (e : ℒ ≃ₗₛ[R] ℒ') : ℒ →ₗₛ[R] ℒ' where
  __ := e.toLinearEquiv.toLinearMap; map_mem' := e.map_mem'; map_bracket' := e.map_bracket'
@[simp, grind =] theorem coe_toHom (e : ℒ ≃ₗₛ[R] ℒ') (x : L) : e.toHom x = e x := rfl
/-- Every Lie superalgebra isomorphism preserves homogeneous grading pieces. -/
theorem map_mem (e : ℒ ≃ₗₛ[R] ℒ') {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) : e x ∈ ℒ' i := e.map_mem' hx
/-- Every Lie superalgebra isomorphism preserves the superbracket. -/
@[simp, grind =] theorem map_bracket (e : ℒ ≃ₗₛ[R] ℒ') (x y : L) :
    e (bracket ℒ x y) = bracket ℒ' (e x) (e y) := e.map_bracket' x y
/-- Every Lie superalgebra isomorphism commutes with homogeneous projections `proj`. -/
@[simp, grind =] theorem map_proj (e : ℒ ≃ₗₛ[R] ℒ') (i : ZMod 2) (x : L) :
    e (proj ℒ i x) = proj ℒ' i (e x) := e.toHom.map_proj i x
@[simp, grind =] theorem refl_apply (x : L) : (refl R ℒ) x = x := rfl
/-- Inverse of a Lie superalgebra equivalence. -/
def symm (e : ℒ ≃ₗₛ[R] ℒ') : ℒ' ≃ₗₛ[R] ℒ where
  __ := e.toLinearEquiv.symm
  map_mem' i y hy := by
    change e.toLinearEquiv.symm y ∈ ℒ i
    have hre : ∀ z : L', e (e.toLinearEquiv.symm z) = z := e.right_inv
    have hsymm : proj ℒ i (e.toLinearEquiv.symm y) = e.toLinearEquiv.symm y := by
      apply e.toLinearEquiv.injective
      change e (proj ℒ i (e.toLinearEquiv.symm y)) = e (e.toLinearEquiv.symm y)
      rw [e.map_proj i, hre y, proj_of_mem_same ℒ' hy]
    rw [← hsymm]; exact proj_mem ℒ i _
  map_bracket' y₁ y₂ := by
    apply e.toLinearEquiv.injective
    have hre : ∀ z : L', e (e.toLinearEquiv.symm z) = z := e.right_inv
    change e (e.toLinearEquiv.symm (bracket ℒ' y₁ y₂)) =
      e (bracket ℒ (e.toLinearEquiv.symm y₁) (e.toLinearEquiv.symm y₂))
    rw [hre, e.map_bracket, hre, hre]
@[simp, grind =] theorem symm_apply_apply (e : ℒ ≃ₗₛ[R] ℒ') (x : L) :
    e.symm (e x) = x := e.left_inv x
@[simp, grind =] theorem apply_symm_apply (e : ℒ ≃ₗₛ[R] ℒ') (y : L') :
    e (e.symm y) = y := e.right_inv y
@[simp, grind =] theorem symm_symm (e : ℒ ≃ₗₛ[R] ℒ') : e.symm.symm = e := ext fun _ ↦ rfl
/-- Transitivity (composition) of Lie superalgebra equivalences. -/
def trans (e₁ : ℒ ≃ₗₛ[R] ℒ') (e₂ : ℒ' ≃ₗₛ[R] ℒ'') : ℒ ≃ₗₛ[R] ℒ'' where
  __ := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mem' _ _ hx := e₂.map_mem (e₁.map_mem hx)
  map_bracket' x y := by
    change e₂ (e₁ (bracket ℒ x y)) = bracket ℒ'' (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_bracket, e₂.map_bracket]
@[simp, grind =] theorem trans_apply (e₁ : ℒ ≃ₗₛ[R] ℒ') (e₂ : ℒ' ≃ₗₛ[R] ℒ'') (x : L) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl
/-- Promote a bijective Lie superalgebra homomorphism to an equivalence. -/
noncomputable def ofBijective (f : ℒ →ₗₛ[R] ℒ') (hf : Function.Bijective f) : ℒ ≃ₗₛ[R] ℒ' where
  __ := LinearEquiv.ofBijective f.toLinearMap hf
  map_mem' := f.map_mem'
  map_bracket' := f.map_bracket'
@[simp, grind =] theorem ofBijective_apply (f : ℒ →ₗₛ[R] ℒ') (hf : Function.Bijective f)
    (x : L) : (ofBijective f hf) x = f x := rfl
end Basic
end Equiv

/-! ### Graded Lie subsuperalgebras and generated subalgebras -/
section Subalgebra
/-- A Lie subsuperalgebra of `(L, ℒ)` is a graded `R`-submodule closed under the superbracket. -/
structure Subalgebra (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] where
  /-- Underlying `R`-submodule. -/
  toSubmodule : _root_.Submodule R L
  /-- The underlying submodule is graded with respect to `ℒ`. -/
  isGraded' : IsGradedSubmodule ℒ toSubmodule
  /-- Closure under the superbracket. -/
  bracket_mem' : ∀ ⦃x y : L⦄, x ∈ toSubmodule → y ∈ toSubmodule → bracket ℒ x y ∈ toSubmodule
namespace Subalgebra
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
instance : SetLike (Subalgebra R ℒ) L where
  coe S := (S.toSubmodule : Set L)
  coe_injective S T h := by cases S; cases T; congr; exact SetLike.coe_injective h
instance : PartialOrder (Subalgebra R ℒ) :=
  PartialOrder.lift (fun S : Subalgebra R ℒ ↦ (S : Set L)) SetLike.coe_injective
@[ext] theorem ext {S T : Subalgebra R ℒ} (h : ∀ x : L, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h
@[simp, grind =] theorem mem_toSubmodule {S : Subalgebra R ℒ} {x : L} :
    x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl
/-- A subalgebra is a graded submodule. -/
theorem isGraded (S : Subalgebra R ℒ) : IsGradedSubmodule ℒ S.toSubmodule := S.isGraded'
/-- Elements of a subalgebra are closed under homogeneous projections. -/
theorem proj_mem (S : Subalgebra R ℒ) (i : ZMod 2) {x : L} (hx : x ∈ S) : proj ℒ i x ∈ S :=
  S.isGraded' i x hx
/-- Elements of a subalgebra are closed under the superbracket. -/
theorem bracket_mem (S : Subalgebra R ℒ) {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    bracket ℒ x y ∈ S := S.bracket_mem' hx hy
/-- The zero element belongs to every Lie subsuperalgebra. -/
theorem zero_mem (S : Subalgebra R ℒ) : (0 : L) ∈ S := S.toSubmodule.zero_mem
/-- A Lie subsuperalgebra is closed under addition. -/
theorem add_mem (S : Subalgebra R ℒ) {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x + y ∈ S :=
  S.toSubmodule.add_mem hx hy
/-- A Lie subsuperalgebra is closed under scalar multiplication. -/
theorem smul_mem (S : Subalgebra R ℒ) (r : R) {x : L} (hx : x ∈ S) : r • x ∈ S :=
  S.toSubmodule.smul_mem r hx
/-- The internal `ZMod 2`-decomposition on a subalgebra `S` via `subGrading`. -/
@[instance_reducible]
def instDecomposition (S : Subalgebra R ℒ) : DirectSum.Decomposition (subGrading ℒ S.toSubmodule) :=
  decompositionSubGrading ℒ S.isGraded'
/-- The `LieSuperalgebra` structure on a subalgebra `S`. -/
@[instance_reducible]
def toLieSuperalgebra (S : Subalgebra R ℒ) :
    let _ := S.instDecomposition; LieSuperalgebra R (subGrading ℒ S.toSubmodule) :=
  LieSuperalgebra.subalgebra ℒ S.isGraded' fun _ hx _ hy ↦ S.bracket_mem' hx hy
/-- Canonical inclusion homomorphism from a subalgebra `S` into `ℒ`. -/
def incl (S : Subalgebra R ℒ) :
    let _ := S.instDecomposition; let _ := S.toLieSuperalgebra
    subGrading ℒ S.toSubmodule →ₗₛ[R] ℒ :=
  let _ := S.instDecomposition; let _ := S.toLieSuperalgebra
  { __ := S.toSubmodule.subtype, map_mem' := fun _ _ hx ↦ hx, map_bracket' := fun _ _ ↦ rfl }
@[simp, grind =] theorem coe_incl (S : Subalgebra R ℒ) (x : S.toSubmodule) :
    S.incl x = (x : L) := rfl
/-- The bottom subalgebra `{0}`. -/
instance : Bot (Subalgebra R ℒ) :=
  ⟨⟨⊥, fun i _ hx ↦ by
      rw [(_root_.Submodule.mem_bot R).mp hx, map_zero]; exact Submodule.zero_mem _,
    fun _ _ hx _ ↦ by
      rw [(_root_.Submodule.mem_bot R).mp hx, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _⟩⟩
/-- The top subalgebra `L`. -/
instance : Top (Subalgebra R ℒ) := ⟨⟨⊤, fun _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩⟩
instance : Min (Subalgebra R ℒ) where
  min S T :=
    { toSubmodule := S.toSubmodule ⊓ T.toSubmodule
      isGraded' := fun i _ hx ↦ ⟨S.proj_mem i hx.1, T.proj_mem i hx.2⟩
      bracket_mem' := fun _ _ hx hy ↦ ⟨S.bracket_mem hx.1 hy.1, T.bracket_mem hx.2 hy.2⟩ }
instance : InfSet (Subalgebra R ℒ) where
  sInf 𝒮 :=
    { toSubmodule := sInf (toSubmodule '' 𝒮)
      isGraded' := fun i _ hx ↦ _root_.Submodule.mem_sInf.mpr fun _ ⟨S, hS, hSM⟩ ↦
        hSM ▸ S.proj_mem i ((_root_.Submodule.mem_sInf.mp hx) S.toSubmodule ⟨S, hS, rfl⟩)
      bracket_mem' := fun _ _ hx hy ↦ _root_.Submodule.mem_sInf.mpr fun _ ⟨S, hS, hSM⟩ ↦
        hSM ▸ S.bracket_mem ((_root_.Submodule.mem_sInf.mp hx) S.toSubmodule ⟨S, hS, rfl⟩)
          ((_root_.Submodule.mem_sInf.mp hy) S.toSubmodule ⟨S, hS, rfl⟩) }
@[simp, grind =] theorem mem_bot_iff {x : L} :
    x ∈ (⊥ : Subalgebra R ℒ) ↔ x = 0 := _root_.Submodule.mem_bot R
@[simp] theorem mem_top (x : L) : x ∈ (⊤ : Subalgebra R ℒ) := trivial
@[simp, grind =] theorem mem_inf_iff {S T : Subalgebra R ℒ} {x : L} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl
@[simp, grind =] theorem mem_sInf_iff {𝒮 : Set (Subalgebra R ℒ)} {x : L} :
    x ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, x ∈ S := by
  change x ∈ sInf (toSubmodule '' 𝒮) ↔ _; rw [_root_.Submodule.mem_sInf]
  exact ⟨fun h S hS ↦ h S.toSubmodule ⟨S, hS, rfl⟩, fun h _ ⟨S, hS, hSM⟩ ↦ hSM ▸ h S hS⟩
end Subalgebra
variable (R) in
/-- The Lie subsuperalgebra of `(L, ℒ)` generated by a subset `s : Set L`. -/
def lieSpan {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (s : Set L) : Subalgebra R ℒ := sInf {S : Subalgebra R ℒ | s ⊆ S}
/-- Definitional unfolding of `lieSpan R ℒ s`. -/
theorem lieSpan_def {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] (s : Set L) :
    lieSpan R ℒ s = sInf {S : Subalgebra R ℒ | s ⊆ S} := rfl
section LieSpan
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
@[simp, grind =] theorem mem_lieSpan_iff {s : Set L} {x : L} :
    x ∈ lieSpan R ℒ s ↔ ∀ S : Subalgebra R ℒ, s ⊆ S → x ∈ S := Subalgebra.mem_sInf_iff
/-- Every generator subset `s` is contained in `lieSpan R ℒ s`. -/
theorem subset_lieSpan {s : Set L} :
    s ⊆ lieSpan R ℒ s := fun _ hx ↦ mem_lieSpan_iff.mpr fun _ hS ↦ hS hx
/-- Any Lie subsuperalgebra containing `s` contains `lieSpan R ℒ s`. -/
theorem lieSpan_le {s : Set L} {S : Subalgebra R ℒ} (hs : s ⊆ S) : lieSpan R ℒ s ≤ S :=
  fun _ hx ↦ mem_lieSpan_iff.mp hx S hs
/-- Induction principle on elements of `lieSpan R ℒ s`. -/
@[elab_as_elim]
theorem lieSpan_induction {s : Set L} {p : (x : L) → x ∈ lieSpan R ℒ s → Prop}
    (mem : ∀ x (hx : x ∈ s), p x (subset_lieSpan hx)) (zero : p 0 (lieSpan R ℒ s).zero_mem)
    (add : ∀ x y (hx : x ∈ lieSpan R ℒ s) (hy : y ∈ lieSpan R ℒ s),
      p x hx → p y hy → p (x + y) ((lieSpan R ℒ s).add_mem hx hy))
    (smul : ∀ (r : R) x (hx : x ∈ lieSpan R ℒ s),
      p x hx → p (r • x) ((lieSpan R ℒ s).smul_mem r hx))
    (proj_step : ∀ (i : ZMod 2) x (hx : x ∈ lieSpan R ℒ s),
      p x hx → p (proj ℒ i x) ((lieSpan R ℒ s).proj_mem i hx))
    (bracket_step : ∀ x y (hx : x ∈ lieSpan R ℒ s) (hy : y ∈ lieSpan R ℒ s),
      p x hx → p y hy → p (bracket ℒ x y) ((lieSpan R ℒ s).bracket_mem hx hy))
    {x : L} (hx : x ∈ lieSpan R ℒ s) : p x hx := by
  let S : Subalgebra R ℒ :=
    { toSubmodule :=
        { carrier := {x | ∃ h : x ∈ lieSpan R ℒ s, p x h}
          zero_mem' := ⟨(lieSpan R ℒ s).zero_mem, zero⟩
          add_mem' := fun ⟨hx₁, hp₁⟩ ⟨hx₂, hp₂⟩ ↦
            ⟨(lieSpan R ℒ s).add_mem hx₁ hx₂, add _ _ hx₁ hx₂ hp₁ hp₂⟩
          smul_mem' := fun r _ ⟨hx₁, hp₁⟩ ↦ ⟨(lieSpan R ℒ s).smul_mem r hx₁, smul r _ hx₁ hp₁⟩ }
      isGraded' := fun i _ ⟨hx₁, hp₁⟩ ↦ ⟨(lieSpan R ℒ s).proj_mem i hx₁, proj_step i _ hx₁ hp₁⟩
      bracket_mem' := fun _ _ ⟨hx₁, hp₁⟩ ⟨hy₁, hp₂⟩ ↦
        ⟨(lieSpan R ℒ s).bracket_mem hx₁ hy₁, bracket_step _ _ hx₁ hy₁ hp₁ hp₂⟩ }
  exact ((lieSpan_le (S := S) fun y hy ↦ ⟨subset_lieSpan hy, mem y hy⟩) hx).2
/-- When every generator in `s` is homogeneous and `s` is closed under bracket into `span R s`,
`lieSpan R ℒ s` equals `Submodule.span R s`. -/
theorem lieSpan_eq_span_of_homogeneous {s : Set L} (hhom : ∀ x ∈ s, ∃ i : ZMod 2, x ∈ ℒ i)
    (hbr : ∀ x ∈ s, ∀ y ∈ s, bracket ℒ x y ∈ _root_.Submodule.span R s) :
    (lieSpan R ℒ s).toSubmodule = _root_.Submodule.span R s := by
  apply le_antisymm
  · let S : Subalgebra R ℒ :=
      { toSubmodule := _root_.Submodule.span R s
        isGraded' := fun i x hx ↦ by
          induction hx using _root_.Submodule.span_induction with
          | mem y hy =>
            obtain ⟨j, hj⟩ := hhom y hy
            by_cases hji : j = i
            · rw [proj_of_mem_same ℒ (hji ▸ hj)]; exact _root_.Submodule.subset_span hy
            · rw [proj_of_mem_ne ℒ hj hji]; exact Submodule.zero_mem _
          | zero => simp
          | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
          | smul _ _ _ h₁ => rw [map_smul]; exact _root_.Submodule.smul_mem _ _ h₁
        bracket_mem' := fun x y hx hy ↦ by
          induction hx using _root_.Submodule.span_induction with
          | mem a ha =>
            induction hy using _root_.Submodule.span_induction with
            | mem b hb => exact hbr a ha b hb
            | zero => simp
            | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
            | smul _ _ _ h₁ => rw [map_smul]; exact _root_.Submodule.smul_mem _ _ h₁
          | zero => simp
          | add _ _ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂
          | smul _ _ _ h₁ =>
            rw [map_smul, LinearMap.smul_apply]; exact _root_.Submodule.smul_mem _ _ h₁ }
    exact lieSpan_le (S := S) _root_.Submodule.subset_span
  · exact _root_.Submodule.span_le.mpr subset_lieSpan
end LieSpan
namespace Hom
section RangeSubalgebra
variable {R L L' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup L'] [Module R L']
variable {ℒ : ZMod 2 → Submodule R L} {ℒ' : ZMod 2 → Submodule R L'}
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℒ']
variable [LieSuperalgebra R ℒ] [LieSuperalgebra R ℒ']
/-- The range of a Lie superalgebra homomorphism as a `Subalgebra R ℒ'`. -/
def rangeSubalgebra (f : ℒ →ₗₛ[R] ℒ') : Subalgebra R ℒ' where
  toSubmodule := f.rangeSubmodule
  isGraded' := f.isGradedSubmodule_rangeSubmodule
  bracket_mem' _ _ hx hy := by
    obtain ⟨a, rfl⟩ := (mem_rangeSubmodule_iff f).mp hx
    obtain ⟨b, rfl⟩ := (mem_rangeSubmodule_iff f).mp hy
    exact (mem_rangeSubmodule_iff f).mpr ⟨bracket ℒ a b, f.map_bracket a b⟩
@[simp, grind =] theorem mem_rangeSubalgebra_iff (f : ℒ →ₗₛ[R] ℒ') {y : L'} :
    y ∈ f.rangeSubalgebra ↔ ∃ x : L, f x = y := mem_rangeSubmodule_iff f
/-- An injective homomorphism induces a Lie superalgebra equivalence onto its range subalgebra. -/
noncomputable def equivRange (f : ℒ →ₗₛ[R] ℒ') (hf : Function.Injective f) :
    let _ := f.rangeSubalgebra.instDecomposition; let _ := f.rangeSubalgebra.toLieSuperalgebra
    ℒ ≃ₗₛ[R] subGrading ℒ' f.rangeSubalgebra.toSubmodule :=
  let _ := f.rangeSubalgebra.instDecomposition; let _ := f.rangeSubalgebra.toLieSuperalgebra
  { __ := LinearEquiv.ofInjective f.toLinearMap hf
    map_mem' := fun _ _ hx ↦ f.map_mem hx
    map_bracket' := fun x y ↦ Subtype.ext (f.map_bracket x y) }
@[simp, grind =] theorem coe_equivRange_apply (f : ℒ →ₗₛ[R] ℒ') (hf : Function.Injective f)
    (x : L) : ((f.equivRange hf x : f.rangeSubalgebra.toSubmodule) : L') = f x := rfl
end RangeSubalgebra
end Hom
end Subalgebra

/-! ### Graded Lie superalgebra modules and even Lie algebras -/
/-- The canonical Lie superalgebra structure on `M →ₗ[R] M` of an `R`-superspace `(M, ℳ)`. -/
@[instance_reducible]
instance instLieSuperalgebraHomogeneousSubmodule {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] :
    LieSuperalgebra R (LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ ℳ) :=
  ofGradedAlgebra (LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ ℳ)
section Modules
/-- A graded module over a Lie superalgebra `(L, ℒ)` is an internally `ZMod 2`-graded `R`-module
`(M, ℳ)` equipped with a Lie superalgebra homomorphism `ℒ →ₗₛ[R] End_R(M)`. -/
class Module (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {M : Type*} [AddCommGroup M] [_root_.Module R M] (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] where
  /-- Representation homomorphism into the endomorphism Lie superalgebra of `(M, ℳ)`. -/
  toHom : ℒ →ₗₛ[R] LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ ℳ
section ModuleAPI
variable {R L M : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable [AddCommGroup M] [_root_.Module R M] (ℳ : ZMod 2 → Submodule R M)
variable [DirectSum.Decomposition ℳ] [LieSuperalgebra.Module R ℒ ℳ]
/-- Action of `x : L` on `m : M` in a graded Lie superalgebra module. -/
def act (x : L) (m : M) : M := (Module.toHom (R := R) (ℒ := ℒ) (ℳ := ℳ) x) m
/-- Definitional unfolding of the Lie supermodule action `act`. -/
theorem act_def (x : L) (m : M) :
    act ℒ ℳ x m = (Module.toHom (R := R) (ℒ := ℒ) (ℳ := ℳ) x) m := rfl
@[simp, grind =] theorem act_zero_left (m : M) : act ℒ ℳ (0 : L) m = 0 := by simp [act_def]
@[simp, grind =] theorem act_zero_right (x : L) : act ℒ ℳ x (0 : M) = 0 := by simp [act_def]
/-- Left additivity of the Lie superalgebra module action. -/
theorem act_add_left (x y : L) (m : M) :
    act ℒ ℳ (x + y) m = act ℒ ℳ x m + act ℒ ℳ y m := by simp [act_def]
/-- Right additivity of the Lie superalgebra module action. -/
theorem act_add_right (x : L) (m₁ m₂ : M) : act ℒ ℳ x (m₁ + m₂) = act ℒ ℳ x m₁ + act ℒ ℳ x m₂ := by
  simp [act_def]
/-- Left `R`-linearity of the Lie superalgebra module action. -/
theorem act_smul_left (r : R) (x : L) (m : M) :
    act ℒ ℳ (r • x) m = r • act ℒ ℳ x m := by simp [act_def]
/-- Right `R`-linearity of the Lie superalgebra module action. -/
theorem act_smul_right (x : L) (r : R) (m : M) :
    act ℒ ℳ x (r • m) = r • act ℒ ℳ x m := by simp [act_def]
/-- Action of a homogeneous element `x ∈ ℒ i` on `m ∈ ℳ j` lands in `ℳ (i + j)`. -/
theorem act_mem {i j : ZMod 2} {x : L} {m : M} (hx : x ∈ ℒ i) (hm : m ∈ ℳ j) :
    act ℒ ℳ x m ∈ ℳ (i + j) := by
  have hhom := LinearMap.mem_homogeneousSubmodule.mp
    ((Module.toHom (R := R) (ℒ := ℒ) (ℳ := ℳ)).map_mem hx)
  rw [add_comm]; exact hhom.map_mem hm
/-- Module superbracket identity: `[x, y] · m = x · (y · m) - (-1)^{ij} y · (x · m)`. -/
theorem act_bracket {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (m : M) :
    act ℒ ℳ (bracket ℒ x y) m =
      act ℒ ℳ x (act ℒ ℳ y m) - koszulSign i j • act ℒ ℳ y (act ℒ ℳ x m) := by
  rw [act_def, (Module.toHom (R := R) (ℒ := ℒ) (ℳ := ℳ)).map_bracket]
  have hfx := (Module.toHom (R := R) (ℒ := ℒ) (ℳ := ℳ)).map_mem hx
  have hfy := (Module.toHom (R := R) (ℒ := ℒ) (ℳ := ℳ)).map_mem hy
  rw [ofGradedAlgebra_bracket_apply_of_mem _ hfx hfy, supercommutator_linearMap_apply]; rfl
end ModuleAPI
/-- A graded `ℒ`-invariant submodule of `(M, ℳ)`. -/
structure LieSupermodule (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {M : Type*} [AddCommGroup M] [_root_.Module R M] (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] [LieSuperalgebra.Module R ℒ ℳ] where
  /-- Underlying `R`-submodule of `M`. -/
  toSubmodule : Submodule R M
  /-- Gradedness with respect to `ℳ`. -/
  isGraded' : IsGradedSubmodule ℳ toSubmodule
  /-- Stability under the `L`-action. -/
  act_mem' : ∀ (x : L) ⦃m : M⦄, m ∈ toSubmodule → act ℒ ℳ x m ∈ toSubmodule
section LieSupermoduleAPI
variable {R L M : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable [AddCommGroup M] [_root_.Module R M] {ℳ : ZMod 2 → Submodule R M}
variable [DirectSum.Decomposition ℳ] [LieSuperalgebra.Module R ℒ ℳ]
instance : SetLike (LieSupermodule R ℒ ℳ) M where
  coe N := (N.toSubmodule : Set M)
  coe_injective N₁ N₂ h := by cases N₁; cases N₂; congr; exact SetLike.coe_injective h
@[ext] theorem LieSupermodule.ext {N₁ N₂ : LieSupermodule R ℒ ℳ}
    (h : ∀ m : M, m ∈ N₁ ↔ m ∈ N₂) : N₁ = N₂ := SetLike.ext h
instance : Bot (LieSupermodule R ℒ ℳ) :=
  ⟨⟨⊥, fun i _ hm ↦ by rw [(Submodule.mem_bot R).mp hm, map_zero]; exact Submodule.zero_mem _,
    fun _ _ hm ↦ by rw [(Submodule.mem_bot R).mp hm, act_zero_right]; exact Submodule.zero_mem _⟩⟩
instance : Top (LieSupermodule R ℒ ℳ) := ⟨⟨⊤, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩⟩
@[simp, grind =] theorem mem_lieSupermodule_bot_iff {m : M} :
    m ∈ (⊥ : LieSupermodule R ℒ ℳ) ↔ m = 0 := Submodule.mem_bot R
@[simp] theorem mem_lieSupermodule_top (m : M) : m ∈ (⊤ : LieSupermodule R ℒ ℳ) := trivial
end LieSupermoduleAPI
/-- A graded `ℒ`-module is irreducible if it is nontrivial and has no proper nonzero graded
`ℒ`-submodules. -/
class IsIrreducible (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {M : Type*} [AddCommGroup M] [_root_.Module R M] (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] [LieSuperalgebra.Module R ℒ ℳ] : Prop where
  /-- The underlying module is nontrivial. -/
  nontrivial : Nontrivial M
  /-- Every graded `ℒ`-submodule is either `⊥` or `⊤`. -/
  eq_bot_or_eq_top : ∀ N : LieSupermodule R ℒ ℳ, N = ⊥ ∨ N = ⊤
end Modules
section EvenLieAlgebra
variable {R L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
/-- Given `[x, x] = 0` on `ℒ 0`, `↥(ℒ 0)` carries an ordinary `LieRing` structure under the
restricted superbracket. -/
@[instance_reducible]
def evenLieRingOfSelf (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] (hself : ∀ x ∈ ℒ 0, bracket ℒ x x = 0) : LieRing ↥(ℒ 0) where
  bracket x y := ⟨bracket ℒ (x : L) (y : L), by
    simpa only [zero_add] using bracket_mem_grading (ℒ := ℒ) x.property y.property⟩
  add_lie _ _ _ := Subtype.ext (by simp)
  lie_add _ _ _ := Subtype.ext (by simp)
  lie_self x := Subtype.ext (hself x x.property)
  leibniz_lie x y z := Subtype.ext <| by
    change bracket ℒ (x : L) (bracket ℒ (y : L) (z : L)) =
      bracket ℒ (bracket ℒ (x : L) (y : L)) (z : L) +
        bracket ℒ (y : L) (bracket ℒ (x : L) (z : L))
    simpa only [koszulSign_zero_left, one_smul] using bracket_jacobi (ℒ :=
        ℒ) (z : L) x.property y.property
/-- The ordinary `LieAlgebra R ↥(ℒ 0)` structure induced by `evenLieRingOfSelf`. -/
@[instance_reducible]
def evenLieAlgebraOfSelf (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] (hself : ∀ x ∈ ℒ 0, bracket ℒ x x = 0) :
    let _ := evenLieRingOfSelf ℒ hself; LieAlgebra R ↥(ℒ 0) :=
  let _ := evenLieRingOfSelf ℒ hself
  { lie_smul := fun r x y ↦ Subtype.ext <| by
      change bracket ℒ (x : L) (r • (y : L)) = r • bracket ℒ (x : L) (y : L); simp }
/-- When `2` is invertible in `R`, `↥(ℒ 0)` carries a canonical `LieRing` structure. -/
@[instance_reducible]
def evenLieRing [Invertible (2 : R)] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] : LieRing ↥(ℒ 0) :=
  evenLieRingOfSelf ℒ fun _ hx ↦ bracket_self_eq_zero_of_mem_zero ℒ hx
/-- When `2` is invertible in `R`, `↥(ℒ 0)` carries a canonical `LieAlgebra R` structure. -/
@[instance_reducible]
def evenLieAlgebra [Invertible (2 : R)] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] : let _ := evenLieRing ℒ; LieAlgebra R ↥(ℒ 0) :=
  evenLieAlgebraOfSelf ℒ _
/-- In `ofGradedAlgebra 𝒜` over any `CommRing R`, `[x, x] = 0` for all `x ∈ 𝒜 0`. -/
theorem ofGradedAlgebra_bracket_self_eq_zero_of_mem_zero {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] {x : A} (hx : x ∈ 𝒜 0) :
    (ofGradedAlgebra 𝒜).bracket x x = 0 := by
  rw [ofGradedAlgebra_bracket_apply_of_mem 𝒜 hx hx, supercommutator_zero_left, sub_self]
/-- For `ofGradedAlgebra 𝒜`, `↥(𝒜 0)` carries an ordinary `LieRing` over any `CommRing R`. -/
@[instance_reducible]
def gradedAlgebraEvenLieRing {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] : LieRing ↥(𝒜 0) :=
  @evenLieRingOfSelf R A _ _ _ 𝒜 _ (ofGradedAlgebra 𝒜)
    fun _ hx ↦ ofGradedAlgebra_bracket_self_eq_zero_of_mem_zero 𝒜 hx
/-- For `ofGradedAlgebra 𝒜`, `↥(𝒜 0)` carries an ordinary `LieAlgebra R` over any `CommRing R`. -/
@[instance_reducible]
def gradedAlgebraEvenLieAlgebra {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] :
    let _ := gradedAlgebraEvenLieRing 𝒜; LieAlgebra R ↥(𝒜 0) :=
  @evenLieAlgebraOfSelf R A _ _ _ 𝒜 _ (ofGradedAlgebra 𝒜)
    fun _ hx ↦ ofGradedAlgebra_bracket_self_eq_zero_of_mem_zero 𝒜 hx
end EvenLieAlgebra
end LieSuperalgebra

/-! ### Classical block-matrix Lie superalgebras `gl(m|n)`, `sl(m|n)`, and `osp` -/
namespace Superalgebra
section BlockMatrixGrading
open Matrix
section BlockMatrixDecomp
variable (R m n : Type*) [Semiring R]
/-- The checkerboard `ZMod 2`-grading on `Matrix (m ⊕ n) (m ⊕ n) R` (even block-diagonal, odd
off-diagonal). -/
def blockMatrixGrading (i : ZMod 2) : Submodule R (Matrix (m ⊕ n) (m ⊕ n) R) where
  carrier :=
    if i = 0 then
      {M | (∀ a b, M (Sum.inl a) (Sum.inr b) = 0) ∧ (∀ a b, M (Sum.inr a) (Sum.inl b) = 0)}
    else
      {M | (∀ a b, M (Sum.inl a) (Sum.inl b) = 0) ∧ (∀ a b, M (Sum.inr a) (Sum.inr b) = 0)}
  zero_mem' := by split_ifs <;> exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' {A B} hA hB := by
    split_ifs at hA hB ⊢
    · exact ⟨fun a b ↦ by simp [hA.1 a b, hB.1 a b], fun a b ↦ by simp [hA.2 a b, hB.2 a b]⟩
    · exact ⟨fun a b ↦ by simp [hA.1 a b, hB.1 a b], fun a b ↦ by simp [hA.2 a b, hB.2 a b]⟩
  smul_mem' r A hA := by
    split_ifs at hA ⊢
    · exact ⟨fun a b ↦ by simp [hA.1 a b], fun a b ↦ by simp [hA.2 a b]⟩
    · exact ⟨fun a b ↦ by simp [hA.1 a b], fun a b ↦ by simp [hA.2 a b]⟩
/-- Definitional unfolding of `blockMatrixGrading R m n i`. -/
theorem blockMatrixGrading_def (i : ZMod 2) :
    blockMatrixGrading R m n i =
      { carrier := if i = 0 then
          {M | (∀ a b, M (Sum.inl a) (Sum.inr b) = 0) ∧ (∀ a b, M (Sum.inr a) (Sum.inl b) = 0)}
        else
          {M | (∀ a b, M (Sum.inl a) (Sum.inl b) = 0) ∧ (∀ a b, M (Sum.inr a) (Sum.inr b) = 0)}
        zero_mem' := (blockMatrixGrading R m n i).zero_mem'
        add_mem' := (blockMatrixGrading R m n i).add_mem'
        smul_mem' := (blockMatrixGrading R m n i).smul_mem' } := rfl
variable {R m n}
@[simp, grind =] theorem mem_blockMatrixGrading_zero_iff {M : Matrix (m ⊕ n) (m ⊕ n) R} :
    M ∈ blockMatrixGrading R m n 0 ↔
      (∀ a b, M (Sum.inl a) (Sum.inr b) = 0) ∧ (∀ a b, M (Sum.inr a) (Sum.inl b) = 0) :=
  Iff.rfl
@[simp, grind =] theorem mem_blockMatrixGrading_one_iff {M : Matrix (m ⊕ n) (m ⊕ n) R} :
    M ∈ blockMatrixGrading R m n 1 ↔
      (∀ a b, M (Sum.inl a) (Sum.inl b) = 0) ∧ (∀ a b, M (Sum.inr a) (Sum.inr b) = 0) := by
  simp [blockMatrixGrading]
@[grind =] theorem mem_blockMatrixGrading_fromBlocks_zero_iff
    {A : Matrix m m R} {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R} :
    Matrix.fromBlocks A B C D ∈ blockMatrixGrading R m n 0 ↔ B = 0 ∧ C = 0 := by
  rw [mem_blockMatrixGrading_zero_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨Matrix.ext h₁, Matrix.ext h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun a b ↦ by simp [h₁], fun a b ↦ by simp [h₂]⟩⟩
@[grind =] theorem mem_blockMatrixGrading_fromBlocks_one_iff
    {A : Matrix m m R} {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R} :
    Matrix.fromBlocks A B C D ∈ blockMatrixGrading R m n 1 ↔ A = 0 ∧ D = 0 := by
  rw [mem_blockMatrixGrading_one_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨Matrix.ext h₁, Matrix.ext h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun a b ↦ by simp [h₁], fun a b ↦ by simp [h₂]⟩⟩
variable (R m n) in
/-- Computable internal `ZMod 2`-decomposition of `Matrix (m ⊕ n) (m ⊕ n) R`. -/
instance instDecompositionBlockMatrixGrading : DirectSum.Decomposition (blockMatrixGrading R m n) :=
  let p₀ : Matrix (m ⊕ n) (m ⊕ n) R →ₗ[R] ↥(blockMatrixGrading R m n 0) :=
    ({ toFun := fun M ↦ Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂
       map_add' := fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp [toBlocks₁₁, toBlocks₂₂]
       map_smul' := fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp [toBlocks₁₁, toBlocks₂₂] } :
      Matrix (m ⊕ n) (m ⊕ n) R →ₗ[R] Matrix (m ⊕ n) (m ⊕ n) R).codRestrict _ fun _ ↦ by simp
  let p₁ : Matrix (m ⊕ n) (m ⊕ n) R →ₗ[R] ↥(blockMatrixGrading R m n 1) :=
    ({ toFun := fun M ↦ Matrix.fromBlocks 0 M.toBlocks₁₂ M.toBlocks₂₁ 0
       map_add' := fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp [toBlocks₁₂, toBlocks₂₁]
       map_smul' := fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp [toBlocks₁₂, toBlocks₂₁] } :
      Matrix (m ⊕ n) (m ⊕ n) R →ₗ[R] Matrix (m ⊕ n) (m ⊕ n) R).codRestrict _ fun _ ↦ by simp
  DirectSum.Decomposition.ofLinearMap (blockMatrixGrading R m n)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(blockMatrixGrading R m n i)) 0).comp p₀ +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(blockMatrixGrading R m n i)) 1).comp p₁)
    (LinearMap.ext fun M ↦ by
      simp only [p₀, p₁, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply]
      ext (_ | _) (_ | _) <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy := mem_blockMatrixGrading_zero_iff.mp y.property
        rw [show p₀ (y : Matrix (m ⊕ n) (m ⊕ n) R) = y from Subtype.ext <| by
            ext (_ | _) (_ | _) <;> simp [p₀, toBlocks₁₁, toBlocks₂₂, hy.1, hy.2],
          show p₁ (y : Matrix (m ⊕ n) (m ⊕ n) R) = 0 from Subtype.ext <| by
            ext (_ | _) (_ | _) <;> simp [p₁, toBlocks₁₂, toBlocks₂₁, hy.1, hy.2],
          map_zero, add_zero]
      · have hy := mem_blockMatrixGrading_one_iff.mp y.property
        rw [show p₀ (y : Matrix (m ⊕ n) (m ⊕ n) R) = 0 from Subtype.ext <| by
            ext (_ | _) (_ | _) <;> simp [p₀, toBlocks₁₁, toBlocks₂₂, hy.1, hy.2],
          show p₁ (y : Matrix (m ⊕ n) (m ⊕ n) R) = y from Subtype.ext <| by
            ext (_ | _) (_ | _) <;> simp [p₁, toBlocks₁₂, toBlocks₂₁, hy.1, hy.2],
          map_zero, zero_add])
private lemma fromBlocks_diag_add_offDiag (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ +
      Matrix.fromBlocks 0 M.toBlocks₁₂ M.toBlocks₂₁ 0 = M := by
  ext (_ | _) (_ | _) <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
@[simp, grind =] theorem proj_blockMatrixGrading_zero (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    proj (blockMatrixGrading R m n) 0 M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
  have h0 : Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ ∈ blockMatrixGrading R m n 0 := by simp
  have h1 : Matrix.fromBlocks 0 M.toBlocks₁₂ M.toBlocks₂₁ 0 ∈ blockMatrixGrading R m n 1 := by simp
  conv_lhs => rw [← fromBlocks_diag_add_offDiag M, map_add]
  rw [proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
@[simp, grind =] theorem proj_blockMatrixGrading_one (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    proj (blockMatrixGrading R m n) 1 M = Matrix.fromBlocks 0 M.toBlocks₁₂ M.toBlocks₂₁ 0 := by
  have h0 : Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ ∈ blockMatrixGrading R m n 0 := by simp
  have h1 : Matrix.fromBlocks 0 M.toBlocks₁₂ M.toBlocks₂₁ 0 ∈ blockMatrixGrading R m n 1 := by simp
  conv_lhs => rw [← fromBlocks_diag_add_offDiag M, map_add]
  rw [proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]
end BlockMatrixDecomp
section BlockMatrixAlgebra
variable (R m n : Type*) [CommSemiring R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- `Matrix (m ⊕ n) (m ⊕ n) R` is an associative `ZMod 2`-graded `R`-superalgebra via
`blockMatrixGrading R m n`. -/
instance instGradedAlgebraBlockMatrixGrading : GradedAlgebra (blockMatrixGrading R m n) where
  one_mem := by rw [mem_blockMatrixGrading_zero_iff]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul_mem {i j A B} hA hB := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [zero_add]; rw [mem_blockMatrixGrading_zero_iff] at hA hB ⊢
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩ <;> rw [Matrix.mul_apply, Fintype.sum_sum_type] <;>
        simp [hA.1, hA.2, hB.1, hB.2]
    · rw [zero_add, mem_blockMatrixGrading_one_iff]
      rw [mem_blockMatrixGrading_zero_iff] at hA; rw [mem_blockMatrixGrading_one_iff] at hB
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩ <;> rw [Matrix.mul_apply, Fintype.sum_sum_type] <;>
        simp [hA.1, hA.2, hB.1, hB.2]
    · rw [add_zero, mem_blockMatrixGrading_one_iff]
      rw [mem_blockMatrixGrading_one_iff] at hA; rw [mem_blockMatrixGrading_zero_iff] at hB
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩ <;> rw [Matrix.mul_apply, Fintype.sum_sum_type] <;>
        simp [hA.1, hA.2, hB.1, hB.2]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_blockMatrixGrading_zero_iff]
      rw [mem_blockMatrixGrading_one_iff] at hA hB
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩ <;> rw [Matrix.mul_apply, Fintype.sum_sum_type] <;>
        simp [hA.1, hA.2, hB.1, hB.2]
end BlockMatrixAlgebra
end BlockMatrixGrading
section EvenSupersymmetricBilin
/-- A bilinear form `F : LinearMap.BilinForm R M` on `(M, ℳ)` is even and supersymmetric if it
vanishes on mixed-parity pairs and satisfies `F x y = koszulSign i j • F y x` on homogeneous
inputs. -/
class IsEvenSupersymmetricBilin {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) (F : LinearMap.BilinForm R M) : Prop where
  /-- `F` vanishes on pairs of distinct parity. -/
  even' : ∀ ⦃i j : ZMod 2⦄, i ≠ j → ∀ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → F x y = 0
  /-- `F` is supersymmetric on homogeneous pairs: `F x y = (-1)^(i*j) • F y x`. -/
  supersymm' : ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → F x y = koszulSign i j • F y x
section EvenSupersymmetricAPI
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {ℳ : ZMod 2 → Submodule R M} {F : LinearMap.BilinForm R M}
/-- Characterization of `IsEvenSupersymmetricBilin`. -/
theorem isEvenSupersymmetricBilin_iff :
    IsEvenSupersymmetricBilin ℳ F ↔
      (∀ (i j : ZMod 2), i ≠ j → ∀ x ∈ ℳ i, ∀ y ∈ ℳ j, F x y = 0) ∧
        (∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j → F x y = koszulSign i j • F y x) :=
  ⟨fun h ↦ ⟨fun _ _ hij _ hx _ hy ↦ h.even' hij hx hy, fun _ _ _ _ hx hy ↦ h.supersymm' hx hy⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun _ _ hij _ _ hx hy ↦ h₁ _ _ hij _ hx _ hy,
      fun _ _ _ _ hx hy ↦ h₂ _ _ _ _ hx hy⟩⟩
/-- An even supersymmetric bilinear form vanishes on homogeneous elements of distinct parity. -/
theorem IsEvenSupersymmetricBilin.even [hF : IsEvenSupersymmetricBilin ℳ F]
    {i j : ZMod 2} (hij : i ≠ j) {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) : F x y = 0 :=
  hF.even' hij hx hy
/-- An even supersymmetric bilinear form satisfies `F x y = koszulSign i j • F y x`. -/
theorem IsEvenSupersymmetricBilin.supersymm [hF : IsEvenSupersymmetricBilin ℳ F]
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    F x y = koszulSign i j • F y x := hF.supersymm' hx hy
/-- An even supersymmetric bilinear form is symmetric on the even piece `ℳ 0`. -/
theorem IsEvenSupersymmetricBilin.symm_zero [IsEvenSupersymmetricBilin ℳ F]
    {x y : M} (hx : x ∈ ℳ 0) (hy : y ∈ ℳ 0) : F x y = F y x := by
  simpa only [koszulSign_zero_left, one_smul] using IsEvenSupersymmetricBilin.supersymm hx hy
/-- An even supersymmetric bilinear form is skew-symmetric on the odd piece `ℳ 1`. -/
theorem IsEvenSupersymmetricBilin.skew_one [IsEvenSupersymmetricBilin ℳ F]
    {x y : M} (hx : x ∈ ℳ 1) (hy : y ∈ ℳ 1) : F x y = -F y x := by
  simpa only [koszulSign_one_one, Units.neg_smul, one_smul] using
    IsEvenSupersymmetricBilin.supersymm hx hy
end EvenSupersymmetricAPI
/-- The direct-sum bilinear form `(x, y) ↦ F₀ x.1 y.1 + F₁ x.2 y.2` on `M₀ × M₁`. -/
def orthosymplecticBilin {R M₀ M₁ : Type*} [CommSemiring R] [AddCommMonoid M₀] [Module R M₀]
    [AddCommMonoid M₁] [Module R M₁] (F₀ : LinearMap.BilinForm R M₀)
    (F₁ : LinearMap.BilinForm R M₁) : LinearMap.BilinForm R (M₀ × M₁) :=
  LinearMap.mk₂ R (fun x y ↦ F₀ x.1 y.1 + F₁ x.2 y.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add])
@[simp, grind =] theorem orthosymplecticBilin_apply {R M₀ M₁ : Type*} [CommSemiring R]
    [AddCommMonoid M₀] [Module R M₀] [AddCommMonoid M₁] [Module R M₁]
    (F₀ : LinearMap.BilinForm R M₀) (F₁ : LinearMap.BilinForm R M₁) (x y : M₀ × M₁) :
    orthosymplecticBilin F₀ F₁ x y = F₀ x.1 y.1 + F₁ x.2 y.2 := rfl
/-- On `M₀ × M₁` with `prodGrading`, `orthosymplecticBilin F₀ F₁` is even and supersymmetric
whenever `F₀` is symmetric and `F₁` is skew-symmetric. -/
theorem isEvenSupersymmetricBilin_orthosymplecticBilin {R M₀ M₁ : Type*} [CommRing R]
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    {F₀ : LinearMap.BilinForm R M₀} {F₁ : LinearMap.BilinForm R M₁}
    (h₀ : F₀.IsSymm) (h₁ : ∀ u v : M₁, F₁ u v = -F₁ v u) :
    IsEvenSupersymmetricBilin (prodGrading R M₀ M₁) (orthosymplecticBilin F₀ F₁) := by
  rw [isEvenSupersymmetricBilin_iff]
  refine ⟨fun i j hij x hx y hy ↦ ?_, fun i j x y hx hy ↦ ?_⟩ <;>
    (rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl)
  · exact absurd rfl hij
  · rw [mem_prodGrading_zero_iff] at hx; rw [mem_prodGrading_one_iff] at hy; simp [hx, hy]
  · rw [mem_prodGrading_one_iff] at hx; rw [mem_prodGrading_zero_iff] at hy; simp [hx, hy]
  · exact absurd rfl hij
  · rw [mem_prodGrading_zero_iff] at hx hy; simpa [hx, hy] using h₀.eq x.1 y.1
  · rw [mem_prodGrading_zero_iff] at hx; rw [mem_prodGrading_one_iff] at hy; simp [hx, hy]
  · rw [mem_prodGrading_one_iff] at hx; rw [mem_prodGrading_zero_iff] at hy; simp [hx, hy]
  · rw [mem_prodGrading_one_iff] at hx hy; simpa [hx, hy] using h₁ x.2 y.2
end EvenSupersymmetricBilin
end Superalgebra
namespace LieSuperalgebra
open Superalgebra Matrix
section SumFunProdEquiv
variable (R m n : Type*) [Semiring R]
/-- The coordinate linear equivalence `((m → R) × (n → R)) ≃ₗ[R] (m ⊕ n → R)`. -/
def sumFunProdEquiv : ((m → R) × (n → R)) ≃ₗ[R] (m ⊕ n → R) where
  toFun v := Sum.elim v.1 v.2
  invFun w := (w ∘ Sum.inl, w ∘ Sum.inr)
  map_add' _ _ := by ext (_ | _) <;> rfl
  map_smul' _ _ := by ext (_ | _) <;> rfl
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext (_ | _) <;> rfl
@[simp, grind =] theorem sumFunProdEquiv_apply (v : (m → R) × (n → R)) :
    sumFunProdEquiv R m n v = Sum.elim v.1 v.2 := rfl
@[simp, grind =] theorem sumFunProdEquiv_symm_apply (w : m ⊕ n → R) :
    (sumFunProdEquiv R m n).symm w = (w ∘ Sum.inl, w ∘ Sum.inr) := rfl
end SumFunProdEquiv
section GeneralLinearMatrix
variable (R m n : Type*) [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- The general linear Lie superalgebra $\mathfrak{gl}(m|n)$ over `R` on block matrices
`Matrix (m ⊕ n) (m ⊕ n) R`. -/
@[instance_reducible]
instance instLieSuperalgebraBlockMatrix : LieSuperalgebra R (blockMatrixGrading R m n) :=
  ofGradedAlgebra (blockMatrixGrading R m n)
/-- The canonical Lie superalgebra equivalence between $\mathfrak{gl}(m|n)$ as block matrices and
`End_R ((m → R) × (n → R))` with `prodGrading`. -/
def glMatrixEquivEnd :
    blockMatrixGrading R m n ≃ₗₛ[R]
      LinearMap.homogeneousSubmodule (R := R) (S := R)
        (prodGrading R (m → R) (n → R)) (prodGrading R (m → R) (n → R)) :=
  let eLin : Matrix (m ⊕ n) (m ⊕ n) R ≃ₗ[R] _root_.Module.End R ((m → R) × (n → R)) :=
    (Matrix.toLin' (R := R) (n := m ⊕ n)).trans (sumFunProdEquiv R m n).symm.conj
  have hmem : ∀ ⦃i : ZMod 2⦄ ⦃M : Matrix (m ⊕ n) (m ⊕ n) R⦄,
      M ∈ blockMatrixGrading R m n i →
      eLin M ∈ LinearMap.homogeneousSubmodule (R := R) (S := R)
        (prodGrading R (m → R) (n → R)) (prodGrading R (m → R) (n → R)) i := by
    intro i M hM
    rw [LinearMap.mem_homogeneousSubmodule, LinearMap.isHomogeneous_def]
    intro j v hv
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [zero_add, mem_prodGrading_zero_iff]; rw [mem_prodGrading_zero_iff] at hv
      rw [mem_blockMatrixGrading_zero_iff] at hM; ext b
      change ∑ k : m ⊕ n, M (Sum.inr b) k * Sum.elim v.1 v.2 k = 0
      rw [Fintype.sum_sum_type]; simp [hM.2, hv]
    · rw [add_zero, mem_prodGrading_one_iff]; rw [mem_prodGrading_one_iff] at hv
      rw [mem_blockMatrixGrading_zero_iff] at hM; ext a
      change ∑ k : m ⊕ n, M (Sum.inl a) k * Sum.elim v.1 v.2 k = 0
      rw [Fintype.sum_sum_type]; simp [hM.1, hv]
    · rw [zero_add, mem_prodGrading_one_iff]; rw [mem_prodGrading_zero_iff] at hv
      rw [mem_blockMatrixGrading_one_iff] at hM; ext a
      change ∑ k : m ⊕ n, M (Sum.inl a) k * Sum.elim v.1 v.2 k = 0
      rw [Fintype.sum_sum_type]; simp [hM.1, hv]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]
      rw [mem_prodGrading_one_iff] at hv; rw [mem_blockMatrixGrading_one_iff] at hM; ext b
      change ∑ k : m ⊕ n, M (Sum.inr b) k * Sum.elim v.1 v.2 k = 0
      rw [Fintype.sum_sum_type]; simp [hM.2, hv]
  { __ := eLin
    map_mem' := hmem
    map_bracket' := fun A B ↦ by
      change eLin (bracket (blockMatrixGrading R m n) A B) =
        bracket (LinearMap.homogeneousSubmodule (R := R) (S := R)
          (prodGrading R (m → R) (n → R)) (prodGrading R (m → R) (n → R))) (eLin A) (eLin B)
      have hmul : ∀ X Y : Matrix (m ⊕ n) (m ⊕ n) R, eLin (X * Y) = eLin X * eLin Y := fun X Y ↦
        LinearMap.ext fun v ↦ by simp [eLin, _root_.Module.End.mul_eq_comp]
      have hhom : ∀ {p q : ZMod 2}, eLin (bracket (blockMatrixGrading R m n)
            (proj (blockMatrixGrading R m n) p A) (proj (blockMatrixGrading R m n) q B)) =
          bracket (LinearMap.homogeneousSubmodule (R := R) (S := R)
              (prodGrading R (m → R) (n → R)) (prodGrading R (m → R) (n → R)))
            (eLin (proj (blockMatrixGrading R m n) p A))
            (eLin (proj (blockMatrixGrading R m n) q B)) := fun {p q} ↦ by
        have hpa := proj_mem (blockMatrixGrading R m n) p A
        have hqb := proj_mem (blockMatrixGrading R m n) q B
        change eLin ((ofGradedAlgebra (blockMatrixGrading R m n)).bracket _ _) =
          (ofGradedAlgebra _).bracket _ _
        rw [ofGradedAlgebra_bracket_apply_of_mem _ hpa hqb,
          ofGradedAlgebra_bracket_apply_of_mem _ (hmem hpa) (hmem hqb),
          supercommutator_def, supercommutator_def, map_sub]
        rcases Int.units_eq_one_or (koszulSign p q) with h | h <;> simp [h, hmul]
      rw [← proj_zero_add_proj_one (blockMatrixGrading R m n) A,
        ← proj_zero_add_proj_one (blockMatrixGrading R m n) B]
      simp only [map_add, LinearMap.add_apply]; rw [hhom, hhom, hhom, hhom] }
@[simp, grind =] theorem glMatrixEquivEnd_apply (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    glMatrixEquivEnd R m n M = (sumFunProdEquiv R m n).symm.conj (Matrix.toLin' M) := rfl
@[simp, grind =] theorem glMatrixEquivEnd_symm_apply
    (f : _root_.Module.End R ((m → R) × (n → R))) :
    (glMatrixEquivEnd R m n).symm f = LinearMap.toMatrix' ((sumFunProdEquiv R m n).conj f) := rfl
/-- Explicit action of `glMatrixEquivEnd R m n M` on a graded coordinate vector. -/
theorem glMatrixEquivEnd_apply_apply (M : Matrix (m ⊕ n) (m ⊕ n) R) (v : (m → R) × (n → R)) :
    glMatrixEquivEnd R m n M v = (sumFunProdEquiv R m n).symm (M *ᵥ sumFunProdEquiv R m n v) := rfl
/-- The natural graded module representation of $\mathfrak{gl}(m|n)$ on `(m → R) × (n → R)`. -/
instance instModuleBlockMatrix :
    LieSuperalgebra.Module R (blockMatrixGrading R m n) (prodGrading R (m → R) (n → R)) where
  toHom := (glMatrixEquivEnd R m n).toHom
omit [DecidableEq m] [DecidableEq n] in
private lemma fromBlocks_diag_mul (A A' : Matrix m m R) (D D' : Matrix n n R) :
    Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks A' 0 0 D' =
      Matrix.fromBlocks (A * A') 0 0 (D * D') := by
  rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
private lemma fromBlocks_gl_mul_inv (g : GL m R × GL n R) :
    Matrix.fromBlocks g.1.val 0 0 g.2.val *
      Matrix.fromBlocks (g.1⁻¹ : GL m R).val 0 0 (g.2⁻¹ : GL n R).val = 1 := by
  rw [fromBlocks_diag_mul]
  change Matrix.fromBlocks (g.1.val * (g.1⁻¹).val) 0 0 (g.2.val * (g.2⁻¹).val) = 1
  rw [show g.1.val * (g.1⁻¹).val = 1 from g.1.mul_inv,
    show g.2.val * (g.2⁻¹).val = 1 from g.2.mul_inv, Matrix.fromBlocks_one]
private lemma fromBlocks_gl_inv_mul (g : GL m R × GL n R) :
    Matrix.fromBlocks (g.1⁻¹ : GL m R).val 0 0 (g.2⁻¹ : GL n R).val *
      Matrix.fromBlocks g.1.val 0 0 g.2.val = 1 := by
  rw [fromBlocks_diag_mul]
  change Matrix.fromBlocks ((g.1⁻¹).val * g.1.val) 0 0 ((g.2⁻¹).val * g.2.val) = 1
  rw [show (g.1⁻¹).val * g.1.val = 1 from g.1.inv_mul,
    show (g.2⁻¹).val * g.2.val = 1 from g.2.inv_mul, Matrix.fromBlocks_one]
private lemma fromBlocks_gl_inv_eq (g : GL m R × GL n R) :
    (Matrix.fromBlocks g.1.val 0 0 g.2.val)⁻¹ =
      Matrix.fromBlocks (g.1⁻¹ : GL m R).val 0 0 (g.2⁻¹ : GL n R).val :=
  Matrix.inv_eq_right_inv (fromBlocks_gl_mul_inv R m n g)
/-- Conjugation by `P = Matrix.fromBlocks g.1.val 0 0 g.2.val` as a Lie superalgebra automorphism
of $\mathfrak{gl}(m|n)$. -/
def conjByEvenGL (g : Matrix.GeneralLinearGroup m R × Matrix.GeneralLinearGroup n R) :
    blockMatrixGrading R m n ≃ₗₛ[R] blockMatrixGrading R m n :=
  let P := Matrix.fromBlocks g.1.val 0 0 g.2.val
  let Q := Matrix.fromBlocks (g.1⁻¹ : GL m R).val 0 0 (g.2⁻¹ : GL n R).val
  have hP0 : P ∈ blockMatrixGrading R m n 0 := by simp [P]
  have hQ0 : Q ∈ blockMatrixGrading R m n 0 := by simp [Q]
  { toFun := fun M ↦ P * M * Q
    invFun := fun M ↦ Q * M * P
    map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun _ _ ↦ by simp
    left_inv := fun M ↦ by
      calc Q * (P * M * Q) * P = (Q * P) * M * (Q * P) := by simp [Matrix.mul_assoc]
        _ = M := by rw [fromBlocks_gl_inv_mul R m n g, Matrix.one_mul, Matrix.mul_one]
    right_inv := fun M ↦ by
      calc P * (Q * M * P) * Q = (P * Q) * M * (P * Q) := by simp [Matrix.mul_assoc]
        _ = M := by rw [fromBlocks_gl_mul_inv R m n g, Matrix.one_mul, Matrix.mul_one]
    map_mem' := fun {i M} hM ↦ by
      simpa only [zero_add, add_zero] using
        SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem hP0 hM) hQ0
    map_bracket' := fun A B ↦ by
      have hmul : ∀ X Y : Matrix (m ⊕ n) (m ⊕ n) R, P * (X * Y) * Q = (P * X * Q) * (P * Y * Q) :=
        fun X Y ↦ by
          calc P * (X * Y) * Q = (P * X) * (1 * Y) * Q := by simp [Matrix.mul_assoc]
            _ = (P * X) * (Q * P * Y) * Q := by rw [fromBlocks_gl_inv_mul R m n g]
            _ = (P * X * Q) * (P * Y * Q) := by simp [Matrix.mul_assoc]
      have hhom : ∀ {p q : ZMod 2}, P * bracket (blockMatrixGrading R m n)
          (proj (blockMatrixGrading R m n) p A) (proj (blockMatrixGrading R m n) q B) * Q =
          bracket (blockMatrixGrading R m n) (P * proj (blockMatrixGrading R m n) p A * Q)
            (P * proj (blockMatrixGrading R m n) q B * Q) := fun {p q} ↦ by
        have hpa := proj_mem (blockMatrixGrading R m n) p A
        have hqb := proj_mem (blockMatrixGrading R m n) q B
        have hmem : ∀ {k : ZMod 2} {X : Matrix (m ⊕ n) (m ⊕ n) R},
            X ∈ blockMatrixGrading R m n k → P * X * Q ∈ blockMatrixGrading R m n k := fun hX ↦ by
          simpa only [zero_add, add_zero] using
            SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem hP0 hX) hQ0
        change P * (ofGradedAlgebra (blockMatrixGrading R m n)).bracket _ _ * Q =
          (ofGradedAlgebra (blockMatrixGrading R m n)).bracket _ _
        rw [ofGradedAlgebra_bracket_apply_of_mem _ hpa hqb,
          ofGradedAlgebra_bracket_apply_of_mem _ (hmem hpa) (hmem hqb),
          supercommutator_def, supercommutator_def, Matrix.mul_sub, Matrix.sub_mul]
        rcases Int.units_eq_one_or (koszulSign p q) with h | h <;> simp [h, hmul]
      rw [← proj_zero_add_proj_one (blockMatrixGrading R m n) A,
        ← proj_zero_add_proj_one (blockMatrixGrading R m n) B]
      simp only [map_add, LinearMap.add_apply, Matrix.mul_add, Matrix.add_mul]
      rw [hhom, hhom, hhom, hhom] }
@[simp, grind =] theorem conjByEvenGL_apply (g : GL m R × GL n R) (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    conjByEvenGL R m n g M =
      Matrix.fromBlocks g.1.val 0 0 g.2.val * M * (Matrix.fromBlocks g.1.val 0 0 g.2.val)⁻¹ := by
  change Matrix.fromBlocks g.1.val 0 0 g.2.val * M *
    Matrix.fromBlocks (g.1⁻¹ : GL m R).val 0 0 (g.2⁻¹ : GL n R).val = _; rw [fromBlocks_gl_inv_eq]
@[simp, grind =] theorem conjByEvenGL_symm_apply (g : GL m R × GL n R)
    (M : Matrix (m ⊕ n) (m ⊕ n) R) : (conjByEvenGL R m n g).symm M =
      (Matrix.fromBlocks g.1.val 0 0 g.2.val)⁻¹ * M * Matrix.fromBlocks g.1.val 0 0 g.2.val := by
  change Matrix.fromBlocks (g.1⁻¹ : GL m R).val 0 0 (g.2⁻¹ : GL n R).val * M *
    Matrix.fromBlocks g.1.val 0 0 g.2.val = _; rw [fromBlocks_gl_inv_eq]
@[simp, grind =] theorem conjByEvenGL_one :
    conjByEvenGL R m n (1 : GL m R × GL n R) = Equiv.refl R (blockMatrixGrading R m n) :=
  Equiv.ext fun M ↦ by simp
@[simp, grind =] theorem conjByEvenGL_mul (g h : GL m R × GL n R) :
    conjByEvenGL R m n (g * h) = (conjByEvenGL R m n h).trans (conjByEvenGL R m n g) :=
  Equiv.ext fun M ↦ by
    rw [Equiv.trans_apply]
    change Matrix.fromBlocks (g * h).1.val 0 0 (g * h).2.val * M *
        Matrix.fromBlocks ((g * h).1⁻¹ : GL m R).val 0 0 ((g * h).2⁻¹ : GL n R).val =
      Matrix.fromBlocks g.1.val 0 0 g.2.val * (Matrix.fromBlocks h.1.val 0 0 h.2.val * M *
          Matrix.fromBlocks (h.1⁻¹ : GL m R).val 0 0 (h.2⁻¹ : GL n R).val) *
        Matrix.fromBlocks (g.1⁻¹ : GL m R).val 0 0 (g.2⁻¹ : GL n R).val
    rw [show Matrix.fromBlocks (g * h).1.val 0 0 (g * h).2.val =
        Matrix.fromBlocks g.1.val 0 0 g.2.val * Matrix.fromBlocks h.1.val 0 0 h.2.val from by
        rw [fromBlocks_diag_mul]; simp [Prod.fst_mul, Prod.snd_mul],
      show Matrix.fromBlocks ((g * h).1⁻¹ : GL m R).val 0 0 ((g * h).2⁻¹ : GL n R).val =
        Matrix.fromBlocks (h.1⁻¹ : GL m R).val 0 0 (h.2⁻¹ : GL n R).val *
          Matrix.fromBlocks (g.1⁻¹ : GL m R).val 0 0 (g.2⁻¹ : GL n R).val from by
        rw [fromBlocks_diag_mul]; simp [Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev]]
    simp only [Matrix.mul_assoc]
end GeneralLinearMatrix
section SupertraceAndSpecialLinear
section SupertraceDefs
variable (R m n : Type*) [Ring R] [Fintype m] [Fintype n]
/-- The matrix supertrace `str(M) = ∑ i, M_{inl i, inl i} - ∑ j, M_{inr j, inr j}`. -/
def matrixSupertrace : Matrix (m ⊕ n) (m ⊕ n) R →ₗ[R] R where
  toFun M := ∑ i : m, M (Sum.inl i) (Sum.inl i) - ∑ j : n, M (Sum.inr j) (Sum.inr j)
  map_add' A B := by simp only [Matrix.add_apply, Finset.sum_add_distrib]; abel
  map_smul' r A := by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply, mul_sub]
/-- Definitional unfolding of `matrixSupertrace R m n M`. -/
theorem matrixSupertrace_def (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    matrixSupertrace R m n M =
      ∑ i : m, M (Sum.inl i) (Sum.inl i) - ∑ j : n, M (Sum.inr j) (Sum.inr j) := rfl
@[simp, grind =] theorem matrixSupertrace_fromBlocks
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    matrixSupertrace R m n (Matrix.fromBlocks A B C D) = Matrix.trace A - Matrix.trace D := by
  simp [matrixSupertrace_def, Matrix.trace]
end SupertraceDefs
section SupertraceCommRing
variable (R m n : Type*) [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma fromBlocks_sub (A A' : Matrix m m R) (B B' : Matrix m n R)
    (C C' : Matrix n m R) (D D' : Matrix n n R) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A - A') (B - B') (C - C') (D - D') := by ext (_ | _) (_ | _) <;> simp
/-- The matrix supertrace vanishes on the supercommutator of homogeneous block matrices. -/
theorem matrixSupertrace_supercommutator_eq_zero {p q : ZMod 2}
    {A B : Matrix (m ⊕ n) (m ⊕ n) R} (hA : A ∈ blockMatrixGrading R m n p)
    (hB : B ∈ blockMatrixGrading R m n q) :
    matrixSupertrace R m n (supercommutator p q A B) = 0 := by
  rw [← Matrix.fromBlocks_toBlocks A] at hA ⊢; rw [← Matrix.fromBlocks_toBlocks B] at hB ⊢
  rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl
  · rw [mem_blockMatrixGrading_fromBlocks_zero_iff] at hA hB
    rw [hA.1, hA.2, hB.1, hB.2, supercommutator_zero_left, fromBlocks_diag_mul,
      fromBlocks_diag_mul, fromBlocks_sub, matrixSupertrace_fromBlocks]
    simp only [Matrix.trace_sub]
    rw [Matrix.trace_mul_comm A.toBlocks₁₁ B.toBlocks₁₁,
      Matrix.trace_mul_comm A.toBlocks₂₂ B.toBlocks₂₂, sub_self, sub_self, sub_zero]
  · rw [mem_blockMatrixGrading_fromBlocks_zero_iff] at hA
    rw [mem_blockMatrixGrading_fromBlocks_one_iff] at hB
    rw [hA.1, hA.2, hB.1, hB.2, supercommutator_zero_left, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, fromBlocks_sub]; simp
  · rw [mem_blockMatrixGrading_fromBlocks_one_iff] at hA
    rw [mem_blockMatrixGrading_fromBlocks_zero_iff] at hB
    rw [hA.1, hA.2, hB.1, hB.2, supercommutator_zero_right, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, fromBlocks_sub]; simp
  · rw [mem_blockMatrixGrading_fromBlocks_one_iff] at hA hB
    rw [hA.1, hA.2, hB.1, hB.2, supercommutator_one_one, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.fromBlocks_add,
      matrixSupertrace_fromBlocks, Matrix.trace_add]
    rw [Matrix.trace_mul_comm A.toBlocks₁₂ B.toBlocks₂₁,
      Matrix.trace_mul_comm B.toBlocks₁₂ A.toBlocks₂₁]; ring
/-- The matrix supertrace vanishes identically on superbrackets in $\mathfrak{gl}(m|n)$. -/
@[simp, grind =] theorem matrixSupertrace_bracket_eq_zero (A B : Matrix (m ⊕ n) (m ⊕ n) R) :
    matrixSupertrace R m n (bracket (blockMatrixGrading R m n) A B) = 0 := by
  have hhom : ∀ {p q : ZMod 2}, matrixSupertrace R m n (bracket (blockMatrixGrading R m n)
        (proj (blockMatrixGrading R m n) p A) (proj (blockMatrixGrading R m n) q B)) = 0 := by
    intro p q; have hp := proj_mem (blockMatrixGrading R m n) p A
    have hq := proj_mem (blockMatrixGrading R m n) q B
    change matrixSupertrace R m n ((ofGradedAlgebra (blockMatrixGrading R m n)).bracket _ _) = 0
    rw [ofGradedAlgebra_bracket_apply_of_mem _ hp hq]
    exact matrixSupertrace_supercommutator_eq_zero R m n hp hq
  conv_lhs =>
    rw [← proj_zero_add_proj_one (blockMatrixGrading R m n) A,
      ← proj_zero_add_proj_one (blockMatrixGrading R m n) B]
  simp only [map_add, LinearMap.add_apply, hhom, add_zero]
/-- The special linear Lie superalgebra $\mathfrak{sl}(m|n)$ of supertrace-zero block matrices
inside $\mathfrak{gl}(m|n)$. -/
def slMatrixSubalgebra : Subalgebra R (blockMatrixGrading R m n) where
  toSubmodule := LinearMap.ker (matrixSupertrace R m n)
  isGraded' := fun i M hM ↦ by
    rw [LinearMap.mem_ker] at hM ⊢; rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_blockMatrixGrading_zero, matrixSupertrace_fromBlocks]
      simpa [matrixSupertrace_def, Matrix.trace, toBlocks₁₁, toBlocks₂₂] using hM
    · simp [proj_blockMatrixGrading_one]
  bracket_mem' := fun {A B} _ _ ↦ by
    rw [LinearMap.mem_ker]; exact matrixSupertrace_bracket_eq_zero R m n A B
@[simp, grind =] theorem mem_slMatrixSubalgebra_iff {M : Matrix (m ⊕ n) (m ⊕ n) R} :
    M ∈ slMatrixSubalgebra R m n ↔ matrixSupertrace R m n M = 0 := Iff.rfl
end SupertraceCommRing
end SupertraceAndSpecialLinear
section EvenLieEquivProd
variable (R m n : Type*) [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- Identification of $\mathfrak{gl}(m|n)_{\bar{0}}$ with the product Lie algebra
$\mathfrak{gl}_m(R) \times \mathfrak{gl}_n(R)$ over any `CommRing R`. -/
def evenLieEquivProd :
    let _ := gradedAlgebraEvenLieRing (blockMatrixGrading R m n)
    let _ := gradedAlgebraEvenLieAlgebra (blockMatrixGrading R m n)
    let _ := LieRing.ofAssociativeRing (A := Matrix m m R)
    let _ := LieRing.ofAssociativeRing (A := Matrix n n R)
    (↥(blockMatrixGrading R m n 0)) ≃ₗ⁅R⁆ (Matrix m m R × Matrix n n R) :=
  let _ := gradedAlgebraEvenLieRing (blockMatrixGrading R m n)
  let _ := gradedAlgebraEvenLieAlgebra (blockMatrixGrading R m n)
  let _ := LieRing.ofAssociativeRing (A := Matrix m m R)
  let _ := LieRing.ofAssociativeRing (A := Matrix n n R)
  { toFun := fun M ↦ (M.val.toBlocks₁₁, M.val.toBlocks₂₂)
    invFun := fun p ↦ ⟨Matrix.fromBlocks p.1 0 0 p.2, by simp⟩
    map_add' := fun _ _ ↦ by ext <;> rfl
    map_smul' := fun _ _ ↦ by ext <;> simp [toBlocks₁₁, toBlocks₂₂]
    left_inv := fun M ↦ Subtype.ext <| by
      have hM := mem_blockMatrixGrading_zero_iff.mp M.property
      ext (_ | _) (_ | _) <;> simp [toBlocks₁₁, toBlocks₂₂, hM.1, hM.2]
    right_inv := fun _ ↦ by ext <;> rfl
    map_lie' := fun {A B} ↦ by
      have hA := mem_blockMatrixGrading_zero_iff.mp A.property
      have hB := mem_blockMatrixGrading_zero_iff.mp B.property
      have hbr : ((⁅A, B⁆ : ↥(blockMatrixGrading R m n 0)) : Matrix (m ⊕ n) (m ⊕ n) R) =
          Matrix.fromBlocks (A.val.toBlocks₁₁ * B.val.toBlocks₁₁ -
              B.val.toBlocks₁₁ * A.val.toBlocks₁₁)
            0 0 (A.val.toBlocks₂₂ * B.val.toBlocks₂₂ - B.val.toBlocks₂₂ * A.val.toBlocks₂₂) := by
        change (ofGradedAlgebra (blockMatrixGrading R m n)).bracket A.val B.val = _
        rw [ofGradedAlgebra_bracket_apply_of_mem _ A.property B.property, supercommutator_zero_left,
          show (A : Matrix (m ⊕ n) (m ⊕ n) R) =
              Matrix.fromBlocks A.val.toBlocks₁₁ 0 0 A.val.toBlocks₂₂
            from by ext (_ | _) (_ | _) <;> simp [toBlocks₁₁, toBlocks₂₂, hA.1, hA.2],
          show (B : Matrix (m ⊕ n) (m ⊕ n) R) =
              Matrix.fromBlocks B.val.toBlocks₁₁ 0 0 B.val.toBlocks₂₂
            from by ext (_ | _) (_ | _) <;> simp [toBlocks₁₁, toBlocks₂₂, hB.1, hB.2],
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, fromBlocks_sub]
        simp [Matrix.mul_zero, Matrix.zero_mul]
      rw [LieAlgebra.Prod.bracket_apply]; ext i j
      · exact congrArg (fun M : Matrix (m ⊕ n) (m ⊕ n) R ↦ M (Sum.inl i) (Sum.inl j)) hbr
      · exact congrArg (fun M : Matrix (m ⊕ n) (m ⊕ n) R ↦ M (Sum.inr i) (Sum.inr j)) hbr }
@[simp] theorem evenLieEquivProd_apply (M : ↥(blockMatrixGrading R m n 0)) :
    let _ := gradedAlgebraEvenLieRing (blockMatrixGrading R m n)
    let _ := gradedAlgebraEvenLieAlgebra (blockMatrixGrading R m n)
    let _ := LieRing.ofAssociativeRing (A := Matrix m m R)
    let _ := LieRing.ofAssociativeRing (A := Matrix n n R)
    evenLieEquivProd R m n M = (M.val.toBlocks₁₁, M.val.toBlocks₂₂) := rfl
theorem evenLieEquivProd_symm_apply (p : Matrix m m R × Matrix n n R) :
    let _ := gradedAlgebraEvenLieRing (blockMatrixGrading R m n)
    let _ := gradedAlgebraEvenLieAlgebra (blockMatrixGrading R m n)
    let _ := LieRing.ofAssociativeRing (A := Matrix m m R)
    let _ := LieRing.ofAssociativeRing (A := Matrix n n R)
    ((evenLieEquivProd R m n).symm p : Matrix (m ⊕ n) (m ⊕ n) R) =
      Matrix.fromBlocks p.1 0 0 p.2 := rfl
/-- When `m` is nonempty and `R` is nontrivial, $\mathfrak{gl}(m|n)_{\bar{0}}$ has nontrivial
center (witnessed by `diag(I_m, 0)`). -/
theorem evenBlockMatrix_center_ne_bot [Nonempty m] [Nontrivial R] :
    let _ := gradedAlgebraEvenLieRing (blockMatrixGrading R m n)
    let _ := gradedAlgebraEvenLieAlgebra (blockMatrixGrading R m n)
    LieAlgebra.center R ↥(blockMatrixGrading R m n 0) ≠ ⊥ := by
  let _ := gradedAlgebraEvenLieRing (blockMatrixGrading R m n)
  let _ := gradedAlgebraEvenLieAlgebra (blockMatrixGrading R m n)
  let _ := LieRing.ofAssociativeRing (A := Matrix m m R)
  let _ := LieRing.ofAssociativeRing (A := Matrix n n R)
  dsimp only; intro hbot
  let z : ↥(blockMatrixGrading R m n 0) := (evenLieEquivProd R m n).symm (1, 0)
  have hz_mem : z ∈ LieAlgebra.center R ↥(blockMatrixGrading R m n 0) := by
    rw [LieModule.mem_maxTrivSubmodule]; intro x; apply (evenLieEquivProd R m n).injective
    change (evenLieEquivProd R m n) ⁅x, z⁆ = (evenLieEquivProd R m n) 0
    rw [LieEquiv.map_lie, map_zero,
      show evenLieEquivProd R m n z = (1, 0) from (evenLieEquivProd R m n).apply_symm_apply (1, 0),
      LieAlgebra.Prod.bracket_apply]
    ext i j <;> simp [LieRing.of_associative_ring_bracket]
  rw [hbot, LieSubmodule.mem_bot] at hz_mem; obtain ⟨i₀⟩ := ‹Nonempty m›
  have h1 := congrArg (fun M : ↥(blockMatrixGrading R m n 0) ↦
    (M : Matrix (m ⊕ n) (m ⊕ n) R) (Sum.inl i₀) (Sum.inl i₀)) hz_mem
  dsimp only [z] at h1
  rw [evenLieEquivProd_symm_apply] at h1
  simp at h1
end EvenLieEquivProd
section OrthoSymplectic
variable {R M : Type*} [CommRing R] [AddCommGroup M] [_root_.Module R M]
private lemma map_units_smul_bilin {F : LinearMap.BilinForm R M} (u : ℤˣ) (x y : M) :
    F x (u • y) = u • F x y := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma homogeneousPart_add (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    (s : ZMod 2) (f g : M →ₗ[R] M) :
    homogeneousPart ℳ ℳ s (f + g) = homogeneousPart ℳ ℳ s f + homogeneousPart ℳ ℳ s g := by
  ext v; simp [homogeneousPart_def, LinearMap.add_apply]; abel
private lemma homogeneousPart_smul (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    (s : ZMod 2) (r : R) (g : M →ₗ[R] M) :
    homogeneousPart ℳ ℳ s (r • g) = r • homogeneousPart ℳ ℳ s g := by
  ext v; simp [homogeneousPart_def, smul_add]
private lemma osp_add_mem {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ]
    {F : LinearMap.BilinForm R M} {a b : M →ₗ[R] M}
    (ha : ∀ (s i : ZMod 2) (x y : M), x ∈ ℳ i →
      F (homogeneousPart ℳ ℳ s a x) y + koszulSign s i • F x (homogeneousPart ℳ ℳ s a y) = 0)
    (hb : ∀ (s i : ZMod 2) (x y : M), x ∈ ℳ i →
      F (homogeneousPart ℳ ℳ s b x) y + koszulSign s i • F x (homogeneousPart ℳ ℳ s b y) = 0) :
    ∀ (s i : ZMod 2) (x y : M), x ∈ ℳ i →
      F (homogeneousPart ℳ ℳ s (a + b) x) y +
        koszulSign s i • F x (homogeneousPart ℳ ℳ s (a + b) y) = 0 := fun s i x y hx ↦ by
  rw [homogeneousPart_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
    LinearMap.add_apply, map_add]
  have h1 := ha s i x y hx; have h2 := hb s i x y hx
  rcases Int.units_eq_one_or (koszulSign s i) with h | h <;>
    simp only [h, one_smul, Units.neg_smul] at h1 h2 ⊢
  · rw [show F (homogeneousPart ℳ ℳ s a x) y + F (homogeneousPart ℳ ℳ s b x) y +
      (F x (homogeneousPart ℳ ℳ s a y) + F x (homogeneousPart ℳ ℳ s b y)) =
      (F (homogeneousPart ℳ ℳ s a x) y + F x (homogeneousPart ℳ ℳ s a y)) +
      (F (homogeneousPart ℳ ℳ s b x) y + F x (homogeneousPart ℳ ℳ s b y)) by abel, h1, h2, add_zero]
  · rw [show F (homogeneousPart ℳ ℳ s a x) y + F (homogeneousPart ℳ ℳ s b x) y +
      -(F x (homogeneousPart ℳ ℳ s a y) + F x (homogeneousPart ℳ ℳ s b y)) =
      (F (homogeneousPart ℳ ℳ s a x) y + -F x (homogeneousPart ℳ ℳ s a y)) +
        (F (homogeneousPart ℳ ℳ s b x) y + -F x (homogeneousPart ℳ ℳ s b y)) by abel,
      h1, h2, add_zero]
private lemma osp_supercommutator_mem {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ]
    {F : LinearMap.BilinForm R M} {s t : ZMod 2} {u v : M →ₗ[R] M}
    (hu : LinearMap.IsHomogeneous u ℳ ℳ s) (hv : LinearMap.IsHomogeneous v ℳ ℳ t)
    (huf : ∀ (i : ZMod 2) (x y : M), x ∈ ℳ i → F (u x) y + koszulSign s i • F x (u y) = 0)
    (hvf : ∀ (i : ZMod 2) (x y : M), x ∈ ℳ i → F (v x) y + koszulSign t i • F x (v y) = 0) :
    ∀ (w i : ZMod 2) (x y : M), x ∈ ℳ i →
      F (homogeneousPart ℳ ℳ w (supercommutator s t u v) x) y +
        koszulSign w i • F x (homogeneousPart ℳ ℳ w (supercommutator s t u v) y) = 0 := by
  intro w i x y hx
  by_cases hw : s + t = w
  · subst hw
    rw [homogeneousPart_of_isHomogeneous ℳ ℳ (isHomogeneous_supercommutator hu hv),
      supercommutator_linearMap_apply, supercommutator_linearMap_apply]
    have h_uv : F (u (v x)) y = (koszulSign s (i + t) * koszulSign t i) • F x (v (u y)) := by
      rw [eq_neg_of_add_eq_zero_left (huf (i + t) (v x) y (hv.map_mem hx)),
        eq_neg_of_add_eq_zero_left (hvf i x (u y) hx), smul_neg, neg_neg, smul_smul]
    have h_vu : F (v (u x)) y = (koszulSign t (i + s) * koszulSign s i) • F x (u (v y)) := by
      rw [eq_neg_of_add_eq_zero_left (hvf (i + s) (u x) y (hu.map_mem hx)),
        eq_neg_of_add_eq_zero_left (huf i x (v y) hx), smul_neg, neg_neg, smul_smul]
    have hs1 : koszulSign s (i + t) * koszulSign t i = koszulSign (s + t) i * koszulSign s t := by
      rw [koszulSign_add_right, koszulSign_add_left, koszulSign_comm t i]; ac_rfl
    have hs2 : koszulSign s t * (koszulSign t (i + s) * koszulSign s i) =
        koszulSign (s + t) i := by
      rw [koszulSign_add_right, koszulSign_add_left, koszulSign_comm t s]
      calc koszulSign s t * (koszulSign t i * koszulSign s t * koszulSign s i)
          = (koszulSign s t * koszulSign s t) * (koszulSign s i * koszulSign t i) := by ac_rfl
        _ = koszulSign s i * koszulSign t i := by rw [koszulSign_mul_self, one_mul]
    have h_l : F (koszulSign s t • v (u x)) y = koszulSign s t • F (v (u x)) y := by
      rcases Int.units_eq_one_or (koszulSign s t) with h | h <;> simp [h]
    rw [map_sub, LinearMap.sub_apply, map_sub, h_l, map_units_smul_bilin,
      h_uv, h_vu, hs1, smul_smul, hs2]
    rcases Int.units_eq_one_or (koszulSign s t) with hst | hst <;>
      rcases Int.units_eq_one_or (koszulSign (s + t) i) with hsi | hsi <;>
      simp [hst, hsi, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  · rw [homogeneousPart_eq_zero_of_isHomogeneous_ne ℳ ℳ
      (isHomogeneous_supercommutator hu hv) hw]; simp
/-- The ortho-symplectic Lie subsuperalgebra $\mathfrak{osp}(M, F)$ inside $\mathrm{End}_R(M)$
consisting of linear endomorphisms whose parity-`s` homogeneous parts satisfy
`F (g_s x) y + (-1)^{si} F x (g_s y) = 0` for all `x ∈ ℳ i` and `y : M`. -/
def ospSubalgebra (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    (F : LinearMap.BilinForm R M) :
    Subalgebra R (LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ ℳ) where
  toSubmodule :=
    { carrier := {g : M →ₗ[R] M | ∀ (s i : ZMod 2) (x y : M), x ∈ ℳ i →
        F (homogeneousPart ℳ ℳ s g x) y +
          koszulSign s i • F x (homogeneousPart ℳ ℳ s g y) = 0}
      zero_mem' := fun s i x y _ ↦ by
        rw [homogeneousPart_eq_zero_of_isHomogeneous_ne ℳ ℳ
          (LinearMap.isHomogeneous_zero ℳ ℳ (s + 1))
          (by rcases eq_zero_or_eq_one s with rfl | rfl <;> decide)]; simp
      add_mem' := fun hf hg ↦ by exact osp_add_mem hf hg
      smul_mem' := fun r {g} hg s i x y hx ↦ by
        rw [homogeneousPart_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
          LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
        have h1 := hg s i x y hx
        rcases Int.units_eq_one_or (koszulSign s i) with h | h <;>
          simp only [h, one_smul, Units.neg_smul] at h1 ⊢
        · rw [← mul_add, h1, mul_zero]
        · rw [← mul_neg, ← mul_add, h1, mul_zero] }
  isGraded' := fun t g hg s i x y hx ↦ by
    rw [proj_homogeneousSubmodule_apply]; by_cases hst : t = s
    · subst hst; rw [homogeneousPart_of_isHomogeneous ℳ ℳ (isHomogeneous_homogeneousPart ℳ ℳ t g)]
      exact hg t i x y hx
    · rw [homogeneousPart_eq_zero_of_isHomogeneous_ne ℳ ℳ
        (isHomogeneous_homogeneousPart ℳ ℳ t g) hst]; simp
  bracket_mem' := fun {f g} hf hg ↦ by
    have hbr : ∀ (p q : ZMod 2),
        bracket (LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ ℳ)
          (homogeneousPart ℳ ℳ p f) (homogeneousPart ℳ ℳ q g) ∈
          {h : M →ₗ[R] M | ∀ (s i : ZMod 2) (x y : M), x ∈ ℳ i →
            F (homogeneousPart ℳ ℳ s h x) y +
              koszulSign s i • F x (homogeneousPart ℳ ℳ s h y) = 0} := fun p q ↦ by
        change (ofGradedAlgebra _).bracket _ _ ∈ _
        rw [ofGradedAlgebra_bracket_apply_of_mem _
          (LinearMap.mem_homogeneousSubmodule (R := R) (S := R).mpr
            (isHomogeneous_homogeneousPart ℳ ℳ p f))
          (LinearMap.mem_homogeneousSubmodule (R := R) (S := R).mpr
            (isHomogeneous_homogeneousPart ℳ ℳ q g))]
        exact osp_supercommutator_mem (isHomogeneous_homogeneousPart ℳ ℳ p f)
          (isHomogeneous_homogeneousPart ℳ ℳ q g) (fun i x y hx ↦ hf p i x y hx)
          (fun i x y hx ↦ hg q i x y hx)
    conv_rhs =>
      rw [← homogeneousPart_zero_add_homogeneousPart_one ℳ ℳ f,
        ← homogeneousPart_zero_add_homogeneousPart_one ℳ ℳ g]
    simp only [map_add, LinearMap.add_apply]
    exact osp_add_mem (osp_add_mem (hbr 0 0) (hbr 1 0)) (osp_add_mem (hbr 0 1) (hbr 1 1))
@[simp, grind =] theorem mem_ospSubalgebra_iff (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] (F : LinearMap.BilinForm R M) {g : M →ₗ[R] M} :
    g ∈ ospSubalgebra ℳ F ↔
      ∀ (s i : ZMod 2) (x y : M), x ∈ ℳ i →
        F (homogeneousPart ℳ ℳ s g x) y + koszulSign s i • F x (homogeneousPart ℳ ℳ s g y) = 0 :=
  Iff.rfl
/-- Characterization of membership in `ospSubalgebra ℳ F` for a homogeneous endomorphism `g` of
parity `s`. -/
theorem mem_ospSubalgebra_of_mem {ℳ : ZMod 2 → Submodule R M}
    [DirectSum.Decomposition ℳ] {F : LinearMap.BilinForm R M}
    {s : ZMod 2} {g : M →ₗ[R] M} (hg : LinearMap.IsHomogeneous g ℳ ℳ s) :
    g ∈ ospSubalgebra ℳ F ↔
      ∀ (i : ZMod 2) (x y : M), x ∈ ℳ i → F (g x) y = -(koszulSign s i • F x (g y)) := by
  rw [mem_ospSubalgebra_iff]
  refine ⟨fun h i x y hx ↦ ?_, fun h t i x y hx ↦ ?_⟩
  · have h1 := h s i x y hx; rw [homogeneousPart_of_isHomogeneous ℳ ℳ hg] at h1
    exact eq_neg_of_add_eq_zero_left h1
  · by_cases hts : s = t
    · subst hts; rw [homogeneousPart_of_isHomogeneous ℳ ℳ hg]
      exact add_eq_zero_iff_eq_neg.mpr (h i x y hx)
    · rw [homogeneousPart_eq_zero_of_isHomogeneous_ne ℳ ℳ hg hts]; simp
/-- An element `g ∈ ospSubalgebra ℳ F` of parity `s` annihilates `F (g x) y` whenever `x ∈ ℳ i`,
`y ∈ ℳ j`, and `i + s ≠ j`. -/
theorem IsEvenSupersymmetricBilin.osp_apply_mem_zero {ℳ : ZMod 2 → Submodule R M}
    {F : LinearMap.BilinForm R M} [IsEvenSupersymmetricBilin ℳ F]
    {s i j : ZMod 2} {g : M →ₗ[R] M} (hg : LinearMap.IsHomogeneous g ℳ ℳ s)
    (hij : i + s ≠ j) {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) : F (g x) y = 0 :=
  IsEvenSupersymmetricBilin.even hij (hg.map_mem hx) hy
end OrthoSymplectic

/-! ### Concrete nontriviality witnesses over `ℚ` -/
section ConcreteWitnesses
/-- Odd upper-right elementary matrix `E_{inl 0, inr 0}` in $\mathfrak{gl}(1|2)_{\mathbb{Q}}$. -/
def glOneTwoOddUpper : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℚ :=
  Matrix.single (Sum.inl 0) (Sum.inr 0) 1
/-- Odd lower-left elementary matrix `E_{inr 0, inl 0}` in $\mathfrak{gl}(1|2)_{\mathbb{Q}}$. -/
def glOneTwoOddLower : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℚ :=
  Matrix.single (Sum.inr 0) (Sum.inl 0) 1
/-- Witness for $\mathfrak{gl}(1|2)$ and $\mathfrak{sl}(1|2)$ over `ℚ`. -/
theorem gl_sl_one_two_witness :
    glOneTwoOddUpper ∈ blockMatrixGrading ℚ (Fin 1) (Fin 2) 1 ∧
      glOneTwoOddLower ∈ blockMatrixGrading ℚ (Fin 1) (Fin 2) 1 ∧
      glOneTwoOddUpper ∈ slMatrixSubalgebra ℚ (Fin 1) (Fin 2) ∧
      bracket (blockMatrixGrading ℚ (Fin 1) (Fin 2)) glOneTwoOddUpper glOneTwoOddLower ∈
        slMatrixSubalgebra ℚ (Fin 1) (Fin 2) ∧
      bracket (blockMatrixGrading ℚ (Fin 1) (Fin 2)) glOneTwoOddUpper glOneTwoOddLower ≠ 0 ∧
      Matrix.single (Sum.inl (0 : Fin 1)) (Sum.inl (0 : Fin 1)) (1 : ℚ) ∉
        slMatrixSubalgebra ℚ (Fin 1) (Fin 2) := by
  have hu : glOneTwoOddUpper ∈ blockMatrixGrading ℚ (Fin 1) (Fin 2) 1 :=
    mem_blockMatrixGrading_one_iff.mpr
      ⟨fun _ _ ↦ by simp [glOneTwoOddUpper], fun _ _ ↦ by simp [glOneTwoOddUpper]⟩
  have hl : glOneTwoOddLower ∈ blockMatrixGrading ℚ (Fin 1) (Fin 2) 1 :=
    mem_blockMatrixGrading_one_iff.mpr
      ⟨fun _ _ ↦ by simp [glOneTwoOddLower], fun _ _ ↦ by simp [glOneTwoOddLower]⟩
  have hsu : glOneTwoOddUpper ∈ slMatrixSubalgebra ℚ (Fin 1) (Fin 2) := by
    rw [mem_slMatrixSubalgebra_iff, matrixSupertrace_def]; simp [glOneTwoOddUpper]
  have hsl : glOneTwoOddLower ∈ slMatrixSubalgebra ℚ (Fin 1) (Fin 2) := by
    rw [mem_slMatrixSubalgebra_iff, matrixSupertrace_def]; simp [glOneTwoOddLower]
  have hbr_ne :
      bracket (blockMatrixGrading ℚ (Fin 1) (Fin 2)) glOneTwoOddUpper glOneTwoOddLower ≠ 0 := by
    intro h0
    have he := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℚ ↦
      M (Sum.inl 0) (Sum.inl 0)) h0
    change (ofGradedAlgebra (blockMatrixGrading ℚ (Fin 1) (Fin 2))).bracket
        glOneTwoOddUpper glOneTwoOddLower (Sum.inl 0) (Sum.inl 0) = 0 at he
    rw [ofGradedAlgebra_bracket_apply_of_mem _ hu hl, supercommutator_one_one, Matrix.add_apply,
      Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at he
    simp [glOneTwoOddUpper, glOneTwoOddLower, Matrix.single_apply] at he
  have hnot : Matrix.single (Sum.inl (0 : Fin 1)) (Sum.inl (0 : Fin 1)) (1 : ℚ) ∉
      slMatrixSubalgebra ℚ (Fin 1) (Fin 2) := by
    rw [mem_slMatrixSubalgebra_iff, matrixSupertrace_def]; simp [Matrix.single_apply]
  exact ⟨hu, hl, hsu, (slMatrixSubalgebra ℚ (Fin 1) (Fin 2)).bracket_mem hsu hsl, hbr_ne, hnot⟩
/-- Canonical symmetric bilinear form `(a, b) ↦ a * b` on `ℚ`. -/
def ratMulBilin : LinearMap.BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ
/-- Canonical symplectic bilinear form `(u, v) ↦ u 0 * v 1 - u 1 * v 0` on `Fin 2 → ℚ`. -/
def finTwoSymplecticBilin : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun u v ↦ u 0 * v 1 - u 1 * v 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
/-- Canonical even supersymmetric bilinear form on `ℚ × (Fin 2 → ℚ)` for $\mathfrak{osp}(1|2)$. -/
def ospOneTwoBilin : LinearMap.BilinForm ℚ (ℚ × (Fin 2 → ℚ)) :=
  orthosymplecticBilin ratMulBilin finTwoSymplecticBilin
instance instIsEvenSupersymmetricBilinOspOneTwo :
    IsEvenSupersymmetricBilin (prodGrading ℚ ℚ (Fin 2 → ℚ)) ospOneTwoBilin :=
  isEvenSupersymmetricBilin_orthosymplecticBilin ⟨fun x y ↦ mul_comm x y⟩
    (fun u v ↦ by simp only [finTwoSymplecticBilin, LinearMap.mk₂_apply]; ring)
/-- Explicit nonzero odd endomorphism `(a, u) ↦ (u 0, ![0, a])` in
$\mathfrak{osp}(1|2)_{\mathbb{Q}}$. -/
def ospOneTwoOddElem : (ℚ × (Fin 2 → ℚ)) →ₗ[ℚ] (ℚ × (Fin 2 → ℚ)) where
  toFun x := (x.2 0, fun i ↦ if i = 0 then 0 else x.1)
  map_add' _ _ := Prod.ext rfl (funext fun i ↦ by dsimp; split_ifs <;> simp)
  map_smul' _ _ := Prod.ext rfl (funext fun i ↦ by dsimp; split_ifs <;> simp)
/-- Witness for $\mathfrak{osp}(1|2)$ over `ℚ`: `ospOneTwoOddElem` is a nonzero odd element of
`ospSubalgebra`, `[Q, Q] ≠ 0`, and `proj 0 ∉ ospSubalgebra`. -/
theorem osp_one_two_witness :
    let ℳ := prodGrading ℚ ℚ (Fin 2 → ℚ)
    ospOneTwoOddElem ∈ ospSubalgebra ℳ ospOneTwoBilin ∧ ospOneTwoOddElem ≠ 0 ∧
      bracket (LinearMap.homogeneousSubmodule (R := ℚ) (S := ℚ) ℳ ℳ)
        ospOneTwoOddElem ospOneTwoOddElem ∈ ospSubalgebra ℳ ospOneTwoBilin ∧
      bracket (LinearMap.homogeneousSubmodule (R := ℚ) (S := ℚ) ℳ ℳ)
        ospOneTwoOddElem ospOneTwoOddElem ≠ 0 ∧
      proj ℳ 0 ∉ ospSubalgebra ℳ ospOneTwoBilin := by
  let ℳ := prodGrading ℚ ℚ (Fin 2 → ℚ)
  have hhom : LinearMap.IsHomogeneous ospOneTwoOddElem ℳ ℳ 1 := by
    rw [LinearMap.isHomogeneous_def]; intro i x hx
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [zero_add, mem_prodGrading_one_iff]; rw [mem_prodGrading_zero_iff] at hx
      simp [ospOneTwoOddElem, hx]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]
      rw [mem_prodGrading_one_iff] at hx; ext i; simp [ospOneTwoOddElem, hx]
  have hmem : ospOneTwoOddElem ∈ ospSubalgebra ℳ ospOneTwoBilin := by
    rw [mem_ospSubalgebra_of_mem hhom]; intro i x y hx
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [mem_prodGrading_zero_iff] at hx
      simp [ospOneTwoBilin, ratMulBilin, finTwoSymplecticBilin, ospOneTwoOddElem, hx]
    · rw [mem_prodGrading_one_iff] at hx
      simp [ospOneTwoBilin, ratMulBilin, finTwoSymplecticBilin, ospOneTwoOddElem, hx]
  have hne : ospOneTwoOddElem ≠ 0 := fun h0 ↦ by
    have := congrArg Prod.fst (LinearMap.congr_fun h0 (0, fun _ ↦ 1))
    simp [ospOneTwoOddElem] at this
  have hbr_ne : bracket (LinearMap.homogeneousSubmodule (R := ℚ) (S := ℚ) ℳ ℳ)
      ospOneTwoOddElem ospOneTwoOddElem ≠ 0 := fun h0 ↦ by
    have hmem1 := LinearMap.mem_homogeneousSubmodule (R := ℚ) (S := ℚ).mpr hhom
    have hval := LinearMap.congr_fun h0 (0, fun _ ↦ 1)
    change (ofGradedAlgebra _).bracket ospOneTwoOddElem ospOneTwoOddElem (0, fun _ ↦ 1) = 0 at hval
    rw [ofGradedAlgebra_bracket_apply_of_mem _ hmem1 hmem1, supercommutator_one_one,
      LinearMap.add_apply, _root_.Module.End.mul_eq_comp, LinearMap.comp_apply] at hval
    have h1 := congrArg (fun p : ℚ × (Fin 2 → ℚ) ↦ p.2 1) hval; simp [ospOneTwoOddElem] at h1
  have hnot : proj ℳ 0 ∉ ospSubalgebra ℳ ospOneTwoBilin := fun h0 ↦ by
    have hp0 : LinearMap.IsHomogeneous (proj ℳ 0) ℳ ℳ 0 := by
      rw [LinearMap.isHomogeneous_def]; intro i x hx
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [add_zero, proj_of_mem_same _ hx]; exact hx
      · rw [add_zero, proj_of_mem_ne _ hx (by decide)]; exact Submodule.zero_mem _
    have heq := (mem_ospSubalgebra_of_mem hp0).mp h0 0 (1, 0) (1, 0)
      (by rw [mem_prodGrading_zero_iff])
    simp [ℳ, ospOneTwoBilin, ratMulBilin, finTwoSymplecticBilin] at heq; norm_num at heq
  exact ⟨hmem, hne, (ospSubalgebra ℳ ospOneTwoBilin).bracket_mem hmem hmem, hbr_ne, hnot⟩
/-- The natural `2`-dimensional representation of $\mathfrak{gl}(1|1)_{\mathbb{Q}}$ on
`(Fin 1 → ℚ) × (Fin 1 → ℚ)` is irreducible. -/
instance instIsIrreducibleGlOneOne :
    IsIrreducible ℚ (blockMatrixGrading ℚ (Fin 1) (Fin 1))
      (prodGrading ℚ (Fin 1 → ℚ) (Fin 1 → ℚ)) where
  nontrivial := ⟨⟨((fun _ ↦ 1), 0), (0, 0), fun h ↦ by
    have := congrArg (fun p : (Fin 1 → ℚ) × (Fin 1 → ℚ) ↦ p.1 0) h; norm_num at this⟩⟩
  eq_bot_or_eq_top N := by
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · right
      have hne : ∃ v ∈ N, v ≠ (0 : (Fin 1 → ℚ) × (Fin 1 → ℚ)) := by
        by_contra h; push Not at h; apply hbot; ext m
        exact ⟨fun hm ↦ by simp [h m hm],
          fun hm ↦ by rw [mem_lieSupermodule_bot_iff.mp hm]; exact N.toSubmodule.zero_mem⟩
      obtain ⟨v, hvN, hv0⟩ := hne
      have hbasis : (fun _ : Fin 1 ↦ (1 : ℚ), (0 : Fin 1 → ℚ)) ∈ N →
          ((0 : Fin 1 → ℚ), (fun _ : Fin 1 ↦ (1 : ℚ))) ∈ N → N = ⊤ := by
        intro he ho; ext ⟨w₀, w₁⟩; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        rw [show (w₀, w₁) = (w₀, 0) + (0, w₁) by ext <;> simp,
          show (w₀, (0 : Fin 1 → ℚ)) = w₀ 0 • (fun _ : Fin 1 ↦ (1 : ℚ), (0 : Fin 1 → ℚ)) from by
            ext i <;> simp [Fin.eq_zero i],
          show ((0 : Fin 1 → ℚ), w₁) = w₁ 0 • ((0 : Fin 1 → ℚ), (fun _ : Fin 1 ↦ (1 : ℚ))) from by
            ext i <;> simp [Fin.eq_zero i]]
        exact N.toSubmodule.add_mem (N.toSubmodule.smul_mem _ he) (N.toSubmodule.smul_mem _ ho)
      have hv0_mem : (v.1, (0 : Fin 1 → ℚ)) ∈ N :=
        show (v.1, (0 : Fin 1 → ℚ)) ∈ N.toSubmodule from by simpa using N.isGraded' 0 v hvN
      have hv1_mem : ((0 : Fin 1 → ℚ), v.2) ∈ N :=
        show ((0 : Fin 1 → ℚ), v.2) ∈ N.toSubmodule from by simpa using N.isGraded' 1 v hvN
      by_cases hv1 : v.1 0 ≠ 0
      · have he : (fun _ : Fin 1 ↦ (1 : ℚ), (0 : Fin 1 → ℚ)) ∈ N := by
          have hs : (v.1 0)⁻¹ • (v.1, (0 : Fin 1 → ℚ)) ∈ N := N.toSubmodule.smul_mem _ hv0_mem
          rwa [show (v.1 0)⁻¹ • (v.1, (0 : Fin 1 → ℚ)) = (fun _ : Fin 1 ↦ 1, 0) from by
            ext i <;> simp [Fin.eq_zero i, hv1]] at hs
        have ho : ((0 : Fin 1 → ℚ), (fun _ : Fin 1 ↦ (1 : ℚ))) ∈ N := by
          have ha := N.act_mem' (Matrix.single (Sum.inr (0 : Fin 1)) (Sum.inl (0 : Fin 1)) 1) he
          rwa [show act (blockMatrixGrading ℚ (Fin 1) (Fin 1))
              (prodGrading ℚ (Fin 1 → ℚ) (Fin 1 → ℚ))
              (Matrix.single (Sum.inr (0 : Fin 1)) (Sum.inl (0 : Fin 1)) 1)
              (fun _ : Fin 1 ↦ (1 : ℚ), (0 : Fin 1 → ℚ)) =
            ((0 : Fin 1 → ℚ), (fun _ : Fin 1 ↦ (1 : ℚ))) from by
            change glMatrixEquivEnd ℚ (Fin 1) (Fin 1) _ _ = _
            ext i <;> simp [Matrix.single_mulVec, Fin.eq_zero i]] at ha
        exact hbasis he ho
      · push Not at hv1
        have hv2 : v.2 0 ≠ 0 := fun h2 ↦ hv0 (by ext i <;> simp [Fin.eq_zero i, hv1, h2])
        have ho : ((0 : Fin 1 → ℚ), (fun _ : Fin 1 ↦ (1 : ℚ))) ∈ N := by
          have hs : (v.2 0)⁻¹ • ((0 : Fin 1 → ℚ), v.2) ∈ N := N.toSubmodule.smul_mem _ hv1_mem
          rwa [show (v.2 0)⁻¹ • ((0 : Fin 1 → ℚ), v.2) = (0, fun _ : Fin 1 ↦ 1) from by
            ext i <;> simp [Fin.eq_zero i, hv2]] at hs
        have he : (fun _ : Fin 1 ↦ (1 : ℚ), (0 : Fin 1 → ℚ)) ∈ N := by
          have ha := N.act_mem' (Matrix.single (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1)) 1) ho
          rwa [show act (blockMatrixGrading ℚ (Fin 1) (Fin 1))
              (prodGrading ℚ (Fin 1 → ℚ) (Fin 1 → ℚ))
              (Matrix.single (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1)) 1)
              ((0 : Fin 1 → ℚ), (fun _ : Fin 1 ↦ (1 : ℚ))) =
            (fun _ : Fin 1 ↦ (1 : ℚ), (0 : Fin 1 → ℚ)) from by
            change glMatrixEquivEnd ℚ (Fin 1) (Fin 1) _ _ = _
            ext i <;> simp [Matrix.single_mulVec, Fin.eq_zero i]] at ha
        exact hbasis he ho
end ConcreteWitnesses
end LieSuperalgebra
