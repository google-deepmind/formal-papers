module

public import PaperLib.Algebra.PseudoMVAlgebra.PartialAdd
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Order.Hom.Bounded
public import Mathlib.Order.Hom.Lattice

/-!
# Pseudo MV-Algebra Homomorphisms, Isomorphisms, Subalgebras, and Products

This module develops bundled homomorphisms (`PseudoMVHom`), isomorphisms (`PseudoMVEquiv`),
subalgebras (`PseudoMVSubalgebra`), and binary and dependent products (`Prod`,
`Pi.instPseudoMVAlgebraPi`) of
Georgescu–Iorgulescu pseudo MV-algebras (`PseudoMVAlgebra`).

## Main declarations

- `PseudoMVHomClass`, `PseudoMVHom`, `PseudoMVHom.ofMapPNegL`, `PseudoMVHom.ofMapPNegR`,
  `PseudoMVHom.id`, `PseudoMVHom.comp`: morphism typeclass and bundled pseudo MV-algebra
  homomorphisms preserving $0$, $\oplus$, `PseudoMVAlgebra.pNegL`, and `PseudoMVAlgebra.pNegR`,
  together with automatic preservation of $1$, `PseudoMVAlgebra.pMul`, `PseudoMVAlgebra.pImpL`,
  `PseudoMVAlgebra.pImpR`, `PseudoMVAlgebra.pSubL`, `PseudoMVAlgebra.pSubR`,
  `PseudoMVAlgebra.pPow`, joins, meets, the natural order, and partial sums.
- `PseudoMVEquivClass`, `PseudoMVEquiv`, `PseudoMVEquiv.refl`, `PseudoMVEquiv.symm`,
  `PseudoMVEquiv.trans`, `PseudoMVEquiv.toOrderIso`, `PseudoMVEquiv.ofBijective`: isomorphism
  typeclass and bundled pseudo MV-algebra equivalences.
- `PseudoMVSubalgebra`, `PseudoMVSubalgebra.instCompleteLattice`, `PseudoMVSubalgebra.closure`,
  `PseudoMVSubalgebra.gi`, `PseudoMVSubalgebra.comap`, `PseudoMVSubalgebra.map`,
  `PseudoMVSubalgebra.instPseudoMVAlgebraSubtype`, `PseudoMVSubalgebra.subtypeHom`,
  `PseudoMVHom.range`, `PseudoMVHom.rangeRestrict`: subalgebras, Galois-insertion closure,
  functorial images and preimages, subtype algebra structure, and range subalgebra.
- `Prod.instPseudoMVAlgebraProd`, `Pi.instPseudoMVAlgebraPi`, `PseudoMVHom.fst`,
  `PseudoMVHom.snd`, `PseudoMVHom.prod`, `PseudoMVHom.prodEquiv`, `PseudoMVHom.proj`,
  `PseudoMVHom.pi`, `PseudoMVHom.piEquiv`: binary and dependent product pseudo MV-algebras and
  universal pairing equivalences.

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots I. Strict Square Roots*, arXiv:2306.04623 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section PseudoMVHomClass

/-- `PseudoMVHomClass F M N` asserts that `F` is a type of pseudo MV-algebra homomorphisms
`M → N`, preserving `0`, `+`, `pNegL`, and `pNegR`. -/
class PseudoMVHomClass (F : Type*) (M N : outParam Type*) [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    [FunLike F M N] : Prop extends AddMonoidHomClass F M N where
  /-- Preservation of left negation `pNegL`. -/
  map_pNegL : ∀ (f : F) (x : M), f (pNegL x) = pNegL (f x)
  /-- Preservation of right negation `pNegR`. -/
  map_pNegR : ∀ (f : F) (x : M), f (pNegR x) = pNegR (f x)

end PseudoMVHomClass

section PseudoMVHomClassLemmas

variable {F M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
  [FunLike F M N] [PseudoMVHomClass F M N]

/-- Any `PseudoMVHomClass` morphism preserves `pNegL`. -/
@[simp, grind =]
theorem map_pNegL (f : F) (x : M) : f (pNegL x) = pNegL (f x) :=
  PseudoMVHomClass.map_pNegL f x

/-- Any `PseudoMVHomClass` morphism preserves `pNegR`. -/
@[simp, grind =]
theorem map_pNegR (f : F) (x : M) : f (pNegR x) = pNegR (f x) :=
  PseudoMVHomClass.map_pNegR f x

namespace PseudoMVHomClass

/-- Every `PseudoMVHomClass` morphism preserves `1 = 0^-`. -/
instance (priority := 100) toOneHomClass : OneHomClass F M N where
  map_one f := by
    rw [← PseudoMVAlgebra.pNegL_zero, map_pNegL, map_zero, PseudoMVAlgebra.pNegL_zero]

end PseudoMVHomClass

/-- Any `PseudoMVHomClass` morphism preserves `pMul`. -/
@[simp, grind =]
theorem map_pMul (f : F) (x y : M) : f (pMul x y) = pMul (f x) (f y) := by
  rw [PseudoMVAlgebra.pMul_def, map_pNegR, map_add, map_pNegL, map_pNegL,
    PseudoMVAlgebra.pMul_def]

/-- Any `PseudoMVHomClass` morphism preserves `pImpL`. -/
@[simp, grind =]
theorem map_pImpL (f : F) (x y : M) : f (pImpL x y) = pImpL (f x) (f y) := by
  rw [PseudoMVAlgebra.pImpL_def, map_add, map_pNegL, PseudoMVAlgebra.pImpL_def]

/-- Any `PseudoMVHomClass` morphism preserves `pImpR`. -/
@[simp, grind =]
theorem map_pImpR (f : F) (x y : M) : f (pImpR x y) = pImpR (f x) (f y) := by
  rw [PseudoMVAlgebra.pImpR_def, map_add, map_pNegR, PseudoMVAlgebra.pImpR_def]

/-- Any `PseudoMVHomClass` morphism preserves `pSubL`. -/
@[simp, grind =]
theorem map_pSubL (f : F) (x y : M) : f (pSubL x y) = pSubL (f x) (f y) := by
  rw [PseudoMVAlgebra.pSubL_def, map_pMul, map_pNegL, PseudoMVAlgebra.pSubL_def]

/-- Any `PseudoMVHomClass` morphism preserves `pSubR`. -/
@[simp, grind =]
theorem map_pSubR (f : F) (x y : M) : f (pSubR x y) = pSubR (f x) (f y) := by
  rw [PseudoMVAlgebra.pSubR_def, map_pMul, map_pNegR, PseudoMVAlgebra.pSubR_def]

/-- Any `PseudoMVHomClass` morphism preserves `pPow`. -/
@[simp, grind =]
theorem map_pPow (f : F) (x : M) (n : ℕ) : f (pPow x n) = pPow (f x) n := by
  induction n with
  | zero => exact map_one f
  | succ n ih => rw [PseudoMVAlgebra.pPow_succ, map_pMul, ih, PseudoMVAlgebra.pPow_succ]

namespace PseudoMVHomClass

/-- Every `PseudoMVHomClass` morphism preserves lattice joins `⊔` and meets `⊓`. -/
instance (priority := 100) toLatticeHomClass : LatticeHomClass F M N where
  map_sup f x y := by
    rw [PseudoMVAlgebra.sup_eq_add_pMul_pNegR, map_add, map_pMul, map_pNegR,
      PseudoMVAlgebra.sup_eq_add_pMul_pNegR]
  map_inf f x y := by
    rw [PseudoMVAlgebra.inf_eq_pMul_pNegL_add, map_pMul, map_add, map_pNegL,
      PseudoMVAlgebra.inf_eq_pMul_pNegL_add]

/-- Every `PseudoMVHomClass` morphism preserves `⊤` and `⊥`. -/
instance (priority := 100) toBoundedOrderHomClass :
    BoundedOrderHomClass F M N where
  map_top f := by rw [PseudoMVAlgebra.top_eq_one, PseudoMVAlgebra.top_eq_one]; exact map_one f
  map_bot f := by rw [PseudoMVAlgebra.bot_eq_zero, PseudoMVAlgebra.bot_eq_zero]; exact map_zero f

/-- Every `PseudoMVHomClass` morphism is monotone. -/
theorem monotone (f : F) : Monotone f :=
  OrderHomClass.mono f

end PseudoMVHomClass

/-- Homomorphisms preserve `IsPartialAddDefined`. -/
theorem PseudoMVAlgebra.IsPartialAddDefined.map {x y : M} (h : IsPartialAddDefined x y) (f : F) :
    IsPartialAddDefined (f x) (f y) := by
  rw [PseudoMVAlgebra.isPartialAddDefined_iff, ← map_pMul, h, map_zero]

/-- Homomorphisms preserve `IsPartialNSMulDefined`. -/
theorem PseudoMVAlgebra.IsPartialNSMulDefined.map {n : ℕ} {x : M}
    (h : IsPartialNSMulDefined n x) (f : F) : IsPartialNSMulDefined n (f x) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [PseudoMVAlgebra.isPartialNSMulDefined_succ] at h ⊢
    refine ⟨ih h.1, ?_⟩
    rw [← map_nsmul]
    exact h.2.map f

end PseudoMVHomClassLemmas

section PseudoMVHomBasic

/-- Bundled homomorphism of pseudo MV-algebras `φ : PseudoMVHom M N`, preserving `0`, `+`,
`pNegL`, and `pNegR`. -/
structure PseudoMVHom (M N : Type*) [PseudoMVAlgebra M] [PseudoMVAlgebra N] extends M →+ N where
  /-- Preservation of left negation `pNegL`. -/
  map_pNegL' : ∀ x : M, toFun (pNegL x) = pNegL (toFun x)
  /-- Preservation of right negation `pNegR`. -/
  map_pNegR' : ∀ x : M, toFun (pNegR x) = pNegR (toFun x)

namespace PseudoMVHom

variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/- `PseudoMVHom` is a fresh bundled morphism structure, so registering `FunLike`,
`AddMonoidHomClass`, `PseudoMVHomClass`, and `OrderHomClass` globally is diamond-free. -/
/-- `FunLike` instance for `PseudoMVHom`. -/
instance instFunLike : FunLike (PseudoMVHom M N) M N where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` instance for `PseudoMVHom`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (PseudoMVHom M N) M N where
  map_add φ := φ.map_add'
  map_zero φ := φ.map_zero'

/-- `PseudoMVHomClass` instance for `PseudoMVHom`. -/
instance instPseudoMVHomClass : PseudoMVHomClass (PseudoMVHom M N) M N where
  map_pNegL φ := φ.map_pNegL'
  map_pNegR φ := φ.map_pNegR'

/-- `OrderHomClass` instance for `PseudoMVHom`. -/
instance instOrderHomClass : OrderHomClass (PseudoMVHom M N) M N :=
  SupHomClass.toOrderHomClass

/-- Extensionality for `PseudoMVHom`. -/
@[ext]
lemma ext {φ ψ : PseudoMVHom M N} (h : ∀ x : M, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Evaluating `PseudoMVHom.mk f hL hR` at `x` yields `f x`. -/
@[simp, grind =]
lemma mk_apply (f : M →+ N) (hL : ∀ x : M, f (pNegL x) = pNegL (f x))
    (hR : ∀ x : M, f (pNegR x) = pNegR (f x)) (x : M) : (mk f hL hR) x = f x := rfl

/-- Construct a `PseudoMVHom M N` from an `AddMonoidHom` preserving `pNegL` (preservation of
`pNegR` follows automatically from `pNegL (pNegR x) = x`). -/
def ofMapPNegL (f : M →+ N) (hL : ∀ x : M, f (pNegL x) = pNegL (f x)) : PseudoMVHom M N where
  toAddMonoidHom := f
  map_pNegL' := hL
  map_pNegR' x := by
    have h := hL (pNegR x)
    rw [PseudoMVAlgebra.pNegL_pNegR_eq] at h
    exact ((congr_arg pNegR h).trans (PseudoMVAlgebra.pNegR_pNegL_eq _)).symm

/-- Evaluating `ofMapPNegL f hL` at `x` yields `f x`. -/
@[simp, grind =]
lemma ofMapPNegL_apply (f : M →+ N) (hL : ∀ x : M, f (pNegL x) = pNegL (f x)) (x : M) :
    ofMapPNegL f hL x = f x := rfl

/-- The underlying function of `ofMapPNegL f hL` is `f`. -/
lemma ofMapPNegL_def (f : M →+ N) (hL : ∀ x : M, f (pNegL x) = pNegL (f x)) :
    ⇑(ofMapPNegL f hL) = f := rfl

/-- Construct a `PseudoMVHom M N` from an `AddMonoidHom` preserving `pNegR` (preservation of
`pNegL` follows automatically from `pNegR (pNegL x) = x`). -/
def ofMapPNegR (f : M →+ N) (hR : ∀ x : M, f (pNegR x) = pNegR (f x)) : PseudoMVHom M N where
  toAddMonoidHom := f
  map_pNegL' x := by
    have h := hR (pNegL x)
    rw [PseudoMVAlgebra.pNegR_pNegL_eq] at h
    exact ((congr_arg pNegL h).trans (PseudoMVAlgebra.pNegL_pNegR_eq _)).symm
  map_pNegR' := hR

/-- Evaluating `ofMapPNegR f hR` at `x` yields `f x`. -/
@[simp, grind =]
lemma ofMapPNegR_apply (f : M →+ N) (hR : ∀ x : M, f (pNegR x) = pNegR (f x)) (x : M) :
    ofMapPNegR f hR x = f x := rfl

/-- The underlying function of `ofMapPNegR f hR` is `f`. -/
lemma ofMapPNegR_def (f : M →+ N) (hR : ∀ x : M, f (pNegR x) = pNegR (f x)) :
    ⇑(ofMapPNegR f hR) = f := rfl

variable (M) in
/-- Identity pseudo MV-algebra homomorphism on `M`. -/
def id : PseudoMVHom M M where
  toAddMonoidHom := AddMonoidHom.id M
  map_pNegL' _ := rfl
  map_pNegR' _ := rfl

/-- Evaluating `PseudoMVHom.id M` at `x` yields `x`. -/
@[simp, grind =] lemma id_apply (x : M) : PseudoMVHom.id M x = x := rfl

/-- The underlying function of `PseudoMVHom.id M` is `_root_.id`. -/
lemma id_def : ⇑(PseudoMVHom.id M) = _root_.id := rfl

/-- A constant zero `PseudoMVHom M N` exists if and only if `Subsingleton N` holds. -/
theorem zero_map_iff_subsingleton :
    (∃ φ : PseudoMVHom M N, ∀ x : M, φ x = 0) ↔ Subsingleton N :=
  ⟨fun ⟨φ, hφ⟩ ↦ PseudoMVAlgebra.subsingleton_iff_one_eq_zero.mpr ((map_one φ).symm.trans (hφ 1)),
    fun _ ↦ ⟨⟨⟨⟨fun _ ↦ 0, rfl⟩, fun _ _ ↦ (add_zero 0).symm⟩,
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩, fun _ ↦ rfl⟩⟩

/-- Composition of pseudo MV-algebra homomorphisms. -/
def comp {P : Type*} [PseudoMVAlgebra P] (ψ : PseudoMVHom N P) (φ : PseudoMVHom M N) :
    PseudoMVHom M P where
  toFun x := ψ (φ x)
  map_zero' := by simp
  map_add' x y := by simp
  map_pNegL' x := by simp
  map_pNegR' x := by simp

/-- Evaluating `ψ.comp φ` at `x` yields `ψ (φ x)`. -/
@[simp, grind =]
lemma comp_apply {P : Type*} [PseudoMVAlgebra P] (ψ : PseudoMVHom N P) (φ : PseudoMVHom M N)
    (x : M) : (ψ.comp φ) x = ψ (φ x) := rfl

/-- The underlying function of `ψ.comp φ` is `ψ ∘ φ`. -/
lemma comp_def {P : Type*} [PseudoMVAlgebra P] (ψ : PseudoMVHom N P) (φ : PseudoMVHom M N) :
    ⇑(ψ.comp φ) = ψ ∘ φ := rfl

/-- Composing on the left with `PseudoMVHom.id N` is the identity. -/
@[simp] lemma id_comp (φ : PseudoMVHom M N) : (PseudoMVHom.id N).comp φ = φ := ext fun _ ↦ rfl

/-- Composing on the right with `PseudoMVHom.id M` is the identity. -/
@[simp] lemma comp_id (φ : PseudoMVHom M N) : φ.comp (PseudoMVHom.id M) = φ := ext fun _ ↦ rfl

/-- Composition of `PseudoMVHom` morphisms is associative. -/
lemma comp_assoc {P Q : Type*} [PseudoMVAlgebra P] [PseudoMVAlgebra Q] (χ : PseudoMVHom P Q)
    (ψ : PseudoMVHom N P) (φ : PseudoMVHom M N) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

end PseudoMVHom

end PseudoMVHomBasic

section PseudoMVEquivClass

/-- `PseudoMVEquivClass F M N` asserts that `F` is a type of pseudo MV-algebra isomorphisms
`M ≃ N`, preserving `+`, `pNegL`, and `pNegR`. -/
class PseudoMVEquivClass (F : Type*) (M N : outParam Type*) [PseudoMVAlgebra M]
    [PseudoMVAlgebra N] [EquivLike F M N] : Prop extends AddEquivClass F M N where
  /-- Preservation of left negation `pNegL`. -/
  map_pNegL : ∀ (f : F) (x : M), f (pNegL x) = pNegL (f x)
  /-- Preservation of right negation `pNegR`. -/
  map_pNegR : ∀ (f : F) (x : M), f (pNegR x) = pNegR (f x)

end PseudoMVEquivClass

section PseudoMVEquivClassLemmas

variable {F M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
  [EquivLike F M N] [PseudoMVEquivClass F M N]

namespace PseudoMVEquivClass

/-- Every `PseudoMVEquivClass` equivalence is a `PseudoMVHomClass` homomorphism. -/
instance (priority := 100) toPseudoMVHomClass : PseudoMVHomClass F M N where
  map_pNegL := PseudoMVEquivClass.map_pNegL
  map_pNegR := PseudoMVEquivClass.map_pNegR

/-- Every `PseudoMVEquivClass` equivalence is an order isomorphism (`OrderIsoClass`). -/
instance (priority := 100) toOrderIsoClass : OrderIsoClass F M N where
  map_le_map_iff f {_ _} := by
    rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one, PseudoMVAlgebra.le_iff_pNegL_add_eq_one,
      ← map_pNegL, ← map_add, ← map_one f, (EquivLike.injective f).eq_iff]

end PseudoMVEquivClass

end PseudoMVEquivClassLemmas

section PseudoMVEquivBasic

/-- Bundled isomorphism of pseudo MV-algebras `e : PseudoMVEquiv M N`. -/
structure PseudoMVEquiv (M N : Type*) [PseudoMVAlgebra M] [PseudoMVAlgebra N] extends M ≃+ N where
  /-- Preservation of left negation `pNegL`. -/
  map_pNegL' : ∀ x : M, toFun (pNegL x) = pNegL (toFun x)
  /-- Preservation of right negation `pNegR`. -/
  map_pNegR' : ∀ x : M, toFun (pNegR x) = pNegR (toFun x)

namespace PseudoMVEquiv

variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/- `PseudoMVEquiv` is a fresh bundled equivalence structure, so registering `EquivLike`,
`AddEquivClass`, `PseudoMVEquivClass`, `PseudoMVHomClass`, and `OrderIsoClass` globally is
diamond-free. -/
/-- `EquivLike` instance for `PseudoMVEquiv`. -/
instance instEquivLike : EquivLike (PseudoMVEquiv M N) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `AddEquivClass` instance for `PseudoMVEquiv`. -/
instance instAddEquivClass : AddEquivClass (PseudoMVEquiv M N) M N where
  map_add e := e.map_add'

/-- `PseudoMVEquivClass` instance for `PseudoMVEquiv`. -/
instance instPseudoMVEquivClass : PseudoMVEquivClass (PseudoMVEquiv M N) M N where
  map_pNegL e := e.map_pNegL'
  map_pNegR e := e.map_pNegR'

/-- `PseudoMVHomClass` instance for `PseudoMVEquiv`. -/
instance instPseudoMVHomClass : PseudoMVHomClass (PseudoMVEquiv M N) M N where
  map_pNegL e := e.map_pNegL'
  map_pNegR e := e.map_pNegR'

/-- `OrderIsoClass` instance for `PseudoMVEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (PseudoMVEquiv M N) M N :=
  PseudoMVEquivClass.toOrderIsoClass

/-- Extensionality for `PseudoMVEquiv`. -/
@[ext]
lemma ext {e₁ e₂ : PseudoMVEquiv M N} (h : ∀ x : M, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `PseudoMVHom` of a `PseudoMVEquiv`. -/
def toPseudoMVHom (e : PseudoMVEquiv M N) : PseudoMVHom M N where
  toAddMonoidHom := e.toAddEquiv.toAddMonoidHom
  map_pNegL' := e.map_pNegL'
  map_pNegR' := e.map_pNegR'

/-- Evaluating `e.toPseudoMVHom` at `x` yields `e x`. -/
@[simp, grind =] lemma toPseudoMVHom_apply (e : PseudoMVEquiv M N) (x : M) :
    e.toPseudoMVHom x = e x := rfl

/-- The underlying function of `e.toPseudoMVHom` is `⇑e`. -/
lemma toPseudoMVHom_def (e : PseudoMVEquiv M N) : ⇑e.toPseudoMVHom = ⇑e := rfl

variable (M) in
/-- Identity pseudo MV-algebra isomorphism on `M`. -/
@[refl]
def refl : PseudoMVEquiv M M where
  toAddEquiv := AddEquiv.refl M
  map_pNegL' _ := rfl
  map_pNegR' _ := rfl

/-- Evaluating `PseudoMVEquiv.refl M` at `x` yields `x`. -/
@[simp, grind =] lemma refl_apply (x : M) : PseudoMVEquiv.refl M x = x := rfl

/-- The underlying function of `PseudoMVEquiv.refl M` is `_root_.id`. -/
lemma refl_def : ⇑(PseudoMVEquiv.refl M) = _root_.id := rfl

/-- Inverse of a pseudo MV-algebra isomorphism. -/
@[symm]
def symm (e : PseudoMVEquiv M N) : PseudoMVEquiv N M where
  toAddEquiv := e.toAddEquiv.symm
  map_pNegL' y := e.toAddEquiv.injective <|
    (e.right_inv (pNegL y)).trans ((e.map_pNegL' _).trans (congr_arg pNegL (e.right_inv y))).symm
  map_pNegR' y := e.toAddEquiv.injective <|
    (e.right_inv (pNegR y)).trans ((e.map_pNegR' _).trans (congr_arg pNegR (e.right_inv y))).symm

/-- Left inverse cancellation `e.symm (e x) = x`. -/
@[simp, grind =] lemma symm_apply_apply (e : PseudoMVEquiv M N) (x : M) :
    e.symm (e x) = x := e.left_inv x

/-- Right inverse cancellation `e (e.symm y) = y`. -/
@[simp, grind =] lemma apply_symm_apply (e : PseudoMVEquiv M N) (y : N) :
    e (e.symm y) = y := e.right_inv y

/-- Applying `symm` twice returns the original isomorphism. -/
@[simp] lemma symm_symm (e : PseudoMVEquiv M N) : e.symm.symm = e := ext fun _ ↦ rfl

/-- The underlying function of `e.symm` is `e.invFun`. -/
lemma symm_def (e : PseudoMVEquiv M N) : ⇑e.symm = e.invFun := rfl

/-- Composition of pseudo MV-algebra isomorphisms. -/
@[trans]
def trans {P : Type*} [PseudoMVAlgebra P] (e₁ : PseudoMVEquiv M N) (e₂ : PseudoMVEquiv N P) :
    PseudoMVEquiv M P where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_pNegL' x := (congr_arg e₂.toFun (e₁.map_pNegL' x)).trans (e₂.map_pNegL' (e₁.toFun x))
  map_pNegR' x := (congr_arg e₂.toFun (e₁.map_pNegR' x)).trans (e₂.map_pNegR' (e₁.toFun x))

/-- Evaluating `e₁.trans e₂` at `x` yields `e₂ (e₁ x)`. -/
@[simp, grind =]
lemma trans_apply {P : Type*} [PseudoMVAlgebra P] (e₁ : PseudoMVEquiv M N)
    (e₂ : PseudoMVEquiv N P) (x : M) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- The underlying function of `e₁.trans e₂` is `e₂ ∘ e₁`. -/
lemma trans_def {P : Type*} [PseudoMVAlgebra P] (e₁ : PseudoMVEquiv M N)
    (e₂ : PseudoMVEquiv N P) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- A pseudo MV-algebra isomorphism preserves and reflects `≤`. -/
lemma map_le_map_iff (e : PseudoMVEquiv M N) {x y : M} : e x ≤ e y ↔ x ≤ y :=
  OrderIsoClass.map_le_map_iff e

/-- Canonical order isomorphism `M ≃o N` induced by `e : PseudoMVEquiv M N`. -/
def toOrderIso (e : PseudoMVEquiv M N) : M ≃o N where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_le_map_iff

/-- Evaluating `e.toOrderIso` at `x` yields `e x`. -/
@[simp, grind =] lemma toOrderIso_apply (e : PseudoMVEquiv M N) (x : M) :
    e.toOrderIso x = e x := rfl

/-- Evaluating `e.toOrderIso.symm` at `y` yields `e.symm y`. -/
@[simp, grind =] lemma toOrderIso_symm_apply (e : PseudoMVEquiv M N) (y : N) :
    e.toOrderIso.symm y = e.symm y := rfl

/-- The underlying function of `e.toOrderIso` is `⇑e`. -/
lemma toOrderIso_def (e : PseudoMVEquiv M N) : ⇑e.toOrderIso = ⇑e := rfl

/-- Construct a `PseudoMVEquiv` from a bijective `PseudoMVHom`. -/
noncomputable def ofBijective (φ : PseudoMVHom M N) (hφ : Function.Bijective φ) :
    PseudoMVEquiv M N where
  toAddEquiv := AddEquiv.ofBijective φ.toAddMonoidHom hφ
  map_pNegL' := map_pNegL φ
  map_pNegR' := map_pNegR φ

/-- Evaluating `ofBijective φ hφ` at `x` yields `φ x`. -/
@[simp, grind =]
lemma ofBijective_apply (φ : PseudoMVHom M N) (hφ : Function.Bijective φ) (x : M) :
    ofBijective φ hφ x = φ x := rfl

/-- The underlying function of `ofBijective φ hφ` is `⇑φ`. -/
lemma ofBijective_def (φ : PseudoMVHom M N) (hφ : Function.Bijective φ) :
    ⇑(ofBijective φ hφ) = ⇑φ := rfl

/-- Left inverse cancellation for `ofBijective φ hφ`. -/
@[simp]
lemma ofBijective_symm_apply_apply (φ : PseudoMVHom M N) (hφ : Function.Bijective φ) (x : M) :
    (ofBijective φ hφ).symm (φ x) = x :=
  (ofBijective φ hφ).symm_apply_apply x

/-- Right inverse cancellation for `ofBijective φ hφ`. -/
@[simp]
lemma apply_ofBijective_symm_apply (φ : PseudoMVHom M N) (hφ : Function.Bijective φ) (y : N) :
    φ ((ofBijective φ hφ).symm y) = y :=
  (ofBijective φ hφ).apply_symm_apply y

/-- Pseudo MV-algebra isomorphisms preserve and reflect `IsPartialAddDefined`. -/
@[grind =]
theorem isPartialAddDefined_map_iff (e : PseudoMVEquiv M N) (x y : M) :
    IsPartialAddDefined (e x) (e y) ↔ IsPartialAddDefined x y := by
  rw [PseudoMVAlgebra.isPartialAddDefined_iff, PseudoMVAlgebra.isPartialAddDefined_iff,
    ← map_pMul, ← map_zero e, (EquivLike.injective e).eq_iff]

/-- Pseudo MV-algebra isomorphisms preserve and reflect `IsPartialNSMulDefined`. -/
@[simp, grind =]
theorem isPartialNSMulDefined_map_iff (e : PseudoMVEquiv M N) (n : ℕ) (x : M) :
    IsPartialNSMulDefined n (e x) ↔ IsPartialNSMulDefined n x :=
  ⟨fun h ↦ by simpa using h.map e.symm, fun h ↦ h.map e⟩

/-- Pseudo MV-algebra isomorphisms preserve and reflect symmetry. -/
theorem isSymmetricPseudoMV_iff (e : PseudoMVEquiv M N) :
    IsSymmetricPseudoMV M ↔ IsSymmetricPseudoMV N := by
  rw [PseudoMVAlgebra.isSymmetricPseudoMV_iff, PseudoMVAlgebra.isSymmetricPseudoMV_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ EquivLike.injective e ?_⟩
  · rw [← e.apply_symm_apply y, ← map_pNegL, ← map_pNegR, h]
  · rw [map_pNegL, map_pNegR, h]

end PseudoMVEquiv

end PseudoMVEquivBasic

section PseudoMVSubalgebraBasic

/-- A subalgebra of a pseudo MV-algebra `M` is an additive submonoid of `M` closed under both
`pNegL` and `pNegR`. -/
structure PseudoMVSubalgebra (M : Type*) [PseudoMVAlgebra M] extends AddSubmonoid M where
  /-- Closure under left negation `pNegL`. -/
  pNegL_mem' : ∀ {x : M}, x ∈ carrier → pNegL x ∈ carrier
  /-- Closure under right negation `pNegR`. -/
  pNegR_mem' : ∀ {x : M}, x ∈ carrier → pNegR x ∈ carrier

namespace PseudoMVSubalgebra

variable {M : Type*} [PseudoMVAlgebra M]

/- `PseudoMVSubalgebra M` is a fresh bundled subobject structure, so registering `SetLike`,
`AddSubmonoidClass`, and `PartialOrder` globally is diamond-free. -/
/-- `SetLike` instance for `PseudoMVSubalgebra M`. -/
instance instSetLike : SetLike (PseudoMVSubalgebra M) M where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr; exact SetLike.coe_injective h

/-- `AddSubmonoidClass` instance for `PseudoMVSubalgebra M`. -/
instance instAddSubmonoidClass : AddSubmonoidClass (PseudoMVSubalgebra M) M where
  add_mem {S} := S.add_mem'
  zero_mem {S} := S.zero_mem'

/-- Inclusion partial order on `PseudoMVSubalgebra M`. -/
instance instPartialOrder : PartialOrder (PseudoMVSubalgebra M) :=
  PartialOrder.ofSetLike (PseudoMVSubalgebra M)

/-- Extensionality for `PseudoMVSubalgebra M`. -/
@[ext]
lemma ext {S₁ S₂ : PseudoMVSubalgebra M} (h : ∀ x : M, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- A pseudo MV-subalgebra `S` of `M` is closed under left negation `pNegL`. -/
lemma pNegL_mem (S : PseudoMVSubalgebra M) {x : M} (hx : x ∈ S) : pNegL x ∈ S :=
  S.pNegL_mem' hx

/-- A pseudo MV-subalgebra `S` of `M` is closed under right negation `pNegR`. -/
lemma pNegR_mem (S : PseudoMVSubalgebra M) {x : M} (hx : x ∈ S) : pNegR x ∈ S :=
  S.pNegR_mem' hx

/-- Every pseudo MV-subalgebra `S` of `M` contains the top element `1`. -/
lemma one_mem (S : PseudoMVSubalgebra M) : (1 : M) ∈ S :=
  PseudoMVAlgebra.pNegL_zero (M := M) ▸ S.pNegL_mem (zero_mem S)

/-- A pseudo MV-subalgebra `S` of `M` is closed under strong conjunction `pMul`. -/
lemma pMul_mem (S : PseudoMVSubalgebra M) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    pMul x y ∈ S :=
  S.pNegR_mem (add_mem (S.pNegL_mem hy) (S.pNegL_mem hx))

/-- A pseudo MV-subalgebra `S` of `M` is closed under left implication `pImpL`. -/
lemma pImpL_mem (S : PseudoMVSubalgebra M) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    pImpL x y ∈ S :=
  add_mem (S.pNegL_mem hx) hy

/-- A pseudo MV-subalgebra `S` of `M` is closed under right implication `pImpR`. -/
lemma pImpR_mem (S : PseudoMVSubalgebra M) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    pImpR x y ∈ S :=
  add_mem hy (S.pNegR_mem hx)

/-- A pseudo MV-subalgebra `S` of `M` is closed under left truncated subtraction `pSubL`. -/
lemma pSubL_mem (S : PseudoMVSubalgebra M) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    pSubL x y ∈ S :=
  S.pMul_mem hx (S.pNegL_mem hy)

/-- A pseudo MV-subalgebra `S` of `M` is closed under right truncated subtraction `pSubR`. -/
lemma pSubR_mem (S : PseudoMVSubalgebra M) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    pSubR x y ∈ S :=
  S.pMul_mem (S.pNegR_mem hy) hx

/-- A pseudo MV-subalgebra `S` of `M` is closed under iterated multiplicative powers `pPow`. -/
lemma pPow_mem (S : PseudoMVSubalgebra M) {x : M} (hx : x ∈ S) (n : ℕ) : pPow x n ∈ S := by
  induction n with
  | zero => exact S.one_mem
  | succ n ih => exact S.pMul_mem ih hx

/-- A pseudo MV-subalgebra `S` of `M` is closed under finite joins `⊔`. -/
lemma sup_mem (S : PseudoMVSubalgebra M) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    x ⊔ y ∈ S :=
  PseudoMVAlgebra.sup_eq_add_pMul_pNegR x y ▸ add_mem hx (S.pMul_mem (S.pNegR_mem hx) hy)

/-- A pseudo MV-subalgebra `S` of `M` is closed under finite meets `⊓`. -/
lemma inf_mem (S : PseudoMVSubalgebra M) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    x ⊓ y ∈ S :=
  PseudoMVAlgebra.inf_eq_pMul_pNegL_add x y ▸ S.pMul_mem hx (add_mem (S.pNegL_mem hx) hy)

/-- Arbitrary infimum of a set of `PseudoMVSubalgebra`s. -/
instance instInfSet : InfSet (PseudoMVSubalgebra M) where
  sInf s :=
    { carrier := ⋂ S ∈ s, (S : Set M)
      zero_mem' := Set.mem_iInter₂.mpr fun S _ ↦ zero_mem S
      add_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun S hS ↦
        add_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      pNegL_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.pNegL_mem (Set.mem_iInter₂.mp hx S hS)
      pNegR_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.pNegR_mem (Set.mem_iInter₂.mp hx S hS) }

/-- Membership characterization for `sInf s` of pseudo MV-subalgebras. -/
@[simp]
lemma mem_sInf {s : Set (PseudoMVSubalgebra M)} {x : M} : x ∈ sInf s ↔ ∀ S ∈ s, x ∈ S :=
  Set.mem_iInter₂

/-- Carrier set of `sInf s` is the indexed intersection of the carriers. -/
@[simp, norm_cast]
lemma coe_sInf (s : Set (PseudoMVSubalgebra M)) :
    ((sInf s : PseudoMVSubalgebra M) : Set M) = ⋂ S ∈ s, (S : Set M) := rfl

/-- Arbitrary supremum of a set of `PseudoMVSubalgebra`s. -/
instance instSupSet : SupSet (PseudoMVSubalgebra M) where
  sSup s := sInf {T : PseudoMVSubalgebra M | ∀ S ∈ s, S ≤ T}

/-- Complete lattice structure on `PseudoMVSubalgebra M` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (PseudoMVSubalgebra M) where
  sup S₁ S₂ := sInf {T : PseudoMVSubalgebra M | S₁ ≤ T ∧ S₂ ≤ T}
  inf S₁ S₂ :=
    { carrier := S₁ ∩ S₂
      zero_mem' := ⟨zero_mem S₁, zero_mem S₂⟩
      add_mem' := fun hx hy ↦ ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
      pNegL_mem' := fun hx ↦ ⟨S₁.pNegL_mem hx.1, S₂.pNegL_mem hx.2⟩
      pNegR_mem' := fun hx ↦ ⟨S₁.pNegR_mem hx.1, S₂.pNegR_mem hx.2⟩ }
  sSup := sSup
  sInf := sInf
  top :=
    { carrier := Set.univ
      zero_mem' := trivial
      add_mem' := fun _ _ ↦ trivial
      pNegL_mem' := fun _ ↦ trivial
      pNegR_mem' := fun _ ↦ trivial }
  bot := sInf Set.univ
  le_sup_left _ _ _ hx := mem_sInf.mpr fun _ hT ↦ hT.1 hx
  le_sup_right _ _ _ hx := mem_sInf.mpr fun _ hT ↦ hT.2 hx
  sup_le _ _ T h₁ h₂ _ hx := mem_sInf.mp hx T ⟨h₁, h₂⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  le_top _ _ _ := trivial
  bot_le S _ hx := mem_sInf.mp hx S trivial
  isLUB_sSup _ :=
    ⟨fun S hS _ hx ↦ mem_sInf.mpr fun _ hT ↦ hT S hS hx,
      fun T hT _ hx ↦ mem_sInf.mp hx T hT⟩
  isGLB_sInf _ :=
    ⟨fun S hS _ hx ↦ mem_sInf.mp hx S hS,
      fun _ hT _ hx ↦ mem_sInf.mpr fun _ hS ↦ hT hS hx⟩

/-- Every element of `M` belongs to the top subalgebra `⊤`. -/
@[simp] lemma mem_top (x : M) : x ∈ (⊤ : PseudoMVSubalgebra M) := trivial

/-- Carrier set of `⊤ : PseudoMVSubalgebra M` is `Set.univ`. -/
@[simp, norm_cast] lemma coe_top : ((⊤ : PseudoMVSubalgebra M) : Set M) = Set.univ := rfl

/-- Membership characterization for the meet `S₁ ⊓ S₂` of pseudo MV-subalgebras. -/
@[simp] lemma mem_inf {S₁ S₂ : PseudoMVSubalgebra M} {x : M} :
    x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

/-- Carrier set of `S₁ ⊓ S₂` is the intersection of their carriers. -/
@[simp, norm_cast] lemma coe_inf (S₁ S₂ : PseudoMVSubalgebra M) :
    ((S₁ ⊓ S₂ : PseudoMVSubalgebra M) : Set M) = (S₁ : Set M) ∩ (S₂ : Set M) := rfl

/-- The `PseudoMVSubalgebra` generated by `s : Set M`. -/
def closure (s : Set M) : PseudoMVSubalgebra M :=
  sInf {S : PseudoMVSubalgebra M | s ⊆ S}

/-- Definitional formula for `PseudoMVSubalgebra.closure`. -/
lemma closure_def (s : Set M) : closure s = sInf {S : PseudoMVSubalgebra M | s ⊆ S} := rfl

/-- Membership characterization for `PseudoMVSubalgebra.closure s`. -/
lemma mem_closure_iff {s : Set M} {x : M} :
    x ∈ closure s ↔ ∀ S : PseudoMVSubalgebra M, s ⊆ S → x ∈ S :=
  mem_sInf

/-- Any generating set `s` is contained in `closure s`. -/
lemma subset_closure (s : Set M) : s ⊆ closure s :=
  fun _ hx ↦ mem_closure_iff.mpr fun _ hS ↦ hS hx

/-- Adjunction between `closure` and subset inclusion: `closure s ≤ S ↔ s ⊆ S`. -/
@[simp, grind =]
lemma closure_le {s : Set M} {S : PseudoMVSubalgebra M} : closure s ≤ S ↔ s ⊆ S :=
  ⟨fun h _ hx ↦ h (subset_closure s hx), fun h _ hx ↦ mem_closure_iff.mp hx S h⟩

/-- Galois insertion between `PseudoMVSubalgebra.closure` and coercion to `Set M`. -/
def gi : GaloisInsertion (closure : Set M → PseudoMVSubalgebra M) SetLike.coe :=
  GaloisInsertion.monotoneIntro (fun _ _ h ↦ h)
    (fun _ _ h ↦ closure_le.mpr (h.trans (subset_closure _)))
    subset_closure
    fun S ↦ le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure (S : Set M))

/-- The `choice` field of `PseudoMVSubalgebra.gi` evaluates to `closure`. -/
@[simp] lemma gi_choice_eq (s : Set M) (h) : (gi (M := M)).choice s h = closure s := rfl

/-- The subalgebra generated by the empty set is `⊥`. -/
@[simp] lemma closure_empty : closure (∅ : Set M) = ⊥ := gi.gc.l_bot

/-- The subalgebra generated by a subalgebra `S` is `S` itself. -/
@[simp] lemma closure_eq_self (S : PseudoMVSubalgebra M) : closure (S : Set M) = S := gi.l_u_eq S

/-- Induced `PseudoMVAlgebra` instance on the carrier subtype of `S : PseudoMVSubalgebra M`. -/
instance instPseudoMVAlgebraSubtype (S : PseudoMVSubalgebra M) : PseudoMVAlgebra S where
  toPartialOrder := Subtype.partialOrder _
  sup x y := ⟨x.val ⊔ y.val, S.sup_mem x.property y.property⟩
  le_sup_left x y := @le_sup_left M _ x.val y.val
  le_sup_right x y := @le_sup_right M _ x.val y.val
  sup_le _ _ _ hxz hyz := sup_le hxz hyz
  inf x y := ⟨x.val ⊓ y.val, S.inf_mem x.property y.property⟩
  inf_le_left x y := @inf_le_left M _ x.val y.val
  inf_le_right x y := @inf_le_right M _ x.val y.val
  le_inf _ _ _ hzx hzy := le_inf hzx hzy
  le_sup_inf x y z := @le_sup_inf M _ x.val y.val z.val
  top := ⟨1, S.one_mem⟩
  le_top x := PseudoMVAlgebra.le_one x.val
  bot := ⟨0, zero_mem S⟩
  bot_le x := PseudoMVAlgebra.zero_le x.val
  one := ⟨1, S.one_mem⟩
  pNegL x := ⟨pNegL x.val, S.pNegL_mem x.property⟩
  pNegR x := ⟨pNegR x.val, S.pNegR_mem x.property⟩
  add_one x := Subtype.ext (PseudoMVAlgebra.add_one_eq_one x.val)
  one_add x := Subtype.ext (PseudoMVAlgebra.one_add_eq_one x.val)
  pNegL_one := Subtype.ext PseudoMVAlgebra.pNegL_one_eq_zero
  pNegR_one := Subtype.ext PseudoMVAlgebra.pNegR_one_eq_zero
  pNegR_pNegL_add x y := Subtype.ext (PseudoMVAlgebra.pNegR_pNegL_add x.val y.val)
  lukasiewicz_sup_comm x y := Subtype.ext (PseudoMVAlgebra.lukasiewicz_sup_comm x.val y.val)
  lukasiewicz_sup_bridge x y := Subtype.ext (PseudoMVAlgebra.lukasiewicz_sup_bridge x.val y.val)
  lukasiewicz_inf x y := Subtype.ext (PseudoMVAlgebra.lukasiewicz_inf x.val y.val)
  pNegR_pNegL x := Subtype.ext (PseudoMVAlgebra.pNegR_pNegL_eq x.val)
  le_iff_pNegL_add_eq_one x y := by
    rw [Subtype.ext_iff]
    exact PseudoMVAlgebra.le_iff_pNegL_add_eq_one x.val y.val

/-- Coercion of `1 : S` to `M` is `1`. -/
@[simp, norm_cast] lemma coe_one (S : PseudoMVSubalgebra M) : ((1 : S) : M) = 1 := rfl

/-- Coercion of `pNegL x` from a subalgebra `S` to `M` is `pNegL (x : M)`. -/
@[simp, norm_cast] lemma coe_pNegL (S : PseudoMVSubalgebra M) (x : S) :
    ((pNegL x : S) : M) = pNegL (x : M) := rfl

/-- Coercion of `pNegR x` from a subalgebra `S` to `M` is `pNegR (x : M)`. -/
@[simp, norm_cast] lemma coe_pNegR (S : PseudoMVSubalgebra M) (x : S) :
    ((pNegR x : S) : M) = pNegR (x : M) := rfl

/-- Coercion of `pMul x y` from a subalgebra `S` to `M` is `pMul (x : M) (y : M)`. -/
@[simp, norm_cast] lemma coe_pMul (S : PseudoMVSubalgebra M) (x y : S) :
    ((pMul x y : S) : M) = pMul (x : M) (y : M) := rfl

/-- Coercion of `x ⊔ y` from a subalgebra `S` to `M` is `(x : M) ⊔ (y : M)`. -/
@[simp, norm_cast] lemma val_sup (S : PseudoMVSubalgebra M) (x y : S) :
    ((x ⊔ y : S) : M) = (x : M) ⊔ (y : M) := rfl

/-- Coercion of `x ⊓ y` from a subalgebra `S` to `M` is `(x : M) ⊓ (y : M)`. -/
@[simp, norm_cast] lemma val_inf (S : PseudoMVSubalgebra M) (x y : S) :
    ((x ⊓ y : S) : M) = (x : M) ⊓ (y : M) := rfl

/-- Canonical subtype inclusion `S → M` as a bundled `PseudoMVHom`. -/
def subtypeHom (S : PseudoMVSubalgebra M) : PseudoMVHom S M where
  toFun := Subtype.val
  map_zero' := rfl
  map_add' _ := fun _ ↦ rfl
  map_pNegL' _ := rfl
  map_pNegR' _ := rfl

/-- Evaluating `S.subtypeHom` at `x : S` yields `(x : M)`. -/
@[simp, grind =] lemma subtypeHom_apply (S : PseudoMVSubalgebra M) (x : S) :
    S.subtypeHom x = (x : M) := rfl

/-- The underlying function of `S.subtypeHom` is `Subtype.val`. -/
lemma subtypeHom_def (S : PseudoMVSubalgebra M) : ⇑S.subtypeHom = Subtype.val := rfl

/-- The canonical inclusion homomorphism `S.subtypeHom : PseudoMVHom S M` of a subalgebra `S` is
injective. -/
lemma subtypeHom_injective (S : PseudoMVSubalgebra M) : Function.Injective S.subtypeHom :=
  Subtype.val_injective

end PseudoMVSubalgebra

end PseudoMVSubalgebraBasic

section PseudoMVSubalgebraFunctorial

namespace PseudoMVSubalgebra

variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/-- Preimage of a `PseudoMVSubalgebra N` along `φ : PseudoMVHom M N`. -/
def comap (φ : PseudoMVHom M N) (T : PseudoMVSubalgebra N) : PseudoMVSubalgebra M where
  carrier := φ ⁻¹' T
  zero_mem' := by rw [Set.mem_preimage, map_zero]; exact zero_mem T
  add_mem' hx hy := by rw [Set.mem_preimage, map_add]; exact add_mem hx hy
  pNegL_mem' hx := by rw [Set.mem_preimage, map_pNegL]; exact T.pNegL_mem hx
  pNegR_mem' hx := by rw [Set.mem_preimage, map_pNegR]; exact T.pNegR_mem hx

/-- Membership characterization for `T.comap φ`. -/
@[simp, grind =]
lemma mem_comap {φ : PseudoMVHom M N} {T : PseudoMVSubalgebra N} {x : M} :
    x ∈ T.comap φ ↔ φ x ∈ T := Iff.rfl

/-- Carrier set of `T.comap φ` is `φ ⁻¹' T`. -/
lemma comap_def (φ : PseudoMVHom M N) (T : PseudoMVSubalgebra N) :
    (T.comap φ : Set M) = φ ⁻¹' T := rfl

/-- Preimage of a subalgebra along `PseudoMVHom.id M` is itself. -/
@[simp] lemma comap_id (S : PseudoMVSubalgebra M) : S.comap (PseudoMVHom.id M) = S := rfl

/-- Contravariant functoriality of `PseudoMVSubalgebra.comap` under homomorphism composition. -/
lemma comap_comp {P : Type*} [PseudoMVAlgebra P] (ψ : PseudoMVHom N P) (φ : PseudoMVHom M N)
    (T : PseudoMVSubalgebra P) : T.comap (ψ.comp φ) = (T.comap ψ).comap φ := rfl

/-- Image of a `PseudoMVSubalgebra M` along `φ : PseudoMVHom M N`. -/
def map (φ : PseudoMVHom M N) (S : PseudoMVSubalgebra M) : PseudoMVSubalgebra N where
  carrier := φ '' S
  zero_mem' := ⟨0, zero_mem S, map_zero φ⟩
  add_mem' := fun ⟨x, hx, ha⟩ ⟨y, hy, hb⟩ ↦ ⟨x + y, add_mem hx hy, ha ▸ hb ▸ map_add φ x y⟩
  pNegL_mem' := fun ⟨x, hx, ha⟩ ↦ ⟨pNegL x, S.pNegL_mem hx, ha ▸ map_pNegL φ x⟩
  pNegR_mem' := fun ⟨x, hx, ha⟩ ↦ ⟨pNegR x, S.pNegR_mem hx, ha ▸ map_pNegR φ x⟩

/-- Membership characterization for `S.map φ`. -/
@[simp, grind =]
lemma mem_map {φ : PseudoMVHom M N} {S : PseudoMVSubalgebra M} {y : N} :
    y ∈ S.map φ ↔ ∃ x ∈ S, φ x = y := Iff.rfl

/-- Carrier set of `S.map φ` is `φ '' S`. -/
lemma map_def (φ : PseudoMVHom M N) (S : PseudoMVSubalgebra M) :
    (S.map φ : Set N) = φ '' S := rfl

/-- Direct image `map φ` and preimage `comap φ` form a Galois connection between the subalgebra
lattices of `M` and `N`. -/
theorem gc_map_comap (φ : PseudoMVHom M N) :
    GaloisConnection (PseudoMVSubalgebra.map φ) (PseudoMVSubalgebra.comap φ) :=
  fun _ _ ↦ Set.image_subset_iff

/-- Image of a subalgebra under `PseudoMVHom.id M` is itself. -/
@[simp]
lemma map_id (S : PseudoMVSubalgebra M) : S.map (PseudoMVHom.id M) = S :=
  SetLike.coe_injective (Set.image_id _)

/-- Covariant functoriality of `PseudoMVSubalgebra.map` under homomorphism composition. -/
lemma map_comp {P : Type*} [PseudoMVAlgebra P] (ψ : PseudoMVHom N P) (φ : PseudoMVHom M N)
    (S : PseudoMVSubalgebra M) : S.map (ψ.comp φ) = (S.map φ).map ψ :=
  SetLike.coe_injective (Set.image_comp ψ φ S)

end PseudoMVSubalgebra

namespace PseudoMVHom

variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/-- Range subalgebra of `φ : PseudoMVHom M N`. -/
def range (φ : PseudoMVHom M N) : PseudoMVSubalgebra N where
  carrier := Set.range φ
  zero_mem' := ⟨0, map_zero φ⟩
  add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x + y, hx ▸ hy ▸ map_add φ x y⟩
  pNegL_mem' := fun ⟨x, hx⟩ ↦ ⟨pNegL x, hx ▸ map_pNegL φ x⟩
  pNegR_mem' := fun ⟨x, hx⟩ ↦ ⟨pNegR x, hx ▸ map_pNegR φ x⟩

/-- Membership characterization for the range subalgebra `φ.range`. -/
@[simp, grind =]
lemma mem_range {φ : PseudoMVHom M N} {y : N} : y ∈ φ.range ↔ ∃ x : M, φ x = y := Iff.rfl

/-- Carrier set of `φ.range` is `Set.range φ`. -/
lemma range_def (φ : PseudoMVHom M N) : (φ.range : Set N) = Set.range φ := rfl

/-- Restriction of the codomain of `φ : PseudoMVHom M N` to its range `φ.range`. -/
def rangeRestrict (φ : PseudoMVHom M N) : PseudoMVHom M φ.range where
  toFun x := ⟨φ x, ⟨x, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ x y)
  map_pNegL' x := Subtype.ext (map_pNegL φ x)
  map_pNegR' x := Subtype.ext (map_pNegR φ x)

/-- Coercion of `φ.rangeRestrict x` to `N` equals `φ x`. -/
@[simp, grind =]
lemma coe_rangeRestrict (φ : PseudoMVHom M N) (x : M) : (φ.rangeRestrict x : N) = φ x := rfl

/-- Definitional formula for `φ.rangeRestrict x`. -/
lemma rangeRestrict_def (φ : PseudoMVHom M N) (x : M) :
    φ.rangeRestrict x = ⟨φ x, ⟨x, rfl⟩⟩ := rfl

/-- The codomain restriction `φ.rangeRestrict : PseudoMVHom M φ.range` of any homomorphism
`φ : PseudoMVHom M N` onto its range subalgebra `φ.range` is surjective. -/
lemma surjective_rangeRestrict (φ : PseudoMVHom M N) : Function.Surjective φ.rangeRestrict :=
  fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

end PseudoMVHom

end PseudoMVSubalgebraFunctorial

section ProductAlgebras

namespace Prod

variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/- Registering `PseudoMVAlgebra (M × N)` equips binary products of pseudo MV-algebras with their
componentwise pseudo MV-algebra structure, sharing `AddMonoid`, `DistribLattice`, `BoundedOrder`,
and `One` definitionally. -/
/-- Componentwise `PseudoMVAlgebra` structure on `M × N`. -/
instance instPseudoMVAlgebraProd : PseudoMVAlgebra (M × N) where
  pNegL p := (pNegL p.1, pNegL p.2)
  pNegR p := (pNegR p.1, pNegR p.2)
  add_one p := Prod.ext (PseudoMVAlgebra.add_one_eq_one p.1) (PseudoMVAlgebra.add_one_eq_one p.2)
  one_add p := Prod.ext (PseudoMVAlgebra.one_add_eq_one p.1) (PseudoMVAlgebra.one_add_eq_one p.2)
  pNegL_one := Prod.ext PseudoMVAlgebra.pNegL_one_eq_zero PseudoMVAlgebra.pNegL_one_eq_zero
  pNegR_one := Prod.ext PseudoMVAlgebra.pNegR_one_eq_zero PseudoMVAlgebra.pNegR_one_eq_zero
  pNegR_pNegL_add p q :=
    Prod.ext (PseudoMVAlgebra.pNegR_pNegL_add p.1 q.1) (PseudoMVAlgebra.pNegR_pNegL_add p.2 q.2)
  lukasiewicz_sup_comm p q := Prod.ext (PseudoMVAlgebra.lukasiewicz_sup_comm p.1 q.1)
    (PseudoMVAlgebra.lukasiewicz_sup_comm p.2 q.2)
  lukasiewicz_sup_bridge p q := Prod.ext (PseudoMVAlgebra.lukasiewicz_sup_bridge p.1 q.1)
    (PseudoMVAlgebra.lukasiewicz_sup_bridge p.2 q.2)
  lukasiewicz_inf p q := Prod.ext (PseudoMVAlgebra.lukasiewicz_inf p.1 q.1)
    (PseudoMVAlgebra.lukasiewicz_inf p.2 q.2)
  pNegR_pNegL p := Prod.ext (PseudoMVAlgebra.pNegR_pNegL_eq p.1)
    (PseudoMVAlgebra.pNegR_pNegL_eq p.2)
  bot_eq_zero' := Prod.ext PseudoMVAlgebra.bot_eq_zero PseudoMVAlgebra.bot_eq_zero
  top_eq_one' := Prod.ext PseudoMVAlgebra.top_eq_one PseudoMVAlgebra.top_eq_one
  le_iff_pNegL_add_eq_one p q := by
    rw [Prod.le_def, Prod.ext_iff, PseudoMVAlgebra.le_iff_pNegL_add_eq_one,
      PseudoMVAlgebra.le_iff_pNegL_add_eq_one]
    rfl

/-- First coordinate of left negation in `M × N`. -/
@[simp, grind =] lemma fst_pNegL (p : M × N) : (pNegL p).1 = pNegL p.1 := rfl

/-- Second coordinate of left negation in `M × N`. -/
@[simp, grind =] lemma snd_pNegL (p : M × N) : (pNegL p).2 = pNegL p.2 := rfl

/-- First coordinate of right negation in `M × N`. -/
@[simp, grind =] lemma fst_pNegR (p : M × N) : (pNegR p).1 = pNegR p.1 := rfl

/-- Second coordinate of right negation in `M × N`. -/
@[simp, grind =] lemma snd_pNegR (p : M × N) : (pNegR p).2 = pNegR p.2 := rfl

/-- First coordinate of strong conjunction in `M × N`. -/
@[simp, grind =] lemma fst_pMul (p q : M × N) : (pMul p q).1 = pMul p.1 q.1 := rfl

/-- Second coordinate of strong conjunction in `M × N`. -/
@[simp, grind =] lemma snd_pMul (p q : M × N) : (pMul p q).2 = pMul p.2 q.2 := rfl

/-- First coordinate of left implication in `M × N`. -/
@[simp, grind =] lemma fst_pImpL (p q : M × N) : (pImpL p q).1 = pImpL p.1 q.1 := rfl

/-- Second coordinate of left implication in `M × N`. -/
@[simp, grind =] lemma snd_pImpL (p q : M × N) : (pImpL p q).2 = pImpL p.2 q.2 := rfl

/-- First coordinate of right implication in `M × N`. -/
@[simp, grind =] lemma fst_pImpR (p q : M × N) : (pImpR p q).1 = pImpR p.1 q.1 := rfl

/-- Second coordinate of right implication in `M × N`. -/
@[simp, grind =] lemma snd_pImpR (p q : M × N) : (pImpR p q).2 = pImpR p.2 q.2 := rfl

/-- First coordinate of left truncated subtraction in `M × N`. -/
@[simp, grind =] lemma fst_pSubL (p q : M × N) : (pSubL p q).1 = pSubL p.1 q.1 := rfl

/-- Second coordinate of left truncated subtraction in `M × N`. -/
@[simp, grind =] lemma snd_pSubL (p q : M × N) : (pSubL p q).2 = pSubL p.2 q.2 := rfl

/-- First coordinate of right truncated subtraction in `M × N`. -/
@[simp, grind =] lemma fst_pSubR (p q : M × N) : (pSubR p q).1 = pSubR p.1 q.1 := rfl

/-- Second coordinate of right truncated subtraction in `M × N`. -/
@[simp, grind =] lemma snd_pSubR (p q : M × N) : (pSubR p q).2 = pSubR p.2 q.2 := rfl

/-- Partial addition in `M × N` is defined iff it is defined in both coordinates. -/
@[grind =]
lemma isPartialAddDefined_prod_iff (p q : M × N) :
    IsPartialAddDefined p q ↔ IsPartialAddDefined p.1 q.1 ∧ IsPartialAddDefined p.2 q.2 := by
  rw [PseudoMVAlgebra.isPartialAddDefined_iff, Prod.ext_iff]
  rfl

/-- Partial `n`-fold scalar multiple in `M × N` is defined iff it is defined in both
coordinates. -/
@[simp, grind =]
lemma isPartialNSMulDefined_prod_iff (n : ℕ) (p : M × N) :
    IsPartialNSMulDefined n p ↔ IsPartialNSMulDefined n p.1 ∧ IsPartialNSMulDefined n p.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PseudoMVAlgebra.isPartialNSMulDefined_succ, PseudoMVAlgebra.isPartialNSMulDefined_succ,
      PseudoMVAlgebra.isPartialNSMulDefined_succ, ih, isPartialAddDefined_prod_iff]
    tauto

/-- A binary product `M × N` of pseudo MV-algebras is symmetric if and only if both factors `M`
and `N` are symmetric. -/
theorem isSymmetricPseudoMV_prod_iff :
    IsSymmetricPseudoMV (M × N) ↔ IsSymmetricPseudoMV M ∧ IsSymmetricPseudoMV N := by
  rw [PseudoMVAlgebra.isSymmetricPseudoMV_iff, PseudoMVAlgebra.isSymmetricPseudoMV_iff,
    PseudoMVAlgebra.isSymmetricPseudoMV_iff]
  refine ⟨fun h ↦ ⟨fun x ↦ congr_arg Prod.fst (h (x, 0)), fun y ↦ congr_arg Prod.snd (h (0, y))⟩,
    fun ⟨h1, h2⟩ p ↦ Prod.ext (h1 p.1) (h2 p.2)⟩

end Prod

namespace Pi

variable {ι : Type*} {X : ι → Type*} [∀ i : ι, PseudoMVAlgebra (X i)]

/- Registering `PseudoMVAlgebra (∀ i : ι, X i)` equips dependent products of pseudo MV-algebras
with their componentwise pseudo MV-algebra structure. -/
/-- Componentwise `PseudoMVAlgebra` structure on `∀ i : ι, X i`. -/
instance instPseudoMVAlgebraPi : PseudoMVAlgebra (∀ i : ι, X i) where
  pNegL f i := pNegL (f i)
  pNegR f i := pNegR (f i)
  add_one f := funext fun i ↦ PseudoMVAlgebra.add_one_eq_one (f i)
  one_add f := funext fun i ↦ PseudoMVAlgebra.one_add_eq_one (f i)
  pNegL_one := funext fun _ ↦ PseudoMVAlgebra.pNegL_one_eq_zero
  pNegR_one := funext fun _ ↦ PseudoMVAlgebra.pNegR_one_eq_zero
  pNegR_pNegL_add f g := funext fun i ↦ PseudoMVAlgebra.pNegR_pNegL_add (f i) (g i)
  lukasiewicz_sup_comm f g := funext fun i ↦ PseudoMVAlgebra.lukasiewicz_sup_comm (f i) (g i)
  lukasiewicz_sup_bridge f g := funext fun i ↦ PseudoMVAlgebra.lukasiewicz_sup_bridge (f i) (g i)
  lukasiewicz_inf f g := funext fun i ↦ PseudoMVAlgebra.lukasiewicz_inf (f i) (g i)
  pNegR_pNegL f := funext fun i ↦ PseudoMVAlgebra.pNegR_pNegL_eq (f i)
  bot_eq_zero' := funext fun _ ↦ PseudoMVAlgebra.bot_eq_zero
  top_eq_one' := funext fun _ ↦ PseudoMVAlgebra.top_eq_one
  le_iff_pNegL_add_eq_one f g := by
    rw [Pi.le_def, funext_iff]
    exact forall_congr' fun i ↦ PseudoMVAlgebra.le_iff_pNegL_add_eq_one (f i) (g i)

/-- Coordinate evaluation of left negation in `∀ i : ι, X i`. -/
@[simp, grind =] lemma pNegL_apply (f : ∀ i : ι, X i) (i : ι) : (pNegL f) i = pNegL (f i) := rfl

/-- Coordinate evaluation of right negation in `∀ i : ι, X i`. -/
@[simp, grind =] lemma pNegR_apply (f : ∀ i : ι, X i) (i : ι) : (pNegR f) i = pNegR (f i) := rfl

/-- Coordinate evaluation of strong conjunction in `∀ i : ι, X i`. -/
@[simp, grind =] lemma pMul_apply (f g : ∀ i : ι, X i) (i : ι) :
    (pMul f g) i = pMul (f i) (g i) := rfl

/-- Coordinate evaluation of left implication in `∀ i : ι, X i`. -/
@[simp, grind =] lemma pImpL_apply (f g : ∀ i : ι, X i) (i : ι) :
    (pImpL f g) i = pImpL (f i) (g i) := rfl

/-- Coordinate evaluation of right implication in `∀ i : ι, X i`. -/
@[simp, grind =] lemma pImpR_apply (f g : ∀ i : ι, X i) (i : ι) :
    (pImpR f g) i = pImpR (f i) (g i) := rfl

/-- Coordinate evaluation of left truncated subtraction in `∀ i : ι, X i`. -/
@[simp, grind =] lemma pSubL_apply (f g : ∀ i : ι, X i) (i : ι) :
    (pSubL f g) i = pSubL (f i) (g i) := rfl

/-- Coordinate evaluation of right truncated subtraction in `∀ i : ι, X i`. -/
@[simp, grind =] lemma pSubR_apply (f g : ∀ i : ι, X i) (i : ι) :
    (pSubR f g) i = pSubR (f i) (g i) := rfl

/-- Partial addition in `∀ i : ι, X i` is defined iff it is defined in every coordinate. -/
@[grind =]
lemma isPartialAddDefined_pi_iff (f g : ∀ i : ι, X i) :
    IsPartialAddDefined f g ↔ ∀ i : ι, IsPartialAddDefined (f i) (g i) := by
  rw [PseudoMVAlgebra.isPartialAddDefined_iff, funext_iff]
  rfl

/-- Partial `n`-fold scalar multiple in `∀ i : ι, X i` is defined iff it is defined in every
coordinate. -/
@[simp, grind =]
lemma isPartialNSMulDefined_pi_iff (n : ℕ) (f : ∀ i : ι, X i) :
    IsPartialNSMulDefined n f ↔ ∀ i : ι, IsPartialNSMulDefined n (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PseudoMVAlgebra.isPartialNSMulDefined_succ, ih, isPartialAddDefined_pi_iff, ← forall_and]
    exact forall_congr' fun i ↦ (PseudoMVAlgebra.isPartialNSMulDefined_succ n (f i)).symm

/-- A dependent product `∀ i : ι, X i` of pseudo MV-algebras is symmetric if and only if every
factor `X i` is symmetric. -/
theorem isSymmetricPseudoMV_pi_iff :
    IsSymmetricPseudoMV (∀ i : ι, X i) ↔ ∀ i : ι, IsSymmetricPseudoMV (X i) := by
  rw [PseudoMVAlgebra.isSymmetricPseudoMV_iff]
  refine ⟨fun h i x ↦ ?_, fun h f ↦ funext fun i ↦ h i (f i)⟩
  let g : ∀ j : ι, X j := @Function.update ι X (Classical.decEq ι) 0 i x
  have hf := congr_fun (h g) i
  have hgi : g i = x := @Function.update_self ι X (Classical.decEq ι) i x 0
  simpa [hgi] using hf

end Pi

end ProductAlgebras

section ProdUniversalProperty

namespace PseudoMVHom

variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

variable (M N) in
/-- First coordinate projection `M × N → M` as a bundled `PseudoMVHom`. -/
def fst : PseudoMVHom (M × N) M where
  toFun := Prod.fst
  map_zero' := rfl
  map_add' _ _ := rfl
  map_pNegL' _ := rfl
  map_pNegR' _ := rfl

/-- Evaluating `fst M N` at `p` yields `p.1`. -/
@[simp, grind =] lemma fst_apply (p : M × N) : fst M N p = p.1 := rfl

/-- The underlying function of `fst M N` is `Prod.fst`. -/
lemma fst_def : ⇑(fst M N) = Prod.fst := rfl

variable (M N) in
/-- Second coordinate projection `M × N → N` as a bundled `PseudoMVHom`. -/
def snd : PseudoMVHom (M × N) N where
  toFun := Prod.snd
  map_zero' := rfl
  map_add' _ _ := rfl
  map_pNegL' _ := rfl
  map_pNegR' _ := rfl

/-- Evaluating `snd M N` at `p` yields `p.2`. -/
@[simp, grind =] lemma snd_apply (p : M × N) : snd M N p = p.2 := rfl

/-- The underlying function of `snd M N` is `Prod.snd`. -/
lemma snd_def : ⇑(snd M N) = Prod.snd := rfl

variable {P : Type*} [PseudoMVAlgebra P]

/-- Universal pairing homomorphism into `M × N`. -/
def prod (φ : PseudoMVHom P M) (ψ : PseudoMVHom P N) : PseudoMVHom P (M × N) where
  toFun c := (φ c, ψ c)
  map_zero' := Prod.ext (map_zero φ) (map_zero ψ)
  map_add' x y := Prod.ext (map_add φ x y) (map_add ψ x y)
  map_pNegL' x := Prod.ext (map_pNegL φ x) (map_pNegL ψ x)
  map_pNegR' x := Prod.ext (map_pNegR φ x) (map_pNegR ψ x)

/-- Evaluating `prod φ ψ` at `c` yields `(φ c, ψ c)`. -/
@[simp, grind =] lemma prod_apply (φ : PseudoMVHom P M) (ψ : PseudoMVHom P N) (c : P) :
    prod φ ψ c = (φ c, ψ c) := rfl

/-- The underlying function of `prod φ ψ` is `fun c ↦ (φ c, ψ c)`. -/
lemma prod_def (φ : PseudoMVHom P M) (ψ : PseudoMVHom P N) :
    ⇑(prod φ ψ) = fun c ↦ (φ c, ψ c) := rfl

/-- Composing `prod φ ψ` with the first projection recovers `φ`. -/
@[simp] lemma fst_comp_prod (φ : PseudoMVHom P M) (ψ : PseudoMVHom P N) :
    (fst M N).comp (prod φ ψ) = φ := ext fun _ ↦ rfl

/-- Composing `prod φ ψ` with the second projection recovers `ψ`. -/
@[simp] lemma snd_comp_prod (φ : PseudoMVHom P M) (ψ : PseudoMVHom P N) :
    (snd M N).comp (prod φ ψ) = ψ := ext fun _ ↦ rfl

/-- Uniqueness of the universal pairing homomorphism into `M × N`. -/
lemma prod_unique {φ : PseudoMVHom P M} {ψ : PseudoMVHom P N} {χ : PseudoMVHom P (M × N)}
    (h₁ : (fst M N).comp χ = φ) (h₂ : (snd M N).comp χ = ψ) : χ = prod φ ψ := by
  ext c
  · exact DFunLike.congr_fun h₁ c
  · exact DFunLike.congr_fun h₂ c

/-- Universal property of `M × N` as an equivalence of hom-sets. -/
def prodEquiv : (PseudoMVHom P M × PseudoMVHom P N) ≃ PseudoMVHom P (M × N) where
  toFun p := prod p.1 p.2
  invFun χ := ((fst M N).comp χ, (snd M N).comp χ)
  left_inv p := Prod.ext (fst_comp_prod p.1 p.2) (snd_comp_prod p.1 p.2)
  right_inv _ := (prod_unique rfl rfl).symm

/-- Applying `prodEquiv` to a pair `(φ, ψ)` yields `prod φ ψ`. -/
@[simp, grind =] lemma prodEquiv_apply (p : PseudoMVHom P M × PseudoMVHom P N) :
    prodEquiv p = prod p.1 p.2 := rfl

/-- Applying `prodEquiv.symm` to `χ` yields `((fst M N).comp χ, (snd M N).comp χ)`. -/
@[simp, grind =] lemma prodEquiv_symm_apply (χ : PseudoMVHom P (M × N)) :
    prodEquiv.symm χ = ((fst M N).comp χ, (snd M N).comp χ) := rfl

/-- The underlying function of `prodEquiv` is `fun p ↦ prod p.1 p.2`. -/
lemma prodEquiv_def : ⇑(prodEquiv (P := P) (M := M) (N := N)) = fun p ↦ prod p.1 p.2 := rfl

end PseudoMVHom

end ProdUniversalProperty

section PiUniversalProperty

namespace PseudoMVHom

variable {ι : Type*} {X : ι → Type*} [∀ i : ι, PseudoMVAlgebra (X i)]

variable (X) in
/-- Coordinate evaluation `(∀ i : ι, X i) → X j` as a bundled `PseudoMVHom`. -/
def proj (j : ι) : PseudoMVHom (∀ i : ι, X i) (X j) where
  toFun f := f j
  map_zero' := rfl
  map_add' _ _ := rfl
  map_pNegL' _ := rfl
  map_pNegR' _ := rfl

/-- Evaluating `proj X j` at `f` yields `f j`. -/
@[simp, grind =] lemma proj_apply (f : ∀ i : ι, X i) (j : ι) : proj X j f = f j := rfl

/-- The underlying function of `proj X j` is `Function.eval j`. -/
lemma proj_def (j : ι) : ⇑(proj X j) = Function.eval j := rfl

variable {P : Type*} [PseudoMVAlgebra P]

/-- Universal pairing homomorphism into `∀ i : ι, X i`. -/
def pi (φ : ∀ i : ι, PseudoMVHom P (X i)) : PseudoMVHom P (∀ i : ι, X i) where
  toFun c i := φ i c
  map_zero' := funext fun i ↦ map_zero (φ i)
  map_add' x y := funext fun i ↦ map_add (φ i) x y
  map_pNegL' x := funext fun i ↦ map_pNegL (φ i) x
  map_pNegR' x := funext fun i ↦ map_pNegR (φ i) x

/-- Evaluating `pi φ` at `c` and coordinate `i` yields `φ i c`. -/
@[simp, grind =] lemma pi_apply (φ : ∀ i : ι, PseudoMVHom P (X i)) (c : P) (i : ι) :
    pi φ c i = φ i c := rfl

/-- The underlying function of `pi φ` is `fun c i ↦ φ i c`. -/
lemma pi_def (φ : ∀ i : ι, PseudoMVHom P (X i)) :
    ⇑(pi φ) = fun c i ↦ φ i c := rfl

/-- Composing `pi φ` with the `j`-th projection recovers `φ j`. -/
@[simp] lemma proj_comp_pi (φ : ∀ i : ι, PseudoMVHom P (X i)) (j : ι) :
    (proj X j).comp (pi φ) = φ j := ext fun _ ↦ rfl

/-- Uniqueness of the universal pairing homomorphism into `∀ i : ι, X i`. -/
lemma pi_unique {φ : ∀ i : ι, PseudoMVHom P (X i)} {χ : PseudoMVHom P (∀ i : ι, X i)}
    (h : ∀ i : ι, (proj X i).comp χ = φ i) : χ = pi φ := by
  ext c i
  exact DFunLike.congr_fun (h i) c

/-- Universal property of `∀ i : ι, X i` as an equivalence of hom-sets. -/
def piEquiv : (∀ i : ι, PseudoMVHom P (X i)) ≃ PseudoMVHom P (∀ i : ι, X i) where
  toFun := pi
  invFun χ i := (proj X i).comp χ
  left_inv φ := funext fun i ↦ proj_comp_pi φ i
  right_inv _ := (pi_unique fun _ ↦ rfl).symm

/-- Applying `piEquiv` to `φ` yields `pi φ`. -/
@[simp, grind =] lemma piEquiv_apply (φ : ∀ i : ι, PseudoMVHom P (X i)) :
    piEquiv φ = pi φ := rfl

/-- Applying `piEquiv.symm` to `χ` at coordinate `i` yields `(proj X i).comp χ`. -/
@[simp, grind =] lemma piEquiv_symm_apply (χ : PseudoMVHom P (∀ i : ι, X i)) (i : ι) :
    piEquiv.symm χ i = (proj X i).comp χ := rfl

/-- The underlying function of `piEquiv` is `pi`. -/
lemma piEquiv_def : ⇑(piEquiv (P := P) (X := X)) = pi := rfl

end PseudoMVHom

end PiUniversalProperty
