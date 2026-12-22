module

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice
public import TauCeti.Algebra.Coalgebra.Subcomodule.Projection
public import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient

import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Comodule Endomorphism Algebras, Equivalences, Direct-Sum Shifts, and Cyclic Orbits

This module develops the endomorphism algebra and isomorphism API for right comodules over a
coalgebra, the flat-coalgebra subcomodule lattice and Peirce/idempotent direct-sum decompositions,
coproduct comodules on external direct sums together with Ó Searcóid's cleanness theorem for the
countable forward shift endomorphism, and Wisbauer's `α`-map criterion lifting cyclic
convolution-dual orbits to subcomodules.

## Main declarations

* `TauCeti.Comodule.End`: the endomorphism semiring, `R`-algebra, and (over a commutative ring)
  ring of a right `C`-comodule `M`, together with faithful embeddings `End.toModuleEndAlgHom` and
  `End.toConvModuleEndRingHom` and the unit criterion `End.isUnit_iff_bijective`.
* `TauCeti.Comodule.Equiv`: bundled `R`-linear right `C`-comodule equivalences, with `refl`, `symm`,
  `trans`, `ofBijective`, `endUnitsEquiv`, and `prodCongr`.
* `TauCeti.Subcomodule.instMin`, `TauCeti.Subcomodule.instSemilatticeInf`,
  `TauCeti.Subcomodule.instLattice`: binary meets and full lattice structure on subcomodules over a
  flat coalgebra, internal direct-sum equivalences `Subcomodule.supEquivProdOfDisjoint` and
  `Subcomodule.equivProdOfIsCompl`, and Peirce decompositions `End.ker_eq_range_one_sub`,
  `End.range_eq_ker_one_sub`, `End.isCompl_ker_range`, `Subcomodule.isIdempotentElem_projection`,
  `Subcomodule.range_projection_eq`, and `Subcomodule.ker_projection_eq`.
* `DirectSum.instComodule`, `DirectSum.lofComodHom`, `DirectSum.toComodHom`,
  `DirectSum.comodShift`, `DirectSum.isCleanElem_comodShift`: external direct sums of right
  comodules and cleanness of the unilateral shift on `⨁ _ : ℕ, M`.
* `Coalgebra.alphaMap`, `Coalgebra.alphaMap_injective_of_projective`,
  `TauCeti.Comodule.convOrbit`, `TauCeti.Comodule.convOrbitSubcomodule`: Wisbauer's tensor-to-dual
  map `α_N : N ⊗[R] C →ₗ[R] ((C →ₗ[R] R) →ₗ[R] N)` and subcomodule lifting of cyclic
  convolution-dual orbits under `α`-injectivity on the quotient.

## References

* Nikken Prima Puspita, Indah Emilia Wijayanti, Budi Surodjo, *Continuous Comodules*,
  arXiv:2204.03220 (2022) (source licensed under CC0 1.0).
-/

public section

open scoped TensorProduct DirectSum

universe u v w x y

/-! ### 1. Right Comodule Endomorphism Algebra and Equivalences -/

namespace TauCeti.Comodule

/-- The endomorphism algebra `End R C M := Hom R C M M` of a right `C`-comodule `M`. -/
abbrev End (R : Type u) (C : Type v) (M : Type w) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C]
    [AddCommMonoid M] [Module R M] [Comodule R C M] := Hom R C M M

namespace End

section Semiring
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Multiplicative identity on `End R C M`, given by `Hom.id R C M`. -/
instance instOne : One (End R C M) where one := Hom.id R C M

/-- Multiplication on `End R C M`, given by morphism composition `Hom.comp`. -/
instance instMul : Mul (End R C M) where mul := Hom.comp

/-- Definitional equality for `1 : End R C M`. -/
theorem one_def : (1 : End R C M) = Hom.id R C M := (rfl)

/-- Definitional equality for multiplication in `End R C M`. -/
theorem mul_def (f g : End R C M) : f * g = f.comp g := (rfl)

@[simp, grind =] theorem one_apply (m : M) : (1 : End R C M) m = m := (rfl)

@[simp, grind =] theorem mul_apply (f g : End R C M) (m : M) : (f * g) m = f (g m) := (rfl)

@[simp] theorem one_toLinearMap : (1 : End R C M).toLinearMap = (1 : Module.End R M) := (rfl)

@[simp] theorem mul_toLinearMap (f g : End R C M) :
    (f * g).toLinearMap = f.toLinearMap * g.toLinearMap := (rfl)

/-- `End R C M` is a semiring under pointwise addition (`Hom.instAddCommMonoid`) and composition. -/
instance instSemiring : Semiring (End R C M) where
  __ := Hom.instAddCommMonoid
  one := 1; mul := (· * ·)
  one_mul := Hom.id_comp; mul_one := Hom.comp_id; mul_assoc := Hom.comp_assoc
  zero_mul := Hom.zero_comp; mul_zero := Hom.comp_zero
  left_distrib := Hom.comp_add; right_distrib := Hom.add_comp

@[simp] theorem pow_toLinearMap (f : End R C M) (n : ℕ) :
    (f ^ n).toLinearMap = f.toLinearMap ^ n := by
  induction n with | zero => rfl | succ n ih => rw [pow_succ, pow_succ, mul_toLinearMap, ih]

/-- `End R C M` is an `R`-algebra via `r ↦ r • 1`, reusing `Hom.instSMul`. -/
instance instAlgebra : Algebra R (End R C M) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun r ↦ r • (1 : End R C M), map_one' := one_smul R _
      map_mul' := fun r s ↦ Hom.ext fun m ↦ mul_smul r s m
      map_zero' := zero_smul R _, map_add' := fun r s ↦ Hom.ext fun m ↦ add_smul r s m }
  commutes' r f := Hom.ext fun m ↦ (map_smul f r m).symm
  smul_def' _ _ := rfl

@[simp] theorem algebraMap_toLinearMap (r : R) :
    (algebraMap R (End R C M) r).toLinearMap = algebraMap R (Module.End R M) r := (rfl)

@[simp, grind =] theorem algebraMap_apply (r : R) (m : M) :
    algebraMap R (End R C M) r m = r • m := (rfl)

/-- The faithful `R`-algebra embedding of `End R C M` into `Module.End R M`. -/
def toModuleEndAlgHom : End R C M →ₐ[R] Module.End R M where
  toFun f := f.toLinearMap
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

@[simp] theorem toModuleEndAlgHom_apply (f : End R C M) :
    toModuleEndAlgHom f = f.toLinearMap := (rfl)

/-- Forgetting the coaction compatibility from `End R C M` to `Module.End R M` is injective. -/
theorem toModuleEndAlgHom_injective :
    Function.Injective (toModuleEndAlgHom (R := R) (C := C) (M := M)) := Hom.toLinearMap_injective

section ConvModule
attribute [local instance] Comodule.convolutionModule

/-- The faithful ring homomorphism embedding `End R C M` into endomorphisms over the convolution
dual algebra `WithConv (C →ₗ[R] R)`. -/
def toConvModuleEndRingHom : End R C M →+* Module.End (WithConv (C →ₗ[R] R)) M where
  toFun f := f.toConvolutionLinearMap
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ by simp
  map_zero' := LinearMap.ext fun _ ↦ by simp
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp

@[simp, grind =] theorem toConvModuleEndRingHom_apply (f : End R C M) (m : M) :
    toConvModuleEndRingHom f m = f m := f.toConvolutionLinearMap_apply m

/-- Passing from `End R C M` to `Module.End (WithConv (C →ₗ[R] R)) M` is injective. -/
theorem toConvModuleEndRingHom_injective :
    Function.Injective (toConvModuleEndRingHom (R := R) (C := C) (M := M)) := fun _ _ h ↦
  Hom.ext fun m ↦ by simpa only [toConvModuleEndRingHom_apply] using LinearMap.congr_fun h m

end ConvModule

/-- A right comodule endomorphism is a unit in `End R C M` if and only if its underlying function
is bijective. -/
theorem isUnit_iff_bijective {f : End R C M} : IsUnit f ↔ Function.Bijective f := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨u.inv y, ?_⟩⟩
    · have h1 := Hom.ext_iff.mp u.inv_val x
      have h2 := Hom.ext_iff.mp u.inv_val y
      simp only [mul_apply, one_apply] at h1 h2; rw [← h1, ← h2, hxy]
    · simpa only [mul_apply, one_apply] using Hom.ext_iff.mp u.val_inv y
  · exact fun hf ↦ ⟨⟨f, f.inverse hf, Hom.comp_inverse f hf, Hom.inverse_comp_self f hf⟩, rfl⟩

@[simp] theorem isUnit_toLinearMap_iff {f : End R C M} :
    IsUnit (f.toLinearMap : Module.End R M) ↔ IsUnit f := by
  rw [Module.End.isUnit_iff, isUnit_iff_bijective]; rfl
end Semiring

section RingMonoid
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Over a commutative ring `R`, `End R C M` is a ring reusing `Hom.instAddCommGroup`. -/
instance instRing : Ring (End R C M) where __ := Hom.instAddCommGroup; __ := instSemiring
end RingMonoid

section RingGroup
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommGroup M] [Module R M] [Comodule R C M]

@[simp high] theorem neg_toLinearMap (f : End R C M) : (-f).toLinearMap = -f.toLinearMap := by
  ext m; exact neg_one_smul R (f m)

@[simp high] theorem sub_toLinearMap (f g : End R C M) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := by
  rw [sub_eq_add_neg, Hom.add_toLinearMap, neg_toLinearMap, ← sub_eq_add_neg]

@[simp high, grind =] theorem neg_apply (f : End R C M) (m : M) : (-f) m = -f m :=
  neg_one_smul R (f m)

@[simp high, grind =] theorem sub_apply (f g : End R C M) (m : M) : (f - g) m = f m - g m := by
  rw [sub_eq_add_neg, Hom.add_apply, neg_apply, ← sub_eq_add_neg]
end RingGroup

end End

/-- A bundled `R`-linear equivalence of right `C`-comodules intertwining the coactions. -/
structure Equiv (R : Type u) (C : Type v) (M : Type w) (N : Type x) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C]
    [AddCommMonoid M] [Module R M] [Comodule R C M]
    [AddCommMonoid N] [Module R N] [Comodule R C N] extends M ≃ₗ[R] N where
  /-- Compatibility of the underlying linear map with the right coactions. -/
  map_coact' :
    TensorProduct.map toLinearMap LinearMap.id ∘ₗ coact (R := R) (C := C) (M := M) =
      coact (R := R) (C := C) (M := N) ∘ₗ toLinearMap

namespace Equiv

section Semiring
variable {R : Type u} {C : Type v} {M : Type w} {N : Type x} {P : Type y} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]
  [AddCommMonoid N] [Module R N] [Comodule R C N]
  [AddCommMonoid P] [Module R P] [Comodule R C P]

/-- Right comodule equivalences coerce to bijections via `EquivLike`. -/
instance instEquivLike : EquivLike (Equiv R C M N) M N where
  coe e := e.toLinearEquiv; inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv; right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- Right comodule equivalences are `R`-linear equivalences. -/
instance instLinearEquivClass : LinearEquivClass (Equiv R C M N) R M N where
  map_add e := e.toLinearEquiv.map_add; map_smulₛₗ e := e.toLinearEquiv.map_smul

@[simp] theorem coe_toLinearEquiv (e : Equiv R C M N) : ⇑e.toLinearEquiv = e := (rfl)

/-- A right comodule equivalence is determined by its underlying linear equivalence. -/
theorem toLinearEquiv_injective :
    Function.Injective (toLinearEquiv : Equiv R C M N → (M ≃ₗ[R] N)) := fun e₁ e₂ h ↦
  DFunLike.coe_injective (by rw [← coe_toLinearEquiv e₁, ← coe_toLinearEquiv e₂, h])

/-- Two right comodule equivalences are equal when they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : Equiv R C M N} (h : ∀ m, e₁ m = e₂ m) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- View a right comodule equivalence as a morphism of right comodules. -/
def toHom (e : Equiv R C M N) : Hom R C M N where
  toLinearMap := e.toLinearEquiv.toLinearMap; map_coact := e.map_coact'

@[simp] theorem toHom_toLinearMap (e : Equiv R C M N) :
    e.toHom.toLinearMap = e.toLinearEquiv.toLinearMap := (rfl)

@[simp, grind =] theorem toHom_apply (e : Equiv R C M N) (m : M) : e.toHom m = e m := (rfl)

@[simp] theorem map_coact_apply (e : Equiv R C M N) (m : M) :
    TensorProduct.map e.toLinearEquiv.toLinearMap LinearMap.id
        (coact (R := R) (C := C) (M := M) m) =
      coact (R := R) (C := C) (M := N) (e m) := e.toHom.map_coact_apply m

variable (R C M) in
/-- The identity equivalence of a right comodule. -/
def refl : Equiv R C M M where
  toLinearEquiv := LinearEquiv.refl R M; map_coact' := (Hom.id R C M).map_coact

@[simp, grind =] theorem refl_apply (m : M) : refl R C M m = m := (rfl)

@[simp] theorem refl_toLinearEquiv : (refl R C M).toLinearEquiv = LinearEquiv.refl R M := (rfl)

@[simp] theorem refl_toHom : (refl R C M).toHom = Hom.id R C M := (rfl)

/-- The inverse of a right comodule equivalence. -/
def symm (e : Equiv R C M N) : Equiv R C N M where
  toLinearEquiv := e.toLinearEquiv.symm
  map_coact' :=
    Hom.map_coact_of_comp_eq_id e.toHom e.toLinearEquiv.symm_comp e.toLinearEquiv.comp_symm

@[simp] theorem symm_toLinearEquiv (e : Equiv R C M N) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := (rfl)

@[simp, grind =] theorem symm_apply_apply (e : Equiv R C M N) (m : M) : e.symm (e m) = m :=
  e.toLinearEquiv.symm_apply_apply m

@[simp, grind =] theorem apply_symm_apply (e : Equiv R C M N) (n : N) : e (e.symm n) = n :=
  e.toLinearEquiv.apply_symm_apply n

@[simp] theorem symm_symm (e : Equiv R C M N) : e.symm.symm = e := (rfl)

@[simp] theorem symm_comp_toHom (e : Equiv R C M N) : e.symm.toHom.comp e.toHom = Hom.id R C M :=
  Hom.ext e.symm_apply_apply

@[simp] theorem toHom_comp_symm (e : Equiv R C M N) : e.toHom.comp e.symm.toHom = Hom.id R C N :=
  Hom.ext e.apply_symm_apply

/-- Transitive composition of right comodule equivalences. -/
def trans (e₁ : Equiv R C M N) (e₂ : Equiv R C N P) : Equiv R C M P where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_coact' := (e₂.toHom.comp e₁.toHom).map_coact

@[simp, grind =] theorem trans_apply (e₁ : Equiv R C M N) (e₂ : Equiv R C N P) (m : M) :
    (e₁.trans e₂) m = e₂ (e₁ m) := (rfl)

@[simp] theorem trans_toLinearEquiv (e₁ : Equiv R C M N) (e₂ : Equiv R C N P) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := (rfl)

@[simp] theorem trans_toHom (e₁ : Equiv R C M N) (e₂ : Equiv R C N P) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := (rfl)

/-- Promote a bijective right comodule morphism to a bundled right comodule equivalence. -/
noncomputable def ofBijective (f : Hom R C M N) (hf : Function.Bijective f) : Equiv R C M N where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf; map_coact' := f.map_coact

@[simp, grind =] theorem ofBijective_apply (f : Hom R C M N) (hf : Function.Bijective f) (m : M) :
    ofBijective f hf m = f m := (rfl)

@[simp] theorem ofBijective_toHom (f : Hom R C M N) (hf : Function.Bijective f) :
    (ofBijective f hf).toHom = f := by ext; rfl

@[simp] theorem ofBijective_symm_toHom (f : Hom R C M N) (hf : Function.Bijective f) :
    (ofBijective f hf).symm.toHom = f.inverse hf := by
  apply Hom.toLinearMap_injective
  rw [toHom_toLinearMap, symm_toLinearEquiv, Hom.inverse_toLinearMap]; rfl

/-- Canonical bijection between units of `End R C M` and self-equivalences `Equiv R C M M`. -/
def endUnitsEquiv : (End R C M)ˣ ≃ Equiv R C M M where
  toFun u :=
    { toFun := u.val, invFun := u.inv
      left_inv := fun m ↦ Hom.ext_iff.mp u.inv_val m
      right_inv := fun m ↦ Hom.ext_iff.mp u.val_inv m
      map_add' := map_add u.val, map_smul' := map_smul u.val, map_coact' := u.val.map_coact }
  invFun e := ⟨e.toHom, e.symm.toHom, e.toHom_comp_symm, e.symm_comp_toHom⟩
  left_inv _ := Units.ext (Hom.ext fun _ ↦ rfl)
  right_inv _ := ext fun _ ↦ rfl

@[simp, grind =] theorem endUnitsEquiv_apply (u : (End R C M)ˣ) (m : M) :
    endUnitsEquiv u m = u.val m := (rfl)

@[simp] theorem endUnitsEquiv_symm_val (e : Equiv R C M M) :
    (endUnitsEquiv.symm e).val = e.toHom := (rfl)

@[simp] theorem endUnitsEquiv_symm_inv (e : Equiv R C M M) :
    (((endUnitsEquiv.symm e)⁻¹ : (End R C M)ˣ) : End R C M) = e.symm.toHom := (rfl)

section Prod
attribute [local instance] Comodule.Prod
variable {M' N' : Type*} [AddCommMonoid M'] [Module R M'] [Comodule R C M']
  [AddCommMonoid N'] [Module R N'] [Comodule R C N']

/-- Product congruence of right comodule equivalences for `Comodule.Prod`. -/
def prodCongr (e₁ : Equiv R C M N) (e₂ : Equiv R C M' N') : Equiv R C (M × M') (N × N') where
  toLinearEquiv := e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv
  map_coact' := (prodLift (e₁.toHom.comp prodFst) (e₂.toHom.comp prodSnd)).map_coact

@[simp, grind =] theorem prodCongr_apply (e₁ : Equiv R C M N) (e₂ : Equiv R C M' N')
    (x : M × M') : e₁.prodCongr e₂ x = (e₁ x.1, e₂ x.2) := (rfl)

@[simp] theorem prodCongr_symm (e₁ : Equiv R C M N) (e₂ : Equiv R C M' N') :
    (e₁.prodCongr e₂).symm = e₁.symm.prodCongr e₂.symm := (rfl)
end Prod
end Semiring
end Equiv
end TauCeti.Comodule

/-! ### 2. Flat-Coalgebra Subcomodule Lattice and Idempotent Decompositions -/

namespace TauCeti.Subcomodule

section Lattice
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Binary intersection of subcomodules over a flat coalgebra, with underlying submodule equal to
the intersection of the underlying submodules. -/
instance instMin : Min (Subcomodule R C M) where
  min A B :=
    { carrier := A.toSubmodule ⊓ B.toSubmodule
      coact_mem' := by
        have hEq : ((B.comap A.subtype).map A.subtype).carrier =
            A.toSubmodule ⊓ B.toSubmodule := by ext x; simp [mem_map, and_comm]
        intro m hm
        have hmem : m ∈ (B.comap A.subtype).map A.subtype := by
          refine mem_map.mpr ⟨⟨m, hm.1⟩, ?_, by simp⟩
          rw [← mem_toSubmodule, comap_toSubmodule, Submodule.mem_comap,
            Comodule.Hom.coe_toLinearMap, subtype_apply]
          exact hm.2
        exact hEq ▸ ((B.comap A.subtype).map A.subtype).coact_mem hmem }

@[simp] theorem inf_toSubmodule (A B : Subcomodule R C M) :
    (A ⊓ B).toSubmodule = A.toSubmodule ⊓ B.toSubmodule := (rfl)

@[simp, grind =] theorem mem_inf {A B : Subcomodule R C M} {m : M} :
    m ∈ A ⊓ B ↔ m ∈ A ∧ m ∈ B := Iff.rfl

/-- Subcomodules over a flat coalgebra form a meet-semilattice. -/
instance instSemilatticeInf : SemilatticeInf (Subcomodule R C M) where
  inf := (· ⊓ ·); inf_le_left _ _ _ hm := hm.1; inf_le_right _ _ _ hm := hm.2
  le_inf _ _ _ h₁ h₂ _ hm := ⟨h₁ hm, h₂ hm⟩

/-- Subcomodules over a flat coalgebra form a lattice, reusing `instSemilatticeSup`. -/
instance instLattice : Lattice (Subcomodule R C M) where
  __ := instSemilatticeSup; __ := instSemilatticeInf

@[simp] theorem disjoint_toSubmodule {A B : Subcomodule R C M} :
    Disjoint A.toSubmodule B.toSubmodule ↔ Disjoint A B := by
  rw [disjoint_iff, disjoint_iff, ← toSubmodule_eq_bot, inf_toSubmodule]

@[simp] theorem isCompl_toSubmodule {A B : Subcomodule R C M} :
    IsCompl A.toSubmodule B.toSubmodule ↔ IsCompl A B := by
  rw [isCompl_iff, isCompl_iff, disjoint_toSubmodule, codisjoint_iff, codisjoint_iff,
    ← toSubmodule_eq_top, sup_toSubmodule]
end Lattice

section ProjectionNoFlat
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommGroup M] [Module R M] [Comodule R C M]

/-- The comodule projection onto `W` along a complementary subcomodule `Q` is an idempotent in
`Comodule.End R C M`. -/
theorem isIdempotentElem_projection (W Q : Subcomodule R C M)
    (h : IsCompl W.toSubmodule Q.toSubmodule) :
    IsIdempotentElem (W.projection Q h : Comodule.End R C M) :=
  Comodule.Hom.ext fun m ↦ W.projection_apply_of_mem_left h (W.projection_apply_mem h m)

/-- The image subcomodule of `Subcomodule.projection W Q h` is `W`. -/
@[simp] theorem range_projection_eq (W Q : Subcomodule R C M)
    (h : IsCompl W.toSubmodule Q.toSubmodule) : (W.projection Q h).range = W := by
  ext m; rw [Comodule.Hom.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ W.projection_apply_mem h x,
    fun hm ↦ ⟨m, W.projection_apply_of_mem_left h hm⟩⟩
end ProjectionNoFlat

section DirectSumDecomp
attribute [local instance] Comodule.Prod
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- The kernel subcomodule of `Subcomodule.projection W Q h` over a flat coalgebra is `Q`. -/
@[simp] theorem ker_projection_eq (W Q : Subcomodule R C M)
    (h : IsCompl W.toSubmodule Q.toSubmodule) : (W.projection Q h).ker = Q := by
  ext m; rw [Comodule.Hom.mem_ker]
  refine ⟨fun hm ↦ ?_, W.projection_apply_of_mem_right h⟩
  obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
    (h.sup_eq_top ▸ Submodule.mem_top : m ∈ W.toSubmodule ⊔ Q.toSubmodule)
  have hw0 : w = 0 := by
    simpa only [map_add, W.projection_apply_of_mem_left h hw,
      W.projection_apply_of_mem_right h hq, add_zero] using hm
  simpa only [hw0, zero_add, mem_toSubmodule] using hq

private theorem prodDesc_subtype_injective {A B : Subcomodule R C M} (h : Disjoint A B) :
    Function.Injective (Comodule.prodDesc A.subtype B.subtype) := by
  intro x y hxy; simp only [Comodule.prodDesc_apply, subtype_apply] at hxy
  have hsub : (x.1 : M) - (y.1 : M) = (y.2 : M) - (x.2 : M) :=
    sub_eq_sub_iff_add_eq_add.mpr (by rw [hxy, add_comm])
  have hmem : (x.1 : M) - (y.1 : M) ∈ A ⊓ B :=
    mem_inf.mpr ⟨sub_mem x.1.property y.1.property, hsub ▸ sub_mem y.2.property x.2.property⟩
  have hzero : (x.1 : M) - (y.1 : M) = 0 := mem_bot.mp (disjoint_iff.mp h ▸ hmem)
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hzero))
    (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans hzero)).symm)

/-- Internal direct sum equivalence `↥(A ⊔ B) ≃ A × B` for disjoint subcomodules over a flat
coalgebra. -/
noncomputable def supEquivProdOfDisjoint {A B : Subcomodule R C M} (h : Disjoint A B) :
    Comodule.Equiv R C ↥(A ⊔ B) (A × B) :=
  (Comodule.Equiv.ofBijective
    ((Comodule.prodDesc A.subtype B.subtype).codRestrict (A ⊔ B) fun x ↦ by
      rw [Comodule.prodDesc_apply, subtype_apply, subtype_apply]
      exact add_mem (le_def.mp le_sup_left x.1.property) (le_def.mp le_sup_right x.2.property))
    ⟨fun x y hxy ↦ prodDesc_subtype_injective h (by
        simpa only [Comodule.Hom.codRestrict_apply] using congrArg Subtype.val hxy),
      fun z ↦ by
        obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp z.property
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext (by simp [hab])⟩⟩).symm

@[simp, grind =] theorem supEquivProdOfDisjoint_symm_apply {A B : Subcomodule R C M}
    (h : Disjoint A B) (x : A × B) :
    ((supEquivProdOfDisjoint h).symm x : M) = (x.1 : M) + (x.2 : M) := by
  change ((Comodule.prodDesc A.subtype B.subtype).codRestrict (A ⊔ B) _ x : M) = _; simp

@[simp] theorem supEquivProdOfDisjoint_fst_add_snd {A B : Subcomodule R C M} (h : Disjoint A B)
    (z : ↥(A ⊔ B)) :
    ((supEquivProdOfDisjoint h z).1 : M) + ((supEquivProdOfDisjoint h z).2 : M) = (z : M) := by
  simpa only [supEquivProdOfDisjoint_symm_apply] using
    congrArg Subtype.val ((supEquivProdOfDisjoint h).symm_apply_apply z)

/-- Internal direct sum equivalence `M ≃ A × B` for complementary subcomodules `IsCompl A B` over a
flat coalgebra. -/
noncomputable def equivProdOfIsCompl {A B : Subcomodule R C M} (h : IsCompl A B) :
    Comodule.Equiv R C M (A × B) :=
  (Comodule.Equiv.ofBijective (Comodule.prodDesc A.subtype B.subtype)
    ⟨prodDesc_subtype_injective h.disjoint, fun m ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp (h.codisjoint.eq_top ▸ mem_top m : m ∈ A ⊔ B)
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), by simp⟩⟩).symm

@[simp, grind =] theorem equivProdOfIsCompl_symm_apply {A B : Subcomodule R C M} (h : IsCompl A B)
    (x : A × B) : (equivProdOfIsCompl h).symm x = (x.1 : M) + (x.2 : M) := by
  change Comodule.prodDesc A.subtype B.subtype x = (x.1 : M) + (x.2 : M); simp

@[simp] theorem equivProdOfIsCompl_fst_add_snd {A B : Subcomodule R C M} (h : IsCompl A B)
    (m : M) : ((equivProdOfIsCompl h m).1 : M) + ((equivProdOfIsCompl h m).2 : M) = m := by
  simpa only [equivProdOfIsCompl_symm_apply] using (equivProdOfIsCompl h).symm_apply_apply m
end DirectSumDecomp
end TauCeti.Subcomodule

namespace TauCeti.Comodule.End

section Idempotent
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- For an idempotent comodule endomorphism `e`, `e.ker = (1 - e).range`. -/
theorem ker_eq_range_one_sub {e : End R C M} (he : IsIdempotentElem e) :
    e.ker = (1 - e).range := by
  ext m; rw [Hom.mem_ker, Hom.mem_range]
  refine ⟨fun hm ↦ ⟨m, by rw [sub_apply, one_apply, hm, sub_zero]⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  subst hx
  have hmul : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  simpa only [mul_apply, Hom.zero_apply] using Hom.ext_iff.mp hmul x

/-- For an idempotent comodule endomorphism `e`, `e.range = (1 - e).ker`. -/
theorem range_eq_ker_one_sub {e : End R C M} (he : IsIdempotentElem e) :
    e.range = (1 - e).ker := by
  simpa only [sub_sub_cancel] using (ker_eq_range_one_sub he.one_sub).symm

/-- Peirce complementation: for an idempotent `e : End R C M`, `e.ker` and `e.range` are
complementary in the lattice `Subcomodule R C M`. -/
theorem isCompl_ker_range {e : End R C M} (he : IsIdempotentElem e) :
    IsCompl e.ker e.range := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext m; rw [Subcomodule.mem_inf, Hom.mem_ker, Hom.mem_range, Subcomodule.mem_bot]
    refine ⟨fun ⟨hm0, x, hx⟩ ↦ ?_, fun hm ↦ by subst hm; exact ⟨map_zero e, 0, map_zero e⟩⟩
    subst hx; rw [← Hom.ext_iff.mp he.eq x, mul_apply, hm0]
  · ext m; simp only [Subcomodule.mem_top, iff_true]
    refine Subcomodule.mem_sup.mpr
      ⟨(1 - e) m, ker_eq_range_one_sub he ▸ Hom.mem_range_self (1 - e) m,
        e m, Hom.mem_range_self e m, by rw [sub_apply, one_apply, sub_add_cancel]⟩
end Idempotent
end TauCeti.Comodule.End

/-! ### 3. External Direct Sums and Cleanness of the Countable Forward Shift -/

namespace DirectSum

section Comodule
variable {R : Type u} {C : Type v} {ι : Type w} {M : ι → Type x} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

private theorem lof_eq_of_decidableEq (d₁ d₂ : DecidableEq ι) (i : ι) :
    @DirectSum.lof R _ ι M _ _ d₁ i = @DirectSum.lof R _ ι M _ _ d₂ i := by
  refine LinearMap.ext fun m ↦ DirectSum.ext_component R fun j ↦ ?_
  rw [@DirectSum.component.of R _ ι M _ _ d₁ j i m,
    @DirectSum.component.of R _ ι M _ _ d₂ j i m]
  by_cases h : i = j <;> simp [h]

private theorem transport_coassoc {P Q : Type*} [AddCommMonoid P] [Module R P]
    [TauCeti.Comodule R C P] [AddCommMonoid Q] [Module R Q]
    (ρQ : Q →ₗ[R] Q ⊗[R] C) (f : P →ₗ[R] Q)
    (hcomp : ρQ ∘ₗ f = TensorProduct.map f LinearMap.id ∘ₗ
      TauCeti.Comodule.coact (R := R) (C := C) (M := P)) (p : P) :
    TensorProduct.assoc R Q C C (ρQ.rTensor C (ρQ (f p))) =
      Coalgebra.comul.lTensor Q (ρQ (f p)) := by
  have hcoact : ρQ (f p) =
      TensorProduct.map f LinearMap.id (TauCeti.Comodule.coact (R := R) (C := C) (M := P) p) :=
    LinearMap.congr_fun hcomp p
  rw [hcoact]
  have h := congrArg (TensorProduct.map f
      (TensorProduct.map (LinearMap.id : C →ₗ[R] C) (LinearMap.id : C →ₗ[R] C)))
    (TauCeti.Comodule.coassoc_apply (R := R) (C := C) (M := P) p)
  rw [TensorProduct.map_map_assoc] at h
  simpa [LinearMap.rTensor_map, LinearMap.lTensor_map, hcomp] using h

variable [∀ i, TauCeti.Comodule R C (M i)]

/-- The coproduct right coaction on an external direct sum `⨁ i, M i` of right `C`-comodules. -/
noncomputable def directSumCoact : (⨁ i, M i) →ₗ[R] (⨁ i, M i) ⊗[R] C :=
  let d := Classical.decEq ι
  @DirectSum.toModule R _ ι M _ _ d ((⨁ i, M i) ⊗[R] C) _ _ fun i ↦
    (@DirectSum.lof R _ ι M _ _ d i).rTensor C ∘ₗ
      TauCeti.Comodule.coact (R := R) (C := C) (M := M i)

@[simp] theorem directSumCoact_lof [dec : DecidableEq ι] (i : ι) (m : M i) :
    directSumCoact (R := R) (C := C) (DirectSum.lof R ι M i m) =
      (DirectSum.lof R ι M i).rTensor C
        (TauCeti.Comodule.coact (R := R) (C := C) (M := M i) m) := by
  have hlof := lof_eq_of_decidableEq (R := R) (M := M) dec (Classical.decEq ι) i
  rw [LinearMap.congr_fun hlof m, hlof]
  exact @DirectSum.toModule_lof R _ ι M _ _ (Classical.decEq ι) ((⨁ i, M i) ⊗[R] C) _ _ _ i m

private theorem directSumCoact_coassoc :
    TensorProduct.assoc R (⨁ i, M i) C C ∘ₗ
        (directSumCoact (R := R) (C := C) (M := M)).rTensor C ∘ₗ
          directSumCoact (R := R) (C := C) (M := M) =
      Coalgebra.comul.lTensor (⨁ i, M i) ∘ₗ directSumCoact (R := R) (C := C) (M := M) := by
  classical
  exact DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦
    transport_coassoc (C := C) (directSumCoact (R := R) (C := C) (M := M))
      (DirectSum.lof R ι M i) (LinearMap.ext fun x ↦ directSumCoact_lof i x) m

private theorem directSumCoact_counit :
    Coalgebra.counit.lTensor (⨁ i, M i) ∘ₗ directSumCoact (R := R) (C := C) (M := M) =
      (TensorProduct.mk R (⨁ i, M i) R).flip 1 := by
  classical
  refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ ?_
  simp only [LinearMap.comp_apply, directSumCoact_lof, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  rw [LinearMap.lTensor_rTensor_comm, TauCeti.Comodule.lTensor_counit_coact, LinearMap.rTensor_tmul]

/-- The external direct sum `⨁ i, M i` of right `C`-comodules carries the coproduct right
`C`-comodule structure. -/
noncomputable instance instComodule : TauCeti.Comodule R C (⨁ i, M i) where
  coact := directSumCoact (R := R) (C := C) (M := M)
  coassoc := by exact directSumCoact_coassoc
  lTensor_counit_comp_coact := by exact directSumCoact_counit

@[simp] theorem coact_lof [DecidableEq ι] (i : ι) (m : M i) :
    TauCeti.Comodule.coact (R := R) (C := C) (DirectSum.lof R ι M i m) =
      (DirectSum.lof R ι M i).rTensor C
        (TauCeti.Comodule.coact (R := R) (C := C) (M := M i) m) := directSumCoact_lof i m

variable (R C M) in
/-- Canonical inclusion of the `i`-th summand into `⨁ j, M j` as a morphism of right
`C`-comodules. -/
noncomputable def lofComodHom [DecidableEq ι] (i : ι) :
    TauCeti.Comodule.Hom R C (M i) (⨁ j, M j) where
  toLinearMap := DirectSum.lof R ι M i
  map_coact := LinearMap.ext fun m ↦ (directSumCoact_lof i m).symm

@[simp] theorem lofComodHom_toLinearMap [DecidableEq ι] (i : ι) :
    (lofComodHom R C M i).toLinearMap = DirectSum.lof R ι M i := (rfl)

@[simp, grind =] theorem lofComodHom_apply [DecidableEq ι] (i : ι) (m : M i) :
    lofComodHom R C M i m = DirectSum.lof R ι M i m := (rfl)

/-- Universal coproduct map out of `⨁ i, M i` in the category of right `C`-comodules. -/
noncomputable def toComodHom {N : Type y} [AddCommMonoid N] [Module R N] [TauCeti.Comodule R C N]
    (φ : ∀ i, TauCeti.Comodule.Hom R C (M i) N) : TauCeti.Comodule.Hom R C (⨁ i, M i) N :=
  let d := Classical.decEq ι
  { toLinearMap := @DirectSum.toModule R _ ι M _ _ d N _ _ fun i ↦ (φ i).toLinearMap
    map_coact := by
      let _ : DecidableEq ι := d
      refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ ?_
      simp only [LinearMap.comp_apply, coact_lof]
      have hcomp : (@DirectSum.toModule R _ ι M _ _ d N _ _ fun j ↦ (φ j).toLinearMap) ∘ₗ
          DirectSum.lof R ι M i = (φ i).toLinearMap :=
        LinearMap.ext fun x ↦ by rw [LinearMap.comp_apply]; exact DirectSum.toModule_lof R i x
      rw [← LinearMap.rTensor_def, ← LinearMap.rTensor_comp_apply, hcomp, LinearMap.rTensor_def,
        (φ i).map_coact_apply m]
      exact congrArg (TauCeti.Comodule.coact (R := R) (C := C) (M := N))
        (LinearMap.congr_fun hcomp m).symm }

@[simp, grind =] theorem toComodHom_lof [dec : DecidableEq ι] {N : Type y} [AddCommMonoid N]
    [Module R N] [TauCeti.Comodule R C N] (φ : ∀ i, TauCeti.Comodule.Hom R C (M i) N)
    (i : ι) (m : M i) : toComodHom φ (DirectSum.lof R ι M i m) = φ i m := by
  rw [LinearMap.congr_fun (lof_eq_of_decidableEq (R := R) (M := M) dec (Classical.decEq ι) i) m]
  exact @DirectSum.toModule_lof R _ ι M _ _ (Classical.decEq ι) N _ _
    (fun j ↦ (φ j).toLinearMap) i m

@[simp] theorem toComodHom_comp_lofComodHom [DecidableEq ι] {N : Type y} [AddCommMonoid N]
    [Module R N] [TauCeti.Comodule R C N] (φ : ∀ i, TauCeti.Comodule.Hom R C (M i) N) (i : ι) :
    (toComodHom φ).comp (lofComodHom R C M i) = φ i := by ext; simp

/-- Two comodule morphisms out of `⨁ i, M i` are equal when they agree on every summand. -/
theorem comoduleHom_ext [DecidableEq ι] {N : Type y} [AddCommMonoid N] [Module R N]
    [TauCeti.Comodule R C N] {f g : TauCeti.Comodule.Hom R C (⨁ i, M i) N}
    (h : ∀ i (m : M i), f (DirectSum.lof R ι M i m) = g (DirectSum.lof R ι M i m)) : f = g :=
  TauCeti.Comodule.Hom.toLinearMap_injective <|
    DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ h i m
end Comodule

section ShiftClean
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommGroup M] [Module R M]
  [TauCeti.Comodule R C M]

variable (R C M) in
/-- The unilateral forward shift endomorphism on the countable direct sum `⨁ _ : ℕ, M`, sending
the `n`-th summand into the `(n + 1)`-st summand. -/
noncomputable def comodShift : TauCeti.Comodule.End R C (⨁ _ : ℕ, M) :=
  toComodHom fun n : ℕ ↦ lofComodHom R C (fun _ : ℕ ↦ M) (n + 1)

@[simp, grind =] theorem comodShift_lof (n : ℕ) (m : M) :
    comodShift R C M (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) n m) =
      DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (n + 1) m := by
  rw [comodShift, toComodHom_lof, lofComodHom_apply]

private noncomputable def comodShiftParityIdempotent : TauCeti.Comodule.End R C (⨁ _ : ℕ, M) :=
  toComodHom fun n : ℕ ↦
    if n % 2 = 0 then lofComodHom R C (fun _ : ℕ ↦ M) n
    else lofComodHom R C (fun _ : ℕ ↦ M) (n + 1) - lofComodHom R C (fun _ : ℕ ↦ M) (n - 1)

private theorem comodShiftParityIdempotent_even (k : ℕ) (m : M) :
    comodShiftParityIdempotent (R := R) (C := C) (M := M)
        (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m) =
      DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m := by
  simp only [comodShiftParityIdempotent, toComodHom_lof, Nat.mul_mod_right, ↓reduceIte,
    lofComodHom_apply]

private theorem comodShiftParityIdempotent_odd (k : ℕ) (m : M) :
    comodShiftParityIdempotent (R := R) (C := C) (M := M)
        (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k + 1) m) =
      DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * (k + 1)) m -
        DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m := by
  rw [comodShiftParityIdempotent, toComodHom_lof]
  split_ifs with h
  · omega
  · have hsucc : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [sub_eq_add_neg, TauCeti.Comodule.Hom.add_apply, lofComodHom_apply, hsucc]
    have hneg : (-lofComodHom R C (fun _ : ℕ ↦ M) (2 * k + 1 - 1)) m =
        -DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m := by
      change (-1 : R) • lofComodHom R C (fun _ : ℕ ↦ M) (2 * k) m = _
      rw [lofComodHom_apply, neg_one_smul]
    rw [hneg, ← sub_eq_add_neg]

/-- **Ó Searcóid's shift cleanness theorem** for right comodules: over any commutative ring `R` and
coalgebra `C`, the unilateral forward shift `DirectSum.comodShift R C M` is a clean element of
`TauCeti.Comodule.End R C (⨁ _ : ℕ, M)`. -/
theorem isCleanElem_comodShift : Ring.IsCleanElem (comodShift R C M) := by
  set s := comodShift R C M
  set e := comodShiftParityIdempotent (R := R) (C := C) (M := M)
  set u := s - e
  have he : IsIdempotentElem e := comoduleHom_ext fun n m ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp [e, comodShiftParityIdempotent_even]
    · simp [e, comodShiftParityIdempotent_odd, map_sub, comodShiftParityIdempotent_even]
  have hu_even (k : ℕ) (m : M) :
      u (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m) =
        DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k + 1) m -
          DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m := by
    simp [u, s, e, comodShiftParityIdempotent_even]
  have hu_odd (k : ℕ) (m : M) :
      u (DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k + 1) m) =
        DirectSum.lof R ℕ (fun _ : ℕ ↦ M) (2 * k) m := by
    have hsucc : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    simp only [u, TauCeti.Comodule.End.sub_apply, s, comodShift_lof, hsucc, e,
      comodShiftParityIdempotent_odd]; abel
  have hu_right : u * (u + 1) = 1 := comoduleHom_ext fun n m ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp only [TauCeti.Comodule.End.mul_apply, TauCeti.Comodule.Hom.add_apply,
        TauCeti.Comodule.End.one_apply, hu_even, sub_add_cancel, hu_odd]
    · simp only [TauCeti.Comodule.End.mul_apply, TauCeti.Comodule.Hom.add_apply,
        TauCeti.Comodule.End.one_apply, hu_odd, map_add, hu_even]; abel
  have hu_left : (u + 1) * u = 1 := comoduleHom_ext fun n m ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp only [TauCeti.Comodule.End.mul_apply, map_sub, TauCeti.Comodule.Hom.add_apply,
        TauCeti.Comodule.End.one_apply, hu_even, hu_odd]; abel
    · simp only [TauCeti.Comodule.End.mul_apply, TauCeti.Comodule.Hom.add_apply,
        TauCeti.Comodule.End.one_apply, hu_odd, hu_even]; abel
  exact ⟨e, u, he, ⟨⟨u, u + 1, hu_right, hu_left⟩, rfl⟩, (add_sub_cancel e s).symm⟩
end ShiftClean
end DirectSum

/-! ### 4. Wisbauer's `α`-Map and Cyclic Convolution-Dual Orbits -/

namespace Coalgebra

section AlphaMap
variable {R : Type u} {C : Type v} {N : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [AddCommMonoid N] [Module R N]

variable (R C N) in
/-- Wisbauer's canonical linear map `α_N : N ⊗[R] C →ₗ[R] ((C →ₗ[R] R) →ₗ[R] N)` sending
`n ⊗ₜ c` to `f ↦ f c • n`. -/
noncomputable def alphaMap : N ⊗[R] C →ₗ[R] ((C →ₗ[R] R) →ₗ[R] N) :=
  (_root_.LinearMap.tensorComponent (R := R) (M := N) (N := C)).flip

/-- Evaluating `Coalgebra.alphaMap` at `f` contracts the right tensor factor with `f`. -/
theorem alphaMap_apply (z : N ⊗[R] C) (f : C →ₗ[R] R) :
    alphaMap R C N z f = _root_.LinearMap.tensorComponent f z := (rfl)

@[simp, grind =] theorem alphaMap_tmul_apply (n : N) (c : C) (f : C →ₗ[R] R) :
    alphaMap R C N (n ⊗ₜ[R] c) f = f c • n := _root_.LinearMap.tensorComponent_tmul f n c

@[simp] theorem alphaMap_rTensor_apply {M : Type x} [AddCommMonoid M] [Module R M]
    (g : M →ₗ[R] N) (z : M ⊗[R] C) (f : C →ₗ[R] R) :
    alphaMap R C N (g.rTensor C z) f = g (alphaMap R C M z f) :=
  _root_.LinearMap.tensorComponent_rTensor f g z

/-- When `C` is projective as an `R`-module, Wisbauer's `α`-map `alphaMap R C N` is injective for
every `R`-module `N`. -/
theorem alphaMap_injective_of_projective [Module.Projective R C] :
    Function.Injective (alphaMap R C N) := fun _ _ hxy ↦
  TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun f ↦ LinearMap.congr_fun hxy f
end AlphaMap
end Coalgebra

namespace TauCeti.Comodule

section ConvOrbitSemiring
variable {R : Type u} {C : Type v} {M : Type w} {P : Type x} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]
  [AddCommMonoid P] [Module R P] [Comodule R C P]

variable (R C) in
/-- The cyclic convolution-dual orbit `C* · m` of `m : M` as an `R`-submodule of `M`, with carrier
`{x : M | ∃ f : C →ₗ[R] R, coactComponent f m = x}`. -/
noncomputable def convOrbit (m : M) : Submodule R M :=
  LinearMap.range (Coalgebra.alphaMap R C M (coact (R := R) (C := C) (M := M) m))

@[simp, grind =] theorem mem_convOrbit_iff {m x : M} :
    x ∈ convOrbit R C m ↔ ∃ f : C →ₗ[R] R, coactComponent (R := R) (C := C) f m = x := by
  rw [convOrbit, LinearMap.mem_range]; simp only [Coalgebra.alphaMap_apply, ← coactComponent_apply]

/-- Every element belongs to its own cyclic convolution-dual orbit via the counit functional. -/
theorem self_mem_convOrbit (m : M) : m ∈ convOrbit R C m :=
  mem_convOrbit_iff.mpr ⟨Coalgebra.counit, by simp [coactComponent_counit]⟩

/-- Cyclic convolution-dual orbits are stable under `coactComponent g` for every `g : C →ₗ[R] R`. -/
theorem coactComponent_mem_convOrbit {m x : M} (hx : x ∈ convOrbit R C m) (g : C →ₗ[R] R) :
    coactComponent (R := R) (C := C) g x ∈ convOrbit R C m := by
  obtain ⟨f, rfl⟩ := mem_convOrbit_iff.mp hx
  exact mem_convOrbit_iff.mpr ⟨g ∘ₗ _root_.LinearMap.tensorComponent f ∘ₗ Coalgebra.comul,
    (coactComponent_coactComponent g f m).symm⟩

/-- Every subcomodule containing `m` contains its cyclic convolution-dual orbit `convOrbit R C m`.
-/
theorem convOrbit_le_of_mem {S : Subcomodule R C M} {m : M} (hm : m ∈ S) :
    convOrbit R C m ≤ S.toSubmodule := by
  intro x hx; obtain ⟨f, rfl⟩ := mem_convOrbit_iff.mp hx
  rw [coactComponent_apply, _root_.LinearMap.tensorComponent_def, LinearMap.comp_apply]
  exact S.rid_lTensor_coact_mem f hm

/-- Right comodule morphisms carry cyclic convolution-dual orbits to cyclic convolution-dual
orbits. -/
theorem Hom.map_convOrbit (h : Hom R C M P) (m : M) :
    (convOrbit R C m).map h.toLinearMap = convOrbit R C (h m) := by
  ext p; simp only [Submodule.mem_map, mem_convOrbit_iff, Hom.coe_toLinearMap]
  refine ⟨fun ⟨x, ⟨f, hf⟩, hx⟩ ↦ ⟨f, ?_⟩, fun ⟨f, hf⟩ ↦ ⟨coactComponent f m, ⟨f, rfl⟩, ?_⟩⟩
  · subst hf hx
    simpa only [convolutionAction_apply, WithConv.ofConv_toConv, ← coactComponent_apply] using
      (h.map_convolutionAction (WithConv.toConv f) m).symm
  · subst hf
    simpa only [convolutionAction_apply, WithConv.ofConv_toConv, ← coactComponent_apply] using
      h.map_convolutionAction (WithConv.toConv f) m
end ConvOrbitSemiring

section ConvOrbitRing
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommGroup M] [Module R M] [Comodule R C M]

variable (R C) in
/-- Wisbauer's orbit subcomodule theorem: if `Coalgebra.alphaMap R C (M ⧸ convOrbit R C m)` is
injective, then the cyclic convolution-dual orbit `convOrbit R C m` is a subcomodule of `M`. -/
noncomputable def convOrbitSubcomodule (m : M)
    (hα : Function.Injective (Coalgebra.alphaMap R C (M ⧸ convOrbit R C m))) :
    Subcomodule R C M :=
  Subcomodule.ofSubmodule (convOrbit R C m) fun x hx ↦ by
    let : AddCommGroup C := Module.addCommMonoidToAddCommGroup R (M := C)
    change coact (R := R) (C := C) (M := M) x ∈
      LinearMap.range (LinearMap.rTensor C (convOrbit R C m).subtype)
    rw [← rTensor_mkQ, LinearMap.mem_ker]
    apply hα; rw [map_zero]; ext g
    rw [LinearMap.zero_apply, Coalgebra.alphaMap_rTensor_apply, Coalgebra.alphaMap_apply,
      ← coactComponent_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact coactComponent_mem_convOrbit hx g

@[simp] theorem convOrbitSubcomodule_toSubmodule (m : M)
    (hα : Function.Injective (Coalgebra.alphaMap R C (M ⧸ convOrbit R C m))) :
    (convOrbitSubcomodule R C m hα).toSubmodule = convOrbit R C m := (rfl)

@[simp, grind =] theorem mem_convOrbitSubcomodule_iff {m x : M}
    (hα : Function.Injective (Coalgebra.alphaMap R C (M ⧸ convOrbit R C m))) :
    x ∈ convOrbitSubcomodule R C m hα ↔ x ∈ convOrbit R C m := Iff.rfl

@[simp] theorem convOrbitSubcomodule_le_iff {m : M}
    (hα : Function.Injective (Coalgebra.alphaMap R C (M ⧸ convOrbit R C m)))
    {S : Subcomodule R C M} : convOrbitSubcomodule R C m hα ≤ S ↔ m ∈ S :=
  ⟨fun h ↦ h (self_mem_convOrbit m), fun hm ↦
    Subcomodule.toSubmodule_le_toSubmodule.mp (convOrbit_le_of_mem hm)⟩
end ConvOrbitRing
end TauCeti.Comodule
