module

public import PaperLib.CategoryTheory.Abelian.ObjectLength.Basic
public import PaperLib.RingTheory.SimpleModule.Socle
public import TauCeti.RingTheory.Jacobson.Module

/-!
# Categorical and Module Socle, Radical, Uniserial Objects, and Subobject-Closed Classes

Building on `PaperLib.CategoryTheory.Abelian.ObjectLength.Basic`, this module develops module
and categorical socle, Jacobson radical, top quotient, uniserial, local, and colocal objects,
disjoint biproduct joins, coatom simplicity, and the Galois closure of subobject-closed object
classes in abelian categories.

## Main declarations

* `TauCeti.socle_eq_sSup_isAtom`, `TauCeti.socle_eq_bot_iff_subsingleton`,
  `Module.jacobson_def`, `Module.map_jacobson_linearEquiv`,
  `Module.jacobson_eq_top_iff_subsingleton`, `Module.topQuotient`, `LinearEquiv.topQuotientEquiv`,
  `Module.IsUniserial`: module socle, Jacobson radical, top quotient, and uniserial modules.
* `CategoryTheory.Subobject.socle`, `CategoryTheory.Subobject.radical`,
  `CategoryTheory.topQuotient`, `CategoryTheory.IsUniserialObject`,
  `CategoryTheory.IsLocalObject`, `CategoryTheory.IsColocalObject`,
  `CategoryTheory.Subobject.biprodIsoSup`,
  `CategoryTheory.Subobject.simple_cokernel_arrow_iff_isCoatom`: categorical socle, radical, top
  quotient, disjoint biproduct joins, and uniserial/local/colocal criteria.
* `CategoryTheory.ObjectProperty.IsSubobjectClosedClass`,
  `CategoryTheory.ObjectProperty.subobjectClassClosure`,
  `CategoryTheory.ObjectProperty.subobjectClassClosure_le_iff`,
  `CategoryTheory.ObjectProperty.subobjectClassClosure_sup_iff`: subobject-closed classes and
  Galois subobject closure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ZeroObject

/-! ### Module socle, Jacobson radical, top quotient, and uniserial modules -/

section ModuleInvariants

namespace TauCeti

/-- The module socle `TauCeti.socle R M` equals the supremum of all atoms of `Submodule R M`. -/
theorem socle_eq_sSup_isAtom (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    TauCeti.socle R M = SupSet.sSup {S : Submodule R M | IsAtom S} := by
  rw [TauCeti.socle_eq_sSup]
  congr 1; ext S; exact isSimpleModule_iff_isAtom

/-- Over an Artinian module `M`, `TauCeti.socle R M = ⊥` holds if and only if `M` is a
subsingleton. -/
theorem socle_eq_bot_iff_subsingleton {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsArtinian R M] : TauCeti.socle R M = ⊥ ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ TauCeti.socle_eq_bot_of_subsingleton⟩
  by_contra hM
  rw [not_subsingleton_iff_nontrivial] at hM
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (α := Submodule R M)
  have hle : S ≤ TauCeti.socle R M := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hS)
  rw [h, le_bot_iff] at hle
  exact hS.1 hle

end TauCeti

namespace Module

/-- Definitional formula for `Module.jacobson R M` as the infimum of all coatoms of
`Submodule R M`. -/
theorem jacobson_def (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Module.jacobson R M = InfSet.sInf {m : Submodule R M | IsCoatom m} :=
  rfl

/-- Mapping `Module.jacobson R M` along any `R`-linear equivalence `e : M ≃ₗ[R] M'` yields
`Module.jacobson R M'`. -/
@[simp, grind =]
theorem map_jacobson_linearEquiv {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    Submodule.map (e : M →ₗ[R] M') (Module.jacobson R M) = Module.jacobson R M' :=
  Module.map_jacobson_of_bijective e.bijective

/-- Over a Noetherian module `M`, `Module.jacobson R M = ⊤` holds if and only if `M` is a
subsingleton. -/
theorem jacobson_eq_top_iff_subsingleton {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [IsNoetherian R M] : Module.jacobson R M = ⊤ ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ Subsingleton.elim _ _⟩
  by_contra hM
  rw [not_subsingleton_iff_nontrivial] at hM
  have : WellFoundedGT (Submodule R M) := isNoetherian_iff.mp inferInstance
  exact (Module.jacobson_lt_top R M).ne h

/-- The top quotient `M ⧸ Module.jacobson R M` of a left `R`-module `M`. -/
abbrev topQuotient (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Type _ :=
  M ⧸ Module.jacobson R M

/-- Definitional formula for `Module.topQuotient R M`. -/
theorem topQuotient_def (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Module.topQuotient R M = (M ⧸ Module.jacobson R M) :=
  rfl

end Module

namespace LinearEquiv

/-- Canonical `R`-linear equivalence on top quotients induced by `e : M ≃ₗ[R] M'`. -/
def topQuotientEquiv {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    Module.topQuotient R M ≃ₗ[R] Module.topQuotient R M' :=
  Submodule.Quotient.equiv (Module.jacobson R M) (Module.jacobson R M') e
    (Module.map_jacobson_linearEquiv e)

/-- Definitional formula for `LinearEquiv.topQuotientEquiv e`. -/
theorem topQuotientEquiv_def {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    e.topQuotientEquiv = Submodule.Quotient.equiv (Module.jacobson R M) (Module.jacobson R M') e
      (Module.map_jacobson_linearEquiv e) :=
  rfl

/-- Evaluation of `LinearEquiv.topQuotientEquiv e` on `Submodule.Quotient.mk m`. -/
@[simp, grind =]
theorem topQuotientEquiv_apply_mk {R M M' : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') (m : M) :
    e.topQuotientEquiv (Submodule.Quotient.mk m) = Submodule.Quotient.mk (e m) :=
  rfl

/-- Symmetry of `LinearEquiv.topQuotientEquiv` commutes with `.symm`. -/
@[simp, grind =]
theorem topQuotientEquiv_symm {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    e.topQuotientEquiv.symm = e.symm.topQuotientEquiv := by
  ext ⟨m'⟩
  rfl

/-- `LinearEquiv.topQuotientEquiv` maps the identity linear equivalence to the identity. -/
@[simp, grind =]
theorem topQuotientEquiv_refl (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    (LinearEquiv.refl R M).topQuotientEquiv = LinearEquiv.refl R (Module.topQuotient R M) := by
  ext ⟨m⟩
  rfl

/-- `LinearEquiv.topQuotientEquiv` preserves composition of linear equivalences. -/
@[simp, grind =]
theorem topQuotientEquiv_trans {R M M' M'' : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
    (e₁ : M ≃ₗ[R] M') (e₂ : M' ≃ₗ[R] M'') :
    (e₁.trans e₂).topQuotientEquiv = e₁.topQuotientEquiv.trans e₂.topQuotientEquiv := by
  ext ⟨m⟩
  rfl

end LinearEquiv

namespace Module

/-- A module `M` over a semiring `R` is uniserial if `Submodule R M` is linearly ordered. -/
@[mk_iff]
class IsUniserial (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] : Prop where
  /-- Any two `R`-submodules of `M` are comparable under inclusion. -/
  le_total : ∀ U V : Submodule R M, U ≤ V ∨ V ≤ U

/-- Every submodule `N` of a uniserial module `M` over a semiring `R` is uniserial. -/
theorem IsUniserial.submodule {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.IsUniserial R M] (N : Submodule R M) : Module.IsUniserial R N where
  le_total U V :=
    (Module.IsUniserial.le_total (U.map N.subtype) (V.map N.subtype)).imp
      (Submodule.map_le_map_iff_of_injective N.subtype_injective _ _).mp
      (Submodule.map_le_map_iff_of_injective N.subtype_injective _ _).mp

/-- Every quotient module `M ⧸ N` of a uniserial module `M` over a ring `R` is uniserial. -/
theorem IsUniserial.quotient {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module.IsUniserial R M] (N : Submodule R M) : Module.IsUniserial R (M ⧸ N) where
  le_total U V :=
    (Module.IsUniserial.le_total (U.comap N.mkQ) (V.comap N.mkQ)).imp
      (Submodule.comap_le_comap_iff_of_surjective N.mkQ_surjective).mp
      (Submodule.comap_le_comap_iff_of_surjective N.mkQ_surjective).mp

end Module

end ModuleInvariants

namespace CategoryTheory

/-! ### Categorical socle, radical, top quotient, uniserial, local, and colocal objects -/

section SocleRadicalUniserial

/-- For an object `X` in a category with a zero object whose subobject lattice `Subobject X` is a
complete lattice, the categorical socle `Subobject.socle X` is the supremum of all atoms of
`Subobject X`. -/
noncomputable def Subobject.socle {C : Type*} [Category* C] [HasZeroObject C] (X : C)
    [CompleteLattice (Subobject X)] : Subobject X :=
  SupSet.sSup {S : Subobject X | IsAtom S}

/-- Definitional formula for `Subobject.socle X`. -/
theorem Subobject.socle_def {C : Type*} [Category* C] [HasZeroObject C] (X : C)
    [CompleteLattice (Subobject X)] :
    Subobject.socle X = SupSet.sSup {S : Subobject X | IsAtom S} :=
  rfl

/-- For an object `X` whose subobject lattice `Subobject X` is a complete lattice, the categorical
radical `Subobject.radical X` is the infimum of all coatoms of `Subobject X`. -/
noncomputable def Subobject.radical {C : Type*} [Category* C] (X : C)
    [CompleteLattice (Subobject X)] : Subobject X :=
  InfSet.sInf {M : Subobject X | IsCoatom M}

/-- Definitional formula for `Subobject.radical X`. -/
theorem Subobject.radical_def {C : Type*} [Category* C] (X : C) [CompleteLattice (Subobject X)] :
    Subobject.radical X = InfSet.sInf {M : Subobject X | IsCoatom M} :=
  rfl

/-- `Subobject.radical X` agrees with `Order.radical (Subobject X)`. -/
theorem Subobject.radical_eq_orderRadical {C : Type*} [Category* C] (X : C)
    [CompleteLattice (Subobject X)] :
    Subobject.radical X = Order.radical (Subobject X) :=
  sInf_eq_iInf

/-- In an abelian category `C`, the categorical top (or head) `topQuotient X` of an object `X`
with complete subobject lattice is `cokernel (Subobject.radical X).arrow`. -/
noncomputable def topQuotient {C : Type*} [Category* C] [Abelian C] (X : C)
    [CompleteLattice (Subobject X)] : C :=
  cokernel (Subobject.radical X).arrow

/-- Definitional formula for `topQuotient X`. -/
theorem topQuotient_def {C : Type*} [Category* C] [Abelian C] (X : C)
    [CompleteLattice (Subobject X)] :
    topQuotient X = cokernel (Subobject.radical X).arrow :=
  rfl

/-- An object `X` of a category `C` is uniserial if `Subobject X` is linearly ordered. -/
@[mk_iff]
class IsUniserialObject {C : Type*} [Category* C] (X : C) : Prop where
  /-- Any two subobjects of `X` are comparable. -/
  le_total : ∀ U V : Subobject X, U ≤ V ∨ V ≤ U

/-- An object `X` of a category with zero morphisms is local if `X` is nonzero and `Subobject X`
possesses a coatom containing every proper subobject `U ≠ ⊤`. -/
@[mk_iff]
class IsLocalObject {C : Type*} [Category* C] [HasZeroMorphisms C] (X : C) : Prop where
  /-- A local object is nonzero. -/
  not_isZero : ¬ IsZero X
  /-- Existence of a unique maximal proper subobject containing every proper subobject. -/
  exists_coatom : ∃ M : Subobject X, IsCoatom M ∧ ∀ U : Subobject X, U ≠ ⊤ → U ≤ M

/-- An object `X` of a category with zero morphisms and a zero object is colocal if `X` is nonzero
and `Subobject X` possesses an atom contained in every nonzero subobject `U ≠ ⊥`. -/
@[mk_iff]
class IsColocalObject {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    (X : C) : Prop where
  /-- A colocal object is nonzero. -/
  not_isZero : ¬ IsZero X
  /-- Existence of a unique minimal nonzero subobject contained in every nonzero subobject. -/
  exists_atom : ∃ S : Subobject X, IsAtom S ∧ ∀ U : Subobject X, U ≠ ⊥ → S ≤ U

end SocleRadicalUniserial

section DisjointJoinAndUniserialAbelian

variable {C : Type*} [Category* C] [Abelian C]

/-- If `U, V : Subobject X` satisfy `U ⊓ V = ⊥` in an abelian category, the canonical biproduct
comparison morphism `(U : C) ⊞ (V : C) ⟶ ((U ⊔ V : Subobject X) : C)` is an isomorphism. -/
theorem Subobject.isIso_biprod_desc_ofLE_sup {X : C} {U V : Subobject X} (h : U ⊓ V = ⊥) :
    IsIso (biprod.desc (Subobject.ofLE U (U ⊔ V) le_sup_left)
      (Subobject.ofLE V (U ⊔ V) le_sup_right)) := by
  set f := biprod.desc (Subobject.ofLE U (U ⊔ V) le_sup_left)
    (Subobject.ofLE V (U ⊔ V) le_sup_right)
  have hf_epi : Epi f := by
    have heq : (biprod.isoCoprod (U : C) (V : C)).hom ≫
        coprod.desc (Subobject.ofLE U (U ⊔ V) le_sup_left)
          (Subobject.ofLE V (U ⊔ V) le_sup_right) = f := by ext <;> simp [f]
    rw [← heq]; exact epi_comp _ _
  have hf_mono : Mono f := by
    refine Preadditive.mono_of_cancel_zero _ fun {W} d hd ↦ ?_
    have hd' : d ≫ (f ≫ (U ⊔ V).arrow) = 0 := by rw [← Category.assoc, hd, zero_comp]
    have hfac : f ≫ (U ⊔ V).arrow = biprod.desc U.arrow V.arrow := by ext <;> simp [f]
    rw [hfac] at hd'
    have hdecomp : d ≫ biprod.desc U.arrow V.arrow =
        (d ≫ biprod.fst) ≫ U.arrow + (d ≫ biprod.snd) ≫ V.arrow := by
      have hdesc : biprod.desc U.arrow V.arrow = biprod.fst ≫ U.arrow + biprod.snd ≫ V.arrow := by
        ext <;> simp
      rw [hdesc, Preadditive.comp_add, Category.assoc, Category.assoc]
    have hsum : (d ≫ biprod.fst) ≫ U.arrow + (d ≫ biprod.snd) ≫ V.arrow = 0 := hdecomp ▸ hd'
    have heq : (d ≫ biprod.fst) ≫ U.arrow = (-(d ≫ biprod.snd)) ≫ V.arrow := by
      rw [Preadditive.neg_comp]; exact eq_neg_of_add_eq_zero_left hsum
    have hmem : (U ⊓ V).Factors ((d ≫ biprod.fst) ≫ U.arrow) :=
      (Subobject.inf_factors _).mpr
        ⟨Subobject.factors_comp_arrow _, heq ▸ Subobject.factors_comp_arrow _⟩
    rw [h] at hmem
    have hzero₁ : (d ≫ biprod.fst) ≫ U.arrow = 0 := (Subobject.bot_factors_iff_zero _).mp hmem
    have hd₁ : d ≫ biprod.fst = 0 := (cancel_mono U.arrow).mp (by simpa using hzero₁)
    have hzero₂ : (d ≫ biprod.snd) ≫ V.arrow = 0 := by simpa [hd₁] using hsum
    have hd₂ : d ≫ biprod.snd = 0 := (cancel_mono V.arrow).mp (by simpa using hzero₂)
    exact biprod.hom_ext _ _ (by simpa using hd₁) (by simpa using hd₂)
  exact isIso_of_mono_of_epi f

/-- Canonical isomorphism `(U : C) ⊞ (V : C) ≅ ((U ⊔ V : Subobject X) : C)` when `U ⊓ V = ⊥`. -/
noncomputable def Subobject.biprodIsoSup {X : C} {U V : Subobject X} (h : U ⊓ V = ⊥) :
    (U : C) ⊞ (V : C) ≅ ((U ⊔ V : Subobject X) : C) :=
  have := Subobject.isIso_biprod_desc_ofLE_sup h
  asIso (biprod.desc (Subobject.ofLE U (U ⊔ V) le_sup_left)
    (Subobject.ofLE V (U ⊔ V) le_sup_right))

/-- Forward morphism of `Subobject.biprodIsoSup h`. -/
@[simp, grind =]
theorem Subobject.biprodIsoSup_hom {X : C} {U V : Subobject X} (h : U ⊓ V = ⊥) :
    (Subobject.biprodIsoSup h).hom =
      biprod.desc (Subobject.ofLE U (U ⊔ V) le_sup_left)
        (Subobject.ofLE V (U ⊔ V) le_sup_right) :=
  rfl

/-- Compatibility of `(Subobject.biprodIsoSup h).inv` with the join inclusion `(U ⊔ V).arrow`. -/
@[simp, grind =]
theorem Subobject.biprodIsoSup_inv_comp_desc_arrow {X : C} {U V : Subobject X} (h : U ⊓ V = ⊥) :
    (Subobject.biprodIsoSup h).inv ≫ biprod.desc U.arrow V.arrow = (U ⊔ V).arrow := by
  rw [Iso.inv_comp_eq, Subobject.biprodIsoSup_hom]
  ext <;> simp

/-- In an abelian category, `cokernel U.arrow` is simple if and only if `U` is a coatom. -/
theorem Subobject.simple_cokernel_arrow_iff_isCoatom {X : C} (U : Subobject X) :
    Simple (cokernel U.arrow) ↔ IsCoatom U := by
  let eIci : Set.Icc (kernelSubobject (cokernel.π U.arrow)) (⊤ : Subobject X) ≃o Set.Ici U :=
    { toFun V := ⟨V.val, Set.mem_Ici.mpr (by simpa using V.property.1)⟩
      invFun V := ⟨V.val, by simpa using Set.mem_Ici.mp V.property, le_top⟩
      left_inv _ := rfl, right_inv _ := rfl, map_rel_iff' := Iff.rfl }
  rw [simple_iff_subobject_isSimpleOrder,
    OrderIso.isSimpleOrder_iff ((Subobject.pullbackOrderIsoIcc (cokernel.π U.arrow)).trans eIci),
    Set.isSimpleOrder_Ici_iff_isCoatom]

/-- Uniseriality passes to subobjects along monomorphisms `f : X ⟶ Y` in an abelian category. -/
theorem isUniserialObject_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] [IsUniserialObject Y] :
    IsUniserialObject X where
  le_total U V :=
    (IsUniserialObject.le_total ((Subobject.map f).obj U) ((Subobject.map f).obj V)).imp
      (Subobject.mapOrderIsoIcc f).le_iff_le.mp (Subobject.mapOrderIsoIcc f).le_iff_le.mp

/-- Uniseriality passes to quotients along epimorphisms `g : X ⟶ Y` in an abelian category. -/
theorem isUniserialObject_of_epi {X Y : C} (g : X ⟶ Y) [Epi g] [IsUniserialObject X] :
    IsUniserialObject Y where
  le_total U V :=
    (IsUniserialObject.le_total ((Subobject.pullback g).obj U)
      ((Subobject.pullback g).obj V)).imp
      (Subobject.pullbackOrderIsoIcc g).le_iff_le.mp (Subobject.pullbackOrderIsoIcc g).le_iff_le.mp

/-- Every nonzero Artinian uniserial object in an abelian category is colocal. -/
theorem isColocalObject_of_isArtinianObject_of_isUniserialObject {X : C} (hX : ¬ IsZero X)
    [IsArtinianObject X] [IsUniserialObject X] : IsColocalObject X := by
  have : Nontrivial (Subobject X) := Subobject.nontrivial_of_not_isZero hX
  have : WellFoundedLT (Subobject X) := isArtinianObject.prop_of_is X
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (α := Subobject X)
  refine ⟨hX, S, hS, fun U hU ↦ ?_⟩
  obtain ⟨A, hA, hAU⟩ := (eq_bot_or_exists_atom_le U).resolve_left hU
  rcases IsUniserialObject.le_total A S with hAS | hSA
  · rcases hS.le_iff.mp hAS with rfl | rfl
    · exact (hA.1 rfl).elim
    · exact hAU
  · exact hSA.trans hAU

/-- Every nonzero Noetherian uniserial object in an abelian category is local. -/
theorem isLocalObject_of_isNoetherianObject_of_isUniserialObject {X : C} (hX : ¬ IsZero X)
    [IsNoetherianObject X] [IsUniserialObject X] : IsLocalObject X := by
  have : Nontrivial (Subobject X) := Subobject.nontrivial_of_not_isZero hX
  have : WellFoundedGT (Subobject X) := isNoetherianObject.prop_of_is X
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subobject X)).resolve_left bot_ne_top
  refine ⟨hX, M, hM, fun U hU ↦ ?_⟩
  obtain ⟨Q, hQ, hUQ⟩ := (eq_top_or_exists_le_coatom U).resolve_left hU
  rcases IsUniserialObject.le_total M Q with hMQ | hQM
  · rcases hM.le_iff.mp hMQ with rfl | rfl
    · exact (hQ.1 rfl).elim
    · exact hUQ
  · exact hUQ.trans hQM

end DisjointJoinAndUniserialAbelian

/-! ### Subobject-closed classes and Galois subobject closure -/

namespace ObjectProperty

section SubobjectClosedClasses

variable {C : Type*} [Category* C] [Abelian C]

/-- An object property `P : ObjectProperty C` in an abelian category is subobject-closed if `P`
contains all zero objects, is closed under binary biproducts, and is closed under subobjects. -/
structure IsSubobjectClosedClass (P : ObjectProperty C) : Prop where
  /-- Zero objects belong to `P`. -/
  prop_of_isZero : ∀ {X : C}, IsZero X → P X
  /-- Binary biproducts of objects in `P` belong to `P`. -/
  prop_biprod : ∀ {X Y : C}, P X → P Y → P (X ⊞ Y)
  /-- `P` is closed under monomorphic subobjects. -/
  isClosedUnderSubobjects : P.IsClosedUnderSubobjects

/-- Explicit conjunction characterization of `P.IsSubobjectClosedClass`. -/
theorem isSubobjectClosedClass_iff (P : ObjectProperty C) :
    P.IsSubobjectClosedClass ↔
      (∀ {X : C}, IsZero X → P X) ∧
        (∀ {X Y : C}, P X → P Y → P (X ⊞ Y)) ∧
        P.IsClosedUnderSubobjects :=
  ⟨fun h ↦ ⟨h.prop_of_isZero, h.prop_biprod, h.isClosedUnderSubobjects⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Every subobject-closed class is closed under isomorphisms. -/
theorem IsSubobjectClosedClass.prop_of_iso {P : ObjectProperty C} (hP : P.IsSubobjectClosedClass)
    {X Y : C} (e : X ≅ Y) (hX : P X) : P Y := by
  have := hP.isClosedUnderSubobjects
  exact P.prop_of_mono e.inv hX

/-- The zero-object class `Limits.IsZero` is subobject-closed. -/
theorem isSubobjectClosedClass_isZero :
    IsSubobjectClosedClass (IsZero (C := C)) where
  prop_of_isZero h := h
  prop_biprod hX hY := (IsZero.iff_id_eq_zero _).mpr
    (biprod.hom_ext _ _ (hX.eq_of_tgt _ _) (hY.eq_of_tgt _ _))
  isClosedUnderSubobjects := inferInstance

/-- The total object class `⊤` is subobject-closed. -/
theorem isSubobjectClosedClass_top : IsSubobjectClosedClass (⊤ : ObjectProperty C) where
  prop_of_isZero _ := trivial
  prop_biprod _ _ := trivial
  isClosedUnderSubobjects := inferInstance

/-- Arbitrary intersections `⨅ i, P i` of subobject-closed classes are subobject-closed. -/
theorem isSubobjectClosedClass_iInf {I : Sort*} {P : I → ObjectProperty C}
    (hP : ∀ i, (P i).IsSubobjectClosedClass) : (⨅ i, P i).IsSubobjectClosedClass where
  prop_of_isZero hZ := by
    simp only [iInf_apply, iInf_Prop_eq]
    exact fun i ↦ (hP i).prop_of_isZero hZ
  prop_biprod hX hY := by
    simp only [iInf_apply, iInf_Prop_eq] at hX hY ⊢
    exact fun i ↦ (hP i).prop_biprod (hX i) (hY i)
  isClosedUnderSubobjects :=
    { prop_of_mono := fun f _ hY ↦ by
        simp only [iInf_apply, iInf_Prop_eq] at hY ⊢
        intro i
        have := (hP i).isClosedUnderSubobjects
        exact (P i).prop_of_mono f (hY i) }

/-- Every Serre subcategory `P` of an abelian category is subobject-closed. -/
theorem isSubobjectClosedClass_of_isSerreClass (P : ObjectProperty C) [P.IsSerreClass] :
    P.IsSubobjectClosedClass where
  prop_of_isZero hZ := P.prop_of_isZero hZ
  prop_biprod hX hY := P.prop_biprod hX hY
  isClosedUnderSubobjects := inferInstance

/-- The Galois subobject closure `P.subobjectClassClosure` of `P : ObjectProperty C`, defined as
the intersection of all subobject-closed classes containing `P`. -/
def subobjectClassClosure (P : ObjectProperty C) : ObjectProperty C :=
  InfSet.sInf {Q : ObjectProperty C | P ≤ Q ∧ Q.IsSubobjectClosedClass}

/-- Definitional formula for `P.subobjectClassClosure`. -/
theorem subobjectClassClosure_def (P : ObjectProperty C) :
    P.subobjectClassClosure =
      InfSet.sInf {Q : ObjectProperty C | P ≤ Q ∧ Q.IsSubobjectClosedClass} :=
  rfl

/-- `P.subobjectClassClosure` is subobject-closed. -/
theorem isSubobjectClosedClass_subobjectClassClosure (P : ObjectProperty C) :
    P.subobjectClassClosure.IsSubobjectClosedClass := by
  rw [subobjectClassClosure_def, sInf_eq_iInf']
  exact isSubobjectClosedClass_iInf fun Q ↦ Q.property.2

/-- Every object property `P` is contained in `P.subobjectClassClosure`. -/
theorem le_subobjectClassClosure (P : ObjectProperty C) : P ≤ P.subobjectClassClosure :=
  le_sInf fun _ hQ ↦ hQ.1

/-- Universal Galois property of `subobjectClassClosure`: for every subobject-closed class `Q`,
`P.subobjectClassClosure ≤ Q` holds if and only if `P ≤ Q`. -/
@[simp, grind =]
theorem subobjectClassClosure_le_iff {P Q : ObjectProperty C} (hQ : Q.IsSubobjectClosedClass) :
    P.subobjectClassClosure ≤ Q ↔ P ≤ Q :=
  ⟨fun h ↦ (le_subobjectClassClosure P).trans h, fun h ↦ sInf_le ⟨h, hQ⟩⟩

/-- **Binary join subobject closure**: for subobject-closed classes `P₁, P₂`, an object `X` belongs
to `(P₁ ⊔ P₂).subobjectClassClosure` if and only if `X` embeds monomorphically into `Y₁ ⊞ Y₂` for
some `Y₁` in `P₁` and `Y₂` in `P₂`. -/
theorem subobjectClassClosure_sup_iff {P₁ P₂ : ObjectProperty C}
    (hP₁ : P₁.IsSubobjectClosedClass) (hP₂ : P₂.IsSubobjectClosedClass) (X : C) :
    (P₁ ⊔ P₂).subobjectClassClosure X ↔
      ∃ (Y₁ Y₂ : C), P₁ Y₁ ∧ P₂ Y₂ ∧ ∃ f : X ⟶ Y₁ ⊞ Y₂, Mono f := by
  let W : ObjectProperty C := fun Z ↦ ∃ (Y₁ Y₂ : C), P₁ Y₁ ∧ P₂ Y₂ ∧ ∃ f : Z ⟶ Y₁ ⊞ Y₂, Mono f
  have hW : W.IsSubobjectClosedClass := by
    refine ⟨fun {Z} hZ ↦ ⟨0, 0, hP₁.prop_of_isZero (isZero_zero C),
      hP₂.prop_of_isZero (isZero_zero C), 0, ⟨fun g₁ g₂ _ ↦ hZ.eq_of_tgt g₁ g₂⟩⟩, ?_, ?_⟩
    · rintro A B ⟨A₁, A₂, hA₁, hA₂, iA, _⟩ ⟨B₁, B₂, hB₁, hB₂, iB, _⟩
      let swapIso : (A₁ ⊞ A₂) ⊞ (B₁ ⊞ B₂) ≅ (A₁ ⊞ B₁) ⊞ (A₂ ⊞ B₂) :=
        { hom := biprod.lift
            (biprod.fst ≫ biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.fst ≫ biprod.inr)
            (biprod.fst ≫ biprod.snd ≫ biprod.inl + biprod.snd ≫ biprod.snd ≫ biprod.inr)
          inv := biprod.lift
            (biprod.fst ≫ biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.fst ≫ biprod.inr)
            (biprod.fst ≫ biprod.snd ≫ biprod.inl + biprod.snd ≫ biprod.snd ≫ biprod.inr)
          hom_inv_id := by ext <;> simp
          inv_hom_id := by ext <;> simp }
      have : Mono (biprod.map iA iB) :=
        ⟨fun g₁ g₂ hg ↦ by
          apply biprod.hom_ext
          · exact (cancel_mono iA).mp (by simpa using hg =≫ biprod.fst)
          · exact (cancel_mono iB).mp (by simpa using hg =≫ biprod.snd)⟩
      have : IsIso swapIso.hom := swapIso.isIso_hom
      refine ⟨A₁ ⊞ B₁, A₂ ⊞ B₂, hP₁.prop_biprod hA₁ hB₁, hP₂.prop_biprod hA₂ hB₂,
        biprod.map iA iB ≫ swapIso.hom, mono_comp _ _⟩
    · exact ⟨fun g _ ⟨Y₁, Y₂, hY₁, hY₂, f, _⟩ ↦ ⟨Y₁, Y₂, hY₁, hY₂, g ≫ f, mono_comp g f⟩⟩
  have hle₁ : (P₁ ⊔ P₂).subobjectClassClosure ≤ W := by
    rw [subobjectClassClosure_le_iff hW, sup_le_iff]
    exact ⟨fun Y₁ hY₁ ↦ ⟨Y₁, 0, hY₁, hP₂.prop_of_isZero (isZero_zero C), biprod.inl, inferInstance⟩,
      fun Y₂ hY₂ ↦ ⟨0, Y₂, hP₁.prop_of_isZero (isZero_zero C), hY₂, biprod.inr, inferInstance⟩⟩
  have hle₂ : W ≤ (P₁ ⊔ P₂).subobjectClassClosure := by
    rintro Z ⟨Y₁, Y₂, hY₁, hY₂, f, _⟩
    have hcl := isSubobjectClosedClass_subobjectClassClosure (P₁ ⊔ P₂)
    have := hcl.isClosedUnderSubobjects
    exact (P₁ ⊔ P₂).subobjectClassClosure.prop_of_mono f
      (hcl.prop_biprod (le_subobjectClassClosure (P₁ ⊔ P₂) Y₁ (Or.inl hY₁))
        (le_subobjectClassClosure (P₁ ⊔ P₂) Y₂ (Or.inr hY₂)))
  exact ⟨fun h ↦ hle₁ X h, fun h ↦ hle₂ X h⟩

/-- For any nonzero object `X` in an abelian category, the isomorphism closure of `{X}` is not
subobject-closed. -/
theorem not_isSubobjectClosedClass_isoClosure_singleton {X : C} (hX : ¬ IsZero X) :
    ¬ (ObjectProperty.singleton X).isoClosure.IsSubobjectClosedClass := by
  intro hcl
  obtain ⟨Y, hY, ⟨e⟩⟩ := hcl.prop_of_isZero (isZero_zero C)
  have hXY : X = Y := by simpa [ObjectProperty.singleton] using hY
  subst hXY
  exact hX (IsZero.of_iso (isZero_zero C) e.symm)

end SubobjectClosedClasses

end ObjectProperty

section NamedSerreSubobjectClosed

variable (C : Type*) [Category* C] [Abelian C]

/-- `isNoetherianObject` is subobject-closed in any abelian category. -/
theorem isSubobjectClosedClass_isNoetherianObject :
    (isNoetherianObject (C := C)).IsSubobjectClosedClass :=
  ObjectProperty.isSubobjectClosedClass_of_isSerreClass _

/-- `isArtinianObject` is subobject-closed in any abelian category. -/
theorem isSubobjectClosedClass_isArtinianObject :
    (isArtinianObject (C := C)).IsSubobjectClosedClass :=
  ObjectProperty.isSubobjectClosedClass_of_isSerreClass _

/-- `isFiniteLengthObject` is subobject-closed in any abelian category. -/
theorem isSubobjectClosedClass_isFiniteLengthObject :
    (isFiniteLengthObject (C := C)).IsSubobjectClosedClass :=
  ObjectProperty.isSubobjectClosedClass_of_isSerreClass _

end NamedSerreSubobjectClosed

end CategoryTheory
