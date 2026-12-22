module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.RingTheory.Derivation.Localization

/-!
# Presheaf and Scheme-Morphism Relative Differentials

Given a morphism of presheaves of commutative rings `φ : S ⟶ F.op ⋙ R` along a functor
`F : C ⥤ D` admitting pointwise left Kan extensions, relative `φ`-derivations into a presheaf of
`R`-modules `M` correspond bijectively to derivations relative to the transposed morphism
`F.op.lan.obj S ⟶ R` on `Dᵒᵖ`. Consequently, every such `φ` admits a universal presheaf of
relative differentials
`PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials φ`, resolving the
general functoriality case of `Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf`.

Applying this construction to the structure morphism
`f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf` of an arbitrary morphism of schemes
`f : X ⟶ S` (without any affineness assumption on `S`) followed by sheafification yields the sheaf
of relative Kähler differentials `AlgebraicGeometry.Scheme.Hom.differentials f` (`Ω_{X/S}`),
equipped with its universal `S`-derivation `f.universalDerivation` and universal property
`f.differentialsHomEquiv`. We prove vanishing of `f.differentials` for open immersions and
establish the canonical comparison isomorphism `differentialsIsoRelativeDifferentials` with
`TauCeti`'s `Scheme.relativeDifferentials R X` when `S = Spec (.of R)`.

## Main declarations

* `PresheafOfModulesOfCommRing.eq_zero_of_colimit`: an additive map on a commutative ring
  satisfying the Leibniz rule vanishes on the image of a colimit of commutative rings once it
  vanishes on every colimit leg.
* `PresheafOfModulesOfCommRing.derivationEquivLan`: bijection between `M.Derivation φ` and
  derivations relative to the Kan-extension transpose `(F.op.lanAdjunction _).homEquiv.symm φ`.
* `PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials`,
  `PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation`,
  `PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal`, and
  `PresheafOfModulesOfCommRing.DifferentialsConstruction.instHasDifferentialsOfHasLeftKanExtension`:
  universal presheaf of relative differentials for general `φ : S ⟶ F.op ⋙ R`.
* `AlgebraicGeometry.Scheme.Hom.Derivation`, `AlgebraicGeometry.Scheme.Hom.presheafDifferentials`,
  `AlgebraicGeometry.Scheme.Hom.differentials`, `AlgebraicGeometry.Scheme.Hom.universalDerivation`,
  and `AlgebraicGeometry.Scheme.Hom.differentialsHomEquiv`: relative derivations, the sheaf
  `Ω_{X/S}`, and its universal property for arbitrary scheme morphisms `f : X ⟶ S`.
* `AlgebraicGeometry.Scheme.Hom.isZero_differentials_of_isOpenImmersion` and
  `AlgebraicGeometry.Scheme.Hom.instSubsingletonSectionsDifferentialsOfIsOpenImmersion`: vanishing
  of `Ω_{X/S}` along open immersions.
* `AlgebraicGeometry.Scheme.Hom.derivationEquivBaseRing` and
  `AlgebraicGeometry.Scheme.Hom.differentialsIsoRelativeDifferentials`: comparison with
  `Scheme.relativeDifferentials R X` when `X` lies over `Spec (.of R)`.
* `AlgebraicGeometry.Scheme.Hom.universalDerivation_ne_zero_spec_polynomial`,
  `AlgebraicGeometry.Scheme.Hom.nontrivial_derivation_spec_polynomial`,
  `AlgebraicGeometry.Scheme.Hom.nontrivial_derivation_spec_polynomial_int`, and
  `AlgebraicGeometry.Scheme.Hom.subsingleton_derivation_id_spec_int`: non-vacuity and
  non-tautology witnesses on `Spec R[X] ⟶ Spec R`, `Spec ℤ[X] ⟶ Spec ℤ`, and `𝟙 (Spec ℤ)`.

## References

* Sukmoon Huh, Min-Gyo Jeong, *Logarithmic vector bundles on the blown-up surface*,
  arXiv:2302.08778 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

/-! ### Part 1: Presheaf differentials along general functors -/

namespace PresheafOfModulesOfCommRing

section ColimitHelper

universe v u

private def kerSubring {B : Type u} [CommRing B] {M : Type v} [AddCommGroup M] [Module B M]
    (d : B →+ M) (hd : ∀ a b : B, d (a * b) = a • d b + b • d a) : Subring B where
  carrier := {b : B | d b = 0}
  mul_mem' {a b} ha hb := by
    change d (a * b) = 0
    rw [hd a b, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by
    change d 1 = 0
    have h1 := hd 1 1
    rw [mul_one, one_smul] at h1
    exact right_eq_add.mp h1
  add_mem' {a b} ha hb := by
    change d (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero d
  neg_mem' {a} ha := by
    change d (-a) = 0
    rw [map_neg, ha, neg_zero]

/-- An additive map on a commutative ring `B` satisfying the Leibniz rule vanishes on the image of
a colimit of commutative rings as soon as it vanishes on every colimit leg. -/
theorem eq_zero_of_colimit {J : Type*} [Category* J] (G : J ⥤ CommRingCat.{u})
    [HasColimit G] {B : CommRingCat.{u}} (α : colimit G ⟶ B)
    {M : Type v} [AddCommGroup M] [Module B M]
    (d : B →+ M) (hd : ∀ a b : B, d (a * b) = a • d b + b • d a)
    (hι : ∀ (j : J) (s : G.obj j), d ((colimit.ι G j ≫ α) s) = 0)
    (x : ↑(colimit G)) : d (α x) = 0 := by
  let K : Subring B := kerSubring d hd
  let ιK : CommRingCat.of K ⟶ B := CommRingCat.ofHom K.subtype
  let c : Cocone G :=
    { pt := CommRingCat.of K
      ι.app j := CommRingCat.ofHom ((colimit.ι G j ≫ α).hom.codRestrict K (fun s ↦ hι j s))
      ι.naturality j₁ j₂ g := by
        ext s
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (colimit.w_assoc G g α) s }
  let lift : colimit G ⟶ CommRingCat.of K := colimit.desc G c
  have hfac : lift ≫ ιK = α := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc_assoc]
    ext s
    rfl
  rw [← hfac, CommRingCat.comp_apply]
  exact (lift x).property

end ColimitHelper

section Lan

universe v u v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {S : Cᵒᵖ ⥤ CommRingCat.{u}} {F : C ⥤ D} {R : Dᵒᵖ ⥤ CommRingCat.{u}}
  [∀ G : Cᵒᵖ ⥤ CommRingCat.{u}, F.op.HasLeftKanExtension G]

section Pointwise

variable [F.op.HasPointwiseLeftKanExtension S]

/-- Derivations of a presheaf of `R`-modules `M` relative to `φ : S ⟶ F.op ⋙ R` correspond
bijectively to derivations relative to the transposed morphism `F.op.lan.obj S ⟶ R` obtained from
the left Kan extension adjunction. -/
noncomputable def derivationEquivLan
    (M : PresheafOfModulesOfCommRing.{v} R) (φ : S ⟶ F.op ⋙ R) :
    M.Derivation φ ≃
      M.Derivation' (((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ) where
  toFun δ :=
    { d := δ.d
      d_mul := δ.d_mul
      d_map := δ.d_map
      d_app := fun {U} a ↦ by
        let φ' : F.op.leftKanExtension S ⟶ R :=
          ((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ
        let iso := F.op.leftKanExtensionObjIsoColimit S U
        change δ.d (φ'.app U a) = 0
        have ha : a = iso.inv (iso.hom a) := (Iso.hom_inv_id_apply iso a).symm
        rw [ha, ← CommRingCat.comp_apply]
        refine eq_zero_of_colimit (CostructuredArrow.proj F.op U ⋙ S)
          (iso.inv ≫ φ'.app U) δ.d δ.d_mul (fun j s ↦ ?_) (iso.hom a)
        rw [← Category.assoc, F.op.ι_leftKanExtensionObjIsoColimit_inv, Category.assoc,
          φ'.naturality j.hom, ← Category.assoc]
        have hunit : (F.op.leftKanExtensionUnit S).app j.left ≫ φ'.app (F.op.obj j.left) =
            φ.app j.left := by
          have h := ((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).apply_symm_apply φ
          rw [Adjunction.homEquiv_unit, Functor.lanAdjunction_unit] at h
          exact NatTrans.congr_app h j.left
        rw [hunit, CommRingCat.comp_apply, δ.d_map, δ.d_app, map_zero]
        rfl }
  invFun δ' :=
    { d := δ'.d
      d_mul := δ'.d_mul
      d_map := δ'.d_map
      d_app := fun {V} s ↦ by
        let φ' := ((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ
        have hunit : φ.app V = (F.op.lanUnit.app S).app V ≫ φ'.app (F.op.obj V) := by
          have h := ((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).apply_symm_apply φ
          rw [Adjunction.homEquiv_unit, Functor.lanAdjunction_unit] at h
          exact (NatTrans.congr_app h V).symm
        rw [hunit, CommRingCat.comp_apply]
        exact δ'.d_app _ }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- The Kan-extension equivalence `derivationEquivLan` preserves the underlying derivation map. -/
@[simp, grind =]
lemma derivationEquivLan_apply_d {M : PresheafOfModulesOfCommRing.{v} R}
    {φ : S ⟶ F.op ⋙ R} (δ : M.Derivation φ) {X : Dᵒᵖ} (b : R.obj X) :
    dsimp% ((derivationEquivLan M φ δ).d b = δ.d b) := by
  rfl

/-- The inverse of `derivationEquivLan` preserves the underlying derivation map. -/
@[simp, grind =]
lemma derivationEquivLan_symm_apply_d {M : PresheafOfModulesOfCommRing.{v} R}
    {φ : S ⟶ F.op ⋙ R}
    (δ' : dsimp% M.Derivation' (((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ))
    {X : Dᵒᵖ} (b : R.obj X) :
    dsimp% (((derivationEquivLan M φ).symm δ').d b = δ'.d b) := by
  rfl

/-- The Kan-extension equivalence `derivationEquivLan` commutes with postcomposition. -/
@[simp, grind =]
lemma derivationEquivLan_postcomp {M N : PresheafOfModulesOfCommRing.{v} R}
    {φ : S ⟶ F.op ⋙ R} (δ : M.Derivation φ) (g : M ⟶ N) :
    dsimp% (derivationEquivLan N φ (δ.postcomp g) = (derivationEquivLan M φ δ).postcomp g) := by
  ext
  rfl

/-- The inverse of `derivationEquivLan` commutes with postcomposition. -/
@[simp, grind =]
lemma derivationEquivLan_symm_postcomp {M N : PresheafOfModulesOfCommRing.{v} R}
    {φ : S ⟶ F.op ⋙ R}
    (δ' : dsimp% M.Derivation' (((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ))
    (g : M ⟶ N) :
    dsimp% ((derivationEquivLan N φ).symm (δ'.postcomp g) =
      ((derivationEquivLan M φ).symm δ').postcomp g) := by
  ext
  rfl

end Pointwise

namespace DifferentialsConstruction

/-- The presheaf of relative differentials associated to a morphism of presheaves of commutative
rings `φ : S ⟶ F.op ⋙ R` when `F.op` admits left Kan extensions. -/
@[expose] noncomputable def relativeDifferentials (φ : S ⟶ F.op ⋙ R) :
    PresheafOfModulesOfCommRing.{u} R :=
  relativeDifferentials' (((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ)

/-- Definitional unfolding of `relativeDifferentials φ` via the Kan-extension transpose of `φ`. -/
lemma relativeDifferentials_def (φ : S ⟶ F.op ⋙ R) :
    relativeDifferentials φ =
      relativeDifferentials' (((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ) :=
  rfl

/-- On each object `X : Dᵒᵖ`, `relativeDifferentials φ` evaluates to the Kähler differentials
of the Kan-extension transpose of `φ` at `X`. -/
@[simp, grind =]
lemma relativeDifferentials_obj (φ : S ⟶ F.op ⋙ R) (X : Dᵒᵖ) :
    dsimp% ((relativeDifferentials φ).obj X =
      CommRingCat.KaehlerDifferential
        ((((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ).app X)) :=
  rfl

section Pointwise

variable [F.op.HasPointwiseLeftKanExtension S]

/-- The universal derivation into `relativeDifferentials φ` for `φ : S ⟶ F.op ⋙ R`. -/
noncomputable def derivation (φ : S ⟶ F.op ⋙ R) :
    (relativeDifferentials φ).Derivation φ :=
  (derivationEquivLan (relativeDifferentials φ) φ).symm
    (derivation' (((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ))

/-- Definitional unfolding of `DifferentialsConstruction.derivation φ`. -/
lemma derivation_def (φ : S ⟶ F.op ⋙ R) :
    derivation φ =
      (derivationEquivLan (relativeDifferentials φ) φ).symm
        (derivation' (((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ)) := by
  rfl

/-- Componentwise formula for `DifferentialsConstruction.derivation φ` in terms of
`CommRingCat.KaehlerDifferential.d`. -/
lemma derivation_d (φ : S ⟶ F.op ⋙ R) {X : Dᵒᵖ} (b : R.obj X) :
    (derivation φ).d b =
      CommRingCat.KaehlerDifferential.d
        (f := (((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ).app X) b := by
  rfl

/-- Universal property of `DifferentialsConstruction.derivation φ` for general
`φ : S ⟶ F.op ⋙ R`. -/
noncomputable def isUniversal (φ : S ⟶ F.op ⋙ R) : (derivation φ).Universal where
  desc {M'} d' :=
    (isUniversal' (((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ)).desc
      (derivationEquivLan M' φ d')
  fac {M'} d' := by
    ext X b
    exact congrArg (fun δ ↦ δ.d b)
      ((isUniversal' (((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ)).fac
        (derivationEquivLan M' φ d'))
  postcomp_injective {M'} α β h :=
    (isUniversal' (((F.op.lanAdjunction CommRingCat.{u}).homEquiv S R).symm φ)).postcomp_injective
      α β (by
        ext X b
        exact Derivation.congr_d h b)

/-- Every morphism of presheaves of commutative rings `φ : S ⟶ F.op ⋙ R` admitting left Kan
extensions along `F.op` has a universal presheaf of relative differentials. -/
instance instHasDifferentialsOfHasLeftKanExtension (φ : S ⟶ F.op ⋙ R) : HasDifferentials φ :=
  ⟨relativeDifferentials φ, derivation φ, ⟨isUniversal φ⟩⟩

end Pointwise

end DifferentialsConstruction

end Lan

end PresheafOfModulesOfCommRing

/-! ### Part 2: Scheme morphism derivations and relative differentials -/

namespace AlgebraicGeometry.Scheme.Hom

universe u

noncomputable section

/-- Every presheaf of commutative rings on a small category admits a pointwise left Kan
extension along any functor between small categories in the same universe. -/
scoped instance instHasPointwiseLeftKanExtensionCommRingCat {C D : Type u} [Category.{u} C]
    [Category.{u} D] (L : C ⥤ D) (G : C ⥤ CommRingCat.{u}) (Y : D) :
    L.HasPointwiseLeftKanExtensionAt G Y :=
  let h1 : HasColimitsOfShape (CostructuredArrow L Y) CommRingCat.{u} :=
    @HasColimitsOfSize.has_colimits_of_shape.{u, u} CommRingCat.{u} _
      CommRingCat.Colimits.hasColimits_commRingCat (CostructuredArrow L Y) _
  @HasColimitsOfShape.has_colimit _ _ _ _ h1 (CostructuredArrow.proj L Y ⋙ G)

section Derivation

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- An `S`-derivation of `𝒪_X` into an `𝒪_X`-module `M` relative to a morphism of schemes
`f : X ⟶ S` is a derivation of the underlying presheaf of modules relative to
`f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf`. -/
@[expose] def Derivation (M : X.Modules) : Type u :=
  PresheafOfModulesOfCommRing.Derivation (R := X.presheaf)
    ((Scheme.Modules.toPresheafOfModules X).obj M)
    (f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf)

namespace Derivation

variable {f} {M N P : X.Modules}

/-- Underlying additive map `Γ(X, U) →+ Γ(M, U)` of `D : f.Derivation M`. -/
@[expose] def d (D : f.Derivation M) {U : X.Opens} : Γ(X, U) →+ Γ(M, U) :=
  PresheafOfModulesOfCommRing.Derivation.d D (X := op U)

/-- Constructor for `Scheme.Hom.Derivation` from compatible local additive maps satisfying the
Leibniz rule and vanishing on pullbacks of sections of `𝒪_S`. -/
def mk' (d : ∀ {U : X.Opens}, Γ(X, U) →+ Γ(M, U))
    (d_mul : ∀ {U : X.Opens} (a b : Γ(X, U)), d (a * b) = a • d b + b • d a)
    (d_map : ∀ {U V : X.Opens} (i : U ⟶ V) (a : Γ(X, V)),
      d (X.presheaf.map i.op a) = M.presheaf.map i.op (d a))
    (d_app : ∀ {V : S.Opens} (s : Γ(S, V)), d (f.app V s) = 0) :
    f.Derivation M where
  d {U} := d (U := U.unop)
  d_mul a b := d_mul a b
  d_map i a := d_map i.unop a
  d_app s := d_app s

/-- Evaluating `Derivation.mk'` on a section recovers the given additive map. -/
@[simp, grind =]
lemma mk'_d (d : ∀ {U : X.Opens}, Γ(X, U) →+ Γ(M, U))
    (d_mul : ∀ {U : X.Opens} (a b : Γ(X, U)), d (a * b) = a • d b + b • d a)
    (d_map : ∀ {U V : X.Opens} (i : U ⟶ V) (a : Γ(X, V)),
      d (X.presheaf.map i.op a) = M.presheaf.map i.op (d a))
    (d_app : ∀ {V : S.Opens} (s : Γ(S, V)), d (f.app V s) = 0)
    {U : X.Opens} (a : Γ(X, U)) :
    (mk' d d_mul d_map d_app).d a = d a := by
  rfl

/-- Two scheme-morphism derivations are equal if they agree on all local sections. -/
@[ext]
lemma ext {D₁ D₂ : f.Derivation M}
    (h : ∀ {U : X.Opens} (a : Γ(X, U)), D₁.d a = D₂.d a) : D₁ = D₂ := by
  refine PresheafOfModulesOfCommRing.Derivation.ext ?_
  funext U
  ext a
  exact h (U := U.unop) a

/-- A relative derivation maps `0` to `0`. -/
@[simp, grind =]
lemma d_zero (D : f.Derivation M) (U : X.Opens) :
    D.d (U := U) 0 = 0 :=
  map_zero D.d

/-- A relative derivation maps `1` to `0`. -/
@[simp, grind =]
lemma d_one (D : f.Derivation M) (U : X.Opens) :
    D.d (U := U) 1 = 0 :=
  PresheafOfModulesOfCommRing.Derivation.d_one D (op U)

/-- A relative derivation preserves addition of local sections. -/
@[simp, grind =]
lemma d_add (D : f.Derivation M) {U : X.Opens} (a b : Γ(X, U)) :
    D.d (a + b) = D.d a + D.d b :=
  map_add D.d a b

/-- A relative derivation preserves negation of local sections. -/
@[simp, grind =]
lemma d_neg (D : f.Derivation M) {U : X.Opens} (a : Γ(X, U)) :
    D.d (-a) = -D.d a :=
  map_neg D.d a

/-- A relative derivation preserves subtraction of local sections. -/
@[simp, grind =]
lemma d_sub (D : f.Derivation M) {U : X.Opens} (a b : Γ(X, U)) :
    D.d (a - b) = D.d a - D.d b :=
  map_sub D.d a b

/-- Leibniz rule for a scheme-morphism relative derivation. -/
@[simp, grind =]
lemma d_mul (D : f.Derivation M) {U : X.Opens} (a b : Γ(X, U)) :
    D.d (a * b) = a • D.d b + b • D.d a :=
  PresheafOfModulesOfCommRing.Derivation.d_mul D a b

/-- A scheme-morphism relative derivation commutes with restriction maps. -/
lemma d_map (D : f.Derivation M) {U V : X.Opens} (i : U ⟶ V) (a : Γ(X, V)) :
    D.d (X.presheaf.map i.op a) = M.presheaf.map i.op (D.d a) :=
  PresheafOfModulesOfCommRing.Derivation.d_map D i.op a

/-- A relative derivation vanishes on sections pulled back along `f.app`. -/
@[simp, grind =]
lemma d_app (D : f.Derivation M) {V : S.Opens} (s : Γ(S, V)) :
    D.d (f.app V s) = 0 :=
  PresheafOfModulesOfCommRing.Derivation.d_app D s

/-- A relative derivation vanishes on sections pulled back along `f.appLE`. -/
@[simp, grind =]
lemma d_appLE (D : f.Derivation M) {V : S.Opens} {U : X.Opens}
    (e : U ≤ f ⁻¹ᵁ V) (s : Γ(S, V)) :
    D.d (f.appLE V U e s) = 0 := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, D.d_map, D.d_app, map_zero]

/-- Postcomposition of a scheme-morphism derivation with a morphism `g : M ⟶ N` in `X.Modules`. -/
def postcomp (D : f.Derivation M) (g : M ⟶ N) : f.Derivation N :=
  PresheafOfModulesOfCommRing.Derivation.postcomp D
    ((Scheme.Modules.toPresheafOfModules X).map g)

/-- Definitional unfolding of `Derivation.postcomp`. -/
lemma postcomp_def (D : f.Derivation M) (g : M ⟶ N) :
    D.postcomp g = PresheafOfModulesOfCommRing.Derivation.postcomp D
      ((Scheme.Modules.toPresheafOfModules X).map g) := by
  rfl

/-- Evaluating a postcomposed derivation on a section applies `g.app U` to `D.d a`. -/
@[simp, grind =]
lemma postcomp_d (D : f.Derivation M) (g : M ⟶ N) {U : X.Opens} (a : Γ(X, U)) :
    (D.postcomp g).d a = g.app U (D.d a) := by
  rfl

/-- Postcomposing a derivation with the identity morphism is the identity. -/
@[simp, grind =]
lemma postcomp_id (D : f.Derivation M) :
    D.postcomp (𝟙 M) = D := by
  ext
  rfl

/-- Postcomposition of derivations is functorial with respect to morphism composition. -/
@[simp, grind =]
lemma postcomp_comp (D : f.Derivation M) (g : M ⟶ N) (h : N ⟶ P) :
    D.postcomp (g ≫ h) = (D.postcomp g).postcomp h := by
  ext
  rfl

/-- Relative derivations `f.Derivation M` form an additive commutative group pointwise on opens. -/
instance instAddCommGroup : AddCommGroup (f.Derivation M) where
  zero := mk' (fun {_} ↦ 0) (fun a b ↦ by simp) (fun i a ↦ by simp) (fun s ↦ rfl)
  add D₁ D₂ := mk' (fun {_} ↦ D₁.d + D₂.d)
    (fun a b ↦ by simp only [AddMonoidHom.add_apply, d_mul, smul_add]; abel)
    (fun i a ↦ by simp [d_map]) (fun s ↦ by simp)
  neg D := mk' (fun {_} ↦ -D.d) (fun a b ↦ by simp [d_mul, add_comm])
    (fun i a ↦ by simp [d_map]) (fun s ↦ by simp)
  sub D₁ D₂ := mk' (fun {_} ↦ D₁.d - D₂.d)
    (fun a b ↦ by simp only [AddMonoidHom.sub_apply, d_mul, smul_sub]; abel)
    (fun i a ↦ by simp [d_map]) (fun s ↦ by simp)
  nsmul n D := mk' (fun {_} ↦ n • D.d)
    (fun a b ↦ by simp only [AddMonoidHom.nsmul_apply, d_mul, nsmul_add, smul_comm n])
    (fun i a ↦ by simp [d_map]) (fun s ↦ by simp)
  zsmul n D := mk' (fun {_} ↦ n • D.d)
    (fun a b ↦ by simp only [AddMonoidHom.zsmul_apply, d_mul, zsmul_add, smul_comm n])
    (fun i a ↦ by simp [d_map]) (fun s ↦ by simp)
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

/-- The zero derivation sends every local section to `0`. -/
@[simp, grind =]
lemma zero_d {U : X.Opens} (a : Γ(X, U)) :
    (0 : f.Derivation M).d a = 0 := by rfl

/-- The sum of two derivations acts pointwise on local sections. -/
@[simp, grind =]
lemma add_d (D₁ D₂ : f.Derivation M) {U : X.Opens} (a : Γ(X, U)) :
    (D₁ + D₂).d a = D₁.d a + D₂.d a := by rfl

/-- The negation of a derivation acts pointwise on local sections. -/
@[simp, grind =]
lemma neg_d (D : f.Derivation M) {U : X.Opens} (a : Γ(X, U)) :
    (-D).d a = -D.d a := by rfl

/-- The difference of two derivations acts pointwise on local sections. -/
@[simp, grind =]
lemma sub_d (D₁ D₂ : f.Derivation M) {U : X.Opens} (a : Γ(X, U)) :
    (D₁ - D₂).d a = D₁.d a - D₂.d a := by rfl

/-- Global sections `Γ(X, ⊤)` act on `f.Derivation M` via `Scheme.Modules.globalSectionsSmul`. -/
instance instModuleGlobalSections : Module Γ(X, ⊤) (f.Derivation M) where
  smul r D := D.postcomp (Scheme.Modules.globalSectionsSmul M r)
  one_smul D := by
    change D.postcomp (Scheme.Modules.globalSectionsSmul M 1) = D
    rw [Scheme.Modules.globalSectionsSmul_one, postcomp_id]
  mul_smul r s D := by
    change D.postcomp (Scheme.Modules.globalSectionsSmul M (r * s)) =
      (D.postcomp (Scheme.Modules.globalSectionsSmul M s)).postcomp
        (Scheme.Modules.globalSectionsSmul M r)
    rw [Scheme.Modules.globalSectionsSmul_mul, postcomp_comp]
  smul_zero r := by
    ext U a
    change ((Scheme.Modules.globalSectionsSmul M r).app U).hom 0 = 0
    exact map_zero _
  smul_add r D₁ D₂ := by
    ext U a
    exact map_add ((Scheme.Modules.globalSectionsSmul M r).app U).hom _ _
  add_smul r s D := by
    ext U a
    change (Scheme.Modules.globalSectionsSmul M (r + s)).app U (D.d a) = _
    rw [Scheme.Modules.globalSectionsSmul_add, Scheme.Modules.Hom.add_app]
    rfl
  zero_smul D := by
    ext U a
    change (Scheme.Modules.globalSectionsSmul M 0).app U (D.d a) = 0
    rw [Scheme.Modules.globalSectionsSmul_zero, Scheme.Modules.Hom.zero_app]
    rfl

/-- Global-section scalar multiplication on derivations restricts `r` to `U` and scales locally. -/
@[simp, grind =]
lemma globalSections_smul_d (r : Γ(X, ⊤)) (D : f.Derivation M) {U : X.Opens} (a : Γ(X, U)) :
    (r • D).d a = X.presheaf.map U.leTop.op r • D.d a := by
  change (Scheme.Modules.globalSectionsSmul M r).app U (D.d a) = _
  rw [Scheme.Modules.globalSectionsSmul_app]
  exact M.smul_apply _ _

/-- Every relative derivation along an open immersion vanishes identically. -/
lemma d_eq_zero_of_isOpenImmersion [IsOpenImmersion f] (D : f.Derivation M)
    {U : X.Opens} (a : Γ(X, U)) : D.d a = 0 := by
  have ha : a = f.appLE (f ''ᵁ U) U (f.preimage_image_eq U).ge ((f.appIso U).inv a) := by
    rw [← f.appIso_hom', Iso.inv_hom_id_apply]
  rw [ha, D.d_appLE]

/-- For an open immersion `f : X ⟶ S`, `f.Derivation M` is a subsingleton. -/
instance instSubsingletonOfIsOpenImmersion [IsOpenImmersion f] :
    Subsingleton (f.Derivation M) where
  allEq D₁ D₂ := by
    ext U a
    rw [d_eq_zero_of_isOpenImmersion D₁ a, d_eq_zero_of_isOpenImmersion D₂ a]

end Derivation

/-- The presheaf of relative differentials associated to a morphism of schemes `f : X ⟶ S`. -/
@[expose] def presheafDifferentials : PresheafOfModulesOfCommRing.{u} X.presheaf :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials
    (f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf)

/-- Definitional unfolding of `f.presheafDifferentials`. -/
lemma presheafDifferentials_def :
    f.presheafDifferentials =
      PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials
        (f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf) :=
  rfl

/-- The sheaf of relative Kähler differentials `Ω_{X/S}` of an arbitrary morphism of schemes
`f : X ⟶ S`, defined as the sheafification of `f.presheafDifferentials`. -/
@[expose] def differentials : X.Modules :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj
    f.presheafDifferentials

/-- Definitional unfolding of `f.differentials` as the sheafification of
`f.presheafDifferentials`. -/
lemma differentials_def :
    f.differentials =
      (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj
        f.presheafDifferentials :=
  rfl

/-- The universal `S`-derivation `d : 𝒪_X ⟶ Ω_{X/S}` of a morphism `f : X ⟶ S`. -/
@[expose] def universalDerivation : f.Derivation f.differentials :=
  (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation
    (f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf)).postcomp
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        f.presheafDifferentials)

/-- Definitional unfolding of `f.universalDerivation`. -/
lemma universalDerivation_def :
    f.universalDerivation =
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation
        (f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf)).postcomp
          ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
            f.presheafDifferentials) :=
  rfl

/-- Universal property of `Ω_{X/S}`: morphisms `f.differentials ⟶ M` of `𝒪_X`-modules
correspond bijectively to relative derivations `f.Derivation M` via postcomposition with
`f.universalDerivation`. -/
def differentialsHomEquiv (M : X.Modules) :
    (f.differentials ⟶ M) ≃ f.Derivation M :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
      f.presheafDifferentials M).trans
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal
      (f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf)).homEquiv _)

/-- Applying `f.differentialsHomEquiv M` to `g` postcomposes `f.universalDerivation` with `g`. -/
@[simp, grind =]
lemma differentialsHomEquiv_apply {M : X.Modules} (g : f.differentials ⟶ M) :
    f.differentialsHomEquiv M g = f.universalDerivation.postcomp g := by
  dsimp only [differentialsHomEquiv, universalDerivation]
  refine (Equiv.trans_apply _ _ _).trans ?_
  refine (PresheafOfModulesOfCommRing.Derivation.Universal.homEquiv_apply _ _).trans ?_
  refine (congrArg _ (Adjunction.homEquiv_unit _ _ _ _)).trans ?_
  rfl

/-- Postcomposing `f.universalDerivation` with the classifying morphism of `D` recovers `D`. -/
@[simp, grind =]
lemma differentialsHomEquiv_symm_fac {M : X.Modules} (D : f.Derivation M) :
    f.universalDerivation.postcomp ((f.differentialsHomEquiv M).symm D) = D := by
  rw [← differentialsHomEquiv_apply, Equiv.apply_symm_apply]

/-- On `f.universalDerivation.d a`, the classifying morphism of `D` evaluates to `D.d a`. -/
@[simp, grind =]
lemma differentialsHomEquiv_symm_app_d {M : X.Modules} (D : f.Derivation M)
    {U : X.Opens} (a : Γ(X, U)) :
    ((f.differentialsHomEquiv M).symm D).app U (f.universalDerivation.d a) = D.d a :=
  congrArg (fun D' ↦ D'.d a) (f.differentialsHomEquiv_symm_fac D)

/-- Under `f.differentialsHomEquiv`, the identity morphism corresponds to
`f.universalDerivation`. -/
@[grind =]
lemma differentialsHomEquiv_id :
    f.differentialsHomEquiv f.differentials (𝟙 f.differentials) = f.universalDerivation := by
  rw [differentialsHomEquiv_apply, Derivation.postcomp_id]

/-- `f.differentialsHomEquiv` intertwines morphism composition with derivation postcomposition. -/
@[grind =]
lemma differentialsHomEquiv_comp {M N : X.Modules} (g : f.differentials ⟶ M) (h : M ⟶ N) :
    f.differentialsHomEquiv N (g ≫ h) = (f.differentialsHomEquiv M g).postcomp h := by
  rw [differentialsHomEquiv_apply, differentialsHomEquiv_apply, Derivation.postcomp_comp]

/-- Two morphisms out of `f.differentials` are equal as soon as they agree on all differentials
`f.universalDerivation.d a` of local sections `a : Γ(X, U)`. -/
@[ext]
lemma differentials_hom_ext {M : X.Modules} {g₁ g₂ : f.differentials ⟶ M}
    (h : ∀ (U : X.Opens) (a : Γ(X, U)),
      g₁.app U (f.universalDerivation.d a) = g₂.app U (f.universalDerivation.d a)) :
    g₁ = g₂ := by
  apply (f.differentialsHomEquiv M).injective
  rw [differentialsHomEquiv_apply, differentialsHomEquiv_apply]
  ext U a
  exact h U a

/-- For an open immersion `f : X ⟶ S`, the sheaf of relative differentials `Ω_{X/S}` is zero. -/
lemma isZero_differentials_of_isOpenImmersion [IsOpenImmersion f] :
    IsZero f.differentials := by
  rw [IsZero.iff_id_eq_zero]
  apply (f.differentialsHomEquiv f.differentials).injective
  exact Subsingleton.elim _ _

/-- Sections of `Ω_{X/S}` vanish for any open immersion `f : X ⟶ S`. -/
instance instSubsingletonSectionsDifferentialsOfIsOpenImmersion [IsOpenImmersion f]
    (U : X.Opens) : Subsingleton Γ(f.differentials, U) where
  allEq s t := by
    have hid : (𝟙 f.differentials : f.differentials ⟶ f.differentials) = 0 :=
      (isZero_differentials_of_isOpenImmersion f).eq_of_src _ _
    have hs := ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app U) hid) s
    have ht := ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app U) hid) t
    simpa using hs.trans ht.symm

/-- For the identity morphism `𝟙 X`, `Ω_{X/X}` is the zero `𝒪_X`-module. -/
lemma isZero_differentials_id (X : Scheme.{u}) :
    IsZero (𝟙 X : X ⟶ X).differentials :=
  isZero_differentials_of_isOpenImmersion (𝟙 X)

end Derivation

/-! ### Comparison with `TauCeti`'s affine-base `Scheme.relativeDifferentials` -/

section BaseRingComparison

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

private lemma baseRing_vanish_on_basicOpen (M : X.Modules) (D : M.Derivation R)
    (r : Γ(Spec (.of R), ⊤))
    (t : Γ(Spec (.of R), (Spec (.of R)).basicOpen r)) :
    D.d ((X ↘ Spec (.of R)).app ((Spec (.of R)).basicOpen r) t) = 0 := by
  let S : Scheme.{u} := Spec (.of R)
  let f : X ⟶ S := X ↘ S
  let U₀ : S.Opens := S.basicOpen r
  have htop : IsAffineOpen (⊤ : S.Opens) := isAffineOpen_top S
  have _ : IsLocalization.Away r Γ(S, U₀) := htop.isLocalization_basicOpen r
  let _ : Module Γ(S, U₀) Γ(M, f ⁻¹ᵁ U₀) :=
    Module.compHom Γ(M, f ⁻¹ᵁ U₀) (f.app U₀).hom
  refine congrFun (IsLocalization.eq_of_leibniz (.powers r)
    (T := Γ(S, U₀)) (N := Γ(M, f ⁻¹ᵁ U₀))
    (δ₁ := fun u ↦ D.d (f.app U₀ u))
    (δ₂ := fun _ ↦ 0)
    (fun u₁ u₂ ↦ ?_) (fun u₁ u₂ ↦ ?_) (fun b ↦ ?_)) t
  · change D.d (f.app U₀ (u₁ * u₂)) =
      f.app U₀ u₁ • D.d (f.app U₀ u₂) + f.app U₀ u₂ • D.d (f.app U₀ u₁)
    rw [map_mul, D.d_mul]
  · exact (add_zero (0 : Γ(M, f ⁻¹ᵁ U₀))).symm.trans
      (congrArg₂ (· + ·) (smul_zero u₁).symm (smul_zero u₂).symm)
  · change D.d (f.app U₀ (algebraMap Γ(S, ⊤) Γ(S, U₀) b)) = 0
    have hb : f.app U₀ (algebraMap Γ(S, ⊤) Γ(S, U₀) b) =
        (X.baseRingToStructurePresheaf R).app (op (f ⁻¹ᵁ U₀))
          ((Scheme.ΓSpecIso (.of R)).hom b) := by
      rw [Scheme.baseRingToStructurePresheaf_app, CommRingCat.comp_apply, CommRingCat.ofHom_apply,
        Scheme.Modules.baseRingToGlobalSections_apply, Iso.hom_inv_id_apply,
        RingHom.algebraMap_toAlgebra]
      exact ConcreteCategory.congr_hom (f.naturality (homOfLE le_top).op) b
    rw [hb]
    exact D.d_app _

/-- Over an affine base `Spec (.of R)`, derivations `(X ↘ Spec (.of R)).Derivation M` correspond
bijectively to `R`-derivations `M.Derivation R`. -/
def derivationEquivBaseRing (M : X.Modules) :
    (X ↘ Spec (.of R)).Derivation M ≃ M.Derivation R where
  toFun D :=
    { d := fun {U} ↦ D.d (U := U.unop)
      d_mul := fun a b ↦ D.d_mul a b
      d_map := fun i a ↦ D.d_map i.unop a
      d_app := fun {U} r ↦ by
        rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply]
        exact D.d_appLE le_top ((Scheme.ΓSpecIso (.of R)).inv r) }
  invFun D :=
    { d := D.d
      d_mul := D.d_mul
      d_map := D.d_map
      d_app := fun {V} s ↦ by
        let S : Scheme.{u} := Spec (.of R)
        let f : X ⟶ S := X ↘ S
        let F : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.presheaf, M.isSheaf⟩
        let ι := { r : Γ(S, ⊤) // S.basicOpen r ≤ V.unop }
        refine TopCat.Sheaf.eq_of_locally_eq' F
          (fun i : ι ↦ f ⁻¹ᵁ S.basicOpen i.val) (f ⁻¹ᵁ V.unop)
          (fun i ↦ homOfLE (f.preimage_mono i.property)) ?_
          (D.d (f.app V.unop s)) 0 fun i ↦ ?_
        · intro x hx
          obtain ⟨r, hrV, hfxr⟩ :=
            (isAffineOpen_top S).exists_basicOpen_le ⟨f x, hx⟩ (Opens.mem_top (f x))
          exact Opens.mem_iSup.mpr ⟨⟨r, hrV⟩, hfxr⟩
        · change M.presheaf.map (homOfLE (f.preimage_mono i.property)).op (D.d (f.app V.unop s)) =
            M.presheaf.map (homOfLE (f.preimage_mono i.property)).op 0
          rw [map_zero]
          have hmap : M.presheaf.map (homOfLE (f.preimage_mono i.property)).op (D.d
            (f.app V.unop s)) =
              D.d (f.app (S.basicOpen i.val) (S.presheaf.map (homOfLE i.property).op s)) :=
            (D.d_map (homOfLE (f.preimage_mono i.property)).op (f.app V.unop s)).symm.trans
              (congrArg D.d (ConcreteCategory.congr_hom (f.naturality
                (homOfLE i.property).op) s).symm)
          rw [hmap]
          exact baseRing_vanish_on_basicOpen R X M D i.val _ }
  left_inv _ := by ext; rfl
  right_inv _ := by
    refine PresheafOfModulesOfCommRing.Derivation.ext ?_
    funext U
    ext a
    rfl

/-- The affine-base derivation equivalence preserves the underlying derivation map. -/
@[simp, grind =]
lemma derivationEquivBaseRing_apply_d {M : X.Modules}
    (D : (X ↘ Spec (.of R)).Derivation M) {U : X.Opens} (a : Γ(X, U)) :
    (derivationEquivBaseRing R X M D).d (X := op U) a = D.d a := by
  rfl

/-- The inverse of the affine-base derivation equivalence preserves the underlying derivation
map. -/
@[simp, grind =]
lemma derivationEquivBaseRing_symm_apply_d {M : X.Modules}
    (D : M.Derivation R) {U : X.Opens} (a : Γ(X, U)) :
    ((derivationEquivBaseRing R X M).symm D).d a = D.d (X := op U) a := by
  rfl

/-- Canonical isomorphism between `(X ↘ Spec (.of R)).differentials` and `TauCeti`'s affine-base
`X.relativeDifferentials R` for any scheme `X` over `Spec (.of R)`. -/
def differentialsIsoRelativeDifferentials :
    (X ↘ Spec (.of R)).differentials ≅ X.relativeDifferentials R where
  hom := ((X ↘ Spec (.of R)).differentialsHomEquiv (X.relativeDifferentials R)).symm
    ((derivationEquivBaseRing R X (X.relativeDifferentials R)).symm (X.universalDerivation R))
  inv := (X.relativeDifferentialsHomEquiv R (X ↘ Spec (.of R)).differentials).symm
    (derivationEquivBaseRing R X (X ↘ Spec (.of R)).differentials
      (X ↘ Spec (.of R)).universalDerivation)
  hom_inv_id := by
    ext U a
    rw [Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply, Scheme.Modules.Hom.id_app,
      AddCommGrpCat.id_apply, differentialsHomEquiv_symm_app_d,
      derivationEquivBaseRing_symm_apply_d]
    exact congrArg (fun D ↦ D.d a)
      (X.relativeDifferentialsHomEquiv_symm_fac R
        (derivationEquivBaseRing R X (X ↘ Spec (.of R)).differentials
          (X ↘ Spec (.of R)).universalDerivation))
  inv_hom_id := by
    apply X.relativeDifferentials_hom_ext R
    intro U a
    have h1 : ((X.relativeDifferentialsHomEquiv R (X ↘ Spec (.of R)).differentials).symm
        (derivationEquivBaseRing R X (X ↘ Spec (.of R)).differentials
          (X ↘ Spec (.of R)).universalDerivation)).val.app U ((X.universalDerivation R).d a) =
        (X ↘ Spec (.of R)).universalDerivation.d (U := U.unop) a :=
      congrArg (fun D ↦ D.d a)
        (X.relativeDifferentialsHomEquiv_symm_fac R
          (derivationEquivBaseRing R X (X ↘ Spec (.of R)).differentials
            (X ↘ Spec (.of R)).universalDerivation))
    change (((X ↘ Spec (.of R)).differentialsHomEquiv (X.relativeDifferentials R)).symm
      ((derivationEquivBaseRing R X (X.relativeDifferentials R)).symm
        (X.universalDerivation R))).app U.unop
      (((X.relativeDifferentialsHomEquiv R (X ↘ Spec (.of R)).differentials).symm
        (derivationEquivBaseRing R X (X ↘ Spec (.of R)).differentials
          (X ↘ Spec (.of R)).universalDerivation)).val.app U ((X.universalDerivation R).d a)) =
      (X.universalDerivation R).d a
    rw [h1, differentialsHomEquiv_symm_app_d, derivationEquivBaseRing_symm_apply_d]

/-- The comparison isomorphism sends `(X ↘ Spec (.of R)).universalDerivation.d a` to
`(X.universalDerivation R).d a`. -/
@[simp, grind =]
lemma differentialsIsoRelativeDifferentials_hom_app_d (U : X.Opens) (a : Γ(X, U)) :
    (differentialsIsoRelativeDifferentials R X).hom.app U
      ((X ↘ Spec (.of R)).universalDerivation.d a) =
      (X.universalDerivation R).d (X := op U) a :=
  differentialsHomEquiv_symm_app_d _ _ a

/-- The inverse comparison isomorphism sends `(X.universalDerivation R).d a` to
`(X ↘ Spec (.of R)).universalDerivation.d a`. -/
@[simp, grind =]
lemma differentialsIsoRelativeDifferentials_inv_app_d (U : X.Opens) (a : Γ(X, U)) :
    (differentialsIsoRelativeDifferentials R X).inv.app U
      ((X.universalDerivation R).d (X := op U) a) =
      (X ↘ Spec (.of R)).universalDerivation.d a :=
  congrArg (fun D ↦ D.d a)
    (X.relativeDifferentialsHomEquiv_symm_fac R
      (derivationEquivBaseRing R X (X ↘ Spec (.of R)).differentials
        (X ↘ Spec (.of R)).universalDerivation))

end BaseRingComparison

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive non-vacuity witness: over any nontrivial commutative ring `R`, the universal
derivation of the affine line `Spec R[X] ⟶ Spec R` is nonzero. -/
theorem universalDerivation_ne_zero_spec_polynomial (R : Type u) [CommRing R] [Nontrivial R] :
    (Spec.algebraMap R (Polynomial R)).universalDerivation ≠ 0 := by
  intro h
  let A : CommRingCat.{u} := .of (Polynomial R)
  let M : ModuleCat.{u} A := .of A Ω[(Polynomial R)⁄R]
  let e : (Spec.algebraMap R (Polynomial R)).differentials ≅ tilde M :=
    differentialsIsoRelativeDifferentials R (Spec A) ≪≫
      TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R A
  let x : Γ(Spec A, ⊤) :=
    ((Spec A).presheaf.map (homOfLE le_top).op).hom ((Scheme.ΓSpecIso A).inv.hom Polynomial.X)
  have hd0 : (Spec.algebraMap R (Polynomial R)).universalDerivation.d x = 0 := by
    rw [h, Derivation.zero_d]
  have h1 : e.hom.app ⊤ ((Spec.algebraMap R (Polynomial R)).universalDerivation.d x) =
      tilde.toOpen M ⊤ (KaehlerDifferential.D R (Polynomial R) Polynomial.X) := by
    have ha := differentialsIsoRelativeDifferentials_hom_app_d R (Spec A) ⊤ x
    have hb := TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso_hom_app_d R A ⊤ Polynomial.X
    exact (congrArg ((TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R A).hom.app ⊤)
      ha).trans hb
  rw [hd0, map_zero] at h1
  have hDX : KaehlerDifferential.D R (Polynomial R) Polynomial.X = 0 := by
    have hinv := congrArg (tilde.isoTop M).inv h1.symm
    rw [← tilde.isoTop_hom, Iso.hom_inv_id_apply] at hinv
    exact hinv.trans (map_zero (tilde.isoTop M).inv.hom)
  have hpoly := congrArg (KaehlerDifferential.polynomialEquiv R) hDX
  rw [KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X, map_zero] at hpoly
  exact one_ne_zero hpoly

/-- Positive non-vacuity witness: over any nontrivial commutative ring `R`, the type of relative
derivations of `Spec R[X] ⟶ Spec R` into its sheaf of relative differentials is nontrivial. -/
theorem nontrivial_derivation_spec_polynomial (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial ((Spec.algebraMap R (Polynomial R)).Derivation
      (Spec.algebraMap R (Polynomial R)).differentials) :=
  ⟨(Spec.algebraMap R (Polynomial R)).universalDerivation, 0,
    universalDerivation_ne_zero_spec_polynomial R⟩

/-- Positive non-vacuity witness: on `Spec ℤ[X] ⟶ Spec ℤ`, relative derivations into
`Ω_{Spec ℤ[X] / Spec ℤ}` form a nontrivial type. -/
theorem nontrivial_derivation_spec_polynomial_int :
    Nontrivial ((Spec.algebraMap ℤ (Polynomial ℤ)).Derivation
      (Spec.algebraMap ℤ (Polynomial ℤ)).differentials) :=
  nontrivial_derivation_spec_polynomial ℤ

/-- Negative non-tautology witness: for `𝟙 (Spec ℤ)`, relative derivations into
`Ω_{Spec ℤ / Spec ℤ}` form a subsingleton. -/
theorem subsingleton_derivation_id_spec_int :
    Subsingleton (Derivation (𝟙 (Spec (.of ℤ))) (differentials (𝟙 (Spec (.of ℤ))))) :=
  inferInstance

end Witnesses

end

end AlgebraicGeometry.Scheme.Hom
