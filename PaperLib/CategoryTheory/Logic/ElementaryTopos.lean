module

public import PaperLib.CategoryTheory.Logic.CoherentHeyting
public import PaperLib.CategoryTheory.Logic.Hyperdoctrine
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Subfunctor.Subobject
public import Mathlib.CategoryTheory.Topos.Sheaf

import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
import Mathlib.CategoryTheory.Functor.RegularEpi
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Sites.CartesianClosed

/-!
# Power Objects, Elementary Topoi, and the Canonical Subobject Hyperdoctrine

This module develops higher-order relational classification by power objects and Lawvere–Tierney
elementary topoi, unifying the categorical logic hierarchy of
`PaperLib.CategoryTheory.Logic.*`:

- **Power objects and elementary topoi**: `CategoryTheory.PowerObject`,
  `CategoryTheory.HasPowerObjects`, and `CategoryTheory.IsElementaryTopos`, together with natural
  relational representation `CategoryTheory.PowerObject.relEquiv`, canonical uniqueness up to
  isomorphism `CategoryTheory.PowerObject.uniqueUpToIso`, monicity of the singleton morphism
  `CategoryTheory.PowerObject.singleton`, and the bidirectional equivalence between exponential
  classifiers `Ω^B` (`CategoryTheory.Subobject.Classifier.powerObject`) and power objects on `⊤_ C`
  (`CategoryTheory.PowerObject.toClassifier`).
- **Fiber transposes, regular epimorphisms, sheaf topoi, and separation witnesses**: graph morphisms
  `CategoryTheory.graphHom`, fiber transposes `CategoryTheory.PowerObject.fiberTranspose` and their
  regular monicity for pullback-stable epimorphisms, regularity of all epimorphisms in regular
  categories with a subobject classifier (`CategoryTheory.isRegularEpi_of_epi`), universal subobject
  quantification from power objects (`CategoryTheory.instHasUniversalSubobjectOfHasPowerObjects`),
  elementary topos realizations for `Type u`, presheaves `Dᵒᵖ ⥤ Type w`, and Grothendieck sheaves
  `Sheaf J (Type w)` on essentially small sites, failure of excluded middle in the Sierpiński
  presheaf topos `(Fin 2)ᵒᵖ ⥤ Type 0`, and the subsingleton obstruction for thin poset categories
  (`Fin 2`).
- **Canonical subobject hyperdoctrine**: `CategoryTheory.Subobject.hyperdoctrine` packaging any
  Heyting category `C` into a Lawvere first-order `CategoryTheory.Hyperdoctrine` satisfying global
  Frobenius reciprocity, pullback Beck–Chevalley, and diagonal internal equality.

## Main declarations

- `CategoryTheory.PowerObject`, `CategoryTheory.HasPowerObjects`,
  `CategoryTheory.hasPowerObjects_iff`, `CategoryTheory.PowerObject.of`,
  `CategoryTheory.IsElementaryTopos`, `CategoryTheory.isElementaryTopos_iff`,
  `CategoryTheory.IsElementaryTopos.ofCartesianClosed`: power objects and elementary topoi.
- `CategoryTheory.PowerObject.memSubobject`, `CategoryTheory.PowerObject.relEquiv`,
  `CategoryTheory.PowerObject.hom`, `CategoryTheory.PowerObject.uniqueUpToIso`,
  `CategoryTheory.PowerObject.singleton`, `CategoryTheory.PowerObject.mono_singleton`: natural
  relational representation, canonical uniqueness, and singleton monicity.
- `CategoryTheory.Subobject.Classifier.powerObject`,
  `CategoryTheory.instHasPowerObjectsOfIsElementaryTopos`,
  `CategoryTheory.PowerObject.subobjectRepresentableBy`,
  `CategoryTheory.PowerObject.toClassifier`,
  `CategoryTheory.hasSubobjectClassifier_of_powerObject_terminal`,
  `CategoryTheory.HasPowerObjects.hasSubobjectClassifier`: bidirectional equivalence between
  exponential classifiers and power objects.
- `CategoryTheory.graphHom`, `CategoryTheory.isSplitMono_graphHom`,
  `CategoryTheory.PowerObject.fiberTranspose`, `CategoryTheory.PowerObject.mono_fiberTranspose`,
  `CategoryTheory.PowerObject.isRegularMono_fiberTranspose`,
  `CategoryTheory.isRegularEpi_of_epi`,
  `CategoryTheory.isRegularEpiCategory_of_regular_of_hasSubobjectClassifier`,
  `CategoryTheory.instHasUniversalSubobjectOfHasPowerObjects`: fiber-transpose monicity, regular
  epimorphisms, and power-object universal quantification.
- `CategoryTheory.instIsElementaryToposType`,
  `CategoryTheory.instIsElementaryToposPresheaf`,
  `CategoryTheory.instIsElementaryToposSheaf`,
  `CategoryTheory.instRegularFunctorToTypes`,
  `CategoryTheory.subobjectTerminalSierpinskiOrderIsoFin3`,
  `CategoryTheory.exists_subobject_sup_compl_ne_top_sierpinski`,
  `CategoryTheory.PartialOrder.subsingleton_of_hasSubobjectClassifier`,
  `CategoryTheory.isLocallyCartesianClosed_fin2`,
  `CategoryTheory.isHeytingCategory_fin2`,
  `CategoryTheory.not_hasSubobjectClassifier_fin2`,
  `CategoryTheory.not_isElementaryTopos_fin2`: sheaf topos realizations and `[Nontrivial]`
  intuitionistic and poset separation witnesses.
- `CategoryTheory.Subobject.hyperdoctrine`,
  `CategoryTheory.Subobject.hasFrobenius_hyperdoctrine`,
  `CategoryTheory.Subobject.hasPullbackBeckChevalley_hyperdoctrine`,
  `CategoryTheory.Subobject.hyperdoctrine_lawvereEq`: canonical subobject hyperdoctrine of a Heyting
  category.

## References

* Iosif Petrakis, *Categories with dependent arrows*, arXiv:2303.14754 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Category Limits MonoidalCategory CartesianMonoidalCategory
open scoped PaperLib.CategoryTheory

/-! ### 1. Power Objects and Elementary Topoi -/

/-- A power object of `B : C` in a category `C` with finite limits consists of an object `obj`
($PB$), a membership domain `memDom` ($E_B$), and a monomorphism `mem : memDom ⟶ prod B obj`
($\in_B$) such that every binary relation monomorphism `r : R ⟶ prod B A` admits a unique relational
transpose `transpose r : A ⟶ obj` fitting into a pullback square along `mem`. -/
structure PowerObject {C : Type u} [Category.{v} C] [HasFiniteLimits C] (B : C) where
  /-- The underlying power object $PB$. -/
  obj : C
  /-- The domain $E_B$ of the universal membership relation on $B \times PB$. -/
  memDom : C
  /-- The universal membership monomorphism $\in_B : E_B \rightarrowtail B \times PB$. -/
  mem : memDom ⟶ Limits.prod B obj
  /-- Monicity of the membership morphism `mem`. -/
  [mono_mem : Mono mem]
  /-- Relational transpose $\widehat{r} : A \to PB$ of a monomorphism $r : R \rightarrowtail
  B \times A$. -/
  transpose : ∀ {A R : C} (r : R ⟶ Limits.prod B A) [Mono r], A ⟶ obj
  /-- Top pullback projection $\widetilde{r} : R \to E_B$ witnessing classification of $r$. -/
  transposeLift : ∀ {A R : C} (r : R ⟶ Limits.prod B A) [Mono r], R ⟶ memDom
  /-- Universal pullback square realizing `r` as the pullback of `mem` along
  `Limits.prod.map (𝟙 B) (transpose r)`. -/
  isPullback : ∀ {A R : C} (r : R ⟶ Limits.prod B A) [Mono r],
    IsPullback r (transposeLift r) (Limits.prod.map (𝟙 B) (transpose r)) mem
  /-- Uniqueness of the relational transpose: any morphism `t' : A ⟶ obj` fitting into such a
  pullback square along `mem` equals `transpose r`. -/
  uniq : ∀ {A R : C} (r : R ⟶ Limits.prod B A) [Mono r] {l' : R ⟶ memDom} {t' : A ⟶ obj},
    IsPullback r l' (Limits.prod.map (𝟙 B) t') mem → t' = transpose r

attribute [instance] PowerObject.mono_mem

/-- A category `C` with finite limits has power objects if every object `B : C` admits a
`PowerObject B`. -/
class HasPowerObjects (C : Type u) [Category.{v} C] [HasFiniteLimits C] : Prop where
  /-- Existence of a power object for every `B : C`. -/
  exists_powerObject : ∀ B : C, Nonempty (PowerObject B)

/-- Characterization of `HasPowerObjects C` by nonempty `PowerObject B` for every `B : C`. -/
@[simp, grind =]
theorem hasPowerObjects_iff (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    HasPowerObjects C ↔ ∀ B : C, Nonempty (PowerObject B) :=
  ⟨fun h ↦ h.exists_powerObject, fun h ↦ ⟨h⟩⟩

/-- Chosen `PowerObject B` in a category satisfying `HasPowerObjects C`. -/
noncomputable def PowerObject.of {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] (B : C) : PowerObject B :=
  (HasPowerObjects.exists_powerObject B).some

/-- A category `C` is a Lawvere–Tierney *elementary topos* if `C` has finite limits, admits a
subobject classifier, and for every object `X : C` the binary product functor
`Limits.prod.functor.obj X`
admits a right adjoint. -/
class IsElementaryTopos (C : Type u) [Category.{v} C] : Prop extends
    HasFiniteLimits C, HasSubobjectClassifier C where
  /-- Every Cartesian product functor `X ⨯ -` is a left adjoint. -/
  isLeftAdjoint_prod : ∀ X : C, (Limits.prod.functor.obj X).IsLeftAdjoint

attribute [instance] IsElementaryTopos.isLeftAdjoint_prod

/-- Characterization of `IsElementaryTopos C` as the conjunction of `HasFiniteLimits C`,
`HasSubobjectClassifier C`, and existence of right adjoints to all `Limits.prod.functor.obj X`. -/
theorem isElementaryTopos_iff (C : Type u) [Category.{v} C] :
    IsElementaryTopos C ↔
      ∃ (_ : HasFiniteLimits C), HasSubobjectClassifier C ∧
        ∀ X : C, (Limits.prod.functor.obj X).IsLeftAdjoint :=
  ⟨fun h ↦ ⟨h.toHasFiniteLimits, h.toHasSubobjectClassifier, h.isLeftAdjoint_prod⟩,
    fun ⟨_, _, hp⟩ ↦ { isLeftAdjoint_prod := hp }⟩

/-- Constructor for `IsElementaryTopos C` from `[CartesianMonoidalCategory C] [MonoidalClosed C]`
together with `[HasFiniteLimits C]` and `[HasSubobjectClassifier C]`. -/
theorem IsElementaryTopos.ofCartesianClosed {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    [HasSubobjectClassifier C] : IsElementaryTopos C where
  isLeftAdjoint_prod X := CartesianMonoidalCategory.isLeftAdjoint_prod_functor X

/-! ### 2. Relational Representation, Uniqueness, Singleton Monicity, and Classifiers -/

private lemma mk_factors_iff_exists {C : Type u} [Category.{v} C] {U X W : C}
    (m : U ⟶ X) [Mono m] (g : W ⟶ X) :
    (Subobject.mk m).Factors g ↔ ∃ k : W ⟶ U, k ≫ m = g := Iff.rfl

namespace PowerObject

section RelationalRepresentation

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- The universal membership subobject `Subobject.mk P.mem` inside `Limits.prod B P.obj`. -/
noncomputable def memSubobject {B : C} (P : PowerObject B) :
    Subobject (Limits.prod B P.obj) :=
  Subobject.mk P.mem

/-- Definitional unfolding of `PowerObject.memSubobject P` as `Subobject.mk P.mem`. -/
lemma memSubobject_def {B : C} (P : PowerObject B) :
    P.memSubobject = Subobject.mk P.mem := rfl

/-- Natural relational representation `(A ⟶ P.obj) ≃ Subobject (Limits.prod B A)` sending
`g : A ⟶ P.obj` to `(Subobject.pullback (Limits.prod.map (𝟙 B) g)).obj P.memSubobject` and
`S : Subobject (Limits.prod B A)` to `P.transpose S.arrow`. -/
noncomputable def relEquiv {B : C} (P : PowerObject B) (A : C) :
    (A ⟶ P.obj) ≃ Subobject (Limits.prod B A) where
  toFun g := (Subobject.pullback (Limits.prod.map (𝟙 B) g)).obj P.memSubobject
  invFun S := P.transpose S.arrow
  left_inv g := by
    symm
    exact P.uniq ((Subobject.pullback (Limits.prod.map (𝟙 B) g)).obj P.memSubobject).arrow
      (l' := Subobject.pullbackπ (Limits.prod.map (𝟙 B) g) P.memSubobject ≫
        (Subobject.underlyingIso P.mem).hom)
      ((Subobject.isPullback (Limits.prod.map (𝟙 B) g) P.memSubobject).flip.of_iso
        (Iso.refl _) (Iso.refl _) (Subobject.underlyingIso P.mem) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp [memSubobject]))
  right_inv S := by
    simpa [memSubobject] using Subobject.pullback_obj_mk (P.isPullback S.arrow).flip

/-- Definitional unfolding of the forward function of `P.relEquiv A`. -/
lemma relEquiv_def {B : C} (P : PowerObject B) (A : C) :
    (P.relEquiv A : (A ⟶ P.obj) → Subobject (Limits.prod B A)) =
      fun g ↦ (Subobject.pullback (Limits.prod.map (𝟙 B) g)).obj P.memSubobject := rfl

/-- Evaluation of `P.relEquiv A` on a morphism `g : A ⟶ P.obj`. -/
theorem relEquiv_apply {B : C} (P : PowerObject B) {A : C} (g : A ⟶ P.obj) :
    P.relEquiv A g = (Subobject.pullback (Limits.prod.map (𝟙 B) g)).obj P.memSubobject := rfl

/-- Evaluation of the inverse `(P.relEquiv A).symm` on a relation `S : Subobject (B ⨯ A)`. -/
@[simp, grind =]
theorem relEquiv_symm_apply {B : C} (P : PowerObject B) {A : C}
    (S : Subobject (Limits.prod B A)) :
    (P.relEquiv A).symm S = P.transpose S.arrow := rfl

/-- Evaluating `P.relEquiv A` on the relational transpose `P.transpose r` recovers
`Subobject.mk r`. -/
@[simp, grind =]
theorem relEquiv_transpose {B A R : C} (P : PowerObject B)
    (r : R ⟶ Limits.prod B A) [Mono r] :
    P.relEquiv A (P.transpose r) = Subobject.mk r :=
  Subobject.pullback_obj_mk (P.isPullback r).flip

/-- Taking the relational transpose of the arrow representing `P.relEquiv A g` recovers `g`. -/
@[simp, grind =]
theorem transpose_relEquiv_arrow {B : C} (P : PowerObject B) {A : C} (g : A ⟶ P.obj) :
    P.transpose (P.relEquiv A g).arrow = g :=
  (P.relEquiv A).left_inv g

/-- The identity morphism `𝟙 P.obj` classifies the universal membership subobject
`P.memSubobject`. -/
@[simp, grind =]
theorem relEquiv_id {B : C} (P : PowerObject B) :
    P.relEquiv P.obj (𝟙 P.obj) = P.memSubobject := by
  have hid : Limits.prod.map (𝟙 B) (𝟙 P.obj) = 𝟙 (Limits.prod B P.obj) := by
    apply Limits.prod.hom_ext <;> simp
  rw [relEquiv_apply, hid, Subobject.pullback_id]

/-- Contravariant naturality of `P.relEquiv` in `A`: precomposing `g : A ⟶ P.obj` with `h : A' ⟶ A`
pulls back the classified relation along `Limits.prod.map (𝟙 B) h`. -/
theorem relEquiv_comp {B : C} (P : PowerObject B) {A' A : C}
    (h : A' ⟶ A) (g : A ⟶ P.obj) :
    P.relEquiv A' (h ≫ g) =
      (Subobject.pullback (Limits.prod.map (𝟙 B) h)).obj (P.relEquiv A g) := by
  have hmap : Limits.prod.map (𝟙 B) (h ≫ g) =
      Limits.prod.map (𝟙 B) h ≫ Limits.prod.map (𝟙 B) g := by
    apply Limits.prod.hom_ext <;> simp
  rw [relEquiv_apply, relEquiv_apply, hmap, Subobject.pullback_comp]

/-- Canonical comparison morphism `P₁.obj ⟶ P₂.obj` between two power objects of `B`, defined as
`P₂.transpose P₁.mem`. -/
noncomputable def hom {B : C} (P₁ P₂ : PowerObject B) : P₁.obj ⟶ P₂.obj :=
  P₂.transpose P₁.mem

/-- Definitional unfolding of `P₁.hom P₂` as `P₂.transpose P₁.mem`. -/
lemma hom_def {B : C} (P₁ P₂ : PowerObject B) :
    P₁.hom P₂ = P₂.transpose P₁.mem := rfl

/-- The canonical comparison morphism from a power object `P` to itself is `𝟙 P.obj`. -/
@[simp, grind =]
theorem hom_refl {B : C} (P : PowerObject B) : P.hom P = 𝟙 P.obj := by
  symm
  refine P.uniq P.mem (l' := 𝟙 P.memDom) ?_
  have hid : Limits.prod.map (𝟙 B) (𝟙 P.obj) = 𝟙 (Limits.prod B P.obj) := by
    apply Limits.prod.hom_ext <;> simp
  rw [hid]
  exact IsPullback.of_id_snd

/-- Postcomposing a relational transpose `P₁.transpose r` with the comparison morphism `P₁.hom P₂`
yields `P₂.transpose r`. -/
@[reassoc (attr := simp), grind =]
theorem transpose_comp_hom {B A R : C} (P₁ P₂ : PowerObject B)
    (r : R ⟶ Limits.prod B A) [Mono r] :
    P₁.transpose r ≫ P₁.hom P₂ = P₂.transpose r := by
  apply (P₂.relEquiv A).injective
  rw [P₂.relEquiv_comp, hom, P₂.relEquiv_transpose, P₂.relEquiv_transpose]
  exact Subobject.pullback_obj_mk (P₁.isPullback r).flip

/-- Composition of canonical comparison morphisms between power objects of `B`. -/
@[reassoc (attr := simp), grind =]
theorem hom_comp_hom {B : C} (P₁ P₂ P₃ : PowerObject B) :
    P₁.hom P₂ ≫ P₂.hom P₃ = P₁.hom P₃ :=
  P₂.transpose_comp_hom P₃ P₁.mem

/-- Any two power objects `P₁, P₂` of `B` are canonically isomorphic via `P₁.hom P₂` and
`P₂.hom P₁`. -/
@[simps]
noncomputable def uniqueUpToIso {B : C} (P₁ P₂ : PowerObject B) : P₁.obj ≅ P₂.obj where
  hom := P₁.hom P₂
  inv := P₂.hom P₁

/-- The singleton morphism `B ⟶ P.obj` classifying the diagonal `Limits.diag B : B ⟶ B ⨯ B`. -/
noncomputable def singleton {B : C} (P : PowerObject B) : B ⟶ P.obj :=
  P.transpose (Limits.diag B)

/-- Definitional unfolding of `P.singleton` as `P.transpose (Limits.diag B)`. -/
lemma singleton_def {B : C} (P : PowerObject B) :
    P.singleton = P.transpose (Limits.diag B) := rfl

/-- The singleton morphism `P.singleton` classifies the diagonal subobject
`Subobject.mk (Limits.diag B)`. -/
@[simp, grind =]
theorem relEquiv_singleton {B : C} (P : PowerObject B) :
    P.relEquiv B P.singleton = Subobject.mk (Limits.diag B) :=
  P.relEquiv_transpose (Limits.diag B)

/-- **Monicity of the singleton morphism**: for any power object `P` of `B`, `P.singleton` is a
monomorphism. -/
instance mono_singleton {B : C} (P : PowerObject B) : Mono P.singleton where
  right_cancellation {W} u v huv := by
    have hrel : (Subobject.pullback (Limits.prod.map (𝟙 B) u)).obj (Subobject.mk (Limits.diag B)) =
        (Subobject.pullback (Limits.prod.map (𝟙 B) v)).obj (Subobject.mk (Limits.diag B)) := by
      have h1 : P.relEquiv W (u ≫ P.singleton) = P.relEquiv W (v ≫ P.singleton) :=
        congrArg (P.relEquiv W) huv
      rwa [P.relEquiv_comp, P.relEquiv_comp, relEquiv_singleton] at h1
    have hfac_u :
        ((Subobject.pullback (Limits.prod.map (𝟙 B) u)).obj
          (Subobject.mk (Limits.diag B))).Factors (Limits.prod.lift u (𝟙 W)) := by
      rw [pullback_factors_iff, mk_factors_iff_exists]
      refine ⟨u, ?_⟩
      apply Limits.prod.hom_ext <;> simp
    rw [hrel, pullback_factors_iff, mk_factors_iff_exists] at hfac_u
    obtain ⟨k, hk⟩ := hfac_u
    have h1 : k = u := by
      have hk1 := hk =≫ Limits.prod.fst
      simpa [Category.assoc] using hk1
    have h2 : k = v := by
      have hk2 := hk =≫ Limits.prod.snd
      simpa [Category.assoc] using hk2
    exact h1.symm.trans h2

end RelationalRepresentation

end PowerObject

section ExponentialClassifierEquivalence

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Given a subobject classifier `𝒞 : Subobject.Classifier C` and an object `B : C` whose product
functor `Limits.prod.functor.obj B` admits a right adjoint, the exponential object
`((Limits.prod.functor.obj B).rightAdjoint).obj 𝒞.Ω` carries a canonical `PowerObject B`
structure. -/
noncomputable def Subobject.Classifier.powerObject (𝒞 : Subobject.Classifier C) (B : C)
    [(Limits.prod.functor.obj B).IsLeftAdjoint] : PowerObject B :=
  let R := (Limits.prod.functor.obj B).rightAdjoint
  let adj : Limits.prod.functor.obj B ⊣ R := Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj B)
  let ev : Limits.prod B (R.obj 𝒞.Ω) ⟶ 𝒞.Ω := adj.counit.app 𝒞.Ω
  have hev_pb :
      IsPullback (Limits.pullback.fst ev 𝒞.truth) (Limits.pullback.snd ev 𝒞.truth) ev 𝒞.truth :=
    IsPullback.of_hasPullback ev 𝒞.truth
  have h_eval : ∀ {A : C} (f : Limits.prod B A ⟶ 𝒞.Ω),
      Limits.prod.map (𝟙 B) ((adj.homEquiv A 𝒞.Ω) f) ≫ ev = f := fun {A} f ↦ by
    have h := (adj.homEquiv_counit A 𝒞.Ω ((adj.homEquiv A 𝒞.Ω) f)).symm
    rwa [Equiv.symm_apply_apply] at h
  { obj := R.obj 𝒞.Ω
    memDom := Limits.pullback ev 𝒞.truth
    mem := Limits.pullback.fst ev 𝒞.truth
    transpose := fun {A Q} r _ ↦ (adj.homEquiv A 𝒞.Ω) (𝒞.χ r)
    transposeLift := fun {A Q} r _ ↦
      hev_pb.lift (r ≫ Limits.prod.map (𝟙 B) ((adj.homEquiv A 𝒞.Ω) (𝒞.χ r))) (𝒞.χ₀ Q)
        (by rw [Category.assoc, h_eval (𝒞.χ r), (𝒞.isPullback r).w])
    isPullback := fun {A Q} r _ ↦ by
      let l := hev_pb.lift (r ≫ Limits.prod.map (𝟙 B) ((adj.homEquiv A 𝒞.Ω) (𝒞.χ r))) (𝒞.χ₀ Q)
        (by rw [Category.assoc, h_eval (𝒞.χ r), (𝒞.isPullback r).w])
      refine IsPullback.of_bot ?_ (hev_pb.lift_fst _ _ _).symm hev_pb
      have hl_snd : l ≫ Limits.pullback.snd ev 𝒞.truth = 𝒞.χ₀ Q := hev_pb.lift_snd _ _ _
      rw [hl_snd, h_eval (𝒞.χ r)]
      exact 𝒞.isPullback r
    uniq := fun {A Q} r _ l' t' ht' ↦ by
      have hpaste : IsPullback r (l' ≫ Limits.pullback.snd ev 𝒞.truth)
          (Limits.prod.map (𝟙 B) t' ≫ ev) 𝒞.truth := ht'.paste_vert hev_pb
      have hχ : Limits.prod.map (𝟙 B) t' ≫ ev = 𝒞.χ r := 𝒞.uniq r hpaste
      apply (adj.homEquiv A 𝒞.Ω).symm.injective
      rw [Equiv.symm_apply_apply, ← hχ, adj.homEquiv_counit]
      rfl }

/-- Underlying object of the exponential power object `𝒞.powerObject B`. -/
@[simp, grind =]
theorem Subobject.Classifier.powerObject_obj (𝒞 : Subobject.Classifier C) (B : C)
    [(Limits.prod.functor.obj B).IsLeftAdjoint] :
    (𝒞.powerObject B).obj = ((Limits.prod.functor.obj B).rightAdjoint).obj 𝒞.Ω := rfl

/-- Every elementary topos has power objects for all objects. -/
instance instHasPowerObjectsOfIsElementaryTopos {D : Type u} [Category.{v} D]
    [IsElementaryTopos D] : HasPowerObjects D where
  exists_powerObject B := ⟨HasSubobjectClassifier.exists_classifier.some.powerObject B⟩

/-- A power object `P₁` of the terminal object `⊤_ C` represents the subobject presheaf
`Subobject.presheaf C` via `(X ⟶ P₁.obj) ≃ Subobject (⊤_ C ⨯ X) ≃ Subobject X`. -/
noncomputable def PowerObject.subobjectRepresentableBy (P₁ : PowerObject (⊤_ C)) :
    SubobjectRepresentableBy P₁.obj where
  homEquiv {X} :=
    (P₁.relEquiv X).trans
      { toFun := fun S : Subobject (Limits.prod (⊤_ C) X) ↦
          ((Subobject.pullback (Limits.prod.lift (terminal.from X) (𝟙 X))).obj S : Subobject X)
        invFun := fun T : Subobject X ↦
          (Subobject.pullback (Limits.prod.snd : Limits.prod (⊤_ C) X ⟶ X)).obj T
        left_inv := fun S : Subobject (Limits.prod (⊤_ C) X) ↦ by
          change (Subobject.pullback (Limits.prod.snd : Limits.prod (⊤_ C) X ⟶ X)).obj
            ((Subobject.pullback (Limits.prod.lift (terminal.from X) (𝟙 X))).obj S) = S
          rw [← Subobject.pullback_comp]
          have hid : (Limits.prod.snd : Limits.prod (⊤_ C) X ⟶ X) ≫
              Limits.prod.lift (terminal.from X) (𝟙 X) = 𝟙 (Limits.prod (⊤_ C) X) := by
            apply Limits.prod.hom_ext
            · exact Subsingleton.elim _ _
            · simp
          rw [hid, Subobject.pullback_id]
        right_inv := fun T : Subobject X ↦ by
          change (Subobject.pullback (Limits.prod.lift (terminal.from X) (𝟙 X))).obj
            ((Subobject.pullback (Limits.prod.snd : Limits.prod (⊤_ C) X ⟶ X)).obj T) = T
          rw [← Subobject.pullback_comp, Limits.prod.lift_snd, Subobject.pullback_id] }
  homEquiv_comp {X Y} f g := by
    change (Subobject.pullback (Limits.prod.lift (terminal.from X) (𝟙 X))).obj
      (P₁.relEquiv X (f ≫ g)) =
      (Subobject.pullback f).obj
        ((Subobject.pullback (Limits.prod.lift (terminal.from Y) (𝟙 Y))).obj (P₁.relEquiv Y g))
    rw [P₁.relEquiv_comp, ← Subobject.pullback_comp, ← Subobject.pullback_comp]
    congr 2
    apply Limits.prod.hom_ext
    · exact Subsingleton.elim _ _
    · simp

/-- Canonical `Subobject.Classifier C` carried by a power object `P₁` of the terminal object
`⊤_ C`. -/
noncomputable def PowerObject.toClassifier (P₁ : PowerObject (⊤_ C)) : Subobject.Classifier C :=
  P₁.subobjectRepresentableBy.classifier

/-- Definitional unfolding of `PowerObject.toClassifier P₁`. -/
lemma PowerObject.toClassifier_def (P₁ : PowerObject (⊤_ C)) :
    P₁.toClassifier = P₁.subobjectRepresentableBy.classifier := rfl

/-- The truth-value object `Ω` of `P₁.toClassifier` is `P₁.obj`. -/
@[simp, grind =]
theorem PowerObject.toClassifier_Ω (P₁ : PowerObject (⊤_ C)) :
    P₁.toClassifier.Ω = P₁.obj := rfl

/-- Any category with finite limits admitting a power object of `⊤_ C` admits a subobject
classifier. -/
theorem hasSubobjectClassifier_of_powerObject_terminal (P₁ : PowerObject (⊤_ C)) :
    HasSubobjectClassifier C :=
  ⟨⟨P₁.toClassifier⟩⟩

/-- Every category with finite limits and power objects admits a subobject classifier. -/
theorem HasPowerObjects.hasSubobjectClassifier [HasPowerObjects C] :
    HasSubobjectClassifier C :=
  hasSubobjectClassifier_of_powerObject_terminal (PowerObject.of (⊤_ C))

end ExponentialClassifierEquivalence

/-! ### 3. Fiber Transposes, Regular Epimorphisms, and Universal Quantification -/

section FiberTransposeAndRegularEpi

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- The graph morphism `⟨𝟙 X, f⟩ : X ⟶ Limits.prod X Y` of a morphism `f : X ⟶ Y`. -/
noncomputable def graphHom {X Y : C} (f : X ⟶ Y) : X ⟶ Limits.prod X Y :=
  Limits.prod.lift (𝟙 X) f

/-- Definitional unfolding of `graphHom f` as `Limits.prod.lift (𝟙 X) f`. -/
lemma graphHom_def {X Y : C} (f : X ⟶ Y) :
    graphHom f = Limits.prod.lift (𝟙 X) f := rfl

/-- First projection of `graphHom f` is `𝟙 X`. -/
@[reassoc (attr := simp), grind =]
theorem graphHom_fst {X Y : C} (f : X ⟶ Y) :
    graphHom f ≫ Limits.prod.fst = 𝟙 X := by
  simp [graphHom]

/-- Second projection of `graphHom f` is `f`. -/
@[reassoc (attr := simp), grind =]
theorem graphHom_snd {X Y : C} (f : X ⟶ Y) :
    graphHom f ≫ Limits.prod.snd = f := by
  simp [graphHom]

/-- For every morphism `f : X ⟶ Y`, `graphHom f` is a split monomorphism retracted by
`Limits.prod.fst`. -/
instance isSplitMono_graphHom {X Y : C} (f : X ⟶ Y) : IsSplitMono (graphHom f) :=
  IsSplitMono.mk' ⟨Limits.prod.fst, graphHom_fst f⟩

/-- The fiber transpose `Y ⟶ P.obj` of `f : X ⟶ Y` with respect to a power object `P` of `X`,
defined as the relational transpose `P.transpose (graphHom f)`. -/
noncomputable def PowerObject.fiberTranspose {X Y : C} (P : PowerObject X) (f : X ⟶ Y) :
    Y ⟶ P.obj :=
  P.transpose (graphHom f)

/-- Definitional unfolding of `P.fiberTranspose f` as `P.transpose (graphHom f)`. -/
lemma PowerObject.fiberTranspose_def {X Y : C} (P : PowerObject X) (f : X ⟶ Y) :
    P.fiberTranspose f = P.transpose (graphHom f) := rfl

/-- The fiber transpose `P.fiberTranspose f` classifies the graph subobject
`Subobject.mk (graphHom f)`. -/
@[simp, grind =]
theorem PowerObject.relEquiv_fiberTranspose {X Y : C} (P : PowerObject X) (f : X ⟶ Y) :
    P.relEquiv Y (P.fiberTranspose f) = Subobject.mk (graphHom f) :=
  P.relEquiv_transpose (graphHom f)

/-- If `f : X ⟶ Y` is a universal epimorphism (`Epi (pullback.snd f u)` for every `u : W ⟶ Y`),
then its fiber transpose `P.fiberTranspose f : Y ⟶ P.obj` is a monomorphism. -/
theorem PowerObject.mono_fiberTranspose {X Y : C} (P : PowerObject X) (f : X ⟶ Y)
    (hf : ∀ ⦃W : C⦄ (u : W ⟶ Y), Epi (pullback.snd f u)) :
    Mono (P.fiberTranspose f) where
  right_cancellation {W} u v huv := by
    have hrel :
        (Subobject.pullback (Limits.prod.map (𝟙 X) u)).obj (Subobject.mk (graphHom f)) =
        (Subobject.pullback (Limits.prod.map (𝟙 X) v)).obj (Subobject.mk (graphHom f)) := by
      have h1 : P.relEquiv W (u ≫ P.fiberTranspose f) = P.relEquiv W (v ≫ P.fiberTranspose f) :=
        congrArg (P.relEquiv W) huv
      rwa [P.relEquiv_comp, P.relEquiv_comp, P.relEquiv_fiberTranspose] at h1
    let a : pullback f u ⟶ X := pullback.fst f u
    let f' : pullback f u ⟶ W := pullback.snd f u
    have hf' : Epi f' := hf u
    have hfac_u :
        ((Subobject.pullback (Limits.prod.map (𝟙 X) u)).obj
          (Subobject.mk (graphHom f))).Factors (Limits.prod.lift a f') := by
      rw [pullback_factors_iff, mk_factors_iff_exists]
      refine ⟨a, ?_⟩
      apply Limits.prod.hom_ext
      · simp
      · simp [a, f', pullback.condition]
    rw [hrel, pullback_factors_iff, mk_factors_iff_exists] at hfac_u
    obtain ⟨k, hk⟩ := hfac_u
    have hka : k = a := by
      have hk1 := hk =≫ Limits.prod.fst
      simpa [Category.assoc] using hk1
    have hvf : k ≫ f = f' ≫ v := by
      have hk2 := hk =≫ Limits.prod.snd
      simpa [Category.assoc] using hk2
    rw [hka] at hvf
    exact (cancel_epi f').mp (pullback.condition.symm.trans hvf)

/-- In a category with finite limits and power objects, if `f : X ⟶ Y` is a universal epimorphism,
then `P.fiberTranspose f : Y ⟶ P.obj` is a regular monomorphism. -/
theorem PowerObject.isRegularMono_fiberTranspose [HasPowerObjects C]
    {X Y : C} (P : PowerObject X) (f : X ⟶ Y)
    (hf : ∀ ⦃W : C⦄ (u : W ⟶ Y), Epi (pullback.snd f u)) :
    IsRegularMono (P.fiberTranspose f) := by
  have _ : HasSubobjectClassifier C := HasPowerObjects.hasSubobjectClassifier
  have _ : Mono (P.fiberTranspose f) := P.mono_fiberTranspose f hf
  exact IsRegularMonoCategory.regularMonoOfMono (P.fiberTranspose f)

/-- Every category with finite limits and power objects admits universal subobject quantification
`Subobject.pullback f ⊣ Subobject.forall f` along all morphisms `f : X ⟶ Y`, constructed as the
equalizer of `P.fiberTranspose f` and `P.transpose (Q.arrow ≫ graphHom f)`. -/
instance instHasUniversalSubobjectOfHasPowerObjects [HasPowerObjects C] :
    HasUniversalSubobject C where
  isLeftAdjoint_pullback {X Y} f := by
    let P : PowerObject X := PowerObject.of X
    let fib : Y ⟶ P.obj := P.fiberTranspose f
    let t : Subobject X → (Y ⟶ P.obj) := fun Q ↦ P.transpose (Q.arrow ≫ graphHom f)
    let forallObj : Subobject X → Subobject Y := fun Q ↦ Subobject.mk (equalizer.ι fib (t Q))
    have hadj : ∀ (S : Subobject Y) (Q : Subobject X),
        (Subobject.pullback f).obj S ≤ Q ↔ S ≤ forallObj Q := fun S Q ↦ by
      have hS_iff : S ≤ forallObj Q ↔ S.arrow ≫ fib = S.arrow ≫ t Q := by
        dsimp [forallObj]
        refine ⟨fun hle ↦ ?_, fun heq ↦ Subobject.le_of_comm
          (equalizer.lift S.arrow heq ≫ (Subobject.underlyingIso _).inv)
          (by rw [Category.assoc, Subobject.underlyingIso_arrow, equalizer.lift_ι])⟩
        have hcomp := Subobject.ofLEMk_comp hle
        calc S.arrow ≫ fib = (Subobject.ofLEMk S _ hle ≫ equalizer.ι fib (t Q)) ≫ fib := by
              rw [hcomp]
        _ = Subobject.ofLEMk S _ hle ≫ (equalizer.ι fib (t Q) ≫ fib) := Category.assoc _ _ _
        _ = Subobject.ofLEMk S _ hle ≫ (equalizer.ι fib (t Q) ≫ t Q) := by rw [equalizer.condition]
        _ = (Subobject.ofLEMk S _ hle ≫ equalizer.ι fib (t Q)) ≫ t Q := (Category.assoc _ _ _).symm
        _ = S.arrow ≫ t Q := by rw [hcomp]
      rw [hS_iff, ← (P.relEquiv (S : C)).apply_eq_iff_eq, P.relEquiv_comp, P.relEquiv_comp]
      dsimp [fib, t]
      rw [P.relEquiv_fiberTranspose, P.relEquiv_transpose]
      let S' : Subobject X := (Subobject.pullback f).obj S
      have hsq_S : IsPullback S'.arrow (Subobject.pullbackπ f S) f S.arrow :=
        (Subobject.isPullback f S).flip
      have hsq_gr : IsPullback (Limits.prod.lift S'.arrow (Subobject.pullbackπ f S)) S'.arrow
          (Limits.prod.map (𝟙 X) S.arrow) (graphHom f) := by
        refine IsPullback.of_isLimit' ⟨by apply Limits.prod.hom_ext <;> simp [hsq_S.w]⟩ ?_
        refine PullbackCone.IsLimit.mk _
          (fun c ↦ hsq_S.lift c.snd (c.fst ≫ Limits.prod.snd) (by
            have hc2 : (c.fst ≫ Limits.prod.snd) ≫ S.arrow = c.snd ≫ f := by
              simpa using c.condition =≫ Limits.prod.snd
            exact hc2.symm))
          (fun c ↦ by
            have hc1 : c.fst ≫ Limits.prod.fst = c.snd := by
              simpa using c.condition =≫ Limits.prod.fst
            apply Limits.prod.hom_ext
            · simp [hsq_S.lift_fst, hc1]
            · simp [hsq_S.lift_snd])
          (fun c ↦ hsq_S.lift_fst _ _ _)
          (fun c m hm1 hm2 ↦ by
            have hm_snd : m ≫ Subobject.pullbackπ f S = c.fst ≫ Limits.prod.snd := by
              simpa using hm1 =≫ Limits.prod.snd
            exact hsq_S.hom_ext
              (hm2.trans (hsq_S.lift_fst _ _ _).symm)
              (hm_snd.trans (hsq_S.lift_snd _ _ _).symm))
      have hpb_left : (Subobject.pullback (Limits.prod.map (𝟙 X) S.arrow)).obj
          (Subobject.mk (graphHom f)) =
          Subobject.mk (Limits.prod.lift S'.arrow (Subobject.pullbackπ f S)) :=
        Subobject.pullback_obj_mk hsq_gr.flip
      have hle_sub :
          (Subobject.pullback (Limits.prod.map (𝟙 X) S.arrow)).obj
            (Subobject.mk (Q.arrow ≫ graphHom f)) ≤
          (Subobject.pullback (Limits.prod.map (𝟙 X) S.arrow)).obj (Subobject.mk (graphHom f)) :=
        (Subobject.pullback (Limits.prod.map (𝟙 X) S.arrow)).monotone
          (Subobject.mk_le_mk_of_comm Q.arrow rfl)
      constructor
      · intro hSQ
        refine le_antisymm ?_ hle_sub
        rw [hpb_left]
        refine Subobject.le_of_factors ?_
        rw [pullback_factors_iff, mk_factors_iff_exists]
        refine ⟨(Subobject.underlyingIso _).hom ≫ Subobject.ofLE S' Q hSQ, ?_⟩
        have h1 : (Subobject.underlyingIso
              (Limits.prod.lift S'.arrow (Subobject.pullbackπ f S))).hom ≫
            Limits.prod.lift S'.arrow (Subobject.pullbackπ f S) =
            (Subobject.mk (Limits.prod.lift S'.arrow (Subobject.pullbackπ f S))).arrow :=
          Subobject.underlyingIso_hom_comp_eq_mk _
        rw [← h1]
        apply Limits.prod.hom_ext
        · simp
        · simp [← hsq_S.w]
      · intro heq_pb
        have hle_pb : Subobject.mk (Limits.prod.lift S'.arrow (Subobject.pullbackπ f S)) ≤
            (Subobject.pullback (Limits.prod.map (𝟙 X) S.arrow)).obj
              (Subobject.mk (Q.arrow ≫ graphHom f)) := by
          rw [← hpb_left, heq_pb]
        have hfac : ((Subobject.pullback (Limits.prod.map (𝟙 X) S.arrow)).obj
            (Subobject.mk (Q.arrow ≫ graphHom f))).Factors
            (Limits.prod.lift S'.arrow (Subobject.pullbackπ f S)) :=
          Subobject.factors_of_le _ hle_pb
            (Subobject.mk_factors_self (Limits.prod.lift S'.arrow (Subobject.pullbackπ f S)))
        rw [pullback_factors_iff, mk_factors_iff_exists] at hfac
        obtain ⟨k, hk⟩ := hfac
        have hk1 : k ≫ Q.arrow = S'.arrow := by
          have hk0 := hk =≫ Limits.prod.fst
          simpa [Category.assoc] using hk0
        exact Subobject.le_of_comm k hk1
    have hgc : GaloisConnection (Subobject.pullback f).obj forallObj := hadj
    exact ⟨hgc.monotone_u.functor, ⟨hgc.adjunction⟩⟩

end FiberTransposeAndRegularEpi

section RegularToposEpimorphisms

variable {C : Type u} [Category.{v} C] [Regular C] [HasSubobjectClassifier C]

/-- In any regular category admitting a subobject classifier (in particular any regular elementary
topos), every epimorphism `p : X ⟶ Y` is a regular epimorphism. -/
theorem isRegularEpi_of_epi {X Y : C} (p : X ⟶ Y) [Epi p] : IsRegularEpi p := by
  let F := Regular.strongEpiMonoFactorisation p
  have hp_fac : Epi (F.e ≫ F.m) := F.fac.symm ▸ inferInstance
  have hm_epi : Epi F.m := epi_of_epi F.e F.m
  have hm_iso : IsIso F.m := isIso_of_mono_of_epi F.m
  have he_reg : IsRegularEpi F.e := inferInstance
  exact ⟨⟨RegularEpi.ofArrowIso
    (Arrow.isoMk (f := Arrow.mk F.e) (Iso.refl X) (asIso F.m) (by simp [F.fac]))
    (IsRegularEpi.getStruct F.e)⟩⟩

/-- Every regular category admitting a subobject classifier is an `IsRegularEpiCategory`. -/
theorem isRegularEpiCategory_of_regular_of_hasSubobjectClassifier : IsRegularEpiCategory C where
  regularEpiOfEpi p _ := isRegularEpi_of_epi p

end RegularToposEpimorphisms

/-! ### 4. Elementary Topos Realizations and Separation Witnesses -/

section RealizationsAndWitnesses

/-- The category `Type u` of sets is an elementary topos. -/
instance instIsElementaryToposType : IsElementaryTopos (Type u) :=
  IsElementaryTopos.ofCartesianClosed

/-- Every presheaf category `Dᵒᵖ ⥤ Type w` on an essentially small category `D` is an elementary
topos. -/
instance instIsElementaryToposPresheaf {D : Type u} [Category.{v} D] [EssentiallySmall.{w} D] :
    IsElementaryTopos (Dᵒᵖ ⥤ Type w) :=
  @IsElementaryTopos.ofCartesianClosed (Dᵒᵖ ⥤ Type w) _ _ _
    (cartesianClosedOfEquiv (Equivalence.congrLeft (equivSmallModel D).op.symm)) _

@[instance_reducible]
private noncomputable def monoidalClosedSmallSheaf {S : Type w} [SmallCategory S]
    (J' : GrothendieckTopology S) : MonoidalClosed (Sheaf J' (Type w)) :=
  inferInstance

/-- Every Grothendieck sheaf category `Sheaf J (Type w)` on an essentially small site `(D, J)` is
an elementary topos. -/
instance instIsElementaryToposSheaf {D : Type u} [Category.{v} D] [EssentiallySmall.{w} D]
    (J : GrothendieckTopology D) : IsElementaryTopos (Sheaf J (Type w)) :=
  let J' : GrothendieckTopology (SmallModel D) :=
    (equivSmallModel D).inverse.inducedTopology J
  @IsElementaryTopos.ofCartesianClosed (Sheaf J (Type w)) _ _ _
    (@cartesianClosedOfEquiv _ _ _ _ _ _
      (Equivalence.sheafCongr J J' (equivSmallModel D) (Type w)).symm
      (monoidalClosedSmallSheaf J')) _

/-- Every functor category `D ⥤ Type w` into `Type w` is a regular category, with limits and
regular epimorphisms computed objectwise. -/
instance instRegularFunctorToTypes {D : Type u} [Category.{v} D] : Regular (D ⥤ Type w) where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback := fun {P A B X f g p₁ p₂} hsq hg ↦ by
        rw [MorphismProperty.regularEpi_iff] at hg ⊢
        have : Epi p₂ := by
          rw [NatTrans.epi_iff_epi_app]
          intro k
          have hsq_k : IsPullback (p₁.app k) (p₂.app k) (g.app k) (f.app k) :=
            hsq.map ((evaluation D (Type w)).obj k)
          have hg_k : Epi (g.app k) := inferInstance
          have hreg_gk : IsRegularEpi (g.app k) := IsRegularEpiCategory.regularEpiOfEpi (g.app k)
          have hreg_p2k : IsRegularEpi (p₂.app k) :=
            Regular.regularEpiIsStableUnderBaseChange.of_isPullback hsq_k
              ((MorphismProperty.regularEpi_iff (g.app k)).mpr hreg_gk)
          infer_instance
        exact IsRegularEpiCategory.regularEpiOfEpi p₂ }

/-- Every presheaf category `Dᵒᵖ ⥤ Type w` on an essentially small category `D` is a Heyting
category (regular, finitary extensive, and possessing universal subobject quantification via its
elementary topos power objects). -/
instance instIsHeytingCategoryPresheaf {D : Type u} [Category.{v} D] [EssentiallySmall.{w} D] :
    IsHeytingCategory (Dᵒᵖ ⥤ Type w) where

/-- Order isomorphism `Subobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)) ≃o Fin 3` identifying subobjects of the
terminal presheaf in the Sierpiński presheaf topos `(Fin 2)ᵒᵖ ⥤ Type 0` with the three-element
Heyting chain `Fin 3` (`⊥ < M < ⊤`). -/
noncomputable def subobjectTerminalSierpinskiOrderIsoFin3 :
    Subobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)) ≃o Fin 3 := by
  classical
  let P : (Fin 2)ᵒᵖ ⥤ Type 0 := (Functor.const (Fin 2)ᵒᵖ).obj PUnit.{1}
  let eT : ⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0) ≅ P :=
    terminalIsTerminal.uniqueUpToIso (Functor.isTerminalConst _ Types.isTerminalPUnit)
  have eSub : Subobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)) ≃o Subobject P :=
    OrderIso.ofHomInv ⟨(Subobject.pullback eT.inv).obj, (Subobject.pullback eT.inv).monotone⟩
      ⟨(Subobject.pullback eT.hom).obj, (Subobject.pullback eT.hom).monotone⟩
      (OrderHom.ext _ _ <| funext fun S ↦ by
        change (Subobject.pullback eT.inv).obj ((Subobject.pullback eT.hom).obj S) = S
        rw [← Subobject.pullback_comp, eT.inv_hom_id, Subobject.pullback_id])
      (OrderHom.ext _ _ <| funext fun S ↦ by
        change (Subobject.pullback eT.hom).obj ((Subobject.pullback eT.inv).obj S) = S
        rw [← Subobject.pullback_comp, eT.hom_inv_id, Subobject.pullback_id])
  let toFin : Subfunctor P → Fin 3 := fun G ↦
    if PUnit.unit ∈ G.obj (Opposite.op 1) then 2
    else if PUnit.unit ∈ G.obj (Opposite.op 0) then 1 else 0
  let ofFin : Fin 3 → Subfunctor P := fun k ↦
    { obj := fun X ↦ {_u | X.unop.val < k.val}
      map := fun {X Y} f _ (hx : X.unop.val < k.val) ↦
        show Y.unop.val < k.val from (Fin.le_def.mp (leOfHom f.unop)).trans_lt hx }
  have hmono : ∀ (G : Subfunctor P),
      PUnit.unit ∈ G.obj (Opposite.op 1) → PUnit.unit ∈ G.obj (Opposite.op 0) :=
    fun G h1 ↦ G.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)).op h1
  have hmon_ofFin : Monotone ofFin := fun k₁ k₂ hk _ _ hx ↦
    lt_of_lt_of_le hx (Fin.le_def.mp hk)
  have hmon_toFin : Monotone toFin := fun G₁ G₂ h ↦ by
    dsimp [toFin]
    split_ifs with h11 h21 h20 h10 h21' h20'
    · decide
    · exact (h21 (h (Opposite.op 1) h11)).elim
    · exact (h21 (h (Opposite.op 1) h11)).elim
    · decide
    · decide
    · exact (h20' (h (Opposite.op 0) h10)).elim
    all_goals decide
  have hleft : ∀ G : Subfunctor P, ofFin (toFin G) = G := fun G ↦ by
    ext ⟨i⟩ ⟨⟩
    dsimp [toFin, ofFin]
    split_ifs with h1 h0
    · fin_cases i
      · exact ⟨fun _ ↦ hmono G h1, fun _ ↦ by decide⟩
      · exact ⟨fun _ ↦ h1, fun _ ↦ by decide⟩
    · fin_cases i
      · exact ⟨fun _ ↦ h0, fun _ ↦ by decide⟩
      · exact ⟨fun hi ↦ absurd hi (by decide), fun hx ↦ (h1 hx).elim⟩
    · fin_cases i
      · exact ⟨fun hi ↦ absurd hi (by decide), fun hx ↦ (h0 hx).elim⟩
      · exact ⟨fun hi ↦ absurd hi (by decide), fun hx ↦ (h1 hx).elim⟩
  have hright : ∀ k : Fin 3, toFin (ofFin k) = k := fun k ↦ by
    dsimp [toFin, ofFin]
    fin_cases k
    · split_ifs with h1 h0
      · exact absurd (show 1 < 0 from h1) (by decide)
      · exact absurd (show 0 < 0 from h0) (by decide)
      · rfl
    · split_ifs with h1 h0
      · exact absurd (show 1 < 1 from h1) (by decide)
      · rfl
      · exact (h0 (show 0 < 1 by decide)).elim
    · split_ifs with h1
      · rfl
      · exact (h1 (show 1 < 2 by decide)).elim
      · exact (h1 (show 1 < 2 by decide)).elim
  exact eSub.trans ((Subfunctor.orderIsoSubobject P).symm.trans
    (OrderIso.ofHomInv ⟨toFin, hmon_toFin⟩ ⟨ofFin, hmon_ofFin⟩
      (OrderHom.ext _ _ <| funext hright) (OrderHom.ext _ _ <| funext hleft)))

/-- **Sierpiński Presheaf Separation Witness**: whereas `Type 0` has Boolean subobject lattices, in
the Sierpiński presheaf elementary topos `(Fin 2)ᵒᵖ ⥤ Type 0` over the nontrivial two-element poset
`Fin 2`, the three-element subobject Heyting algebra `Subobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0))` fails
the law of excluded middle (`∃ S, S ⊔ Sᶜ ≠ ⊤`). -/
theorem exists_subobject_sup_compl_ne_top_sierpinski :
    ∃ S : Subobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)), S ⊔ Sᶜ ≠ ⊤ := by
  let e := subobjectTerminalSierpinskiOrderIsoFin3
  refine ⟨e.symm 1, fun htop ↦ ?_⟩
  have hcompl : (e.symm 1)ᶜ ≤ e.symm 1 := by
    rcases le_total (e (e.symm 1)ᶜ) 1 with hle | hle
    · exact e.le_symm_apply.mpr hle
    · have hbot : e.symm 1 ≤ ⊥ := (inf_eq_left.mpr (e.symm_apply_le.mpr hle)).symm.trans_le
        (inf_compl_eq_bot (a := e.symm 1)).le
      exact absurd (e.map_rel_iff.mpr hbot) (by rw [e.apply_symm_apply, map_bot]; decide)
  rw [sup_eq_left.mpr hcompl] at htop
  exact absurd (congrArg e htop) (by rw [e.apply_symm_apply, map_top]; decide)

namespace PartialOrder

/-- **Poset Classifier Obstruction**: every partial order `L`, viewed as a thin category, that
admits a subobject classifier is necessarily a `Subsingleton`. -/
theorem subsingleton_of_hasSubobjectClassifier {L : Type u} [PartialOrder L]
    (h : HasSubobjectClassifier L) : Subsingleton L := by
  obtain ⟨⟨𝒞⟩⟩ := h
  have hle_eq : ∀ {a b : L}, a ≤ b → a = b := fun {a b} hab ↦ by
    have _ : Mono (homOfLE hab) := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
    exact le_antisymm hab <| leOfHom <|
      (𝒞.isPullback (homOfLE hab)).lift (𝟙 b) (𝒞.χ₀ b) (Subsingleton.elim _ _)
  exact ⟨fun x y ↦ (hle_eq (leOfHom (𝒞.χ₀ x))).trans (hle_eq (leOfHom (𝒞.χ₀ y))).symm⟩

end PartialOrder

/-- The nontrivial two-element chain `Fin 2` (`[Nontrivial (Fin 2)]`) is locally Cartesian closed
with respect to `PaperLib.CategoryTheory.SemilatticeInf.chosenPullbacks (Fin 2)`. -/
theorem isLocallyCartesianClosed_fin2 :
    @PaperLib.CategoryTheory.IsLocallyCartesianClosed (Fin 2) _
      (PaperLib.CategoryTheory.SemilatticeInf.chosenPullbacks (Fin 2)) :=
  PaperLib.CategoryTheory.HeytingAlgebra.isLocallyCartesianClosed (Fin 2)

/-- The nontrivial two-element chain `Fin 2` is a Heyting category. -/
theorem isHeytingCategory_fin2 : IsHeytingCategory (Fin 2) := inferInstance

/-- The nontrivial two-element chain `Fin 2` admits no subobject classifier. -/
theorem not_hasSubobjectClassifier_fin2 : ¬ HasSubobjectClassifier (Fin 2) := fun h ↦ by
  have _ : Subsingleton (Fin 2) := PartialOrder.subsingleton_of_hasSubobjectClassifier h
  exact absurd (Subsingleton.elim (0 : Fin 2) 1) (by decide)

/-- The nontrivial two-element chain `Fin 2` is not an elementary topos, despite being a locally
Cartesian closed Boolean Heyting category with all limits and colimits. -/
theorem not_isElementaryTopos_fin2 : ¬ IsElementaryTopos (Fin 2) := fun h ↦
  not_hasSubobjectClassifier_fin2 h.toHasSubobjectClassifier

end RealizationsAndWitnesses

/-! ### 5. Canonical Subobject Hyperdoctrine of a Heyting Category -/

namespace Subobject

section Hyperdoctrine

/-- **Canonical Subobject Hyperdoctrine**: every Heyting category `C` induces a Lawvere first-order
`Hyperdoctrine` over `C` with fibers `Subobject X`, contravariant reindexing
`(Subobject.pullbackHeytingHom f)`, existential image `(Subobject.exists f).obj`, and universal
quantification `(Subobject.forall f).obj`. -/
noncomputable def hyperdoctrine (C : Type u) [Category.{v} C]
    [Regular C] [HasFiniteCoproducts C] [InitialMonoClass C] [IsHeytingCategory C] :
    Hyperdoctrine.{max u v} C where
  fiber X := Subobject X
  reindex f := ⟨Subobject.pullbackHeytingHom f, (Subobject.pullback f).monotone⟩
  reindex_id _ P := Subobject.pullback_id P
  reindex_comp f g P := Subobject.pullback_comp f g P
  existsQuant f := (Subobject.exists f).obj
  gc_exists f := (Subobject.existsPullbackAdj f).gc
  forallQuant f := (Subobject.forall f).obj
  gc_forall f := (Subobject.pullbackForallAdj f).gc

section HyperdoctrineAPI

variable {C : Type u} [Category.{v} C]
  [Regular C] [HasFiniteCoproducts C] [InitialMonoClass C] [IsHeytingCategory C]

/-- The fiber of `Subobject.hyperdoctrine C` over an object `X : C` is `Subobject X`. -/
theorem hyperdoctrine_fiber (X : C) :
    (Subobject.hyperdoctrine C).fiber X = Subobject X := rfl

/-- Reindexing in `Subobject.hyperdoctrine C` along `f : X ⟶ Y` acts as
`(Subobject.pullback f).obj`. -/
@[simp, grind =]
theorem hyperdoctrine_reindex_apply {X Y : C} (f : X ⟶ Y) (P : Subobject Y) :
    ((Subobject.hyperdoctrine C).reindex f P : Subobject X) = (Subobject.pullback f).obj P := rfl

/-- Existential quantification in `Subobject.hyperdoctrine C` along `f : X ⟶ Y` acts as
`(Subobject.exists f).obj`. -/
@[simp, grind =]
theorem hyperdoctrine_existsQuant_apply {X Y : C} (f : X ⟶ Y) (P : Subobject X) :
    ((Subobject.hyperdoctrine C).existsQuant f P : Subobject Y) = (Subobject.exists f).obj P := rfl

/-- Universal quantification in `Subobject.hyperdoctrine C` along `f : X ⟶ Y` acts as
`(Subobject.forall f).obj`. -/
@[simp, grind =]
theorem hyperdoctrine_forallQuant_apply {X Y : C} (f : X ⟶ Y) (P : Subobject X) :
    ((Subobject.hyperdoctrine C).forallQuant f P : Subobject Y) = (Subobject.forall f).obj P := rfl

/-- The canonical subobject hyperdoctrine of any Heyting category `C` satisfies Frobenius
reciprocity along all morphisms of `C`. -/
theorem hasFrobenius_hyperdoctrine : (Subobject.hyperdoctrine C).HasFrobenius := by
  rw [Hyperdoctrine.hasFrobenius_iff]
  intro X Y f
  rw [Hyperdoctrine.satisfiesFrobenius_iff]
  intro P Q
  exact Regular.exists_inf_pullback_eq_exists_inf f P Q

/-- The canonical subobject hyperdoctrine of any Heyting category `C` satisfies pullback
Beck–Chevalley along all pullback squares in `C`. -/
theorem hasPullbackBeckChevalley_hyperdoctrine :
    (Subobject.hyperdoctrine C).HasPullbackBeckChevalley := by
  rw [Hyperdoctrine.hasPullbackBeckChevalley_iff]
  intro W X Y' Y g' f' f g h
  rw [Hyperdoctrine.hasExistentialBeckChevalley_iff]
  intro P
  exact h.subobject_pullback_exists P

/-- Over a Heyting category equipped with a `CartesianMonoidalCategory C` structure, Lawvere's
internal equality predicate `(Subobject.hyperdoctrine C).lawvereEq X` coincides with the diagonal
subobject `Subobject.mk (CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X))`. -/
@[simp, grind =]
theorem hyperdoctrine_lawvereEq [CartesianMonoidalCategory C] (X : C) :
    (Subobject.hyperdoctrine C).lawvereEq X = Subobject.mk (lift (𝟙 X) (𝟙 X)) := by
  have _ : Mono (lift (𝟙 X) (𝟙 X)) := mono_of_mono_fac (lift_fst (𝟙 X) (𝟙 X))
  rw [Hyperdoctrine.lawvereEq_def]
  change (Subobject.exists (lift (𝟙 X) (𝟙 X))).obj ⊤ = Subobject.mk (lift (𝟙 X) (𝟙 X))
  rw [Subobject.exists_iso_map, Subobject.map_top]

end HyperdoctrineAPI

end Hyperdoctrine

end Subobject

end CategoryTheory
