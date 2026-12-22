module

public import PaperLib.Algebra.Universal.InfinitaryAlgebra.Free
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Infinitary Varieties, Relativized Free Algebras, Regular Epimorphisms, and Schreier Classes

Formal `Δ`-identities `Equation Δ`, equational primitive classes `PrimitiveClass Δ`, and their model
predicate `PrimitiveClass.Models` with closure under products, subalgebras, injective/surjective
homomorphisms, equivalences, and structure transport. Each primitive class `V` defines a bundled
concrete category `V.ModelCat` satisfying amnesticity and strictification of pseudoconcrete
categorical isomorphisms across arbitrary primitive classes. Quotienting `Term Δ X` by
`V.eqSetoid X` constructs the relativized free algebra `V.FreeAlg X : V.ModelCat`, its
free–forgetful adjunction, corepresentability of `forget V.ModelCat`, initiality of
`V.FreeAlg PEmpty`, and coproduct colimits `V.isColimitUnitCofan` and `V.isColimitFreeAlgProdCofan`.
Regular epimorphisms in `V.ModelCat` coincide with surjective homomorphisms, characterizing
regular-projective objects `IsRegularProjective` and Schreier classes `PrimitiveClass.IsSchreier`.

## Main declarations

- `PaperLib.UniversalAlgebra.Equation`, `PaperLib.UniversalAlgebra.Equation.Holds`,
  `PaperLib.UniversalAlgebra.PrimitiveClass`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.Models`, `PaperLib.UniversalAlgebra.PrimitiveClass.top`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.bot`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.ModelCat`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.ModelCat.ext_of_id_hom`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.ModelCat.exists_strictConcreteIso_of_natIso`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.ModelCat.nonempty_overForgetIso_of_natIso`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.topModelCatIsoAlgCat`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.ofSubalgebra`.
- `PaperLib.UniversalAlgebra.PrimitiveClass.eqSetoid`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.FreeAlg`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.quotMk`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.iot`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.freeHomEquiv`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.freeFunctor`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.freeAdj`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.isInitialFreeEmpty`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.forgetIsoCoyonedaFreeUnit`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.unitCofan`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.isColimitUnitCofan`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.freeAlgProdCofan`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.isColimitFreeAlgProdCofan`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.topFreeAlgIsoTerm`.
- `PaperLib.UniversalAlgebra.PrimitiveClass.ModelCat.regularEpiOfSurjective`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.ModelCat.surjective_of_regularEpi`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.ModelCat.isRegularEpi_iff_surjective`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.ModelCat.regularEpi_iff_surjective`,
  `PaperLib.UniversalAlgebra.IsRegularProjective`,
  `PaperLib.UniversalAlgebra.IsRegularProjective.of_equivalence`,
  `PaperLib.UniversalAlgebra.IsRegularProjective.of_catIso`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.isRegularProjective_freeAlg`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.IsSchreier`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.IsSchreier.exists_iso_freeAlg_of_isRegularProjective`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.IsSchreier.isRegularProjective_iff_exists_iso_freeAlg`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.isSchreier_top`,
  `PaperLib.UniversalAlgebra.PrimitiveClass.isSchreier_bot_pointed`,
  `PaperLib.UniversalAlgebra.not_isSchreier_constantUnaryClass`.

## References

* Walter D. Neumann, *Non-isomorphism of categories of algebras*, arXiv:1808.06242 (2018)
  (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits Cardinal

/-! ### Formal Infinitary Equations and Equational Primitive Classes -/

/-- A formal `Δ`-identity `lhs ≈ rhs` over an arbitrary variable type `Var : Type u`. -/
structure Equation.{u} (Δ : OpSignature.{u, u}) : Type (u + 1) where
  /-- Variable alphabet indexing the formal identity. -/
  Var : Type u
  /-- Left-hand syntactic `Δ`-term. -/
  lhs : Term Δ Var
  /-- Right-hand syntactic `Δ`-term. -/
  rhs : Term Δ Var

namespace Equation
universe u w
/-- A `Δ`-algebra `A` satisfies `e : Equation Δ` if `Term.evalHom v e.lhs = Term.evalHom v e.rhs`
for every valuation `v : e.Var → A`. -/
@[expose] def Holds {Δ : OpSignature.{u,
  u}} (e : Equation Δ) (A : Type w) [InfinitaryAlgebra Δ A] : Prop :=
  ∀ v : e.Var → A, Term.evalHom v e.lhs = Term.evalHom v e.rhs

/-- Definitional unfolding of `Equation.Holds`. -/
theorem holds_def {Δ : OpSignature.{u, u}} (e : Equation Δ) (A : Type w) [InfinitaryAlgebra Δ A] :
    e.Holds A = (∀ v : e.Var → A, Term.evalHom v e.lhs = Term.evalHom v e.rhs) := rfl

@[grind =] theorem holds_iff {Δ : OpSignature.{u, u}} {e : Equation Δ} {A : Type w}
    [InfinitaryAlgebra Δ A] :
    e.Holds A ↔ ∀ v : e.Var → A, Term.evalHom v e.lhs = Term.evalHom v e.rhs := Iff.rfl
end Equation

/-- An equational primitive class (variety) of `Δ`-algebras specified by `identities`. -/
@[ext] structure PrimitiveClass.{u} (Δ : OpSignature.{u, u}) : Type (u + 1) where
  /-- Defining set of formal `Δ`-identities. -/
  identities : Set (Equation Δ)

namespace PrimitiveClass
section ModelsAndClosure
universe u w w₁ w₂
variable {Δ : OpSignature.{u, u}}

/-- A `Δ`-algebra `A` models `V : PrimitiveClass Δ` if `A` satisfies every `e ∈ V.identities`. -/
@[expose] def Models (V : PrimitiveClass Δ) (A : Type w) [InfinitaryAlgebra Δ A] : Prop :=
  ∀ e ∈ V.identities, e.Holds A

/-- Definitional unfolding of `PrimitiveClass.Models`. -/
theorem models_def (V : PrimitiveClass Δ) (A : Type w) [InfinitaryAlgebra Δ A] :
    V.Models A = (∀ e ∈ V.identities, e.Holds A) := rfl

@[grind =] theorem models_iff {V : PrimitiveClass Δ} {A : Type w} [InfinitaryAlgebra Δ A] :
    V.Models A ↔ ∀ e ∈ V.identities, e.Holds A := Iff.rfl

/-- `PUnit` belongs to every primitive class `V`. -/
@[simp] theorem Models.punit (V : PrimitiveClass Δ) : V.Models PUnit.{w + 1} :=
  fun _ _ _ ↦ Subsingleton.elim _ _

/-- Every primitive class is closed under binary products. -/
theorem Models.prod {V : PrimitiveClass Δ} {A : Type w₁} {B : Type w₂}
    [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B] (hA : V.Models A) (hB : V.Models B) :
    V.Models (A × B) := fun e he v ↦ Prod.ext
  (by change ((AlgHom.fst (Δ := Δ)).comp (Term.evalHom v)) e.lhs =
        ((AlgHom.fst (Δ := Δ)).comp (Term.evalHom v)) e.rhs
      rw [Term.comp_evalHom]; exact hA e he _)
  (by change ((AlgHom.snd (Δ := Δ)).comp (Term.evalHom v)) e.lhs =
        ((AlgHom.snd (Δ := Δ)).comp (Term.evalHom v)) e.rhs
      rw [Term.comp_evalHom]; exact hB e he _)

/-- Every primitive class is closed under arbitrary indexed direct products. -/
theorem Models.pi {V : PrimitiveClass Δ} {J : Type w₁} {B : J → Type w₂}
    [∀ j, InfinitaryAlgebra Δ (B j)] (hB : ∀ j, V.Models (B j)) : V.Models (∀ j, B j) :=
  fun e he v ↦ funext fun j ↦ by
    change ((AlgHom.piProj (Δ := Δ) j).comp (Term.evalHom v)) e.lhs =
      ((AlgHom.piProj (Δ := Δ) j).comp (Term.evalHom v)) e.rhs
    rw [Term.comp_evalHom]; exact hB j e he _

/-- Every primitive class is closed under domains of injective `Δ`-homomorphisms. -/
theorem Models.of_injective {V : PrimitiveClass Δ} {A : Type w₁} {B : Type w₂}
    [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B] (hB : V.Models B) (f : AlgHom Δ A B)
    (hf : Function.Injective f) : V.Models A := fun e he v ↦ hf <| by
  change (f.comp (Term.evalHom v)) e.lhs = (f.comp (Term.evalHom v)) e.rhs
  rw [Term.comp_evalHom]; exact hB e he (f ∘ v)

/-- Every primitive class is closed under `Δ`-subalgebras. -/
theorem Models.subalgebra {V : PrimitiveClass Δ} {A : Type w} [InfinitaryAlgebra Δ A]
    (hA : V.Models A) (S : Subalgebra Δ A) : V.Models S :=
  hA.of_injective S.subtypeHom S.subtypeHom_injective

/-- Every primitive class is closed under codomains of surjective `Δ`-homomorphisms. -/
theorem Models.of_surjective {V : PrimitiveClass Δ} {A : Type w₁} {B : Type w₂}
    [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B] (hA : V.Models A) (f : AlgHom Δ A B)
    (hf : Function.Surjective f) : V.Models B := fun e he v ↦ by
  classical choose u hu using fun x ↦ hf (v x); have hfu : f ∘ u = v := funext hu
  rw [← hfu, ← Term.comp_evalHom, AlgHom.comp_apply, AlgHom.comp_apply, hA e he u]

/-- Every primitive class is closed under `Δ`-algebra equivalences. -/
theorem Models.of_algEquiv {V : PrimitiveClass Δ} {A : Type w₁} {B : Type w₂}
    [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B] (hA : V.Models A) (e : AlgEquiv Δ A B) :
    V.Models B := hA.of_injective e.symm.toAlgHom e.symm.injective

/-- Equivalence invariance of `PrimitiveClass.Models` along `e : AlgEquiv Δ A B`. -/
theorem models_algEquiv_iff (V : PrimitiveClass Δ) {A : Type w₁} {B : Type w₂}
    [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B] (e : AlgEquiv Δ A B) :
    V.Models A ↔ V.Models B := ⟨fun h ↦ h.of_algEquiv e, fun h ↦ h.of_algEquiv e.symm⟩

/-- Every primitive class is closed under pulling back `Δ`-algebra structures along `e : A ≃ B`. -/
theorem Models.comapEquiv {V : PrimitiveClass Δ} {A : Type w₁} {B : Type w₂}
    [instB : InfinitaryAlgebra Δ B] (hB : V.Models B) (e : A ≃ B) :
    @PrimitiveClass.Models Δ V A (InfinitaryAlgebra.comapEquiv Δ e) := by
  let _ : InfinitaryAlgebra Δ A := InfinitaryAlgebra.comapEquiv Δ e
  exact hB.of_algEquiv (AlgEquiv.ofComapEquiv Δ e).symm

/-- Full primitive class `PrimitiveClass.top Δ` defined by the empty set of identities. -/
@[expose] def top (Δ : OpSignature.{u, u}) : PrimitiveClass Δ := ⟨∅⟩

/-- Definitional unfolding of `PrimitiveClass.top`. -/
theorem top_def (Δ : OpSignature.{u, u}) : top Δ = ⟨∅⟩ := rfl

@[simp, grind =] theorem top_identities (Δ : OpSignature.{u, u}) : (top Δ).identities = ∅ := rfl

/-- Every `Δ`-algebra models `PrimitiveClass.top Δ`. -/
@[simp, grind =] theorem top_models {A : Type w} [InfinitaryAlgebra Δ A] :
    (top Δ).Models A ↔ True := iff_true_intro fun _ h ↦ False.elim h

/-- Trivial primitive class `PrimitiveClass.bot Δ` defined by `var false ≈ var true`. -/
@[expose] def bot (Δ : OpSignature.{u, u}) : PrimitiveClass Δ :=
  ⟨{⟨ULift.{u} Bool, .var (.up false), .var (.up true)⟩}⟩

/-- Definitional unfolding of `PrimitiveClass.bot`. -/
theorem bot_def (Δ : OpSignature.{u, u}) :
    bot Δ = ⟨{⟨ULift.{u} Bool, .var (.up false), .var (.up true)⟩}⟩ := rfl

/-- A `Δ`-algebra models `PrimitiveClass.bot Δ` if and only if its carrier is a `Subsingleton`. -/
@[simp, grind =] theorem bot_models_iff_subsingleton {A : Type w} [InfinitaryAlgebra Δ A] :
    (bot Δ).Models A ↔ Subsingleton A := by
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
  simpa only [Term.evalHom_var] using h ⟨ULift.{u} Bool, .var (.up false), .var (.up true)⟩
    (Set.mem_singleton _) (fun x ↦ Bool.casesOn x.down a b)
end ModelsAndClosure

/-! ### Bundled Concrete Category `V.ModelCat` and Amnestic Strictification -/

/-- Bundled concrete category of `Δ`-algebras in `Type u` modeling `V : PrimitiveClass Δ`. -/
structure ModelCat.{u} {Δ : OpSignature.{u, u}} (V : PrimitiveClass Δ) : Type (u + 1) where
  /-- Underlying carrier type in `Type u`. -/
  carrier : Type u
  /-- `Δ`-algebra structure on `carrier`. -/
  [str : InfinitaryAlgebra Δ carrier]
  /-- Proof that `carrier` satisfies all identities of `V`. -/
  models : V.Models carrier
attribute [instance] ModelCat.str

namespace ModelCat
section Category
universe u
variable {Δ : OpSignature.{u, u}} {V : PrimitiveClass Δ}

/-- Coerce a bundled model `A : V.ModelCat` to its carrier type in `Type u`. -/
instance instCoeSort : CoeSort V.ModelCat (Type u) := ⟨ModelCat.carrier⟩
attribute [coe] ModelCat.carrier
/-- `V.ModelCat` is inhabited by `PUnit`. -/
instance instInhabited : Inhabited V.ModelCat := ⟨⟨PUnit.{u + 1}, Models.punit V⟩⟩

/-- Bundle a `Δ`-algebra `A : Type u` with `hA : V.Models A` as an object of `V.ModelCat`. -/
@[expose] def of (A : Type u) [InfinitaryAlgebra Δ A] (hA : V.Models A) : V.ModelCat := ⟨A, hA⟩

/-- Definitional unfolding of `PrimitiveClass.ModelCat.of`. -/
theorem of_def (A : Type u) [InfinitaryAlgebra Δ A] (hA : V.Models A) :
    of (V := V) A hA = ⟨A, hA⟩ := rfl

@[simp, grind =] theorem coe_of (A : Type u) [InfinitaryAlgebra Δ A] (hA : V.Models A) :
    (of (V := V) A hA : Type u) = A := rfl

/-- Bundled morphism type in `V.ModelCat`, wrapping `AlgHom Δ A.carrier B.carrier`. -/
@[ext] structure Hom (A B : V.ModelCat) : Type u where
  /-- Construct a morphism in `V.ModelCat` from a `Δ`-algebra homomorphism. -/
  _mkInternal ::
  /-- Underlying `Δ`-algebra homomorphism. -/
  hom' : AlgHom Δ A.carrier B.carrier

/-- `Category` instance on `V.ModelCat`. -/
instance instCategory : Category.{u} V.ModelCat where
  Hom := Hom; id A := ⟨AlgHom.id Δ A.carrier⟩; comp f g := ⟨g.hom'.comp f.hom'⟩

/-- `ConcreteCategory` instance on `V.ModelCat` with `(forget V.ModelCat).obj A = A.carrier`. -/
instance instConcreteCategory :
    ConcreteCategory.{u} V.ModelCat (fun A B ↦ AlgHom Δ A.carrier B.carrier) where
  hom := Hom.hom'; ofHom := Hom._mkInternal

/-- Extract the underlying `AlgHom` from a morphism in `V.ModelCat`. -/
abbrev Hom.hom {A B : V.ModelCat} (f : Hom A B) : AlgHom Δ A.carrier B.carrier :=
  ConcreteCategory.hom (C := V.ModelCat) f

/-- View `f : AlgHom Δ X Y` as a morphism `of X hX ⟶ of Y hY` in `V.ModelCat`. -/
abbrev ofHom {X Y : Type u} [InfinitaryAlgebra Δ X] [InfinitaryAlgebra Δ Y] {hX : V.Models X}
    {hY : V.Models Y} (f : AlgHom Δ X Y) : of (V := V) X hX ⟶ of (V := V) Y hY :=
  ConcreteCategory.ofHom (C := V.ModelCat) f

/-- Morphism extensionality in `V.ModelCat` via equality of underlying `AlgHom`s. -/
@[ext] theorem hom_ext {A B : V.ModelCat} {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g := Hom.ext hf

/-- Pointwise extensionality for morphisms in `V.ModelCat`. -/
@[ext] theorem ext {A B : V.ModelCat} {f g : A ⟶ B} (h : ∀ x : A, f x = g x) : f = g :=
  ConcreteCategory.hom_ext f g h

@[simp] theorem hom_id (A : V.ModelCat) : (𝟙 A : A ⟶ A).hom = AlgHom.id Δ A.carrier := rfl

@[simp] theorem hom_comp {A B C : V.ModelCat} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp] theorem forget_obj (A : V.ModelCat) : (forget V.ModelCat).obj A = A.carrier := rfl

@[simp] theorem forget_map_apply {A B : V.ModelCat} (f : A ⟶ B) (x : A.carrier) :
    (forget V.ModelCat).map f x = f x := rfl

/-- Promote an `AlgEquiv Δ A B` to a categorical isomorphism `A ≅ B` in `V.ModelCat`. -/
@[expose] def isoOfEquiv {A B : V.ModelCat} (e : AlgEquiv Δ A B) : A ≅ B where
  hom := ConcreteCategory.ofHom e.toAlgHom; inv := ConcreteCategory.ofHom e.symm.toAlgHom
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x; inv_hom_id := ext fun y ↦ e.apply_symm_apply y

@[simp, grind =] theorem isoOfEquiv_hom_apply {A B : V.ModelCat} (e : AlgEquiv Δ A B) (x : A) :
    (isoOfEquiv e).hom x = e x := rfl

@[simp, grind =] theorem isoOfEquiv_inv_apply {A B : V.ModelCat} (e : AlgEquiv Δ A B) (y : B) :
    (isoOfEquiv e).inv y = e.symm y := rfl

/-- Extract an `AlgEquiv Δ A B` from a categorical isomorphism `A ≅ B` in `V.ModelCat`. -/
@[expose] def equivOfIso {A B : V.ModelCat} (e : A ≅ B) : AlgEquiv Δ A B where
  toFun := e.hom.hom; invFun := e.inv.hom
  left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
  right_inv y := ConcreteCategory.congr_hom e.inv_hom_id y; map_op' := e.hom.hom.map_op

@[simp, grind =] theorem equivOfIso_apply {A B : V.ModelCat} (e : A ≅ B) (x : A) :
    equivOfIso e x = e.hom x := rfl

@[simp, grind =] theorem equivOfIso_symm_apply {A B : V.ModelCat} (e : A ≅ B) (y : B) :
    (equivOfIso e).symm y = e.inv y := rfl

/-- Amnesticity of `forget V.ModelCat`: if `h : A.carrier = B.carrier` and `f : A ⟶ B` acts as
`cast h`, then `A = B`. -/
theorem ext_of_id_hom {A B : V.ModelCat} (h : A.carrier = B.carrier) (f : A ⟶ B)
    (hf : ∀ x : A.carrier, f x = cast h x) : A = B := by
  cases A with | @mk X strA _ =>
  cases B with | @mk Y strB _ =>
  dsimp only at h hf; subst h
  have hstr : strA = strB := by
    cases f with | _mkInternal g => cases g with | mk fn hfn =>
    refine InfinitaryAlgebra.ext_of_op_eq fun i α ↦ ?_; have hmap := hfn i α
    have hlhs : fn (@InfinitaryAlgebra.op Δ X strA i α) = @InfinitaryAlgebra.op Δ X strA i α :=
      hf (@InfinitaryAlgebra.op Δ X strA i α)
    rw [hlhs, show fn ∘ α = α from funext fun k ↦ hf (α k)] at hmap; exact hmap
  subst hstr; rfl

end Category

section Strictification
universe u

private abbrev transportObj {Δ₁ Δ₂ : OpSignature.{u, u}}
    {V₁ : PrimitiveClass Δ₁} {V₂ : PrimitiveClass Δ₂} (F : V₁.ModelCat ⥤ V₂.ModelCat)
    (η : forget V₁.ModelCat ≅ F ⋙ forget V₂.ModelCat) (A : V₁.ModelCat) : V₂.ModelCat :=
  { carrier := A.carrier
    str := InfinitaryAlgebra.comapEquiv Δ₂ (B := (F.obj A).carrier) (η.app A).toEquiv
    models := (F.obj A).models.comapEquiv (η.app A).toEquiv }

private def transportObjIso {Δ₁ Δ₂ : OpSignature.{u, u}}
    {V₁ : PrimitiveClass Δ₁} {V₂ : PrimitiveClass Δ₂} (F : V₁.ModelCat ⥤ V₂.ModelCat)
    (η : forget V₁.ModelCat ≅ F ⋙ forget V₂.ModelCat) (A : V₁.ModelCat) :
    transportObj F η A ≅ F.obj A :=
  isoOfEquiv (AlgEquiv.ofComapEquiv Δ₂ (B := (F.obj A).carrier) (η.app A).toEquiv)

private def transportFunctor {Δ₁ Δ₂ : OpSignature.{u, u}}
    {V₁ : PrimitiveClass Δ₁} {V₂ : PrimitiveClass Δ₂} (F : V₁.ModelCat ⥤ V₂.ModelCat)
    (η : forget V₁.ModelCat ≅ F ⋙ forget V₂.ModelCat) : V₁.ModelCat ⥤ V₂.ModelCat where
  obj A := transportObj F η A
  map {X Y} f := (transportObjIso F η X).hom ≫ F.map f ≫ (transportObjIso F η Y).inv
  map_id _ := by simp
  map_comp _ _ := by simp

private theorem transportFunctor_map_apply {Δ₁ Δ₂ : OpSignature.{u, u}}
    {V₁ : PrimitiveClass Δ₁} {V₂ : PrimitiveClass Δ₂} (F : V₁.ModelCat ⥤ V₂.ModelCat)
    (η : forget V₁.ModelCat ≅ F ⋙ forget V₂.ModelCat) {X Y : V₁.ModelCat}
    (f : X ⟶ Y) (x : X.carrier) :
    ((transportFunctor F η).map f : X.carrier → Y.carrier) x = f x := by
  have hnat : η.hom.app Y (f x) = F.map f (η.hom.app X x) :=
    ConcreteCategory.congr_hom (η.hom.naturality f) x
  have hinv : η.inv.app Y (η.hom.app Y (f x)) = f x :=
    ConcreteCategory.congr_hom (η.hom_inv_id_app Y) (f x)
  change (η.app Y).inv (F.map f ((η.app X).hom x)) = f x
  simpa only [Iso.app_hom, Iso.app_inv, ← hnat] using hinv

private theorem transportFunctor_comp_forget {Δ₁ Δ₂ : OpSignature.{u, u}}
    {V₁ : PrimitiveClass Δ₁} {V₂ : PrimitiveClass Δ₂} (F : V₁.ModelCat ⥤ V₂.ModelCat)
    (η : forget V₁.ModelCat ≅ F ⋙ forget V₂.ModelCat) :
    transportFunctor F η ⋙ forget V₂.ModelCat = forget V₁.ModelCat :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ transportFunctor_map_apply F η f x

private lemma eqToHom_apply_of_carrier_eq {Δ : OpSignature.{u, u}} {V : PrimitiveClass Δ}
    {X Y : V.ModelCat} (h : X = Y) (hcar : X.carrier = Y.carrier) (x : X.carrier) :
    (eqToHom h : X ⟶ Y) x = cast hcar x := by subst h; rfl

private theorem transportFunctor_comp_eq_id {Δ₁ Δ₂ : OpSignature.{u, u}}
    {V₁ : PrimitiveClass Δ₁} {V₂ : PrimitiveClass Δ₂} (F : V₁.ModelCat ⥤ V₂.ModelCat)
    (G : V₂.ModelCat ⥤ V₁.ModelCat) (hFG : F ⋙ G = 𝟭 V₁.ModelCat)
    (η₁ : forget V₁.ModelCat ≅ F ⋙ forget V₂.ModelCat)
    (η₂ : forget V₂.ModelCat ≅ G ⋙ forget V₁.ModelCat)
    (hcomp : ∀ (A : V₁.ModelCat) (x : A.carrier),
      ((forget V₁.ModelCat).map (eqToHom (CategoryTheory.Functor.congr_obj hFG A)))
        (η₂.hom.app (F.obj A) (η₁.hom.app A x)) = x) :
    transportFunctor F η₁ ⋙ transportFunctor G η₂ = 𝟭 V₁.ModelCat := by
  have hObj : ∀ A : V₁.ModelCat,
      (transportFunctor G η₂).obj ((transportFunctor F η₁).obj A) = A := fun A ↦ by
    let φ : (transportFunctor G η₂).obj ((transportFunctor F η₁).obj A) ⟶ A :=
      (transportFunctor G η₂).map (transportObjIso F η₁ A).hom ≫
        (transportObjIso G η₂ (F.obj A)).hom ≫ eqToHom (CategoryTheory.Functor.congr_obj hFG A)
    refine ext_of_id_hom rfl φ fun x ↦ ?_
    have h1 := transportFunctor_map_apply G η₂ (transportObjIso F η₁ A).hom x
    change (eqToHom (CategoryTheory.Functor.congr_obj hFG A)) ((transportObjIso G η₂ (F.obj A)).hom
      (((transportFunctor G η₂).map (transportObjIso F η₁ A).hom :
        A.carrier → (F.obj A).carrier) x)) = x; rw [h1]; exact hcomp A x
  refine CategoryTheory.Functor.ext hObj fun A₁ A₂ f ↦ ext fun x ↦ ?_
  have lhs_eq : (((transportFunctor F η₁ ⋙ transportFunctor G η₂).map f) :
      A₁.carrier → A₂.carrier) x = f x :=
    (transportFunctor_map_apply G η₂ ((transportFunctor F η₁).map f) x).trans
      (transportFunctor_map_apply F η₁ f x)
  have hx1 : (eqToHom (hObj A₁)) x = x := eqToHom_apply_of_carrier_eq (hObj A₁) rfl x
  have hx2 : (eqToHom (hObj A₂).symm) (f x) = f x :=
    eqToHom_apply_of_carrier_eq (hObj A₂).symm rfl (f x)
  change (((transportFunctor F η₁ ⋙ transportFunctor G η₂).map f) :
    A₁.carrier → A₂.carrier) x = (eqToHom (hObj A₂).symm) (f ((eqToHom (hObj A₁)) x))
  rw [lhs_eq, hx1, hx2]

/-- **Amnestic Strictification Theorem for Primitive Classes**: any categorical isomorphism
`e : Cat.of V₁.ModelCat ≅ Cat.of V₂.ModelCat` equipped with a natural isomorphism
`η : forget V₁.ModelCat ≅ e.hom.toFunctor ⋙ forget V₂.ModelCat` upgrades to a strict concrete
isomorphism `e'` satisfying `e'.hom.toFunctor ⋙ forget V₂.ModelCat = forget V₁.ModelCat`. -/
theorem exists_strictConcreteIso_of_natIso {Δ₁ Δ₂ : OpSignature.{u, u}}
    {V₁ : PrimitiveClass Δ₁} {V₂ : PrimitiveClass Δ₂}
    (e : Cat.of V₁.ModelCat ≅ Cat.of V₂.ModelCat)
    (η : forget V₁.ModelCat ≅ e.hom.toFunctor ⋙ forget V₂.ModelCat) :
    ∃ e' : Cat.of V₁.ModelCat ≅ Cat.of V₂.ModelCat,
      e'.hom.toFunctor ⋙ forget V₂.ModelCat = forget V₁.ModelCat := by
  let F : V₁.ModelCat ⥤ V₂.ModelCat := e.hom.toFunctor
  let G : V₂.ModelCat ⥤ V₁.ModelCat := e.inv.toFunctor
  have hFG : F ⋙ G = 𝟭 V₁.ModelCat := congrArg Cat.Hom.toFunctor e.hom_inv_id
  have hGF : G ⋙ F = 𝟭 V₂.ModelCat := congrArg Cat.Hom.toFunctor e.inv_hom_id
  have hGF_forget : forget V₂.ModelCat = G ⋙ F ⋙ forget V₂.ModelCat := by
    rw [← CategoryTheory.Functor.assoc, hGF, CategoryTheory.Functor.id_comp]
  let η' : forget V₂.ModelCat ≅ G ⋙ forget V₁.ModelCat :=
    eqToIso hGF_forget ≪≫ CategoryTheory.Functor.isoWhiskerLeft G η.symm
  have hF'G' : transportFunctor F η ⋙ transportFunctor G η' = 𝟭 V₁.ModelCat := by
    refine transportFunctor_comp_eq_id F G hFG η η' fun A x ↦ ?_
    have hA : G.obj (F.obj A) = A := CategoryTheory.Functor.congr_obj hFG A
    rw [eqToHom_map (forget V₁.ModelCat)]
    simp only [η', Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
      CategoryTheory.Functor.isoWhiskerLeft_hom, CategoryTheory.Functor.whiskerLeft_app,
      Iso.symm_hom, CategoryTheory.comp_apply]
    have hcongr := NatTrans.congr η.inv hA; rw [eqToHom_map, eqToHom_map] at hcongr
    rw [ConcreteCategory.congr_hom hcongr
      ((eqToHom (CategoryTheory.Functor.congr_obj hGF_forget (F.obj A))) (η.hom.app A x))]
    simp only [CategoryTheory.comp_apply]
    rw [← CategoryTheory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl,
      types_id_apply, ← CategoryTheory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans,
      eqToHom_refl, types_id_apply, Iso.hom_inv_id_app_apply]
  have hG'F' : transportFunctor G η' ⋙ transportFunctor F η = 𝟭 V₂.ModelCat := by
    refine transportFunctor_comp_eq_id G F hGF η' η fun B y ↦ ?_
    rw [eqToHom_map (forget V₂.ModelCat) (CategoryTheory.Functor.congr_obj hGF B)]
    simp only [η', Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
      CategoryTheory.Functor.isoWhiskerLeft_hom, CategoryTheory.Functor.whiskerLeft_app,
      Iso.symm_hom, CategoryTheory.comp_apply, Iso.inv_hom_id_app_apply]
    rw [← CategoryTheory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl,
      types_id_apply]
  exact ⟨⟨(transportFunctor F η).toCatHom, (transportFunctor G η').toCatHom,
    Cat.ext hF'G', Cat.ext hG'F'⟩, transportFunctor_comp_forget F η⟩

/-- Slice formulation of Amnestic Strictification in `Over (Cat.of (Type u))`. -/
theorem nonempty_overForgetIso_of_natIso {Δ₁ Δ₂ : OpSignature.{u, u}}
    {V₁ : PrimitiveClass Δ₁} {V₂ : PrimitiveClass Δ₂}
    (e : Cat.of V₁.ModelCat ≅ Cat.of V₂.ModelCat)
    (η : forget V₁.ModelCat ≅ e.hom.toFunctor ⋙ forget V₂.ModelCat) :
    Nonempty (Over.mk (forget V₁.ModelCat).toCatHom ≅ Over.mk (forget V₂.ModelCat).toCatHom) :=
  let ⟨e', he'⟩ := exists_strictConcreteIso_of_natIso e η; ⟨Over.isoMk e' (Cat.ext he')⟩
end Strictification
end ModelCat

section TopIsoAndSubalgebra
universe u
variable {Δ : OpSignature.{u, u}}

/-- Canonical strict concrete isomorphism `(PrimitiveClass.top Δ).ModelCat ≅ AlgCat.{u} Δ`. -/
@[expose] def topModelCatIsoAlgCat (Δ : OpSignature.{u, u}) :
    Cat.of (PrimitiveClass.top Δ).ModelCat ≅ Cat.of (AlgCat.{u} Δ) where
  hom := CategoryTheory.Functor.toCatHom
    { obj := fun A ↦ { carrier := A.carrier, str := A.str }
      map := fun f ↦ ConcreteCategory.ofHom f.hom }
  inv := CategoryTheory.Functor.toCatHom
    { obj := fun A ↦ { carrier := A.carrier, str := A.str, models := fun _ h ↦ False.elim h }
      map := fun f ↦ ConcreteCategory.ofHom f.hom }
  hom_inv_id := rfl; inv_hom_id := rfl

@[simp] theorem topModelCatIsoAlgCat_comp_forget (Δ : OpSignature.{u, u}) :
    (topModelCatIsoAlgCat Δ).hom.toFunctor ⋙ forget (AlgCat.{u} Δ) =
      forget (PrimitiveClass.top Δ).ModelCat := rfl

@[simp] theorem topModelCatIsoAlgCat_inv_comp_forget (Δ : OpSignature.{u, u}) :
    (topModelCatIsoAlgCat Δ).inv.toFunctor ⋙ forget (PrimitiveClass.top Δ).ModelCat =
      forget (AlgCat.{u} Δ) := rfl

/-- Bundle a subalgebra `S : Subalgebra Δ A` of `A : V.ModelCat` as an object of `V.ModelCat`. -/
@[expose] def ofSubalgebra (V : PrimitiveClass Δ) {A : V.ModelCat} (S : Subalgebra Δ A) :
    V.ModelCat :=
  ⟨S, A.models.subalgebra S⟩

/-- Definitional unfolding of `PrimitiveClass.ofSubalgebra`. -/
theorem ofSubalgebra_def (V : PrimitiveClass Δ) {A : V.ModelCat} (S : Subalgebra Δ A) :
    V.ofSubalgebra S = ⟨S, A.models.subalgebra S⟩ := rfl

@[simp, grind =] theorem coe_ofSubalgebra (V : PrimitiveClass Δ) {A : V.ModelCat}
    (S : Subalgebra Δ A) : (V.ofSubalgebra S : Type u) = S := rfl

end TopIsoAndSubalgebra

/-! ### Relativized Free Algebras `V.FreeAlg X` and Coproducts -/

section RelativizedFree
universe u
variable {Δ : OpSignature.{u, u}}

/-- The `V`-equational congruence setoid on `Term Δ X`. -/
@[expose] def eqSetoid (V : PrimitiveClass Δ) (X : Type u) : Setoid (Term Δ X) where
  r t₁ t₂ := ∀ (A : V.ModelCat) (v : X → A), Term.evalHom v t₁ = Term.evalHom v t₂
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h A v ↦ (h A v).symm, fun h₁ h₂ A v ↦ (h₁ A v).trans (h₂ A v)⟩

/-- Definitional unfolding of `(V.eqSetoid X).r`. -/
theorem eqSetoid_rel_def (V : PrimitiveClass Δ) (X : Type u) (t₁ t₂ : Term Δ X) :
    (V.eqSetoid X).r t₁ t₂ =
      (∀ (A : V.ModelCat) (v : X → A), Term.evalHom v t₁ = Term.evalHom v t₂) := rfl

@[simp] theorem eqSetoid_rel {V : PrimitiveClass Δ} {X : Type u} {t₁ t₂ : Term Δ X} :
    (V.eqSetoid X).r t₁ t₂ ↔
      ∀ (A : V.ModelCat) (v : X → A), Term.evalHom v t₁ = Term.evalHom v t₂ := Iff.rfl

private theorem eqSetoid_app {V : PrimitiveClass Δ} {X : Type u} (i : Δ.Idx)
    {α β : Δ.Arity i → Term Δ X} (h : ∀ k, (V.eqSetoid X).r (α k) (β k)) :
    (V.eqSetoid X).r (Term.app i α) (Term.app i β) := fun A v ↦ by
  simp only [Term.evalHom_app]; exact congrArg (InfinitaryAlgebra.op i) (funext fun k ↦ h k A v)

/-- Induced `Δ`-algebra structure on `Quotient (V.eqSetoid X)` lifting `op i` via `Quotient.out`. -/
noncomputable instance instInfinitaryAlgebraQuotientEqSetoid (V : PrimitiveClass Δ) (X : Type u) :
    InfinitaryAlgebra Δ (Quotient (V.eqSetoid X)) where
  op i γ := Quotient.mk (V.eqSetoid X) (Term.app i (fun k ↦ Quotient.out (γ k)))

@[simp] theorem quotientEqSetoid_op_mk (V : PrimitiveClass Δ) (X : Type u) (i : Δ.Idx)
    (α : Δ.Arity i → Term Δ X) :
    InfinitaryAlgebra.op i (fun k ↦ Quotient.mk (V.eqSetoid X) (α k)) =
      Quotient.mk (V.eqSetoid X) (Term.app i α) :=
  Quotient.sound <| eqSetoid_app i fun k ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk (V.eqSetoid X) (α k)))

/-- The equational quotient `Quotient (V.eqSetoid X)` models `V`. -/
theorem models_quotient_eqSetoid (V : PrimitiveClass Δ) (X : Type u) :
    V.Models (Quotient (V.eqSetoid X)) := by
  let π : AlgHom Δ (Term Δ X) (Quotient (V.eqSetoid X)) :=
    ⟨Quotient.mk (V.eqSetoid X), fun i α ↦ (quotientEqSetoid_op_mk V X i α).symm⟩
  intro e he v; let β : e.Var → Term Δ X := fun y ↦ Quotient.out (v y)
  rw [← (funext fun y ↦ Quotient.out_eq (v y) : π ∘ β = v), ← Term.comp_evalHom,
    AlgHom.comp_apply, AlgHom.comp_apply]
  refine Quotient.sound fun A w ↦ ?_
  change ((Term.evalHom w).comp (Term.evalHom β)) e.lhs =
    ((Term.evalHom w).comp (Term.evalHom β)) e.rhs
  rw [Term.comp_evalHom]; exact A.models e he (Term.evalHom w ∘ β)

/-- Bundled relativized free algebra `V.FreeAlg X : V.ModelCat` over `X : Type u`. -/
@[expose] noncomputable def FreeAlg (V : PrimitiveClass Δ) (X : Type u) : V.ModelCat :=
  ⟨Quotient (V.eqSetoid X), V.models_quotient_eqSetoid X⟩

/-- Definitional unfolding of `PrimitiveClass.FreeAlg`. -/
theorem FreeAlg_def (V : PrimitiveClass Δ) (X : Type u) :
    V.FreeAlg X = ⟨Quotient (V.eqSetoid X), V.models_quotient_eqSetoid X⟩ := rfl

@[simp, grind =] theorem coe_FreeAlg (V : PrimitiveClass Δ) (X : Type u) :
    (V.FreeAlg X : Type u) = Quotient (V.eqSetoid X) := rfl

/-- Canonical quotient homomorphism `Term Δ X → V.FreeAlg X`. -/
@[expose] noncomputable def quotMk (V : PrimitiveClass Δ) (X : Type u) :
    AlgHom Δ (Term Δ X) (V.FreeAlg X) :=
  ⟨Quotient.mk (V.eqSetoid X), fun i α ↦ (quotientEqSetoid_op_mk V X i α).symm⟩

/-- Definitional unfolding of `PrimitiveClass.quotMk`. -/
theorem quotMk_def (V : PrimitiveClass Δ) (X : Type u) :
    V.quotMk X = ⟨Quotient.mk (V.eqSetoid X), fun i α ↦ (quotientEqSetoid_op_mk V X i α).symm⟩ :=
  rfl

@[simp, grind =] theorem quotMk_apply (V : PrimitiveClass Δ) (X : Type u) (t : Term Δ X) :
    dsimp% V.quotMk X t = Quotient.mk (V.eqSetoid X) t := rfl

/-- `PrimitiveClass.quotMk` is surjective. -/
theorem quotMk_surjective (V : PrimitiveClass Δ) (X : Type u) :
    Function.Surjective (V.quotMk X) := Quotient.mk_surjective

/-- Canonical generator map `X → V.FreeAlg X` sending `x ↦ V.quotMk X (Term.var x)`. -/
@[expose] noncomputable def iot (V : PrimitiveClass Δ) (X : Type u) : X → V.FreeAlg X :=
  V.quotMk X ∘ Term.var

/-- Definitional unfolding of `PrimitiveClass.iot`. -/
theorem iot_def (V : PrimitiveClass Δ) (X : Type u) : V.iot X = V.quotMk X ∘ Term.var := rfl

@[simp, grind =] theorem iot_apply (V : PrimitiveClass Δ) (X : Type u) (x : X) :
    V.iot X x = V.quotMk X (Term.var x) := rfl

/-- Morphisms out of `V.FreeAlg X` in `V.ModelCat` are determined by their values on `V.iot X`. -/
theorem freeAlg_hom_ext {V : PrimitiveClass Δ} {X : Type u} {A : V.ModelCat}
    {f g : V.FreeAlg X ⟶ A} (h : ∀ x : X, f (V.iot X x) = g (V.iot X x)) : f = g :=
  have hcomp : f.hom.comp (V.quotMk X) = g.hom.comp (V.quotMk X) := Term.hom_ext h
  ModelCat.ext fun q ↦ let ⟨t, ht⟩ := V.quotMk_surjective X q; ht ▸ DFunLike.congr_fun hcomp t

/-- Universal mapping bijection `(V.FreeAlg X ⟶ A) ≃ (X → A)` for `A : V.ModelCat`. -/
@[expose] noncomputable def freeHomEquiv (V : PrimitiveClass Δ) {X : Type u} {A : V.ModelCat} :
    (V.FreeAlg X ⟶ A) ≃ (X → A) where
  toFun f := f ∘ V.iot X
  invFun v := ConcreteCategory.ofHom ⟨Quotient.lift (Term.evalHom v) (fun _ _ ht ↦ ht A v),
    fun i γ ↦ by
      change Term.evalHom v (Term.app i (fun k ↦ Quotient.out (γ k))) =
        InfinitaryAlgebra.op i (fun k ↦ Quotient.lift (Term.evalHom v) _ (γ k))
      rw [Term.evalHom_app]; refine congrArg (InfinitaryAlgebra.op i) (funext fun k ↦ ?_)
      conv_rhs => rw [← Quotient.out_eq (γ k)]
      rfl⟩
  left_inv _ := freeAlg_hom_ext fun _ ↦ rfl; right_inv _ := rfl

@[simp, grind =] theorem freeHomEquiv_apply (V : PrimitiveClass Δ) {X : Type u} {A : V.ModelCat}
    (f : V.FreeAlg X ⟶ A) (x : X) : V.freeHomEquiv f x = f (V.iot X x) := rfl

@[simp, grind =] theorem freeHomEquiv_symm_apply_quotMk (V : PrimitiveClass Δ) {X : Type u}
    {A : V.ModelCat} (v : X → A) (t : Term Δ X) :
    dsimp% (V.freeHomEquiv (A := A).symm v : V.FreeAlg X → A) (V.quotMk X t) =
      Term.evalHom v t := rfl

/-- Evaluating `V.freeHomEquiv.symm v` at a generator `V.iot X x` recovers `v x`. -/
@[grind =] theorem freeHomEquiv_symm_apply_iot (V : PrimitiveClass Δ) {X : Type u}
    {A : V.ModelCat} (v : X → A) (x : X) :
    (V.freeHomEquiv (A := A).symm v : V.FreeAlg X → A) (V.iot X x) = v x := rfl

/-- Relativized free algebra functor `Type u ⥤ V.ModelCat` sending `X` to `V.FreeAlg X`. -/
@[expose] noncomputable def freeFunctor (V : PrimitiveClass Δ) : Type u ⥤ V.ModelCat where
  obj X := V.FreeAlg X; map {_ Y} f := V.freeHomEquiv.symm (V.iot Y ∘ f)
  map_id _ := freeAlg_hom_ext fun _ ↦ rfl; map_comp _ _ := freeAlg_hom_ext fun _ ↦ rfl

@[simp, grind =] theorem freeFunctor_obj (V : PrimitiveClass Δ) (X : Type u) :
    V.freeFunctor.obj X = V.FreeAlg X := rfl

@[simp, grind =] theorem freeFunctor_map_iot (V : PrimitiveClass Δ) {X Y : Type u} (f : X ⟶ Y)
    (x : X) :
    dsimp% (V.freeFunctor.map f : V.FreeAlg X → V.FreeAlg Y) (V.iot X x) = V.iot Y (f x) := rfl

/-- Canonical free–forgetful adjunction `V.freeFunctor ⊣ forget V.ModelCat`. -/
@[expose] noncomputable def freeAdj (V : PrimitiveClass Δ) : V.freeFunctor ⊣ forget V.ModelCat :=
  Adjunction.mk'
    { homEquiv := fun _ _ ↦ V.freeHomEquiv.trans TypeCat.homEquiv.symm
      unit := { app := fun X ↦ TypeCat.ofHom (V.iot X), naturality := fun _ _ _ ↦ rfl }
      counit := { app := fun _ ↦ V.freeHomEquiv.symm id
                  naturality := fun _ _ _ ↦ freeAlg_hom_ext fun _ ↦ rfl }
      homEquiv_unit := rfl, homEquiv_counit := freeAlg_hom_ext fun _ ↦ rfl }

/-- `V.FreeAlg PEmpty.{u + 1}` is an initial object in `V.ModelCat`. -/
noncomputable def isInitialFreeEmpty (V : PrimitiveClass Δ) :
    Limits.IsInitial (V.FreeAlg PEmpty.{u + 1}) :=
  Limits.IsInitial.ofUniqueHom (fun _ ↦ V.freeHomEquiv.symm PEmpty.elim)
    (fun _ _ ↦ freeAlg_hom_ext fun x ↦ x.elim)

/-- Corepresentability of `forget V.ModelCat` by `V.FreeAlg PUnit.{u + 1}`. -/
@[expose] noncomputable def forgetIsoCoyonedaFreeUnit (V : PrimitiveClass Δ) :
    forget V.ModelCat ≅ coyoneda.obj (Opposite.op (V.FreeAlg PUnit.{u + 1})) where
  hom := { app := fun _ ↦ TypeCat.ofHom fun x ↦ V.freeHomEquiv.symm (fun _ ↦ x)
           naturality := fun _ _ _ ↦ by ext x; exact freeAlg_hom_ext fun ⟨⟩ ↦ rfl }
  inv := { app := fun A ↦ TypeCat.ofHom
             fun (f : V.FreeAlg PUnit.{u + 1} ⟶ A) ↦ f (V.iot PUnit.{u + 1} PUnit.unit)
           naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl; inv_hom_id := by ext _ f; exact freeAlg_hom_ext fun ⟨⟩ ↦ rfl

@[simp, grind =] theorem forgetIsoCoyonedaFreeUnit_hom_app_apply (V : PrimitiveClass Δ)
    (A : V.ModelCat) (x : A) :
    V.forgetIsoCoyonedaFreeUnit.hom.app A x = V.freeHomEquiv.symm (fun _ ↦ x) := rfl

@[simp, grind =] theorem forgetIsoCoyonedaFreeUnit_inv_app_apply (V : PrimitiveClass Δ)
    (A : V.ModelCat) (f : V.FreeAlg PUnit.{u + 1} ⟶ A) :
    V.forgetIsoCoyonedaFreeUnit.inv.app A f = f (V.iot PUnit.{u + 1} PUnit.unit) := rfl

/-- Canonical cofan exhibiting `V.FreeAlg X` from `X` copies of `V.FreeAlg PUnit.{u + 1}`. -/
@[expose] noncomputable def unitCofan (V : PrimitiveClass Δ) (X : Type u) :
    Limits.Cofan (fun _ : X ↦ V.FreeAlg PUnit.{u + 1}) :=
  Limits.Cofan.mk (V.FreeAlg X) (fun x ↦ V.freeHomEquiv.symm (fun _ ↦ V.iot X x))

@[simp, grind =] theorem unitCofan_pt (V : PrimitiveClass Δ) (X : Type u) :
    (V.unitCofan X).pt = V.FreeAlg X := rfl

@[simp, grind =] theorem unitCofan_inj (V : PrimitiveClass Δ) (X : Type u) (x : X) :
    (V.unitCofan X).inj x = V.freeHomEquiv.symm (fun _ ↦ V.iot X x) := rfl

/-- `V.FreeAlg X` is an `X`-indexed coproduct of `V.FreeAlg PUnit.{u + 1}` in `V.ModelCat`. -/
noncomputable def isColimitUnitCofan (V : PrimitiveClass Δ) (X : Type u) :
    Limits.IsColimit (V.unitCofan X) :=
  Limits.Cofan.IsColimit.mk (V.unitCofan X)
    (fun s ↦ V.freeHomEquiv.symm (fun x ↦ s.inj x (V.iot PUnit.{u + 1} PUnit.unit)))
    (fun _ _ ↦ freeAlg_hom_ext fun ⟨⟩ ↦ rfl)
    (fun _ _ hm ↦ freeAlg_hom_ext fun x ↦
      ConcreteCategory.congr_hom (hm x) (V.iot PUnit.{u + 1} PUnit.unit))

/-- Canonical cofan exhibiting `V.FreeAlg (J × W)` over `J`-indexed copies of `V.FreeAlg W`. -/
@[expose] noncomputable def freeAlgProdCofan (V : PrimitiveClass Δ) (J W : Type u) :
    Limits.Cofan (fun _ : J ↦ V.FreeAlg W) :=
  Limits.Cofan.mk (V.FreeAlg (J × W)) (fun j ↦ V.freeHomEquiv.symm (fun w ↦ V.iot (J × W) (j, w)))

@[simp, grind =] theorem freeAlgProdCofan_pt (V : PrimitiveClass Δ) (J W : Type u) :
    (V.freeAlgProdCofan J W).pt = V.FreeAlg (J × W) := rfl

@[simp, grind =] theorem freeAlgProdCofan_inj (V : PrimitiveClass Δ) (J W : Type u) (j : J) :
    (V.freeAlgProdCofan J W).inj j = V.freeHomEquiv.symm (fun w ↦ V.iot (J × W) (j, w)) := rfl

/-- `V.FreeAlg (J × W)` is a `J`-indexed coproduct of copies of `V.FreeAlg W` in `V.ModelCat`. -/
noncomputable def isColimitFreeAlgProdCofan (V : PrimitiveClass Δ) (J W : Type u) :
    Limits.IsColimit (V.freeAlgProdCofan J W) :=
  Limits.Cofan.IsColimit.mk (V.freeAlgProdCofan J W)
    (fun s ↦ V.freeHomEquiv.symm (fun p ↦ s.inj p.1 (V.iot W p.2)))
    (fun _ _ ↦ freeAlg_hom_ext fun _ ↦ rfl)
    (fun _ _ hm ↦ freeAlg_hom_ext fun ⟨j, w⟩ ↦ ConcreteCategory.congr_hom (hm j) (V.iot W w))

/-- Canonical isomorphism `(PrimitiveClass.top Δ).FreeAlg X ≅ ModelCat.of (Term Δ X) _`. -/
@[expose] noncomputable def topFreeAlgIsoTerm (Δ : OpSignature.{u, u}) (X : Type u) :
    (PrimitiveClass.top Δ).FreeAlg X ≅
      ModelCat.of (Term Δ X)
        ((PrimitiveClass.top_models (Δ := Δ) (A := Term Δ X)).mpr trivial) where
  hom := (PrimitiveClass.top Δ).freeHomEquiv.symm Term.var
  inv := ConcreteCategory.ofHom ((PrimitiveClass.top Δ).quotMk X)
  hom_inv_id := freeAlg_hom_ext fun _ ↦ rfl
  inv_hom_id := ModelCat.hom_ext (Term.hom_ext fun _ ↦ rfl)

@[simp, grind =] theorem topFreeAlgIsoTerm_hom_quotMk (Δ : OpSignature.{u, u}) (X : Type u)
    (t : Term Δ X) :
    dsimp% (topFreeAlgIsoTerm Δ X).hom ((PrimitiveClass.top Δ).quotMk X t) = t := by
  change Term.evalHom Term.var t = t; rw [Term.evalHom_var_eq_id, AlgHom.id_apply]

@[simp, grind =] theorem topFreeAlgIsoTerm_inv_apply (Δ : OpSignature.{u, u}) (X : Type u)
    (t : Term Δ X) :
    dsimp% (topFreeAlgIsoTerm Δ X).inv t = (PrimitiveClass.top Δ).quotMk X t := rfl
end RelativizedFree

/-! ### Monomorphisms and Regular Epimorphisms in `V.ModelCat` -/

namespace ModelCat
section RegularEpimorphisms
universe u
variable {Δ : OpSignature.{u, u}} {V : PrimitiveClass Δ}

/-- A morphism in `V.ModelCat` is a monomorphism if and only if its underlying map is injective. -/
theorem mono_iff_injective {A B : V.ModelCat} (f : A ⟶ B) : Mono f ↔ Function.Injective f := by
  refine ⟨fun _ a₁ a₂ ha ↦ ?_,
    fun hf ↦ ⟨fun _ _ h ↦ ext fun x ↦ hf (ConcreteCategory.congr_hom h x)⟩⟩
  let g₁ : V.FreeAlg PUnit.{u + 1} ⟶ A := V.freeHomEquiv.symm (fun _ ↦ a₁)
  let g₂ : V.FreeAlg PUnit.{u + 1} ⟶ A := V.freeHomEquiv.symm (fun _ ↦ a₂)
  have hg : g₁ ≫ f = g₂ ≫ f := freeAlg_hom_ext fun ⟨⟩ ↦ ha
  exact ConcreteCategory.congr_hom ((cancel_mono f).mp hg) (V.iot PUnit.{u + 1} PUnit.unit)

/-- Construct an explicit `RegularEpi f` witness in `V.ModelCat` for any surjective `f : A ⟶ B`. -/
noncomputable def regularEpiOfSurjective {A B : V.ModelCat} (f : A ⟶ B)
    (hf : Function.Surjective f) : RegularEpi f := by
  have : Epi f := ⟨fun _ _ h ↦ ext fun b ↦ let ⟨a, ha⟩ := hf b; ha ▸ ConcreteCategory.congr_hom h a⟩
  let K : Subalgebra Δ (A × A) :=
    ⟨{ p : A × A | f p.1 = f p.2 }, fun i α hα ↦ by
      change f (InfinitaryAlgebra.op i (Prod.fst ∘ α)) = f (InfinitaryAlgebra.op i (Prod.snd ∘ α))
      rw [f.hom.map_op, f.hom.map_op]; exact congrArg (InfinitaryAlgebra.op i) (funext hα)⟩
  let K_obj : V.ModelCat := ⟨K, (A.models.prod A.models).subalgebra K⟩
  let p₁ : K_obj ⟶ A := ConcreteCategory.ofHom (AlgHom.fst.comp K.subtypeHom)
  let p₂ : K_obj ⟶ A := ConcreteCategory.ofHom (AlgHom.snd.comp K.subtypeHom)
  have hw : p₁ ≫ f = p₂ ≫ f := ext fun x ↦ x.property
  refine { W := K_obj, left := p₁, right := p₂, w := hw, isColimit := ?_ }
  refine Cofork.IsColimit.mk (Cofork.ofπ f hw)
    (fun s ↦ by
      let sec : B → A := fun b ↦ (hf b).choose
      have hsec : ∀ b : B, f (sec b) = b := fun b ↦ (hf b).choose_spec
      have hker : ∀ a₁ a₂ : A, f a₁ = f a₂ → s.π a₁ = s.π a₂ := fun a₁ a₂ hab ↦
        ConcreteCategory.congr_hom s.condition (⟨(a₁, a₂), hab⟩ : K_obj)
      exact ConcreteCategory.ofHom ⟨fun b ↦ s.π (sec b), fun i β ↦ by
        let α : Δ.Arity i → A := fun k ↦ sec (β k)
        have hfα : f (InfinitaryAlgebra.op i α) = InfinitaryAlgebra.op i β := by
          rw [f.hom.map_op]; exact congrArg (InfinitaryAlgebra.op i) (funext fun k ↦ hsec (β k))
        rw [hker _ _ ((hsec (InfinitaryAlgebra.op i β)).trans hfα.symm), s.π.hom.map_op]; rfl⟩)
    (fun s ↦ ext fun a ↦ ConcreteCategory.congr_hom s.condition
      (⟨((hf (f a)).choose, a), (hf (f a)).choose_spec⟩ : K_obj))
    (fun s m hm ↦ (cancel_epi f).mp <| hm.trans <| (ext fun a ↦
      ConcreteCategory.congr_hom s.condition
        (⟨((hf (f a)).choose, a), (hf (f a)).choose_spec⟩ : K_obj)).symm)

/-- Every regular epimorphism `f : A ⟶ B` in `V.ModelCat` has a surjective underlying map. -/
theorem surjective_of_regularEpi {A B : V.ModelCat} {f : A ⟶ B} (hf : RegularEpi f) :
    Function.Surjective f := by
  have : Epi f := hf.epi; let S : Subalgebra Δ B := f.hom.range
  let ι : V.ofSubalgebra S ⟶ B := ConcreteCategory.ofHom S.subtypeHom
  have : Mono ι := (mono_iff_injective ι).mpr S.subtypeHom_injective
  let q : A ⟶ V.ofSubalgebra S := ConcreteCategory.ofHom f.hom.rangeRestrict
  have hqι : q ≫ ι = f := ext fun _ ↦ rfl
  have hcoeq : hf.left ≫ q = hf.right ≫ q := (cancel_mono ι).mp <| by
    rw [Category.assoc, Category.assoc, hqι, hf.w]
  obtain ⟨r, hr⟩ := hf.desc' q hcoeq
  have hrι : r ≫ ι = 𝟙 B := (cancel_epi f).mp <| by rw [← Category.assoc, hr, hqι, Category.comp_id]
  intro b; have hb : (r b).val = b := ConcreteCategory.congr_hom hrι b; exact hb ▸ (r b).property

/-- `IsRegularEpi f` holds in `V.ModelCat` if and only if `f` is surjective. -/
theorem isRegularEpi_iff_surjective {A B : V.ModelCat} (f : A ⟶ B) :
    IsRegularEpi f ↔ Function.Surjective f :=
  ⟨fun ⟨⟨hf⟩⟩ ↦ surjective_of_regularEpi hf, fun hf ↦ ⟨⟨regularEpiOfSurjective f hf⟩⟩⟩

/-- Nonempty-witness formulation of the regular epimorphism characterization in `V.ModelCat`. -/
theorem regularEpi_iff_surjective {A B : V.ModelCat} (f : A ⟶ B) :
    Nonempty (RegularEpi f) ↔ Function.Surjective f :=
  ⟨fun ⟨hf⟩ ↦ surjective_of_regularEpi hf, fun hf ↦ ⟨regularEpiOfSurjective f hf⟩⟩
end RegularEpimorphisms
end ModelCat

/-- In `(PrimitiveClass.top Δ).ModelCat`, regular epimorphisms coincide with epimorphisms. -/
theorem top_isRegularEpi_iff_epi.{u} {Δ : OpSignature.{u, u}}
    {A B : (PrimitiveClass.top Δ).ModelCat} (f : A ⟶ B) : IsRegularEpi f ↔ Epi f := by
  refine ⟨fun ⟨⟨hf⟩⟩ ↦ hf.epi, fun _ ↦ (ModelCat.isRegularEpi_iff_surjective f).mpr ?_⟩
  let fAlg : AlgCat.of A.carrier ⟶ AlgCat.of B.carrier := ConcreteCategory.ofHom f.hom
  have : Epi fAlg := ⟨fun {Z} g₁ g₂ h ↦ by
    let Ztop : (PrimitiveClass.top Δ).ModelCat := ⟨Z.carrier, fun _ hm ↦ False.elim hm⟩
    let g₁' : B ⟶ Ztop := ConcreteCategory.ofHom g₁.hom
    let g₂' : B ⟶ Ztop := ConcreteCategory.ofHom g₂.hom
    have hfg : f ≫ g₁' = f ≫ g₂' := ModelCat.ext fun a ↦ ConcreteCategory.congr_hom h a
    exact AlgCat.ext fun b ↦ ConcreteCategory.congr_hom ((cancel_epi f).mp hfg) b⟩
  exact (AlgCat.epi_iff_surjective fAlg).mp inferInstance
end PrimitiveClass

/-! ### Regular-Projective Objects and Categorical Invariance -/

section RegularProjective
section Basic
variable {C : Type*} [Category* C]

/-- An object `P` of `C` is regular-projective if every `g : P ⟶ B` lifts across every
`RegularEpi p`. -/
@[expose] def IsRegularProjective (P : C) : Prop :=
  ∀ ⦃A B : C⦄ (p : A ⟶ B), RegularEpi p → ∀ (g : P ⟶ B), ∃ h : P ⟶ A, h ≫ p = g

/-- Definitional unfolding of `IsRegularProjective`. -/
theorem isRegularProjective_def (P : C) : IsRegularProjective P =
    (∀ ⦃A B : C⦄ (p : A ⟶ B), RegularEpi p → ∀ (g : P ⟶ B), ∃ h : P ⟶ A, h ≫ p = g) := rfl

@[grind =] theorem isRegularProjective_iff {P : C} : IsRegularProjective P ↔
    ∀ ⦃A B : C⦄ (p : A ⟶ B), RegularEpi p → ∀ (g : P ⟶ B), ∃ h : P ⟶ A, h ≫ p = g := Iff.rfl

/-- Characterization of `IsRegularProjective` via the `Prop` class `IsRegularEpi`. -/
theorem isRegularProjective_iff_isRegularEpi {P : C} : IsRegularProjective P ↔
    ∀ ⦃A B : C⦄ (p : A ⟶ B), IsRegularEpi p → ∀ (g : P ⟶ B), ∃ h : P ⟶ A, h ≫ p = g :=
  ⟨fun hP _ _ p ⟨⟨hp⟩⟩ g ↦ hP p hp g, fun hP _ _ p hp g ↦ hP p ⟨⟨hp⟩⟩ g⟩

/-- Every regular epimorphism into a regular-projective object `P` admits a section. -/
theorem IsRegularProjective.exists_section {P E : C} (hP : IsRegularProjective P)
    {p : E ⟶ P} (hp : RegularEpi p) : ∃ s : P ⟶ E, s ≫ p = 𝟙 P := hP p hp (𝟙 P)

/-- Any retract of a regular-projective object is regular-projective. -/
theorem IsRegularProjective.of_retract {Q P : C} (hQ : IsRegularProjective Q)
    (s : P ⟶ Q) (r : Q ⟶ P) (hsr : s ≫ r = 𝟙 P) : IsRegularProjective P := fun _ _ p hp g ↦
  let ⟨k, hk⟩ := hQ p hp (r ≫ g)
  ⟨s ≫ k, by rw [Category.assoc, hk, ← Category.assoc, hsr, Category.id_comp]⟩

/-- Regular-projectivity transfers along categorical isomorphisms of objects. -/
theorem IsRegularProjective.of_iso {P Q : C} (e : P ≅ Q) (hP : IsRegularProjective P) :
    IsRegularProjective Q := hP.of_retract e.inv e.hom e.inv_hom_id

/-- Isomorphic objects in `C` have equivalent `IsRegularProjective` predicates. -/
theorem isRegularProjective_iso_iff {P Q : C} (e : P ≅ Q) :
    IsRegularProjective P ↔ IsRegularProjective Q :=
  ⟨IsRegularProjective.of_iso e, IsRegularProjective.of_iso e.symm⟩
end Basic

private noncomputable def regularEpiMapOfPreserves {C : Type*} [Category* C]
    {D : Type*} [Category* D] {X Y : C} {f : X ⟶ Y} (hf : RegularEpi f) (F : C ⥤ D)
    [PreservesColimit (parallelPair hf.left hf.right) F] : RegularEpi (F.map f) where
  W := F.obj hf.W; left := F.map hf.left; right := F.map hf.right
  w := by simp only [← F.map_comp, hf.w]
  isColimit := isColimitCoforkMapOfIsColimit F hf.w hf.isColimit

/-- Regular-projectivity is preserved by any equivalence of categories `E : C ≌ D`. -/
theorem IsRegularProjective.of_equivalence {C : Type*} [Category* C] {D : Type*} [Category* D]
    (E : C ≌ D) {P : C} (hP : IsRegularProjective P) :
    IsRegularProjective (E.functor.obj P) := fun A B p hp g ↦ by
  let _ : PreservesColimitsOfSize.{0, 0} E.inverse :=
    E.symm.toAdjunction.leftAdjoint_preservesColimits
  obtain ⟨h', hh'⟩ := hP (E.inverse.map p) (regularEpiMapOfPreserves hp E.inverse)
    (E.unitIso.hom.app P ≫ E.inverse.map g)
  have hnat_p : E.counitIso.hom.app A ≫ p =
      E.functor.map (E.inverse.map p) ≫ E.counitIso.hom.app B := (E.counitIso.hom.naturality p).symm
  have hnat_g : E.functor.map (E.inverse.map g) ≫ E.counitIso.hom.app B =
      E.counitIso.hom.app (E.functor.obj P) ≫ g := E.counitIso.hom.naturality g
  exact ⟨E.functor.map h' ≫ E.counitIso.hom.app A, by
    rw [Category.assoc, hnat_p, ← Category.assoc, ← E.functor.map_comp, hh', E.functor.map_comp,
      Category.assoc, hnat_g, ← Category.assoc, E.functor_unitIso_comp, Category.id_comp]⟩

/-- Equivalence invariance of `IsRegularProjective` across `E : C ≌ D`. -/
theorem isRegularProjective_equivalence_iff {C : Type*} [Category* C] {D : Type*} [Category* D]
    (E : C ≌ D) (P : C) : IsRegularProjective (E.functor.obj P) ↔ IsRegularProjective P :=
  ⟨fun h ↦ (h.of_equivalence E.symm).of_iso (E.unitIso.app P).symm, fun h ↦ h.of_equivalence E⟩

section CatIso
universe v u
/-- Regular-projectivity is preserved by any isomorphism `e : Cat.of C ≅ Cat.of D` in `Cat`. -/
theorem IsRegularProjective.of_catIso {C D : Type u} [Category.{v} C] [Category.{v} D]
    (e : Cat.of C ≅ Cat.of D) {P : C} (hP : IsRegularProjective P) :
    IsRegularProjective (e.hom.toFunctor.obj P) := hP.of_equivalence (Cat.equivOfIso e)

/-- Invariance of `IsRegularProjective` across `e : Cat.of C ≅ Cat.of D` in `Cat`. -/
theorem isRegularProjective_catIso_iff {C D : Type u} [Category.{v} C] [Category.{v} D]
    (e : Cat.of C ≅ Cat.of D) (P : C) :
    IsRegularProjective (e.hom.toFunctor.obj P) ↔ IsRegularProjective P :=
  isRegularProjective_equivalence_iff (Cat.equivOfIso e) P
end CatIso
end RegularProjective

/-! ### Regular-Projective Models and Schreier Primitive Classes -/

section Schreier
universe u
variable {Δ : OpSignature.{u, u}}

namespace PrimitiveClass
/-- Every relativized free algebra `V.FreeAlg X` is regular-projective in `V.ModelCat`. -/
theorem isRegularProjective_freeAlg (V : PrimitiveClass Δ) (X : Type u) :
    IsRegularProjective (V.FreeAlg X) := fun _ _ _ hp g ↦ by
  choose u hu using fun x : X ↦ ModelCat.surjective_of_regularEpi hp (g (V.iot X x))
  exact ⟨V.freeHomEquiv.symm u, freeAlg_hom_ext fun x ↦ hu x⟩

/-- Canonical counit evaluation morphism `V.FreeAlg P.carrier ⟶ P` extending `id : P → P`. -/
@[expose] noncomputable def evalFreeCarrier (V : PrimitiveClass Δ) (P : V.ModelCat) :
    V.FreeAlg P.carrier ⟶ P := V.freeHomEquiv.symm id
end PrimitiveClass

namespace IsRegularProjective
/-- Every regular-projective `P : V.ModelCat` admits a section into `V.FreeAlg P.carrier`. -/
theorem exists_retract_freeAlg_carrier
    {V : PrimitiveClass Δ} {P : V.ModelCat} (hP : IsRegularProjective P) :
    ∃ s : P ⟶ V.FreeAlg P.carrier, s ≫ V.evalFreeCarrier P = 𝟙 P :=
  hP.exists_section <|
    PrimitiveClass.ModelCat.regularEpiOfSurjective (V.evalFreeCarrier P)
      (fun x ↦ ⟨V.iot P.carrier x, rfl⟩)

/-- Every regular-projective `P : V.ModelCat` is isomorphic to `V.ofSubalgebra S` for a subalgebra
`S : Subalgebra Δ (V.FreeAlg P.carrier)`. -/
theorem exists_iso_ofSubalgebra_freeAlg
    {V : PrimitiveClass Δ} {P : V.ModelCat} (hP : IsRegularProjective P) :
    ∃ S : Subalgebra Δ (V.FreeAlg P.carrier), Nonempty (P ≅ V.ofSubalgebra S) := by
  obtain ⟨s, hsr⟩ := hP.exists_retract_freeAlg_carrier
  have hs_inj : Function.Injective s.hom := fun p₁ p₂ hp ↦ by
    have h1 : V.evalFreeCarrier P (s p₁) = p₁ := ConcreteCategory.congr_hom hsr p₁
    have h2 : V.evalFreeCarrier P (s p₂) = p₂ := ConcreteCategory.congr_hom hsr p₂
    have hsp : s p₁ = s p₂ := hp; rw [← h1, ← h2, hsp]
  exact ⟨s.hom.range, ⟨PrimitiveClass.ModelCat.isoOfEquiv (AlgEquiv.ofInjective s.hom hs_inj)⟩⟩
end IsRegularProjective

namespace PrimitiveClass
/-- `P : V.ModelCat` is regular-projective iff every regular epimorphism into `P` splits. -/
theorem ModelCat.isRegularProjective_iff_forall_exists_section {V : PrimitiveClass Δ}
    (P : V.ModelCat) : IsRegularProjective P ↔
      ∀ ⦃E : V.ModelCat⦄ (p : E ⟶ P), RegularEpi p → ∃ s : P ⟶ E, s ≫ p = 𝟙 P :=
  ⟨fun hP _ _ hp ↦ hP.exists_section hp, fun hsec ↦
    let ⟨s, hs⟩ := hsec (V.evalFreeCarrier P)
      (ModelCat.regularEpiOfSurjective (V.evalFreeCarrier P) (fun x ↦ ⟨V.iot P.carrier x, rfl⟩))
    (V.isRegularProjective_freeAlg P.carrier).of_retract s (V.evalFreeCarrier P) hs⟩

/-- `P : V.ModelCat` is regular-projective iff `P` is a retract of some `V.FreeAlg X`. -/
theorem ModelCat.isRegularProjective_iff_exists_retract_freeAlg {V : PrimitiveClass Δ}
    (P : V.ModelCat) : IsRegularProjective P ↔
      ∃ (X : Type u) (s : P ⟶ V.FreeAlg X) (r : V.FreeAlg X ⟶ P), s ≫ r = 𝟙 P :=
  ⟨fun hP ↦ let ⟨s, hs⟩ := hP.exists_retract_freeAlg_carrier
     ⟨P.carrier, s, V.evalFreeCarrier P, hs⟩,
   fun ⟨X, s, r, hsr⟩ ↦ (V.isRegularProjective_freeAlg X).of_retract s r hsr⟩

/-- A primitive class `V` is *Schreier* if every subalgebra of every `V.FreeAlg X` is isomorphic in
`V.ModelCat` to `V.FreeAlg Y` for some `Y : Type u`. -/
@[expose] def IsSchreier (V : PrimitiveClass Δ) : Prop :=
  ∀ (X : Type u) (S : Subalgebra Δ (V.FreeAlg X)),
    ∃ Y : Type u, Nonempty (V.ofSubalgebra S ≅ V.FreeAlg Y)

/-- Definitional unfolding of `PrimitiveClass.IsSchreier`. -/
theorem isSchreier_def (V : PrimitiveClass Δ) : V.IsSchreier =
    (∀ (X : Type u) (S : Subalgebra Δ (V.FreeAlg X)),
      ∃ Y : Type u, Nonempty (V.ofSubalgebra S ≅ V.FreeAlg Y)) := rfl

@[grind =] theorem isSchreier_iff {V : PrimitiveClass Δ} : V.IsSchreier ↔
    ∀ (X : Type u) (S : Subalgebra Δ (V.FreeAlg X)),
      ∃ Y : Type u, Nonempty (V.ofSubalgebra S ≅ V.FreeAlg Y) := Iff.rfl

/-- In a Schreier primitive class `V`, every regular-projective `P : V.ModelCat` is isomorphic to
`V.FreeAlg Y` for some `Y : Type u`. -/
theorem IsSchreier.exists_iso_freeAlg_of_isRegularProjective {V : PrimitiveClass Δ}
    (hV : V.IsSchreier) {P : V.ModelCat} (hP : IsRegularProjective P) :
    ∃ Y : Type u, Nonempty (P ≅ V.FreeAlg Y) :=
  let ⟨S, ⟨e₁⟩⟩ := hP.exists_iso_ofSubalgebra_freeAlg
  let ⟨Y, ⟨e₂⟩⟩ := hV P.carrier S; ⟨Y, ⟨e₁ ≪≫ e₂⟩⟩

/-- **Regular-Projective Characterization in Schreier Classes**: in a Schreier primitive class `V`,
`P : V.ModelCat` is regular-projective if and only if `P ≅ V.FreeAlg Y` for some `Y : Type u`. -/
theorem IsSchreier.isRegularProjective_iff_exists_iso_freeAlg {V : PrimitiveClass Δ}
    (hV : V.IsSchreier) (P : V.ModelCat) :
    IsRegularProjective P ↔ ∃ Y : Type u, Nonempty (P ≅ V.FreeAlg Y) :=
  ⟨hV.exists_iso_freeAlg_of_isRegularProjective,
   fun ⟨Y, ⟨e⟩⟩ ↦ (V.isRegularProjective_freeAlg Y).of_iso e.symm⟩

/-- The full primitive class `PrimitiveClass.top Δ` is a Schreier primitive class. -/
theorem isSchreier_top (Δ : OpSignature.{u, u}) : (PrimitiveClass.top Δ).IsSchreier := fun X S ↦ by
  let e : AlgEquiv Δ (Term Δ X) ((PrimitiveClass.top Δ).FreeAlg X) :=
    ModelCat.equivOfIso (topFreeAlgIsoTerm Δ X).symm
  let S₀ : Subalgebra Δ (Term Δ X) :=
    ⟨e ⁻¹' S, fun i α hα ↦ by
      change e (InfinitaryAlgebra.op i α) ∈ S; rw [e.map_op]; exact S.op_mem hα⟩
  let eS : AlgEquiv Δ S₀ ((PrimitiveClass.top Δ).ofSubalgebra S) :=
    { toFun := fun x ↦ ⟨e x.val, x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        change e (e.symm y.val) ∈ S; rw [e.apply_symm_apply]; exact y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_op' := fun i α ↦ Subtype.ext (e.map_op i (fun k ↦ (α k).val)) }
  let Y : Type u := S₀.FreeGenerators
  let eTerm := ModelCat.equivOfIso (topFreeAlgIsoTerm Δ Y)
  exact ⟨Y, ⟨(ModelCat.isoOfEquiv ((eTerm.trans S₀.equivTermFreeGenerators).trans eS)).symm⟩⟩
end PrimitiveClass
end Schreier

/-! ### Domain-Authentic Positive and Negative Schreier Benchmarks -/

section Witnesses
universe u

/-- Positive Schreier benchmark: over `OpSignature.pointed`, `PrimitiveClass.bot` consists solely
of singleton algebras, so every subalgebra of a free algebra is isomorphic to `FreeAlg PUnit`. -/
theorem PrimitiveClass.isSchreier_bot_pointed :
    (PrimitiveClass.bot OpSignature.pointed.{u, u}).IsSchreier := fun _ S ↦ by
  let V := PrimitiveClass.bot OpSignature.pointed.{u, u}
  have : Subsingleton (V.ofSubalgebra S) :=
    (PrimitiveClass.bot_models_iff_subsingleton).mp (V.ofSubalgebra S).models
  have : Subsingleton (V.FreeAlg PUnit.{u + 1}) :=
    (PrimitiveClass.bot_models_iff_subsingleton).mp (V.FreeAlg PUnit.{u + 1}).models
  let s₀ : V.ofSubalgebra S :=
    InfinitaryAlgebra.op (Δ := OpSignature.pointed.{u, u}) PUnit.unit PEmpty.elim
  let f₀ : V.FreeAlg PUnit.{u + 1} :=
    InfinitaryAlgebra.op (Δ := OpSignature.pointed.{u, u}) PUnit.unit PEmpty.elim
  exact ⟨PUnit.{u + 1}, ⟨PrimitiveClass.ModelCat.isoOfEquiv
    { toFun := fun _ ↦ f₀, invFun := fun _ ↦ s₀
      left_inv := fun x ↦ Subsingleton.elim s₀ x, right_inv := fun y ↦ Subsingleton.elim f₀ y
      map_op' := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩

/-- Variety of unary algebras over `OpSignature.unary` satisfying `op x ≈ op y`. -/
@[expose] def constantUnaryClass : PrimitiveClass OpSignature.unary.{u, u} :=
  ⟨{⟨ULift.{u} Bool, .app (PUnit.unit : OpSignature.unary.{u, u}.Idx) (fun _ ↦ .var (.up false)),
      .app (PUnit.unit : OpSignature.unary.{u, u}.Idx) (fun _ ↦ .var (.up true))⟩}⟩

/-- Definitional unfolding of `constantUnaryClass`. -/
theorem constantUnaryClass_def : constantUnaryClass.{u} = ⟨{⟨ULift.{u} Bool,
    .app (PUnit.unit : OpSignature.unary.{u, u}.Idx) (fun _ ↦ .var (.up false)),
    .app (PUnit.unit : OpSignature.unary.{u, u}.Idx) (fun _ ↦ .var (.up true))⟩}⟩ := rfl

/-- Negative Schreier benchmark: `constantUnaryClass` is not a Schreier primitive class, since the
constant-image subalgebra `{ op x } ⊆ FreeAlg PUnit` has cardinality `1` whereas `FreeAlg Y` is
empty when `Y` is empty and has at least two elements when `Y` is nonempty. -/
theorem not_isSchreier_constantUnaryClass : ¬ (constantUnaryClass.{u}).IsSchreier := fun hSch ↦ by
  let V := constantUnaryClass.{u}; let idx : OpSignature.unary.{u, u}.Idx := PUnit.unit
  let c : V.FreeAlg PUnit.{u + 1} :=
    InfinitaryAlgebra.op idx (fun _ ↦ V.iot PUnit.{u + 1} PUnit.unit)
  have hc_const : ∀ x : V.FreeAlg PUnit.{u + 1}, InfinitaryAlgebra.op idx (fun _ ↦ x) = c :=
    fun x ↦ by
      let eqU : Equation OpSignature.unary.{u, u} :=
        ⟨ULift.{u} Bool, .app idx (fun _ ↦ .var (.up false)), .app idx (fun _ ↦ .var (.up true))⟩
      simpa only [eqU, Term.evalHom_app, Function.comp_def, Term.evalHom_var] using
        (V.FreeAlg PUnit.{u + 1}).models eqU (Set.mem_singleton eqU)
          (fun b ↦ Bool.casesOn b.down x (V.iot PUnit.{u + 1} PUnit.unit))
  let S : Subalgebra OpSignature.unary.{u, u} (V.FreeAlg PUnit.{u + 1}) :=
    ⟨{c}, fun ⟨⟩ α _ ↦ hc_const (α PUnit.unit)⟩
  obtain ⟨Y, ⟨e⟩⟩ := hSch PUnit.{u + 1} S
  by_cases hY : Nonempty Y
  · obtain ⟨y₀⟩ := hY
    let strB : InfinitaryAlgebra OpSignature.unary.{u, u} (ULift.{u} Bool) := ⟨fun _ _ ↦ .up false⟩
    let B : V.ModelCat := @PrimitiveClass.ModelCat.mk _ V (ULift.{u} Bool) strB
      (fun _ he _ ↦ by cases Set.eq_of_mem_singleton he; rfl)
    let φ : V.FreeAlg Y ⟶ B := V.freeHomEquiv.symm (fun _ ↦ .up true)
    have h₁ : φ (V.iot Y y₀) = .up true := rfl
    have h₂ : φ (InfinitaryAlgebra.op idx (fun _ ↦ V.iot Y y₀)) = .up false :=
      φ.hom.map_op idx (fun _ ↦ V.iot Y y₀)
    have hne : V.iot Y y₀ ≠ InfinitaryAlgebra.op idx (fun _ ↦ V.iot Y y₀) := fun heq ↦ by
      rw [heq] at h₁; exact Bool.noConfusion (ULift.up.inj (h₁.symm.trans h₂))
    have hsubS : Subsingleton (V.ofSubalgebra S) :=
      ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext (hx.trans hy.symm)⟩
    have : Subsingleton (V.FreeAlg Y) :=
      (PrimitiveClass.ModelCat.equivOfIso e).toEquiv.subsingleton_congr.mp hsubS
    exact hne (Subsingleton.elim _ _)
  · have : IsEmpty Y := not_nonempty_iff.mp hY
    let strE : InfinitaryAlgebra OpSignature.unary.{u, u} PEmpty.{u + 1} :=
      ⟨fun _ α ↦ (α PUnit.unit).elim⟩
    let E : V.ModelCat := @PrimitiveClass.ModelCat.mk _ V PEmpty.{u + 1} strE
      (fun _ he v ↦ by cases Set.eq_of_mem_singleton he; exact (v (.up false)).elim)
    exact PEmpty.elim ((V.freeHomEquiv.symm isEmptyElim : V.FreeAlg Y ⟶ E) (e.hom ⟨c, rfl⟩))
end Witnesses

end PaperLib.UniversalAlgebra
