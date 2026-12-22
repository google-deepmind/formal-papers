module

public import PaperLib.CategoryTheory.Operad.Basic
public import PaperLib.CategoryTheory.Operad.Multicategory

/-!
# Endomorphism Operads, Single-Object Deloopings, and Categories of Operadic Algebras
This module develops the representation theory of coordinate-free symmetric operads inside
arbitrary coordinate-free symmetric multicategories: endomorphism operads
`Operad.ofMulticategoryEnd`, single-object delooping multicategories `OperadSingleObj`, categories
of operadic algebras `Operad.Alg O C`, the equivalence `Operad.algMultifunctorEquiv` with
multifunctors out of `OperadSingleObj O`, faithful and conservative forgetful functors to
`UnderlyingCat C`, contravariant restriction along operad morphisms and covariant pushforward along
multifunctors, and the equivalence of algebras over the initial operad `Operad.idOperad` with
`UnderlyingCat C`.

## Main declarations
- `CategoryTheory.Operad.ofMulticategoryEnd`, `CategoryTheory.Operad.ofMulticategoryEnd_type_eq`,
  `CategoryTheory.Operad.ofMulticategoryEndTypeIso`, `CategoryTheory.Operad.semimoduleEnd`:
  endomorphism operads in arbitrary symmetric multicategories, comparison with `Operad.typeEnd`,
  and multilinear endomorphism operads of semimodules.
- `CategoryTheory.OperadSingleObj`, `CategoryTheory.OperadSingleObj.star`,
  `CategoryTheory.OperadSingleObj.instSymmetricMulticategory`,
  `CategoryTheory.OperadSingleObj.map`, `CategoryTheory.Operad.ofMulticategoryEndSingleObjIso`:
  single-object delooping symmetric multicategory `BO` of an operad `O`, functoriality in operad
  morphisms, and the canonical operad isomorphism `End_{BO}(*) ≅ O`.
- `CategoryTheory.Operad.Alg`, `CategoryTheory.Operad.Alg.Hom`,
  `CategoryTheory.Operad.Alg.instCategory`, `CategoryTheory.Operad.TypeAlg`,
  `CategoryTheory.Operad.SemimoduleAlg`, `CategoryTheory.Operad.Alg.ofTypeEndHom`,
  `CategoryTheory.Operad.Alg.toTypeEndHom`, `CategoryTheory.Operad.Alg.type_map_act_iff`,
  `CategoryTheory.Operad.Alg.mkTypeHom`: categories of `O`-algebras in any symmetric multicategory
  and specialized `Type v` / `SemimoduleCat.{v} R` interfaces.
- `CategoryTheory.Operad.Alg.ofEndHom`, `CategoryTheory.Operad.Alg.toEndHom`,
  `CategoryTheory.Operad.algStructEquivHomEnd`,
  `CategoryTheory.Operad.typeAlgStructEquivHomTypeEnd`,
  `CategoryTheory.Operad.algMultifunctorEquiv`: bijection between `O`-algebra structures on `X` and
  operad morphisms `O ⟶ End_C(X)`, and equivalence
  `Operad.Alg O C ≌ Multifunctor (OperadSingleObj O) C`.
- `CategoryTheory.Operad.Alg.forget`, `CategoryTheory.Operad.Alg.instFaithfulForget`,
  `CategoryTheory.Operad.Alg.instReflectsIsomorphismsForget`, `CategoryTheory.Operad.Alg.restrict`,
  `CategoryTheory.Operad.Alg.pushforward`, `CategoryTheory.Operad.idOperadAlgEquiv`: faithful and
  conservative forgetful functor, contravariant restriction, covariant pushforward, and equivalence
  `Operad.Alg Operad.idOperad C ≌ UnderlyingCat C`.

## References

* Dylan Rupel, David I. Spivak, *The operad of temporal wiring diagrams: formalizing a graphical
  language for discrete-time processes*, arXiv:1307.6894 (2013) (source licensed under CC BY
  3.0).
-/

@[expose] public section
universe v v₁ v₂ v₃ u u₁ u₂ u₃
namespace CategoryTheory
namespace Operad
section EndomorphismOperad
/-- The endomorphism symmetric operad `End_C(X)` of an object `X : C` in a coordinate-free
symmetric multicategory `C`, with `I`-ary operations `Multihom (fun _ : I ↦ X) X`. -/
def ofMulticategoryEnd {C : Type u} [SymmetricMulticategory.{v, u} C] (X : C) : Operad.{v} where
  Op I := SymmetricMulticategory.Multihom (fun _ : I ↦ X) X
  unit := SymmetricMulticategory.id X
  reindex e θ := SymmetricMulticategory.reindex e θ
  comp θ φ := SymmetricMulticategory.comp θ φ
  reindex_refl := SymmetricMulticategory.reindex_refl
  reindex_trans := SymmetricMulticategory.reindex_trans
  comp_assoc := SymmetricMulticategory.comp_assoc
  unit_comp := SymmetricMulticategory.id_comp
  comp_unit := SymmetricMulticategory.comp_id
  reindex_comp := fun {_ _ _ _} σ {_ _} θ φ ↦ SymmetricMulticategory.reindex_comp σ θ φ
  comp_reindex := SymmetricMulticategory.comp_reindex
section Components
variable {C : Type u} [SymmetricMulticategory.{v, u} C] (X : C)
/-- Unfolding of the operation types of `ofMulticategoryEnd X`. -/
lemma ofMulticategoryEnd_op (I : Type) [Finite I] :
    (ofMulticategoryEnd X).Op I = SymmetricMulticategory.Multihom (fun _ : I ↦ X) X := rfl

/-- The unit operation of `ofMulticategoryEnd X` is `SymmetricMulticategory.id X`. -/
@[simp, grind =] lemma ofMulticategoryEnd_unit :
    (ofMulticategoryEnd X).unit = SymmetricMulticategory.id X := rfl

/-- Reindexing in `ofMulticategoryEnd X` is `SymmetricMulticategory.reindex`. -/
@[simp, grind =] lemma ofMulticategoryEnd_reindex {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : (ofMulticategoryEnd X).Op I) :
    (ofMulticategoryEnd X).reindex e θ = SymmetricMulticategory.reindex e θ := rfl

/-- Simultaneous composition in `ofMulticategoryEnd X` is `SymmetricMulticategory.comp`. -/
@[simp, grind =] lemma ofMulticategoryEnd_comp {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)]
    (θ : (ofMulticategoryEnd X).Op I) (φ : ∀ i, (ofMulticategoryEnd X).Op (J i)) :
    (ofMulticategoryEnd X).comp θ φ = SymmetricMulticategory.comp θ φ := rfl
end Components
private lemma operad_ext {O₁ O₂ : Operad.{v}}
    (hOp : ∀ (I : Type) [Finite I], O₁.Op I = O₂.Op I)
    (hunit : O₁.unit ≍ O₂.unit)
    (hreindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (θ₁ : O₁.Op I) (θ₂ : O₂.Op I),
      θ₁ ≍ θ₂ → O₁.reindex e θ₁ ≍ O₂.reindex e θ₂)
    (hcomp : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
      (θ₁ : O₁.Op I) (θ₂ : O₂.Op I) (φ₁ : ∀ i, O₁.Op (J i)) (φ₂ : ∀ i, O₂.Op (J i)),
      θ₁ ≍ θ₂ → (∀ i, φ₁ i ≍ φ₂ i) → O₁.comp θ₁ φ₁ ≍ O₂.comp θ₂ φ₂) : O₁ = O₂ := by
  rcases O₁ with ⟨Op₁, u₁, r₁, c₁, _, _, _, _, _, _, _⟩
  rcases O₂ with ⟨Op₂, u₂, r₂, c₂, _, _, _, _, _, _, _⟩
  obtain rfl : Op₁ = Op₂ := funext fun I ↦ funext fun _ ↦ hOp I
  obtain rfl : u₁ = u₂ := eq_of_heq hunit
  obtain rfl : @r₁ = @r₂ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
    funext fun e ↦ funext fun θ ↦ eq_of_heq (hreindex e θ θ HEq.rfl)
  obtain rfl : @c₁ = @c₂ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
    funext fun θ ↦ funext fun φ ↦ eq_of_heq (hcomp θ θ φ φ HEq.rfl fun _ ↦ HEq.rfl)
  rfl

/-- On `C = Type v`, the multicategorical endomorphism operad `ofMulticategoryEnd X` coincides
literally with the set-theoretic endomorphism operad `typeEnd X`. -/
theorem ofMulticategoryEnd_type_eq (X : Type v) : ofMulticategoryEnd X = typeEnd X :=
  operad_ext (fun _ ↦ rfl) HEq.rfl
    (fun e θ₁ θ₂ hθ ↦ by
      cases hθ; apply heq_of_eq; funext x
      simp only [ofMulticategoryEnd_reindex]
      refine congrArg θ₁ <| funext fun i ↦ ?_
      obtain ⟨i', rfl⟩ := e.surjective i
      exact (Equiv.piCongrLeft_apply_apply (fun _ : _ ↦ X) e x i').trans
        (congrArg x (e.symm_apply_apply i').symm))
    (fun θ₁ θ₂ φ₁ φ₂ hθ hφ ↦ by
      cases hθ
      obtain rfl : φ₁ = φ₂ := funext fun i ↦ eq_of_heq (hφ i)
      exact HEq.rfl)

/-- Canonical operad isomorphism `ofMulticategoryEnd X ≅ typeEnd X` for any `X : Type v`, acting as
the identity on every `I`-ary operation space `(I → X) → X`. -/
def ofMulticategoryEndTypeIso (X : Type v) : ofMulticategoryEnd X ≅ typeEnd X :=
  isoMk (fun {I} [_] ↦ Equiv.refl ((I → X) → X)) rfl
    (fun e θ ↦ funext fun x ↦ congrArg θ <| funext fun i ↦ by
      obtain ⟨i', rfl⟩ := e.surjective i; simp)
    (fun _ _ ↦ rfl)

/-- Forward component evaluation of `ofMulticategoryEndTypeIso X`. -/
@[simp, grind =] lemma ofMulticategoryEndTypeIso_hom_app (X : Type v) {I : Type} [Finite I]
    (θ : (ofMulticategoryEnd X).Op I) : (ofMulticategoryEndTypeIso X).hom.app θ = θ := rfl

/-- Inverse component evaluation of `ofMulticategoryEndTypeIso X`. -/
@[simp, grind =] lemma ofMulticategoryEndTypeIso_inv_app (X : Type v) {I : Type} [Finite I]
    (θ : (typeEnd X).Op I) : (ofMulticategoryEndTypeIso X).inv.app θ = θ := rfl

/-- The multilinear endomorphism operad `End_R(M)` of an `R`-semimodule `M : SemimoduleCat.{v} R`,
whose `I`-ary operations are `R`-multilinear maps `(Π _ : I, M) →ₘₗ[R] M`. -/
abbrev semimoduleEnd (R : Type u) [Semiring R] (M : SemimoduleCat.{v} R) : Operad.{v} :=
  ofMulticategoryEnd M

/-- Unfolding definition of `semimoduleEnd R M`. -/
lemma semimoduleEnd_def (R : Type u) [Semiring R] (M : SemimoduleCat.{v} R) :
    semimoduleEnd R M = ofMulticategoryEnd M := rfl

end EndomorphismOperad
end Operad

section OperadSingleObj

/-- The single-object delooping carrier `OperadSingleObj O` (`BO`) associated to a symmetric operad
`O`: a single object `OperadSingleObj.star O` whose endomorphisms are the operations of `O`. -/
structure OperadSingleObj (O : Operad.{v}) : Type

namespace OperadSingleObj

/-- The unique object `*` of `OperadSingleObj O`. -/
def star (O : Operad.{v}) : OperadSingleObj O := ⟨⟩

/-- Unfolding definition of `OperadSingleObj.star O`. -/
lemma star_def (O : Operad.{v}) : star O = ⟨⟩ := rfl

/-- Any two elements of `OperadSingleObj O` are equal. -/
@[ext] lemma ext {O : Operad.{v}} (x y : OperadSingleObj O) : x = y := rfl

/-- Unique-element instance on `OperadSingleObj O` with default `OperadSingleObj.star O`. -/
instance instUnique (O : Operad.{v}) : Unique (OperadSingleObj O) where
  default := star O
  uniq _ := rfl

/-- Every element of `OperadSingleObj O` equals `star O`. -/
lemma eq_star {O : Operad.{v}} (x : OperadSingleObj O) : x = star O := rfl

/-- Coordinate-free symmetric multicategory structure on `OperadSingleObj O` whose `I`-ary
multimorphisms are `O.Op I`. -/
instance instSymmetricMulticategory (O : Operad.{v}) :
    SymmetricMulticategory.{v, 0} (OperadSingleObj O) where
  Multihom {I} _ _ _ := O.Op I
  id _ := O.unit
  reindex e θ := O.reindex e θ
  comp θ φ := O.comp θ φ
  reindex_refl := O.reindex_refl
  reindex_trans e₁ e₂ θ := O.reindex_trans e₁ e₂ θ
  comp_assoc := O.comp_assoc
  id_comp := O.unit_comp
  comp_id := O.comp_unit
  reindex_comp σ θ φ := O.reindex_comp σ θ φ
  comp_reindex := O.comp_reindex

/-- Multimorphism types in `OperadSingleObj O` coincide with `O.Op I`. -/
lemma multihom_def (O : Operad.{v}) {I : Type} [Finite I] (X : I → OperadSingleObj O)
    (Y : OperadSingleObj O) :
    SymmetricMulticategory.Multihom X Y = O.Op I := rfl

/-- The unary identity multimorphism in `OperadSingleObj O` is `O.unit`. -/
@[simp, grind =] lemma multihom_id (O : Operad.{v}) (X : OperadSingleObj O) :
    SymmetricMulticategory.id X = O.unit := rfl

/-- Reindexing in `OperadSingleObj O` is `O.reindex`. -/
@[simp, grind =] lemma multihom_reindex (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I']
    {X : I → OperadSingleObj O} {Y : OperadSingleObj O} (e : I' ≃ I)
    (θ : SymmetricMulticategory.Multihom X Y) :
    SymmetricMulticategory.reindex e θ = O.reindex e θ := rfl

/-- Simultaneous composition in `OperadSingleObj O` is `O.comp`. -/
@[simp, grind =] lemma multihom_comp (O : Operad.{v}) {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → OperadSingleObj O} {Z : OperadSingleObj O} {X : (i : I) → J i → OperadSingleObj O}
    (θ : SymmetricMulticategory.Multihom Y Z)
    (φ : (i : I) → SymmetricMulticategory.Multihom (X i) (Y i)) :
    SymmetricMulticategory.comp θ φ = O.comp θ φ := rfl

/-- Functoriality of single-object delooping: an operad morphism `φ : O₁ ⟶ O₂` induces a
multifunctor `Multifunctor (OperadSingleObj O₁) (OperadSingleObj O₂)`. -/
@[simps] def map {O₁ O₂ : Operad.{v}} (φ : O₁ ⟶ O₂) :
    Multifunctor (OperadSingleObj O₁) (OperadSingleObj O₂) where
  obj _ := star O₂
  map θ := φ.app θ
  map_id _ := φ.map_unit
  map_reindex e θ := φ.map_reindex e θ
  map_comp θ ψ := φ.map_comp θ ψ

/-- Object-map characterization of `OperadSingleObj.map φ`. -/
lemma map_def {O₁ O₂ : Operad.{v}} (φ : O₁ ⟶ O₂) :
    (map φ).obj = fun _ ↦ star O₂ := rfl

/-- Delooping sends the identity operad morphism to the identity multifunctor. -/
@[simp, grind =] lemma map_id_operad (O : Operad.{v}) :
    map (𝟙 O) = Multifunctor.id (OperadSingleObj O) :=
  Multifunctor.ext (fun x ↦ (eq_star x).symm) fun _ ↦ HEq.rfl

/-- Delooping preserves composition of operad morphisms. -/
@[simp, grind =] lemma map_comp_operad {O₁ O₂ O₃ : Operad.{v}} (φ : O₁ ⟶ O₂) (ψ : O₂ ⟶ O₃) :
    map (φ ≫ ψ) = (map φ).comp (map ψ) := rfl

end OperadSingleObj
end OperadSingleObj

namespace Operad
section OperadSingleObjEnd

/-- Canonical operad isomorphism `ofMulticategoryEnd (OperadSingleObj.star O) ≅ O` identifying the
endomorphism operad of the unique object in `OperadSingleObj O` with `O`. -/
def ofMulticategoryEndSingleObjIso (O : Operad.{v}) :
    ofMulticategoryEnd (OperadSingleObj.star O) ≅ O :=
  isoMk (fun {I} [_] ↦ Equiv.refl (O.Op I)) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Forward component evaluation of `ofMulticategoryEndSingleObjIso O`. -/
@[simp, grind =] lemma ofMulticategoryEndSingleObjIso_hom_app (O : Operad.{v})
    {I : Type} [Finite I] (θ : (ofMulticategoryEnd (OperadSingleObj.star O)).Op I) :
    (ofMulticategoryEndSingleObjIso O).hom.app θ = θ := rfl

/-- Inverse component evaluation of `ofMulticategoryEndSingleObjIso O`. -/
@[simp, grind =] lemma ofMulticategoryEndSingleObjIso_inv_app (O : Operad.{v})
    {I : Type} [Finite I] (θ : O.Op I) :
    (ofMulticategoryEndSingleObjIso O).inv.app θ = θ := rfl

end OperadSingleObjEnd
section Algebras

/-- An `O`-algebra in a coordinate-free symmetric multicategory `C`, consisting of a carrier object
`carrier : C` and structure maps `act : O.Op I → Multihom (fun _ : I ↦ carrier) carrier`
preserving the operadic unit, bijection reindexing, and simultaneous composition. -/
structure Alg (O : Operad.{v₁}) (C : Type u) [SymmetricMulticategory.{v₂, u} C] :
    Type (max 1 u v₁ v₂) where
  /-- Underlying object in `C`. -/
  carrier : C
  /-- Evaluation of `I`-ary operations of `O` as multimorphisms on `carrier`. -/
  act : {I : Type} → [Finite I] → O.Op I →
    SymmetricMulticategory.Multihom (fun _ : I ↦ carrier) carrier
  /-- Preservation of the operadic unit. -/
  act_unit : act O.unit = SymmetricMulticategory.id carrier
  /-- Compatibility with contravariant bijection reindexing. -/
  act_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (θ : O.Op I),
    act (O.reindex e θ) = SymmetricMulticategory.reindex e (act θ)
  /-- Compatibility with simultaneous operadic composition. -/
  act_comp : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (θ : O.Op I) (φ : ∀ i, O.Op (J i)),
    act (O.comp θ φ) = SymmetricMulticategory.comp (act θ) (fun i ↦ act (φ i))

attribute [simp, grind =] Alg.act_unit Alg.act_reindex Alg.act_comp
/-- Abbreviation for `O`-algebras in `Type v` (`Alg O (Type v)`). -/
abbrev TypeAlg (O : Operad.{v}) : Type (v + 1) := Alg O (Type v)

/-- Abbreviation for `O`-algebras in `SemimoduleCat.{v} R` (`Alg O (SemimoduleCat.{v} R)`). -/
abbrev SemimoduleAlg (O : Operad.{v}) (R : Type u) [Semiring R] : Type (max (v + 1) u) :=
  Alg O (SemimoduleCat.{v} R)
namespace Alg
section Category
variable {O : Operad.{v₁}} {C : Type u} [SymmetricMulticategory.{v₂, u} C]

/-- Extensionality for `O`-algebras in `C` with equal carriers and heterogeneously equal structure
maps. -/
theorem ext {A B : Alg O C} (hc : A.carrier = B.carrier)
    (ha : ∀ {I : Type} [Finite I] (θ : O.Op I), A.act θ ≍ B.act θ) : A = B := by
  rcases A with ⟨cA, actA, _, _, _⟩
  rcases B with ⟨cB, actB, _, _, _⟩
  subst hc
  simp only [mk.injEq, true_and]
  apply heq_of_eq
  funext I _ θ
  exact eq_of_heq (ha θ)

/-- A morphism of `O`-algebras `A ⟶ B` in a symmetric multicategory `C`, consisting of a unary
multimorphism `hom : Multihom (fun _ : PUnit ↦ A.carrier) B.carrier` intertwining `A.act θ` and
`B.act θ` for every operation `θ : O.Op I`. -/
@[ext] structure Hom (A B : Alg O C) : Type v₂ where
  /-- Underlying unary multimorphism from `A.carrier` to `B.carrier`. -/
  hom : SymmetricMulticategory.Multihom (fun _ : PUnit ↦ A.carrier) B.carrier
  /-- Equivariance with respect to all `I`-ary operations of `O`. -/
  map_act : ∀ {I : Type} [Finite I] (θ : O.Op I),
    SymmetricMulticategory.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
      (SymmetricMulticategory.comp hom (fun _ ↦ A.act θ)) =
    SymmetricMulticategory.reindex (Equiv.sigmaPUnit I).symm
      (SymmetricMulticategory.comp (B.act θ) (fun _ ↦ hom))

/-- Category structure on `Operad.Alg O C` with identities and composition inherited from
`UnderlyingCat C`. -/
instance instCategory : Category.{v₂} (Alg O C) where
  Hom := Hom
  id A :=
    { hom := SymmetricMulticategory.id A.carrier
      map_act := fun _ ↦ by simp }
  comp {A B D} f g :=
    { hom := SymmetricMulticategory.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
        (SymmetricMulticategory.comp g.hom (fun _ ↦ f.hom))
      map_act := fun {I} _ θ ↦
        (SymmetricMulticategory.unary_postcomp_assoc (A.act θ) f.hom g.hom).trans <|
          (congrArg (fun u ↦ SymmetricMulticategory.reindex
            (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
            (SymmetricMulticategory.comp g.hom (fun _ ↦ u))) (f.map_act θ)).trans <|
          (SymmetricMulticategory.unary_postcomp_precomp (fun _ ↦ f.hom) (B.act θ) g.hom).trans <|
          (congrArg (fun u ↦ SymmetricMulticategory.reindex (Equiv.sigmaPUnit I).symm
            (SymmetricMulticategory.comp u (fun _ ↦ f.hom))) (g.map_act θ)).trans
            (SymmetricMulticategory.unary_precomp_assoc
              (fun _ ↦ f.hom) (fun _ ↦ g.hom) (D.act θ)).symm }
  id_comp {A _} f := by
    ext
    exact (SymmetricMulticategory.reindex_eq_of_eq
      (Equiv.ext fun ⟨⟩ ↦ rfl :
        (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm = (Equiv.sigmaPUnit PUnit).symm)
      rfl rfl (SymmetricMulticategory.comp f.hom
        (fun _ ↦ SymmetricMulticategory.id A.carrier))).trans
      (SymmetricMulticategory.comp_id f.hom)
  comp_id f := by ext; exact SymmetricMulticategory.id_comp f.hom
  assoc f g h := by
    ext; exact (SymmetricMulticategory.unary_postcomp_assoc f.hom g.hom h.hom).symm

/-- Extensionality for `O`-algebra morphisms by equality of underlying unary multimorphisms. -/
@[ext] lemma hom_ext {A B : Alg O C} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Underlying unary multimorphism of the identity `O`-algebra morphism `𝟙 A`. -/
@[simp, grind =] lemma id_hom (A : Alg O C) :
    Hom.hom (𝟙 A) = SymmetricMulticategory.id A.carrier := rfl

/-- Underlying unary multimorphism of a composite `f ≫ g` of `O`-algebra morphisms. -/
@[simp, grind =] lemma comp_hom {A B D : Alg O C} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).hom =
      SymmetricMulticategory.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
        (SymmetricMulticategory.comp g.hom (fun _ ↦ f.hom)) := rfl

end Category
section EndRepresentation
variable {O : Operad.{v}} {C : Type u} [SymmetricMulticategory.{v, u} C]

/-- Construct an `O`-algebra on `X : C` from an operad morphism `α : O ⟶ ofMulticategoryEnd X`. -/
@[simps] def ofEndHom (X : C) (α : O ⟶ ofMulticategoryEnd X) : Alg O C where
  carrier := X
  act θ := α.app θ
  act_unit := α.map_unit
  act_reindex e θ := α.map_reindex e θ
  act_comp θ φ := α.map_comp θ φ

/-- Carrier characterization of `Alg.ofEndHom X α`. -/
lemma ofEndHom_def (X : C) (α : O ⟶ ofMulticategoryEnd X) :
    (ofEndHom X α).carrier = X := rfl

/-- Extract the operad morphism `O ⟶ ofMulticategoryEnd A.carrier` from an `O`-algebra `A`. -/
@[simps] def toEndHom (A : Alg O C) : O ⟶ ofMulticategoryEnd A.carrier where
  app θ := A.act θ
  map_unit := A.act_unit
  map_reindex e θ := A.act_reindex e θ
  map_comp θ φ := A.act_comp θ φ

/-- Extracting the endomorphism morphism after `Alg.ofEndHom X α` recovers `α`. -/
@[simp, grind =] lemma toEndHom_ofEndHom (X : C) (α : O ⟶ ofMulticategoryEnd X) :
    toEndHom (ofEndHom X α) = α := rfl

/-- Reconstructing an `O`-algebra from `A.toEndHom` recovers `A`. -/
@[simp, grind =] lemma ofEndHom_toEndHom (A : Alg O C) :
    ofEndHom A.carrier A.toEndHom = A := rfl

end EndRepresentation
section TypeEndRepresentation
variable {O : Operad.{v}}

/-- Construct an `O`-algebra in `Type v` on `X : Type v` from an operad morphism
`α : O ⟶ typeEnd X`. -/
@[simps!] def ofTypeEndHom (X : Type v) (α : O ⟶ typeEnd X) : Alg O (Type v) :=
  ofEndHom X (α ≫ (ofMulticategoryEndTypeIso X).inv)

/-- Carrier characterization of `Alg.ofTypeEndHom X α`. -/
lemma ofTypeEndHom_def (X : Type v) (α : O ⟶ typeEnd X) :
    (ofTypeEndHom X α).carrier = X := rfl

/-- Extract the operad morphism `O ⟶ typeEnd A.carrier` from an `O`-algebra `A` in `Type v`. -/
@[simps!] def toTypeEndHom (A : Alg O (Type v)) : O ⟶ typeEnd A.carrier :=
  A.toEndHom ≫ (ofMulticategoryEndTypeIso A.carrier).hom

/-- Extracting the `typeEnd` morphism after `Alg.ofTypeEndHom X α` recovers `α`. -/
@[simp, grind =] lemma toTypeEndHom_ofTypeEndHom (X : Type v) (α : O ⟶ typeEnd X) :
    toTypeEndHom (ofTypeEndHom X α) = α := rfl

/-- Reconstructing a `Type v`-algebra from `A.toTypeEndHom` recovers `A`. -/
@[simp, grind =] lemma ofTypeEndHom_toTypeEndHom (A : Alg O (Type v)) :
    ofTypeEndHom A.carrier A.toTypeEndHom = A := rfl

/-- Pointwise characterization of the `O`-algebra morphism condition in `Type v`. -/
theorem type_map_act_iff {A B : Alg O (Type v)} (f : (PUnit → A.carrier) → B.carrier) :
    (∀ {I : Type} [Finite I] (θ : O.Op I),
      SymmetricMulticategory.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
        (SymmetricMulticategory.comp f (fun _ ↦ A.act θ)) =
      SymmetricMulticategory.reindex (Equiv.sigmaPUnit I).symm
        (SymmetricMulticategory.comp (B.act θ) (fun _ ↦ f))) ↔
    ∀ {I : Type} [Finite I] (θ : O.Op I) (a : I → A.carrier),
      f (fun _ ↦ A.act θ a) = B.act θ (fun i ↦ f (fun _ ↦ a i)) := by
  have hLHS : ∀ {I : Type} [Finite I] (θ : O.Op I) (a : I → A.carrier),
      SymmetricMulticategory.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
        (SymmetricMulticategory.comp f (fun _ ↦ A.act θ)) a = f (fun _ ↦ A.act θ a) :=
    fun {I} _ θ a ↦ congrArg f <| funext fun ⟨⟩ ↦ congrArg (A.act θ) <| funext fun j ↦
      Equiv.piCongrLeft_apply_apply (fun _ : Σ _ : PUnit.{1}, I ↦ A.carrier)
        (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm a j
  have hRHS : ∀ {I : Type} [Finite I] (θ : O.Op I) (a : I → A.carrier),
      SymmetricMulticategory.reindex (Equiv.sigmaPUnit I).symm
        (SymmetricMulticategory.comp (B.act θ) (fun _ ↦ f)) a =
        B.act θ (fun i ↦ f (fun _ ↦ a i)) :=
    fun {I} _ θ a ↦ congrArg (B.act θ) <| funext fun i ↦ congrArg f <| funext fun ⟨⟩ ↦
      Equiv.piCongrLeft_apply_apply (fun _ : Σ _ : I, PUnit.{1} ↦ A.carrier)
        (Equiv.sigmaPUnit I).symm a i
  exact ⟨fun h I _ θ a ↦ (hLHS θ a).symm.trans ((congrFun (h θ) a).trans (hRHS θ a)),
    fun h I _ θ ↦ funext fun a ↦ (hLHS θ a).trans ((h θ a).trans (hRHS θ a).symm)⟩

/-- Construct a morphism `A ⟶ B` in `Operad.Alg O (Type v)` from an ordinary map
`f : A.carrier → B.carrier` commuting with all `I`-ary operations of `O`. -/
def mkTypeHom {A B : Alg O (Type v)} (f : A.carrier → B.carrier)
    (hf : ∀ {I : Type} [Finite I] (θ : O.Op I) (a : I → A.carrier),
      f (A.act θ a) = B.act θ (f ∘ a)) : A ⟶ B where
  hom u := f (u PUnit.unit)
  map_act := (type_map_act_iff (fun u ↦ f (u PUnit.unit))).mpr fun θ a ↦ hf θ a

/-- Evaluation of the underlying unary map of `Alg.mkTypeHom f hf`. -/
@[simp, grind =] lemma mkTypeHom_hom_apply {A B : Alg O (Type v)} (f : A.carrier → B.carrier)
    (hf : ∀ {I : Type} [Finite I] (θ : O.Op I) (a : I → A.carrier),
      f (A.act θ a) = B.act θ (f ∘ a)) (u : PUnit → A.carrier) :
    (mkTypeHom f hf).hom u = f (u PUnit.unit) := rfl

/-- `Alg.mkTypeHom` applied to the identity function yields `𝟙 A`. -/
@[simp, grind =] lemma mkTypeHom_id (A : Alg O (Type v)) :
    mkTypeHom (_root_.id : A.carrier → A.carrier) (fun _ _ ↦ rfl) = 𝟙 A := rfl

/-- `Alg.mkTypeHom` sends function composition `g ∘ f` to morphism composition in `Alg O (Type v)`.
-/
@[simp, grind =] lemma mkTypeHom_comp {A B D : Alg O (Type v)}
    (f : A.carrier → B.carrier)
    (hf : ∀ {I : Type} [Finite I] (θ : O.Op I) (a : I → A.carrier),
      f (A.act θ a) = B.act θ (f ∘ a))
    (g : B.carrier → D.carrier)
    (hg : ∀ {I : Type} [Finite I] (θ : O.Op I) (b : I → B.carrier),
      g (B.act θ b) = D.act θ (g ∘ b)) :
    mkTypeHom (g ∘ f) (fun θ a ↦ (congrArg g (hf θ a)).trans (hg θ (f ∘ a))) =
      mkTypeHom f hf ≫ mkTypeHom g hg := by
  ext : 1; funext u; rfl

end TypeEndRepresentation
end Alg
/-- Canonical bijection between `O`-algebra structures on a fixed carrier `X : C` and operad
morphisms `O ⟶ ofMulticategoryEnd X`. -/
def algStructEquivHomEnd (O : Operad.{v}) {C : Type u} [SymmetricMulticategory.{v, u} C] (X : C) :
    { A : Alg O C // A.carrier = X } ≃ (O ⟶ ofMulticategoryEnd X) where
  toFun A := A.property ▸ A.val.toEndHom
  invFun α := ⟨Alg.ofEndHom X α, rfl⟩
  left_inv := fun ⟨A, hA⟩ ↦ by subst hA; rfl
  right_inv _ := rfl

/-- Evaluation of `(algStructEquivHomEnd O X).symm` on an operad morphism into the endomorphism
operad. -/
@[simp, grind =] lemma algStructEquivHomEnd_symm_apply (O : Operad.{v})
    {C : Type u} [SymmetricMulticategory.{v, u} C] (X : C) (α : O ⟶ ofMulticategoryEnd X) :
    (algStructEquivHomEnd O X).symm α = ⟨Alg.ofEndHom X α, rfl⟩ := rfl

/-- Evaluation of `algStructEquivHomEnd O A.carrier` on `⟨A, rfl⟩`. -/
@[simp, grind =] lemma algStructEquivHomEnd_apply_self (O : Operad.{v})
    {C : Type u} [SymmetricMulticategory.{v, u} C] (A : Alg O C) :
    algStructEquivHomEnd O A.carrier ⟨A, rfl⟩ = A.toEndHom := rfl

/-- Canonical bijection between `O`-algebra structures on a type `X : Type v` and operad morphisms
`O ⟶ typeEnd X`. -/
def typeAlgStructEquivHomTypeEnd (O : Operad.{v}) (X : Type v) :
    { A : Alg O (Type v) // A.carrier = X } ≃ (O ⟶ typeEnd X) :=
  (algStructEquivHomEnd O X).trans (ofMulticategoryEndTypeIso X).homToEquiv

/-- Evaluation of `(typeAlgStructEquivHomTypeEnd O X).symm` on a morphism `O ⟶ typeEnd X`. -/
@[simp, grind =] lemma typeAlgStructEquivHomTypeEnd_symm_apply (O : Operad.{v}) (X : Type v)
    (α : O ⟶ typeEnd X) :
    (typeAlgStructEquivHomTypeEnd O X).symm α = ⟨Alg.ofTypeEndHom X α, rfl⟩ := rfl

/-- Evaluation of `typeAlgStructEquivHomTypeEnd O A.carrier` on `⟨A, rfl⟩`. -/
@[simp, grind =] lemma typeAlgStructEquivHomTypeEnd_apply_self (O : Operad.{v})
    (A : Alg O (Type v)) :
    typeAlgStructEquivHomTypeEnd O A.carrier ⟨A, rfl⟩ = A.toTypeEndHom := rfl

/-- Convert an `O`-algebra `A : Alg O C` into the corresponding multifunctor
`Multifunctor (OperadSingleObj O) C`. -/
@[simps] def Alg.toMultifunctor {O : Operad.{v₁}} {C : Type u} [SymmetricMulticategory.{v₂, u} C]
    (A : Alg O C) : Multifunctor (OperadSingleObj O) C where
  obj _ := A.carrier
  map θ := A.act θ
  map_id _ := A.act_unit
  map_reindex e θ := A.act_reindex e θ
  map_comp θ φ := A.act_comp θ φ

/-- Extract an `O`-algebra in `C` from a multifunctor `F : Multifunctor (OperadSingleObj O) C`. -/
@[simps] def Alg.ofMultifunctor {O : Operad.{v₁}} {C : Type u} [SymmetricMulticategory.{v₂, u} C]
    (F : Multifunctor (OperadSingleObj O) C) : Alg O C where
  carrier := F.obj (OperadSingleObj.star O)
  act {I} [_] θ := F.map (X := fun _ : I ↦ OperadSingleObj.star O) (Y := OperadSingleObj.star O) θ
  act_unit := F.map_id (OperadSingleObj.star O)
  act_reindex {I _} [_] [_] e θ :=
    F.map_reindex (X := fun _ : I ↦ OperadSingleObj.star O) (Y := OperadSingleObj.star O) e θ
  act_comp {I} [_] {J} [_] θ φ :=
    F.map_comp (Y := fun _ : I ↦ OperadSingleObj.star O) (Z := OperadSingleObj.star O)
      (X := fun (i : I) (_ : J i) ↦ OperadSingleObj.star O) θ φ

/-- Roundtrip identity for `Alg.ofMultifunctor` and `Alg.toMultifunctor`. -/
theorem Alg.toMultifunctor_ofMultifunctor {O : Operad.{v₁}} {C : Type u}
    [SymmetricMulticategory.{v₂, u} C] (F : Multifunctor (OperadSingleObj O) C) :
    (Alg.ofMultifunctor F).toMultifunctor = F :=
  Multifunctor.ext (fun x ↦ congrArg F.obj (OperadSingleObj.eq_star x).symm) fun {I} _ {X Y} _ ↦ by
    obtain rfl : X = fun _ : I ↦ OperadSingleObj.star O :=
      funext fun i ↦ OperadSingleObj.eq_star (X i)
    obtain rfl : Y = OperadSingleObj.star O := OperadSingleObj.eq_star Y
    exact HEq.rfl

private lemma eqToHom_toMultifunctor_app {O : Operad.{v₁}} {C : Type u}
    [SymmetricMulticategory.{v₂, u} C] (F : Multifunctor (OperadSingleObj O) C) :
    (eqToHom (Alg.toMultifunctor_ofMultifunctor F)).app (OperadSingleObj.star O) =
      MultinatTrans.app (𝟙 F) (OperadSingleObj.star O) := by
  have hEq : ∀ {M₁ M₂ : Multifunctor (OperadSingleObj O) C} (hM : M₁ = M₂)
      (hZ : M₁.obj (OperadSingleObj.star O) = M₂.obj (OperadSingleObj.star O)),
      (eqToHom hM).app (OperadSingleObj.star O) =
        SymmetricMulticategory.congrProfile (funext fun _ ↦ hZ.symm)
          (SymmetricMulticategory.id (M₂.obj (OperadSingleObj.star O))) := by
    intro M₁ M₂ hM hZ; subst hM; rfl
  exact (hEq (Alg.toMultifunctor_ofMultifunctor F) rfl).trans
    (SymmetricMulticategory.congrProfile_apply_self _ _)

/-- Equivalence of categories `Alg O C ≌ Multifunctor (OperadSingleObj O) C` identifying
`O`-algebras and their morphisms in `C` with multifunctors and multinatural transformations out of
the single-object delooping `OperadSingleObj O`. -/
@[simps!] def algMultifunctorEquiv (O : Operad.{v₁}) (C : Type u)
    [SymmetricMulticategory.{v₂, u} C] :
    Alg O C ≌ Multifunctor (OperadSingleObj O) C where
  functor :=
    { obj := Alg.toMultifunctor
      map := fun f ↦ { app := fun _ ↦ f.hom, naturality := fun θ ↦ f.map_act θ }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := Alg.ofMultifunctor
      map := fun η ↦
        { hom := η.app (OperadSingleObj.star O)
          map_act := fun {I} [_] θ ↦
            η.naturality (X := fun _ : I ↦ OperadSingleObj.star O)
              (Y := OperadSingleObj.star O) θ }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := Iso.refl (𝟭 (Alg O C))
  counitIso := NatIso.ofComponents
    (fun F ↦ eqToIso (Alg.toMultifunctor_ofMultifunctor F))
    fun {F G} η ↦ by
      ext x
      obtain rfl : x = OperadSingleObj.star O := OperadSingleObj.eq_star x
      exact (congrArg (fun u ↦ SymmetricMulticategory.reindex _
        (SymmetricMulticategory.comp u (fun _ ↦ η.app (OperadSingleObj.star O))))
          (eqToHom_toMultifunctor_app G)).trans <|
        (congrArg (fun α : F ⟶ G ↦ α.app (OperadSingleObj.star O)) (Category.comp_id η)).trans <|
        (congrArg (fun α : F ⟶ G ↦ α.app (OperadSingleObj.star O)) (Category.id_comp η)).symm.trans
        (congrArg (fun u ↦ SymmetricMulticategory.reindex _
          (SymmetricMulticategory.comp (η.app (OperadSingleObj.star O)) (fun _ ↦ u)))
          (eqToHom_toMultifunctor_app F)).symm
  functor_unitIso_comp A := by
    refine (Category.id_comp _).trans (MultinatTrans.ext (funext fun x ↦ ?_))
    obtain rfl : x = OperadSingleObj.star O := OperadSingleObj.eq_star x
    exact eqToHom_toMultifunctor_app A.toMultifunctor
namespace Alg
section Functoriality

/-- The forgetful functor `Alg O C ⥤ UnderlyingCat C` sending `(X, α)` to `⟨X⟩` and each algebra
morphism to its underlying unary multimorphism. -/
@[simps] def forget (O : Operad.{v₁}) (C : Type u) [SymmetricMulticategory.{v₂, u} C] :
    Alg O C ⥤ UnderlyingCat C where
  obj A := ⟨A.carrier⟩
  map f := f.hom

/-- Object-map characterization of `Alg.forget O C`. -/
lemma forget_def (O : Operad.{v₁}) (C : Type u) [SymmetricMulticategory.{v₂, u} C] :
    (forget O C).obj = fun A ↦ ⟨A.carrier⟩ := rfl

/-- The forgetful functor `Alg O C ⥤ UnderlyingCat C` is faithful. -/
instance instFaithfulForget (O : Operad.{v₁}) (C : Type u) [SymmetricMulticategory.{v₂, u} C] :
    (forget O C).Faithful where
  map_injective h := Hom.ext h

/-- Helper lemma: postcomposing with `g` and precomposing with `f` cancels when `f ≫ g = 𝟙 Y`. -/
private lemma cancel_unary_postcomp {C : Type u} [SymmetricMulticategory.{v, u} C]
    {I : Type} [Finite I] {X : I → C} {Y Z : C}
    (θ : SymmetricMulticategory.Multihom X Y)
    (f : SymmetricMulticategory.Multihom (fun _ : PUnit ↦ Y) Z)
    (g : SymmetricMulticategory.Multihom (fun _ : PUnit ↦ Z) Y)
    (hfg : SymmetricMulticategory.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
      (SymmetricMulticategory.comp g (fun _ ↦ f)) = SymmetricMulticategory.id Y) :
    SymmetricMulticategory.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
      (SymmetricMulticategory.comp g (fun _ ↦
        SymmetricMulticategory.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
          (SymmetricMulticategory.comp f (fun _ ↦ θ)))) = θ :=
  (SymmetricMulticategory.unary_postcomp_assoc θ f g).symm.trans <|
    (congrArg (fun u ↦ SymmetricMulticategory.reindex _
      (SymmetricMulticategory.comp u (fun _ ↦ θ))) hfg).trans
      (SymmetricMulticategory.id_comp θ)

/-- Helper lemma: precomposing at every slot with `g` after `f` cancels when `g ≫ f = 𝟙 Y`. -/
private lemma cancel_unary_precomp {C : Type u} [SymmetricMulticategory.{v, u} C]
    {I : Type} [Finite I] {X Y W : C}
    (θ : SymmetricMulticategory.Multihom (fun _ : I ↦ Y) W)
    (f : SymmetricMulticategory.Multihom (fun _ : PUnit ↦ X) Y)
    (g : SymmetricMulticategory.Multihom (fun _ : PUnit ↦ Y) X)
    (hgf : SymmetricMulticategory.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
      (SymmetricMulticategory.comp f (fun _ ↦ g)) = SymmetricMulticategory.id Y) :
    SymmetricMulticategory.reindex (Equiv.sigmaPUnit I).symm
      (SymmetricMulticategory.comp
        (SymmetricMulticategory.reindex (Equiv.sigmaPUnit I).symm
          (SymmetricMulticategory.comp θ (fun _ ↦ f)))
        (fun _ ↦ g)) = θ :=
  (SymmetricMulticategory.unary_precomp_assoc (fun _ : I ↦ g) (fun _ : I ↦ f) θ).symm.trans <|
    (congrArg (fun u ↦ SymmetricMulticategory.reindex (Equiv.sigmaPUnit I).symm
      (SymmetricMulticategory.comp θ (fun _ ↦ u))) hgf).trans
      (SymmetricMulticategory.comp_id θ)

/-- Conservativity of `forget O C`: any `O`-algebra morphism whose underlying morphism in
`UnderlyingCat C` is an isomorphism is itself an isomorphism in `Alg O C`. -/
instance instReflectsIsomorphismsForget (O : Operad.{v₁}) (C : Type u)
    [SymmetricMulticategory.{v₂, u} C] :
    (forget O C).ReflectsIsomorphisms where
  reflects {A B} f hf := by
    let e : (forget O C).obj A ≅ (forget O C).obj B := asIso ((forget O C).map f)
    let g : SymmetricMulticategory.Multihom (fun _ : PUnit ↦ B.carrier) A.carrier := e.inv
    have hfg : SymmetricMulticategory.reindex
        (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
        (SymmetricMulticategory.comp g (fun _ ↦ f.hom)) = SymmetricMulticategory.id A.carrier :=
      e.hom_inv_id
    have hgf : SymmetricMulticategory.reindex
        (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
        (SymmetricMulticategory.comp f.hom (fun _ ↦ g)) = SymmetricMulticategory.id B.carrier :=
      e.inv_hom_id
    refine ⟨⟨{ hom := g, map_act := fun {I} _ θ ↦ ?_ }, Hom.ext hfg, Hom.ext hgf⟩⟩
    refine (congrArg
      (fun u ↦ SymmetricMulticategory.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
        (SymmetricMulticategory.comp g (fun _ ↦ u)))
      (cancel_unary_precomp (B.act θ) f.hom g hgf).symm).trans ?_
    refine (SymmetricMulticategory.unary_postcomp_precomp (fun _ ↦ g) _ g).trans ?_
    refine (congrArg
      (fun u ↦ SymmetricMulticategory.reindex (Equiv.sigmaPUnit I).symm
        (SymmetricMulticategory.comp
          (SymmetricMulticategory.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
            (SymmetricMulticategory.comp g (fun _ ↦ u)))
          (fun _ ↦ g)))
      (f.map_act θ).symm).trans ?_
    exact congrArg
      (fun u ↦ SymmetricMulticategory.reindex (Equiv.sigmaPUnit I).symm
        (SymmetricMulticategory.comp u (fun _ ↦ g)))
      (cancel_unary_postcomp (A.act θ) f.hom g hfg)

/-- Contravariant restriction functor `Alg O₂ C ⥤ Alg O₁ C` along an operad morphism
`φ : O₁ ⟶ O₂`. -/
@[simps] def restrict {O₁ O₂ : Operad.{v₁}} (φ : O₁ ⟶ O₂) (C : Type u)
    [SymmetricMulticategory.{v₂, u} C] : Alg O₂ C ⥤ Alg O₁ C where
  obj A :=
    { carrier := A.carrier
      act := fun θ ↦ A.act (φ.app θ)
      act_unit := by simp
      act_reindex := fun e θ ↦ by simp
      act_comp := fun θ ψ ↦ by simp }
  map f :=
    { hom := f.hom
      map_act := fun θ ↦ f.map_act (φ.app θ) }

/-- Carrier characterization of `Alg.restrict φ C`. -/
lemma restrict_def {O₁ O₂ : Operad.{v₁}} (φ : O₁ ⟶ O₂) (C : Type u)
    [SymmetricMulticategory.{v₂, u} C] (A : Alg O₂ C) :
    ((restrict φ C).obj A).carrier = A.carrier := rfl

/-- Restricting algebras along the identity operad morphism is the identity functor. -/
@[simp, grind =] theorem restrict_id (O : Operad.{v₁}) (C : Type u)
    [SymmetricMulticategory.{v₂, u} C] : restrict (𝟙 O) C = 𝟭 (Alg O C) := rfl

/-- Restricting algebras along a composite operad morphism `φ ≫ ψ` composes contravariantly. -/
@[simp, grind =] theorem restrict_comp {O₁ O₂ O₃ : Operad.{v₁}} (φ : O₁ ⟶ O₂) (ψ : O₂ ⟶ O₃)
    (C : Type u) [SymmetricMulticategory.{v₂, u} C] :
    restrict (φ ≫ ψ) C = restrict ψ C ⋙ restrict φ C := rfl

end Functoriality
section Pushforward

/-- Covariant pushforward functor `Alg O C ⥤ Alg O D` along a multifunctor `F : Multifunctor C D`.
-/
@[simps] def pushforward (O : Operad.{v}) {C : Type u₁} {D : Type u₂}
    [SymmetricMulticategory.{v₁, u₁} C] [SymmetricMulticategory.{v₂, u₂} D]
    (F : Multifunctor C D) : Alg O C ⥤ Alg O D where
  obj A :=
    { carrier := F.obj A.carrier
      act := fun θ ↦ F.map (A.act θ)
      act_unit := by simp
      act_reindex := fun e θ ↦ by simp
      act_comp := fun θ ψ ↦ by simp }
  map f :=
    { hom := F.map f.hom
      map_act := fun θ ↦ by
        rw [← F.map_comp, ← F.map_reindex, f.map_act θ, F.map_reindex, F.map_comp] }
  map_id A := Hom.ext (F.map_id A.carrier)
  map_comp f g := Hom.ext <|
    (F.map_reindex _ _).trans (congrArg (SymmetricMulticategory.reindex _) (F.map_comp g.hom _))

/-- Carrier characterization of `Alg.pushforward O F`. -/
lemma pushforward_def (O : Operad.{v}) {C : Type u₁} {D : Type u₂}
    [SymmetricMulticategory.{v₁, u₁} C] [SymmetricMulticategory.{v₂, u₂} D]
    (F : Multifunctor C D) (A : Alg O C) :
    ((pushforward O F).obj A).carrier = F.obj A.carrier := rfl

/-- Pushing forward algebras along the identity multifunctor is the identity functor. -/
@[simp, grind =] theorem pushforward_id (O : Operad.{v}) (C : Type u₁)
    [SymmetricMulticategory.{v₁, u₁} C] :
    pushforward O (Multifunctor.id C) = 𝟭 (Alg O C) := rfl

/-- Pushing forward algebras along a composite multifunctor `F.comp G` composes covariantly. -/
@[simp, grind =] theorem pushforward_comp (O : Operad.{v})
    {C : Type u₁} {D : Type u₂} {E : Type u₃}
    [SymmetricMulticategory.{v₁, u₁} C] [SymmetricMulticategory.{v₂, u₂} D]
    [SymmetricMulticategory.{v₃, u₃} E]
    (F : Multifunctor C D) (G : Multifunctor D E) :
    pushforward O (F.comp G) = pushforward O F ⋙ pushforward O G := rfl

end Pushforward
end Alg
private lemma eqToHom_idOperad_alg_hom {C : Type u} [SymmetricMulticategory.{v, u} C]
    (A : Alg idOperad.{v} C) :
    (eqToHom (congrArg (Alg.ofEndHom A.carrier)
      (hom_ext_idOperad (idOperadTo (ofMulticategoryEnd A.carrier)) A.toEndHom)).symm).hom =
      Alg.Hom.hom (𝟙 A) := by
  have hM : A = Alg.ofEndHom A.carrier (idOperadTo (ofMulticategoryEnd A.carrier)) :=
    (congrArg (Alg.ofEndHom A.carrier)
      (hom_ext_idOperad (idOperadTo (ofMulticategoryEnd A.carrier)) A.toEndHom)).symm
  have hEq : ∀ {M₁ M₂ : Alg idOperad.{v} C} (h : M₁ = M₂) (hC : M₁.carrier = M₂.carrier),
      (eqToHom h).hom =
        SymmetricMulticategory.congrProfile (funext fun _ ↦ hC.symm)
          (hC ▸ SymmetricMulticategory.id M₂.carrier) := by
    intro M₁ M₂ h hC; subst h; rfl
  exact (hEq hM rfl).trans (SymmetricMulticategory.congrProfile_apply_self _ _)

/-- Equivalence of categories `Alg idOperad.{v} C ≌ UnderlyingCat C`: every object in `C` carries a
unique `idOperad`-algebra structure, and every unary multimorphism is an `idOperad`-algebra
morphism. -/
@[simps! functor inverse_obj_carrier inverse_obj_act inverse_map_hom]
def idOperadAlgEquiv (C : Type u) [SymmetricMulticategory.{v, u} C] :
    Alg idOperad.{v} C ≌ UnderlyingCat C where
  functor := Alg.forget idOperad.{v} C
  inverse :=
    { obj := fun X ↦ Alg.ofEndHom X.as (idOperadTo (ofMulticategoryEnd X.as))
      map := fun {X Y} f ↦
        { hom := f
          map_act := fun {I} _ b ↦ by
            let f' : SymmetricMulticategory.Multihom (fun _ : PUnit ↦ X.as) Y.as := f
            have hL :
                SymmetricMulticategory.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
                  (SymmetricMulticategory.comp f'
                    (fun _ ↦ SymmetricMulticategory.reindex b.down
                      (SymmetricMulticategory.id X.as))) =
                SymmetricMulticategory.reindex b.down f' :=
              ((congrArg (SymmetricMulticategory.reindex _)
                (SymmetricMulticategory.comp_reindex (fun _ : PUnit ↦ b.down) f'
                  (fun _ ↦ SymmetricMulticategory.id X.as))).trans
                (SymmetricMulticategory.reindex_trans _ _ _).symm).trans <|
              (SymmetricMulticategory.reindex_eq_of_eq
                (e₂ := b.down.trans (Equiv.sigmaPUnit PUnit).symm)
                (Equiv.ext fun _ ↦ rfl) rfl rfl
                (SymmetricMulticategory.comp f' (fun _ ↦ SymmetricMulticategory.id X.as))).trans <|
              (SymmetricMulticategory.reindex_trans b.down (Equiv.sigmaPUnit PUnit).symm _).trans
                (congrArg (SymmetricMulticategory.reindex b.down)
                  (SymmetricMulticategory.comp_id f'))
            have hR :
                SymmetricMulticategory.reindex (Equiv.sigmaPUnit I).symm
                  (SymmetricMulticategory.comp
                    (SymmetricMulticategory.reindex b.down (SymmetricMulticategory.id Y.as))
                    (fun _ ↦ f')) =
                SymmetricMulticategory.reindex b.down f' :=
              ((congrArg (SymmetricMulticategory.reindex _)
                (SymmetricMulticategory.reindex_comp b.down
                  (SymmetricMulticategory.id Y.as) (fun _ ↦ f'))).trans
                (SymmetricMulticategory.reindex_trans _ _ _).symm).trans <|
              (SymmetricMulticategory.reindex_eq_of_eq
                (e₂ := b.down.trans (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm)
                (Equiv.ext fun _ ↦ rfl) rfl rfl
                (SymmetricMulticategory.comp (SymmetricMulticategory.id Y.as)
                  (fun _ ↦ f'))).trans <|
              (SymmetricMulticategory.reindex_trans b.down _ _).trans
                (congrArg (SymmetricMulticategory.reindex b.down)
                  (SymmetricMulticategory.id_comp f'))
            exact hL.trans hR.symm } }
  unitIso := NatIso.ofComponents
    (fun A ↦ eqToIso ((congrArg (Alg.ofEndHom A.carrier)
      (hom_ext_idOperad (idOperadTo (ofMulticategoryEnd A.carrier)) A.toEndHom)).symm))
    fun {A B} f ↦ by
      ext : 1
      exact (congrArg (fun u ↦ SymmetricMulticategory.reindex _
        (SymmetricMulticategory.comp u (fun _ ↦ f.hom))) (eqToHom_idOperad_alg_hom B)).trans <|
        (congrArg Alg.Hom.hom (Category.comp_id f)).trans <|
        (congrArg Alg.Hom.hom (Category.id_comp f)).symm.trans
        (congrArg (fun u ↦ SymmetricMulticategory.reindex _
          (SymmetricMulticategory.comp f.hom (fun _ ↦ u))) (eqToHom_idOperad_alg_hom A)).symm
  counitIso := Iso.refl (𝟭 (UnderlyingCat C))
  functor_unitIso_comp A := by
    exact (Category.comp_id _).trans (eqToHom_idOperad_alg_hom A)

/-- The forward functor of `idOperadAlgEquiv C` is `Alg.forget idOperad C`. -/
lemma idOperadAlgEquiv_def (C : Type u) [SymmetricMulticategory.{v, u} C] :
    (idOperadAlgEquiv C).functor = Alg.forget idOperad.{v} C := rfl

end Algebras
end Operad
end CategoryTheory
