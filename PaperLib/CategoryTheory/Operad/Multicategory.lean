module

public import Mathlib.Algebra.Category.ModuleCat.Semi
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Coordinate-Free Symmetric Multicategories, Multifunctors, and Representable Examples

Coordinate-free symmetric multicategories over `{I : Type} [Finite I]`, multifunctors and
multinatural transformations, underlying categories and unary-concentrated left adjoints,
Cartesian symmetric multicategories, and multilinear multicategories of semimodules.

## Main declarations

- `CategoryTheory.SymmetricMulticategory`, `CategoryTheory.SymmetricMulticategory.reindexEquiv`,
  `CategoryTheory.SymmetricMulticategory.instMulActionPermMultihom`: symmetric multicategories,
  reindexing equivalences, and right `(Equiv.Perm I)ᵐᵒᵖ`-actions on constant profiles.
- `CategoryTheory.Multifunctor`, `CategoryTheory.MultinatTrans`, `CategoryTheory.UnderlyingCat`,
  `CategoryTheory.Multifunctor.toFunctor`, `CategoryTheory.underlying2Functor`: multifunctors,
  multinatural transformations, underlying categories, and 2-categorical restriction.
- `CategoryTheory.UnaryMulticat`, `CategoryTheory.UnaryMultihom`,
  `CategoryTheory.underlyingUnaryEquiv`, `CategoryTheory.unaryMultifunctorEquiv`,
  `CategoryTheory.card_fin_two_fun`, `CategoryTheory.sixteen_le_card_fin_two_fun`,
  `CategoryTheory.natCard_fin_two_fun`, `CategoryTheory.sixteen_le_natCard_fin_two_fun`: unary
  embedding, equivalences, and binary operation cardinal formulas and lower bounds.
- `CategoryTheory.CartesianMulticat`, `CategoryTheory.underlyingCartesianEquiv`,
  `CategoryTheory.Multifunctor.ofPreservesFiniteProducts`, `CategoryTheory.forgetMultilinear`,
  `CategoryTheory.underlyingSemimoduleEquiv`, `CategoryTheory.intMulMultihom`: Cartesian and
  `R`-multilinear symmetric multicategories and integer witnesses.

## References

* Dylan Rupel, David I. Spivak, *The operad of temporal wiring diagrams: formalizing a graphical
  language for discrete-time processes*, arXiv:1307.6894 (2013) (source licensed under CC BY
  3.0).
-/

@[expose] public section

namespace CategoryTheory

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

/-- A coordinate-free symmetric multicategory (colored symmetric operad) on `C : Type u`, with
finite-set-indexed multimorphisms `Multihom X Y : Type v`, unary identities on `PUnit`,
contravariant bijection reindexing, and simultaneous substitution over finite families. -/
class SymmetricMulticategory (C : Type u) : Type (max u (v + 1)) where
  /-- Multimorphisms from a finite-set-indexed input profile `X : I → C` to a target `Y : C`. -/
  Multihom : {I : Type} → [Finite I] → (I → C) → C → Type v
  /-- The unary identity multimorphism on the singleton profile `fun _ : PUnit ↦ X`. -/
  id : (X : C) → Multihom (fun _ : PUnit ↦ X) X
  /-- Contravariant reindexing of input slots along a bijection `e : I' ≃ I`. -/
  reindex : {I I' : Type} → [Finite I] → [Finite I'] → {X : I → C} → {Y : C} →
    (e : I' ≃ I) → Multihom X Y → Multihom (fun i' ↦ X (e i')) Y
  /-- Simultaneous operadic composition of an outer multimorphism with inner multimorphisms. -/
  comp : {I : Type} → [Finite I] → {J : I → Type} → [∀ i, Finite (J i)] →
    {Y : I → C} → {Z : C} → {X : (i : I) → J i → C} →
    Multihom Y Z → ((i : I) → Multihom (X i) (Y i)) → Multihom (fun p : Σ i, J i ↦ X p.1 p.2) Z
  /-- Reindexing along the identity bijection is the identity. -/
  reindex_refl : ∀ {I : Type} [Finite I] {X : I → C} {Y : C} (θ : Multihom X Y),
    reindex (Equiv.refl I) θ = θ
  /-- Reindexing along a composite bijection composes contravariantly. -/
  reindex_trans : ∀ {I₁ I₂ I₃ : Type} [Finite I₁] [Finite I₂] [Finite I₃] {X : I₃ → C} {Y : C}
    (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) (θ : Multihom X Y),
    reindex (e₁.trans e₂) θ = reindex e₁ (reindex e₂ θ)
  /-- Associativity of simultaneous composition up to `Equiv.sigmaAssoc`. -/
  comp_assoc : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {K : (i : I) → J i → Type} [∀ i j, Finite (K i j)] {W : C} {Z : I → C} {Y : (i : I) → J i → C}
    {X : (i : I) → (j : J i) → K i j → C} (θ : Multihom Z W) (φ : (i : I) → Multihom (Y i) (Z i))
    (ψ : (i : I) → (j : J i) → Multihom (X i j) (Y i j)),
    comp (comp θ φ) (fun p ↦ ψ p.1 p.2) =
      reindex (Equiv.sigmaAssoc K) (comp θ fun i ↦ comp (φ i) (ψ i))
  /-- Left unitality of simultaneous composition with `id`. -/
  id_comp : ∀ {J : Type} [Finite J] {X : J → C} {Y : C} (φ : Multihom X Y),
    reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ J)).symm (comp (id Y) (fun _ ↦ φ)) = φ
  /-- Right unitality of simultaneous composition with `id`. -/
  comp_id : ∀ {I : Type} [Finite I] {X : I → C} {Y : C} (θ : Multihom X Y),
    reindex (Equiv.sigmaPUnit I).symm (comp θ (fun i ↦ id (X i))) = θ
  /-- Outer equivariance of simultaneous composition along `σ : I' ≃ I`. -/
  reindex_comp : ∀ {I I' : Type} [Finite I] [Finite I'] {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → C} {Z : C} {X : (i : I) → J i → C} (σ : I' ≃ I) (θ : Multihom Y Z)
    (φ : (i : I) → Multihom (X i) (Y i)),
    comp (reindex σ θ) (fun i' ↦ φ (σ i')) = reindex (Equiv.sigmaCongrLeft σ) (comp θ φ)
  /-- Inner equivariance of simultaneous composition along `τ : (i : I) → J' i ≃ J i`. -/
  comp_reindex : ∀ {I : Type} [Finite I] {J J' : I → Type} [∀ i, Finite (J i)] [∀ i, Finite (J' i)]
    {Y : I → C} {Z : C} {X : (i : I) → J i → C} (τ : (i : I) → J' i ≃ J i) (θ : Multihom Y Z)
    (φ : (i : I) → Multihom (X i) (Y i)),
    comp θ (fun i ↦ reindex (τ i) (φ i)) = reindex (Equiv.sigmaCongrRight τ) (comp θ φ)

attribute [simp, grind =] SymmetricMulticategory.reindex_refl SymmetricMulticategory.comp_id
attribute [simp] SymmetricMulticategory.id_comp
namespace SymmetricMulticategory
variable {C : Type u} [SymmetricMulticategory.{v, u} C] {I I' : Type} [Finite I] [Finite I']

/-- Transport multimorphisms along an equality of input profiles `X₁ = X₂`. -/
def congrProfile {X₁ X₂ : I → C} {Y : C} (h : X₁ = X₂) : Multihom X₁ Y ≃ Multihom X₂ Y :=
  h ▸ .refl _

/-- Unfolding definition of `congrProfile`. -/
lemma congrProfile_def {X₁ X₂ : I → C} {Y : C} (h : X₁ = X₂) :
    congrProfile (Y := Y) h = (h ▸ Equiv.refl (Multihom X₁ Y)) := rfl

/-- Transporting a multimorphism along `rfl` is the identity. -/
@[simp, grind =] lemma congrProfile_rfl {X : I → C} {Y : C} (θ : Multihom X Y) :
    congrProfile (rfl : X = X) θ = θ := rfl

/-- Transporting a multimorphism along any self-equality of profiles is the identity. -/
lemma congrProfile_apply_self {X : I → C} {Y : C} (h : X = X) (θ : Multihom X Y) :
    congrProfile h θ = θ := by obtain rfl : h = rfl := Subsingleton.elim _ _; rfl

/-- Contravariant reindexing commutes with profile transport `congrProfile`. -/
lemma reindex_congrProfile {X₁ X₂ : I → C} {Y : C} (e : I' ≃ I) (h : X₁ = X₂) (θ : Multihom X₁ Y) :
    reindex e (congrProfile h θ) =
      congrProfile (funext fun i' ↦ congrArg (fun F : I → C ↦ F (e i')) h) (reindex e θ) := by
  subst h; rfl

/-- Equality of reindexed multimorphisms along equal bijections into a common profile `X'`. -/
lemma reindex_eq_of_eq {X : I → C} {Y : C} {e₁ e₂ : I' ≃ I} (he : e₁ = e₂) {X' : I' → C}
    (h₁ : (fun i' ↦ X (e₁ i')) = X') (h₂ : (fun i' ↦ X (e₂ i')) = X') (θ : Multihom X Y) :
    congrProfile h₁ (reindex e₁ θ) = congrProfile h₂ (reindex e₂ θ) := by
  subst he; obtain rfl : h₁ = h₂ := Subsingleton.elim _ _; rfl

private lemma congrProfile_reindex_eq_self {X : I → C} {Y : C} {e : I ≃ I} (he : e = Equiv.refl I)
    (h : (fun i ↦ X (e i)) = X) (θ : Multihom X Y) : congrProfile h (reindex e θ) = θ := by
  subst he; exact reindex_refl θ

/-- Contravariant reindexing along `e : I' ≃ I` as an equivalence of multimorphism types. -/
def reindexEquiv {X : I → C} {Y : C} (e : I' ≃ I) :
    Multihom X Y ≃ Multihom (fun i' ↦ X (e i')) Y where
  toFun := reindex e
  invFun θ' := congrProfile (funext fun i ↦ congrArg X (e.apply_symm_apply i)) (reindex e.symm θ')
  left_inv θ := by
    dsimp only; rw [← reindex_trans]; exact congrProfile_reindex_eq_self e.symm_trans_self _ θ
  right_inv θ' := by
    dsimp only; rw [reindex_congrProfile, ← reindex_trans]
    exact congrProfile_reindex_eq_self e.self_trans_symm _ θ'

/-- Unfolding of the forward map of `reindexEquiv e` as `reindex e`. -/
lemma reindexEquiv_def {X : I → C} {Y : C} (e : I' ≃ I) :
    (reindexEquiv e : Multihom X Y ≃ Multihom (fun i' ↦ X (e i')) Y).toFun = reindex e := rfl

/-- Applying `reindexEquiv e` evaluates to `reindex e`. -/
@[simp, grind =] lemma reindexEquiv_apply {X : I → C} {Y : C} (e : I' ≃ I) (θ : Multihom X Y) :
    reindexEquiv e θ = reindex e θ := rfl

/-- Applying `(reindexEquiv e).symm` reindexes along `e.symm` and transports the input profile. -/
@[simp, grind =] lemma reindexEquiv_symm_apply {X : I → C} {Y : C} (e : I' ≃ I)
    (θ' : Multihom (fun i' ↦ X (e i')) Y) : (reindexEquiv e).symm θ' =
      congrProfile (funext fun i ↦ congrArg X (e.apply_symm_apply i)) (reindex e.symm θ') := rfl

/-- Reindexing along any bijection of finite input sets is bijective. -/
theorem reindex_bijective {X : I → C} {Y : C} (e : I' ≃ I) :
    Function.Bijective (reindex (X := X) (Y := Y) e) := (reindexEquiv e).bijective

/-- Reindexing along any bijection of finite input sets is injective. -/
theorem reindex_injective {X : I → C} {Y : C} (e : I' ≃ I) :
    Function.Injective (reindex (X := X) (Y := Y) e) := (reindexEquiv e).injective

/-- On a constant input profile, reindexing along `e` followed by `e.symm` is the identity. -/
@[simp, grind =] theorem reindex_symm_reindex_const {X Y : C} (e : I' ≃ I)
    (θ : Multihom (fun _ : I ↦ X) Y) : reindex e.symm (reindex e θ) = θ :=
  (reindex_trans e.symm e θ).symm.trans <|
    (reindex_eq_of_eq e.symm_trans_self rfl rfl θ).trans (reindex_refl θ)

/-- On a constant input profile, reindexing along `e.symm` followed by `e` is the identity. -/
@[simp, grind =] theorem reindex_reindex_symm_const {X Y : C} (e : I' ≃ I)
    (θ : Multihom (fun _ : I' ↦ X) Y) : reindex e (reindex e.symm θ) = θ :=
  reindex_symm_reindex_const e.symm θ

/-- Right scalar multiplication of `(Equiv.Perm I)ᵐᵒᵖ` on constant-profile multimorphisms. -/
instance instSMulPermMultihom {X Y : C} : SMul (Equiv.Perm I)ᵐᵒᵖ (Multihom (fun _ : I ↦ X) Y) :=
  ⟨fun s θ ↦ reindex s.unop θ⟩

/-- Definition of the `(Equiv.Perm I)ᵐᵒᵖ`-action on constant-profile multimorphisms. -/
lemma smul_def {X Y : C} (s : (Equiv.Perm I)ᵐᵒᵖ) (θ : Multihom (fun _ : I ↦ X) Y) :
    s • θ = reindex s.unop θ := rfl

/-- Action of `MulOpposite.op σ` on a constant-profile multimorphism is reindexing along `σ`. -/
@[simp, grind =] lemma op_smul_eq_reindex {X Y : C} (σ : Equiv.Perm I)
    (θ : Multihom (fun _ : I ↦ X) Y) : MulOpposite.op σ • θ = reindex σ θ := rfl

/-- Right symmetric group action `MulAction (Equiv.Perm I)ᵐᵒᵖ (Multihom (fun _ : I ↦ X) Y)`. -/
instance instMulActionPermMultihom {X Y : C} :
    MulAction (Equiv.Perm I)ᵐᵒᵖ (Multihom (fun _ : I ↦ X) Y) where
  one_smul := reindex_refl; mul_smul s₁ s₂ := reindex_trans s₁.unop s₂.unop

/-- Associativity of postcomposing an `I`-ary multimorphism with two unary multimorphisms. -/
theorem unary_postcomp_assoc {X : I → C} {Y Z W : C} (θ : Multihom X Y)
    (g : Multihom (fun _ : PUnit ↦ Y) Z) (h : Multihom (fun _ : PUnit ↦ Z) W) :
    reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
      (comp (reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm (comp h (fun _ ↦ g)))
        (fun _ ↦ θ)) =
    reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm (comp h (fun _ ↦
      reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm (comp g (fun _ ↦ θ)))) := by
  let uI := (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
  let u₁ := (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
  have heq : uI.trans (u₁.sigmaCongrLeft.trans (Equiv.sigmaAssoc fun _ _ : PUnit ↦ I)) =
      uI.trans (Equiv.sigmaCongrRight fun _ : PUnit ↦ uI) := Equiv.ext fun _ ↦ rfl
  refine ((congrArg (reindex uI) <| (reindex_comp u₁ (comp h (fun _ ↦ g)) (fun _ ↦ θ)).trans <|
    (congrArg (reindex _) (comp_assoc h (fun _ ↦ g) (fun _ _ ↦ θ))).trans
      (reindex_trans _ (Equiv.sigmaAssoc fun _ _ : PUnit ↦ I) _).symm).trans
    (reindex_trans _ _ _).symm).trans ((reindex_eq_of_eq heq rfl rfl
      (comp h fun _ ↦ comp g fun _ ↦ θ)).trans
      ((congrArg (reindex uI) (comp_reindex (fun _ : PUnit ↦ uI) h
        (fun _ ↦ comp g (fun _ ↦ θ)))).trans (reindex_trans _ _ _).symm).symm)

/-- Associativity of precomposing an `I`-ary multimorphism with two unary families. -/
theorem unary_precomp_assoc {X Y Z : I → C} {W : C}
    (f : (i : I) → Multihom (fun _ : PUnit ↦ X i) (Y i))
    (g : (i : I) → Multihom (fun _ : PUnit ↦ Y i) (Z i)) (θ : Multihom Z W) :
    reindex (Equiv.sigmaPUnit I).symm (comp θ (fun i ↦
      reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm (comp (g i) (fun _ ↦ f i)))) =
    reindex (Equiv.sigmaPUnit I).symm (comp (reindex (Equiv.sigmaPUnit I).symm (comp θ g)) f) := by
  let rI := (Equiv.sigmaPUnit I).symm
  let u₁ := (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
  have heq : rI.trans (Equiv.sigmaCongrRight fun _ : I ↦ u₁) =
      rI.trans (rI.sigmaCongrLeft.trans (Equiv.sigmaAssoc fun (_ : I) (_ : PUnit) ↦ PUnit)) :=
    Equiv.ext fun _ ↦ rfl
  refine ((congrArg (reindex rI) (comp_reindex (fun _ : I ↦ u₁) θ
    (fun i ↦ comp (g i) (fun _ ↦ f i)))).trans (reindex_trans _ _ _).symm).trans
    ((reindex_eq_of_eq heq rfl rfl (comp θ fun i ↦ comp (g i) fun _ ↦ f i)).trans ?_)
  exact ((congrArg (reindex rI) <| (reindex_comp rI (comp θ g)
    (fun p : Σ _ : I, PUnit ↦ f p.1)).trans <| (congrArg (reindex _)
      (comp_assoc θ g (fun i _ ↦ f i))).trans
        (reindex_trans _ (Equiv.sigmaAssoc fun (_ : I) (_ : PUnit) ↦ PUnit) _).symm).trans
    (reindex_trans _ _ _).symm).symm

/-- Interchange of unary postcomposition and unary precomposition around an `I`-ary arrow. -/
theorem unary_postcomp_precomp {X Y : I → C} {Z W : C}
    (f : (i : I) → Multihom (fun _ : PUnit ↦ X i) (Y i))
    (θ : Multihom Y Z) (h : Multihom (fun _ : PUnit ↦ Z) W) :
    reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
      (comp h (fun _ ↦ reindex (Equiv.sigmaPUnit I).symm (comp θ f))) =
    reindex (Equiv.sigmaPUnit I).symm
      (comp (reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
        (comp h (fun _ ↦ θ))) f) := by
  let uI := (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm; let rI := (Equiv.sigmaPUnit I).symm
  have heq : uI.trans (Equiv.sigmaCongrRight fun _ : PUnit ↦ rI) =
      rI.trans (uI.sigmaCongrLeft.trans (Equiv.sigmaAssoc fun (_ : PUnit) (_ : I) ↦ PUnit)) :=
    Equiv.ext fun _ ↦ rfl
  refine ((congrArg (reindex uI) (comp_reindex (fun _ : PUnit ↦ rI) h (fun _ ↦ comp θ f))).trans
    (reindex_trans _ _ _).symm).trans
    ((reindex_eq_of_eq heq rfl rfl (comp h fun _ ↦ comp θ f)).trans ?_)
  exact ((congrArg (reindex rI) <| (reindex_comp uI (comp h (fun _ ↦ θ))
    (fun p : Σ _ : PUnit, I ↦ f p.2)).trans <| (congrArg (reindex _)
      (comp_assoc h (fun _ ↦ θ) (fun _ i ↦ f i))).trans
        (reindex_trans _ (Equiv.sigmaAssoc fun (_ : PUnit) (_ : I) ↦ PUnit) _).symm).trans
    (reindex_trans _ _ _).symm).symm
end SymmetricMulticategory
open SymmetricMulticategory (Multihom reindex congrProfile congrProfile_rfl
  congrProfile_apply_self reindex_eq_of_eq reindex_refl reindex_trans reindex_comp comp_reindex
  unary_postcomp_assoc unary_precomp_assoc unary_postcomp_precomp)

/-- A multifunctor between coordinate-free symmetric multicategories `C` and `D`, preserving unary
identities, contravariant bijection reindexing, and simultaneous composition. -/
structure Multifunctor (C : Type u₁) [SymmetricMulticategory.{v₁, u₁} C]
    (D : Type u₂) [SymmetricMulticategory.{v₂, u₂} D] where
  /-- Action of the multifunctor on objects. -/
  obj : C → D
  /-- Action of the multifunctor on multimorphisms. -/
  map : {I : Type} → [Finite I] → {X : I → C} → {Y : C} → Multihom X Y →
    Multihom (fun i ↦ obj (X i)) (obj Y)
  /-- Preservation of unary identity multimorphisms. -/
  map_id : ∀ (X : C), map (SymmetricMulticategory.id X) = SymmetricMulticategory.id (obj X)
  /-- Preservation of contravariant reindexing along bijections. -/
  map_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] {X : I → C} {Y : C} (e : I' ≃ I)
    (θ : Multihom X Y), map (reindex e θ) = reindex e (map θ)
  /-- Preservation of simultaneous composition. -/
  map_comp : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → C} {Z : C} {X : (i : I) → J i → C} (θ : Multihom Y Z)
    (φ : (i : I) → Multihom (X i) (Y i)),
    map (SymmetricMulticategory.comp θ φ) = SymmetricMulticategory.comp (map θ) (fun i ↦ map (φ i))

attribute [simp, grind =] Multifunctor.map_id Multifunctor.map_reindex Multifunctor.map_comp
namespace Multifunctor
/-- The identity multifunctor on a symmetric multicategory `C`. -/
@[simps] def id (C : Type u₁) [SymmetricMulticategory.{v₁, u₁} C] : Multifunctor C C :=
  { obj := fun X ↦ X, map := fun θ ↦ θ,
    map_id := fun _ ↦ rfl, map_reindex := fun _ _ ↦ rfl, map_comp := fun _ _ ↦ rfl }

/-- Object-map characterization of the identity multifunctor `Multifunctor.id C`. -/
lemma id_def (C : Type u₁) [SymmetricMulticategory.{v₁, u₁} C] :
    (Multifunctor.id C).obj = _root_.id := rfl
section Basic
variable {C : Type u₁} [SymmetricMulticategory.{v₁, u₁} C]
  {D : Type u₂} [SymmetricMulticategory.{v₂, u₂} D]
  {E : Type u₃} [SymmetricMulticategory.{v₃, u₃} E]
  {K : Type u₄} [SymmetricMulticategory.{v₄, u₄} K]
/-- Extensionality for multifunctors with equal object maps and heterogeneously equal `map`s. -/
theorem ext {F G : Multifunctor C D} (h_obj : ∀ X, F.obj X = G.obj X)
    (h_map : ∀ {I : Type} [Finite I] {X : I → C} {Y : C} (θ : Multihom X Y),
      F.map θ ≍ G.map θ) : F = G := by
  rcases F with ⟨objF, mapF, _, _, _⟩; rcases G with ⟨objG, mapG, _, _, _⟩
  obtain rfl : objF = objG := funext h_obj
  simp only [mk.injEq, true_and]; apply heq_of_eq; funext I _ X Y θ; exact eq_of_heq (h_map θ)

/-- Composition of multifunctors `F : Multifunctor C D` and `G : Multifunctor D E`. -/
@[simps] def comp (F : Multifunctor C D) (G : Multifunctor D E) : Multifunctor C E :=
  { obj := fun X ↦ G.obj (F.obj X), map := fun θ ↦ G.map (F.map θ),
    map_id := by simp, map_reindex := by simp, map_comp := by simp }

/-- Object-map characterization of composite multifunctors `F.comp G`. -/
lemma comp_def (F : Multifunctor C D) (G : Multifunctor D E) : (F.comp G).obj = G.obj ∘ F.obj := rfl

/-- Left unitality of multifunctor composition. -/
@[simp, grind =] theorem id_comp (F : Multifunctor C D) : (Multifunctor.id C).comp F = F := rfl

/-- Right unitality of multifunctor composition. -/
@[simp, grind =] theorem comp_id (F : Multifunctor C D) : F.comp (Multifunctor.id D) = F := rfl

/-- Strict associativity of multifunctor composition. -/
theorem comp_assoc (F : Multifunctor C D) (G : Multifunctor D E) (H : Multifunctor E K) :
    (F.comp G).comp H = F.comp (G.comp H) := rfl
end Basic
end Multifunctor
/-- A multinatural transformation between multifunctors `F, G : Multifunctor C D`, assigning unary
multimorphisms `app X : Multihom (fun _ : PUnit ↦ F.obj X) (G.obj X)` natural in all `θ`. -/
@[ext] structure MultinatTrans {C : Type u₁} [SymmetricMulticategory.{v₁, u₁} C]
    {D : Type u₂} [SymmetricMulticategory.{v₂, u₂} D]
    (F G : Multifunctor C D) : Type (max u₁ v₂) where
  /-- Component unary multimorphisms indexed by objects `X : C`. -/
  app : (X : C) → Multihom (fun _ : PUnit ↦ F.obj X) (G.obj X)
  /-- Multinaturality square for every finite-set-indexed multimorphism `θ` in `C`. -/
  naturality : ∀ {I : Type} [Finite I] {X : I → C} {Y : C} (θ : Multihom X Y),
    reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
      (SymmetricMulticategory.comp (app Y) (fun _ ↦ F.map θ)) =
    reindex (Equiv.sigmaPUnit I).symm (SymmetricMulticategory.comp (G.map θ) (fun i ↦ app (X i)))
namespace Multifunctor
section Category
variable {C : Type u₁} [SymmetricMulticategory.{v₁, u₁} C]
  {D : Type u₂} [SymmetricMulticategory.{v₂, u₂} D]
/-- Category structure on `Multifunctor C D` with morphisms `MultinatTrans F G`. -/
instance instCategory : Category.{max u₁ v₂} (Multifunctor C D) where
  Hom := MultinatTrans
  id F := { app := fun X ↦ SymmetricMulticategory.id (F.obj X), naturality := fun _ ↦ by simp }
  comp {F G H} η ζ :=
    { app := fun X ↦ reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
        (SymmetricMulticategory.comp (ζ.app X) (fun _ ↦ η.app X))
      naturality := fun {I} _ {X Y} θ ↦
        (unary_postcomp_assoc (F.map θ) (η.app Y) (ζ.app Y)).trans <|
          (congrArg (fun u ↦ reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm
            (SymmetricMulticategory.comp (ζ.app Y) (fun _ ↦ u))) (η.naturality θ)).trans <|
          (unary_postcomp_precomp (fun i ↦ η.app (X i)) (G.map θ) (ζ.app Y)).trans <|
          (congrArg (fun u ↦ reindex (Equiv.sigmaPUnit I).symm
            (SymmetricMulticategory.comp u (fun i ↦ η.app (X i)))) (ζ.naturality θ)).trans
            (unary_precomp_assoc (fun i ↦ η.app (X i)) (fun i ↦ ζ.app (X i)) (H.map θ)).symm }
  id_comp η := by
    ext X
    exact (reindex_eq_of_eq
      (Equiv.ext fun ⟨⟩ ↦ rfl :
        (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm = (Equiv.sigmaPUnit PUnit).symm)
      rfl rfl (SymmetricMulticategory.comp (η.app X)
        (fun _ ↦ SymmetricMulticategory.id _))).trans (SymmetricMulticategory.comp_id (η.app X))
  comp_id η := by ext X; exact SymmetricMulticategory.id_comp (η.app X)
  assoc η₁ η₂ η₃ := by ext X; exact (unary_postcomp_assoc (η₁.app X) (η₂.app X) (η₃.app X)).symm

/-- Extensionality for morphisms in `Multifunctor C D` by componentwise equality. -/
@[ext] lemma hom_ext {F G : Multifunctor C D} {η ζ : F ⟶ G} (h : ∀ X, η.app X = ζ.app X) : η = ζ :=
  MultinatTrans.ext (funext h)

/-- Component of the identity multinatural transformation at `X`. -/
@[simp, grind =] lemma id_app (F : Multifunctor C D) (X : C) :
    MultinatTrans.app (𝟙 F) X = SymmetricMulticategory.id (F.obj X) := rfl

/-- Component of a vertical composite of multinatural transformations at `X`. -/
@[simp, grind =] lemma comp_app {F G H : Multifunctor C D} (η : F ⟶ G) (ζ : G ⟶ H) (X : C) :
    (η ≫ ζ).app X = reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
      (SymmetricMulticategory.comp (ζ.app X) (fun _ ↦ η.app X)) := rfl
end Category
end Multifunctor
/-- Object wrapper for the underlying ordinary category of unary multimorphisms in `C`. -/
@[ext] structure UnderlyingCat (C : Type u) : Type u where
  /-- The underlying object in `C`. -/
  as : C
namespace UnderlyingCat
variable {C : Type u} [SymmetricMulticategory.{v, u} C]
/-- Category structure on `UnderlyingCat C` formed by unary multimorphisms on `PUnit`. -/
instance instCategory : Category.{v, u} (UnderlyingCat C) where
  Hom X Y := Multihom (fun _ : PUnit ↦ X.as) Y.as
  id X := SymmetricMulticategory.id X.as
  comp f g := reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
    (SymmetricMulticategory.comp g (fun _ ↦ f))
  id_comp {X _} f :=
    (reindex_eq_of_eq
      (Equiv.ext fun ⟨⟩ ↦ rfl :
        (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm = (Equiv.sigmaPUnit PUnit).symm)
      rfl rfl (SymmetricMulticategory.comp f (fun _ ↦ SymmetricMulticategory.id X.as))).trans
      (SymmetricMulticategory.comp_id f)
  comp_id f := SymmetricMulticategory.id_comp f
  assoc f g h := (unary_postcomp_assoc f g h).symm

/-- Definition of morphisms in `UnderlyingCat C` as unary multimorphisms. -/
lemma hom_def (X Y : UnderlyingCat C) : (X ⟶ Y) = Multihom (fun _ : PUnit ↦ X.as) Y.as := rfl

/-- Definition of the identity morphism in `UnderlyingCat C`. -/
lemma id_def (X : UnderlyingCat C) : 𝟙 X = SymmetricMulticategory.id X.as := rfl

/-- Definition of morphism composition in `UnderlyingCat C`. -/
lemma comp_def {X Y Z : UnderlyingCat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
      (SymmetricMulticategory.comp g (fun _ ↦ f)) := rfl
end UnderlyingCat
section Restriction
variable {C : Type u₁} [SymmetricMulticategory.{v₁, u₁} C]
  {D : Type u₂} [SymmetricMulticategory.{v₂, u₂} D]
  {E : Type u₃} [SymmetricMulticategory.{v₃, u₃} E]
/-- Restriction of a multifunctor `F` to `UnderlyingCat C ⥤ UnderlyingCat D` on unary arrows. -/
@[simps] def Multifunctor.toFunctor (F : Multifunctor C D) : UnderlyingCat C ⥤ UnderlyingCat D where
  obj X := ⟨F.obj X.as⟩; map f := F.map f; map_id X := F.map_id X.as
  map_comp f g := (F.map_reindex _ _).trans (congrArg (reindex _) (F.map_comp g (fun _ ↦ f)))

/-- Object-map characterization of the restricted ordinary functor `F.toFunctor`. -/
lemma Multifunctor.toFunctor_def (F : Multifunctor C D) :
    F.toFunctor.obj = fun X ↦ ⟨F.obj X.as⟩ := rfl

/-- Restriction to underlying ordinary categories preserves composition of multifunctors. -/
@[simp, grind =] lemma Multifunctor.toFunctor_comp (F : Multifunctor C D) (G : Multifunctor D E) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl
end Restriction
/-- Restriction to underlying ordinary categories sends the identity multifunctor to `𝟭`. -/
@[simp, grind =] lemma Multifunctor.toFunctor_id (C : Type u₁) [SymmetricMulticategory.{v₁, u₁} C] :
    (Multifunctor.id C).toFunctor = 𝟭 (UnderlyingCat C) := rfl

/-- Restriction 2-functor `Multifunctor C D ⥤ (UnderlyingCat C ⥤ UnderlyingCat D)`. -/
@[simps] def underlying2Functor (C : Type u₁) [SymmetricMulticategory.{v₁, u₁} C]
    (D : Type u₂) [SymmetricMulticategory.{v₂, u₂} D] :
    Multifunctor C D ⥤ (UnderlyingCat C ⥤ UnderlyingCat D) where
  obj F := F.toFunctor
  map {_ G} η :=
    { app := fun X ↦ η.app X.as
      naturality := fun {X _} f ↦ (η.naturality f).trans <|
        reindex_eq_of_eq
          (Equiv.ext fun ⟨⟩ ↦ rfl :
            (Equiv.sigmaPUnit PUnit).symm = (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm)
          rfl rfl (SymmetricMulticategory.comp (G.map f) (fun _ ↦ η.app X.as)) }

/-- Object-map characterization of `underlying2Functor C D`. -/
lemma underlying2Functor_def (C : Type u₁) [SymmetricMulticategory.{v₁, u₁} C]
    (D : Type u₂) [SymmetricMulticategory.{v₂, u₂} D] :
    (underlying2Functor C D).obj = Multifunctor.toFunctor := rfl

/-- Object wrapper for the unary-concentrated symmetric multicategory on a category `A`. -/
@[ext] structure UnaryMulticat (A : Type u) : Type u where
  /-- The underlying object in `A`. -/
  as : A

/-- Multimorphisms in `UnaryMulticat A`, consisting of `equiv : I ≃ PUnit` and `hom` in `A`. -/
structure UnaryMultihom {A : Type u} [Category.{v, u} A]
    {I : Type} (X : I → UnaryMulticat A) (Y : UnaryMulticat A) : Type v where
  /-- Witness bijection identifying the input index set `I` with `PUnit`. -/
  equiv : I ≃ PUnit.{1}
  /-- Family of morphisms in `A` from `(X i).as` to `Y.as`. -/
  hom : (i : I) → (X i).as ⟶ Y.as

/-- Extensionality for `UnaryMultihom` by equality of the underlying morphism families. -/
@[ext] lemma UnaryMultihom.ext {A : Type u} [Category.{v, u} A] {I : Type}
    {X : I → UnaryMulticat A} {Y : UnaryMulticat A} {θ₁ θ₂ : UnaryMultihom X Y}
    (h : ∀ i, θ₁.hom i = θ₂.hom i) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; congr; exacts [Equiv.ext fun _ ↦ Subsingleton.elim _ _, funext h]
namespace UnaryMulticat
variable {A : Type u} [Category.{v, u} A] {I I' : Type} [Finite I] [Finite I']
/-- Coordinate-free symmetric multicategory structure on `UnaryMulticat A`. -/
instance instSymmetricMulticategory : SymmetricMulticategory.{v, u} (UnaryMulticat A) where
  Multihom X Y := UnaryMultihom X Y
  id X := ⟨Equiv.refl PUnit, fun _ ↦ 𝟙 X.as⟩
  reindex d θ := ⟨d.trans θ.equiv, fun i' ↦ θ.hom (d i')⟩
  comp {I} _ {_} _ {_ _ _} θ φ :=
    ⟨((Equiv.sigmaCongrRight fun i ↦ (φ i).equiv).trans (Equiv.sigmaPUnit I)).trans θ.equiv,
      fun p ↦ (φ p.1).hom p.2 ≫ θ.hom p.1⟩
  reindex_refl _ := UnaryMultihom.ext fun _ ↦ rfl
  reindex_trans _ _ _ := UnaryMultihom.ext fun _ ↦ rfl
  comp_assoc _ _ _ := UnaryMultihom.ext fun _ ↦ (Category.assoc _ _ _).symm
  id_comp _ := UnaryMultihom.ext fun _ ↦ Category.comp_id _
  comp_id _ := UnaryMultihom.ext fun _ ↦ Category.id_comp _
  reindex_comp _ _ _ := UnaryMultihom.ext fun _ ↦ rfl
  comp_reindex _ _ _ := UnaryMultihom.ext fun _ ↦ rfl

/-- The bijection field of the unary identity in `UnaryMulticat A` is `Equiv.refl PUnit`. -/
@[simp, grind =] lemma id_equiv (X : UnaryMulticat A) :
    (SymmetricMulticategory.id X).equiv = Equiv.refl PUnit := rfl

/-- The morphism family of the unary identity in `UnaryMulticat A` is constantly `𝟙 X.as`. -/
@[simp, grind =] lemma id_hom (X : UnaryMulticat A) (u : PUnit) :
    (SymmetricMulticategory.id X).hom u = 𝟙 X.as := rfl

/-- Bijection field of a reindexed multimorphism in `UnaryMulticat A`. -/
@[simp, grind =] lemma reindex_equiv {X : I → UnaryMulticat A} {Y : UnaryMulticat A}
    (d : I' ≃ I) (θ : Multihom X Y) : (reindex d θ).equiv = d.trans θ.equiv := rfl

/-- Morphism component of a reindexed multimorphism in `UnaryMulticat A`. -/
@[simp, grind =] lemma reindex_hom {X : I → UnaryMulticat A} {Y : UnaryMulticat A}
    (d : I' ≃ I) (θ : Multihom X Y) (i' : I') : (reindex d θ).hom i' = θ.hom (d i') := rfl

/-- Morphism component of a simultaneous composite in `UnaryMulticat A`. -/
@[simp, grind =] lemma comp_hom {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → UnaryMulticat A} {Z : UnaryMulticat A} {X : (i : I) → J i → UnaryMulticat A}
    (θ : Multihom Y Z) (φ : (i : I) → Multihom (X i) (Y i)) (p : Σ i, J i) :
    (SymmetricMulticategory.comp θ φ).hom p = (φ p.1).hom p.2 ≫ θ.hom p.1 := rfl

/-- Binary multimorphism sets in `UnaryMulticat A` on `Fin 2` are empty. -/
instance instIsEmptyMultihomFinTwo (X : Fin 2 → UnaryMulticat A) (Y : UnaryMulticat A) :
    IsEmpty (Multihom (I := Fin 2) X Y) :=
  ⟨fun θ ↦ Fin.zero_ne_one (θ.equiv.injective (Subsingleton.elim (θ.equiv 0) (θ.equiv 1)))⟩
end UnaryMulticat
/-- Equivalence of categories `UnderlyingCat (UnaryMulticat A) ≌ A`. -/
@[simps! functor_obj functor_map inverse_obj]
def underlyingUnaryEquiv (A : Type u) [Category.{v, u} A] :
    UnderlyingCat (UnaryMulticat A) ≌ A where
  functor := { obj := fun X ↦ X.as.as, map := fun f ↦ f.hom PUnit.unit,
               map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
  inverse := { obj := fun X ↦ ⟨⟨X⟩⟩, map := fun f ↦ ⟨Equiv.refl PUnit, fun _ ↦ f⟩,
               map_comp := fun _ _ ↦ UnaryMultihom.ext fun _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun f ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
      Iso.refl_hom, Category.comp_id, Category.id_comp]; exact UnaryMultihom.ext fun ⟨⟩ ↦ rfl
  counitIso := Iso.refl (𝟭 A)
  functor_unitIso_comp _ := Category.comp_id _

/-- Object-map characterization of the forward functor of `underlyingUnaryEquiv A`. -/
lemma underlyingUnaryEquiv_def (A : Type u) [Category.{v, u} A] :
    (underlyingUnaryEquiv A).functor.obj = fun X ↦ X.as.as := rfl

/-- Morphism component of the inverse functor of `underlyingUnaryEquiv A`. -/
@[simp, grind =] lemma underlyingUnaryEquiv_inverse_map_hom {A : Type u} [Category.{v, u} A]
    {X Y : A} (f : X ⟶ Y) (u : PUnit) : ((underlyingUnaryEquiv A).inverse.map f).hom u = f := rfl
section UnaryAdjunction
variable {A : Type u₁} [Category.{v₁, u₁} A] {D : Type u₂} [SymmetricMulticategory.{v₂, u₂} D]
private lemma equiv_sigma_punit_eq {α : Type} (d₁ d₂ : α ≃ Σ _ : PUnit.{1}, PUnit.{1}) : d₁ = d₂ :=
  Equiv.ext fun x ↦ Sigma.ext (Subsingleton.elim (d₁ x).1 (d₂ x).1)
    (heq_of_eq (Subsingleton.elim (d₁ x).2 (d₂ x).2))

private lemma exists_eq_const_profile {I : Type} [Finite I] {X : I → UnaryMulticat A}
    {Y : UnaryMulticat A} (θ : Multihom X Y) :
    ∃ X₀ : A, (fun _ : I ↦ (⟨X₀⟩ : UnaryMulticat A)) = X :=
  ⟨(X (θ.equiv.symm PUnit.unit)).as, funext fun i ↦
    congrArg (fun j ↦ (⟨(X j).as⟩ : UnaryMulticat A))
      (θ.equiv.injective (Subsingleton.elim (θ.equiv i) _)).symm⟩

private lemma exists_eq_mk_const {I : Type} [Finite I] {X₀ : A} {Y : UnaryMulticat A}
    (θ : Multihom (fun _ : I ↦ (⟨X₀⟩ : UnaryMulticat A)) Y) :
    ∃ (e : I ≃ PUnit) (f : X₀ ⟶ Y.as), (⟨e, fun _ ↦ f⟩ : Multihom (fun _ : I ↦ ⟨X₀⟩) Y) = θ :=
  ⟨θ.equiv, θ.hom (θ.equiv.symm PUnit.unit), UnaryMultihom.ext fun i ↦
    congrArg θ.hom (θ.equiv.injective (Subsingleton.elim (θ.equiv i) _)).symm⟩

/-- Lift an ordinary functor `H : A ⥤ UnderlyingCat D` to `Multifunctor (UnaryMulticat A) D`. -/
@[simps obj] def UnaryMulticat.liftMultifunctor (H : A ⥤ UnderlyingCat D) :
    Multifunctor (UnaryMulticat A) D where
  obj X := (H.obj X.as).as
  map θ := congrProfile (funext fun i ↦ congrArg (fun Z : UnaryMulticat A ↦ (H.obj Z.as).as)
      (congrArg _ (θ.equiv.injective (Subsingleton.elim _ _))))
    (reindex θ.equiv (H.map (θ.hom (θ.equiv.symm PUnit.unit))))
  map_id X := by
    simp only [congrProfile_rfl, UnaryMulticat.id_hom, H.map_id, UnaryMulticat.id_equiv]
    exact reindex_refl _
  map_reindex d θ := by
    obtain ⟨X₀, rfl⟩ := exists_eq_const_profile θ; obtain ⟨e, f, rfl⟩ := exists_eq_mk_const θ
    simp only [congrProfile_rfl, UnaryMulticat.reindex_equiv, UnaryMulticat.reindex_hom,
      reindex_trans]
  map_comp {I} _ {J} _ {Y Z X} θ φ := by
    obtain ⟨Y₀, rfl⟩ := exists_eq_const_profile θ; obtain ⟨e, g, rfl⟩ := exists_eq_mk_const θ
    have ⟨X₀, hX⟩ : ∃ X₀ : A, (fun (i : I) (_ : J i) ↦ (⟨X₀⟩ : UnaryMulticat A)) = X :=
      ⟨(X (e.symm PUnit.unit) ((φ (e.symm PUnit.unit)).equiv.symm PUnit.unit)).as, funext fun i ↦ by
        obtain rfl : i = e.symm PUnit.unit := e.injective (Subsingleton.elim _ _)
        exact funext fun j ↦ by
          obtain rfl : j = (φ (e.symm PUnit.unit)).equiv.symm PUnit.unit :=
            (φ _).equiv.injective (Subsingleton.elim _ _); rfl⟩
    subst hX; let i₀ : I := e.symm PUnit.unit
    let f₀ : X₀ ⟶ Y₀ := (φ i₀).hom ((φ i₀).equiv.symm PUnit.unit)
    have hφ : ∀ i j, (φ i).hom j = f₀ := fun i j ↦ by
      obtain rfl : i = i₀ := e.injective (Subsingleton.elim _ _)
      obtain rfl : j = (φ i₀).equiv.symm PUnit.unit :=
        (φ i₀).equiv.injective (Subsingleton.elim _ _); rfl
    simp only [congrProfile_rfl, UnaryMulticat.comp_hom, hφ, H.map_comp]
    refine (reindex_trans _ (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
      (SymmetricMulticategory.comp (H.map g) (fun _ ↦ H.map f₀))).symm.trans
      ((reindex_eq_of_eq
        (equiv_sigma_punit_eq
          ((((Equiv.sigmaCongrRight fun i ↦ (φ i).equiv).trans (Equiv.sigmaPUnit I)).trans
            e).trans (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm)
          ((Equiv.sigmaCongrRight fun i ↦ (φ i).equiv).trans
            (Equiv.sigmaCongrLeft (β := fun _ : PUnit.{1} ↦ PUnit.{1}) e)))
        rfl rfl (SymmetricMulticategory.comp (H.map g) (fun _ ↦ H.map f₀))).trans ?_)
    exact ((comp_reindex (fun i ↦ (φ i).equiv) (reindex e (H.map g)) (fun _ ↦ H.map f₀)).trans <|
      (congrArg (reindex (Equiv.sigmaCongrRight fun i ↦ (φ i).equiv))
        (reindex_comp e (H.map g) (fun _ ↦ H.map f₀))).trans (reindex_trans _ _ _).symm).symm

/-- Object-map characterization of `UnaryMulticat.liftMultifunctor H`. -/
lemma UnaryMulticat.liftMultifunctor_def (H : A ⥤ UnderlyingCat D) :
    (UnaryMulticat.liftMultifunctor H).obj = fun X ↦ (H.obj X.as).as := rfl

/-- Roundtrip identity for `UnaryMulticat.liftMultifunctor` on multifunctors. -/
theorem UnaryMulticat.liftMultifunctor_comp_toFunctor (F : Multifunctor (UnaryMulticat A) D) :
    UnaryMulticat.liftMultifunctor ((underlyingUnaryEquiv A).inverse ⋙ F.toFunctor) = F := by
  refine Multifunctor.ext (fun _ ↦ rfl) fun θ ↦ ?_
  obtain ⟨X₀, rfl⟩ := exists_eq_const_profile θ; obtain ⟨e, f, rfl⟩ := exists_eq_mk_const θ
  exact heq_of_eq <| (congrProfile_apply_self _ _).trans <|
    (F.map_reindex e (⟨Equiv.refl PUnit, fun _ ↦ f⟩ : UnaryMultihom (fun _ ↦ ⟨X₀⟩) _)).symm.trans
      (congrArg F.map (UnaryMultihom.ext fun _ ↦ rfl))

private lemma eqToHom_app_of_obj_eq {M₁ M₂ : Multifunctor (UnaryMulticat A) D} (hM : M₁ = M₂)
    (Z : UnaryMulticat A) (hZ : M₁.obj Z = M₂.obj Z) :
    (eqToHom hM).app Z = congrProfile (funext fun _ ↦ hZ.symm)
      (SymmetricMulticategory.id (M₂.obj Z)) := by subst hM; rfl

private lemma eqToHom_lift_app (F : Multifunctor (UnaryMulticat A) D) (Z : UnaryMulticat A) :
    (eqToHom (UnaryMulticat.liftMultifunctor_comp_toFunctor F).symm).app Z =
      MultinatTrans.app (𝟙 F) Z :=
  (eqToHom_app_of_obj_eq (UnaryMulticat.liftMultifunctor_comp_toFunctor F).symm Z rfl).trans
    (congrProfile_apply_self _ _)
end UnaryAdjunction
/-- Equivalence of categories `Multifunctor (UnaryMulticat A) D ≌ (A ⥤ UnderlyingCat D)`
exhibiting `UnaryMulticat` as left 2-adjoint to `UnderlyingCat`. -/
@[simps! functor_obj_obj functor_map_app inverse_obj_obj inverse_map_app]
def unaryMultifunctorEquiv (A : Type u₁) [Category.{v₁, u₁} A]
    (D : Type u₂) [SymmetricMulticategory.{v₂, u₂} D] :
    Multifunctor (UnaryMulticat A) D ≌ (A ⥤ UnderlyingCat D) where
  functor := { obj := fun F ↦ (underlyingUnaryEquiv A).inverse ⋙ F.toFunctor, map := fun {_ G} η ↦
    { app := fun X ↦ η.app ⟨X⟩,
          naturality := fun {X _} f ↦ (η.naturality (⟨Equiv.refl PUnit, fun _ ↦ f⟩ :
            UnaryMultihom (fun _ : PUnit ↦ ⟨X⟩) _)).trans <|
              reindex_eq_of_eq
                (Equiv.ext fun ⟨⟩ ↦ rfl :
                  (Equiv.sigmaPUnit PUnit).symm =
                    (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm)
                rfl rfl (SymmetricMulticategory.comp
                  (G.map (⟨Equiv.refl PUnit, fun _ ↦ f⟩ :
                    UnaryMultihom (fun _ : PUnit ↦ ⟨X⟩) _))
                  (fun _ ↦ η.app ⟨X⟩)) } }
  inverse := { obj := UnaryMulticat.liftMultifunctor, map := fun {H₁ H₂} β ↦
    { app := fun X ↦ β.app X.as,
          naturality := fun {I} _ {_ Y} θ ↦ by
            obtain ⟨X₀, rfl⟩ := exists_eq_const_profile θ
            obtain ⟨e, f, rfl⟩ := exists_eq_mk_const θ
            dsimp only [UnaryMulticat.liftMultifunctor]; rw [congrProfile_rfl, congrProfile_rfl]
            refine ((congrArg (reindex _) (comp_reindex (fun _ : PUnit ↦ e) (β.app Y.as)
              (fun _ ↦ H₁.map f))).trans (reindex_trans _ _ _).symm).trans ((reindex_eq_of_eq
                (equiv_sigma_punit_eq
                  ((Equiv.uniqueSigma (α := PUnit) (fun _ ↦ I)).symm.trans
                    (Equiv.sigmaCongrRight fun _ : PUnit ↦ e))
                  (e.trans (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm))
                rfl rfl (SymmetricMulticategory.comp (β.app Y.as) (fun _ ↦ H₁.map f))).trans ?_)
            refine ((reindex_trans _ _ _).trans <| (congrArg (reindex e) (β.naturality f)).trans
              (reindex_trans _ _ _).symm).trans ((reindex_eq_of_eq
                (equiv_sigma_punit_eq
                  (e.trans (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm)
                  ((Equiv.sigmaPUnit I).symm.trans
                    (Equiv.sigmaCongrLeft (β := fun _ : PUnit.{1} ↦ PUnit.{1}) e)))
                rfl rfl (SymmetricMulticategory.comp (H₂.map f) (fun _ ↦ β.app X₀))).trans ?_)
            exact ((congrArg (reindex _) (reindex_comp e (H₂.map f) (fun _ ↦ β.app X₀))).trans
              (reindex_trans _ _ _).symm).symm } }
  unitIso := NatIso.ofComponents
    (fun F ↦ eqToIso (UnaryMulticat.liftMultifunctor_comp_toFunctor F).symm) fun {F G} η ↦ by
      ext X
      exact (congrArg (fun u ↦ reindex _ (SymmetricMulticategory.comp u (fun _ ↦ η.app X)))
        (eqToHom_lift_app G X)).trans <|
        (congrArg (fun α : F ⟶ G ↦ α.app X) (Category.comp_id η)).trans <|
        (congrArg (fun α : F ⟶ G ↦ α.app X) (Category.id_comp η)).symm.trans
        (congrArg (fun u ↦ reindex _ (SymmetricMulticategory.comp (η.app X) (fun _ ↦ u)))
          (eqToHom_lift_app F X)).symm
  counitIso := NatIso.ofComponents
    (fun H ↦ NatIso.ofComponents (fun X ↦ Iso.refl (H.obj X)) fun f ↦ (Category.comp_id _).trans <|
      ((congrProfile_apply_self _ _).trans
        (reindex_refl (H.map f))).trans (Category.id_comp _).symm)
    fun β ↦ NatTrans.ext <| funext fun X ↦
      (Category.comp_id (β.app X)).trans (Category.id_comp (β.app X)).symm
  functor_unitIso_comp F := by
    exact NatTrans.ext <| funext fun X ↦ (Category.comp_id _).trans (eqToHom_lift_app F ⟨X⟩)

/-- Action of the forward functor of `unaryMultifunctorEquiv A D` on objects. -/
lemma unaryMultifunctorEquiv_def {A : Type u₁} [Category.{v₁, u₁} A]
    {D : Type u₂} [SymmetricMulticategory.{v₂, u₂} D] (F : Multifunctor (UnaryMulticat A) D) :
    (unaryMultifunctorEquiv A D).functor.obj F =
      (underlyingUnaryEquiv A).inverse ⋙ F.toFunctor := rfl

/-- For any carrier `S`, the type `(Fin 2 → S) → S` of binary operations has cardinal
`Cardinal.mk S ^ (Cardinal.mk S ^ 2)`. -/
theorem card_fin_two_fun (S : Type v) :
    Cardinal.mk ((Fin 2 → S) → S) = Cardinal.mk S ^ (Cardinal.mk S ^ (2 : Cardinal.{v})) := by
  simp only [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_eq_id, id_eq, Cardinal.lift_uzero,
    Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_ofNat, Cardinal.lift_ofNat]

/-- On any nontrivial carrier `S` (finite or infinite), the type `(Fin 2 → S) → S` of binary
operations has cardinal at least `16`, contrasting with binary emptiness of `UnaryMulticat A`. -/
theorem sixteen_le_card_fin_two_fun {S : Type v} [Nontrivial S] :
    (16 : Cardinal.{v}) ≤ Cardinal.mk ((Fin 2 → S) → S) := by
  rw [card_fin_two_fun]
  have hS : (2 : Cardinal.{v}) ≤ Cardinal.mk S := Cardinal.two_le_iff.mpr (exists_pair_ne S)
  have h2 : (2 : Cardinal.{v}) ≠ 0 := by norm_cast
  calc (16 : Cardinal.{v})
      = (2 : Cardinal.{v}) ^ ((2 : Cardinal.{v}) ^ (2 : Cardinal.{v})) := by norm_cast
    _ ≤ (2 : Cardinal.{v}) ^ (Cardinal.mk S ^ (2 : Cardinal.{v})) :=
      Cardinal.power_le_power_left h2 (Cardinal.power_le_power_right hS)
    _ ≤ Cardinal.mk S ^ (Cardinal.mk S ^ (2 : Cardinal.{v})) :=
      Cardinal.power_le_power_right hS

/-- On any finite carrier `S`, the type `(Fin 2 → S) → S` of binary operations has `Nat.card`
equal to `Nat.card S ^ (Nat.card S ^ 2)`. -/
theorem natCard_fin_two_fun (S : Type v) [Finite S] :
    Nat.card ((Fin 2 → S) → S) = Nat.card S ^ (Nat.card S ^ 2) := by
  classical
  have := Fintype.ofFinite S
  simp [Nat.card_eq_fintype_card]

/-- On any finite nontrivial set `S`, the type `(Fin 2 → S) → S` of binary operations has
cardinality at least `16`, contrasting with binary emptiness of `UnaryMulticat A`. -/
theorem sixteen_le_natCard_fin_two_fun {S : Type v} [Finite S] [Nontrivial S] :
    16 ≤ Nat.card ((Fin 2 → S) → S) := by
  classical
  have := Fintype.ofFinite S
  have hS : 2 ≤ Fintype.card S := Fintype.card_eq_nat_card.symm ▸ Finite.one_lt_card
  calc 16 = 2 ^ 4 := by decide
    _ ≤ 2 ^ (Fintype.card S ^ 2) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hS 2)
    _ ≤ Fintype.card S ^ (Fintype.card S ^ 2) := Nat.pow_le_pow_left hS _
    _ = Nat.card ((Fin 2 → S) → S) := by simp [Nat.card_eq_fintype_card]

/-- Cartesian coordinate-free symmetric multicategory structure on `Type v`. -/
instance instSymmetricMulticategoryType : SymmetricMulticategory.{v, v + 1} (Type v) where
  Multihom {I} _ X Y := ((i : I) → X i) → Y
  id _ x := x PUnit.unit
  reindex {_ _ _ _ X _} e θ x := θ (e.piCongrLeft X x)
  comp θ φ x := θ fun i ↦ φ i fun j ↦ x ⟨i, j⟩
  reindex_refl _ := rfl
  reindex_trans {_ _ _ _ _ _ X _} e₁ e₂ θ := by
    funext x; refine congrArg θ (funext fun i₃ ↦ ?_)
    obtain ⟨i₁, rfl⟩ := (e₁.trans e₂).surjective i₃
    exact (Equiv.piCongrLeft_apply_apply X (e₁.trans e₂) x i₁).trans <|
      (Equiv.piCongrLeft_apply_apply (fun i₂ ↦ X (e₂ i₂)) e₁ x i₁).symm.trans
        (Equiv.piCongrLeft_apply_apply X e₂ (e₁.piCongrLeft _ x) (e₁ i₁)).symm
  comp_assoc {I} _ {J} _ {K} _ {_ _ _ X} θ φ ψ := funext fun x ↦ congrArg θ <| funext fun i ↦
    congrArg (φ i) <| funext fun j ↦ congrArg (ψ i j) <| funext fun k ↦
      (Equiv.piCongrLeft_apply_apply (fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2)
        (Equiv.sigmaAssoc K) x ⟨⟨i, j⟩, k⟩).symm
  id_comp {J} _ {X _} φ := funext fun x ↦ congrArg φ <| funext fun j ↦
    Equiv.piCongrLeft_apply_apply (fun p : Σ _ : PUnit.{1}, J ↦ X p.2)
      (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ J)).symm x j
  comp_id {I} _ {X _} θ := funext fun x ↦ congrArg θ <| funext fun i ↦
    Equiv.piCongrLeft_apply_apply (fun p : Σ _ : I, PUnit.{1} ↦ X p.1)
      (Equiv.sigmaPUnit I).symm x i
  reindex_comp {_ _} _ _ {J} _ {_ _ X} σ θ φ := by
    funext x; refine congrArg θ (funext fun i ↦ ?_); obtain ⟨i', rfl⟩ := σ.surjective i
    rw [Equiv.piCongrLeft_apply_apply]
    exact congrArg (φ (σ i')) (funext fun j ↦ (Equiv.piCongrLeft_apply_apply
      (fun p : Σ i, J i ↦ X p.1 p.2) (Equiv.sigmaCongrLeft σ) x ⟨i', j⟩).symm)
  comp_reindex {_} _ {J _} _ _ {_ _ X} τ θ φ := by
    funext x; refine congrArg θ (funext fun i ↦ congrArg (φ i) (funext fun j ↦ ?_))
    obtain ⟨j', rfl⟩ := (τ i).surjective j; rw [Equiv.piCongrLeft_apply_apply]
    exact (Equiv.piCongrLeft_apply_apply (fun p : Σ i, J i ↦ X p.1 p.2)
      (Equiv.sigmaCongrRight τ) x ⟨i, j'⟩).symm

/-- Evaluation of the unary identity multimorphism in `Type v`. -/
@[simp, grind =] lemma type_id_apply (X : Type v) (x : PUnit → X) :
    SymmetricMulticategory.id X x = x PUnit.unit := rfl

/-- Evaluation of contravariant bijection reindexing in `Type v`. -/
@[simp, grind =] lemma type_reindex_apply {I I' : Type} [Finite I] [Finite I']
    {X : I → Type v} {Y : Type v} (e : I' ≃ I) (θ : Multihom X Y) (x : (i' : I') → X (e i')) :
    reindex e θ x = θ (e.piCongrLeft X x) := rfl

/-- Evaluation of simultaneous composition in `Type v`. -/
@[simp, grind =] lemma type_comp_apply {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → Type v} {Z : Type v} {X : (i : I) → J i → Type v} (θ : Multihom Y Z)
    (φ : (i : I) → Multihom (X i) (Y i)) (x : (p : Σ i, J i) → X p.1 p.2) :
    SymmetricMulticategory.comp θ φ x = θ fun i ↦ φ i fun j ↦ x ⟨i, j⟩ := rfl

/-- Equivalence of categories `UnderlyingCat (Type v) ≌ Type v`. -/
@[simps! functor_obj inverse_obj] def underlyingTypeEquiv : UnderlyingCat (Type v) ≌ Type v where
  functor := { obj := fun X ↦ X.as, map := fun f ↦ ↾fun x ↦ f fun _ ↦ x }
  inverse := { obj := fun X ↦ ⟨X⟩, map := fun {_ _} f x ↦ f (x PUnit.unit) }
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun f ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
      Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact funext fun x ↦ congrArg f (funext fun ⟨⟩ ↦ rfl)
  counitIso := Iso.refl (𝟭 (Type v))
  functor_unitIso_comp _ := rfl

/-- Object-map characterization of the forward functor of `underlyingTypeEquiv`. -/
lemma underlyingTypeEquiv_def : underlyingTypeEquiv.{v}.functor.obj = UnderlyingCat.as := rfl

/-- Evaluation of the forward functor of `underlyingTypeEquiv` on a unary multimorphism. -/
@[simp, grind =] lemma underlyingTypeEquiv_functor_map_apply {X Y : UnderlyingCat (Type v)}
    (f : X ⟶ Y) (x : X.as) : underlyingTypeEquiv.functor.map f x = f fun _ ↦ x := rfl

/-- Evaluation of the inverse functor of `underlyingTypeEquiv` on a function `X ⟶ Y`. -/
@[simp, grind =] lemma underlyingTypeEquiv_inverse_map_apply {X Y : Type v}
    (f : X ⟶ Y) (x : PUnit → X) : underlyingTypeEquiv.inverse.map f x = f (x PUnit.unit) := rfl
section Cartesian
open CategoryTheory.Limits
/-- Object wrapper for the Cartesian symmetric multicategory `CartesianMulticat C`. -/
@[ext] structure CartesianMulticat (C : Type u) : Type u where
  /-- The underlying object in `C`. -/
  as : C
namespace CartesianMulticat
variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]
private lemma pi_π_comp_eqToHom {J : Type} [Finite J] (G : J → C) {j₁ j₂ : J} (hj : j₁ = j₂)
    (hG : G j₁ = G j₂) : Pi.π G j₁ ≫ eqToHom hG = Pi.π G j₂ := by subst hj; exact Category.comp_id _

/-- Coordinate-permuting morphism `(∏ᶜ fun i' ↦ F (e i')) ⟶ (∏ᶜ F)` induced by `e : I' ≃ I`. -/
noncomputable def piReindex {I I' : Type} [Finite I] [Finite I'] (F : I → C) (e : I' ≃ I) :
    (∏ᶜ fun i' ↦ F (e i')) ⟶ ∏ᶜ F :=
  Pi.lift fun i : I ↦
    Pi.π (fun i' ↦ F (e i')) (e.symm i) ≫ eqToHom (congrArg F (e.apply_symm_apply i))

/-- Projecting after `piReindex F e` at `e i'` recovers the `i'`-th product projection. -/
@[reassoc (attr := simp)]
lemma piReindex_π_apply {I I' : Type} [Finite I] [Finite I'] (F : I → C) (e : I' ≃ I) (i' : I') :
    piReindex F e ≫ Pi.π F (e i') = Pi.π (fun j' ↦ F (e j')) i' := by
  rw [piReindex, Pi.lift_comp_π]
  exact pi_π_comp_eqToHom (fun j' ↦ F (e j')) (e.symm_apply_apply i') _

/-- Reindexing a finite product along the identity bijection is the identity morphism. -/
@[simp] lemma piReindex_refl {I : Type} [Finite I] (F : I → C) :
    piReindex F (Equiv.refl I) = 𝟙 (∏ᶜ F) :=
  Pi.hom_ext _ _ fun i ↦ by simpa using piReindex_π_apply F (Equiv.refl I) i

/-- Functoriality of `piReindex` under composition of bijections. -/
@[reassoc] lemma piReindex_trans {I₁ I₂ I₃ : Type} [Finite I₁] [Finite I₂] [Finite I₃]
    (F : I₃ → C) (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) :
    piReindex F (e₁.trans e₂) = piReindex (fun i₂ ↦ F (e₂ i₂)) e₁ ≫ piReindex F e₂ :=
  Pi.hom_ext _ _ fun i₃ ↦ by
    obtain ⟨i₁, rfl⟩ := (e₁.trans e₂).surjective i₃
    simpa [Equiv.trans_apply] using (piReindex_π_apply F (e₁.trans e₂) i₁).trans
      (piReindex_π_apply (fun i₂ ↦ F (e₂ i₂)) e₁ i₁).symm

private lemma comp_piLift_π {A B : C} {I : Type} [Finite I] {F : I → C}
    (r : A ⟶ B) (f : (i : I) → B ⟶ F i) (i : I) : (r ≫ Pi.lift f) ≫ Pi.π F i = r ≫ f i :=
  (Category.assoc r (Pi.lift f) (Pi.π F i)).trans (congrArg (r ≫ ·) (Pi.lift_comp_π f i))

/-- Cartesian coordinate-free symmetric multicategory structure on `CartesianMulticat C`. -/
noncomputable instance instSymmetricMulticategory :
    SymmetricMulticategory.{v, u} (CartesianMulticat C) where
  Multihom X Y := (∏ᶜ fun i ↦ (X i).as) ⟶ Y.as
  id X := Pi.π (fun _ : PUnit ↦ X.as) PUnit.unit
  reindex {_ _ _ _ X _} e θ := piReindex (fun i ↦ (X i).as) e ≫ θ
  comp {I} _ {J} _ {_ _ X} θ φ := Pi.lift (fun i : I ↦
    Pi.lift (fun j : J i ↦ Pi.π (fun p : Σ i, J i ↦ (X p.1 p.2).as) ⟨i, j⟩) ≫ φ i) ≫ θ
  reindex_refl _ := by simp
  reindex_trans {_ _ _ _ _ _ X _} e₁ e₂ θ :=
    (congrArg (· ≫ θ) (piReindex_trans (fun i ↦ (X i).as) e₁ e₂)).trans (Category.assoc _ _ _)
  comp_assoc {I} _ {J} _ {K} _ {_ Z Y X} θ φ ψ := by
    refine (Category.assoc _ _ θ).symm.trans <|
      (congrArg (· ≫ θ) (Pi.hom_ext _ _ fun i ↦ ?_)).trans (Category.assoc _ _ θ)
    refine (comp_piLift_π _ _ i).trans (Eq.symm ((comp_piLift_π _ _ i).trans ?_))
    refine (Category.assoc _ _ _).symm.trans <| ((Category.assoc _ _ (φ i)).symm.trans
      (congrArg (· ≫ φ i) (Pi.hom_ext _ _ fun j ↦ ?_))).trans (Category.assoc _ _ (φ i))
    refine (comp_piLift_π _ _ j).trans
      (Eq.symm ((comp_piLift_π _ _ j).trans ((Pi.lift_comp_π _ (Sigma.mk i j)).trans ?_)))
    refine Eq.symm ((Category.assoc _ _ (ψ i j)).symm.trans
      (congrArg (· ≫ ψ i j) (Pi.hom_ext _ _ fun k ↦ ?_)))
    refine (comp_piLift_π _ _ k).trans <| (comp_piLift_π _ _ (⟨j, k⟩ : Σ j, K i j)).trans ?_
    refine (piReindex_π_apply (fun s : Σ i, Σ j, K i j ↦ (X s.1 s.2.1 s.2.2).as)
      (Equiv.sigmaAssoc K) ⟨⟨i, j⟩, k⟩).trans (Eq.symm ?_); exact Pi.lift_comp_π _ k
  id_comp {J} _ {X _} φ := by
    simp only [Pi.lift_comp_π]
    refine (Category.assoc _ _ φ).symm.trans <|
      (congrArg (· ≫ φ) (Pi.hom_ext _ _ fun j ↦ ?_)).trans (Category.id_comp φ)
    exact (comp_piLift_π _ _ j).trans <|
      (piReindex_π_apply (fun p : Σ _ : PUnit.{1}, J ↦ (X p.2).as)
        (Equiv.uniqueSigma (α := PUnit.{1}) (fun _ ↦ J)).symm j).trans (Category.id_comp _).symm
  comp_id {I} _ {X _} θ := by
    refine (Category.assoc _ _ θ).symm.trans <|
      (congrArg (· ≫ θ) (Pi.hom_ext _ _ fun i ↦ ?_)).trans (Category.id_comp θ)
    exact ((Category.assoc _ _ _).trans <|
      congrArg _ ((Pi.lift_comp_π _ i).trans (Pi.lift_comp_π _ PUnit.unit))).trans <|
      (piReindex_π_apply (fun p : Σ _ : I, PUnit.{1} ↦ (X p.1).as)
        (Equiv.sigmaPUnit I).symm i).trans (Category.id_comp _).symm
  reindex_comp {I I'} _ _ {J} _ {Y _ X} σ θ φ := by
    refine (Category.assoc _ _ θ).symm.trans <|
      (congrArg (· ≫ θ) (Pi.hom_ext _ _ fun i ↦ ?_)).trans (Category.assoc _ _ θ)
    obtain ⟨i', rfl⟩ := σ.surjective i
    refine ((Category.assoc _ _ _).trans <|
      (congrArg _ (piReindex_π_apply (fun i ↦ (Y i).as) σ i')).trans
        (Pi.lift_comp_π _ i')).trans (Eq.symm ((comp_piLift_π _ _ (σ i')).trans ?_))
    refine (Category.assoc _ _ (φ (σ i'))).symm.trans
      (congrArg (· ≫ φ (σ i')) (Pi.hom_ext _ _ fun j ↦ ?_))
    refine (comp_piLift_π _ _ j).trans <| (piReindex_π_apply (fun p : Σ i, J i ↦ (X p.1 p.2).as)
      (Equiv.sigmaCongrLeft σ) ⟨i', j⟩).trans (Eq.symm ?_); exact Pi.lift_comp_π _ j
  comp_reindex {I} _ {J J'} _ _ {Y _ X} τ θ φ := by
    refine (congrArg (· ≫ θ) (Pi.hom_ext _ _ fun i ↦ ?_)).trans (Category.assoc _ _ θ)
    refine (Pi.lift_comp_π _ i).trans (Eq.symm ((comp_piLift_π _ _ i).trans ?_))
    refine (Category.assoc _ _ (φ i)).symm.trans <|
      (congrArg (· ≫ φ i) (Pi.hom_ext _ _ fun j ↦ ?_)).trans (Category.assoc _ _ (φ i))
    obtain ⟨j', rfl⟩ := (τ i).surjective j
    refine (comp_piLift_π _ _ (τ i j')).trans <| (piReindex_π_apply
      (fun p : Σ i, J i ↦ (X p.1 p.2).as) (Equiv.sigmaCongrRight τ) ⟨i, j'⟩).trans (Eq.symm ?_)
    exact (Category.assoc _ _ _).trans <|
      (congrArg _ (piReindex_π_apply (fun j ↦ (X i j).as) (τ i) j')).trans (Pi.lift_comp_π _ j')

/-- Definition of multimorphisms in `CartesianMulticat C` as morphisms out of a finite product. -/
lemma multihom_def {I : Type} [Finite I] (X : I → CartesianMulticat C) (Y : CartesianMulticat C) :
    Multihom X Y = ((∏ᶜ fun i ↦ (X i).as) ⟶ Y.as) := rfl

/-- The unary identity multimorphism in `CartesianMulticat C` is the singleton projection. -/
@[simp] lemma id_eq (X : CartesianMulticat C) :
    SymmetricMulticategory.id X = Pi.π (fun _ : PUnit ↦ X.as) PUnit.unit := rfl

/-- Reindexing in `CartesianMulticat C` precomposes with `piReindex`. -/
@[simp] lemma reindex_eq {I I' : Type} [Finite I] [Finite I']
    {X : I → CartesianMulticat C} {Y : CartesianMulticat C} (e : I' ≃ I) (θ : Multihom X Y) :
    reindex e θ = piReindex (fun i ↦ (X i).as) e ≫ θ := rfl

/-- Simultaneous composition in `CartesianMulticat C` as a product lift followed by `θ`. -/
@[simp] lemma comp_eq {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → CartesianMulticat C} {Z : CartesianMulticat C}
    {X : (i : I) → J i → CartesianMulticat C} (θ : Multihom Y Z)
    (φ : (i : I) → Multihom (X i) (Y i)) :
    SymmetricMulticategory.comp θ φ = Pi.lift (fun i : I ↦
      Pi.lift (fun j : J i ↦ Pi.π (fun p : Σ i, J i ↦ (X p.1 p.2).as) ⟨i, j⟩) ≫ φ i) ≫ θ := rfl
end CartesianMulticat
/-- Equivalence of categories `UnderlyingCat (CartesianMulticat C) ≌ C`. -/
@[simps! functor_obj inverse_obj]
noncomputable def underlyingCartesianEquiv (C : Type u) [Category.{v, u} C]
    [HasFiniteProducts C] : UnderlyingCat (CartesianMulticat C) ≌ C where
  functor :=
    { obj := fun X ↦ X.as.as, map := fun {X _} f ↦ Pi.lift (fun _ : PUnit.{1} ↦ 𝟙 X.as.as) ≫ f,
      map_id := fun X ↦ Pi.lift_comp_π (fun _ : PUnit.{1} ↦ 𝟙 X.as.as) PUnit.unit,
      map_comp := fun {X Y _} f g ↦ by
        dsimp only [UnderlyingCat.comp_def, CartesianMulticat.reindex_eq, CartesianMulticat.comp_eq]
        simp only [← Category.assoc]; congr 1; refine Pi.hom_ext _ _ fun ⟨⟩ ↦ ?_
        simp only [Category.assoc, Pi.lift_comp_π, Category.comp_id]
        let f' : (∏ᶜ fun _ : PUnit.{1} ↦ X.as.as) ⟶ Y.as.as := f
        refine congrArg (Pi.lift (fun _ : PUnit.{1} ↦ 𝟙 X.as.as) ≫ ·) ?_
        refine (Category.assoc _ _ f').symm.trans
          ((congrArg (· ≫ f') ?_).trans (Category.id_comp f'))
        exact Pi.hom_ext _ _ fun ⟨⟩ ↦ (CartesianMulticat.comp_piLift_π _ _ PUnit.unit).trans
          ((CartesianMulticat.piReindex_π_apply (fun _ : Σ _ : PUnit.{1}, PUnit.{1} ↦ X.as.as)
            (Equiv.uniqueSigma (α := PUnit.{1}) (fun _ ↦ PUnit.{1})).symm PUnit.unit).trans
            (Category.id_comp _).symm) }
  inverse :=
    { obj := fun X ↦ ⟨⟨X⟩⟩, map_id := fun _ ↦ Category.comp_id _,
      map := fun {X Y} f ↦
        (Pi.π (fun _ : PUnit.{1} ↦ X) PUnit.unit ≫ f : (∏ᶜ fun _ : PUnit.{1} ↦ X) ⟶ Y),
      map_comp := fun {X _ _} f g ↦ by
        dsimp only [UnderlyingCat.comp_def, CartesianMulticat.reindex_eq, CartesianMulticat.comp_eq]
        simp only [Category.assoc, Pi.lift_comp_π_assoc]
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc]; congr 2
        exact (CartesianMulticat.piReindex_π_apply (fun _ : Σ _ : PUnit.{1}, PUnit.{1} ↦ X)
          (Equiv.uniqueSigma (α := PUnit.{1}) (fun _ ↦ PUnit.{1})).symm PUnit.unit).symm }
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun {X _} f ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
      Iso.refl_hom, Category.comp_id, Category.id_comp, ← Category.assoc]
    suffices h : Pi.π (fun _ : PUnit.{1} ↦ X.as.as) PUnit.unit ≫
        Pi.lift (fun _ : PUnit.{1} ↦ 𝟙 X.as.as) = 𝟙 _ by rw [h, Category.id_comp]
    refine Pi.hom_ext _ _ fun ⟨⟩ ↦ ?_; simp
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun _ ↦ by simp
  functor_unitIso_comp X :=
    (Category.comp_id _).trans (Pi.lift_comp_π (fun _ : PUnit.{1} ↦ 𝟙 X.as.as) PUnit.unit)

/-- Object-map characterization of the forward functor of `underlyingCartesianEquiv C`. -/
lemma underlyingCartesianEquiv_def (C : Type u) [Category.{v, u} C] [HasFiniteProducts C] :
    (underlyingCartesianEquiv C).functor.obj = fun X ↦ X.as.as := rfl
section PreservesFiniteProducts
variable {C : Type u₁} [Category.{v₁, u₁} C] [HasFiniteProducts C]
  {D : Type u₂} [Category.{v₂, u₂} D] [HasFiniteProducts D] (F : C ⥤ D) [PreservesFiniteProducts F]
/-- Canonical multifunctor `Multifunctor (CartesianMulticat C) (CartesianMulticat D)` induced by a
finite-product-preserving functor `F : C ⥤ D`. -/
@[simps] noncomputable def Multifunctor.ofPreservesFiniteProducts :
    Multifunctor (CartesianMulticat C) (CartesianMulticat D) where
  obj X := ⟨F.obj X.as⟩
  map {_ _ X _} θ := inv (piComparison F (fun i ↦ (X i).as)) ≫ F.map θ
  map_id X := inv_piComparison_comp_map_π F (fun _ : PUnit ↦ X.as) PUnit.unit
  map_reindex {_ _} _ _ {X _} e θ := by
    simp only [CartesianMulticat.reindex_eq, F.map_comp, ← Category.assoc]; congr 1
    rw [← cancel_mono (piComparison F (fun i ↦ (X i).as))]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine Pi.hom_ext _ _ fun i ↦ ?_; obtain ⟨i', rfl⟩ := e.surjective i
    simp only [Category.assoc, piComparison_comp_π, ← F.map_comp,
      CartesianMulticat.piReindex_π_apply, inv_piComparison_comp_map_π]
  map_comp {_} _ {_} _ {Y _ X} θ φ := by
    simp only [CartesianMulticat.comp_eq, F.map_comp, ← Category.assoc]; congr 1
    rw [← cancel_mono (piComparison F (fun i ↦ (Y i).as))]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp only [Category.assoc, piComparison_comp_π, Pi.lift_comp_π, ← F.map_comp]
    rw [F.map_comp, ← Category.assoc, ← Category.assoc]; congr 1
    rw [← cancel_mono (piComparison F (fun j ↦ (X i j).as))]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine Pi.hom_ext _ _ fun j ↦ ?_
    simp only [Category.assoc, piComparison_comp_π, Pi.lift_comp_π, ← F.map_comp,
      inv_piComparison_comp_map_π]

/-- Object-map characterization of `Multifunctor.ofPreservesFiniteProducts F`. -/
lemma Multifunctor.ofPreservesFiniteProducts_def :
    (Multifunctor.ofPreservesFiniteProducts F).obj = fun X ↦ ⟨F.obj X.as⟩ := rfl
end PreservesFiniteProducts
end Cartesian
section Semimodule
variable {R : Type u} [Semiring R]
namespace SemimoduleCat
/-- Coordinate-free symmetric multicategory structure on `SemimoduleCat.{v} R` over any semiring
`R`, whose multimorphisms are `R`-multilinear maps `MultilinearMap R (fun i ↦ M i) N`. -/
instance instSymmetricMulticategory :
    SymmetricMulticategory.{v, max (v + 1) u} (SemimoduleCat.{v} R) where
  Multihom M N := MultilinearMap (RingHom.id R) (fun i ↦ (M i : Type v)) (N : Type v)
  id M := MultilinearMap.ofSubsingleton (RingHom.id R) M M PUnit.unit LinearMap.id
  reindex {_ _ _ _ M _} e θ :=
    { toFun := fun m ↦ θ (e.piCongrLeft (fun i ↦ (M i : Type v)) m)
      map_update_add' := fun m _ _ _ ↦ by
        let := e.symm.decidableEq; simp [Equiv.piCongrLeft, Function.piCongrLeft'_symm_update]
      map_update_smul' := fun m _ _ _ ↦ by
        let := e.symm.decidableEq; simp [Equiv.piCongrLeft, Function.piCongrLeft'_symm_update] }
  comp θ φ := θ.compMultilinearMap φ
  reindex_refl _ := MultilinearMap.ext fun _ ↦ rfl
  reindex_trans e₁ e₂ θ := MultilinearMap.ext fun m ↦
    congrFun (reindex_trans (C := Type v) e₁ e₂ θ.toFun) m
  comp_assoc θ φ ψ := MultilinearMap.ext fun m ↦ congrFun (SymmetricMulticategory.comp_assoc
    (C := Type v) θ.toFun (fun i ↦ (φ i).toFun) (fun i j ↦ (ψ i j).toFun)) m
  id_comp φ :=
    MultilinearMap.ext fun m ↦ congrFun (SymmetricMulticategory.id_comp (C := Type v) φ.toFun) m
  comp_id θ :=
    MultilinearMap.ext fun m ↦ congrFun (SymmetricMulticategory.comp_id (C := Type v) θ.toFun) m
  reindex_comp σ θ φ := MultilinearMap.ext fun m ↦
    congrFun (reindex_comp (C := Type v) σ θ.toFun (fun i ↦ (φ i).toFun)) m
  comp_reindex τ θ φ := MultilinearMap.ext fun m ↦
    congrFun (comp_reindex (C := Type v) τ θ.toFun (fun i ↦ (φ i).toFun)) m

/-- Evaluation of the unary identity multimorphism in `SemimoduleCat.{v} R`. -/
@[simp, grind =] lemma multihom_id_apply (M : SemimoduleCat.{v} R) (m : PUnit → M) :
    MultilinearMap.toFun (SymmetricMulticategory.id M) m = m PUnit.unit := rfl

/-- Evaluation of contravariant bijection reindexing in `SemimoduleCat.{v} R`. -/
@[simp, grind =] lemma multihom_reindex_apply {I I' : Type} [Finite I] [Finite I']
    {M : I → SemimoduleCat.{v} R} {N : SemimoduleCat.{v} R} (e : I' ≃ I) (θ : Multihom M N)
    (m : (i' : I') → M (e i')) : MultilinearMap.toFun (reindex e θ) m =
      MultilinearMap.toFun θ (e.piCongrLeft (fun i ↦ (M i : Type v)) m) := rfl

/-- Evaluation of simultaneous multilinear composition in `SemimoduleCat.{v} R`. -/
@[simp, grind =] lemma multihom_comp_apply {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)] {N : I → SemimoduleCat.{v} R} {P : SemimoduleCat.{v} R}
    {M : (i : I) → J i → SemimoduleCat.{v} R} (θ : Multihom N P)
    (φ : (i : I) → Multihom (M i) (N i)) (m : (p : Σ i, J i) → M p.1 p.2) :
    MultilinearMap.toFun (SymmetricMulticategory.comp θ φ) m =
      MultilinearMap.toFun θ fun i ↦ MultilinearMap.toFun (φ i) fun j ↦ m ⟨i, j⟩ := rfl
end SemimoduleCat
end Semimodule
section SemimoduleFunctors
variable (R : Type u) [Semiring R]
/-- Faithful forgetful multifunctor from `SemimoduleCat.{v} R` to `Type v`. -/
@[simps] def forgetMultilinear : Multifunctor (SemimoduleCat.{v} R) (Type v) :=
  { obj := fun M ↦ M, map := fun θ ↦ θ.toFun,
    map_id := fun _ ↦ rfl, map_reindex := fun _ _ ↦ rfl, map_comp := fun _ _ ↦ rfl }

/-- Object-map characterization of `forgetMultilinear R`. -/
lemma forgetMultilinear_def : (forgetMultilinear.{v, u} R).obj = SemimoduleCat.carrier := rfl

/-- The forgetful multifunctor `forgetMultilinear R` is injective on all multimorphism types. -/
theorem forgetMultilinear_map_injective {I : Type} [Finite I]
    {M : I → SemimoduleCat.{v} R} {N : SemimoduleCat.{v} R} :
    Function.Injective ((forgetMultilinear.{v, u} R).map (I := I) (X := M) (Y := N)) :=
  fun _ _ h ↦ MultilinearMap.ext (congrFun h)

/-- The underlying ordinary functor of `forgetMultilinear R` is faithful. -/
instance instFaithfulForgetMultilinearToFunctor :
    (forgetMultilinear.{v, u} R).toFunctor.Faithful := ⟨fun h ↦ forgetMultilinear_map_injective R h⟩

/-- Equivalence of categories `UnderlyingCat (SemimoduleCat.{v} R) ≌ SemimoduleCat.{v} R`. -/
@[simps! functor_obj inverse_obj]
def underlyingSemimoduleEquiv :
    UnderlyingCat (SemimoduleCat.{v} R) ≌ SemimoduleCat.{v} R where
  functor := { obj := fun M ↦ M.as, map_id := fun _ ↦ by ext; rfl,
               map_comp := fun _ _ ↦ by ext; rfl,
               map := fun {M N} f ↦ SemimoduleCat.homEquiv.symm
                 ((MultilinearMap.ofSubsingleton (RingHom.id R) M.as N.as PUnit.unit).symm f) }
  inverse := { obj := fun M ↦ ⟨M⟩, map_id := fun _ ↦ MultilinearMap.ext fun _ ↦ rfl,
               map_comp := fun _ _ ↦ MultilinearMap.ext fun _ ↦ rfl,
               map := fun {M N} g ↦ MultilinearMap.ofSubsingleton (RingHom.id R) M N PUnit.unit
                 (SemimoduleCat.homEquiv g) }
  unitIso := NatIso.ofComponents (fun M ↦ Iso.refl M) fun _ ↦ by simp
  counitIso := NatIso.ofComponents (fun M ↦ Iso.refl M) fun _ ↦ by simp
  functor_unitIso_comp _ := by ext; rfl

/-- Object-map characterization of the forward functor of `underlyingSemimoduleEquiv R`. -/
lemma underlyingSemimoduleEquiv_def :
    (underlyingSemimoduleEquiv.{v, u} R).functor.obj = UnderlyingCat.as := rfl

variable {R} in
/-- Evaluation of the forward functor of `underlyingSemimoduleEquiv R` on a unary multimorphism. -/
@[simp, grind =] lemma underlyingSemimoduleEquiv_functor_map_apply
    {M N : UnderlyingCat (SemimoduleCat.{v} R)} (f : M ⟶ N) (x : M.as) :
    (underlyingSemimoduleEquiv.{v, u} R).functor.map f x = MultilinearMap.toFun f fun _ ↦ x := rfl

variable {R} in
/-- Evaluation of the inverse functor of `underlyingSemimoduleEquiv R` on a linear morphism. -/
@[simp, grind =] lemma underlyingSemimoduleEquiv_inverse_map_apply
    {M N : SemimoduleCat.{v} R} (g : M ⟶ N) (m : PUnit → M) :
    MultilinearMap.toFun ((underlyingSemimoduleEquiv.{v, u} R).inverse.map g) m =
      g (m PUnit.unit) := rfl
end SemimoduleFunctors
/-- Integer multiplication `(m 0) * (m 1)` as a binary multimorphism on `SemimoduleCat.of ℤ ℤ`. -/
def intMulMultihom : Multihom (fun _ : Fin 2 ↦ SemimoduleCat.of ℤ ℤ) (SemimoduleCat.of ℤ ℤ) where
  toFun m := m 0 * m 1
  map_update_add' m i x y := by match i with | ⟨0, _⟩ => simp [add_mul] | ⟨1, _⟩ => simp [mul_add]
  map_update_smul' m i c x := by
    match i with | ⟨0, _⟩ => simp [mul_assoc] | ⟨1, _⟩ => simp [mul_left_comm]

/-- Evaluation of `intMulMultihom` on a pair of integers. -/
@[simp, grind =] lemma intMulMultihom_apply (m : Fin 2 → ℤ) :
    MultilinearMap.toFun intMulMultihom m = m 0 * m 1 := rfl

/-- Multiplication `(m 0) * (m 1)` on `ℤ` lifts to a binary multimorphism under
`forgetMultilinear ℤ`. -/
theorem exists_multihom_int_mul :
    ∃ θ : Multihom (fun _ : Fin 2 ↦ SemimoduleCat.of ℤ ℤ) (SemimoduleCat.of ℤ ℤ),
      (forgetMultilinear.{0, 0} ℤ).map θ = fun m : Fin 2 → ℤ ↦ m 0 * m 1 := ⟨intMulMultihom, rfl⟩

/-- The constant binary map `fun _ : Fin 2 → ℤ ↦ (1 : ℤ)` in `Type 0` does not lift to any binary
multimorphism on `SemimoduleCat.of ℤ ℤ` in the multilinear symmetric multicategory. -/
theorem not_exists_multihom_int_const_one :
    ¬ ∃ θ : Multihom (fun _ : Fin 2 ↦ SemimoduleCat.of ℤ ℤ) (SemimoduleCat.of ℤ ℤ),
      (forgetMultilinear.{0, 0} ℤ).map θ = fun _ : Fin 2 → ℤ ↦ (1 : ℤ) := by
  rintro ⟨θ, hθ⟩; let φ : MultilinearMap (RingHom.id ℤ) (fun _ : Fin 2 ↦ ℤ) ℤ := θ
  have : φ 0 = 0 := φ.map_coord_zero (0 : Fin 2) rfl
  have : φ 0 = 1 := congrFun hθ (fun _ ↦ (0 : ℤ)); omega

end CategoryTheory
