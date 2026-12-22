module

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import TauCeti.CategoryTheory.FiniteBijection

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Symmetric Operads, Symmetric-Sequence Realization, and Finite Products

This module develops single-colored coordinate-free symmetric operads in `Type v` indexed over
arbitrary finite input sets `{I : Type} [Finite I]`, their category of morphisms, their faithful and
conservative forgetful realization into symmetric sequences `TauCeti.FiniteBijection ⥤ Type v`,
their universal limits and canonical examples (initial identity operad, terminal commutative operad,
positive commutative suboperad, and Hadamard binary products), and strict pairwise non-isomorphism
witnesses across arities and nontrivial endomorphism operads.

## Main declarations

- `CategoryTheory.Operad`: coordinate-free symmetric operads with finite-set-indexed operations
  `Op I`, unary identity `unit`, contravariant bijection action `reindex`, and simultaneous
  composition `comp`.
- `CategoryTheory.Operad.reindexEquiv`, `CategoryTheory.Operad.arity`,
  `CategoryTheory.Operad.instMulActionPermOp`, `CategoryTheory.Operad.typeEnd`: reindexing
  equivalences, standard finite arities `O.Op (Fin n)`, right symmetric group action by
  `(Equiv.Perm I)ᵐᵒᵖ`, and set-theoretic endomorphism operad `(I → X) → X`.
- `CategoryTheory.Operad.Hom`, `CategoryTheory.Operad.instCategory`,
  `CategoryTheory.Operad.isoMk`, `CategoryTheory.Operad.isoOfBijective`: morphisms, category
  instance `Category.{max 1 v} Operad.{v}`, and componentwise isomorphism constructors.
- `CategoryTheory.Operad.toSymmetricSeq`, `CategoryTheory.Operad.toSymmetricSeqFunctor`,
  `CategoryTheory.Operad.Hom.ext_arity`, `CategoryTheory.Operad.isIso_iff_bijective_arity`,
  `CategoryTheory.Operad.instFaithfulToSymmetricSeqFunctor`,
  `CategoryTheory.Operad.instReflectsIsomorphismsToSymmetricSeqFunctor`: faithful and conservative
  forgetful functor `Operad.{v} ⥤ (TauCeti.FiniteBijection ⥤ Type v)`.
- `CategoryTheory.Operad.idOperad`, `CategoryTheory.Operad.isInitialIdOperad`,
  `CategoryTheory.Operad.comm`, `CategoryTheory.Operad.isTerminalComm`,
  `CategoryTheory.Operad.commPos`, `CategoryTheory.Operad.commPosInclusion`,
  `CategoryTheory.Operad.not_isIso_commPosInclusion`,
  `CategoryTheory.Operad.hadamard`, `CategoryTheory.Operad.hadamardIsLimit`,
  `CategoryTheory.Operad.not_nonempty_iso_idOperad_typeEnd`,
  `CategoryTheory.Operad.not_nonempty_iso_commPos_typeEnd`,
  `CategoryTheory.Operad.pairwise_not_nonempty_iso`: initial, terminal, positive commutative, and
  Hadamard product operads, yielding `HasInitial`, `HasTerminal`, `HasBinaryProducts`, and
  `HasFiniteProducts` on `Operad.{v}`, together with strict pairwise non-isomorphism witnesses.

## References

* Dylan Rupel, David I. Spivak, *The operad of temporal wiring diagrams: formalizing a graphical
  language for discrete-time processes*, arXiv:1307.6894 (2013) (source licensed under CC BY
  3.0).
-/

@[expose] public section

namespace CategoryTheory

universe v

/-- A single-colored symmetric operad in `Type v` indexed by arbitrary finite input sets `I : Type`
equipped with `[Finite I]`, unary identity `unit : Op PUnit`, contravariant reindexing along
bijections, and simultaneous composition over finite families. -/
structure Operad : Type (v + 1) where
  /-- Operations indexed by an arbitrary finite input set `I`. -/
  Op : (I : Type) → [Finite I] → Type v
  /-- The unary identity operation on `PUnit`. -/
  unit : Op PUnit
  /-- Contravariant reindexing of input slots along a bijection `e : I' ≃ I`. -/
  reindex : {I I' : Type} → [Finite I] → [Finite I'] → (I' ≃ I) → Op I → Op I'
  /-- Simultaneous operadic composition. -/
  comp : {I : Type} → [Finite I] → {J : I → Type} → [∀ i, Finite (J i)] →
    Op I → (∀ i, Op (J i)) → Op (Σ i, J i)
  /-- Reindexing along the identity bijection is the identity. -/
  reindex_refl : ∀ {I : Type} [Finite I] (θ : Op I), reindex (Equiv.refl I) θ = θ
  /-- Reindexing along a composite bijection composes contravariantly. -/
  reindex_trans : ∀ {I₁ I₂ I₃ : Type} [Finite I₁] [Finite I₂] [Finite I₃]
    (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) (θ : Op I₃),
    reindex (e₁.trans e₂) θ = reindex e₁ (reindex e₂ θ)
  /-- Associativity of simultaneous composition up to `Equiv.sigmaAssoc`. -/
  comp_assoc : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {K : ∀ i, J i → Type} [∀ i j, Finite (K i j)]
    (θ : Op I) (φ : ∀ i, Op (J i)) (ψ : ∀ i j, Op (K i j)),
    comp (comp θ φ) (fun p ↦ ψ p.1 p.2) =
      reindex (Equiv.sigmaAssoc K) (comp θ (fun i ↦ comp (φ i) (ψ i)))
  /-- Left unitality of simultaneous composition with `unit`. -/
  unit_comp : ∀ {J : Type} [Finite J] (φ : Op J),
    reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ J)).symm (comp unit (fun _ ↦ φ)) = φ
  /-- Right unitality of simultaneous composition with `unit`. -/
  comp_unit : ∀ {I : Type} [Finite I] (θ : Op I),
    reindex (Equiv.sigmaPUnit I).symm (comp θ (fun _ ↦ unit)) = θ
  /-- Outer equivariance of simultaneous composition. -/
  reindex_comp : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I)
    {J : I → Type} [∀ i, Finite (J i)] (θ : Op I) (φ : ∀ i, Op (J i)),
    comp (reindex σ θ) (fun i' ↦ φ (σ i')) =
      reindex (Equiv.sigmaCongrLeft σ) (comp θ φ)
  /-- Inner equivariance of simultaneous composition. -/
  comp_reindex : ∀ {I : Type} [Finite I]
    {J J' : I → Type} [∀ i, Finite (J i)] [∀ i, Finite (J' i)]
    (τ : ∀ i, J' i ≃ J i) (θ : Op I) (φ : ∀ i, Op (J i)),
    comp θ (fun i ↦ reindex (τ i) (φ i)) =
      reindex (Equiv.sigmaCongrRight τ) (comp θ φ)

attribute [simp, grind =] Operad.reindex_refl Operad.comp_unit
attribute [simp] Operad.unit_comp

namespace Operad

section BasicCalculus

/-- Reindexing along `e` followed by `e.symm` recovers the original operation. -/
@[simp, grind =]
theorem reindex_symm_reindex (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : O.Op I) :
    O.reindex e.symm (O.reindex e θ) = θ := by
  rw [← O.reindex_trans, Equiv.symm_trans_self, O.reindex_refl]

/-- Reindexing along `e.symm` followed by `e` recovers the original operation. -/
@[simp, grind =]
theorem reindex_reindex_symm (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : O.Op I') :
    O.reindex e (O.reindex e.symm θ) = θ :=
  O.reindex_symm_reindex e.symm θ

/-- Contravariant reindexing along a bijection `e : I' ≃ I` packaged as an equivalence
`O.Op I ≃ O.Op I'`. -/
def reindexEquiv (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) :
    O.Op I ≃ O.Op I' where
  toFun := O.reindex e
  invFun := O.reindex e.symm
  left_inv := O.reindex_symm_reindex e
  right_inv := O.reindex_reindex_symm e

/-- Unfolding definition of `reindexEquiv`. -/
lemma reindexEquiv_def (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) :
    O.reindexEquiv e =
      ⟨O.reindex e, O.reindex e.symm, O.reindex_symm_reindex e, O.reindex_reindex_symm e⟩ := rfl

/-- Applying `reindexEquiv e` evaluates to `O.reindex e`. -/
@[simp, grind =]
lemma reindexEquiv_apply (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : O.Op I) : O.reindexEquiv e θ = O.reindex e θ := rfl

/-- The inverse of `reindexEquiv e` is `reindexEquiv e.symm`. -/
@[simp, grind =]
lemma reindexEquiv_symm (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) :
    (O.reindexEquiv e).symm = O.reindexEquiv e.symm := rfl

/-- Reindexing equivalence along `Equiv.refl I` is the identity equivalence. -/
@[simp, grind =]
lemma reindexEquiv_refl (O : Operad.{v}) (I : Type) [Finite I] :
    O.reindexEquiv (Equiv.refl I) = Equiv.refl (O.Op I) := by
  ext θ; simp

/-- Contravariant functoriality of `reindexEquiv` under composition of bijections. -/
theorem reindexEquiv_trans (O : Operad.{v}) {I₁ I₂ I₃ : Type} [Finite I₁] [Finite I₂] [Finite I₃]
    (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) :
    O.reindexEquiv (e₁.trans e₂) = (O.reindexEquiv e₂).trans (O.reindexEquiv e₁) := by
  ext θ; exact O.reindex_trans e₁ e₂ θ

/-- Reindexing along any bijection of finite input sets is injective. -/
theorem reindex_injective (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) :
    Function.Injective (O.reindex e) :=
  (O.reindexEquiv e).injective

/-- Reindexing along any bijection of finite input sets is bijective. -/
theorem reindex_bijective (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) :
    Function.Bijective (O.reindex e) :=
  (O.reindexEquiv e).bijective

/-- Equivalence characterizing `O.reindex e θ = θ'` by moving `e` to the right-hand side. -/
lemma reindex_eq_iff (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I)
    {θ : O.Op I} {θ' : O.Op I'} :
    O.reindex e θ = θ' ↔ θ = O.reindex e.symm θ' :=
  ((O.reindexEquiv e).eq_symm_apply).symm

/-- Pointwise equality of bijections implies equality of reindexed operations. -/
lemma reindex_congr (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I']
    {e₁ e₂ : I' ≃ I} (h : ∀ x, e₁ x = e₂ x) (θ : O.Op I) :
    O.reindex e₁ θ = O.reindex e₂ θ := by
  rw [Equiv.ext h]

/-- Unflipped left unitality of simultaneous composition with `O.unit`. -/
theorem comp_unit_left (O : Operad.{v}) {J : Type} [Finite J] (φ : O.Op J) :
    O.comp O.unit (fun _ ↦ φ) =
      O.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ J)) φ := by
  have h := congrArg (O.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ J))) (O.unit_comp φ)
  rwa [O.reindex_reindex_symm] at h

/-- Unflipped right unitality of simultaneous composition with `O.unit`. -/
theorem comp_unit_right (O : Operad.{v}) {I : Type} [Finite I] (θ : O.Op I) :
    O.comp θ (fun _ ↦ O.unit) = O.reindex (Equiv.sigmaPUnit I) θ := by
  have h := congrArg (O.reindex (Equiv.sigmaPUnit I)) (O.comp_unit θ)
  rwa [O.reindex_reindex_symm] at h

/-- Combined outer and inner equivariance of simultaneous composition along `Equiv.sigmaCongr`. -/
theorem reindex_comp_reindex (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I)
    {J : I → Type} {J' : I' → Type} [∀ i, Finite (J i)] [∀ i', Finite (J' i')]
    (τ : ∀ i', J' i' ≃ J (σ i')) (θ : O.Op I) (φ : ∀ i, O.Op (J i)) :
    O.comp (O.reindex σ θ) (fun i' ↦ O.reindex (τ i') (φ (σ i'))) =
      O.reindex (Equiv.sigmaCongr σ τ) (O.comp θ φ) := by
  rw [O.comp_reindex, O.reindex_comp, ← O.reindex_trans]; rfl

/-- Standard `n`-ary operations of `O`, defined on the canonical finite set `Fin n`. -/
abbrev arity (O : Operad.{v}) (n : ℕ) : Type v := O.Op (Fin n)

/-- Unfolding definition of `Operad.arity`. -/
lemma arity_def (O : Operad.{v}) (n : ℕ) : O.arity n = O.Op (Fin n) := rfl

/-- Right scalar multiplication of `(Equiv.Perm I)ᵐᵒᵖ` on `O.Op I` via contravariant reindexing. -/
instance instSMulPermOp (O : Operad.{v}) {I : Type} [Finite I] :
    SMul (Equiv.Perm I)ᵐᵒᵖ (O.Op I) where
  smul s θ := O.reindex s.unop θ

/-- Definition of the `(Equiv.Perm I)ᵐᵒᵖ`-action on `O.Op I`. -/
lemma smul_def (O : Operad.{v}) {I : Type} [Finite I] (s : (Equiv.Perm I)ᵐᵒᵖ) (θ : O.Op I) :
    s • θ = O.reindex s.unop θ := rfl

/-- Action of `MulOpposite.op σ` on `O.Op I` is reindexing along `σ`. -/
@[simp, grind =]
lemma op_smul_eq_reindex (O : Operad.{v}) {I : Type} [Finite I] (σ : Equiv.Perm I) (θ : O.Op I) :
    MulOpposite.op σ • θ = O.reindex σ θ := rfl

/-- Right symmetric group action `MulAction (Equiv.Perm I)ᵐᵒᵖ (O.Op I)` induced by `O.reindex`,
specializing on `I = Fin n` to the right `Equiv.Perm (Fin n)`-action on `O.arity n`. -/
instance instMulActionPermOp (O : Operad.{v}) {I : Type} [Finite I] :
    MulAction (Equiv.Perm I)ᵐᵒᵖ (O.Op I) where
  one_smul θ := O.reindex_refl θ
  mul_smul s₁ s₂ θ := O.reindex_trans s₁.unop s₂.unop θ

/-- The endomorphism symmetric operad on a type `X : Type v`, whose `I`-ary operations are
functions `(I → X) → X`. -/
def typeEnd (X : Type v) : Operad.{v} where
  Op I := (I → X) → X
  unit x := x PUnit.unit
  reindex e θ x := θ (x ∘ e.symm)
  comp θ φ x := θ (fun i ↦ φ i (fun j ↦ x ⟨i, j⟩))
  reindex_refl _ := rfl
  reindex_trans _ _ _ := rfl
  comp_assoc _ _ _ := rfl
  unit_comp _ := rfl
  comp_unit _ := rfl
  reindex_comp := fun {_ _ _ _} σ {_ _} θ φ ↦ funext fun x ↦ congrArg θ <| funext fun i ↦ by
    obtain ⟨i', rfl⟩ := σ.surjective i
    change (fun i'' ↦ φ (σ i'') (fun j ↦ x ⟨i'', j⟩)) (σ.symm (σ i')) =
      φ (σ i') (fun j ↦ x ((Equiv.sigmaCongrLeft σ).symm ⟨σ i', j⟩))
    rw [σ.symm_apply_apply]
    exact congrArg (φ (σ i')) (funext fun j ↦
      congrArg x ((Equiv.sigmaCongrLeft σ).injective (by simp)).symm)
  comp_reindex _ _ _ := rfl

/-- Unfolding of the operation types of `typeEnd X`. -/
lemma typeEnd_op (X : Type v) (I : Type) [Finite I] :
    (typeEnd X).Op I = ((I → X) → X) := rfl

/-- Evaluation of the unit operation of `typeEnd X`. -/
@[simp, grind =]
lemma typeEnd_unit_apply (X : Type v) (x : PUnit → X) :
    (typeEnd X).unit x = x PUnit.unit := rfl

/-- Evaluation of reindexing in `typeEnd X`. -/
@[simp, grind =]
lemma typeEnd_reindex_apply (X : Type v) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : (typeEnd X).Op I) (x : I' → X) :
    (typeEnd X).reindex e θ x = θ (x ∘ e.symm) := rfl

/-- Evaluation of simultaneous composition in `typeEnd X`. -/
@[simp, grind =]
lemma typeEnd_comp_apply (X : Type v) {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (θ : (typeEnd X).Op I) (φ : ∀ i, (typeEnd X).Op (J i)) (x : (Σ i, J i) → X) :
    (typeEnd X).comp θ φ x = θ (fun i ↦ φ i (fun j ↦ x ⟨i, j⟩)) := rfl

end BasicCalculus

section Category

/-- Morphisms of symmetric operads, preserving `unit`, `reindex`, and `comp` across all finite
input sets. -/
@[ext]
structure Hom (O₁ O₂ : Operad.{v}) : Type (max 1 v) where
  /-- Component maps across all finite index sets. -/
  app : {I : Type} → [Finite I] → O₁.Op I → O₂.Op I
  /-- Preservation of the operadic unit. -/
  map_unit : app O₁.unit = O₂.unit
  /-- Equivariance under bijection reindexing. -/
  map_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (θ : O₁.Op I),
    app (O₁.reindex e θ) = O₂.reindex e (app θ)
  /-- Preservation of simultaneous operadic composition. -/
  map_comp : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (θ : O₁.Op I) (φ : ∀ i, O₁.Op (J i)),
    app (O₁.comp θ φ) = O₂.comp (app θ) (fun i ↦ app (φ i))

attribute [simp, grind =] Hom.map_unit Hom.map_reindex Hom.map_comp

/-- Category structure on `Operad.{v}` with componentwise identity and composition of operad
morphisms. -/
instance instCategory : Category.{max 1 v} Operad.{v} where
  Hom := Hom
  id _ :=
    { app := fun θ ↦ θ
      map_unit := rfl
      map_reindex := fun _ _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  comp f g :=
    { app := fun θ ↦ g.app (f.app θ)
      map_unit := by simp
      map_reindex := fun _ _ ↦ by simp
      map_comp := fun _ _ ↦ by simp }

/-- Extensionality for operad morphisms by equality on all finite index sets. -/
@[ext]
lemma hom_ext {O₁ O₂ : Operad.{v}} {f g : O₁ ⟶ O₂}
    (h : ∀ {I : Type} [Finite I] (θ : O₁.Op I), f.app θ = g.app θ) : f = g :=
  Hom.ext (funext fun _ ↦ funext fun _ ↦ funext fun θ ↦ h θ)

/-- Component evaluation of the identity operad morphism `𝟙 O`. -/
@[simp, grind =]
lemma id_app (O : Operad.{v}) {I : Type} [Finite I] (θ : O.Op I) :
    Hom.app (𝟙 O) θ = θ := rfl

/-- Component evaluation of a composite of operad morphisms `f ≫ g`. -/
@[simp, grind =]
lemma comp_app {O₁ O₂ O₃ : Operad.{v}} (f : O₁ ⟶ O₂) (g : O₂ ⟶ O₃)
    {I : Type} [Finite I] (θ : O₁.Op I) :
    (f ≫ g).app θ = g.app (f.app θ) := rfl

/-- Operad morphisms are equivariant for the right `(Equiv.Perm I)ᵐᵒᵖ`-action. -/
@[simp, grind =]
lemma Hom.map_smul {O₁ O₂ : Operad.{v}} (f : O₁ ⟶ O₂) {I : Type} [Finite I]
    (s : (Equiv.Perm I)ᵐᵒᵖ) (θ : O₁.Op I) :
    f.app (s • θ) = s • f.app θ :=
  f.map_reindex s.unop θ

/-- Construct an isomorphism `O₁ ≅ O₂` in `Operad.{v}` from componentwise equivalences
`e : O₁.Op I ≃ O₂.Op I` compatible with `unit`, `reindex`, and `comp`. -/
def isoMk {O₁ O₂ : Operad.{v}}
    (e : ∀ {I : Type} [Finite I], O₁.Op I ≃ O₂.Op I)
    (map_unit : e O₁.unit = O₂.unit)
    (map_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (θ : O₁.Op I),
      e (O₁.reindex σ θ) = O₂.reindex σ (e θ))
    (map_comp : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
      (θ : O₁.Op I) (φ : ∀ i, O₁.Op (J i)),
      e (O₁.comp θ φ) = O₂.comp (e θ) (fun i ↦ e (φ i))) : O₁ ≅ O₂ where
  hom :=
    { app := fun θ ↦ e θ
      map_unit := map_unit
      map_reindex := map_reindex
      map_comp := map_comp }
  inv :=
    { app := fun θ ↦ e.symm θ
      map_unit := e.injective (by simp [map_unit])
      map_reindex := fun σ θ ↦ e.injective (by simp [map_reindex])
      map_comp := fun θ φ ↦ e.injective (by simp [map_comp]) }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- Forward component evaluation of `isoMk`. -/
@[simp, grind =]
lemma isoMk_hom_app {O₁ O₂ : Operad.{v}}
    (e : ∀ {I : Type} [Finite I], O₁.Op I ≃ O₂.Op I) (hu : e O₁.unit = O₂.unit)
    (hr : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (θ : O₁.Op I),
      e (O₁.reindex σ θ) = O₂.reindex σ (e θ))
    (hc : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
      (θ : O₁.Op I) (φ : ∀ i, O₁.Op (J i)), e (O₁.comp θ φ) = O₂.comp (e θ) (fun i ↦ e (φ i)))
    {I : Type} [Finite I] (θ : O₁.Op I) :
    (isoMk e hu hr hc).hom.app θ = e θ := rfl

/-- Inverse component evaluation of `isoMk`. -/
@[simp, grind =]
lemma isoMk_inv_app {O₁ O₂ : Operad.{v}}
    (e : ∀ {I : Type} [Finite I], O₁.Op I ≃ O₂.Op I) (hu : e O₁.unit = O₂.unit)
    (hr : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (θ : O₁.Op I),
      e (O₁.reindex σ θ) = O₂.reindex σ (e θ))
    (hc : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
      (θ : O₁.Op I) (φ : ∀ i, O₁.Op (J i)), e (O₁.comp θ φ) = O₂.comp (e θ) (fun i ↦ e (φ i)))
    {I : Type} [Finite I] (θ : O₂.Op I) :
    (isoMk e hu hr hc).inv.app θ = e.symm θ := rfl

/-- Promote a morphism `f : O₁ ⟶ O₂` whose component maps are bijective on all finite index sets
to an isomorphism `O₁ ≅ O₂`. -/
noncomputable def isoOfBijective {O₁ O₂ : Operad.{v}} (f : O₁ ⟶ O₂)
    (hf : ∀ (I : Type) [Finite I], Function.Bijective (f.app (I := I))) : O₁ ≅ O₂ :=
  isoMk (fun {I} [_] ↦ Equiv.ofBijective (f.app (I := I)) (hf I))
    f.map_unit f.map_reindex f.map_comp

/-- The forward morphism of `isoOfBijective f hf` is `f`. -/
@[simp, grind =]
lemma isoOfBijective_hom {O₁ O₂ : Operad.{v}} (f : O₁ ⟶ O₂)
    (hf : ∀ (I : Type) [Finite I], Function.Bijective (f.app (I := I))) :
    (isoOfBijective f hf).hom = f := rfl

end Category

section SymmetricSequence

/-- Underlying symmetric sequence `TauCeti.FiniteBijection ⥤ Type v` of an operad `O`, sending
`n` to `O.Op (Fin n.len)` and `f : n ⟶ m` to `O.reindex f.toEquiv.symm`. -/
def toSymmetricSeq (O : Operad.{v}) : TauCeti.FiniteBijection ⥤ Type v where
  obj n := O.Op (Fin n.len)
  map f := ↾O.reindex f.toEquiv.symm
  map_id _ := by ext θ; exact O.reindex_refl θ
  map_comp f g := by ext θ; exact O.reindex_trans g.toEquiv.symm f.toEquiv.symm θ

/-- Unfolding definition of `toSymmetricSeq`. -/
lemma toSymmetricSeq_def (O : Operad.{v}) :
    O.toSymmetricSeq =
      { obj := fun n ↦ O.Op (Fin n.len)
        map := fun f ↦ ↾O.reindex f.toEquiv.symm
        map_id := O.toSymmetricSeq.map_id
        map_comp := O.toSymmetricSeq.map_comp } := rfl

/-- Object evaluation of `O.toSymmetricSeq` at a finite bijection object `n`. -/
@[simp, grind =]
lemma toSymmetricSeq_obj (O : Operad.{v}) (n : TauCeti.FiniteBijection) :
    O.toSymmetricSeq.obj n = O.Op (Fin n.len) := rfl

/-- Morphism evaluation of `O.toSymmetricSeq` on a bijection `f : n ⟶ m`. -/
@[simp, grind =]
lemma toSymmetricSeq_map_apply (O : Operad.{v}) {n m : TauCeti.FiniteBijection}
    (f : n ⟶ m) (θ : O.Op (Fin n.len)) :
    (dsimp% O.toSymmetricSeq.map f θ) = O.reindex f.toEquiv.symm θ := rfl

/-- Forgetful functor `Operad.{v} ⥤ (TauCeti.FiniteBijection ⥤ Type v)` realizing every operad and
operad morphism on standard finite arities. -/
def toSymmetricSeqFunctor : Operad.{v} ⥤ (TauCeti.FiniteBijection ⥤ Type v) where
  obj O := O.toSymmetricSeq
  map φ :=
    { app := fun n ↦ ↾φ.app (I := Fin n.len)
      naturality := fun _ _ f ↦ by ext θ; exact φ.map_reindex f.toEquiv.symm θ }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Unfolding definition of `toSymmetricSeqFunctor`. -/
lemma toSymmetricSeqFunctor_def :
    toSymmetricSeqFunctor.{v} =
      { obj := toSymmetricSeq
        map := toSymmetricSeqFunctor.map
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } := rfl

/-- Object evaluation of `toSymmetricSeqFunctor`. -/
@[simp, grind =]
lemma toSymmetricSeqFunctor_obj (O : Operad.{v}) :
    toSymmetricSeqFunctor.obj O = O.toSymmetricSeq := rfl

/-- Component evaluation of `toSymmetricSeqFunctor.map φ` on standard finite arities. -/
@[simp, grind =]
lemma toSymmetricSeqFunctor_map_app_apply {O₁ O₂ : Operad.{v}} (φ : O₁ ⟶ O₂)
    (n : TauCeti.FiniteBijection) (θ : O₁.Op (Fin n.len)) :
    (dsimp% (toSymmetricSeqFunctor.map φ).app n θ) = φ.app θ := rfl

/-- Two operad morphisms agree on all finite index sets as soon as they agree on standard finite
sets `Fin n` for all `n : ℕ`. -/
theorem Hom.ext_arity {O₁ O₂ : Operad.{v}} {f g : O₁ ⟶ O₂}
    (h : ∀ n : ℕ, f.app (I := Fin n) = g.app (I := Fin n)) : f = g := by
  ext I _ θ
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  calc
    f.app θ = O₂.reindex e (f.app (O₁.reindex e.symm θ)) := by
      rw [← f.map_reindex, O₁.reindex_reindex_symm]
    _ = O₂.reindex e (g.app (O₁.reindex e.symm θ)) := by rw [h (Nat.card I)]
    _ = g.app θ := by rw [← g.map_reindex, O₁.reindex_reindex_symm]

/-- The forgetful functor from symmetric operads to symmetric sequences is faithful. -/
instance instFaithfulToSymmetricSeqFunctor : (toSymmetricSeqFunctor.{v}).Faithful where
  map_injective h := Hom.ext_arity fun n ↦ funext fun θ ↦
    types_congr_hom (NatTrans.congr_app h (TauCeti.FiniteBijection.mk n)) θ

/-- An operad morphism whose standard arity components are injective is a monomorphism. -/
theorem mono_of_injective_arity {O₁ O₂ : Operad.{v}} (f : O₁ ⟶ O₂)
    (hf : ∀ n : ℕ, Function.Injective (f.app (I := Fin n))) : Mono f where
  right_cancellation _ _ hgh := Hom.ext_arity fun n ↦ funext fun θ ↦
    hf n (congrArg (fun k ↦ k.app θ) hgh)

/-- Bijectivity of `f.app` on all `Fin n` implies bijectivity on every finite index set `I`. -/
theorem bijective_app_of_bijective_arity {O₁ O₂ : Operad.{v}} (f : O₁ ⟶ O₂)
    (h : ∀ n : ℕ, Function.Bijective (f.app (I := Fin n)))
    (I : Type) [Finite I] : Function.Bijective (f.app (I := I)) := by
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  have heq : f.app (I := I) =
      O₂.reindexEquiv e ∘ f.app (I := Fin (Nat.card I)) ∘ O₁.reindexEquiv e.symm := by
    funext θ; change f.app θ = O₂.reindex e (f.app (O₁.reindex e.symm θ))
    rw [← f.map_reindex, O₁.reindex_reindex_symm]
  rw [heq]
  exact (O₂.reindexEquiv e).bijective.comp
    ((h (Nat.card I)).comp (O₁.reindexEquiv e.symm).bijective)

/-- An operad morphism is an isomorphism if and only if its components on `Fin n` are bijective
for all `n : ℕ`. -/
theorem isIso_iff_bijective_arity {O₁ O₂ : Operad.{v}} (f : O₁ ⟶ O₂) :
    IsIso f ↔ ∀ n : ℕ, Function.Bijective (f.app (I := Fin n)) := by
  constructor
  · intro hf n
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(inv f).app y, congrArg (fun k ↦ k.app y)
      (IsIso.inv_hom_id f)⟩⟩
    have h1 := congrArg (fun k ↦ k.app x) (IsIso.hom_inv_id f)
    have h2 := congrArg (fun k ↦ k.app y) (IsIso.hom_inv_id f)
    dsimp only [comp_app, id_app] at h1 h2
    rw [← h1, ← h2, hxy]
  · intro h
    rw [← isoOfBijective_hom f (bijective_app_of_bijective_arity f h)]
    infer_instance

/-- An operad morphism is an isomorphism if and only if its components are bijective on all finite
index sets. -/
theorem isIso_iff_bijective_app {O₁ O₂ : Operad.{v}} (f : O₁ ⟶ O₂) :
    IsIso f ↔ ∀ (I : Type) [Finite I], Function.Bijective (f.app (I := I)) :=
  ⟨fun hf I _ ↦ bijective_app_of_bijective_arity f ((isIso_iff_bijective_arity f).mp hf) I,
    fun h ↦ (isIso_iff_bijective_arity f).mpr fun n ↦ h (Fin n)⟩

/-- Conservativity of `toSymmetricSeqFunctor`: a morphism of operads whose underlying map of
symmetric sequences is an isomorphism is itself an isomorphism of operads. -/
instance instReflectsIsomorphismsToSymmetricSeqFunctor :
    (toSymmetricSeqFunctor.{v}).ReflectsIsomorphisms where
  reflects f _ := (isIso_iff_bijective_arity f).mpr fun n ↦
    (isIso_iff_bijective ((toSymmetricSeqFunctor.map f).app (TauCeti.FiniteBijection.mk n))).mp
      (NatIso.isIso_app_of_isIso (toSymmetricSeqFunctor.map f) (TauCeti.FiniteBijection.mk n))

end SymmetricSequence

section LimitsAndExamples

/-- The initial (unit) operad `idOperad`, supported exclusively in unary arity via
`ULift.{v} (I ≃ PUnit)`. -/
def idOperad : Operad.{v} where
  Op I := ULift.{v} (I ≃ PUnit)
  unit := ULift.up (Equiv.refl PUnit)
  reindex e θ := ULift.up (e.trans θ.down)
  comp {I} _ {_} _ θ φ := ULift.up
    (((Equiv.sigmaCongrRight fun i ↦ (φ i).down).trans (Equiv.sigmaPUnit I)).trans θ.down)
  reindex_refl _ := Subsingleton.elim _ _
  reindex_trans _ _ _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := Subsingleton.elim _ _
  unit_comp _ := Subsingleton.elim _ _
  comp_unit _ := Subsingleton.elim _ _
  reindex_comp := fun {_ _ _ _} _ {_ _} _ _ ↦ Subsingleton.elim _ _
  comp_reindex _ _ _ := Subsingleton.elim _ _

/-- Unfolding of the operation types of `idOperad`. -/
lemma idOperad_op (I : Type) [Finite I] : idOperad.{v}.Op I = ULift.{v, 0} (I ≃ PUnit.{1}) := rfl

/-- Every operation type `idOperad.Op I` is a subsingleton. -/
instance instSubsingletonIdOperadOp (I : Type) [Finite I] : Subsingleton (idOperad.{v}.Op I) :=
  inferInstanceAs (Subsingleton (ULift.{v, 0} (I ≃ PUnit.{1})))

/-- The unit operation of `idOperad` is `ULift.up (Equiv.refl PUnit)`. -/
@[simp, grind =]
lemma idOperad_unit : idOperad.{v}.unit = ULift.up (Equiv.refl PUnit) := rfl

/-- Reindexing in `idOperad` precomposes the singleton bijection witness. -/
@[simp, grind =]
lemma idOperad_reindex {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I)
    (θ : idOperad.{v}.Op I) : idOperad.{v}.reindex e θ = ULift.up (e.trans θ.down) := rfl

/-- Simultaneous composition in `idOperad` combines the singleton bijection witnesses. -/
@[simp, grind =]
lemma idOperad_comp {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (θ : idOperad.{v}.Op I) (φ : ∀ i, idOperad.{v}.Op (J i)) :
    idOperad.{v}.comp θ φ = ULift.up
      (((Equiv.sigmaCongrRight fun i ↦ (φ i).down).trans (Equiv.sigmaPUnit I)).trans θ.down) := rfl

/-- Canonical operad morphism from `idOperad` into any operad `O`, sending a witness `e : I ≃ PUnit`
to `O.reindex e O.unit`. -/
def idOperadTo (O : Operad.{v}) : idOperad.{v} ⟶ O where
  app θ := O.reindex θ.down O.unit
  map_unit := O.reindex_refl O.unit
  map_reindex e θ := O.reindex_trans e θ.down O.unit
  map_comp θ φ := by
    rw [O.comp_reindex (fun i ↦ (φ i).down), O.comp_unit_right, ← O.reindex_trans,
      ← O.reindex_trans]; rfl

/-- Evaluation of the canonical morphism `idOperadTo O` on an operation of `idOperad`. -/
@[simp, grind =]
lemma idOperadTo_app (O : Operad.{v}) {I : Type} [Finite I] (θ : idOperad.{v}.Op I) :
    (idOperadTo O).app θ = O.reindex θ.down O.unit := rfl

/-- Any two operad morphisms out of `idOperad` are equal. -/
lemma hom_ext_idOperad {O : Operad.{v}} (f g : idOperad.{v} ⟶ O) : f = g := by
  ext I _ θ
  have hθ : θ = idOperad.{v}.reindex θ.down idOperad.{v}.unit := Subsingleton.elim _ _
  calc
    f.app θ = f.app (idOperad.{v}.reindex θ.down idOperad.{v}.unit) := congrArg f.app hθ
    _ = O.reindex θ.down O.unit := by rw [f.map_reindex, f.map_unit]
    _ = g.app (idOperad.{v}.reindex θ.down idOperad.{v}.unit) := by rw [g.map_reindex, g.map_unit]
    _ = g.app θ := congrArg g.app hθ.symm

/-- Universal initiality witness for `Operad.idOperad`. -/
def isInitialIdOperad : Limits.IsInitial idOperad.{v} :=
  Limits.IsInitial.ofUniqueHom idOperadTo fun _ f ↦ hom_ext_idOperad f _

/-- The category `Operad.{v}` has an initial object. -/
instance instHasInitial : Limits.HasInitial Operad.{v} :=
  Limits.IsInitial.hasInitial isInitialIdOperad

/-- The terminal (commutative) operad `comm`, having a unique operation `PUnit.unit` in every
finite arity (including `I = Fin 0`). -/
def comm : Operad.{v} where
  Op _ := PUnit.{v + 1}
  unit := PUnit.unit
  reindex _ _ := PUnit.unit
  comp _ _ := PUnit.unit
  reindex_refl _ := rfl
  reindex_trans _ _ _ := rfl
  comp_assoc _ _ _ := rfl
  unit_comp _ := rfl
  comp_unit _ := rfl
  reindex_comp := fun {_ _ _ _} _ {_ _} _ _ ↦ rfl
  comp_reindex _ _ _ := rfl

/-- Unfolding of the operation types of `comm`. -/
lemma comm_op (I : Type) [Finite I] : comm.{v}.Op I = PUnit.{v + 1} := rfl

/-- Every operation type `comm.Op I` has a unique element. -/
instance instUniqueCommOp (I : Type) [Finite I] : Unique (comm.{v}.Op I) :=
  inferInstanceAs (Unique PUnit.{v + 1})

/-- The unit operation of `comm` is `PUnit.unit`. -/
@[simp, grind =]
lemma comm_unit : comm.{v}.unit = PUnit.unit := rfl

/-- Reindexing any operation of `comm` returns `PUnit.unit`. -/
@[simp, grind =]
lemma comm_reindex {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (θ : comm.{v}.Op I) :
    comm.{v}.reindex e θ = PUnit.unit := rfl

/-- Simultaneous composition in `comm` returns `PUnit.unit`. -/
@[simp, grind =]
lemma comm_comp {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (θ : comm.{v}.Op I) (φ : ∀ i, comm.{v}.Op (J i)) : comm.{v}.comp θ φ = PUnit.unit := rfl

/-- Canonical operad morphism from any operad `O` to the terminal operad `comm`. -/
def toComm (O : Operad.{v}) : O ⟶ comm.{v} where
  app _ := PUnit.unit
  map_unit := rfl
  map_reindex _ _ := rfl
  map_comp _ _ := rfl

/-- Evaluation of the unique morphism `toComm O` into `comm`. -/
@[simp, grind =]
lemma toComm_app (O : Operad.{v}) {I : Type} [Finite I] (θ : O.Op I) :
    (toComm O).app θ = PUnit.unit := rfl

/-- Any two operad morphisms into `comm` are equal. -/
lemma hom_ext_comm {O : Operad.{v}} (f g : O ⟶ comm.{v}) : f = g := by
  ext; exact Subsingleton.elim _ _

/-- Universal terminality witness for `Operad.comm`. -/
def isTerminalComm : Limits.IsTerminal comm.{v} :=
  Limits.IsTerminal.ofUniqueHom toComm fun _ f ↦ hom_ext_comm f _

/-- The category `Operad.{v}` has a terminal object. -/
instance instHasTerminal : Limits.HasTerminal Operad.{v} :=
  Limits.IsTerminal.hasTerminal isTerminalComm

/-- The positive (non-unital) commutative operad `commPos`, having a single operation on each
nonempty finite input set and empty arity zero. -/
def commPos : Operad.{v} where
  Op I := ULift.{v} (PLift (Nonempty I))
  unit := ULift.up (PLift.up ⟨PUnit.unit⟩)
  reindex e θ := ULift.up (PLift.up (θ.down.down.map e.symm))
  comp θ φ := ULift.up (PLift.up
    (let ⟨i⟩ := θ.down.down; let ⟨j⟩ := (φ i).down.down; ⟨⟨i, j⟩⟩))
  reindex_refl _ := rfl
  reindex_trans _ _ _ := rfl
  comp_assoc _ _ _ := rfl
  unit_comp _ := rfl
  comp_unit _ := rfl
  reindex_comp := fun {_ _ _ _} _ {_ _} _ _ ↦ rfl
  comp_reindex _ _ _ := rfl

/-- Unfolding of the operation types of `commPos`. -/
lemma commPos_op (I : Type) [Finite I] :
    commPos.{v}.Op I = ULift.{v, 0} (PLift (Nonempty I)) := rfl

/-- Every operation type `commPos.Op I` is a subsingleton. -/
instance instSubsingletonCommPosOp (I : Type) [Finite I] : Subsingleton (commPos.{v}.Op I) :=
  inferInstanceAs (Subsingleton (ULift.{v, 0} (PLift (Nonempty I))))

/-- The unit operation of `commPos`. -/
@[simp, grind =]
lemma commPos_unit : commPos.{v}.unit = ULift.up (PLift.up ⟨PUnit.unit⟩) := rfl

/-- Reindexing in `commPos` transports the nonemptiness witness along `e.symm`. -/
@[simp, grind =]
lemma commPos_reindex {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I)
    (θ : commPos.{v}.Op I) :
    commPos.{v}.reindex e θ = ULift.up (PLift.up (θ.down.down.map e.symm)) := rfl

/-- Simultaneous composition in `commPos` combines nonemptiness witnesses on the sigma type. -/
@[simp, grind =]
lemma commPos_comp {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (θ : commPos.{v}.Op I) (φ : ∀ i, commPos.{v}.Op (J i)) :
    commPos.{v}.comp θ φ = ULift.up (PLift.up
      (let ⟨i⟩ := θ.down.down; let ⟨j⟩ := (φ i).down.down; ⟨⟨i, j⟩⟩)) := rfl

/-- Canonical faithful operad inclusion `commPos ⟶ comm`. -/
def commPosInclusion : commPos.{v} ⟶ comm.{v} := toComm commPos.{v}

/-- Evaluation of `commPosInclusion` on an operation of `commPos`. -/
@[simp, grind =]
lemma commPosInclusion_app {I : Type} [Finite I] (θ : commPos.{v}.Op I) :
    commPosInclusion.app θ = PUnit.unit := rfl

/-- The canonical inclusion `commPosInclusion : commPos ⟶ comm` is a monomorphism in
`Operad.{v}`. -/
instance instMonoCommPosInclusion : Mono commPosInclusion.{v} :=
  mono_of_injective_arity _ fun _ ↦ Function.injective_of_subsingleton _

/-- The canonical inclusion `commPosInclusion : commPos ⟶ comm` is not an isomorphism in
`Operad.{v}` because `commPos` is empty in arity `0` while `comm` is inhabited. -/
theorem not_isIso_commPosInclusion : ¬ IsIso commPosInclusion.{v} := fun h ↦ by
  rcases ((inv commPosInclusion.{v}).app (I := Fin 0) PUnit.unit).down.down with ⟨i⟩
  exact Fin.elim0 i

/-- Pointwise (Hadamard) product of two symmetric operads `O₁` and `O₂`. -/
def hadamard (O₁ O₂ : Operad.{v}) : Operad.{v} where
  Op I := O₁.Op I × O₂.Op I
  unit := (O₁.unit, O₂.unit)
  reindex e θ := (O₁.reindex e θ.1, O₂.reindex e θ.2)
  comp θ φ := (O₁.comp θ.1 (fun i ↦ (φ i).1), O₂.comp θ.2 (fun i ↦ (φ i).2))
  reindex_refl θ := Prod.ext (O₁.reindex_refl θ.1) (O₂.reindex_refl θ.2)
  reindex_trans e₁ e₂ θ := Prod.ext (O₁.reindex_trans e₁ e₂ θ.1) (O₂.reindex_trans e₁ e₂ θ.2)
  comp_assoc θ φ ψ := Prod.ext
    (O₁.comp_assoc θ.1 (fun i ↦ (φ i).1) (fun i j ↦ (ψ i j).1))
    (O₂.comp_assoc θ.2 (fun i ↦ (φ i).2) (fun i j ↦ (ψ i j).2))
  unit_comp φ := Prod.ext (O₁.unit_comp φ.1) (O₂.unit_comp φ.2)
  comp_unit θ := Prod.ext (O₁.comp_unit θ.1) (O₂.comp_unit θ.2)
  reindex_comp := fun {_ _ _ _} σ {_ _} θ φ ↦ Prod.ext
    (O₁.reindex_comp σ θ.1 (fun i ↦ (φ i).1))
    (O₂.reindex_comp σ θ.2 (fun i ↦ (φ i).2))
  comp_reindex τ θ φ := Prod.ext
    (O₁.comp_reindex τ θ.1 (fun i ↦ (φ i).1))
    (O₂.comp_reindex τ θ.2 (fun i ↦ (φ i).2))

/-- Unfolding of the operation types of `hadamard O₁ O₂`. -/
lemma hadamard_op (O₁ O₂ : Operad.{v}) (I : Type) [Finite I] :
    (hadamard O₁ O₂).Op I = (O₁.Op I × O₂.Op I) := rfl

/-- The unit operation of `hadamard O₁ O₂` is `(O₁.unit, O₂.unit)`. -/
@[simp, grind =]
lemma hadamard_unit (O₁ O₂ : Operad.{v}) :
    (hadamard O₁ O₂).unit = (O₁.unit, O₂.unit) := rfl

/-- Reindexing in `hadamard O₁ O₂` acts componentwise. -/
@[simp, grind =]
lemma hadamard_reindex (O₁ O₂ : Operad.{v}) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : (hadamard O₁ O₂).Op I) :
    (hadamard O₁ O₂).reindex e θ = (O₁.reindex e θ.1, O₂.reindex e θ.2) := rfl

/-- Simultaneous composition in `hadamard O₁ O₂` acts componentwise. -/
@[simp, grind =]
lemma hadamard_comp (O₁ O₂ : Operad.{v}) {I : Type} [Finite I] {J : I → Type}
    [∀ i, Finite (J i)] (θ : (hadamard O₁ O₂).Op I) (φ : ∀ i, (hadamard O₁ O₂).Op (J i)) :
    (hadamard O₁ O₂).comp θ φ =
      (O₁.comp θ.1 (fun i ↦ (φ i).1), O₂.comp θ.2 (fun i ↦ (φ i).2)) := rfl

/-- First projection morphism `hadamard O₁ O₂ ⟶ O₁`. -/
def hadamardFst (O₁ O₂ : Operad.{v}) : hadamard O₁ O₂ ⟶ O₁ where
  app θ := θ.1
  map_unit := rfl
  map_reindex _ _ := rfl
  map_comp _ _ := rfl

/-- Evaluation of the first Hadamard projection `hadamardFst O₁ O₂`. -/
@[simp, grind =]
lemma hadamardFst_app (O₁ O₂ : Operad.{v}) {I : Type} [Finite I]
    (θ : (hadamard O₁ O₂).Op I) : (hadamardFst O₁ O₂).app θ = θ.1 := rfl

/-- Second projection morphism `hadamard O₁ O₂ ⟶ O₂`. -/
def hadamardSnd (O₁ O₂ : Operad.{v}) : hadamard O₁ O₂ ⟶ O₂ where
  app θ := θ.2
  map_unit := rfl
  map_reindex _ _ := rfl
  map_comp _ _ := rfl

/-- Evaluation of the second Hadamard projection `hadamardSnd O₁ O₂`. -/
@[simp, grind =]
lemma hadamardSnd_app (O₁ O₂ : Operad.{v}) {I : Type} [Finite I]
    (θ : (hadamard O₁ O₂).Op I) : (hadamardSnd O₁ O₂).app θ = θ.2 := rfl

/-- Universal pairing morphism `Q ⟶ hadamard O₁ O₂` of two operad morphisms `f₁ : Q ⟶ O₁` and
`f₂ : Q ⟶ O₂`. -/
def hadamardLift {Q O₁ O₂ : Operad.{v}} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    Q ⟶ hadamard O₁ O₂ where
  app θ := (f₁.app θ, f₂.app θ)
  map_unit := Prod.ext f₁.map_unit f₂.map_unit
  map_reindex e θ := Prod.ext (f₁.map_reindex e θ) (f₂.map_reindex e θ)
  map_comp θ φ := Prod.ext (f₁.map_comp θ φ) (f₂.map_comp θ φ)

/-- Evaluation of the Hadamard pairing morphism `hadamardLift f₁ f₂`. -/
@[simp, grind =]
lemma hadamardLift_app {Q O₁ O₂ : Operad.{v}} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂)
    {I : Type} [Finite I] (θ : Q.Op I) : (hadamardLift f₁ f₂).app θ = (f₁.app θ, f₂.app θ) := rfl

/-- Composing `hadamardLift f₁ f₂` with `hadamardFst O₁ O₂` recovers `f₁`. -/
@[simp, grind =]
lemma hadamardLift_fst {Q O₁ O₂ : Operad.{v}} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    hadamardLift f₁ f₂ ≫ hadamardFst O₁ O₂ = f₁ := by ext; rfl

/-- Composing `hadamardLift f₁ f₂` with `hadamardSnd O₁ O₂` recovers `f₂`. -/
@[simp, grind =]
lemma hadamardLift_snd {Q O₁ O₂ : Operad.{v}} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    hadamardLift f₁ f₂ ≫ hadamardSnd O₁ O₂ = f₂ := by ext; rfl

/-- Two morphisms into `hadamard O₁ O₂` agree if their compositions with both projections agree. -/
lemma hom_ext_hadamard {Q O₁ O₂ : Operad.{v}} {f g : Q ⟶ hadamard O₁ O₂}
    (h₁ : f ≫ hadamardFst O₁ O₂ = g ≫ hadamardFst O₁ O₂)
    (h₂ : f ≫ hadamardSnd O₁ O₂ = g ≫ hadamardSnd O₁ O₂) : f = g := by
  ext I _ θ
  exact Prod.ext (congrArg (fun k ↦ k.app θ) h₁) (congrArg (fun k ↦ k.app θ) h₂)

/-- The Hadamard product `hadamard O₁ O₂` with `hadamardFst` and `hadamardSnd` is a categorical
binary product in `Operad.{v}`. -/
def hadamardIsLimit (O₁ O₂ : Operad.{v}) :
    Limits.IsLimit (Limits.BinaryFan.mk (hadamardFst O₁ O₂) (hadamardSnd O₁ O₂)) :=
  Limits.BinaryFan.IsLimit.mk _ (fun f₁ f₂ ↦ hadamardLift f₁ f₂)
    (fun f₁ f₂ ↦ hadamardLift_fst f₁ f₂)
    (fun f₁ f₂ ↦ hadamardLift_snd f₁ f₂)
    fun f₁ f₂ _ hm₁ hm₂ ↦ hom_ext_hadamard
      (hm₁.trans (hadamardLift_fst f₁ f₂).symm)
      (hm₂.trans (hadamardLift_snd f₁ f₂).symm)

/-- The category `Operad.{v}` has all binary products, realized by the Hadamard product. -/
instance instHasBinaryProducts : Limits.HasBinaryProducts Operad.{v} :=
  have : ∀ O₁ O₂ : Operad.{v}, Limits.HasBinaryProduct O₁ O₂ := fun O₁ O₂ ↦
    Limits.HasLimit.mk ⟨_, hadamardIsLimit O₁ O₂⟩
  Limits.hasBinaryProducts_of_hasLimit_pair Operad.{v}

/-- The category `Operad.{v}` has all finite products. -/
instance instHasFiniteProducts : Limits.HasFiniteProducts Operad.{v} :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- `idOperad` and `comm` are not isomorphic: `comm` has a nullary operation while `idOperad`
is empty in arity `0`. -/
theorem not_nonempty_iso_idOperad_comm : ¬ Nonempty (idOperad.{v} ≅ comm.{v}) := by
  rintro ⟨e⟩
  exact Fin.elim0 ((e.inv.app (I := Fin 0) PUnit.unit).down.symm PUnit.unit)

/-- `commPos` and `comm` are not isomorphic: `comm` has a nullary operation while `commPos`
is empty in arity `0`. -/
theorem not_nonempty_iso_commPos_comm : ¬ Nonempty (commPos.{v} ≅ comm.{v}) := by
  rintro ⟨e⟩
  rcases (e.inv.app (I := Fin 0) PUnit.unit).down.down with ⟨i⟩
  exact Fin.elim0 i

/-- `idOperad` and `commPos` are not isomorphic: `commPos` has a binary operation on `Fin 2`,
whereas no bijection `Fin 2 ≃ PUnit` exists. -/
theorem not_nonempty_iso_idOperad_commPos : ¬ Nonempty (idOperad.{v} ≅ commPos.{v}) := by
  rintro ⟨e⟩
  let q : Fin 2 ≃ PUnit := (e.inv.app (I := Fin 2) (ULift.up (PLift.up ⟨0⟩))).down
  exact Fin.zero_ne_one (q.injective (Subsingleton.elim _ _))

/-- For any nontrivial carrier `X`, `comm` is not isomorphic to `typeEnd X` because `typeEnd X`
admits distinct binary projections `(Fin 2 → X) → X`. -/
theorem not_nonempty_iso_comm_typeEnd (X : Type v) [Nontrivial X] :
    ¬ Nonempty (comm.{v} ≅ typeEnd X) := by
  rintro ⟨e⟩
  obtain ⟨x₀, x₁, hx⟩ := exists_pair_ne X
  let π₀ : (typeEnd X).Op (Fin 2) := fun f ↦ f 0
  let π₁ : (typeEnd X).Op (Fin 2) := fun f ↦ f 1
  have hsub : e.inv.app π₀ = e.inv.app π₁ := Subsingleton.elim _ _
  have hπ₀ : e.hom.app (e.inv.app π₀) = π₀ := congrArg (fun k ↦ k.app π₀) e.inv_hom_id
  have hπ₁ : e.hom.app (e.inv.app π₁) = π₁ := congrArg (fun k ↦ k.app π₁) e.inv_hom_id
  have heq : π₀ = π₁ := hπ₀.symm.trans ((congrArg e.hom.app hsub).trans hπ₁)
  exact hx (congrFun heq (fun i ↦ if i = 0 then x₀ else x₁))

/-- For any nonempty carrier `X`, `idOperad` is not isomorphic to `typeEnd X` because `typeEnd X`
has a constant nullary operation on `Fin 0` while `idOperad` is empty in arity `0`. -/
theorem not_nonempty_iso_idOperad_typeEnd (X : Type v) [Nonempty X] :
    ¬ Nonempty (idOperad.{v} ≅ typeEnd X) := by
  rintro ⟨e⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact Fin.elim0 ((e.inv.app (I := Fin 0) (fun _ ↦ x₀)).down.symm PUnit.unit)

/-- For any nonempty carrier `X`, `commPos` is not isomorphic to `typeEnd X` because `typeEnd X`
has a constant nullary operation on `Fin 0` while `commPos` is empty in arity `0`. -/
theorem not_nonempty_iso_commPos_typeEnd (X : Type v) [Nonempty X] :
    ¬ Nonempty (commPos.{v} ≅ typeEnd X) := by
  rintro ⟨e⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases (e.inv.app (I := Fin 0) (fun _ ↦ x₀)).down.down with ⟨i⟩
  exact Fin.elim0 i

/-- Concrete universe-polymorphic separation witness: `comm.{v}` is not isomorphic to
`typeEnd (ULift.{v} Bool)`. -/
theorem not_nonempty_iso_comm_typeEnd_ulift_bool :
    ¬ Nonempty (comm.{v} ≅ typeEnd (ULift.{v} Bool)) := by
  have : Nontrivial (ULift.{v} Bool) :=
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ Bool.noConfusion (ULift.up.inj h)⟩⟩
  exact not_nonempty_iso_comm_typeEnd (ULift.{v} Bool)

/-- For any nontrivial carrier `X`, the four operads `idOperad`, `commPos`, `comm`, and
`typeEnd X` are pairwise non-isomorphic in `Operad.{v}`. -/
theorem pairwise_not_nonempty_iso (X : Type v) [Nontrivial X] :
    [idOperad.{v}, commPos.{v}, comm.{v}, typeEnd X].Pairwise
      (fun O₁ O₂ ↦ ¬ Nonempty (O₁ ≅ O₂)) := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  exact ⟨⟨not_nonempty_iso_idOperad_commPos, not_nonempty_iso_idOperad_comm,
    not_nonempty_iso_idOperad_typeEnd X⟩,
    ⟨not_nonempty_iso_commPos_comm, not_nonempty_iso_commPos_typeEnd X⟩,
    not_nonempty_iso_comm_typeEnd X, fun _ ↦ False.elim⟩

end LimitsAndExamples

end Operad

end CategoryTheory
