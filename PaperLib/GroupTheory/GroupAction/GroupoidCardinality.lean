module

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Sums.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic
public import TauCeti.CategoryTheory.IsomorphismClasses

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.ZMod.Basic

/-!
# Groupoid Homotopy Cardinality, Flat Principal Bundles, and Inertia Groupoids

This module develops Baez--Dolan groupoid homotopy cardinality for essentially finite groupoids
with finite vertex automorphism groups, its action-groupoid orbit-stabilizer formula and freeness
rigidity, the conjugation action groupoid presentation of flat principal $G$-bundles, and the
categorified Burnside and commuting-pair formulas on the inertia $G$-set.

## Main definitions

- `PaperLib.CategoryTheory.Groupoid.autCardInv`, `PaperLib.CategoryTheory.Groupoid.homotopyCard`:
  reciprocal automorphism cardinality and rational homotopy cardinality of an essentially finite
  groupoid with finite vertex automorphism groups
- `PaperLib.CategoryTheory.instGroupoidSum`, `PaperLib.CategoryTheory.instGroupoidFunctor`,
  `PaperLib.CategoryTheory.Equivalence.isomorphismClassesEquiv`: groupoid structures on disjoint
  unions and functor categories and induced isomorphism-class equivalences
- `PaperLib.MonoidHom.ConjHom`, `PaperLib.CategoryTheory.SingleObj.singleObjFunctorEquivalence`:
  conjugation action of $G$ on $\mathrm{Hom}(\pi, G)$ and explicit groupoid equivalence
  $(\mathbf{B}\pi \Rightarrow \mathbf{B}G) \simeq G \ltimes \mathrm{Hom}(\pi, G)$
- `PaperLib.MulAction.InertiaPoint`, `PaperLib.MulAction.inertiaPointEquivSigmaFixedBy`,
  `PaperLib.MulAction.orbitInertiaPointPUnitEquivConjClasses`: inertia $G$-set $\Lambda_G(X)$,
  fixed-point fiber decomposition, and singleton conjugation orbit identification

## Main results

- `PaperLib.CategoryTheory.Groupoid.homotopyCard_nonneg`,
  `PaperLib.CategoryTheory.Groupoid.homotopyCard_eq_zero_iff`,
  `PaperLib.CategoryTheory.Groupoid.homotopyCard_pos_iff`,
  `PaperLib.CategoryTheory.Groupoid.homotopyCard_congr`: positivity criteria and equivalence
  invariance of homotopy cardinality
- `PaperLib.CategoryTheory.Groupoid.homotopyCard_sum`,
  `PaperLib.CategoryTheory.Groupoid.homotopyCard_prod`,
  `PaperLib.CategoryTheory.Groupoid.homotopyCard_discrete`,
  `PaperLib.CategoryTheory.Groupoid.homotopyCard_singleObj`: disjoint-union additivity,
  Cartesian-product multiplicativity, discrete-groupoid cardinality, and classifying-groupoid
  cardinality
- `PaperLib.CategoryTheory.Groupoid.homotopyCard_actionCategory`,
  `PaperLib.CategoryTheory.Groupoid.homotopyCard_actionCategory_le_card_orbits`,
  `PaperLib.CategoryTheory.Groupoid.homotopyCard_actionCategory_eq_card_orbits_iff`: rational
  quotient formula $\lvert G \ltimes X \rvert_{\mathrm{hom}} = \lvert X \rvert / \lvert G \rvert$,
  coarse orbit bound, freeness rigidity, and nontrivial positive and negative witnesses
- `PaperLib.CategoryTheory.Groupoid.homotopyCard_singleObj_functor`: homotopy cardinality
  $\lvert \mathrm{Hom}(\pi, G) \rvert / \lvert G \rvert$ of the flat-bundle functor groupoid
- `PaperLib.MulAction.card_inertiaPoint_eq_sum_card_fixedBy`,
  `PaperLib.CategoryTheory.Groupoid.homotopyCard_actionCategory_inertiaPoint`,
  `PaperLib.MulAction.card_mul_card_orbits_inertiaPoint_eq_sum_commute`,
  `PaperLib.MulAction.card_commute_pairs_eq_card_mul_card_conjClasses`: categorified Burnside
  theorem, coarse inertia commuting-pair identity, and commuting-pair count

## References

- J. C. Baez and J. Dolan, *From Finite Sets to Feynman Diagrams*, in *Mathematics Unlimited —
  2001 and Beyond*, Springer, 2001, doi:10.1007/978-3-642-56478-9_3
- E. Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN 048680903X
- T. tom Dieck, *Transformation Groups*, De Gruyter, 1987, doi:10.1515/9783110858372
* Gabriel Wong, *Edge modes, extended TQFT, and measurement based quantum computation*,
  arXiv:2312.00605 (2023) (source licensed under CC BY 4.0).
-/

public section

universe v v₁ v₂ u u₁ u₂

namespace PaperLib

namespace CategoryTheory

open _root_.CategoryTheory

/-! ### Groupoid structures on disjoint unions and functor categories -/

/-- The disjoint union `𝒢₁ ⊕ 𝒢₂` of two groupoids is a groupoid with componentwise inverses. -/
scoped instance instGroupoidSum {𝒢₁ : Type u₁} {𝒢₂ : Type u₂}
    [Groupoid.{v₁} 𝒢₁] [Groupoid.{v₂} 𝒢₂] : Groupoid.{max v₁ v₂} (𝒢₁ ⊕ 𝒢₂) where
  inv {X Y} f := match X, Y, f with
    | .inl _, .inl _, f => ULift.up (Groupoid.inv f.down)
    | .inr _, .inr _, f => ULift.up (Groupoid.inv f.down)
  inv_comp {X Y} f := match X, Y, f with
    | .inl _, .inl _, f => ULift.ext (Groupoid.inv_comp f.down)
    | .inr _, .inr _, f => ULift.ext (Groupoid.inv_comp f.down)
  comp_inv {X Y} f := match X, Y, f with
    | .inl _, .inl _, f => ULift.ext (Groupoid.comp_inv f.down)
    | .inr _, .inr _, f => ULift.ext (Groupoid.comp_inv f.down)

/-- For any category `C` and any groupoid `D`, the functor category `C ⥤ D` is a groupoid with
componentwise natural-isomorphism inverses. -/
scoped instance instGroupoidFunctor {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Groupoid.{v₂} D] : Groupoid.{max u₁ v₂} (C ⥤ D) where
  inv {_ _} η :=
    { app := fun X ↦ Groupoid.inv (η.app X)
      naturality := fun {_ _} f ↦ by
        simp only [Groupoid.inv_eq_inv]; exact (NatTrans.naturality_inv η f).symm }
  inv_comp {_ _} η := by ext X; exact Groupoid.inv_comp (η.app X)
  comp_inv {_ _} η := by ext X; exact Groupoid.comp_inv (η.app X)

/-! ### Isomorphism-class and automorphism-group equivalences -/

/-- A category whose object type is finite has finitely many isomorphism classes. -/
scoped instance instFiniteQuotientIsIsomorphicSetoid {C : Type u} [Category.{v} C] [Finite C] :
    Finite (_root_.Quotient (isIsomorphicSetoid C)) :=
  _root_.Quotient.finite (isIsomorphicSetoid C)

/-- An equivalence of categories induces a canonical bijection between isomorphism classes. -/
def Equivalence.isomorphismClassesEquiv {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (e : C ≌ D) :
    _root_.Quotient (isIsomorphicSetoid C) ≃ _root_.Quotient (isIsomorphicSetoid D) :=
  ⟨_root_.Quotient.map' e.functor.obj (fun _ _ ⟨i⟩ ↦ ⟨e.functor.mapIso i⟩),
    _root_.Quotient.map' e.inverse.obj (fun _ _ ⟨i⟩ ↦ ⟨e.inverse.mapIso i⟩),
    fun q ↦ _root_.Quotient.inductionOn q fun x ↦ _root_.Quotient.sound ⟨(e.unitIso.app x).symm⟩,
    fun q ↦ _root_.Quotient.inductionOn q fun y ↦ _root_.Quotient.sound ⟨e.counitIso.app y⟩⟩

/-- `e.isomorphismClassesEquiv` maps the isomorphism class of `x` to that of `e.functor.obj x`. -/
@[simp] theorem Equivalence.isomorphismClassesEquiv_mk {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (e : C ≌ D) (x : C) :
    Equivalence.isomorphismClassesEquiv e (_root_.Quotient.mk (isIsomorphicSetoid C) x) =
      _root_.Quotient.mk (isIsomorphicSetoid D) (e.functor.obj x) := by rfl

/-- `e.isomorphismClassesEquiv.symm` maps the isomorphism class of `y` to that of
`e.inverse.obj y`. -/
@[simp] theorem Equivalence.isomorphismClassesEquiv_symm_mk {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (e : C ≌ D) (y : D) :
    (Equivalence.isomorphismClassesEquiv e).symm (_root_.Quotient.mk (isIsomorphicSetoid D) y) =
      _root_.Quotient.mk (isIsomorphicSetoid C) (e.inverse.obj y) := by rfl

/-- Transfer finiteness of isomorphism classes across an equivalence of categories. -/
theorem Equivalence.finite_isomorphismClasses {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (e : C ≌ D)
    [Finite (_root_.Quotient (isIsomorphicSetoid D))] :
    Finite (_root_.Quotient (isIsomorphicSetoid C)) :=
  Finite.of_equiv _ (Equivalence.isomorphismClassesEquiv e).symm

/-- Transfer finiteness of vertex automorphism groups across an equivalence of categories. -/
theorem Equivalence.finite_aut {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (e : C ≌ D) [∀ y : D, Finite (Aut y)] (x : C) : Finite (Aut x) :=
  Finite.of_equiv _ (e.fullyFaithfulFunctor.autMulEquivOfFullyFaithful x).toEquiv.symm

/-- Automorphisms of `Sum.inl a` in `C ⊕ D` are canonically isomorphic to `Aut a`. -/
def Sum.autInlMulEquiv (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D]
    (a : C) : Aut (_root_.Sum.inl a : C ⊕ D) ≃* Aut a :=
  { toFun := fun e ↦ .of ⟨e.asIso.hom.down, e.asIso.inv.down,
      congrArg ULift.down e.asIso.hom_inv_id, congrArg ULift.down e.asIso.inv_hom_id⟩
    invFun := fun e ↦ .of ((_root_.CategoryTheory.Sum.inl_ C D).mapIso e.asIso)
    left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl
    map_mul' := fun _ _ ↦ by ext; rfl }

/-- Automorphisms of `Sum.inr b` in `C ⊕ D` are canonically isomorphic to `Aut b`. -/
def Sum.autInrMulEquiv (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D]
    (b : D) : Aut (_root_.Sum.inr b : C ⊕ D) ≃* Aut b :=
  { toFun := fun e ↦ .of ⟨e.asIso.hom.down, e.asIso.inv.down,
      congrArg ULift.down e.asIso.hom_inv_id, congrArg ULift.down e.asIso.inv_hom_id⟩
    invFun := fun e ↦ .of ((_root_.CategoryTheory.Sum.inr_ C D).mapIso e.asIso)
    left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl
    map_mul' := fun _ _ ↦ by ext; rfl }

/-- Isomorphism classes of `C ⊕ D` decompose as the disjoint union of those of `C` and `D`. -/
def Sum.isomorphismClassesEquiv (C : Type u₁) (D : Type u₂)
    [Category.{v₁} C] [Category.{v₂} D] :
    _root_.Quotient (isIsomorphicSetoid (C ⊕ D)) ≃
      _root_.Quotient (isIsomorphicSetoid C) ⊕ _root_.Quotient (isIsomorphicSetoid D) where
  toFun := _root_.Quotient.lift
    (fun x : C ⊕ D ↦ match x with
      | .inl a => _root_.Sum.inl (_root_.Quotient.mk (isIsomorphicSetoid C) a)
      | .inr b => _root_.Sum.inr (_root_.Quotient.mk (isIsomorphicSetoid D) b))
    (fun x y ⟨i⟩ ↦ match x, y, i with
      | .inl _, .inl _, i => congrArg _root_.Sum.inl (_root_.Quotient.sound
          ⟨⟨i.hom.down, i.inv.down, congrArg ULift.down i.hom_inv_id,
            congrArg ULift.down i.inv_hom_id⟩⟩)
      | .inl _, .inr _, i => PEmpty.elim i.hom
      | .inr _, .inl _, i => PEmpty.elim i.hom
      | .inr _, .inr _, i => congrArg _root_.Sum.inr (_root_.Quotient.sound
          ⟨⟨i.hom.down, i.inv.down, congrArg ULift.down i.hom_inv_id,
            congrArg ULift.down i.inv_hom_id⟩⟩))
  invFun := _root_.Sum.elim
    (_root_.Quotient.lift (fun a : C ↦ _root_.Quotient.mk (isIsomorphicSetoid (C ⊕ D)) (.inl a))
      (fun _ _ ⟨i⟩ ↦ _root_.Quotient.sound ⟨(_root_.CategoryTheory.Sum.inl_ C D).mapIso i⟩))
    (_root_.Quotient.lift (fun b : D ↦ _root_.Quotient.mk (isIsomorphicSetoid (C ⊕ D)) (.inr b))
      (fun _ _ ⟨i⟩ ↦ _root_.Quotient.sound ⟨(_root_.CategoryTheory.Sum.inr_ C D).mapIso i⟩))
  left_inv q := _root_.Quotient.inductionOn q fun x ↦ by cases x <;> rfl
  right_inv s := by rcases s with q | q <;> exact _root_.Quotient.inductionOn q fun _ ↦ rfl

/-- `(Sum.isomorphismClassesEquiv C D).symm` sends the left summand class of `a` to the class of
`Sum.inl a`. -/
@[simp] theorem Sum.isomorphismClassesEquiv_symm_inl_mk {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (a : C) :
    (Sum.isomorphismClassesEquiv C D).symm (.inl (_root_.Quotient.mk (isIsomorphicSetoid C) a)) =
      _root_.Quotient.mk (isIsomorphicSetoid (C ⊕ D)) (.inl a) := by rfl

/-- `(Sum.isomorphismClassesEquiv C D).symm` sends the right summand class of `b` to the class of
`Sum.inr b`. -/
@[simp] theorem Sum.isomorphismClassesEquiv_symm_inr_mk {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (b : D) :
    (Sum.isomorphismClassesEquiv C D).symm (.inr (_root_.Quotient.mk (isIsomorphicSetoid D) b)) =
      _root_.Quotient.mk (isIsomorphicSetoid (C ⊕ D)) (.inr b) := by rfl

/-- Finiteness of isomorphism classes is preserved under disjoint union of categories. -/
scoped instance instFiniteQuotientIsIsomorphicSetoidSum {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [Finite (_root_.Quotient (isIsomorphicSetoid C))]
    [Finite (_root_.Quotient (isIsomorphicSetoid D))] :
    Finite (_root_.Quotient (isIsomorphicSetoid (C ⊕ D))) :=
  Finite.of_equiv _ (Sum.isomorphismClassesEquiv C D).symm

/-- Finiteness of vertex automorphism groups is preserved under disjoint union of categories. -/
scoped instance instFiniteAutSum {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [∀ a : C, Finite (Aut a)] [∀ b : D, Finite (Aut b)] : ∀ x : C ⊕ D, Finite (Aut x)
  | .inl a => Finite.of_equiv (Aut a) (Sum.autInlMulEquiv C D a).toEquiv.symm
  | .inr b => Finite.of_equiv (Aut b) (Sum.autInrMulEquiv C D b).toEquiv.symm

/-- Automorphisms of `(a, b)` in `C × D` factor as `Aut a × Aut b`. -/
def Prod.autMulEquiv (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D]
    (p : C × D) : Aut p ≃* Aut p.1 × Aut p.2 :=
  { toFun := fun e ↦
      (.of ⟨e.asIso.hom.1, e.asIso.inv.1, congrArg _root_.Prod.fst e.asIso.hom_inv_id,
          congrArg _root_.Prod.fst e.asIso.inv_hom_id⟩,
       .of ⟨e.asIso.hom.2, e.asIso.inv.2, congrArg _root_.Prod.snd e.asIso.hom_inv_id,
          congrArg _root_.Prod.snd e.asIso.inv_hom_id⟩)
    invFun := fun fg ↦ .of ⟨(fg.1.asIso.hom, fg.2.asIso.hom), (fg.1.asIso.inv, fg.2.asIso.inv),
      _root_.Prod.ext fg.1.asIso.hom_inv_id fg.2.asIso.hom_inv_id,
      _root_.Prod.ext fg.1.asIso.inv_hom_id fg.2.asIso.inv_hom_id⟩
    left_inv := fun _ ↦ by ext <;> rfl, right_inv := fun _ ↦ by ext <;> rfl
    map_mul' := fun _ _ ↦ by ext <;> rfl }

/-- Isomorphism classes of `C × D` factor as the product of those of `C` and `D`. -/
def Prod.isomorphismClassesEquiv (C : Type u₁) (D : Type u₂)
    [Category.{v₁} C] [Category.{v₂} D] :
    _root_.Quotient (isIsomorphicSetoid (C × D)) ≃
      _root_.Quotient (isIsomorphicSetoid C) × _root_.Quotient (isIsomorphicSetoid D) where
  toFun := _root_.Quotient.lift
    (fun p : C × D ↦ (_root_.Quotient.mk (isIsomorphicSetoid C) p.1,
      _root_.Quotient.mk (isIsomorphicSetoid D) p.2))
    (fun _ _ ⟨i⟩ ↦ _root_.Prod.ext
      (_root_.Quotient.sound ⟨⟨i.hom.1, i.inv.1, congrArg _root_.Prod.fst i.hom_inv_id,
        congrArg _root_.Prod.fst i.inv_hom_id⟩⟩)
      (_root_.Quotient.sound ⟨⟨i.hom.2, i.inv.2, congrArg _root_.Prod.snd i.hom_inv_id,
        congrArg _root_.Prod.snd i.inv_hom_id⟩⟩))
  invFun qp := _root_.Quotient.liftOn₂ qp.1 qp.2
    (fun a b ↦ _root_.Quotient.mk (isIsomorphicSetoid (C × D)) (a, b))
    (fun _ _ _ _ ⟨i₁⟩ ⟨i₂⟩ ↦ _root_.Quotient.sound
      ⟨⟨(i₁.hom, i₂.hom), (i₁.inv, i₂.inv), _root_.Prod.ext i₁.hom_inv_id i₂.hom_inv_id,
        _root_.Prod.ext i₁.inv_hom_id i₂.inv_hom_id⟩⟩)
  left_inv q := _root_.Quotient.inductionOn q fun _ ↦ rfl
  right_inv := fun ⟨q₁, q₂⟩ ↦ _root_.Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ rfl

/-- `(Prod.isomorphismClassesEquiv C D).symm` pairs the isomorphism classes of `a` and `b` into
the isomorphism class of `(a, b)`. -/
@[simp] theorem Prod.isomorphismClassesEquiv_symm_mk {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (a : C) (b : D) :
    (Prod.isomorphismClassesEquiv C D).symm
        (_root_.Quotient.mk (isIsomorphicSetoid C) a,
         _root_.Quotient.mk (isIsomorphicSetoid D) b) =
      _root_.Quotient.mk (isIsomorphicSetoid (C × D)) (a, b) := by rfl

/-- Finiteness of isomorphism classes is preserved under Cartesian product of categories. -/
scoped instance instFiniteQuotientIsIsomorphicSetoidProd {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [Finite (_root_.Quotient (isIsomorphicSetoid C))]
    [Finite (_root_.Quotient (isIsomorphicSetoid D))] :
    Finite (_root_.Quotient (isIsomorphicSetoid (C × D))) :=
  Finite.of_equiv _ (Prod.isomorphismClassesEquiv C D).symm

/-- Finiteness of vertex automorphism groups is preserved under Cartesian product of categories. -/
scoped instance instFiniteAutProd {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [∀ a : C, Finite (Aut a)] [∀ b : D, Finite (Aut b)] (p : C × D) : Finite (Aut p) :=
  Finite.of_equiv (Aut p.1 × Aut p.2) (Prod.autMulEquiv C D p).toEquiv.symm

/-- Isomorphism classes of `Discrete X` are canonically in bijection with `X`. -/
def Discrete.isomorphismClassesEquiv (X : Type u) :
    _root_.Quotient (isIsomorphicSetoid (Discrete X)) ≃ X :=
  ⟨_root_.Quotient.lift Discrete.as (fun _ _ ⟨i⟩ ↦ Discrete.eq_of_hom i.hom),
    fun x ↦ _root_.Quotient.mk (isIsomorphicSetoid (Discrete X)) ⟨x⟩,
    fun q ↦ _root_.Quotient.inductionOn q fun a ↦ by cases a; rfl, fun _ ↦ rfl⟩

/-- `(Discrete.isomorphismClassesEquiv X).symm` sends `x : X` to the isomorphism class of `⟨x⟩`. -/
@[simp] theorem Discrete.isomorphismClassesEquiv_symm_apply {X : Type u} (x : X) :
    (Discrete.isomorphismClassesEquiv X).symm x =
      _root_.Quotient.mk (isIsomorphicSetoid (Discrete X)) ⟨x⟩ := by rfl

/-- Every object in `Discrete X` has trivial automorphism group. -/
scoped instance instSubsingletonAutDiscrete {X : Type u} (x : Discrete X) : Subsingleton (Aut x) :=
  ⟨fun _ _ ↦ by ext; exact Subsingleton.elim _ _⟩

/-- The classifying category `SingleObj M` has a unique isomorphism class. -/
scoped instance instUniqueQuotientIsIsomorphicSetoidSingleObj (M : Type u) [Monoid M] :
    Unique (_root_.Quotient (isIsomorphicSetoid (SingleObj M))) where
  default := _root_.Quotient.mk (isIsomorphicSetoid (SingleObj M)) (SingleObj.star M)
  uniq q := _root_.Quotient.inductionOn q fun x ↦ by cases x; rfl

/-- In `SingleObj G` for a group `G`, `Aut (SingleObj.star G)` is canonically isomorphic to `G`. -/
def SingleObj.autStarMulEquiv (G : Type u) [Group G] : Aut (SingleObj.star G) ≃* G :=
  (Units.toAut G).symm.trans toUnits.symm

/-- When `G` is finite, every object of `SingleObj G` has finite automorphism group. -/
scoped instance instFiniteAutSingleObj {G : Type u} [Group G] [Finite G] :
    ∀ x : SingleObj G, Finite (Aut x)
  | () => Finite.of_equiv G (SingleObj.autStarMulEquiv G).toEquiv.symm

/-! ### Groupoid homotopy cardinality and structural properties -/

namespace Groupoid

/-- Isomorphism-invariant reciprocal automorphism cardinality on $\pi_0(\mathcal{G})$ sending
$[x]$ to $\lvert \mathrm{Aut}_{\mathcal{G}}(x) \rvert^{-1} \in \mathbb{Q}$. -/
noncomputable def autCardInv (𝒢 : Type u) [Groupoid.{v} 𝒢] [∀ x : 𝒢, Finite (Aut x)] :
    _root_.Quotient (isIsomorphicSetoid 𝒢) → ℚ :=
  _root_.Quotient.lift
    (fun x : 𝒢 ↦ (@Fintype.card (Aut x) (Fintype.ofFinite (Aut x)) : ℚ)⁻¹)
    (fun x y ⟨e⟩ ↦ by
      let _ := Fintype.ofFinite (Aut x); let _ := Fintype.ofFinite (Aut y)
      change (Fintype.card (Aut x) : ℚ)⁻¹ = (Fintype.card (Aut y) : ℚ)⁻¹
      rw [Fintype.card_congr (Aut.autMulEquivOfIso e).toEquiv])

/-- Evaluating `autCardInv 𝒢` on the isomorphism class of `x` yields `(Nat.card (Aut x) : ℚ)⁻¹`. -/
@[simp, grind =] theorem autCardInv_mk {𝒢 : Type u} [Groupoid.{v} 𝒢] [∀ x : 𝒢, Finite (Aut x)]
    (x : 𝒢) :
    autCardInv 𝒢 (_root_.Quotient.mk (isIsomorphicSetoid 𝒢) x) = (Nat.card (Aut x) : ℚ)⁻¹ := by
  let _ := Fintype.ofFinite (Aut x)
  change (Fintype.card (Aut x) : ℚ)⁻¹ = (Nat.card (Aut x) : ℚ)⁻¹
  rw [Nat.card_eq_fintype_card]

/-- Every isomorphism class of a groupoid with finite automorphism groups contributes a strictly
positive rational weight to homotopy cardinality. -/
theorem autCardInv_pos {𝒢 : Type u} [Groupoid.{v} 𝒢] [∀ x : 𝒢, Finite (Aut x)]
    (c : _root_.Quotient (isIsomorphicSetoid 𝒢)) : 0 < autCardInv 𝒢 c :=
  _root_.Quotient.inductionOn c fun _ ↦ by
    rw [autCardInv_mk, inv_pos, Nat.cast_pos]; exact Nat.card_pos

/-- Baez--Dolan **homotopy cardinality** of an essentially finite groupoid `𝒢` with finite `Aut`:
$\lvert \mathcal{G} \rvert_{\mathrm{hom}} =
\sum_{c \in \pi_0(\mathcal{G})} \lvert \mathrm{Aut}_{\mathcal{G}}(x_c) \rvert^{-1}$. -/
noncomputable def homotopyCard (𝒢 : Type u) [Groupoid.{v} 𝒢]
    [Finite (_root_.Quotient (isIsomorphicSetoid 𝒢))] [∀ x : 𝒢, Finite (Aut x)] : ℚ :=
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid 𝒢))
  ∑ c : _root_.Quotient (isIsomorphicSetoid 𝒢), autCardInv 𝒢 c

/-- Definitional formula for `homotopyCard 𝒢` as the sum of `autCardInv 𝒢` over isomorphism
classes. -/
theorem homotopyCard_def (𝒢 : Type u) [Groupoid.{v} 𝒢]
    [Finite (_root_.Quotient (isIsomorphicSetoid 𝒢))] [∀ x : 𝒢, Finite (Aut x)] :
    homotopyCard 𝒢 =
      let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid 𝒢))
      ∑ c : _root_.Quotient (isIsomorphicSetoid 𝒢), autCardInv 𝒢 c := by rfl

/-- Evaluation of `homotopyCard 𝒢` against any ambient `Fintype` instance on isomorphism classes. -/
theorem homotopyCard_eq_sum_fintype (𝒢 : Type u) [Groupoid.{v} 𝒢]
    [Fintype (_root_.Quotient (isIsomorphicSetoid 𝒢))] [∀ x : 𝒢, Finite (Aut x)] :
    homotopyCard 𝒢 = ∑ c : _root_.Quotient (isIsomorphicSetoid 𝒢), autCardInv 𝒢 c :=
  congrArg (fun i ↦ @Finset.sum _ _ _ (@Finset.univ _ i) (autCardInv 𝒢)) (Subsingleton.elim _ _)

/-- Homotopy cardinality of any essentially finite groupoid with finite `Aut` is nonnegative. -/
theorem homotopyCard_nonneg (𝒢 : Type u) [Groupoid.{v} 𝒢]
    [Finite (_root_.Quotient (isIsomorphicSetoid 𝒢))] [∀ x : 𝒢, Finite (Aut x)] :
    0 ≤ homotopyCard 𝒢 := by
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid 𝒢))
  rw [homotopyCard_eq_sum_fintype]
  exact Finset.sum_nonneg fun c _ ↦ (autCardInv_pos c).le

/-- The homotopy cardinality of an empty groupoid is `0`. -/
@[simp] theorem homotopyCard_of_isEmpty (𝒢 : Type u) [Groupoid.{v} 𝒢] [IsEmpty 𝒢]
    [Finite (_root_.Quotient (isIsomorphicSetoid 𝒢))] [∀ x : 𝒢, Finite (Aut x)] :
    homotopyCard 𝒢 = 0 := by
  have : IsEmpty (_root_.Quotient (isIsomorphicSetoid 𝒢)) :=
    ⟨fun q ↦ _root_.Quotient.inductionOn q isEmptyElim⟩
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid 𝒢))
  rw [homotopyCard_eq_sum_fintype]
  exact Finset.sum_of_isEmpty _

/-- Homotopy cardinality vanishes if and only if the groupoid has no objects. -/
@[simp, grind =] theorem homotopyCard_eq_zero_iff (𝒢 : Type u) [Groupoid.{v} 𝒢]
    [Finite (_root_.Quotient (isIsomorphicSetoid 𝒢))] [∀ x : 𝒢, Finite (Aut x)] :
    homotopyCard 𝒢 = 0 ↔ IsEmpty 𝒢 := by
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid 𝒢))
  rw [homotopyCard_eq_sum_fintype,
    Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ (autCardInv_pos c).le)]
  exact ⟨fun h ↦ ⟨fun x ↦ (autCardInv_pos (_root_.Quotient.mk (isIsomorphicSetoid 𝒢) x)).ne'
      (h _ (Finset.mem_univ _))⟩,
    fun h c _ ↦ _root_.Quotient.inductionOn c fun x ↦ h.elim x⟩

/-- Homotopy cardinality is strictly positive if and only if the groupoid is nonempty. -/
@[simp, grind =] theorem homotopyCard_pos_iff (𝒢 : Type u) [Groupoid.{v} 𝒢]
    [Finite (_root_.Quotient (isIsomorphicSetoid 𝒢))] [∀ x : 𝒢, Finite (Aut x)] :
    0 < homotopyCard 𝒢 ↔ Nonempty 𝒢 := by
  rw [lt_iff_le_and_ne, and_iff_right (homotopyCard_nonneg 𝒢), ne_comm,
    ne_eq, homotopyCard_eq_zero_iff, not_isEmpty_iff]

/-- **Equivalence invariance of homotopy cardinality**: equivalent essentially finite groupoids
with finite vertex automorphism groups have equal homotopy cardinalities. -/
theorem homotopyCard_congr {𝒢₁ : Type u₁} {𝒢₂ : Type u₂}
    [Groupoid.{v₁} 𝒢₁] [Groupoid.{v₂} 𝒢₂]
    [Finite (_root_.Quotient (isIsomorphicSetoid 𝒢₁))] [∀ x : 𝒢₁, Finite (Aut x)]
    [Finite (_root_.Quotient (isIsomorphicSetoid 𝒢₂))] [∀ y : 𝒢₂, Finite (Aut y)]
    (e : 𝒢₁ ≌ 𝒢₂) : homotopyCard 𝒢₁ = homotopyCard 𝒢₂ := by
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid 𝒢₁))
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid 𝒢₂))
  rw [homotopyCard_eq_sum_fintype, homotopyCard_eq_sum_fintype]
  refine Fintype.sum_equiv (Equivalence.isomorphismClassesEquiv e) _ _ fun c ↦
    _root_.Quotient.inductionOn c fun x ↦ by
      rw [Equivalence.isomorphismClassesEquiv_mk, autCardInv_mk, autCardInv_mk,
        Nat.card_congr (e.fullyFaithfulFunctor.autMulEquivOfFullyFaithful x).toEquiv]

/-- **Disjoint-union additivity**: homotopy cardinality is additive on `𝒢₁ ⊕ 𝒢₂`. -/
@[simp] theorem homotopyCard_sum (𝒢₁ : Type u₁) (𝒢₂ : Type u₂)
    [Groupoid.{v₁} 𝒢₁] [Groupoid.{v₂} 𝒢₂]
    [Finite (_root_.Quotient (isIsomorphicSetoid 𝒢₁))] [∀ x : 𝒢₁, Finite (Aut x)]
    [Finite (_root_.Quotient (isIsomorphicSetoid 𝒢₂))] [∀ y : 𝒢₂, Finite (Aut y)] :
    homotopyCard (𝒢₁ ⊕ 𝒢₂) = homotopyCard 𝒢₁ + homotopyCard 𝒢₂ := by
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid 𝒢₁))
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid 𝒢₂))
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid (𝒢₁ ⊕ 𝒢₂)))
  rw [homotopyCard_eq_sum_fintype, homotopyCard_eq_sum_fintype, homotopyCard_eq_sum_fintype,
    ← Fintype.sum_equiv (Sum.isomorphismClassesEquiv 𝒢₁ 𝒢₂).symm
      (fun s ↦ autCardInv (𝒢₁ ⊕ 𝒢₂) ((Sum.isomorphismClassesEquiv 𝒢₁ 𝒢₂).symm s))
      (autCardInv (𝒢₁ ⊕ 𝒢₂)) (fun _ ↦ rfl), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun c _ ↦ _root_.Quotient.inductionOn c fun a ↦ by
      rw [Sum.isomorphismClassesEquiv_symm_inl_mk, autCardInv_mk, autCardInv_mk,
        Nat.card_congr (Sum.autInlMulEquiv 𝒢₁ 𝒢₂ a).toEquiv]
  · refine Finset.sum_congr rfl fun c _ ↦ _root_.Quotient.inductionOn c fun b ↦ by
      rw [Sum.isomorphismClassesEquiv_symm_inr_mk, autCardInv_mk, autCardInv_mk,
        Nat.card_congr (Sum.autInrMulEquiv 𝒢₁ 𝒢₂ b).toEquiv]

/-- **Cartesian-product multiplicativity**: homotopy cardinality is multiplicative on `𝒢₁ × 𝒢₂`. -/
@[simp] theorem homotopyCard_prod (𝒢₁ : Type u₁) (𝒢₂ : Type u₂)
    [Groupoid.{v₁} 𝒢₁] [Groupoid.{v₂} 𝒢₂]
    [Finite (_root_.Quotient (isIsomorphicSetoid 𝒢₁))] [∀ x : 𝒢₁, Finite (Aut x)]
    [Finite (_root_.Quotient (isIsomorphicSetoid 𝒢₂))] [∀ y : 𝒢₂, Finite (Aut y)] :
    homotopyCard (𝒢₁ × 𝒢₂) = homotopyCard 𝒢₁ * homotopyCard 𝒢₂ := by
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid 𝒢₁))
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid 𝒢₂))
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid (𝒢₁ × 𝒢₂)))
  rw [homotopyCard_eq_sum_fintype, homotopyCard_eq_sum_fintype, homotopyCard_eq_sum_fintype,
    ← Fintype.sum_equiv (Prod.isomorphismClassesEquiv 𝒢₁ 𝒢₂).symm
      (fun p ↦ autCardInv (𝒢₁ × 𝒢₂) ((Prod.isomorphismClassesEquiv 𝒢₁ 𝒢₂).symm p))
      (autCardInv (𝒢₁ × 𝒢₂)) (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₂ _ ↦ _root_.Quotient.inductionOn₂ c₁ c₂ fun a b ↦ by
    rw [Prod.isomorphismClassesEquiv_symm_mk, autCardInv_mk, autCardInv_mk, autCardInv_mk,
      Nat.card_congr (Prod.autMulEquiv 𝒢₁ 𝒢₂ (a, b)).toEquiv, Nat.card_prod, Nat.cast_mul, mul_inv]

/-- The homotopy cardinality of `Discrete X` on a finite type `X` equals `Nat.card X`. -/
@[simp] theorem homotopyCard_discrete (X : Type u) [Finite X] :
    homotopyCard (Discrete X) = Nat.card X := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid (Discrete X)))
  rw [homotopyCard_eq_sum_fintype,
    ← Fintype.sum_equiv (Discrete.isomorphismClassesEquiv X).symm
      (fun x ↦ autCardInv (Discrete X) ((Discrete.isomorphismClassesEquiv X).symm x))
      (autCardInv (Discrete X)) (fun _ ↦ rfl)]
  have h1 : ∀ x : X,
      autCardInv (Discrete X) ((Discrete.isomorphismClassesEquiv X).symm x) = 1 := fun x ↦ by
    rw [Discrete.isomorphismClassesEquiv_symm_apply, autCardInv_mk, Nat.card_unique,
      Nat.cast_one, inv_one]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

/-- The homotopy cardinality of `SingleObj G` for a finite group `G` equals `(Nat.card G : ℚ)⁻¹`. -/
@[simp] theorem homotopyCard_singleObj (G : Type u) [Group G] [Finite G] :
    homotopyCard (SingleObj G) = (Nat.card G : ℚ)⁻¹ := by
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid (SingleObj G)))
  rw [homotopyCard_eq_sum_fintype, Fintype.sum_unique]
  change autCardInv (SingleObj G)
      (_root_.Quotient.mk (isIsomorphicSetoid (SingleObj G)) (SingleObj.star G)) = _
  rw [autCardInv_mk, Nat.card_congr (SingleObj.autStarMulEquiv G).toEquiv]

end Groupoid

/-! ### Action groupoids: rational quotient formula and freeness rigidity -/

namespace ActionCategory

open _root_.CategoryTheory.ActionCategory

variable {G : Type u₁} [Group G] {X : Type u₂} [MulAction G X]

/-- If `X` is finite, so is `ActionCategory G X`. -/
scoped instance instFinite [Finite X] : Finite (ActionCategory G X) :=
  Finite.of_equiv X (objEquiv G X)

/-- Finite orbit space `X / G` implies finitely many isomorphism classes in `ActionCategory G X`. -/
scoped instance instFiniteIsomorphismClassesOfOrbits [Finite (MulAction.orbitRel.Quotient G X)] :
    Finite (_root_.Quotient (isIsomorphicSetoid (ActionCategory G X))) :=
  Finite.of_equiv _ (orbitQuotientEquivIsomorphismClasses G X)

/-- Finite point stabilizers in `G` give finite `Aut` in `ActionCategory G X`. -/
scoped instance instFiniteAut [∀ x : X, Finite (MulAction.stabilizer G x)] :
    ∀ p : ActionCategory G X, Finite (Aut p) := fun p ↦ by
  rw [← back_coe p]; exact Finite.of_equiv _ (stabilizerMulEquivAut G p.back).toEquiv

end ActionCategory

namespace Groupoid

open scoped ActionCategory

section ActionGroupoid

/-- Reindexing `autCardInv` along `ActionCategory.orbitQuotientEquivIsomorphismClasses` sends the
orbit of `x` to `(Nat.card (MulAction.stabilizer G x) : ℚ)⁻¹`. -/
theorem autCardInv_orbitQuotientEquivIsomorphismClasses_mk
    {G : Type u₁} [Group G] {X : Type u₂} [MulAction G X]
    [∀ y : X, Finite (MulAction.stabilizer G y)] (x : X) :
    autCardInv (ActionCategory G X)
        (ActionCategory.orbitQuotientEquivIsomorphismClasses G X
          (_root_.Quotient.mk (MulAction.orbitRel G X) x)) =
      (Nat.card (MulAction.stabilizer G x) : ℚ)⁻¹ := by
  rw [ActionCategory.orbitQuotientEquivIsomorphismClasses_mk, autCardInv_mk,
    Nat.card_congr (ActionCategory.stabilizerMulEquivAut G x).toEquiv.symm]

private theorem sum_orbitQuotient_autCardInv {G : Type u₁} {X : Type u₂}
    [Group G] [MulAction G X] [Fintype (MulAction.orbitRel.Quotient G X)]
    [∀ x : X, Finite (MulAction.stabilizer G x)] :
    homotopyCard (ActionCategory G X) =
      ∑ ω : MulAction.orbitRel.Quotient G X,
        autCardInv (ActionCategory G X)
          (ActionCategory.orbitQuotientEquivIsomorphismClasses G X ω) := by
  let _ := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid (ActionCategory G X)))
  rw [homotopyCard_eq_sum_fintype]
  exact (Fintype.sum_equiv (ActionCategory.orbitQuotientEquivIsomorphismClasses G X)
    (fun ω ↦ autCardInv (ActionCategory G X)
      (ActionCategory.orbitQuotientEquivIsomorphismClasses G X ω))
    (autCardInv (ActionCategory G X)) (fun _ ↦ rfl)).symm

private theorem autCardInv_orbit_le_one {G : Type u₁} {X : Type u₂}
    [Group G] [MulAction G X] [∀ x : X, Finite (MulAction.stabilizer G x)]
    (ω : MulAction.orbitRel.Quotient G X) :
    autCardInv (ActionCategory G X)
      (ActionCategory.orbitQuotientEquivIsomorphismClasses G X ω) ≤ 1 :=
  _root_.Quotient.inductionOn ω fun x ↦ by
    rw [autCardInv_orbitQuotientEquivIsomorphismClasses_mk]
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Nat.card_pos)

/-- **Action Groupoid Cardinality Formula**: for a finite group `G` acting on a finite type `X`,
the homotopy cardinality of `ActionCategory G X` equals `(Nat.card X : ℚ) / (Nat.card G : ℚ)`. -/
@[simp] theorem homotopyCard_actionCategory (G : Type u₁) (X : Type u₂)
    [Group G] [Finite G] [MulAction G X] [Finite X] :
    homotopyCard (ActionCategory G X) = (Nat.card X : ℚ) / (Nat.card G : ℚ) := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  have hGpos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  rw [sum_orbitQuotient_autCardInv]
  have hterm : ∀ ω : MulAction.orbitRel.Quotient G X,
      autCardInv (ActionCategory G X)
        (ActionCategory.orbitQuotientEquivIsomorphismClasses G X ω) =
      ((Fintype.card G / Fintype.card (MulAction.stabilizer G ω.out) : ℕ) : ℚ) /
        (Nat.card G : ℚ) := fun ω ↦ by
    have hlhs : autCardInv (ActionCategory G X)
        (ActionCategory.orbitQuotientEquivIsomorphismClasses G X ω) =
        (Nat.card (MulAction.stabilizer G ω.out) : ℚ)⁻¹ := by
      conv_lhs => rw [← _root_.Quotient.out_eq' ω]
      exact autCardInv_orbitQuotientEquivIsomorphismClasses_mk ω.out
    have hlag := Subgroup.card_mul_index (MulAction.stabilizer G ω.out)
    have hidx : (MulAction.stabilizer G ω.out).index =
        Fintype.card G / Fintype.card (MulAction.stabilizer G ω.out) := by
      simp only [← Nat.card_eq_fintype_card]; rw [← hlag, Nat.mul_div_right _ Nat.card_pos]
    have hlagQ : ((Nat.card (MulAction.stabilizer G ω.out) : ℚ) *
        ((MulAction.stabilizer G ω.out).index : ℚ)) = (Nat.card G : ℚ) := by exact_mod_cast hlag
    have hstab_ne : (Nat.card (MulAction.stabilizer G ω.out) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [hlhs, ← hidx, eq_div_iff hGpos.ne', inv_mul_eq_iff_eq_mul₀ hstab_ne]
    exact hlagQ.symm
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  rw [Nat.card_eq_fintype_card, MulAction.card_eq_sum_card_group_div_card_stabilizer G X,
    Nat.cast_sum]

/-- **Coarse Orbit Bound**: the homotopy cardinality of `ActionCategory G X` never exceeds the
coarse orbit count `Nat.card (MulAction.orbitRel.Quotient G X)`. -/
theorem homotopyCard_actionCategory_le_card_orbits (G : Type u₁) (X : Type u₂)
    [Group G] [MulAction G X] [Finite (MulAction.orbitRel.Quotient G X)]
    [∀ x : X, Finite (MulAction.stabilizer G x)] :
    homotopyCard (ActionCategory G X) ≤ Nat.card (MulAction.orbitRel.Quotient G X) := by
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  rw [sum_orbitQuotient_autCardInv]
  refine (Finset.sum_le_sum fun ω _ ↦ autCardInv_orbit_le_one ω).trans_eq ?_
  simp [Nat.card_eq_fintype_card]

/-- **Freeness Rigidity**: the homotopy cardinality of `ActionCategory G X` equals the coarse
orbit count `Nat.card (MulAction.orbitRel.Quotient G X)` if and only if `G` acts freely on `X`
(`∀ x : X, MulAction.stabilizer G x = ⊥`). -/
theorem homotopyCard_actionCategory_eq_card_orbits_iff (G : Type u₁) (X : Type u₂)
    [Group G] [MulAction G X] [Finite (MulAction.orbitRel.Quotient G X)]
    [∀ x : X, Finite (MulAction.stabilizer G x)] :
    homotopyCard (ActionCategory G X) = Nat.card (MulAction.orbitRel.Quotient G X) ↔
      ∀ x : X, MulAction.stabilizer G x = ⊥ := by
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  rw [sum_orbitQuotient_autCardInv]
  have hcard : (Nat.card (MulAction.orbitRel.Quotient G X) : ℚ) =
      ∑ _ω : MulAction.orbitRel.Quotient G X, (1 : ℚ) := by simp [Nat.card_eq_fintype_card]
  rw [hcard]
  constructor
  · intro heq x
    have hterm := (Finset.sum_eq_sum_iff_of_le fun ω _ ↦ autCardInv_orbit_le_one ω).mp heq
      (_root_.Quotient.mk (MulAction.orbitRel G X) x) (Finset.mem_univ _)
    rw [autCardInv_orbitQuotientEquivIsomorphismClasses_mk, inv_eq_one, Nat.cast_eq_one] at hterm
    exact Subgroup.card_eq_one.mp hterm
  · intro hfree
    refine Finset.sum_congr rfl fun ω _ ↦ _root_.Quotient.inductionOn ω fun x ↦ ?_
    rw [autCardInv_orbitQuotientEquivIsomorphismClasses_mk, hfree x, Subgroup.card_bot,
      Nat.cast_one, inv_one]

/-- Non-vacuity positive witness: the left regular action of `Multiplicative (ZMod 2)` achieves
equality `homotopyCard (ActionCategory G X) = Nat.card (orbitRel.Quotient G X)`. -/
theorem exists_nontrivial_homotopyCard_actionCategory_eq_card_orbits :
    ∃ (G X : Type) (_ : Group G) (_ : Finite G) (_ : Nontrivial G)
      (_ : MulAction G X) (_ : Finite X) (_ : Nontrivial X),
      homotopyCard (ActionCategory G X) = Nat.card (MulAction.orbitRel.Quotient G X) := by
  refine ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 2), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [homotopyCard_actionCategory_eq_card_orbits_iff]
  intro x; ext g; simp

/-- Non-tautology negative witness: the trivial action of `Multiplicative (ZMod 2)` on `ZMod 2`
satisfies `homotopyCard (ActionCategory G X) < Nat.card (orbitRel.Quotient G X)`. -/
theorem exists_nontrivial_homotopyCard_actionCategory_lt_card_orbits :
    ∃ (G X : Type) (_ : Group G) (_ : Finite G) (_ : Nontrivial G)
      (_ : MulAction G X) (_ : Finite X) (_ : Nontrivial X),
      homotopyCard (ActionCategory G X) < Nat.card (MulAction.orbitRel.Quotient G X) := by
  let _ : SMul (Multiplicative (ZMod 2)) (ZMod 2) := ⟨fun _ x ↦ x⟩
  let act : MulAction (Multiplicative (ZMod 2)) (ZMod 2) :=
    { one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let _ : MulAction (Multiplicative (ZMod 2)) (ZMod 2) := act
  refine ⟨Multiplicative (ZMod 2), ZMod 2, inferInstance, inferInstance,
    inferInstance, act, inferInstance, inferInstance, ?_⟩
  refine lt_of_le_of_ne
    (homotopyCard_actionCategory_le_card_orbits (Multiplicative (ZMod 2)) (ZMod 2)) ?_
  rw [ne_eq, homotopyCard_actionCategory_eq_card_orbits_iff]
  intro hfree
  have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ MulAction.stabilizer _ (0 : ZMod 2) :=
    MulAction.mem_stabilizer_iff.mpr rfl
  rw [hfree 0, Subgroup.mem_bot] at hmem
  exact one_ne_zero (Multiplicative.ofAdd.injective hmem)

end ActionGroupoid
end Groupoid
end CategoryTheory

/-! ### Conjugation action on `Hom(π, G)` and flat principal bundle functor groupoid -/

namespace MonoidHom

/-- Wrapper around `π →* G` carrying the left conjugation action `(g • φ) γ = g * φ γ * g⁻¹`
without creating a typeclass diamond against `CommGroup (π →* G)` when `G` is abelian. -/
@[ext] structure ConjHom (π : Type u₁) (G : Type u₂) [Monoid π] [Group G] where
  /-- The underlying monoid homomorphism `π →* G`. -/
  toMonoidHom : π →* G

namespace ConjHom

variable {π : Type u₁} {G : Type u₂} [Monoid π] [Group G]

/-- Coercion of `ConjHom π G` to functions `π → G`. -/
instance instFunLike : FunLike (ConjHom π G) π G where
  coe φ := φ.toMonoidHom
  coe_injective _ _ h := by ext x; exact congrFun h x

/-- `ConjHom π G` is a `MonoidHomClass` from `π` to `G`. -/
instance instMonoidHomClass : MonoidHomClass (ConjHom π G) π G where
  map_mul φ := φ.toMonoidHom.map_mul'
  map_one φ := φ.toMonoidHom.map_one'

/-- Coercing `φ.toMonoidHom` to a function agrees with coercing `φ`. -/
@[simp] theorem coe_toMonoidHom (φ : ConjHom π G) : (φ.toMonoidHom : π → G) = φ := rfl

/-- Evaluating `φ.toMonoidHom` at `x` equals `φ x`. -/
@[simp] theorem toMonoidHom_apply (φ : ConjHom π G) (x : π) : φ.toMonoidHom x = φ x := rfl

/-- Evaluating `⟨f⟩ : ConjHom π G` at `x` equals `f x`. -/
@[simp] theorem mk_apply (f : π →* G) (x : π) : (⟨f⟩ : ConjHom π G) x = f x := rfl

/-- Two elements of `ConjHom π G` are equal if they agree pointwise on `π`. -/
@[ext] theorem ext_apply {φ ψ : ConjHom π G} (h : ∀ x : π, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Two elements of `ConjHom π G` are equal if and only if they agree pointwise on `π`. -/
add_decl_doc PaperLib.MonoidHom.ConjHom.ext_apply_iff

variable (π G) in
/-- Canonical bijection between `PaperLib.MonoidHom.ConjHom π G` and `π →* G`. -/
def equiv : ConjHom π G ≃ (π →* G) := ⟨toMonoidHom, fun f ↦ ⟨f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `equiv π G` extracts the underlying monoid homomorphism `φ.toMonoidHom`. -/
@[simp] theorem equiv_apply (φ : ConjHom π G) : equiv π G φ = φ.toMonoidHom := by rfl

/-- `(equiv π G).symm` wraps a monoid homomorphism `f : π →* G` as `⟨f⟩`. -/
@[simp] theorem equiv_symm_apply (f : π →* G) : (equiv π G).symm f = ⟨f⟩ := by rfl

/-- `ConjHom π G` is finite whenever `π →* G` is finite. -/
instance instFinite [Finite (π →* G)] : Finite (ConjHom π G) :=
  Finite.of_equiv (π →* G) (equiv π G).symm

/-- Pointwise conjugation scalar multiplication `(g • φ) γ = g * φ γ * g⁻¹` on `ConjHom π G`. -/
instance instSMul : SMul G (ConjHom π G) where
  smul g φ := ⟨⟨⟨fun x ↦ g * φ x * g⁻¹, by simp⟩, fun _ _ ↦ by simp [mul_assoc]⟩⟩

/-- Definitional formula for the conjugation action `g • φ` on `ConjHom π G`. -/
theorem smul_def (g : G) (φ : ConjHom π G) :
    g • φ = ⟨⟨⟨fun x ↦ g * φ x * g⁻¹, by simp⟩, fun _ _ ↦ by simp [mul_assoc]⟩⟩ := rfl

/-- Pointwise evaluation of the conjugation action: `(g • φ) x = g * φ x * g⁻¹`. -/
@[simp, grind =] theorem smul_apply (g : G) (φ : ConjHom π G) (x : π) :
    (g • φ) x = g * φ x * g⁻¹ := rfl

/-- Pointwise conjugation left `G`-action on `ConjHom π G`. -/
instance instMulAction : MulAction G (ConjHom π G) where
  one_smul φ := by ext x; simp
  mul_smul g h φ := by ext x; simp [mul_assoc]

end ConjHom
end MonoidHom

namespace CategoryTheory.SingleObj

open _root_.CategoryTheory _root_.CategoryTheory.SingleObj

section FlatBundles

variable (π : Type u₁) (G : Type u₂) [Monoid π] [Group G]

/-- Comparison functor `(SingleObj π ⥤ SingleObj G) ⥤ ActionCategory G (ConjHom π G)`. -/
def functorToAction : (SingleObj π ⥤ SingleObj G) ⥤ ActionCategory G (MonoidHom.ConjHom π G) where
  obj F := ActionCategory.objEquiv G (MonoidHom.ConjHom π G) ⟨(SingleObj.mapHom π G).symm F⟩
  map {F₁ F₂} η :=
    have hsmul :
        η.app (SingleObj.star π) • (⟨(SingleObj.mapHom π G).symm F₁⟩ : MonoidHom.ConjHom π G) =
          ⟨(SingleObj.mapHom π G).symm F₂⟩ := by
      ext γ
      have hnat : F₁.map γ ≫ η.app (SingleObj.star π) = η.app (SingleObj.star π) ≫ F₂.map γ :=
        η.naturality (X := SingleObj.star π) (Y := SingleObj.star π) γ
      change η.app (SingleObj.star π) * F₁.map γ = F₂.map γ * η.app (SingleObj.star π) at hnat
      change η.app (SingleObj.star π) * F₁.map γ * (η.app (SingleObj.star π))⁻¹ = F₂.map γ
      exact (eq_mul_inv_of_mul_eq hnat.symm).symm
    Functor.Elements.homMk (η.app (SingleObj.star π)) hsmul
  map_id _ := Functor.Elements.hom_ext rfl
  map_comp _ _ := Functor.Elements.hom_ext rfl

/-- On objects, `functorToAction π G` recovers the homomorphism `(SingleObj.mapHom π G).symm F`. -/
@[simp] theorem functorToAction_obj_back_toMonoidHom (F : SingleObj π ⥤ SingleObj G) :
    ((functorToAction π G).obj F).back.toMonoidHom = (SingleObj.mapHom π G).symm F := by rfl

/-- On morphisms, `functorToAction π G` extracts the component `η.app (SingleObj.star π)`. -/
@[simp] theorem functorToAction_map_hom {F₁ F₂ : SingleObj π ⥤ SingleObj G} (η : F₁ ⟶ F₂) :
    ((functorToAction π G).map η).hom = η.app (SingleObj.star π) := by rfl

/-- Inverse comparison functor `ActionCategory G (ConjHom π G) ⥤ (SingleObj π ⥤ SingleObj G)`. -/
def actionToFunctor : ActionCategory G (MonoidHom.ConjHom π G) ⥤ (SingleObj π ⥤ SingleObj G) where
  obj p := SingleObj.mapHom π G p.back.toMonoidHom
  map {p₁ p₂} f :=
    { app := fun _ ↦ f.hom
      naturality := fun {_ _} γ ↦ by
        have hf : f.hom • p₁.back = p₂.back := f.map_val
        have hγ : f.hom * p₁.back γ * f.hom⁻¹ = p₂.back γ := congrArg (· γ) hf
        change f.hom * p₁.back γ = p₂.back γ * f.hom
        rw [← hγ, mul_assoc, inv_mul_cancel, mul_one] }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- On objects, `actionToFunctor π G` maps `p` to `SingleObj.mapHom π G p.back.toMonoidHom`. -/
@[simp] theorem actionToFunctor_obj (p : ActionCategory G (MonoidHom.ConjHom π G)) :
    (actionToFunctor π G).obj p = SingleObj.mapHom π G p.back.toMonoidHom := by rfl

/-- On morphisms, `actionToFunctor π G` sends `f` to the constant natural transformation `f.hom`.
-/
@[simp] theorem actionToFunctor_map_app {p₁ p₂ : ActionCategory G (MonoidHom.ConjHom π G)}
    (f : p₁ ⟶ p₂) (x : SingleObj π) : ((actionToFunctor π G).map f).app x = f.hom := by rfl

/-- **Moduli Groupoid of Flat Principal Bundles**: canonical equivalence of groupoids between the
functor groupoid `SingleObj π ⥤ SingleObj G` and the conjugation action groupoid
`ActionCategory G (MonoidHom.ConjHom π G)`. -/
def singleObjFunctorEquivalence :
    (SingleObj π ⥤ SingleObj G) ≌ ActionCategory G (MonoidHom.ConjHom π G) where
  functor := functorToAction π G
  inverse := actionToFunctor π G
  unitIso := NatIso.ofComponents
    (fun F ↦
      let idEnd : F ⟶ F :=
        { app := fun _ ↦ (1 : G)
          naturality := fun {X Y} γ ↦ by
            cases X; cases Y; change (1 : G) * F.map γ = F.map γ * (1 : G); rw [one_mul, mul_one] }
      { hom := idEnd, inv := idEnd
        hom_inv_id := by ext; exact mul_one (1 : G)
        inv_hom_id := by ext; exact mul_one (1 : G) })
    (fun {_ _} η ↦ by
      ext x; cases x; exact (one_mul (η.app _)).trans (mul_one (η.app _)).symm)
  counitIso := NatIso.ofComponents
    (fun p ↦ ⟨Functor.Elements.homMk (1 : G) (one_smul G p.back),
      Functor.Elements.homMk (1 : G) (one_smul G p.back),
      Functor.Elements.hom_ext (mul_one (1 : G)), Functor.Elements.hom_ext (mul_one (1 : G))⟩)
    (fun {_ _} f ↦ Functor.Elements.hom_ext <| (one_mul f.hom).trans (mul_one f.hom).symm)
  functor_unitIso_comp _ := Functor.Elements.hom_ext (mul_one (1 : G))

/-- The forward functor of `singleObjFunctorEquivalence π G` is `functorToAction π G`. -/
@[simp] theorem singleObjFunctorEquivalence_functor :
    (singleObjFunctorEquivalence π G).functor = functorToAction π G := by rfl

/-- The inverse functor of `singleObjFunctorEquivalence π G` is `actionToFunctor π G`. -/
@[simp] theorem singleObjFunctorEquivalence_inverse :
    (singleObjFunctorEquivalence π G).inverse = actionToFunctor π G := by rfl

open scoped PaperLib.CategoryTheory.ActionCategory in
/-- If `π →* G` is finite, `SingleObj π ⥤ SingleObj G` has finitely many isomorphism classes. -/
scoped instance instFiniteQuotientIsIsomorphicSetoidSingleObjFunctor [Finite (π →* G)] :
    Finite (_root_.Quotient (isIsomorphicSetoid (SingleObj π ⥤ SingleObj G))) :=
  Equivalence.finite_isomorphismClasses (singleObjFunctorEquivalence π G)

open scoped PaperLib.CategoryTheory.ActionCategory in
/-- If `G` is finite, every functor `SingleObj π ⥤ SingleObj G` has finite automorphism group. -/
scoped instance instFiniteAutSingleObjFunctor [Finite G] (F : SingleObj π ⥤ SingleObj G) :
    Finite (Aut F) := Equivalence.finite_aut (singleObjFunctorEquivalence π G) F

end FlatBundles
end CategoryTheory.SingleObj

namespace CategoryTheory.Groupoid

open _root_.CategoryTheory
open scoped PaperLib.CategoryTheory.ActionCategory PaperLib.CategoryTheory.SingleObj

/-- **Homotopy Cardinality of the Flat-Bundle Functor Groupoid**: for a monoid `π` and a finite
group `G` with `Finite (π →* G)`, the homotopy cardinality of `SingleObj π ⥤ SingleObj G` equals
`(Nat.card (π →* G) : ℚ) / (Nat.card G : ℚ)`. -/
@[simp] theorem homotopyCard_singleObj_functor (π : Type u₁) (G : Type u₂)
    [Monoid π] [Group G] [Finite G] [Finite (π →* G)] :
    homotopyCard (SingleObj π ⥤ SingleObj G) =
      (Nat.card (π →* G) : ℚ) / (Nat.card G : ℚ) := by
  rw [homotopyCard_congr (SingleObj.singleObjFunctorEquivalence π G),
    homotopyCard_actionCategory, Nat.card_congr (MonoidHom.ConjHom.equiv π G)]

end CategoryTheory.Groupoid

/-! ### Inertia $G$-set, categorified Burnside theorem, and commuting pairs -/

namespace MulAction

open _root_.MulAction

/-- Point of the **inertia $G$-set** $\Lambda_G(X) = \{(g, x) \in G \times X : g \cdot x = x\}$. -/
@[ext] structure InertiaPoint (G : Type u₁) (X : Type u₂) [SMul G X] where
  /-- The acting element fixing `point`. -/
  elem : G
  /-- The fixed point in `X`. -/
  point : X
  /-- Invariance condition `elem • point = point`. -/
  smul_eq : elem • point = point

/-- The acting element `p.elem` fixes `p.point`. -/
@[simp] theorem InertiaPoint.smul_point {G : Type u₁} {X : Type u₂} [SMul G X]
    (p : InertiaPoint G X) : p.elem • p.point = p.point := p.smul_eq

section MonoidInertia

variable {G : Type u₁} {X : Type u₂} [Monoid G] [MulAction G X]

variable (G X) in
/-- Projecting onto the first coordinate identifies `InertiaPoint G X` bijectively with the
disjoint union $\bigsqcup_{g \in G} X^g$ (`Σ g : G, fixedBy X g`). -/
def inertiaPointEquivSigmaFixedBy : InertiaPoint G X ≃ Σ g : G, fixedBy X g :=
  ⟨fun p ↦ ⟨p.elem, ⟨p.point, p.smul_eq⟩⟩, fun q ↦ ⟨q.1, q.2.val, q.2.property⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The first component of `inertiaPointEquivSigmaFixedBy G X p` is `p.elem`. -/
@[simp] theorem inertiaPointEquivSigmaFixedBy_apply_fst (p : InertiaPoint G X) :
    (inertiaPointEquivSigmaFixedBy G X p).1 = p.elem := by rfl

/-- The second component of `inertiaPointEquivSigmaFixedBy G X p` has underlying point `p.point`. -/
@[simp] theorem inertiaPointEquivSigmaFixedBy_apply_snd_coe (p : InertiaPoint G X) :
    ((inertiaPointEquivSigmaFixedBy G X p).2 : X) = p.point := by rfl

/-- The acting element of `(inertiaPointEquivSigmaFixedBy G X).symm q` is `q.1`. -/
@[simp] theorem inertiaPointEquivSigmaFixedBy_symm_apply_elem (q : Σ g : G, fixedBy X g) :
    ((inertiaPointEquivSigmaFixedBy G X).symm q).elem = q.1 := by rfl

/-- The fixed point of `(inertiaPointEquivSigmaFixedBy G X).symm q` is `q.2.1`. -/
@[simp] theorem inertiaPointEquivSigmaFixedBy_symm_apply_point (q : Σ g : G, fixedBy X g) :
    ((inertiaPointEquivSigmaFixedBy G X).symm q).point = q.2.val := by rfl

/-- `InertiaPoint G X` is finite whenever `G` and `X` are finite. -/
instance instFiniteInertiaPoint [Finite G] [Finite X] : Finite (InertiaPoint G X) :=
  Finite.of_equiv (Σ g : G, fixedBy X g) (inertiaPointEquivSigmaFixedBy G X).symm

variable (G X) in
/-- The cardinality of `InertiaPoint G X` equals $\sum_{g \in G} \lvert X^g \rvert$. -/
theorem card_inertiaPoint_eq_sum_card_fixedBy [Finite G] [Finite X] :
    Nat.card (InertiaPoint G X) =
      let _ := Fintype.ofFinite G
      ∑ g : G, Nat.card (fixedBy X g) := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite X
  change Nat.card (InertiaPoint G X) = ∑ g : G, Nat.card (fixedBy X g)
  rw [Nat.card_congr (inertiaPointEquivSigmaFixedBy G X), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card.symm

end MonoidInertia

section GroupInertia

variable {G : Type u₁} {X : Type u₂} [Group G] [MulAction G X]

namespace InertiaPoint

/-- Simultaneous conjugation-and-translation scalar multiplication
$h \cdot (g, x) = (h g h^{-1}, h \cdot x)$ on `InertiaPoint G X`. -/
instance instSMul : SMul G (InertiaPoint G X) where
  smul h p := ⟨h * p.elem * h⁻¹, h • p.point, by rw [mul_smul, mul_smul, inv_smul_smul, p.smul_eq]⟩

/-- Definitional formula for the action `h • p` on `InertiaPoint G X`. -/
theorem smul_def (h : G) (p : InertiaPoint G X) :
    h • p = ⟨h * p.elem * h⁻¹, h • p.point,
      by rw [mul_smul, mul_smul, inv_smul_smul, p.smul_eq]⟩ := rfl

/-- The acting element of `h • p` is the conjugate `h * p.elem * h⁻¹`. -/
@[simp, grind =] theorem smul_elem (h : G) (p : InertiaPoint G X) :
    (h • p).elem = h * p.elem * h⁻¹ := rfl

/-- The fixed point of `h • p` is the translate `h • p.point`. -/
@[simp, grind =] theorem smul_point_apply (h : G) (p : InertiaPoint G X) :
    (h • p).point = h • p.point := rfl

/-- Left `G`-action $h \cdot (g, x) = (h g h^{-1}, h \cdot x)$ on `InertiaPoint G X`. -/
instance instMulAction : MulAction G (InertiaPoint G X) where
  one_smul p := by ext <;> simp
  mul_smul g h p := by ext <;> simp [mul_assoc, mul_smul]

/-- `h` fixes `(g, x)` if and only if `g` and `h` commute and `h • x = x`. -/
@[simp] theorem smul_eq_self_iff {h : G} {p : InertiaPoint G X} :
    h • p = p ↔ Commute p.elem h ∧ h • p.point = p.point := by
  rw [InertiaPoint.ext_iff, smul_elem, smul_point_apply]
  exact and_congr_left' <| mul_inv_eq_iff_eq_mul.trans eq_comm

/-- `(g, x)` lies in `fixedBy _ h` iff `g` and `h` commute and `h • x = x`. -/
theorem mem_fixedBy_iff {h : G} {p : InertiaPoint G X} :
    p ∈ fixedBy (InertiaPoint G X) h ↔ Commute p.elem h ∧ h • p.point = p.point :=
  smul_eq_self_iff

/-- Fixed points of `h : G` on `InertiaPoint G X` decompose over elements `g` commuting with `h`
into common fixed points $X^g \cap X^h$. -/
def fixedByEquivSigma (h : G) :
    fixedBy (InertiaPoint G X) h ≃
      Σ g : {g : G // Commute g h}, {x : X // g.val • x = x ∧ h • x = x} :=
  ⟨fun p ↦ ⟨⟨p.val.elem, (mem_fixedBy_iff.mp p.property).1⟩,
      ⟨p.val.point, p.val.smul_eq, (mem_fixedBy_iff.mp p.property).2⟩⟩,
    fun q ↦ ⟨⟨q.1.val, q.2.val, q.2.property.1⟩, mem_fixedBy_iff.mpr ⟨q.1.property,
      q.2.property.2⟩⟩,
    fun _ ↦ by ext <;> rfl, fun _ ↦ rfl⟩

end InertiaPoint

variable (G X) in
/-- **Coarse Inertia Orbit and Commuting-Pair Formula**: for a finite group `G` acting on a finite
type `X`, $\lvert G \rvert \cdot \lvert \Lambda_G(X) / G \rvert =
\sum_{g h = h g} \lvert X^g \cap X^h \rvert$. -/
theorem card_mul_card_orbits_inertiaPoint_eq_sum_commute [Finite G] [Finite X] :
    Nat.card G * Nat.card (orbitRel.Quotient G (InertiaPoint G X)) =
      let _ := Fintype.ofFinite {q : G × G // Commute q.1 q.2}
      ∑ p : {q : G × G // Commute q.1 q.2},
        Nat.card {x : X // p.val.1 • x = x ∧ p.val.2 • x = x} := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (InertiaPoint G X)
  let _ := Fintype.ofFinite (orbitRel.Quotient G (InertiaPoint G X))
  let _ := Fintype.ofFinite {q : G × G // Commute q.1 q.2}
  change Nat.card G * Nat.card (orbitRel.Quotient G (InertiaPoint G X)) =
    ∑ p : {q : G × G // Commute q.1 q.2}, Nat.card {x : X // p.val.1 • x = x ∧ p.val.2 • x = x}
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm,
    ← sum_card_fixedBy_eq_card_orbits_mul_card_group G (InertiaPoint G X)]
  have h1 : ∀ h : G, Fintype.card (fixedBy (InertiaPoint G X) h) =
      ∑ g : {g : G // Commute g h}, Nat.card {x : X // g.val • x = x ∧ h • x = x} := fun h ↦ by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (InertiaPoint.fixedByEquivSigma h),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card.symm
  simp_rw [h1, ← Fintype.sum_sigma (fun s : Σ h : G, {g : G // Commute g h} ↦
    Nat.card {x : X // s.2.val • x = x ∧ s.1 • x = x})]
  exact Fintype.sum_equiv
    ⟨fun ⟨h, g, hgh⟩ ↦ ⟨(g, h), hgh⟩, fun ⟨⟨g, h⟩, hgh⟩ ↦ ⟨h, g, hgh⟩,
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩ _ _ (fun _ ↦ rfl)

end GroupInertia

section PUnitEquiv

/-- Over `PUnit`, `InertiaPoint G PUnit` is canonically in bijection with `G` via `p ↦ p.elem`. -/
def inertiaPointPUnitEquiv (G : Type u₁) : InertiaPoint G PUnit ≃ G :=
  ⟨InertiaPoint.elem, fun g ↦ ⟨g, PUnit.unit, rfl⟩, fun _ ↦ by ext; rfl, fun _ ↦ rfl⟩

/-- Applying `inertiaPointPUnitEquiv G` extracts `p.elem`. -/
@[simp] theorem inertiaPointPUnitEquiv_apply {G : Type u₁} (p : InertiaPoint G PUnit) :
    inertiaPointPUnitEquiv G p = p.elem := by rfl

/-- The acting element of `(inertiaPointPUnitEquiv G).symm g` is `g`. -/
@[simp] theorem inertiaPointPUnitEquiv_symm_apply_elem {G : Type u₁} (g : G) :
    ((inertiaPointPUnitEquiv G).symm g).elem = g := by rfl

end PUnitEquiv

section PUnitInertia

variable {G : Type u₁} [Group G]

/-- Under `inertiaPointPUnitEquiv G`, the inertia `G`-action corresponds to conjugation in `G`. -/
theorem inertiaPointPUnitEquiv_smul (h : G) (p : InertiaPoint G PUnit) :
    inertiaPointPUnitEquiv G (h • p) = h * inertiaPointPUnitEquiv G p * h⁻¹ := by rfl

variable (G) in
/-- Orbits of `G` on `InertiaPoint G PUnit` are canonically in bijection with `ConjClasses G`. -/
def orbitInertiaPointPUnitEquivConjClasses :
    orbitRel.Quotient G (InertiaPoint G PUnit) ≃ ConjClasses G where
  toFun := _root_.Quotient.lift (fun p ↦ ConjClasses.mk p.elem) (fun p q ⟨h, hpq⟩ ↦ by
    rw [ConjClasses.mk_eq_mk_iff_isConj, ← congrArg InertiaPoint.elem hpq]
    exact (isConj_iff.mpr ⟨h, rfl⟩).symm)
  invFun := _root_.Quotient.lift
    (fun g ↦ _root_.Quotient.mk (orbitRel G (InertiaPoint G PUnit)) ⟨g, PUnit.unit, rfl⟩)
    (fun _ _ hconj ↦ by
      obtain ⟨h, rfl⟩ := isConj_iff.mp hconj
      exact _root_.Quotient.sound ⟨h⁻¹, by ext; simp [mul_assoc]⟩)
  left_inv q := _root_.Quotient.inductionOn q fun _ ↦ by
    apply congrArg (_root_.Quotient.mk (orbitRel G (InertiaPoint G PUnit))); ext; rfl
  right_inv c := _root_.Quotient.inductionOn c fun _ ↦ rfl

/-- `orbitInertiaPointPUnitEquivConjClasses G` sends the orbit of `p` to `ConjClasses.mk p.elem`. -/
@[simp] theorem orbitInertiaPointPUnitEquivConjClasses_mk (p : InertiaPoint G PUnit) :
    orbitInertiaPointPUnitEquivConjClasses G
        (_root_.Quotient.mk (orbitRel G (InertiaPoint G PUnit)) p) =
      ConjClasses.mk p.elem := by rfl

variable (G) in
/-- **Commuting-Pair Count Formula**: `Nat.card {q : G × G // Commute q.1 q.2} =
Nat.card G * Nat.card (ConjClasses G)` (bridging `card_comm_eq_card_conjClasses_mul_card`). -/
theorem card_commute_pairs_eq_card_mul_card_conjClasses :
    Nat.card {q : G × G // Commute q.1 q.2} = Nat.card G * Nat.card (ConjClasses G) := by
  rw [card_comm_eq_card_conjClasses_mul_card, mul_comm]

end PUnitInertia
end MulAction

namespace CategoryTheory.Groupoid

open _root_.CategoryTheory
open scoped PaperLib.CategoryTheory.ActionCategory

/-- **Categorified Burnside Theorem**: for a finite group `G` acting on a finite type `X`, the
homotopy cardinality of the inertia action groupoid `ActionCategory G (MulAction.InertiaPoint G X)`
equals the coarse orbit count `Nat.card (_root_.MulAction.orbitRel.Quotient G X)`. -/
theorem homotopyCard_actionCategory_inertiaPoint (G : Type u₁) (X : Type u₂)
    [Group G] [Finite G] [_root_.MulAction G X] [Finite X] :
    homotopyCard (ActionCategory G (MulAction.InertiaPoint G X)) =
      Nat.card (_root_.MulAction.orbitRel.Quotient G X) := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (_root_.MulAction.orbitRel.Quotient G X)
  have hGne : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [homotopyCard_actionCategory, div_eq_iff hGne]
  have hsum : Nat.card (MulAction.InertiaPoint G X) =
      Nat.card (_root_.MulAction.orbitRel.Quotient G X) * Nat.card G := by
    rw [MulAction.card_inertiaPoint_eq_sum_card_fixedBy G X]
    simpa only [Nat.card_eq_fintype_card] using
      _root_.MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  exact_mod_cast hsum

end CategoryTheory.Groupoid

end PaperLib
