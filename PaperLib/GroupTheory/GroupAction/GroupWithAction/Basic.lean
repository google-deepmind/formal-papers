module

public import PaperLib.GroupTheory.GroupAction.GroupWithAction.Multiplicative
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Data.Fintype.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Groups with Action

This module develops the foundational algebraic and categorical theory of **groups with action**
($\mathbf{Gr}^\bullet$), introduced by Datuashvili and Loday as algebraic models for non-abelian
cohomology and internal actions in semi-abelian varieties, together with its canonical equivalence
with multiplicative groups with left self-action (`PaperLib.MulGroupWithAction`), all under
standard Lean axioms:

- **Groups with action** (`PaperLib.GroupWithAction`): additive (not necessarily commutative)
  groups $G$ equipped with a right self-action $(g, h) \mapsto g^h$ (`PaperLib.GroupWithAction.act`)
  acting by group automorphisms $(g + g')^h = g^h + (g')^h$, $(g^h)^{h'} = g^{h + h'}$, and
  $g^0 = g$, together with the dual left self-action ${}^h g = g^{-h}$
  (`PaperLib.GroupWithAction.dualAct`) and bundled additive automorphisms
  `PaperLib.GroupWithAction.actAddEquiv`.
- **Morphisms and equivalences** (`PaperLib.GroupWithActionHomClass`,
  `PaperLib.GroupWithActionHom`, `PaperLib.GroupWithActionEquiv`): additive homomorphisms and
  isomorphisms preserving the self-action, equipped with composition, zero morphisms, binary product
  projections, injections, universal pairing (`PaperLib.GroupWithActionHom.prodMk`), and
  `PaperLib.GroupWithActionEquiv.ofBijective`.
- **Subobjects, ideals, and quotients** (`PaperLib.GroupWithActionSubobj`,
  `PaperLib.GroupWithActionIdeal`, `PaperLib.GroupWithActionIdeal.Quotient`): action-closed
  subgroups and normal ideals $I \trianglelefteq G$ satisfying $n^y \in I$ and $-x + x^m \in I$,
  complete lattice structures, closures, kernels, coset quotients $G / I$, and the universal
  quotient homomorphism `PaperLib.GroupWithActionIdeal.liftHom`.
- **Canonical constructions and concrete category** (`PaperLib.WithTrivialSelfAct`,
  `PaperLib.WithConjSelfAct`, `PaperLib.GrpWithActionCat`): trivial and conjugation self-action
  type synonyms, `PUnit` and `Prod` instances, and the concrete category `PaperLib.GrpWithActionCat`
  with zero morphisms, zero object, categorical binary products
  (`PaperLib.GrpWithActionCat.prodFan`, `PaperLib.GrpWithActionCat.isLimitProdFan`), and
  isomorphism and monomorphism characterizations.
- **Equivalence with multiplicative left self-actions** (`PaperLib.Additive.instGroupWithAction`,
  `PaperLib.Multiplicative.instMulGroupWithAction`, `PaperLib.MulGroupWithActionHom.toAdditive`,
  `PaperLib.GroupWithActionHom.toMultiplicative`): canonical translation between right-acting
  additive groups `PaperLib.GroupWithAction` and left-acting multiplicative groups
  `PaperLib.MulGroupWithAction` across objects, morphisms, subobjects, and ideals.

## Main definitions

* `PaperLib.GroupWithAction`, `PaperLib.GroupWithAction.dualAct`,
  `PaperLib.GroupWithAction.actAddEquiv`, `PaperLib.PUnit.instGroupWithAction`,
  `PaperLib.Prod.instGroupWithAction`.
* `PaperLib.GroupWithActionHomClass`, `PaperLib.GroupWithActionHom`,
  `PaperLib.GroupWithActionHom.id`, `PaperLib.GroupWithActionHom.comp`,
  `PaperLib.GroupWithActionHom.prodMk`, `PaperLib.GroupWithActionEquiv`,
  `PaperLib.GroupWithActionEquiv.ofBijective`.
* `PaperLib.GroupWithActionSubobj`, `PaperLib.GroupWithActionSubobj.closure`,
  `PaperLib.GroupWithActionSubobj.subtypeHom`, `PaperLib.GroupWithActionHom.kerSubobj`,
  `PaperLib.GroupWithActionHom.eqLocusSubobj`.
* `PaperLib.GroupWithActionIdeal`, `PaperLib.GroupWithActionIdeal.closure`,
  `PaperLib.GroupWithActionHom.kerIdeal`, `PaperLib.GroupWithActionIdeal.Quotient`,
  `PaperLib.GroupWithActionIdeal.mkHom`, `PaperLib.GroupWithActionIdeal.liftHom`.
* `PaperLib.WithTrivialSelfAct`, `PaperLib.WithConjSelfAct`, `PaperLib.GrpWithActionCat`,
  `PaperLib.GrpWithActionCat.prodFan`, `PaperLib.GrpWithActionCat.isLimitProdFan`,
  `PaperLib.GrpWithActionCat.instHasBinaryProducts`.
* `PaperLib.Additive.instGroupWithAction`, `PaperLib.Multiplicative.instMulGroupWithAction`,
  `PaperLib.MulGroupWithActionHom.toAdditive`, `PaperLib.GroupWithActionHom.toMultiplicative`,
  `PaperLib.MulGroupWithAction.IsSubobject.toSubobj`, `PaperLib.MulGroupWithAction.IsIdeal.toIdeal`.

## Main results

* `PaperLib.GroupWithAction.zero_act`, `PaperLib.GroupWithAction.neg_act`,
  `PaperLib.GroupWithAction.sub_act`, `PaperLib.GroupWithAction.act_neg_cancel`,
  `PaperLib.GroupWithAction.neg_act_cancel`, `PaperLib.GroupWithAction.act_injective`,
  `PaperLib.GroupWithAction.act_surjective`, `PaperLib.GroupWithAction.dualAct_add_left`:
  elementary cancellation, distributivity, and dual left-action laws.
* `PaperLib.GroupWithActionHom.prodMk_unique`,
  `PaperLib.GroupWithActionHom.comp_fst_and_comp_snd_iff`,
  `PaperLib.GroupWithActionIdeal.kerIdeal_mkHom`,
  `PaperLib.GroupWithActionIdeal.eq_liftHom_of_comp_mkHom_eq`: universal properties of binary
  products and ideal quotients.
* `PaperLib.WithConjSelfAct.dualAct_eq_conj`, `PaperLib.GrpWithActionCat.isIso_iff_bijective`,
  `PaperLib.GrpWithActionCat.mono_iff_injective`: conjugation formula and categorical isomorphism
  and monomorphism characterizations.
* `PaperLib.Additive.act_ofMul`, `PaperLib.Additive.dualAct_ofMul`,
  `PaperLib.Multiplicative.selfAct_ofAdd`, `PaperLib.GroupWithActionIdeal.isIdeal_toSubgroup`:
  equivalence formulas and ideal correspondence between `PaperLib.GroupWithAction` and
  `PaperLib.MulGroupWithAction`.

## References

* T. Datuashvili (1995), *Cohomologically trivial internal categories in categories of groups with
  operations*, Appl. Categ. Structures **3** (3), 221–237, doi:10.1007/bf00878442.
* T. Datuashvili (2002), *Central series for groups with action and Leibniz algebras*,
  Georgian Math. J. **9** (4), 671–682, doi:10.1515/gmj.2002.671.
* T. Datuashvili (2004), *Witt's theorem for groups with action and free Leibniz algebras*,
  Georgian Math. J. **11** (4), 691–712, doi:10.1515/gmj.2004.691.
* T. Datuashvili and T. Şahan (2022a), *Actions and semi-direct products in categories of groups
  with action*, Hacet. J. Math. Stat., doi:10.15672/hujms.1028848.
* T. Datuashvili and T. Şahan (2022b), *Pentactions and action representability in the category of
  reduced groups with action*, Georgian Math. J., doi:10.1515/gmj-2022-2205.
* D. J. S. Robinson (1996), *A Course in the Theory of Groups*, 2nd ed., Grad. Texts in Math.
  **80**, Springer-Verlag, New York, doi:10.1007/978-1-4419-8594-1, ISBN 978-1-4612-6443-9.
* E. Riehl (2017), *Category Theory in Context*, Dover Publications, ISBN 048680903X.

## Tags

group with action, self-acting group, ideal, quotient group, concrete category
-/

public section

namespace PaperLib

universe u

/-! ### 1. Groups with Action and Dual Self-Action -/

/-- A *group with action* is a (not necessarily commutative) additive group `G` equipped with a
right self-action `act : G → G → G` (`(g, h) ↦ g^h`) by additive group automorphisms satisfying
`(g + g')^h = g^h + (g')^h`, `(g^h)^{h'} = g^{h + h'}`, and `g^0 = g`. -/
class GroupWithAction (G : Type*) [AddGroup G] where
  /-- The right self-action `(g, h) ↦ g^h` of `G` on itself. -/
  act : G → G → G
  /-- Right action distributes over addition in the acted-upon argument. -/
  add_act (g g' h : G) : act (g + g') h = act g h + act g' h
  /-- Compatibility of iterated right self-actions with addition of acting elements. -/
  act_add (g h h' : G) : act g (h + h') = act (act g h) h'
  /-- Acting on the right by `0` is the identity on `G`. -/
  act_zero (g : G) : act g 0 = g
attribute [simp, grind =] GroupWithAction.add_act GroupWithAction.act_add GroupWithAction.act_zero

namespace GroupWithAction
section Basic
variable {G : Type*} [AddGroup G] [GroupWithAction G]
/-- Every element of `G` fixes `0` under the right self-action. -/
@[simp, grind =] lemma zero_act (h : G) : act (0 : G) h = 0 :=
  add_left_cancel (a := act (0 : G) h) (by rw [← add_act, zero_add, add_zero])
/-- Right self-action commutes with negation in the first argument. -/
@[simp, grind =] lemma neg_act (g h : G) : act (-g) h = -act g h :=
  eq_neg_of_add_eq_zero_left (by rw [← add_act, neg_add_cancel, zero_act])
/-- Right self-action distributes over subtraction in the first argument. -/
@[simp, grind =] lemma sub_act (g g' h : G) : act (g - g') h = act g h - act g' h := by
  rw [sub_eq_add_neg, add_act, neg_act, ← sub_eq_add_neg]
/-- Acting by `h` followed by `-h` cancels to the identity. -/
@[simp, grind =] lemma act_neg_cancel (g h : G) : act (act g h) (-h) = g := by
  rw [← act_add, add_neg_cancel, act_zero]
/-- Acting by `-h` followed by `h` cancels to the identity. -/
@[simp, grind =] lemma neg_act_cancel (g h : G) : act (act g (-h)) h = g := by
  rw [← act_add, neg_add_cancel, act_zero]
/-- Right self-action by any fixed `h : G` is injective. -/
@[simp] lemma act_injective (h : G) : Function.Injective (fun g : G ↦ act g h) :=
  fun _ _ heq ↦ by simpa [act_neg_cancel] using congrArg (fun x ↦ act x (-h)) heq
/-- Right self-action by any fixed `h : G` is surjective. -/
@[simp] lemma act_surjective (h : G) : Function.Surjective (fun g : G ↦ act g h) :=
  fun g ↦ ⟨act g (-h), neg_act_cancel g h⟩
@[simp, grind =] lemma act_left_inj (h : G) {g₁ g₂ : G} : act g₁ h = act g₂ h ↔ g₁ = g₂ :=
  (act_injective h).eq_iff
@[simp, grind =] lemma act_eq_zero_iff {g : G} (h : G) : act g h = 0 ↔ g = 0 :=
  ⟨fun hg ↦ act_injective h (hg.trans (zero_act h).symm), fun hg ↦ hg ▸ zero_act h⟩
/-- The dual left self-action ${}^h g = g^{-h}$ associated to a group with action. -/
@[expose] def dualAct (h g : G) : G := act g (-h)
/-- Definitional unfolding of `GroupWithAction.dualAct`. -/
lemma dualAct_def (h g : G) : dualAct h g = act g (-h) := rfl
@[simp, grind =] lemma dualAct_zero_left (g : G) : dualAct (0 : G) g = g := by
  rw [dualAct_def, neg_zero, act_zero]
@[simp, grind =] lemma dualAct_zero_right (h : G) : dualAct h (0 : G) = 0 := by
  rw [dualAct_def, zero_act]
@[simp, grind =]
lemma dualAct_add_right (h g g' : G) : dualAct h (g + g') = dualAct h g + dualAct h g' := by
  rw [dualAct_def, add_act, ← dualAct_def, ← dualAct_def]
@[simp, grind =] lemma dualAct_neg_right (h g : G) : dualAct h (-g) = -dualAct h g := by
  rw [dualAct_def, neg_act, ← dualAct_def]
@[simp, grind =]
lemma dualAct_sub_right (h g g' : G) : dualAct h (g - g') = dualAct h g - dualAct h g' := by
  rw [dualAct_def, sub_act, ← dualAct_def, ← dualAct_def]
/-- Left action law ${}^{h + h'} g = {}^h ({}^{h'} g)$ for the dual self-action. -/
@[simp, grind =]
lemma dualAct_add_left (h h' g : G) : dualAct (h + h') g = dualAct h (dualAct h' g) := by
  rw [dualAct_def, neg_add_rev, act_add, ← dualAct_def, ← dualAct_def]
@[simp, grind =] lemma dualAct_neg_left (h g : G) : dualAct (-h) g = act g h := by
  rw [dualAct_def, neg_neg]
@[simp, grind =] lemma dualAct_act_cancel (h g : G) : dualAct h (act g h) = g := by
  rw [dualAct_def, act_neg_cancel]
@[simp, grind =] lemma act_dualAct_cancel (h g : G) : act (dualAct h g) h = g := by
  rw [dualAct_def, neg_act_cancel]
/-- Right self-action by `h : G` packaged as an additive group automorphism `G ≃+ G`. -/
@[expose] def actAddEquiv (h : G) : G ≃+ G where
  toFun g := act g h
  invFun g := dualAct h g
  left_inv := dualAct_act_cancel h
  right_inv := act_dualAct_cancel h
  map_add' g g' := add_act g g' h
@[simp, grind =] lemma actAddEquiv_apply (h g : G) : actAddEquiv h g = act g h := rfl
@[simp, grind =]
lemma actAddEquiv_symm_apply (h g : G) : (actAddEquiv h).symm g = dualAct h g := rfl

end Basic
end GroupWithAction

/-! ### 2. Trivial Unit and Binary Product Instances -/

/-- The trivial additive group `PUnit` carries a unique `GroupWithAction` structure. -/
instance PUnit.instGroupWithAction : GroupWithAction PUnit.{u + 1} where
  act _ _ := 0
  add_act _ _ _ := rfl
  act_add _ _ _ := rfl
  act_zero _ := rfl

namespace Prod
variable {G H : Type*} [AddGroup G] [GroupWithAction G] [AddGroup H] [GroupWithAction H]
/-- Coordinatewise `GroupWithAction` structure on a binary product `G × H`. -/
instance instGroupWithAction : GroupWithAction (G × H) where
  act x y := (GroupWithAction.act x.1 y.1, GroupWithAction.act x.2 y.2)
  add_act x x' y := Prod.ext (GroupWithAction.add_act x.1 x'.1 y.1)
    (GroupWithAction.add_act x.2 x'.2 y.2)
  act_add x y y' := Prod.ext (GroupWithAction.act_add x.1 y.1 y'.1)
    (GroupWithAction.act_add x.2 y.2 y'.2)
  act_zero x := Prod.ext (GroupWithAction.act_zero x.1) (GroupWithAction.act_zero x.2)
@[simp, grind =]
lemma fst_act (x y : G × H) : (GroupWithAction.act x y).1 = GroupWithAction.act x.1 y.1 := rfl
@[simp, grind =]
lemma snd_act (x y : G × H) : (GroupWithAction.act x y).2 = GroupWithAction.act x.2 y.2 := rfl
@[simp, grind =] lemma mk_act (g₁ g₂ : G) (h₁ h₂ : H) :
    GroupWithAction.act (g₁, h₁) (g₂, h₂) =
      (GroupWithAction.act g₁ g₂, GroupWithAction.act h₁ h₂) := rfl
@[simp, grind =] lemma fst_dualAct (x y : G × H) :
    (GroupWithAction.dualAct x y).1 = GroupWithAction.dualAct x.1 y.1 := rfl
@[simp, grind =] lemma snd_dualAct (x y : G × H) :
    (GroupWithAction.dualAct x y).2 = GroupWithAction.dualAct x.2 y.2 := rfl

end Prod

/-! ### 3. Morphisms and Equivalences of Groups with Action -/

/-- `GroupWithActionHomClass F G H` asserts that `F` is a type of additive group homomorphisms
`G → H` preserving `GroupWithAction.act`. -/
class GroupWithActionHomClass (F : Type*) (G H : outParam Type*)
    [AddGroup G] [GroupWithAction G] [AddGroup H] [GroupWithAction H]
    [FunLike F G H] [AddMonoidHomClass F G H] : Prop where
  /-- Preservation of the right self-action. -/
  map_act (f : F) (g h : G) : f (GroupWithAction.act g h) = GroupWithAction.act (f g) (f h)
section HomClassLemmas
variable {F G H : Type*} [AddGroup G] [GroupWithAction G] [AddGroup H] [GroupWithAction H]
  [FunLike F G H] [AddMonoidHomClass F G H] [GroupWithActionHomClass F G H]
@[simp, grind =] lemma map_groupWithAction_act (f : F) (g h : G) :
    f (GroupWithAction.act g h) = GroupWithAction.act (f g) (f h) :=
  GroupWithActionHomClass.map_act f g h
@[simp, grind =] lemma map_groupWithAction_dualAct (f : F) (h g : G) :
    f (GroupWithAction.dualAct h g) = GroupWithAction.dualAct (f h) (f g) := by
  rw [GroupWithAction.dualAct_def, GroupWithAction.dualAct_def, map_groupWithAction_act, map_neg]

end HomClassLemmas

/-- Bundled homomorphism between groups with action, extending `G →+ H`. -/
structure GroupWithActionHom (G H : Type*) [AddGroup G] [GroupWithAction G]
    [AddGroup H] [GroupWithAction H] extends G →+ H where
  /-- Preservation of the right self-action. -/
  map_act' (g h : G) : toFun (GroupWithAction.act g h) = GroupWithAction.act (toFun g) (toFun h)

namespace GroupWithActionHom
section Basic
variable {G H K L : Type*} [AddGroup G] [GroupWithAction G] [AddGroup H] [GroupWithAction H]
  [AddGroup K] [GroupWithAction K] [AddGroup L] [GroupWithAction L]
/-- `FunLike` instance on `GroupWithActionHom G H`. -/
instance instFunLike : FunLike (GroupWithActionHom G H) G H where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- `AddMonoidHomClass` instance on `GroupWithActionHom G H`. -/
@[expose] instance instAddMonoidHomClass : AddMonoidHomClass (GroupWithActionHom G H) G H where
  map_add f := f.map_add'
  map_zero f := f.map_zero'
/-- `GroupWithActionHomClass` instance on `GroupWithActionHom G H`. -/
@[expose] instance instGroupWithActionHomClass :
    GroupWithActionHomClass (GroupWithActionHom G H) G H where
  map_act f := f.map_act'
@[simp, grind =]
lemma coe_toAddMonoidHom (f : GroupWithActionHom G H) : ⇑f.toAddMonoidHom = f := rfl
@[simp, grind =] lemma mk_apply (f : G →+ H)
    (h : ∀ g g' : G, f (GroupWithAction.act g g') = GroupWithAction.act (f g) (f g')) (x : G) :
    (GroupWithActionHom.mk f h) x = f x := rfl
@[simp] lemma toAddMonoidHom_mk (f : G →+ H)
    (h : ∀ g g' : G, f (GroupWithAction.act g g') = GroupWithAction.act (f g) (f g')) :
    (GroupWithActionHom.mk f h).toAddMonoidHom = f := rfl
@[ext] theorem ext {f g : GroupWithActionHom G H} (h : ∀ x : G, f x = g x) : f = g :=
  DFunLike.ext f g h
variable (G) in
/-- The identity morphism of a group with action. -/
@[expose] def id : GroupWithActionHom G G := ⟨AddMonoidHom.id G, fun _ _ ↦ rfl⟩
@[simp, grind =] lemma id_apply (x : G) : GroupWithActionHom.id G x = x := rfl
/-- Composition of morphisms of groups with action. -/
@[expose] def comp (g : GroupWithActionHom H K) (f : GroupWithActionHom G H) :
    GroupWithActionHom G K where
  toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
  map_act' x y := by
    simp only [AddMonoidHom.toFun_eq_coe, AddMonoidHom.comp_apply, coe_toAddMonoidHom,
      map_groupWithAction_act]
@[simp, grind =] lemma comp_apply (g : GroupWithActionHom H K) (f : GroupWithActionHom G H)
    (x : G) : g.comp f x = g (f x) := rfl
@[simp] lemma comp_id (f : GroupWithActionHom G H) : f.comp (id G) = f := by ext; rfl
@[simp] lemma id_comp (f : GroupWithActionHom G H) : (id H).comp f = f := by ext; rfl
/-- Associativity of composition of `GroupWithActionHom`s. -/
lemma comp_assoc (h : GroupWithActionHom K L) (g : GroupWithActionHom H K)
    (f : GroupWithActionHom G H) : (h.comp g).comp f = h.comp (g.comp f) := rfl
/-- The zero morphism `G → H` sending every element to `0`. -/
instance instZero : Zero (GroupWithActionHom G H) where
  zero := { toAddMonoidHom := 0, map_act' := fun _ _ ↦ (GroupWithAction.zero_act 0).symm }
/-- `Inhabited` instance on `GroupWithActionHom G H` via `0`. -/
instance instInhabited : Inhabited (GroupWithActionHom G H) := ⟨0⟩
@[simp, grind =] lemma zero_apply (x : G) : (0 : GroupWithActionHom G H) x = 0 := rfl
@[simp] lemma toAddMonoidHom_zero : (0 : GroupWithActionHom G H).toAddMonoidHom = 0 := rfl
@[simp] lemma zero_comp (f : GroupWithActionHom G H) : (0 : GroupWithActionHom H K).comp f = 0 := by
  ext; rfl
@[simp] lemma comp_zero (f : GroupWithActionHom H K) : f.comp (0 : GroupWithActionHom G H) = 0 := by
  ext; exact map_zero f
variable (G H) in
/-- First projection `G × H → G` as a `GroupWithActionHom`. -/
@[expose] def fst : GroupWithActionHom (G × H) G := ⟨AddMonoidHom.fst G H, fun _ _ ↦ rfl⟩
variable (G H) in
/-- Second projection `G × H → H` as a `GroupWithActionHom`. -/
@[expose] def snd : GroupWithActionHom (G × H) H := ⟨AddMonoidHom.snd G H, fun _ _ ↦ rfl⟩
variable (G H) in
/-- Left injection `g ↦ (g, 0)` into `G × H` as a `GroupWithActionHom`. -/
@[expose] def inl : GroupWithActionHom G (G × H) :=
  ⟨AddMonoidHom.inl G H, fun _ _ ↦ Prod.ext rfl (GroupWithAction.zero_act 0).symm⟩
variable (G H) in
/-- Right injection `h ↦ (0, h)` into `G × H` as a `GroupWithActionHom`. -/
@[expose] def inr : GroupWithActionHom H (G × H) :=
  ⟨AddMonoidHom.inr G H, fun _ _ ↦ Prod.ext (GroupWithAction.zero_act 0).symm rfl⟩
/-- Universal pairing `k ↦ (f k, g k)` into `G × H` as a `GroupWithActionHom`. -/
@[expose] def prodMk (f : GroupWithActionHom K G) (g : GroupWithActionHom K H) :
    GroupWithActionHom K (G × H) :=
  ⟨f.toAddMonoidHom.prod g.toAddMonoidHom,
   fun x y ↦ Prod.ext (map_groupWithAction_act f x y) (map_groupWithAction_act g x y)⟩
@[simp, grind =] lemma fst_apply (p : G × H) : fst G H p = p.1 := rfl
@[simp, grind =] lemma snd_apply (p : G × H) : snd G H p = p.2 := rfl
@[simp, grind =] lemma inl_apply (g : G) : inl G H g = (g, 0) := rfl
@[simp, grind =] lemma inr_apply (h : H) : inr G H h = (0, h) := rfl
@[simp, grind =] lemma prodMk_apply (f : GroupWithActionHom K G) (g : GroupWithActionHom K H)
    (k : K) : prodMk f g k = (f k, g k) := rfl
@[simp] lemma fst_comp_prodMk (f : GroupWithActionHom K G) (g : GroupWithActionHom K H) :
    (fst G H).comp (prodMk f g) = f := by ext; rfl
@[simp] lemma snd_comp_prodMk (f : GroupWithActionHom K G) (g : GroupWithActionHom K H) :
    (snd G H).comp (prodMk f g) = g := by ext; rfl
@[simp] theorem prodMk_comp_fst_snd (h : GroupWithActionHom K (G × H)) :
    prodMk ((fst G H).comp h) ((snd G H).comp h) = h := ext fun _ ↦ rfl
/-- Uniqueness of the universal pairing `GroupWithActionHom.prodMk` into `G × H`. -/
theorem prodMk_unique {f : GroupWithActionHom K G} {g : GroupWithActionHom K H}
    {h : GroupWithActionHom K (G × H)} (hf : (fst G H).comp h = f) (hg : (snd G H).comp h = g) :
    h = prodMk f g := by
  rw [← hf, ← hg, prodMk_comp_fst_snd]
/-- Universal property of `G × H`: morphisms `K → G × H` correspond uniquely to pairs of morphisms
`K → G` and `K → H`. -/
theorem comp_fst_and_comp_snd_iff {f : GroupWithActionHom K G} {g : GroupWithActionHom K H}
    {h : GroupWithActionHom K (G × H)} :
    (fst G H).comp h = f ∧ (snd G H).comp h = g ↔ h = prodMk f g :=
  ⟨fun ⟨hf, hg⟩ ↦ prodMk_unique hf hg,
   fun hh ↦ hh ▸ ⟨fst_comp_prodMk f g, snd_comp_prodMk f g⟩⟩

end Basic
end GroupWithActionHom

/-- Bundled isomorphism between groups with action, extending `G ≃+ H`. -/
structure GroupWithActionEquiv (G H : Type*) [AddGroup G] [GroupWithAction G]
    [AddGroup H] [GroupWithAction H] extends G ≃+ H where
  /-- Preservation of the right self-action. -/
  map_act' (g h : G) : toFun (GroupWithAction.act g h) = GroupWithAction.act (toFun g) (toFun h)

namespace GroupWithActionEquiv
variable {G H K : Type*} [AddGroup G] [GroupWithAction G] [AddGroup H] [GroupWithAction H]
  [AddGroup K] [GroupWithAction K]
/-- `EquivLike` instance on `GroupWithActionEquiv G H`. -/
instance instEquivLike : EquivLike (GroupWithActionEquiv G H) G H where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁
/-- `AddEquivClass` instance on `GroupWithActionEquiv G H`. -/
@[expose] instance instAddEquivClass : AddEquivClass (GroupWithActionEquiv G H) G H where
  map_add e := e.map_add'
/-- `GroupWithActionHomClass` instance on `GroupWithActionEquiv G H`. -/
@[expose] instance instGroupWithActionHomClass :
    GroupWithActionHomClass (GroupWithActionEquiv G H) G H where
  map_act e := e.map_act'
@[simp, grind =] lemma coe_toAddEquiv (e : GroupWithActionEquiv G H) : ⇑e.toAddEquiv = e := rfl
@[ext] theorem ext {e₁ e₂ : GroupWithActionEquiv G H} (h : ∀ x : G, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Underlying `GroupWithActionHom` of an isomorphism `GroupWithActionEquiv G H`. -/
@[expose] def toGroupWithActionHom (e : GroupWithActionEquiv G H) : GroupWithActionHom G H :=
  ⟨e.toAddEquiv.toAddMonoidHom, e.map_act'⟩
@[simp, grind =] lemma toGroupWithActionHom_apply (e : GroupWithActionEquiv G H) (x : G) :
    e.toGroupWithActionHom x = e x := rfl
variable (G) in
/-- Identity isomorphism of a group with action. -/
@[expose] def refl : GroupWithActionEquiv G G := ⟨AddEquiv.refl G, fun _ _ ↦ rfl⟩
@[simp, grind =] lemma refl_apply (x : G) : refl G x = x := rfl
/-- Inverse isomorphism of `e : GroupWithActionEquiv G H`. -/
@[expose] def symm (e : GroupWithActionEquiv G H) : GroupWithActionEquiv H G where
  toAddEquiv := e.toAddEquiv.symm
  map_act' x y := e.toAddEquiv.injective <| by
    have hxy : e (e.toAddEquiv.symm (GroupWithAction.act x y)) = GroupWithAction.act x y :=
      e.toAddEquiv.apply_symm_apply _
    have hx : e (e.toAddEquiv.symm x) = x := e.toAddEquiv.apply_symm_apply x
    have hy : e (e.toAddEquiv.symm y) = y := e.toAddEquiv.apply_symm_apply y
    change e (e.toAddEquiv.symm (GroupWithAction.act x y)) =
      e (GroupWithAction.act (e.toAddEquiv.symm x) (e.toAddEquiv.symm y))
    rw [hxy, map_groupWithAction_act e, hx, hy]
@[simp, grind =] lemma symm_apply_apply (e : GroupWithActionEquiv G H) (x : G) :
    e.symm (e x) = x := e.toAddEquiv.symm_apply_apply x
@[simp, grind =] lemma apply_symm_apply (e : GroupWithActionEquiv G H) (y : H) :
    e (e.symm y) = y := e.toAddEquiv.apply_symm_apply y
@[simp] lemma symm_symm (e : GroupWithActionEquiv G H) : e.symm.symm = e := by ext; rfl
/-- Composition of equivalences of groups with action. -/
@[expose] def trans (e₁ : GroupWithActionEquiv G H) (e₂ : GroupWithActionEquiv H K) :
    GroupWithActionEquiv G K where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_act' x y := by
    change e₂ (e₁ (GroupWithAction.act x y)) = GroupWithAction.act (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [map_groupWithAction_act, map_groupWithAction_act]
@[simp, grind =] lemma trans_apply (e₁ : GroupWithActionEquiv G H) (e₂ : GroupWithActionEquiv H K)
    (x : G) : e₁.trans e₂ x = e₂ (e₁ x) := rfl
@[simp] lemma toGroupWithActionHom_comp_symm (e : GroupWithActionEquiv G H) :
    e.toGroupWithActionHom.comp (GroupWithActionEquiv.symm e).toGroupWithActionHom =
      GroupWithActionHom.id H := by ext y; exact e.apply_symm_apply y
@[simp] lemma symm_comp_toGroupWithActionHom (e : GroupWithActionEquiv G H) :
    (GroupWithActionEquiv.symm e).toGroupWithActionHom.comp e.toGroupWithActionHom =
      GroupWithActionHom.id G := by ext x; exact e.symm_apply_apply x
/-- Promote a bijective `GroupWithActionHom` to a `GroupWithActionEquiv`. -/
@[expose] noncomputable def ofBijective (f : GroupWithActionHom G H) (hf : Function.Bijective f) :
    GroupWithActionEquiv G H := ⟨AddEquiv.ofBijective f.toAddMonoidHom hf, f.map_act'⟩
@[simp, grind =] lemma ofBijective_apply (f : GroupWithActionHom G H) (hf : Function.Bijective f)
    (x : G) : ofBijective f hf x = f x := rfl

end GroupWithActionEquiv

/-! ### 4. Subobjects of Groups with Action -/

/-- A *subobject* of a group with action `G` is an additive subgroup closed under the self-action
`GroupWithAction.act`. -/
structure GroupWithActionSubobj (G : Type*) [AddGroup G] [GroupWithAction G]
    extends AddSubgroup G where
  /-- Closure of the carrier under the right self-action. -/
  act_mem' {x y : G} : x ∈ carrier → y ∈ carrier → GroupWithAction.act x y ∈ carrier

namespace GroupWithActionSubobj
variable {G H : Type*} [AddGroup G] [GroupWithAction G] [AddGroup H] [GroupWithAction H]
/-- `SetLike` instance on `GroupWithActionSubobj G`. -/
instance instSetLike : SetLike (GroupWithActionSubobj G) G where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr; exact SetLike.coe_injective h
/-- Inclusion partial order on `GroupWithActionSubobj G`. -/
instance instPartialOrder : PartialOrder (GroupWithActionSubobj G) :=
  .ofSetLike (GroupWithActionSubobj G)
/-- `AddSubgroupClass` instance on `GroupWithActionSubobj G`. -/
@[expose] instance instAddSubgroupClass : AddSubgroupClass (GroupWithActionSubobj G) G where
  zero_mem S := S.zero_mem'
  add_mem {S} := S.add_mem'
  neg_mem {S} := S.neg_mem'
@[simp] lemma mem_toAddSubgroup {S : GroupWithActionSubobj G} {x : G} :
    x ∈ S.toAddSubgroup ↔ x ∈ S := Iff.rfl
@[simp] lemma mem_mk (S : AddSubgroup G)
    (h : ∀ {x y : G}, x ∈ S → y ∈ S → GroupWithAction.act x y ∈ S) {x : G} :
    x ∈ GroupWithActionSubobj.mk S h ↔ x ∈ S := Iff.rfl
@[ext] theorem ext {S T : GroupWithActionSubobj G} (h : ∀ x : G, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h
/-- Closure of a subobject under `GroupWithAction.act`. -/
lemma act_mem (S : GroupWithActionSubobj G) {x y : G} (hx : x ∈ S) (hy : y ∈ S) :
    GroupWithAction.act x y ∈ S := S.act_mem' hx hy
/-- Closure of a subobject under the dual self-action `GroupWithAction.dualAct`. -/
lemma dualAct_mem (S : GroupWithActionSubobj G) {h g : G} (hh : h ∈ S) (hg : g ∈ S) :
    GroupWithAction.dualAct h g ∈ S := by
  rw [GroupWithAction.dualAct_def]; exact S.act_mem hg (neg_mem hh)
/-- Top subobject `⊤` of `G` with carrier `Set.univ`. -/
instance instTop : Top (GroupWithActionSubobj G) where
  top := { (⊤ : AddSubgroup G) with act_mem' := fun _ _ ↦ trivial }
/-- Bottom subobject `⊥` of `G` with carrier `{0}`. -/
instance instBot : Bot (GroupWithActionSubobj G) where
  bot :=
    { (⊥ : AddSubgroup G) with
      act_mem' := by rintro _ _ rfl rfl; exact GroupWithAction.zero_act 0 }
/-- `Inhabited` instance on `GroupWithActionSubobj G` via `⊥`. -/
instance instInhabited : Inhabited (GroupWithActionSubobj G) := ⟨⊥⟩
/-- Binary intersection `S ⊓ T` of subobjects of `G`. -/
instance instMin : Min (GroupWithActionSubobj G) where
  min S T :=
    { S.toAddSubgroup ⊓ T.toAddSubgroup with
      act_mem' := fun hx hy ↦ ⟨S.act_mem hx.1 hy.1, T.act_mem hx.2 hy.2⟩ }
/-- Arbitrary intersection `sInf s` of a set of subobjects of `G`. -/
instance instInfSet : InfSet (GroupWithActionSubobj G) where
  sInf s :=
    { carrier := ⋂ S ∈ s, (S : Set G)
      zero_mem' := Set.mem_biInter fun S _ ↦ zero_mem S
      add_mem' := fun hx hy ↦ Set.mem_biInter fun S hS ↦
        add_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      neg_mem' := fun hx ↦ Set.mem_biInter fun S hS ↦ neg_mem (Set.mem_iInter₂.mp hx S hS)
      act_mem' := fun hx hy ↦ Set.mem_biInter fun S hS ↦
        S.act_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS) }
@[simp] lemma mem_top (x : G) : x ∈ (⊤ : GroupWithActionSubobj G) := trivial
@[simp, norm_cast] lemma coe_top : ((⊤ : GroupWithActionSubobj G) : Set G) = Set.univ := rfl
@[simp, grind =] lemma mem_bot {x : G} : x ∈ (⊥ : GroupWithActionSubobj G) ↔ x = 0 := Iff.rfl
@[simp, norm_cast] lemma coe_bot : ((⊥ : GroupWithActionSubobj G) : Set G) = {0} := rfl
@[simp, grind =] lemma mem_inf {S T : GroupWithActionSubobj G} {x : G} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl
@[simp, norm_cast] lemma coe_inf (S T : GroupWithActionSubobj G) :
    ((S ⊓ T : GroupWithActionSubobj G) : Set G) = (S : Set G) ∩ T := rfl
@[simp, grind =] lemma mem_sInf {s : Set (GroupWithActionSubobj G)} {x : G} :
    x ∈ sInf s ↔ ∀ S ∈ s, x ∈ S := Set.mem_iInter₂
@[simp, norm_cast] lemma coe_sInf (s : Set (GroupWithActionSubobj G)) :
    ((sInf s : GroupWithActionSubobj G) : Set G) = ⋂ S ∈ s, (S : Set G) := rfl
/-- Complete lattice structure on `GroupWithActionSubobj G` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (GroupWithActionSubobj G) :=
  { completeLatticeOfInf (GroupWithActionSubobj G) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    bot := ⊥, bot_le := fun S _ hx ↦ (mem_bot.mp hx).symm ▸ zero_mem S
    top := ⊤, le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·), le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }
/-- Characterization of the bottom subobject `⊥`. -/
lemma eq_bot_iff_forall (S : GroupWithActionSubobj G) : S = ⊥ ↔ ∀ x ∈ S, x = 0 :=
  ⟨fun h _ hx ↦ mem_bot.mp (h ▸ hx), fun h ↦ ext fun x ↦ ⟨h x, fun hx ↦ hx.symm ▸ zero_mem S⟩⟩
/-- Characterization of the top subobject `⊤`. -/
lemma eq_top_iff' (S : GroupWithActionSubobj G) : S = ⊤ ↔ ∀ x : G, x ∈ S :=
  ⟨fun h x ↦ h ▸ mem_top x, fun h ↦ ext fun x ↦ ⟨fun _ ↦ mem_top x, fun _ ↦ h x⟩⟩
/-- Smallest `GroupWithActionSubobj G` containing a subset `s : Set G`. -/
def closure (s : Set G) : GroupWithActionSubobj G := sInf {S | s ⊆ S}
/-- Membership in `closure s` quantified over all subobjects containing `s`. -/
lemma mem_closure_iff {s : Set G} {x : G} :
    x ∈ closure s ↔ ∀ S : GroupWithActionSubobj G, s ⊆ S → x ∈ S := mem_sInf
/-- Every generating set `s` is contained in `closure s`. -/
lemma subset_closure (s : Set G) : s ⊆ closure s :=
  fun _ hx ↦ mem_closure_iff.mpr fun _ hS ↦ hS hx
/-- Elements of `s` belong to `closure s`. -/
lemma mem_closure_of_mem {s : Set G} {x : G} (hx : x ∈ s) : x ∈ closure s := subset_closure s hx
@[simp] lemma closure_le {s : Set G} {S : GroupWithActionSubobj G} : closure s ≤ S ↔ s ⊆ S :=
  ⟨Set.Subset.trans (subset_closure s), fun h ↦ sInf_le h⟩
@[simp] lemma closure_coe (S : GroupWithActionSubobj G) : closure (S : Set G) = S :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure (S : Set G))
/-- Induction principle for membership in `GroupWithActionSubobj.closure s`. -/
@[elab_as_elim]
theorem closure_induction {s : Set G} {p : G → Prop}
    (mem : ∀ x ∈ s, p x) (zero : p 0)
    (add : ∀ x y, x ∈ closure s → y ∈ closure s → p x → p y → p (x + y))
    (neg : ∀ x, x ∈ closure s → p x → p (-x))
    (act : ∀ x y, x ∈ closure s → y ∈ closure s → p x → p y → p (GroupWithAction.act x y))
    {x : G} (hx : x ∈ closure s) : p x := by
  let P : GroupWithActionSubobj G :=
    { carrier := {y : G | y ∈ closure s ∧ p y}
      zero_mem' := ⟨zero_mem (closure s), zero⟩
      add_mem' := fun ha hb ↦ ⟨add_mem ha.1 hb.1, add _ _ ha.1 hb.1 ha.2 hb.2⟩
      neg_mem' := fun ha ↦ ⟨neg_mem ha.1, neg _ ha.1 ha.2⟩
      act_mem' := fun ha hb ↦ ⟨(closure s).act_mem ha.1 hb.1, act _ _ ha.1 hb.1 ha.2 hb.2⟩ }
  have hle : closure s ≤ P := closure_le.mpr fun y hy ↦ ⟨subset_closure s hy, mem y hy⟩
  exact (hle hx).2
/-- Induced `GroupWithAction` structure on the subtype `↥S` of a subobject `S`. -/
instance instGroupWithActionSubtype (S : GroupWithActionSubobj G) : GroupWithAction ↥S where
  act x y := ⟨GroupWithAction.act x.val y.val, S.act_mem x.property y.property⟩
  add_act x y z := Subtype.ext (GroupWithAction.add_act x.val y.val z.val)
  act_add x y z := Subtype.ext (GroupWithAction.act_add x.val y.val z.val)
  act_zero x := Subtype.ext (GroupWithAction.act_zero x.val)
@[simp, norm_cast, grind =] lemma coe_act (S : GroupWithActionSubobj G) (x y : ↥S) :
    ((GroupWithAction.act x y : ↥S) : G) = GroupWithAction.act (x : G) (y : G) := rfl
@[simp, norm_cast, grind =] lemma coe_dualAct (S : GroupWithActionSubobj G) (h g : ↥S) :
    ((GroupWithAction.dualAct h g : ↥S) : G) = GroupWithAction.dualAct (h : G) (g : G) := rfl
/-- Canonical subtype inclusion `↥S → G` as a `GroupWithActionHom`. -/
@[expose] def subtypeHom (S : GroupWithActionSubobj G) : GroupWithActionHom ↥S G :=
  ⟨S.toAddSubgroup.subtype, fun _ _ ↦ rfl⟩
@[simp, grind =]
lemma subtypeHom_apply (S : GroupWithActionSubobj G) (x : ↥S) : S.subtypeHom x = (x : G) := rfl
/-- Injectivity of `subtypeHom`. -/
lemma subtypeHom_injective (S : GroupWithActionSubobj G) : Function.Injective S.subtypeHom :=
  Subtype.coe_injective
/-- Preimage of a subobject along a `GroupWithActionHom`. -/
@[expose] def comap (f : GroupWithActionHom G H) (S : GroupWithActionSubobj H) :
    GroupWithActionSubobj G where
  toAddSubgroup := S.toAddSubgroup.comap f.toAddMonoidHom
  act_mem' {x y} hx hy := by
    change f (GroupWithAction.act x y) ∈ S; rw [map_groupWithAction_act]; exact S.act_mem hx hy
@[simp, grind =] lemma mem_comap {f : GroupWithActionHom G H} {S : GroupWithActionSubobj H}
    {x : G} : x ∈ GroupWithActionSubobj.comap f S ↔ f x ∈ S := Iff.rfl
/-- Direct image of a subobject along a `GroupWithActionHom`. -/
@[expose] def map (f : GroupWithActionHom G H) (S : GroupWithActionSubobj G) :
    GroupWithActionSubobj H where
  toAddSubgroup := S.toAddSubgroup.map f.toAddMonoidHom
  act_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨GroupWithAction.act x y, S.act_mem hx hy, map_groupWithAction_act f x y⟩
@[simp, grind =] lemma mem_map {f : GroupWithActionHom G H} {S : GroupWithActionSubobj G}
    {y : H} : y ∈ GroupWithActionSubobj.map f S ↔ ∃ x ∈ S, f x = y := Iff.rfl
/-- Galois connection between `GroupWithActionSubobj.map` and `GroupWithActionSubobj.comap`. -/
lemma map_le_iff_le_comap {f : GroupWithActionHom G H} {S : GroupWithActionSubobj G}
    {T : GroupWithActionSubobj H} :
    GroupWithActionSubobj.map f S ≤ T ↔ S ≤ GroupWithActionSubobj.comap f T :=
  Set.image_subset_iff
/-- Direct image commutes with `GroupWithActionSubobj.closure`. -/
lemma map_closure (f : GroupWithActionHom G H) (s : Set G) :
    GroupWithActionSubobj.map f (closure s) = closure (f '' s) :=
  le_antisymm
    (map_le_iff_le_comap.mpr <| closure_le.mpr fun x hx ↦ subset_closure _ ⟨x, hx, rfl⟩)
    (closure_le.mpr <| Set.image_mono (subset_closure s))
/-- A surjective `GroupWithActionHom` maps `⊤` to `⊤`. -/
lemma map_top_of_surjective (f : GroupWithActionHom G H) (hf : Function.Surjective f) :
    GroupWithActionSubobj.map f (⊤ : GroupWithActionSubobj G) = ⊤ :=
  (eq_top_iff' _).mpr fun y ↦ let ⟨x, hx⟩ := hf y; ⟨x, mem_top x, hx⟩

end GroupWithActionSubobj

namespace GroupWithActionHom
variable {G H : Type*} [AddGroup G] [GroupWithAction G] [AddGroup H] [GroupWithAction H]
/-- Kernel of `f : GroupWithActionHom G H` viewed as a `GroupWithActionSubobj G`. -/
@[expose] def kerSubobj (f : GroupWithActionHom G H) : GroupWithActionSubobj G :=
  GroupWithActionSubobj.comap f ⊥
@[simp, grind =]
lemma mem_kerSubobj {f : GroupWithActionHom G H} {x : G} : x ∈ f.kerSubobj ↔ f x = 0 := Iff.rfl
@[simp] lemma comp_kerSubobj_subtypeHom (f : GroupWithActionHom G H) :
    f.comp f.kerSubobj.subtypeHom = 0 := by ext x; exact x.property
/-- Equalizer locus `{x : G | f x = g x}` of two parallel `GroupWithActionHom`s as a subobject. -/
@[expose] def eqLocusSubobj (f g : GroupWithActionHom G H) : GroupWithActionSubobj G where
  toAddSubgroup := f.toAddMonoidHom.eqLocus g.toAddMonoidHom
  act_mem' {x y} hx hy := by
    have hx' : f x = g x := hx
    have hy' : f y = g y := hy
    change f (GroupWithAction.act x y) = g (GroupWithAction.act x y)
    rw [map_groupWithAction_act, map_groupWithAction_act, hx', hy']
@[simp, grind =] lemma mem_eqLocusSubobj {f g : GroupWithActionHom G H} {x : G} :
    x ∈ f.eqLocusSubobj g ↔ f x = g x := Iff.rfl

end GroupWithActionHom

/-! ### 5. Ideals (Normal Subobjects) and Quotients -/

/-- An *ideal* (normal subobject) of a group with action `G` is a normal additive subgroup `I`
closed under right self-actions (`n ∈ I → act n y ∈ I`) and action commutators
(`m ∈ I → -x + act x m ∈ I`). These are precisely the kernels of `GroupWithActionHom`s. -/
structure GroupWithActionIdeal (G : Type*) [AddGroup G] [GroupWithAction G]
    extends AddSubgroup G where
  /-- Normality of the underlying additive subgroup. -/
  normal' : toAddSubgroup.Normal
  /-- Right self-action stability: `n ∈ I → n^y ∈ I` for all `y : G`. -/
  act_mem' {n : G} (y : G) : n ∈ carrier → GroupWithAction.act n y ∈ carrier
  /-- Action-commutator stability: `m ∈ I → -x + x^m ∈ I` for all `x : G`. -/
  neg_add_act_mem' (x : G) {m : G} : m ∈ carrier → -x + GroupWithAction.act x m ∈ carrier

namespace GroupWithActionIdeal
section Lattice
variable {G H : Type*} [AddGroup G] [GroupWithAction G] [AddGroup H] [GroupWithAction H]
/-- `SetLike` instance on `GroupWithActionIdeal G`. -/
instance instSetLike : SetLike (GroupWithActionIdeal G) G where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr; exact SetLike.coe_injective h
/-- Inclusion partial order on `GroupWithActionIdeal G`. -/
instance instPartialOrder : PartialOrder (GroupWithActionIdeal G) :=
  .ofSetLike (GroupWithActionIdeal G)
/-- `AddSubgroupClass` instance on `GroupWithActionIdeal G`. -/
@[expose] instance instAddSubgroupClass : AddSubgroupClass (GroupWithActionIdeal G) G where
  zero_mem I := I.zero_mem'
  add_mem {I} := I.add_mem'
  neg_mem {I} := I.neg_mem'
/-- Normality instance for the underlying `AddSubgroup` of a `GroupWithActionIdeal`. -/
@[expose] instance instNormalToAddSubgroup (I : GroupWithActionIdeal G) :
    I.toAddSubgroup.Normal := I.normal'
@[simp] lemma mem_toAddSubgroup {I : GroupWithActionIdeal G} {x : G} :
    x ∈ I.toAddSubgroup ↔ x ∈ I := Iff.rfl
@[ext] theorem ext {I J : GroupWithActionIdeal G} (h : ∀ x : G, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h
/-- Right self-action stability of an ideal: `n ∈ I → act n y ∈ I` for every `y : G`. -/
lemma act_mem (I : GroupWithActionIdeal G) {n : G} (y : G) (hn : n ∈ I) :
    GroupWithAction.act n y ∈ I := I.act_mem' y hn
/-- Action-commutator stability of an ideal: `m ∈ I → -x + act x m ∈ I` for every `x : G`. -/
lemma neg_add_act_mem (I : GroupWithActionIdeal G) (x : G) {m : G} (hm : m ∈ I) :
    -x + GroupWithAction.act x m ∈ I := I.neg_add_act_mem' x hm
/-- Every ideal `I` of `G` defines an underlying `GroupWithActionSubobj G`. -/
@[expose] def toSubobj (I : GroupWithActionIdeal G) : GroupWithActionSubobj G :=
  ⟨I.toAddSubgroup, fun hx _ ↦ I.act_mem _ hx⟩
@[simp, grind =]
lemma mem_toSubobj {I : GroupWithActionIdeal G} {x : G} : x ∈ I.toSubobj ↔ x ∈ I := Iff.rfl
/-- Top ideal `⊤` of `G`. -/
instance instTop : Top (GroupWithActionIdeal G) where
  top := { (⊤ : AddSubgroup G) with
    normal' := ⟨fun _ _ _ ↦ trivial⟩, act_mem' := fun _ _ ↦ trivial
    neg_add_act_mem' := fun _ {_} _ ↦ trivial }
/-- Bottom ideal `⊥` of `G` with carrier `{0}`. -/
instance instBot : Bot (GroupWithActionIdeal G) where
  bot := { (⊥ : AddSubgroup G) with
    normal' := ⟨by rintro _ rfl g; simp⟩
    act_mem' := by rintro _ y rfl; exact GroupWithAction.zero_act y
    neg_add_act_mem' := fun x {m} hm ↦ by
      have hm0 : m = 0 := hm; rw [hm0, GroupWithAction.act_zero, neg_add_cancel]; rfl }
/-- `Inhabited` instance on `GroupWithActionIdeal G` via `⊥`. -/
instance instInhabited : Inhabited (GroupWithActionIdeal G) := ⟨⊥⟩
/-- Binary intersection `I ⊓ J` of ideals of `G`. -/
instance instMin : Min (GroupWithActionIdeal G) where
  min I J :=
    { I.toAddSubgroup ⊓ J.toAddSubgroup with
      normal' := ⟨fun n hn g ↦ ⟨I.normal'.conj_mem n hn.1 g, J.normal'.conj_mem n hn.2 g⟩⟩
      act_mem' := fun y hn ↦ ⟨I.act_mem y hn.1, J.act_mem y hn.2⟩
      neg_add_act_mem' := fun x {_} hm ↦ ⟨I.neg_add_act_mem x hm.1, J.neg_add_act_mem x hm.2⟩ }
/-- Arbitrary intersection `sInf s` of ideals of `G`. -/
instance instInfSet : InfSet (GroupWithActionIdeal G) where
  sInf s :=
    { carrier := ⋂ I ∈ s, (I : Set G)
      zero_mem' := Set.mem_biInter fun I _ ↦ zero_mem I
      add_mem' := fun hx hy ↦ Set.mem_biInter fun I hI ↦
        add_mem (Set.mem_iInter₂.mp hx I hI) (Set.mem_iInter₂.mp hy I hI)
      neg_mem' := fun hx ↦ Set.mem_biInter fun I hI ↦ neg_mem (Set.mem_iInter₂.mp hx I hI)
      normal' := ⟨fun n hn g ↦ Set.mem_biInter fun I hI ↦
        I.normal'.conj_mem n (Set.mem_iInter₂.mp hn I hI) g⟩
      act_mem' := fun y hn ↦ Set.mem_biInter fun I hI ↦
        I.act_mem y (Set.mem_iInter₂.mp hn I hI)
      neg_add_act_mem' := fun x {_} hm ↦ Set.mem_biInter fun I hI ↦
        GroupWithActionIdeal.neg_add_act_mem I x (Set.mem_iInter₂.mp hm I hI) }
@[simp] lemma mem_top (x : G) : x ∈ (⊤ : GroupWithActionIdeal G) := trivial
@[simp, norm_cast] lemma coe_top : ((⊤ : GroupWithActionIdeal G) : Set G) = Set.univ := rfl
@[simp, grind =] lemma mem_bot {x : G} : x ∈ (⊥ : GroupWithActionIdeal G) ↔ x = 0 := Iff.rfl
@[simp, norm_cast] lemma coe_bot : ((⊥ : GroupWithActionIdeal G) : Set G) = {0} := rfl
@[simp, grind =] lemma mem_inf {I J : GroupWithActionIdeal G} {x : G} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl
@[simp, grind =] lemma mem_sInf {s : Set (GroupWithActionIdeal G)} {x : G} :
    x ∈ sInf s ↔ ∀ I ∈ s, x ∈ I := Set.mem_iInter₂
/-- Complete lattice structure on `GroupWithActionIdeal G` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (GroupWithActionIdeal G) :=
  { completeLatticeOfInf (GroupWithActionIdeal G) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    bot := ⊥, bot_le := fun I _ hx ↦ (mem_bot.mp hx).symm ▸ zero_mem I
    top := ⊤, le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·), le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }
/-- Characterization of the bottom ideal `⊥`. -/
lemma eq_bot_iff_forall (I : GroupWithActionIdeal G) : I = ⊥ ↔ ∀ x ∈ I, x = 0 :=
  ⟨fun h _ hx ↦ mem_bot.mp (h ▸ hx), fun h ↦ ext fun x ↦ ⟨h x, fun hx ↦ hx.symm ▸ zero_mem I⟩⟩
/-- Characterization of the top ideal `⊤`. -/
lemma eq_top_iff' (I : GroupWithActionIdeal G) : I = ⊤ ↔ ∀ x : G, x ∈ I :=
  ⟨fun h x ↦ h ▸ mem_top x, fun h ↦ ext fun x ↦ ⟨fun _ ↦ mem_top x, fun _ ↦ h x⟩⟩
/-- Smallest `GroupWithActionIdeal G` containing a subset `s : Set G`. -/
def closure (s : Set G) : GroupWithActionIdeal G := sInf {I | s ⊆ I}
/-- Membership in `closure s` quantified over all ideals containing `s`. -/
lemma mem_closure_iff {s : Set G} {x : G} :
    x ∈ closure s ↔ ∀ I : GroupWithActionIdeal G, s ⊆ I → x ∈ I := mem_sInf
/-- Every generating set `s` is contained in `closure s`. -/
lemma subset_closure (s : Set G) : s ⊆ closure s :=
  fun _ hx ↦ mem_closure_iff.mpr fun _ hI ↦ hI hx
/-- Elements of `s` belong to `closure s`. -/
lemma mem_closure_of_mem {s : Set G} {x : G} (hx : x ∈ s) : x ∈ closure s := subset_closure s hx
@[simp] lemma closure_le {s : Set G} {I : GroupWithActionIdeal G} : closure s ≤ I ↔ s ⊆ I :=
  ⟨Set.Subset.trans (subset_closure s), fun h ↦ sInf_le h⟩
/-- Preimage of an ideal along a `GroupWithActionHom`. -/
@[expose] def comap (f : GroupWithActionHom G H) (I : GroupWithActionIdeal H) :
    GroupWithActionIdeal G where
  toAddSubgroup := I.toAddSubgroup.comap f.toAddMonoidHom
  normal' := ⟨fun n hn g ↦ by
    have hn' : f n ∈ I := hn
    change f (g + n + -g) ∈ I
    rw [map_add, map_add, map_neg]; exact I.normal'.conj_mem (f n) hn' (f g)⟩
  act_mem' {n} y hn := by
    have hn' : f n ∈ I := hn
    change f (GroupWithAction.act n y) ∈ I
    rw [map_groupWithAction_act]; exact I.act_mem (f y) hn'
  neg_add_act_mem' x {m} hm := by
    have hm' : f m ∈ I := hm
    change f (-x + GroupWithAction.act x m) ∈ I
    rw [map_add, map_neg, map_groupWithAction_act]; exact I.neg_add_act_mem (f x) hm'
@[simp, grind =] lemma mem_comap {f : GroupWithActionHom G H} {I : GroupWithActionIdeal H}
    {x : G} : x ∈ GroupWithActionIdeal.comap f I ↔ f x ∈ I := Iff.rfl

end Lattice
end GroupWithActionIdeal

namespace GroupWithActionHom
variable {G H : Type*} [AddGroup G] [GroupWithAction G] [AddGroup H] [GroupWithAction H]
/-- Kernel of `f : GroupWithActionHom G H` viewed as a `GroupWithActionIdeal G`. -/
@[expose] def kerIdeal (f : GroupWithActionHom G H) : GroupWithActionIdeal G :=
  GroupWithActionIdeal.comap f ⊥
@[simp, grind =]
lemma mem_kerIdeal {f : GroupWithActionHom G H} {x : G} : x ∈ f.kerIdeal ↔ f x = 0 := Iff.rfl

end GroupWithActionHom

namespace GroupWithActionIdeal
variable {G H : Type*} [AddGroup G] [GroupWithAction G] [AddGroup H] [GroupWithAction H]
/-- Coset quotient group `G / I` of `G` by an ideal `I : GroupWithActionIdeal G`. -/
@[expose] def Quotient (I : GroupWithActionIdeal G) : Type _ := G ⧸ I.toAddSubgroup
/-- Definitional equality `I.Quotient = (G ⧸ I.toAddSubgroup)`. -/
lemma quotient_def (I : GroupWithActionIdeal G) : I.Quotient = (G ⧸ I.toAddSubgroup) := rfl
/-- Inherited `AddGroup` structure on `I.Quotient`. -/
instance instAddGroupQuotient (I : GroupWithActionIdeal G) : AddGroup I.Quotient :=
  QuotientAddGroup.Quotient.addGroup I.toAddSubgroup
/-- `Inhabited` instance on `I.Quotient` via `0`. -/
instance instInhabitedQuotient (I : GroupWithActionIdeal G) : Inhabited I.Quotient := ⟨0⟩
/-- Left-coset congruence compatibility of `GroupWithAction.act` modulo an ideal `I`. -/
lemma act_leftRel_congr (I : GroupWithActionIdeal G) {a₁ a₂ b₁ b₂ : G}
    (ha : QuotientAddGroup.leftRel I.toAddSubgroup a₁ a₂)
    (hb : QuotientAddGroup.leftRel I.toAddSubgroup b₁ b₂) :
    QuotientAddGroup.leftRel I.toAddSubgroup
      (GroupWithAction.act a₁ b₁) (GroupWithAction.act a₂ b₂) := by
  rw [QuotientAddGroup.leftRel_apply] at ha hb ⊢
  change -GroupWithAction.act a₁ b₁ + GroupWithAction.act a₂ b₂ ∈ I
  have h₁ : -GroupWithAction.act a₁ b₁ + GroupWithAction.act a₂ b₁ ∈ I := by
    have hact : GroupWithAction.act (-a₁ + a₂) b₁ ∈ I := I.act_mem b₁ ha
    rwa [GroupWithAction.add_act, GroupWithAction.neg_act] at hact
  have h₂ : -GroupWithAction.act a₂ b₁ + GroupWithAction.act a₂ b₂ ∈ I := by
    have hb₂ : b₂ = b₁ + (-b₁ + b₂) := (add_neg_cancel_left b₁ b₂).symm
    rw [hb₂, GroupWithAction.act_add]
    exact I.neg_add_act_mem (GroupWithAction.act a₂ b₁) hb
  have hsum := add_mem h₁ h₂
  rwa [add_assoc, add_neg_cancel_left] at hsum
/-- Induced `GroupWithAction` structure on the quotient `I.Quotient`. -/
instance instGroupWithActionQuotient (I : GroupWithActionIdeal G) :
    GroupWithAction I.Quotient where
  act := _root_.Quotient.map₂ GroupWithAction.act fun _ _ ha _ _ hb ↦ act_leftRel_congr I ha hb
  add_act q₁ q₂ q₃ := QuotientAddGroup.induction_on q₁ fun a ↦
    QuotientAddGroup.induction_on q₂ fun b ↦
    QuotientAddGroup.induction_on q₃ fun c ↦
      congrArg (QuotientAddGroup.mk' I.toAddSubgroup) (GroupWithAction.add_act a b c)
  act_add q₁ q₂ q₃ := QuotientAddGroup.induction_on q₁ fun a ↦
    QuotientAddGroup.induction_on q₂ fun b ↦
    QuotientAddGroup.induction_on q₃ fun c ↦
      congrArg (QuotientAddGroup.mk' I.toAddSubgroup) (GroupWithAction.act_add a b c)
  act_zero q := QuotientAddGroup.induction_on q fun a ↦
    congrArg (QuotientAddGroup.mk' I.toAddSubgroup) (GroupWithAction.act_zero a)
/-- Canonical quotient homomorphism `G → I.Quotient` as a `GroupWithActionHom`. -/
@[expose] def mkHom (I : GroupWithActionIdeal G) : GroupWithActionHom G I.Quotient :=
  ⟨QuotientAddGroup.mk' I.toAddSubgroup, fun _ _ ↦ rfl⟩
/-- Surjectivity of the quotient projection `I.mkHom : GroupWithActionHom G I.Quotient`. -/
theorem mkHom_surjective (I : GroupWithActionIdeal G) : Function.Surjective I.mkHom :=
  QuotientAddGroup.mk'_surjective I.toAddSubgroup
/-- Induction principle for elements of `I.Quotient` along `I.mkHom`. -/
@[elab_as_elim]
theorem quotient_induction_on (I : GroupWithActionIdeal G) {motive : I.Quotient → Prop}
    (q : I.Quotient) (hm : ∀ x : G, motive (I.mkHom x)) : motive q :=
  QuotientAddGroup.induction_on q hm
@[simp, grind =]
lemma mkHom_eq_zero_iff (I : GroupWithActionIdeal G) {x : G} : I.mkHom x = 0 ↔ x ∈ I :=
  QuotientAddGroup.eq_zero_iff x
/-- The kernel ideal of the canonical projection `I.mkHom` equals `I`. -/
@[simp, grind =] theorem kerIdeal_mkHom (I : GroupWithActionIdeal G) : I.mkHom.kerIdeal = I :=
  ext fun _ ↦ I.mkHom_eq_zero_iff
/-- Universal quotient lift of `f : GroupWithActionHom G H` vanishing on `I` to `I.Quotient → H`. -/
@[expose] def liftHom (I : GroupWithActionIdeal G) (f : GroupWithActionHom G H)
    (hf : ∀ x ∈ I, f x = 0) : GroupWithActionHom I.Quotient H where
  toAddMonoidHom := QuotientAddGroup.lift I.toAddSubgroup f.toAddMonoidHom hf
  map_act' q₁ q₂ := I.quotient_induction_on q₁ fun x ↦
    I.quotient_induction_on q₂ fun y ↦ map_groupWithAction_act f x y
@[simp, grind =] lemma liftHom_mkHom (I : GroupWithActionIdeal G) (f : GroupWithActionHom G H)
    (hf : ∀ x ∈ I, f x = 0) (x : G) : I.liftHom f hf (I.mkHom x) = f x := rfl
@[simp] lemma liftHom_comp_mkHom (I : GroupWithActionIdeal G) (f : GroupWithActionHom G H)
    (hf : ∀ x ∈ I, f x = 0) : (I.liftHom f hf).comp I.mkHom = f := by ext; rfl
/-- Uniqueness of morphisms out of `I.Quotient` determined by composition with `I.mkHom`. -/
theorem quotient_hom_ext {I : GroupWithActionIdeal G} {g₁ g₂ : GroupWithActionHom I.Quotient H}
    (h : g₁.comp I.mkHom = g₂.comp I.mkHom) : g₁ = g₂ :=
  GroupWithActionHom.ext fun q ↦ I.quotient_induction_on q fun x ↦ DFunLike.congr_fun h x
/-- Uniqueness characterization of `GroupWithActionIdeal.liftHom`. -/
theorem eq_liftHom_of_comp_mkHom_eq (I : GroupWithActionIdeal G) (f : GroupWithActionHom G H)
    (hf : ∀ x ∈ I, f x = 0) {g : GroupWithActionHom I.Quotient H} (hg : g.comp I.mkHom = f) :
    g = I.liftHom f hf :=
  quotient_hom_ext (hg.trans (I.liftHom_comp_mkHom f hf).symm)

end GroupWithActionIdeal

/-! ### 6. Trivial and Conjugation Self-Action Type Synonyms -/

/-- Type synonym equipping an additive group `α` with the trivial self-action `act x _ = x`. -/
@[expose] def WithTrivialSelfAct (α : Type*) : Type _ := α

namespace WithTrivialSelfAct
/-- Canonical equivalence `α ≃ WithTrivialSelfAct α`. -/
@[expose] def ofTrivial {α : Type*} : α ≃ WithTrivialSelfAct α := Equiv.refl α
/-- Inherited `AddGroup` structure on `WithTrivialSelfAct α`. -/
instance instAddGroup {α : Type*} [AddGroup α] :
    AddGroup (WithTrivialSelfAct α) := ‹AddGroup α›
/-- Inherited `AddCommGroup` structure on `WithTrivialSelfAct α`. -/
instance instAddCommGroup {α : Type*} [AddCommGroup α] :
    AddCommGroup (WithTrivialSelfAct α) := ‹AddCommGroup α›
/-- Inherited `Subsingleton` structure on `WithTrivialSelfAct α`. -/
@[expose] instance instSubsingleton {α : Type*} [Subsingleton α] :
    Subsingleton (WithTrivialSelfAct α) := ‹Subsingleton α›
/-- Inherited `Nontrivial` structure on `WithTrivialSelfAct α`. -/
@[expose] instance instNontrivial {α : Type*} [Nontrivial α] :
    Nontrivial (WithTrivialSelfAct α) := ‹Nontrivial α›
/-- Inherited `Finite` structure on `WithTrivialSelfAct α`. -/
@[expose] instance instFinite {α : Type*} [Finite α] : Finite (WithTrivialSelfAct α) := ‹Finite α›
/-- Inherited `Fintype` structure on `WithTrivialSelfAct α`. -/
instance instFintype {α : Type*} [Fintype α] :
    Fintype (WithTrivialSelfAct α) := ‹Fintype α›
/-- Inherited `DecidableEq` structure on `WithTrivialSelfAct α`. -/
instance instDecidableEq {α : Type*} [DecidableEq α] :
    DecidableEq (WithTrivialSelfAct α) := ‹DecidableEq α›
/-- Inherited `Inhabited` structure on `WithTrivialSelfAct α`. -/
instance instInhabited {α : Type*} [Inhabited α] :
    Inhabited (WithTrivialSelfAct α) := ‹Inhabited α›
/-- Canonical additive isomorphism `α ≃+ WithTrivialSelfAct α`. -/
@[expose] def addEquiv (α : Type*) [AddGroup α] : α ≃+ WithTrivialSelfAct α :=
  ⟨ofTrivial, fun _ _ ↦ rfl⟩
@[simp, grind =]
lemma addEquiv_apply {α : Type*} [AddGroup α] (x : α) : addEquiv α x = ofTrivial x := rfl
@[simp, grind =] lemma addEquiv_symm_apply {α : Type*} [AddGroup α] (x : WithTrivialSelfAct α) :
    (addEquiv α).symm x = ofTrivial.symm x := rfl
@[simp, grind =] lemma ofTrivial_zero {α : Type*} [AddGroup α] : ofTrivial (0 : α) = 0 := rfl
@[simp, grind =] lemma ofTrivial_add {α : Type*} [AddGroup α] (x y : α) :
    ofTrivial (x + y) = ofTrivial x + ofTrivial y := rfl
@[simp, grind =]
lemma ofTrivial_neg {α : Type*} [AddGroup α] (x : α) : ofTrivial (-x) = -ofTrivial x := rfl
@[simp, grind =] lemma symm_ofTrivial_add {α : Type*} [AddGroup α] (x y : WithTrivialSelfAct α) :
    ofTrivial.symm (x + y) = ofTrivial.symm x + ofTrivial.symm y := rfl
/-- Trivial self-action `act x _ = x` on `WithTrivialSelfAct α`. -/
instance instGroupWithAction {α : Type*} [AddGroup α] :
    GroupWithAction (WithTrivialSelfAct α) where
  act x _ := x; add_act _ _ _ := rfl; act_add _ _ _ := rfl; act_zero _ := rfl
@[simp, grind =] lemma act_eq_self {α : Type*} [AddGroup α] (x y : WithTrivialSelfAct α) :
    GroupWithAction.act x y = x := rfl
@[simp, grind =] lemma dualAct_eq_self {α : Type*} [AddGroup α] (h g : WithTrivialSelfAct α) :
    GroupWithAction.dualAct h g = g := rfl

end WithTrivialSelfAct

/-- Type synonym equipping an additive group `α` with the right conjugation self-action
`act x y = -y + x + y`. -/
@[expose] def WithConjSelfAct (α : Type*) : Type _ := α

namespace WithConjSelfAct
/-- Canonical equivalence `α ≃ WithConjSelfAct α`. -/
@[expose] def ofConj {α : Type*} : α ≃ WithConjSelfAct α := Equiv.refl α
/-- Inherited `AddGroup` structure on `WithConjSelfAct α`. -/
instance instAddGroup {α : Type*} [AddGroup α] :
    AddGroup (WithConjSelfAct α) := ‹AddGroup α›
/-- Inherited `Subsingleton` structure on `WithConjSelfAct α`. -/
@[expose] instance instSubsingleton {α : Type*} [Subsingleton α] :
    Subsingleton (WithConjSelfAct α) := ‹Subsingleton α›
/-- Inherited `Nontrivial` structure on `WithConjSelfAct α`. -/
@[expose] instance instNontrivial {α : Type*} [Nontrivial α] :
    Nontrivial (WithConjSelfAct α) := ‹Nontrivial α›
/-- Inherited `Finite` structure on `WithConjSelfAct α`. -/
@[expose] instance instFinite {α : Type*} [Finite α] : Finite (WithConjSelfAct α) := ‹Finite α›
/-- Inherited `Fintype` structure on `WithConjSelfAct α`. -/
instance instFintype {α : Type*} [Fintype α] : Fintype (WithConjSelfAct α) := ‹Fintype α›
/-- Inherited `DecidableEq` structure on `WithConjSelfAct α`. -/
instance instDecidableEq {α : Type*} [DecidableEq α] :
    DecidableEq (WithConjSelfAct α) := ‹DecidableEq α›
/-- Inherited `Inhabited` structure on `WithConjSelfAct α`. -/
instance instInhabited {α : Type*} [Inhabited α] :
    Inhabited (WithConjSelfAct α) := ‹Inhabited α›
/-- Canonical additive isomorphism `α ≃+ WithConjSelfAct α`. -/
@[expose] def addEquiv (α : Type*) [AddGroup α] : α ≃+ WithConjSelfAct α :=
  ⟨ofConj, fun _ _ ↦ rfl⟩
@[simp, grind =]
lemma addEquiv_apply {α : Type*} [AddGroup α] (x : α) : addEquiv α x = ofConj x := rfl
@[simp, grind =] lemma addEquiv_symm_apply {α : Type*} [AddGroup α] (x : WithConjSelfAct α) :
    (addEquiv α).symm x = ofConj.symm x := rfl
@[simp, grind =] lemma ofConj_zero {α : Type*} [AddGroup α] : ofConj (0 : α) = 0 := rfl
@[simp, grind =] lemma ofConj_add {α : Type*} [AddGroup α] (x y : α) :
    ofConj (x + y) = ofConj x + ofConj y := rfl
@[simp, grind =] lemma ofConj_neg {α : Type*} [AddGroup α] (x : α) : ofConj (-x) = -ofConj x := rfl
@[simp, grind =] lemma symm_ofConj_add {α : Type*} [AddGroup α] (x y : WithConjSelfAct α) :
    ofConj.symm (x + y) = ofConj.symm x + ofConj.symm y := rfl
/-- Right conjugation self-action `act x y = -y + x + y` on `WithConjSelfAct α`. -/
instance instGroupWithAction {α : Type*} [AddGroup α] :
    GroupWithAction (WithConjSelfAct α) where
  act x y := -y + x + y
  add_act _ _ _ := by simp only [add_assoc, add_neg_cancel_left]
  act_add _ _ _ := by rw [neg_add_rev]; simp only [add_assoc]
  act_zero _ := by rw [neg_zero, zero_add, add_zero]
/-- Explicit formula for `GroupWithAction.act` on `WithConjSelfAct α`. -/
lemma act_eq_conj {α : Type*} [AddGroup α] (x y : WithConjSelfAct α) :
    GroupWithAction.act x y = -y + x + y := rfl
/-- Explicit formula `${}^y x = y + x - y` for the dual left self-action on `WithConjSelfAct α`. -/
@[simp, grind =] theorem dualAct_eq_conj {α : Type*} [AddGroup α] (y x : WithConjSelfAct α) :
    GroupWithAction.dualAct y x = y + x - y := by
  rw [GroupWithAction.dualAct_def, act_eq_conj, neg_neg, ← sub_eq_add_neg]
@[simp, grind =] lemma ofConj_act {α : Type*} [AddGroup α] (x y : α) :
    GroupWithAction.act (ofConj x) (ofConj y) = ofConj (-y + x + y) := rfl
lemma ofConj_dualAct {α : Type*} [AddGroup α] (y x : α) :
    GroupWithAction.dualAct (ofConj y) (ofConj x) = ofConj (y + x - y) := by
  rw [GroupWithAction.dualAct_def, ← ofConj_neg, ofConj_act, neg_neg, ← sub_eq_add_neg]

end WithConjSelfAct

/-! ### 7. Bundled Concrete Category `GrpWithActionCat` -/

section CategoryTheorySection

open _root_.CategoryTheory

/-- Bundled category $\mathbf{Gr}^\bullet$ of groups with action and action-preserving additive
group homomorphisms. -/
structure GrpWithActionCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The additive group structure on `carrier`. -/
  [strAdd : AddGroup carrier]
  /-- The self-action structure on `carrier`. -/
  [strAct : GroupWithAction carrier]
attribute [instance] GrpWithActionCat.strAdd GrpWithActionCat.strAct

namespace GrpWithActionCat
/-- Coercion of `GrpWithActionCat` objects to their underlying carrier type. -/
instance instCoeSort : CoeSort GrpWithActionCat (Type u) := ⟨GrpWithActionCat.carrier⟩
attribute [coe] GrpWithActionCat.carrier
/-- Bundle a type carrying `[AddGroup G]` and `[GroupWithAction G]` into `GrpWithActionCat`. -/
abbrev of (G : Type u) [AddGroup G] [GroupWithAction G] : GrpWithActionCat.{u} := ⟨G⟩
/-- Carrier coercion of `GrpWithActionCat.of G`. -/
theorem coe_of (G : Type u) [AddGroup G] [GroupWithAction G] : ↑(of G) = G := rfl
/-- Morphisms in `GrpWithActionCat` wrapping `GroupWithActionHom`. -/
@[ext]
structure Hom (X Y : GrpWithActionCat.{u}) where
  /-- Underlying `GroupWithActionHom`. -/
  hom' : GroupWithActionHom X Y
/-- Category structure on `GrpWithActionCat`. -/
instance instCategory : Category GrpWithActionCat.{u} where
  Hom X Y := Hom X Y; id X := ⟨GroupWithActionHom.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- `ConcreteCategory` structure on `GrpWithActionCat` over `GroupWithActionHom`. -/
instance instConcreteCategory :
    ConcreteCategory GrpWithActionCat (fun X Y ↦ GroupWithActionHom X Y) where
  hom := Hom.hom'
  ofHom := Hom.mk
/-- Underlying `GroupWithActionHom` of a morphism in `GrpWithActionCat`. -/
abbrev Hom.hom {X Y : GrpWithActionCat.{u}} (f : Hom X Y) : GroupWithActionHom X Y :=
  ConcreteCategory.hom (C := GrpWithActionCat) f
/-- Bundle a `GroupWithActionHom` as a morphism in `GrpWithActionCat`. -/
abbrev ofHom {X Y : Type u} [AddGroup X] [GroupWithAction X] [AddGroup Y] [GroupWithAction Y]
    (f : GroupWithActionHom X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := GrpWithActionCat) f
/-- Coercion of the identity morphism in `GrpWithActionCat` to a function. -/
lemma coe_id {X : GrpWithActionCat.{u}} : (𝟙 X : X → X) = id := rfl
/-- Coercion of a composite morphism in `GrpWithActionCat` to function composition. -/
lemma coe_comp {X Y Z : GrpWithActionCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} :
    (f ≫ g : X → Z) = g ∘ f := rfl
@[ext] lemma ext {X Y : GrpWithActionCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h
/-- Extensionality of morphisms in `GrpWithActionCat` via underlying `GroupWithActionHom`s. -/
lemma hom_ext {X Y : GrpWithActionCat.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h
@[simp] lemma hom_id {X : GrpWithActionCat.{u}} : (𝟙 X : X ⟶ X).hom = GroupWithActionHom.id X := rfl
@[simp] lemma hom_comp {X Y Z : GrpWithActionCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp] lemma hom_ofHom {X Y : Type u} [AddGroup X] [GroupWithAction X] [AddGroup Y]
    [GroupWithAction Y] (f : GroupWithActionHom X Y) : (ofHom f).hom = f := rfl
@[simp] lemma ofHom_hom {X Y : GrpWithActionCat.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl
@[simp] lemma ofHom_id {X : Type u} [AddGroup X] [GroupWithAction X] :
    ofHom (GroupWithActionHom.id X) = 𝟙 (of X) := rfl
@[simp] lemma ofHom_comp {X Y Z : Type u} [AddGroup X] [GroupWithAction X]
    [AddGroup Y] [GroupWithAction Y] [AddGroup Z] [GroupWithAction Z]
    (f : GroupWithActionHom X Y) (g : GroupWithActionHom Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
/-- Evaluation of `ofHom f` at an element `x`. -/
lemma ofHom_apply {X Y : Type u} [AddGroup X] [GroupWithAction X] [AddGroup Y] [GroupWithAction Y]
    (f : GroupWithActionHom X Y) (x : X) : ofHom f x = f x := rfl
/-- `Inhabited` instance on `GrpWithActionCat` via `of PUnit`. -/
instance instInhabited : Inhabited GrpWithActionCat.{u} := ⟨of PUnit⟩
/-- Zero morphism `X ⟶ Y` in `GrpWithActionCat`. -/
instance instZeroHom (X Y : GrpWithActionCat.{u}) : Zero (X ⟶ Y) := ⟨⟨0⟩⟩
/-- Zero morphisms in `GrpWithActionCat` given by the trivial homomorphism `0`. -/
instance instHasZeroMorphisms : Limits.HasZeroMorphisms GrpWithActionCat.{u} where
  zero _ _ := inferInstance
  zero_comp _ {_ _} f := ext fun _ ↦ map_zero f.hom
  comp_zero _ _ := ext fun _ ↦ rfl
@[simp] lemma hom_zero (X Y : GrpWithActionCat.{u}) : (0 : X ⟶ Y).hom = 0 := rfl
@[simp] lemma zero_apply (X Y : GrpWithActionCat.{u}) (x : X) : (0 : X ⟶ Y) x = 0 := rfl
/-- Any subsingleton object of `GrpWithActionCat` is a zero object. -/
theorem isZero_of_subsingleton (G : GrpWithActionCat.{u}) [Subsingleton G] : Limits.IsZero G where
  unique_to _ := ⟨⟨0⟩, fun f ↦ ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero]; rfl⟩
  unique_from _ := ⟨⟨0⟩, fun _ ↦ ext fun _ ↦ Subsingleton.elim _ _⟩
/-- `GrpWithActionCat` has a zero object (`of PUnit`). -/
instance instHasZeroObject : Limits.HasZeroObject GrpWithActionCat.{u} :=
  ⟨⟨of PUnit, isZero_of_subsingleton (of PUnit)⟩⟩
/-- Construct a categorical isomorphism in `GrpWithActionCat` from a `GroupWithActionEquiv`. -/
@[expose] def isoMk {X Y : GrpWithActionCat.{u}} (e : GroupWithActionEquiv X Y) : X ≅ Y where
  hom := ⟨e.toGroupWithActionHom⟩
  inv := ⟨e.symm.toGroupWithActionHom⟩
  hom_inv_id := ext e.symm_apply_apply
  inv_hom_id := ext e.apply_symm_apply
@[simp] lemma isoMk_hom_apply {X Y : GrpWithActionCat.{u}} (e : GroupWithActionEquiv X Y) (x : X) :
    (isoMk e).hom x = e x := rfl
@[simp] lemma isoMk_inv_apply {X Y : GrpWithActionCat.{u}} (e : GroupWithActionEquiv X Y) (y : Y) :
    (isoMk e).inv y = e.symm y := rfl
/-- A morphism in `GrpWithActionCat` is an isomorphism if and only if its underlying map is
bijective. -/
theorem isIso_iff_bijective {G H : GrpWithActionCat.{u}} (f : G ⟶ H) :
    IsIso f ↔ Function.Bijective f :=
  ⟨fun _ ↦ ⟨fun x₁ x₂ h ↦ by simpa using congrArg (inv f) h,
      fun y ↦ ⟨inv f y, ConcreteCategory.congr_hom (IsIso.inv_hom_id f) y⟩⟩,
   fun hf ↦ ⟨⟨(isoMk (GroupWithActionEquiv.ofBijective f.hom hf)).inv,
      (isoMk (GroupWithActionEquiv.ofBijective f.hom hf)).hom_inv_id,
      (isoMk (GroupWithActionEquiv.ofBijective f.hom hf)).inv_hom_id⟩⟩⟩
/-- Concrete binary product fan on `of (G × H)` with projections `GroupWithActionHom.fst` and
`GroupWithActionHom.snd`. -/
@[expose] def prodFan (G H : GrpWithActionCat.{u}) : Limits.BinaryFan G H :=
  Limits.BinaryFan.mk (ofHom (GroupWithActionHom.fst G H)) (ofHom (GroupWithActionHom.snd G H))
@[simp] lemma prodFan_pt (G H : GrpWithActionCat.{u}) : (prodFan G H).pt = of (G × H) := rfl
@[simp] lemma prodFan_fst (G H : GrpWithActionCat.{u}) :
    (prodFan G H).fst = ofHom (GroupWithActionHom.fst G H) := rfl
@[simp] lemma prodFan_snd (G H : GrpWithActionCat.{u}) :
    (prodFan G H).snd = ofHom (GroupWithActionHom.snd G H) := rfl
/-- The concrete binary product cone `prodFan G H` is a limit cone in `GrpWithActionCat`. -/
def isLimitProdFan (G H : GrpWithActionCat.{u}) : Limits.IsLimit (prodFan G H) :=
  Limits.BinaryFan.isLimitMk
    (fun s ↦ ofHom (s.fst.hom.prodMk s.snd.hom))
    (fun _ ↦ ext fun _ ↦ rfl)
    (fun _ ↦ ext fun _ ↦ rfl)
    (fun _ _ hm₁ hm₂ ↦ hom_ext <| GroupWithActionHom.prodMk_unique
      (congrArg Hom.hom hm₁) (congrArg Hom.hom hm₂))
/-- `GrpWithActionCat` has all binary products. -/
instance instHasBinaryProducts : Limits.HasBinaryProducts GrpWithActionCat.{u} :=
  let _ : ∀ {G H : GrpWithActionCat.{u}}, Limits.HasBinaryProduct G H :=
    fun {G H} ↦ Limits.HasLimit.mk ⟨prodFan G H, isLimitProdFan G H⟩
  Limits.hasBinaryProducts_of_hasLimit_pair GrpWithActionCat.{u}
/-- In `GrpWithActionCat`, monomorphisms are precisely injective homomorphisms. -/
theorem mono_iff_injective {X Y : GrpWithActionCat.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x₁ x₂ hx ↦ ?_, fun hf ↦ ConcreteCategory.mono_of_injective f hf⟩
  have hsub : f (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
  let u : of ↥f.hom.kerSubobj ⟶ X := ⟨f.hom.kerSubobj.subtypeHom⟩
  have hu : u ≫ f = (0 : of ↥f.hom.kerSubobj ⟶ X) ≫ f := by
    rw [Limits.zero_comp]; exact ext fun z ↦ z.property
  have hu₀ : u = 0 := (cancel_mono f).mp hu
  have hz : u ⟨x₁ - x₂, hsub⟩ = (0 : of ↥f.hom.kerSubobj ⟶ X) ⟨x₁ - x₂, hsub⟩ :=
    ConcreteCategory.congr_hom hu₀ ⟨x₁ - x₂, hsub⟩
  exact sub_eq_zero.mp hz

end GrpWithActionCat

end CategoryTheorySection

/-! ### 8. Equivalence with Multiplicative Left Self-Actions -/

/-- Any multiplicative group with left self-action `G` yields an additive group with right
self-action `Additive G` via `act x y :=
  Additive.ofMul (selfAct (Additive.toMul y)⁻¹ (toMul x))`. -/
instance Additive.instGroupWithAction {G : Type*} [Group G] [MulGroupWithAction G] :
    GroupWithAction (Additive G) where
  act x y := Additive.ofMul (MulGroupWithAction.selfAct (Additive.toMul y)⁻¹ (Additive.toMul x))
  add_act x x' y := by
    change Additive.ofMul (MulGroupWithAction.selfAct (Additive.toMul y)⁻¹
      (Additive.toMul (x + x'))) =
      Additive.ofMul (MulGroupWithAction.selfAct (Additive.toMul y)⁻¹ (Additive.toMul x)) +
      Additive.ofMul (MulGroupWithAction.selfAct (Additive.toMul y)⁻¹ (Additive.toMul x'))
    rw [toMul_add, MulGroupWithAction.selfAct_mul, ofMul_mul]
  act_add x y y' := by
    change Additive.ofMul (MulGroupWithAction.selfAct (Additive.toMul (y + y'))⁻¹
      (Additive.toMul x)) =
      Additive.ofMul (MulGroupWithAction.selfAct (Additive.toMul y')⁻¹
        (Additive.toMul (Additive.ofMul
          (MulGroupWithAction.selfAct (Additive.toMul y)⁻¹ (Additive.toMul x)))))
    rw [toMul_add, mul_inv_rev, MulGroupWithAction.mul_selfAct, toMul_ofMul]
  act_zero x := by
    change Additive.ofMul (MulGroupWithAction.selfAct (Additive.toMul (0 : Additive G))⁻¹
      (Additive.toMul x)) = x
    rw [toMul_zero, inv_one, MulGroupWithAction.one_selfAct, ofMul_toMul]

/-- Evaluation formula for `GroupWithAction.act` on `Additive G`. -/
@[simp, grind =] lemma Additive.act_ofMul {G : Type*} [Group G] [MulGroupWithAction G] (g h : G) :
    GroupWithAction.act (Additive.ofMul g) (Additive.ofMul h) =
      Additive.ofMul (MulGroupWithAction.selfAct h⁻¹ g) := rfl

/-- Evaluation formula for `GroupWithAction.dualAct` on `Additive G`. -/
@[simp, grind =] lemma Additive.dualAct_ofMul {G : Type*} [Group G] [MulGroupWithAction G]
    (g h : G) :
    GroupWithAction.dualAct (Additive.ofMul g) (Additive.ofMul h) =
      Additive.ofMul (MulGroupWithAction.selfAct g h) := by
  rw [GroupWithAction.dualAct_def, ← ofMul_inv, Additive.act_ofMul, inv_inv]

/-- Any additive group with right self-action `G` yields a multiplicative group with left
self-action `Multiplicative G` via `selfAct g h :=
  Multiplicative.ofAdd (dualAct (toAdd g) (toAdd h))`. -/
instance Multiplicative.instMulGroupWithAction {G : Type*} [AddGroup G]
    [GroupWithAction G] : MulGroupWithAction (Multiplicative G) where
  selfAct g h := Multiplicative.ofAdd
    (GroupWithAction.dualAct (Multiplicative.toAdd g) (Multiplicative.toAdd h))
  one_selfAct h := by
    change Multiplicative.ofAdd
      (GroupWithAction.dualAct (Multiplicative.toAdd (1 : Multiplicative G))
        (Multiplicative.toAdd h)) = h
    rw [toAdd_one, GroupWithAction.dualAct_zero_left, ofAdd_toAdd]
  mul_selfAct g₁ g₂ h := by
    change Multiplicative.ofAdd
      (GroupWithAction.dualAct (Multiplicative.toAdd (g₁ * g₂)) (Multiplicative.toAdd h)) =
      Multiplicative.ofAdd (GroupWithAction.dualAct (Multiplicative.toAdd g₁)
        (Multiplicative.toAdd (Multiplicative.ofAdd
          (GroupWithAction.dualAct (Multiplicative.toAdd g₂) (Multiplicative.toAdd h)))))
    rw [toAdd_mul, GroupWithAction.dualAct_add_left, toAdd_ofAdd]
  selfAct_mul g h₁ h₂ := by
    change Multiplicative.ofAdd
      (GroupWithAction.dualAct (Multiplicative.toAdd g) (Multiplicative.toAdd (h₁ * h₂))) =
      Multiplicative.ofAdd
        (GroupWithAction.dualAct (Multiplicative.toAdd g) (Multiplicative.toAdd h₁)) *
      Multiplicative.ofAdd
        (GroupWithAction.dualAct (Multiplicative.toAdd g) (Multiplicative.toAdd h₂))
    rw [toAdd_mul, GroupWithAction.dualAct_add_right, ofAdd_add]
  selfAct_one g := by
    change Multiplicative.ofAdd
      (GroupWithAction.dualAct (Multiplicative.toAdd g)
        (Multiplicative.toAdd (1 : Multiplicative G))) = 1
    rw [toAdd_one, GroupWithAction.dualAct_zero_right, ofAdd_zero]

/-- Evaluation formula for `MulGroupWithAction.selfAct` on `Multiplicative G`. -/
@[simp, grind =] lemma Multiplicative.selfAct_ofAdd {G : Type*} [AddGroup G] [GroupWithAction G]
    (g h : G) :
    MulGroupWithAction.selfAct (Multiplicative.ofAdd g) (Multiplicative.ofAdd h) =
      Multiplicative.ofAdd (GroupWithAction.dualAct g h) := rfl

/-- Convert a morphism of multiplicative groups with left self-action into a morphism of
additive groups with right self-action on `Additive`. -/
@[expose] def MulGroupWithActionHom.toAdditive {G H : Type*} [Group G] [MulGroupWithAction G]
    [Group H] [MulGroupWithAction H] (f : MulGroupWithActionHom G H) :
    GroupWithActionHom (Additive G) (Additive H) where
  toAddMonoidHom := MonoidHom.toAdditive f.toMonoidHom
  map_act' x y := by
    change Additive.ofMul (f (MulGroupWithAction.selfAct (Additive.toMul y)⁻¹
      (Additive.toMul x))) =
      Additive.ofMul (MulGroupWithAction.selfAct
        (Additive.toMul (Additive.ofMul (f (Additive.toMul y))))⁻¹
        (Additive.toMul (Additive.ofMul (f (Additive.toMul x)))))
    rw [toMul_ofMul, toMul_ofMul, f.map_selfAct, map_inv]

@[simp, grind =] lemma MulGroupWithActionHom.toAdditive_apply {G H : Type*} [Group G]
    [MulGroupWithAction G] [Group H] [MulGroupWithAction H] (f : MulGroupWithActionHom G H)
    (x : Additive G) : f.toAdditive x = Additive.ofMul (f (Additive.toMul x)) := rfl

/-- Convert a morphism of additive groups with right self-action into a morphism of
multiplicative groups with left self-action on `Multiplicative`. -/
@[expose] def GroupWithActionHom.toMultiplicative {G H : Type*} [AddGroup G] [GroupWithAction G]
    [AddGroup H] [GroupWithAction H] (f : GroupWithActionHom G H) :
    MulGroupWithActionHom (Multiplicative G) (Multiplicative H) where
  toMonoidHom := AddMonoidHom.toMultiplicative f.toAddMonoidHom
  map_selfAct' g h := by
    change Multiplicative.ofAdd (f (GroupWithAction.dualAct (Multiplicative.toAdd g)
      (Multiplicative.toAdd h))) =
      Multiplicative.ofAdd (GroupWithAction.dualAct
        (Multiplicative.toAdd (Multiplicative.ofAdd (f (Multiplicative.toAdd g))))
        (Multiplicative.toAdd (Multiplicative.ofAdd (f (Multiplicative.toAdd h)))))
    rw [toAdd_ofAdd, toAdd_ofAdd, map_groupWithAction_dualAct]

@[simp, grind =] lemma GroupWithActionHom.toMultiplicative_apply {G H : Type*} [AddGroup G]
    [GroupWithAction G] [AddGroup H] [GroupWithAction H] (f : GroupWithActionHom G H)
    (g : Multiplicative G) :
    f.toMultiplicative g = Multiplicative.ofAdd (f (Multiplicative.toAdd g)) := rfl

/-- Convert a multiplicative subobject `H ≤ G` into an additive subobject of `Additive G`. -/
@[expose] def MulGroupWithAction.IsSubobject.toSubobj {G : Type*} [Group G] [MulGroupWithAction G]
    (H : Subgroup G) [MulGroupWithAction.IsSubobject H] : GroupWithActionSubobj (Additive G) where
  toAddSubgroup := H.toAddSubgroup
  act_mem' {x y} hx hy := by
    have hx' : Additive.toMul x ∈ H := hx
    have hy' : Additive.toMul y ∈ H := hy
    change MulGroupWithAction.selfAct (Additive.toMul y)⁻¹ (Additive.toMul x) ∈ H
    exact MulGroupWithAction.IsSubobject.selfAct_mem (H.inv_mem hy') hx'

@[simp, grind =] lemma MulGroupWithAction.IsSubobject.mem_toSubobj {G : Type*} [Group G]
    [MulGroupWithAction G] (H : Subgroup G) [MulGroupWithAction.IsSubobject H] (x : Additive G) :
    x ∈ MulGroupWithAction.IsSubobject.toSubobj H ↔ Additive.toMul x ∈ H := Iff.rfl

/-- Convert a multiplicative ideal `N ⊴ G` into an additive ideal
`GroupWithActionIdeal (Additive G)`. -/
@[expose] def MulGroupWithAction.IsIdeal.toIdeal {G : Type*} [Group G] [MulGroupWithAction G]
    (N : Subgroup G) [hN : MulGroupWithAction.IsIdeal N] : GroupWithActionIdeal (Additive G) where
  toAddSubgroup := N.toAddSubgroup
  normal' := ⟨fun n hn g ↦ by
    have hn' : Additive.toMul n ∈ N := hn
    change Additive.toMul g * Additive.toMul n * (Additive.toMul g)⁻¹ ∈ N
    exact hN.toNormal.conj_mem (Additive.toMul n) hn' (Additive.toMul g)⟩
  act_mem' {n} y hn := by
    have hn' : Additive.toMul n ∈ N := hn
    change MulGroupWithAction.selfAct (Additive.toMul y)⁻¹ (Additive.toMul n) ∈ N
    exact hN.selfAct_mem hn'
  neg_add_act_mem' x {m} hm := by
    have hm' : Additive.toMul m ∈ N := hm
    change (Additive.toMul x)⁻¹ *
      MulGroupWithAction.selfAct (Additive.toMul m)⁻¹ (Additive.toMul x) ∈ N
    have hinv : MulGroupWithAction.selfAct (Additive.toMul m)⁻¹ (Additive.toMul x) *
        (Additive.toMul x)⁻¹ ∈ N :=
      MulGroupWithAction.IsIdeal.selfAct_mul_inv_mem (N.inv_mem hm')
    have hconj := hN.toNormal.conj_mem _ hinv (Additive.toMul x)⁻¹
    simpa [mul_assoc] using hconj

@[simp, grind =] lemma MulGroupWithAction.IsIdeal.mem_toIdeal {G : Type*} [Group G]
    [MulGroupWithAction G] (N : Subgroup G) [MulGroupWithAction.IsIdeal N] (x : Additive G) :
    x ∈ MulGroupWithAction.IsIdeal.toIdeal N ↔ Additive.toMul x ∈ N := Iff.rfl

/-- Converse ideal correspondence for `Additive G`: the multiplicative subgroup
`Subgroup.toAddSubgroup.symm I.toAddSubgroup ≤ G` underlying any
`I : GroupWithActionIdeal (Additive G)` satisfies `MulGroupWithAction.IsIdeal`. -/
theorem GroupWithActionIdeal.isIdeal_toSubgroup {G : Type*} [Group G] [MulGroupWithAction G]
    (I : GroupWithActionIdeal (Additive G)) :
    MulGroupWithAction.IsIdeal (Subgroup.toAddSubgroup.symm I.toAddSubgroup) :=
  { normal' := ⟨fun n hn g ↦ by
      have hn' : Additive.ofMul n ∈ I := hn
      change Additive.ofMul (g * n * g⁻¹) ∈ I
      rw [ofMul_mul, ofMul_mul, ofMul_inv]
      exact I.normal'.conj_mem (Additive.ofMul n) hn' (Additive.ofMul g)⟩
    selfAct_mem := fun {g n} hn ↦ by
      have hn' : Additive.ofMul n ∈ I := hn
      change Additive.ofMul (MulGroupWithAction.selfAct g n) ∈ I
      rw [← Additive.dualAct_ofMul g n, GroupWithAction.dualAct_def]
      exact I.act_mem (-Additive.ofMul g) hn'
    selfAct_mul_inv_mem := fun {g n} hn ↦ by
      have hn' : Additive.ofMul n ∈ I := hn
      change Additive.ofMul (MulGroupWithAction.selfAct n g * g⁻¹) ∈ I
      have hcomm : Additive.ofMul (g⁻¹ * MulGroupWithAction.selfAct n g) ∈ I := by
        rw [ofMul_mul, ofMul_inv, ← inv_inv n, ← Additive.act_ofMul g n⁻¹]
        have hneg : (-Additive.ofMul n : Additive G) ∈ I := neg_mem hn'
        rw [← ofMul_inv] at hneg
        exact I.neg_add_act_mem (Additive.ofMul g) hneg
      have hconj := I.normal'.conj_mem _ hcomm (Additive.ofMul g)
      change Additive.ofMul (g * (g⁻¹ * MulGroupWithAction.selfAct n g) * g⁻¹) ∈ I at hconj
      simpa [mul_assoc] using hconj }

/-- Ideal correspondence on `Multiplicative G`: for any additive ideal
`I : GroupWithActionIdeal G`, the corresponding multiplicative subgroup `I.toAddSubgroup.toSubgroup`
of `Multiplicative G` satisfies `MulGroupWithAction.IsIdeal`. -/
theorem GroupWithActionIdeal.isIdeal_toSubgroup_multiplicative {G : Type*} [AddGroup G]
    [GroupWithAction G] (I : GroupWithActionIdeal G) :
    MulGroupWithAction.IsIdeal I.toAddSubgroup.toSubgroup :=
  { normal' := ⟨fun n hn g ↦ by
      have hn' : Multiplicative.toAdd n ∈ I := hn
      change Multiplicative.toAdd (g * n * g⁻¹) ∈ I
      rw [toAdd_mul, toAdd_mul, toAdd_inv, ← sub_eq_add_neg]
      have hconj := I.normal'.conj_mem (Multiplicative.toAdd n) hn' (Multiplicative.toAdd g)
      simpa [sub_eq_add_neg] using hconj⟩
    selfAct_mem := fun {g n} hn ↦ by
      have hn' : Multiplicative.toAdd n ∈ I := hn
      change GroupWithAction.dualAct (Multiplicative.toAdd g) (Multiplicative.toAdd n) ∈ I
      rw [GroupWithAction.dualAct_def]
      exact I.act_mem (-Multiplicative.toAdd g) hn'
    selfAct_mul_inv_mem := fun {g n} hn ↦ by
      have hn' : Multiplicative.toAdd n ∈ I := hn
      change GroupWithAction.dualAct (Multiplicative.toAdd n) (Multiplicative.toAdd g) +
        -Multiplicative.toAdd g ∈ I
      have hcomm : -Multiplicative.toAdd g +
          GroupWithAction.act (Multiplicative.toAdd g) (-Multiplicative.toAdd n) ∈ I :=
        I.neg_add_act_mem (Multiplicative.toAdd g) (neg_mem hn')
      have hconj := I.normal'.conj_mem _ hcomm (Multiplicative.toAdd g)
      rw [← GroupWithAction.dualAct_def] at hconj
      simpa [add_assoc] using hconj }

end PaperLib
