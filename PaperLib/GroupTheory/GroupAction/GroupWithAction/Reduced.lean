module

public import PaperLib.GroupTheory.GroupAction.GroupWithAction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Reduced Groups with Action

This module develops the algebraic and categorical theory of **reduced groups with action**
($\mathbf{rGr}^\bullet$), a full subvariety-like subcategory of $\mathbf{Gr}^\bullet$ that plays a
central role as a testbed for derived actions, weak action representability, and action
accessibility in semi-abelian categories, all under standard Lean axioms:

- **Reduced groups with action** (`PaperLib.IsReducedGroupWithAction`): groups with action
  $(G, +, (-)^-)$ satisfying $x^y + z = z + x^y$ whenever $y \neq 0$ and $x^{(y^z)} = x^y$ for all
  $x, y, z \in G$.
- **Unconditional additive commutativity** (`PaperLib.IsReducedGroupWithAction.add_comm`,
  `PaperLib.IsReducedGroupWithAction.instAddCommutative`,
  `PaperLib.IsReducedGroupWithAction.toAddCommGroup`): rewriting any $x \neq 0$ as $(x^{-x})^x$
  forces $(G, +)$ to be abelian for every object of $\mathbf{rGr}^\bullet$, while keeping
  `toAddCommGroup` as an explicit `def` to avoid typeclass diamonds on types already carrying
  `[AddCommGroup]`.
- **Closure, stabilizer, derived subobject, perfect and Noetherian objects**: closure of
  `PaperLib.IsReducedGroupWithAction` under `PUnit`, binary products, subobjects, ideal quotients,
  trivial self-actions on abelian groups, and equivalences; the stabilizer ideal
  `PaperLib.GroupWithAction.stabilizer` and its faithful vanishing property
  (`stabilizer G = ⊥ → Subsingleton G`); the commutator subobject/ideal
  `PaperLib.GroupWithAction.derivedSubobj` / `PaperLib.GroupWithAction.derivedIdeal`,
  `PaperLib.GroupWithAction.IsPerfect`, and `PaperLib.IsNoetherianGroupWithAction`.
- **Bundled concrete category `PaperLib.ReducedGrpWithActionCat`**: full and faithful embedding
  into `PaperLib.GrpWithActionCat`, zero object, equalizers, kernels, concrete pullbacks,
  `mono_iff_injective`, and exactness characterizations of categorical kernel forks.
- **Concrete positive and negative witnesses**: the $6$-element reduced group with action
  `PaperLib.SignZMod3x2` ($\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ with sign inversion
  action) having nontrivial self-action and proper nonzero stabilizer and derived subobject, the
  $12$-element nontrivial perfect group with action `PaperLib.CycleSignZMod3x2x2`
  ($\mathbb{Z}/3\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^2$), contrasted with non-reduced
  conjugation and trivial self-actions on non-abelian groups (in particular $S_3$).

## Main definitions

* `PaperLib.IsReducedGroupWithAction`, `PaperLib.IsReducedGroupWithAction.toAddCommGroup`,
  `PaperLib.GroupWithActionIdeal.ofReduced`.
* `PaperLib.GroupWithAction.stabilizerSubobj`, `PaperLib.GroupWithAction.stabilizer`,
  `PaperLib.GroupWithAction.derivedSubobj`, `PaperLib.GroupWithAction.derivedIdeal`,
  `PaperLib.GroupWithAction.IsPerfect`, `PaperLib.IsNoetherianGroupWithAction`.
* `PaperLib.ReducedGrpWithActionCat`, `PaperLib.ReducedGrpWithActionCat.forgetToGrpWithActionCat`,
  `PaperLib.ReducedGrpWithActionCat.equalizerFork`,
  `PaperLib.ReducedGrpWithActionCat.pullbackSubobj`,
  `PaperLib.ReducedGrpWithActionCat.pullbackCone`.
* `PaperLib.SignZMod3x2`, `PaperLib.CycleSignZMod3x2x2`.

## Main results

* `PaperLib.isReducedGroupWithAction_iff`, `PaperLib.IsReducedGroupWithAction.add_comm`,
  `PaperLib.isReducedGroupWithAction_iff_add_comm_and_act_act_self`.
* `PaperLib.GroupWithAction.act_sub_self_mem_stabilizer`,
  `PaperLib.GroupWithAction.eq_zero_of_stabilizer_eq_bot`,
  `PaperLib.GroupWithAction.subsingleton_of_stabilizer_eq_bot`.
* `PaperLib.GroupWithAction.derivedIdeal_le_iff`,
  `PaperLib.GroupWithAction.derivedSubobj_eq_bot_iff`,
  `PaperLib.GroupWithAction.derivedSubobj_withTrivialSelfAct`,
  `PaperLib.GroupWithAction.derivedSubobj_le_stabilizer`,
  `PaperLib.GroupWithAction.derivedSubobj_derivedSubobj_eq_bot`,
  `PaperLib.GroupWithAction.isPerfect_withTrivialSelfAct_iff`,
  `PaperLib.GroupWithAction.isPerfect_iff_subsingleton_of_isReduced`,
  `PaperLib.GroupWithAction.isPerfect_of_surjective`,
  `PaperLib.GroupWithAction.isPerfect_quotient`.
* `PaperLib.ReducedGrpWithActionCat.mono_iff_injective`,
  `PaperLib.ReducedGrpWithActionCat.isLimitKernelForkOfExact`,
  `PaperLib.ReducedGrpWithActionCat.nonempty_isLimit_kernelFork_iff`.
* `PaperLib.SignZMod3x2.exists_act_ne_self`, `PaperLib.SignZMod3x2.mem_stabilizer_iff`,
  `PaperLib.SignZMod3x2.stabilizer_ne_bot_and_ne_top`,
  `PaperLib.SignZMod3x2.derivedSubobj_eq_stabilizer`,
  `PaperLib.SignZMod3x2.derivedSubobj_ne_bot_and_ne_top`,
  `PaperLib.SignZMod3x2.not_isPerfect`,
  `PaperLib.CycleSignZMod3x2x2.instIsPerfect`,
  `PaperLib.CycleSignZMod3x2x2.not_isReducedGroupWithAction`,
  `PaperLib.not_isReducedGroupWithAction_withConjSelfAct_of_exists_add_ne`,
  `PaperLib.not_isReducedGroupWithAction_withTrivialSelfAct_of_exists_add_ne`,
  `PaperLib.not_isReducedGroupWithAction_withConjSelfAct_perm_fin3`,
  `PaperLib.not_isReducedGroupWithAction_withTrivialSelfAct_perm_fin3`.

## References

* T. Datuashvili (2002), *Central series for groups with action and Leibniz algebras*,
  Georgian Math. J. **9** (4), 671–682, doi:10.1515/gmj.2002.671.
* T. Datuashvili and T. Şahan (2022a), *Actions and semi-direct products in categories of groups
  with action*, Hacet. J. Math. Stat., doi:10.15672/hujms.1028848.
* T. Datuashvili and T. Şahan (2022b), *Pentactions and action representability in the category of
  reduced groups with action*, Georgian Math. J., doi:10.1515/gmj-2022-2205.
* D. J. S. Robinson (1996), *A Course in the Theory of Groups*, 2nd ed., Grad. Texts in Math.
  **80**, Springer-Verlag, New York, doi:10.1007/978-1-4419-8594-1, ISBN 978-1-4612-6443-9.
* E. Riehl (2017), *Category Theory in Context*, Dover Publications, ISBN 048680903X.

## Tags

reduced group with action, stabilizer, derived subobject, perfect group, Noetherian group
-/

public section

namespace PaperLib

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

/-! ### 1. Reduced Groups with Action and Unconditional Additive Commutativity -/

/-- A group with action `G` is *reduced* if `act x y` commutes additively with every `z : G`
whenever `y ≠ 0`, and acting by `act y z` coincides with acting by `y` for all `x, y, z : G`. -/
class IsReducedGroupWithAction (G : Type*) [AddGroup G] [GroupWithAction G] : Prop where
  /-- Additive centrality of `act x y` whenever the acting element `y` is nonzero. -/
  act_add_comm_of_ne_zero {y : G} (hy : y ≠ 0) (x z : G) :
    GroupWithAction.act x y + z = z + GroupWithAction.act x y
  /-- Right self-action depends only on the orbit representative of the acting element. -/
  act_act_self (x y z : G) :
    GroupWithAction.act x (GroupWithAction.act y z) = GroupWithAction.act x y

/-- Characterization of `IsReducedGroupWithAction G` by its two defining identities. -/
@[grind =]
theorem isReducedGroupWithAction_iff (G : Type*) [AddGroup G] [GroupWithAction G] :
    IsReducedGroupWithAction G ↔
      (∀ {y : G}, y ≠ 0 → ∀ x z : G,
        GroupWithAction.act x y + z = z + GroupWithAction.act x y) ∧
      (∀ x y z : G, GroupWithAction.act x (GroupWithAction.act y z) = GroupWithAction.act x y) :=
  ⟨fun h ↦ ⟨fun hy x z ↦ h.act_add_comm_of_ne_zero hy x z, h.act_act_self⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace GroupWithAction

section ReducedIdentities

variable {G : Type*} [AddGroup G] [GroupWithAction G] [IsReducedGroupWithAction G]

/-- In a reduced group with action, `act x (act y z) = act x y` for all `x, y, z : G`. -/
@[simp, grind =]
lemma act_act_self (x y z : G) : act x (act y z) = act x y :=
  IsReducedGroupWithAction.act_act_self x y z

/-- In a reduced group with action, `dualAct (act y z) x = dualAct y x`. -/
@[simp, grind =]
lemma dualAct_act_left (x y z : G) : dualAct (act y z) x = dualAct y x := by
  rw [dualAct_def, ← neg_act, act_act_self, ← dualAct_def]

/-- In a reduced group with action, `dualAct (dualAct z y) x = dualAct y x`. -/
@[simp, grind =]
lemma dualAct_dualAct_left (x y z : G) : dualAct (dualAct z y) x = dualAct y x := by
  rw [dualAct_def z y, dualAct_act_left]

/-- In a reduced group with action, `act x (dualAct z y) = act x y`. -/
@[simp, grind =]
lemma act_dualAct_right (x y z : G) : act x (dualAct z y) = act x y := by
  rw [dualAct_def, act_act_self]

end ReducedIdentities

end GroupWithAction

namespace IsReducedGroupWithAction

variable {G : Type*} [AddGroup G] [GroupWithAction G] [IsReducedGroupWithAction G]

/-- Every reduced group with action has commutative underlying addition: if `x = 0` this is
immediate, and if `x ≠ 0` one rewrites `x = act (act x (-x)) x` and applies
`act_add_comm_of_ne_zero`. -/
theorem add_comm (x y : G) : x + y = y + x := by
  by_cases hx : x = 0
  · subst hx; rw [zero_add, add_zero]
  · calc x + y
      _ = GroupWithAction.act (GroupWithAction.act x (-x)) x + y := by
          rw [GroupWithAction.neg_act_cancel]
      _ = y + GroupWithAction.act (GroupWithAction.act x (-x)) x :=
          act_add_comm_of_ne_zero hx (GroupWithAction.act x (-x)) y
      _ = y + x := by rw [GroupWithAction.neg_act_cancel]

/-- `Std.Commutative` instance for addition on any reduced group with action. -/
scoped instance instAddCommutative : Std.Commutative (α := G) (· + ·) := ⟨add_comm⟩

variable (G) in
/-- Package the underlying additive group of a reduced group with action as an `AddCommGroup`.
Kept as a `def` rather than a global `instance` so types already carrying `[AddCommGroup]` never
incur an `AddCommGroup` diamond. -/
@[expose, instance_reducible]
def toAddCommGroup : AddCommGroup G :=
  { ‹AddGroup G› with add_comm := add_comm }

/-- Every additive subgroup of a reduced group with action is automatically normal. -/
lemma addSubgroupNormal (S : AddSubgroup G) : S.Normal where
  conj_mem n hn g := by
    rw [add_comm g n, add_assoc, add_neg_cancel, add_zero]
    exact hn

end IsReducedGroupWithAction

/-- A group with action `G` is reduced if and only if its underlying addition is commutative and
`act x (act y z) = act x y` holds for all `x, y, z : G`. -/
theorem isReducedGroupWithAction_iff_add_comm_and_act_act_self {G : Type*} [AddGroup G]
    [GroupWithAction G] :
    IsReducedGroupWithAction G ↔
      (∀ x y : G, x + y = y + x) ∧
        ∀ x y z : G, GroupWithAction.act x (GroupWithAction.act y z) = GroupWithAction.act x y :=
  ⟨fun h ↦ ⟨@IsReducedGroupWithAction.add_comm G _ _ h, h.act_act_self⟩,
   fun h ↦ ⟨fun _ x z ↦ h.1 (GroupWithAction.act x _) z, h.2⟩⟩

namespace GroupWithActionIdeal

/-- Construct a `GroupWithActionIdeal G` in a reduced group with action without a manual `Normal`
proof, using unconditional additive commutativity of `G`. -/
@[expose] def ofReduced {G : Type*} [AddGroup G] [GroupWithAction G] [IsReducedGroupWithAction G]
    (S : AddSubgroup G)
    (act_mem : ∀ {n : G} (y : G), n ∈ S → GroupWithAction.act n y ∈ S)
    (neg_add_act_mem : ∀ (x : G) {m : G}, m ∈ S → -x + GroupWithAction.act x m ∈ S) :
    GroupWithActionIdeal G where
  toAddSubgroup := S
  normal' := IsReducedGroupWithAction.addSubgroupNormal S
  act_mem' := act_mem
  neg_add_act_mem' := neg_add_act_mem

@[simp, grind =]
lemma mem_ofReduced {G : Type*} [AddGroup G] [GroupWithAction G] [IsReducedGroupWithAction G]
    {S : AddSubgroup G}
    {h₁ : ∀ {n : G} (y : G), n ∈ S → GroupWithAction.act n y ∈ S}
    {h₂ : ∀ (x : G) {m : G}, m ∈ S → -x + GroupWithAction.act x m ∈ S} {x : G} :
    x ∈ ofReduced S h₁ h₂ ↔ x ∈ S := Iff.rfl

@[simp]
lemma toAddSubgroup_ofReduced {G : Type*} [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] (S : AddSubgroup G)
    (h₁ : ∀ {n : G} (y : G), n ∈ S → GroupWithAction.act n y ∈ S)
    (h₂ : ∀ (x : G) {m : G}, m ∈ S → -x + GroupWithAction.act x m ∈ S) :
    (ofReduced S h₁ h₂).toAddSubgroup = S := rfl

end GroupWithActionIdeal

/-! ### 2. Closure Properties of `IsReducedGroupWithAction` -/

/-- `PUnit` is a reduced group with action. -/
instance PUnit.instIsReducedGroupWithAction : IsReducedGroupWithAction PUnit.{u + 1} where
  act_add_comm_of_ne_zero _ _ _ := Subsingleton.elim _ _
  act_act_self _ _ _ := Subsingleton.elim _ _

/-- Binary products of reduced groups with action are reduced. -/
instance Prod.instIsReducedGroupWithAction {G H : Type*} [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] [AddGroup H] [GroupWithAction H] [IsReducedGroupWithAction H] :
    IsReducedGroupWithAction (G × H) where
  act_add_comm_of_ne_zero _ x z :=
    Prod.ext (IsReducedGroupWithAction.add_comm (GroupWithAction.act x.1 _) z.1)
      (IsReducedGroupWithAction.add_comm (GroupWithAction.act x.2 _) z.2)
  act_act_self x y z :=
    Prod.ext (GroupWithAction.act_act_self x.1 y.1 z.1) (GroupWithAction.act_act_self x.2 y.2 z.2)

/-- Every subobject of a reduced group with action is reduced. -/
instance GroupWithActionSubobj.instIsReducedGroupWithActionSubtype {G : Type*} [AddGroup G]
    [GroupWithAction G] [IsReducedGroupWithAction G] (S : GroupWithActionSubobj G) :
    IsReducedGroupWithAction ↥S where
  act_add_comm_of_ne_zero _ x z :=
    Subtype.ext (IsReducedGroupWithAction.add_comm (GroupWithAction.act x.val _) z.val)
  act_act_self x y z := Subtype.ext (GroupWithAction.act_act_self x.val y.val z.val)

/-- Every quotient of a reduced group with action by an ideal is reduced. -/
instance GroupWithActionIdeal.instIsReducedGroupWithActionQuotient {G : Type*} [AddGroup G]
    [GroupWithAction G] [IsReducedGroupWithAction G] (I : GroupWithActionIdeal G) :
    IsReducedGroupWithAction I.Quotient where
  act_add_comm_of_ne_zero {qy} _ qx qz :=
    I.quotient_induction_on qy fun y ↦
      I.quotient_induction_on qx fun x ↦
        I.quotient_induction_on qz fun z ↦ by
          rw [← map_groupWithAction_act, ← map_add, ← map_add]
          exact congrArg I.mkHom (IsReducedGroupWithAction.add_comm _ z)
  act_act_self qx qy qz :=
    I.quotient_induction_on qx fun x ↦
      I.quotient_induction_on qy fun y ↦
        I.quotient_induction_on qz fun z ↦ by
          rw [← map_groupWithAction_act, ← map_groupWithAction_act, ← map_groupWithAction_act,
            GroupWithAction.act_act_self]

/-- Any abelian group equipped with the trivial self-action is a reduced group with action. -/
instance WithTrivialSelfAct.instIsReducedGroupWithAction {A : Type*} [AddCommGroup A] :
    IsReducedGroupWithAction (WithTrivialSelfAct A) where
  act_add_comm_of_ne_zero _ x z := add_comm (GroupWithAction.act x _) z
  act_act_self x _ _ := by simp only [WithTrivialSelfAct.act_eq_self]

/-- Transfer `IsReducedGroupWithAction` across a `GroupWithActionEquiv`. -/
theorem GroupWithActionEquiv.isReducedGroupWithAction {G H : Type*} [AddGroup G]
    [GroupWithAction G] [AddGroup H] [GroupWithAction H] (e : GroupWithActionEquiv G H)
    [IsReducedGroupWithAction G] : IsReducedGroupWithAction H where
  act_add_comm_of_ne_zero {_} _ x z := e.symm.toAddEquiv.injective <| by
    change e.symm (GroupWithAction.act x _ + z) = e.symm (z + GroupWithAction.act x _)
    rw [map_add, map_add, map_groupWithAction_act]
    exact IsReducedGroupWithAction.add_comm _ _
  act_act_self x y z := e.symm.toAddEquiv.injective <| by
    change e.symm (GroupWithAction.act x (GroupWithAction.act y z)) =
      e.symm (GroupWithAction.act x y)
    rw [map_groupWithAction_act, map_groupWithAction_act, map_groupWithAction_act,
      GroupWithAction.act_act_self]

/-- Invariance of `IsReducedGroupWithAction` under `GroupWithActionEquiv`. -/
theorem GroupWithActionEquiv.isReducedGroupWithAction_iff {G H : Type*} [AddGroup G]
    [GroupWithAction G] [AddGroup H] [GroupWithAction H] (e : GroupWithActionEquiv G H) :
    IsReducedGroupWithAction G ↔ IsReducedGroupWithAction H :=
  ⟨fun _ ↦ e.isReducedGroupWithAction, fun _ ↦ e.symm.isReducedGroupWithAction⟩

/-! ### 3. Stabilizer, Derived Subobject, Perfect Objects, and Noetherian Objects -/

namespace GroupWithAction

section Stabilizer

/-- Subobject `{z : G | ∀ x : G, act x z = x}` of elements acting trivially on `G`. -/
@[expose] def stabilizerSubobj (G : Type*) [AddGroup G] [GroupWithAction G] :
    GroupWithActionSubobj G where
  carrier := {z : G | ∀ x : G, act x z = x}
  zero_mem' x := act_zero x
  add_mem' {z₁ z₂} hz₁ hz₂ x := by rw [act_add, hz₁ x, hz₂ x]
  neg_mem' {z} hz x := by
    have h := hz (act x (-z))
    rw [neg_act_cancel] at h
    exact h.symm
  act_mem' {z₁ z₂} hz₁ hz₂ x := by rw [hz₂ z₁, hz₁ x]

@[grind =]
lemma mem_stabilizerSubobj_iff {G : Type*} [AddGroup G] [GroupWithAction G] {z : G} :
    z ∈ stabilizerSubobj G ↔ ∀ x : G, act x z = x := Iff.rfl

/-- Ideal `Stab(G) = {z : G | ∀ x : G, act x z = x}` of a reduced group with action `G`. -/
@[expose] def stabilizer (G : Type*) [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] : GroupWithActionIdeal G :=
  GroupWithActionIdeal.ofReduced (stabilizerSubobj G).toAddSubgroup
    (fun {n} y hn x ↦ by rw [act_act_self]; exact hn x)
    (fun x {m} hm ↦ by
      change ∀ w : G, act w (-x + act x m) = w
      have hxm : act x m = x := hm x
      rw [hxm, neg_add_cancel]
      exact act_zero)

@[grind =]
lemma mem_stabilizer_iff {G : Type*} [AddGroup G] [GroupWithAction G] [IsReducedGroupWithAction G]
    {z : G} : z ∈ stabilizer G ↔ ∀ x : G, act x z = x := Iff.rfl

@[simp]
lemma stabilizer_toSubobj (G : Type*) [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] : (stabilizer G).toSubobj = stabilizerSubobj G := rfl

/-- Every action difference `-y + act y z` in a reduced group with action lies in `stabilizer G`. -/
lemma neg_add_act_mem_stabilizer {G : Type*} [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] (y z : G) : -y + act y z ∈ stabilizer G :=
  mem_stabilizer_iff.mpr fun x ↦ by rw [act_add, act_act_self, neg_act_cancel]

/-- Every action difference `act a b - a` in a reduced group with action lies in `stabilizer G`. -/
theorem act_sub_self_mem_stabilizer {G : Type*} [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] (a b : G) : act a b - a ∈ stabilizer G :=
  mem_stabilizer_iff.mpr fun x ↦ by rw [sub_eq_add_neg, act_add, act_act_self, act_neg_cancel]

/-- If `stabilizer G = ⊥` for a reduced group with action `G`, every element of `G` equals `0`. -/
theorem eq_zero_of_stabilizer_eq_bot {G : Type*} [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] (h : stabilizer G = ⊥) (g : G) : g = 0 := by
  have hg_stab : g ∈ stabilizer G := mem_stabilizer_iff.mpr fun x ↦ by
    have hmem : -x + act x g ∈ (⊥ : GroupWithActionIdeal G) := h ▸ neg_add_act_mem_stabilizer x g
    exact (neg_add_eq_zero.mp (GroupWithActionIdeal.mem_bot.mp hmem)).symm
  exact GroupWithActionIdeal.mem_bot.mp (h ▸ hg_stab)

/-- A reduced group with action with trivial stabilizer `stabilizer G = ⊥` is a subsingleton. -/
theorem subsingleton_of_stabilizer_eq_bot {G : Type*} [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] (h : stabilizer G = ⊥) : Subsingleton G :=
  ⟨fun a b ↦ (eq_zero_of_stabilizer_eq_bot h a).trans (eq_zero_of_stabilizer_eq_bot h b).symm⟩

end Stabilizer

/-- Whenever `G` has a nonzero element `y ≠ 0`, every `g : G` is realized as `act x y` for some
`x : G` and nonzero `y ≠ 0`. -/
theorem exists_act_ne_zero_eq {G : Type*} [AddGroup G] [GroupWithAction G]
    (h : ∃ y : G, y ≠ 0) (g : G) : ∃ x y : G, y ≠ 0 ∧ act x y = g := by
  obtain ⟨y, hy⟩ := h
  exact ⟨dualAct y g, y, hy, act_dualAct_cancel y g⟩

section DerivedAndPerfect

/-- Derived (commutator) subobject `[G, G]` of a group with action `G`, generated as a
`GroupWithActionSubobj G` by all additive commutators `-x - y + x + y` and action differences
`-x + act x y`. It is automatically a `GroupWithActionIdeal` (`GroupWithAction.derivedIdeal`),
vanishes on abelian groups with trivial self-action, and lies inside `stabilizer G` when `G` is
reduced. -/
@[expose] def derivedSubobj (G : Type*) [AddGroup G] [GroupWithAction G] :
    GroupWithActionSubobj G :=
  GroupWithActionSubobj.closure
    ({z : G | ∃ x y : G, z = -x - y + x + y} ∪ {z : G | ∃ x y : G, z = -x + act x y})

/-- Definitional unfolding of `GroupWithAction.derivedSubobj`. -/
lemma derivedSubobj_def (G : Type*) [AddGroup G] [GroupWithAction G] :
    derivedSubobj G = GroupWithActionSubobj.closure
      ({z : G | ∃ x y : G, z = -x - y + x + y} ∪ {z : G | ∃ x y : G, z = -x + act x y}) :=
  rfl

/-- Every additive commutator `-x - y + x + y` belongs to `derivedSubobj G`. -/
lemma add_commutator_mem_derivedSubobj {G : Type*} [AddGroup G] [GroupWithAction G] (x y : G) :
    -x - y + x + y ∈ derivedSubobj G :=
  GroupWithActionSubobj.mem_closure_of_mem (Or.inl ⟨x, y, rfl⟩)

/-- Every action difference `-x + act x y` belongs to `derivedSubobj G`. -/
lemma neg_add_act_mem_derivedSubobj {G : Type*} [AddGroup G] [GroupWithAction G] (x y : G) :
    -x + act x y ∈ derivedSubobj G :=
  GroupWithActionSubobj.mem_closure_of_mem (Or.inr ⟨x, y, rfl⟩)

/-- The underlying additive subgroup of `derivedSubobj G` is normal in `G`. -/
lemma derivedSubobj_normal (G : Type*) [AddGroup G] [GroupWithAction G] :
    (derivedSubobj G).toAddSubgroup.Normal where
  conj_mem n hn g := by
    have hc : -(-g) - (-n) + (-g) + (-n) ∈ derivedSubobj G :=
      add_commutator_mem_derivedSubobj (-g) (-n)
    have hsum : -(-g) - (-n) + (-g) + (-n) + n ∈ derivedSubobj G := add_mem hc hn
    simpa [sub_eq_add_neg, add_assoc] using hsum

/-- Every right action difference `act x y - x` belongs to `derivedSubobj G`. -/
lemma act_sub_self_mem_derivedSubobj {G : Type*} [AddGroup G] [GroupWithAction G] (x y : G) :
    act x y - x ∈ derivedSubobj G := by
  have hconj := (derivedSubobj_normal G).conj_mem _ (neg_add_act_mem_derivedSubobj x y) x
  simpa [sub_eq_add_neg, add_assoc] using hconj

/-- `derivedSubobj G` is closed under right action by any element `y : G`. -/
lemma act_mem_derivedSubobj_right {G : Type*} [AddGroup G] [GroupWithAction G] {n : G}
    (y : G) (hn : n ∈ derivedSubobj G) : act n y ∈ derivedSubobj G := by
  have hsum : n + (-n + act n y) ∈ derivedSubobj G :=
    add_mem hn (neg_add_act_mem_derivedSubobj n y)
  rwa [add_neg_cancel_left] at hsum

/-- Derived (commutator) ideal `[G, G]` of a group with action `G`, packaging `derivedSubobj G`
as a `GroupWithActionIdeal G`. -/
@[expose] def derivedIdeal (G : Type*) [AddGroup G] [GroupWithAction G] :
    GroupWithActionIdeal G where
  toAddSubgroup := (derivedSubobj G).toAddSubgroup
  normal' := derivedSubobj_normal G
  act_mem' {_} y hn := act_mem_derivedSubobj_right y hn
  neg_add_act_mem' x {m} _ := neg_add_act_mem_derivedSubobj x m

@[simp]
lemma derivedIdeal_toSubobj (G : Type*) [AddGroup G] [GroupWithAction G] :
    (derivedIdeal G).toSubobj = derivedSubobj G := rfl

@[simp, grind =]
lemma mem_derivedIdeal {G : Type*} [AddGroup G] [GroupWithAction G] {x : G} :
    x ∈ derivedIdeal G ↔ x ∈ derivedSubobj G := Iff.rfl

/-- `derivedIdeal G` coincides with the ideal generated by all additive commutators
`-x - y + x + y` and action differences `-x + act x y`. -/
lemma derivedIdeal_eq_closure (G : Type*) [AddGroup G] [GroupWithAction G] :
    derivedIdeal G = GroupWithActionIdeal.closure
      ({z : G | ∃ x y : G, z = -x - y + x + y} ∪ {z : G | ∃ x y : G, z = -x + act x y}) := by
  apply le_antisymm
  · intro x hx
    change x ∈ derivedSubobj G at hx
    let s : Set G :=
      {z : G | ∃ x y : G, z = -x - y + x + y} ∪ {z : G | ∃ x y : G, z = -x + act x y}
    have hle : derivedSubobj G ≤ (GroupWithActionIdeal.closure s).toSubobj :=
      GroupWithActionSubobj.closure_le.mpr (GroupWithActionIdeal.subset_closure s)
    exact hle hx
  · refine GroupWithActionIdeal.closure_le.mpr ?_
    rintro z (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩)
    · exact add_commutator_mem_derivedSubobj x y
    · exact neg_add_act_mem_derivedSubobj x y

/-- An ideal `I` contains `derivedIdeal G` if and only if the quotient `I.Quotient` has
commutative addition and trivial self-action. -/
theorem derivedIdeal_le_iff {G : Type*} [AddGroup G] [GroupWithAction G]
    (I : GroupWithActionIdeal G) :
    derivedIdeal G ≤ I ↔
      (∀ a b : I.Quotient, a + b = b + a) ∧ (∀ a b : I.Quotient, act a b = a) := by
  constructor
  · intro hle
    refine ⟨fun a b ↦ I.quotient_induction_on a fun x ↦ I.quotient_induction_on b fun y ↦ ?_,
        fun a b ↦ I.quotient_induction_on a fun x ↦ I.quotient_induction_on b fun y ↦ ?_⟩
    · have hmem : -y - x + y + x ∈ I := hle (add_commutator_mem_derivedSubobj y x)
      have hzero : -(I.mkHom x + I.mkHom y) + (I.mkHom y + I.mkHom x) = 0 := by
        calc -(I.mkHom x + I.mkHom y) + (I.mkHom y + I.mkHom x)
            = -(I.mkHom y) - I.mkHom x + I.mkHom y + I.mkHom x := by
              rw [neg_add_rev, ← sub_eq_add_neg, ← add_assoc]
          _ = I.mkHom (-y - x + y + x) := by
              simp only [map_add, map_neg, map_sub]
          _ = 0 := I.mkHom_eq_zero_iff.mpr hmem
      exact neg_add_eq_zero.mp hzero
    · have hmem : -x + act x y ∈ I := hle (neg_add_act_mem_derivedSubobj x y)
      have hzero : -(I.mkHom x) + act (I.mkHom x) (I.mkHom y) = 0 := by
        rw [← map_neg, ← map_groupWithAction_act, ← map_add]
        exact I.mkHom_eq_zero_iff.mpr hmem
      exact (neg_add_eq_zero.mp hzero).symm
  · rintro ⟨hcomm, hact⟩
    rw [derivedIdeal_eq_closure]
    refine GroupWithActionIdeal.closure_le.mpr ?_
    rintro z (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩)
    · rw [SetLike.mem_coe, ← I.mkHom_eq_zero_iff, map_add, map_add, map_sub, map_neg,
        sub_eq_add_neg, add_assoc (-(I.mkHom x)) (-(I.mkHom y)) (I.mkHom x),
        hcomm (-(I.mkHom y)) (I.mkHom x), ← add_assoc (-(I.mkHom x)) (I.mkHom x) (-(I.mkHom y)),
        neg_add_cancel, zero_add, neg_add_cancel]
    · rw [SetLike.mem_coe, ← I.mkHom_eq_zero_iff, map_add, map_neg, map_groupWithAction_act,
        hact (I.mkHom x) (I.mkHom y), neg_add_cancel]

/-- The abelianization quotient `(derivedIdeal G).Quotient` has commutative addition. -/
theorem quotient_derivedIdeal_add_comm (G : Type*) [AddGroup G] [GroupWithAction G]
    (a b : (derivedIdeal G).Quotient) : a + b = b + a :=
  ((derivedIdeal_le_iff (derivedIdeal G)).mp le_rfl).1 a b

/-- The abelianization quotient `(derivedIdeal G).Quotient` has trivial self-action. -/
theorem quotient_derivedIdeal_act_eq_self (G : Type*) [AddGroup G] [GroupWithAction G]
    (a b : (derivedIdeal G).Quotient) : act a b = a :=
  ((derivedIdeal_le_iff (derivedIdeal G)).mp le_rfl).2 a b

/-- The abelianization quotient `(derivedIdeal G).Quotient` is a reduced group with action. -/
theorem isReducedGroupWithAction_quotient_derivedIdeal (G : Type*) [AddGroup G]
    [GroupWithAction G] : IsReducedGroupWithAction (derivedIdeal G).Quotient :=
  (isReducedGroupWithAction_iff_add_comm_and_act_act_self).mpr
    ⟨quotient_derivedIdeal_add_comm G, fun x y z ↦ by
      rw [quotient_derivedIdeal_act_eq_self, quotient_derivedIdeal_act_eq_self]⟩

/-- `derivedSubobj G = ⊥` if and only if `G` has commutative addition and trivial self-action. -/
theorem derivedSubobj_eq_bot_iff (G : Type*) [AddGroup G] [GroupWithAction G] :
    derivedSubobj G = ⊥ ↔ (∀ x y : G, x + y = y + x) ∧ (∀ x y : G, act x y = x) := by
  constructor
  · intro hbot
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have hmem : -y - x + y + x ∈ (⊥ : GroupWithActionSubobj G) :=
        hbot ▸ add_commutator_mem_derivedSubobj y x
      have h0 : -y - x + y + x = 0 := GroupWithActionSubobj.mem_bot.mp hmem
      have h1 : -(x + y) + (y + x) = 0 := by
        rw [neg_add_rev, ← sub_eq_add_neg, ← add_assoc]
        exact h0
      exact neg_add_eq_zero.mp h1
    · have hmem : -x + act x y ∈ (⊥ : GroupWithActionSubobj G) :=
        hbot ▸ neg_add_act_mem_derivedSubobj x y
      exact (neg_add_eq_zero.mp (GroupWithActionSubobj.mem_bot.mp hmem)).symm
  · rintro ⟨hcomm, hact⟩
    rw [derivedSubobj_def, eq_bot_iff, GroupWithActionSubobj.closure_le]
    rintro z (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩)
    · rw [SetLike.mem_coe, GroupWithActionSubobj.mem_bot, sub_eq_add_neg,
        add_assoc (-x) (-y) x, hcomm (-y) x, ← add_assoc (-x) x (-y), neg_add_cancel, zero_add,
        neg_add_cancel]
    · rw [SetLike.mem_coe, GroupWithActionSubobj.mem_bot, hact x y, neg_add_cancel]

/-- Every abelian group equipped with the trivial self-action has trivial derived subobject `⊥`. -/
theorem derivedSubobj_withTrivialSelfAct (A : Type*) [AddCommGroup A] :
    derivedSubobj (WithTrivialSelfAct A) = ⊥ :=
  (derivedSubobj_eq_bot_iff (WithTrivialSelfAct A)).mpr
    ⟨add_comm, WithTrivialSelfAct.act_eq_self⟩

/-- In every reduced group with action `G`, the derived subobject `derivedSubobj G` lies inside
`stabilizer G`. -/
theorem derivedSubobj_le_stabilizer (G : Type*) [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] : derivedSubobj G ≤ (stabilizer G).toSubobj := by
  rw [derivedSubobj_def, GroupWithActionSubobj.closure_le]
  rintro z (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩)
  · have hcomm := IsReducedGroupWithAction.add_comm (G := G)
    have h0 : -x - y + x + y = 0 := by
      rw [sub_eq_add_neg, add_assoc (-x) (-y) x, hcomm (-y) x, ← add_assoc (-x) x (-y),
        neg_add_cancel, zero_add, neg_add_cancel]
    rw [h0]
    exact zero_mem _
  · exact neg_add_act_mem_stabilizer x y

/-- In every reduced group with action `G`, `derivedIdeal G ≤ stabilizer G`. -/
theorem derivedIdeal_le_stabilizer (G : Type*) [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] : derivedIdeal G ≤ stabilizer G :=
  fun _ hx ↦ derivedSubobj_le_stabilizer G hx

/-- In every reduced group with action `G`, the second derived subobject
`derivedSubobj ↥(derivedSubobj G)` vanishes (`⊥`). -/
theorem derivedSubobj_derivedSubobj_eq_bot (G : Type*) [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] : derivedSubobj ↥(derivedSubobj G) = ⊥ := by
  rw [derivedSubobj_eq_bot_iff]
  refine ⟨fun x y ↦ Subtype.ext (IsReducedGroupWithAction.add_comm x.val y.val), fun x y ↦ ?_⟩
  have hy : y.val ∈ stabilizer G := derivedSubobj_le_stabilizer G y.property
  exact Subtype.ext (mem_stabilizer_iff.mp hy x.val)

/-- A group with action `G` is *perfect* if `derivedSubobj G = ⊤`. -/
class IsPerfect (G : Type*) [AddGroup G] [GroupWithAction G] : Prop where
  /-- The derived (commutator) subobject equals the whole group `⊤`. -/
  derivedSubobj_eq_top : derivedSubobj G = ⊤

@[grind =]
theorem isPerfect_iff (G : Type*) [AddGroup G] [GroupWithAction G] :
    IsPerfect G ↔ derivedSubobj G = ⊤ :=
  ⟨fun h ↦ h.derivedSubobj_eq_top, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton group with action is trivially perfect. -/
theorem isPerfect_of_subsingleton (G : Type*) [AddGroup G] [GroupWithAction G] [Subsingleton G] :
    IsPerfect G :=
  ⟨(GroupWithActionSubobj.eq_top_iff' _).mpr fun x ↦ by
    rw [Subsingleton.elim x 0]; exact zero_mem _⟩

/-- An abelian group with the trivial self-action is perfect if and only if it is a
subsingleton. -/
theorem isPerfect_withTrivialSelfAct_iff (A : Type*) [AddCommGroup A] :
    IsPerfect (WithTrivialSelfAct A) ↔ Subsingleton A := by
  rw [isPerfect_iff, derivedSubobj_withTrivialSelfAct]
  constructor
  · intro hbot
    have hx0 : ∀ a : WithTrivialSelfAct A, a = 0 := fun a ↦
      GroupWithActionSubobj.mem_bot.mp (hbot ▸ GroupWithActionSubobj.mem_top a)
    exact ⟨fun a b ↦ WithTrivialSelfAct.ofTrivial.injective
      ((hx0 (WithTrivialSelfAct.ofTrivial a)).trans
        (hx0 (WithTrivialSelfAct.ofTrivial b)).symm)⟩
  · intro _
    exact GroupWithActionSubobj.ext fun x ↦
      ⟨fun _ ↦ GroupWithActionSubobj.mem_top x,
       fun _ ↦ by rw [Subsingleton.elim x 0]; exact zero_mem _⟩

/-- No nontrivial abelian group equipped with the trivial self-action is perfect. -/
theorem not_isPerfect_withTrivialSelfAct (A : Type*) [AddCommGroup A] [Nontrivial A] :
    ¬ IsPerfect (WithTrivialSelfAct A) :=
  fun h ↦ absurd ((isPerfect_withTrivialSelfAct_iff A).mp h) (not_subsingleton A)

/-- A reduced group with action is perfect if and only if it is a subsingleton. -/
theorem isPerfect_iff_subsingleton_of_isReduced (G : Type*) [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] : IsPerfect G ↔ Subsingleton G := by
  refine ⟨fun hP ↦ ?_, fun _ ↦ isPerfect_of_subsingleton G⟩
  have hstab : stabilizer G = ⊤ := GroupWithActionIdeal.ext fun x ↦
    ⟨fun _ ↦ GroupWithActionIdeal.mem_top x,
     fun _ ↦ derivedSubobj_le_stabilizer G (hP.derivedSubobj_eq_top ▸
       GroupWithActionSubobj.mem_top x)⟩
  have hbot : derivedSubobj G = ⊥ := (derivedSubobj_eq_bot_iff G).mpr
    ⟨IsReducedGroupWithAction.add_comm,
     fun x y ↦ mem_stabilizer_iff.mp (hstab ▸ GroupWithActionIdeal.mem_top y) x⟩
  have htop : (⊥ : GroupWithActionSubobj G) = ⊤ := hbot.symm.trans hP.derivedSubobj_eq_top
  exact ⟨fun a b ↦
    (GroupWithActionSubobj.mem_bot.mp (htop ▸ GroupWithActionSubobj.mem_top a)).trans
    (GroupWithActionSubobj.mem_bot.mp (htop ▸ GroupWithActionSubobj.mem_top b)).symm⟩

/-- No nontrivial reduced group with action is perfect. -/
theorem not_isPerfect_of_isReduced_nontrivial (G : Type*) [AddGroup G] [GroupWithAction G]
    [IsReducedGroupWithAction G] [Nontrivial G] : ¬ IsPerfect G :=
  fun h ↦ absurd ((isPerfect_iff_subsingleton_of_isReduced G).mp h) (not_subsingleton G)

/-- Surjective morphisms of groups with action map `derivedSubobj` onto `derivedSubobj`. -/
lemma map_derivedSubobj_of_surjective {G H : Type*} [AddGroup G] [GroupWithAction G]
    [AddGroup H] [GroupWithAction H] (f : GroupWithActionHom G H) (hf : Function.Surjective f) :
    GroupWithActionSubobj.map f (derivedSubobj G) = derivedSubobj H := by
  rw [derivedSubobj_def, derivedSubobj_def, GroupWithActionSubobj.map_closure]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩, rfl⟩
    · exact Or.inl ⟨f x, f y, by simp only [map_add, map_neg, map_sub]⟩
    · exact Or.inr ⟨f x, f y, by simp only [map_add, map_neg, map_groupWithAction_act]⟩
  · rintro (⟨u, v, rfl⟩ | ⟨u, v, rfl⟩)
    · obtain ⟨x, rfl⟩ := hf u
      obtain ⟨y, rfl⟩ := hf v
      exact ⟨-x - y + x + y, Or.inl ⟨x, y, rfl⟩, by simp only [map_add, map_neg, map_sub]⟩
    · obtain ⟨x, rfl⟩ := hf u
      obtain ⟨y, rfl⟩ := hf v
      exact ⟨-x + act x y, Or.inr ⟨x, y, rfl⟩,
        by simp only [map_add, map_neg, map_groupWithAction_act]⟩

/-- Any surjective homomorphic image of a perfect group with action is perfect. -/
theorem isPerfect_of_surjective {G H : Type*} [AddGroup G] [GroupWithAction G]
    [AddGroup H] [GroupWithAction H] [IsPerfect G] (f : GroupWithActionHom G H)
    (hf : Function.Surjective f) : IsPerfect H :=
  ⟨by
    rw [← map_derivedSubobj_of_surjective f hf, IsPerfect.derivedSubobj_eq_top (G := G)]
    exact GroupWithActionSubobj.map_top_of_surjective f hf⟩

/-- Any quotient of a perfect group with action by an ideal is perfect. -/
theorem isPerfect_quotient {G : Type*} [AddGroup G] [GroupWithAction G] [IsPerfect G]
    (I : GroupWithActionIdeal G) : IsPerfect I.Quotient :=
  isPerfect_of_surjective I.mkHom I.mkHom_surjective

end DerivedAndPerfect

end GroupWithAction

/-! ### 4. Noetherian Groups with Action -/

/-- A group with action `G` is *Noetherian* if its lattice of ideals `GroupWithActionIdeal G`
satisfies the ascending chain condition (`WellFoundedGT`). -/
class IsNoetherianGroupWithAction (G : Type*) [AddGroup G] [GroupWithAction G] : Prop where
  /-- Well-foundedness of `>` on `GroupWithActionIdeal G`. -/
  wellFounded_gt : WellFoundedGT (GroupWithActionIdeal G)

@[grind =]
theorem isNoetherianGroupWithAction_iff (G : Type*) [AddGroup G] [GroupWithAction G] :
    IsNoetherianGroupWithAction G ↔ WellFoundedGT (GroupWithActionIdeal G) :=
  ⟨fun h ↦ h.wellFounded_gt, fun h ↦ ⟨h⟩⟩

/-- Well-foundedness of `>` on `GroupWithActionIdeal G` for a Noetherian group with action. -/
instance IsNoetherianGroupWithAction.instWellFoundedGT {G : Type*} [AddGroup G] [GroupWithAction G]
    [IsNoetherianGroupWithAction G] : WellFoundedGT (GroupWithActionIdeal G) :=
  IsNoetherianGroupWithAction.wellFounded_gt

/-- Every finite group with action is Noetherian. -/
instance instIsNoetherianGroupWithActionOfFinite {G : Type*} [AddGroup G] [GroupWithAction G]
    [Finite G] : IsNoetherianGroupWithAction G :=
  let _ : Finite (GroupWithActionIdeal G) :=
    Finite.of_injective (SetLike.coe : GroupWithActionIdeal G → Set G) SetLike.coe_injective
  ⟨Finite.to_wellFoundedGT⟩

/-- Any finitely generated abelian group equipped with the trivial self-action is a Noetherian
group with action. -/
instance WithTrivialSelfAct.instIsNoetherianGroupWithAction {A : Type*} [AddCommGroup A]
    [AddGroup.FG A] : IsNoetherianGroupWithAction (WithTrivialSelfAct A) := by
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr ‹AddGroup.FG A›
  have hwf : WellFounded (fun x₁ x₂ : Submodule ℤ A ↦ x₂ < x₁) :=
    (inferInstance : WellFoundedGT (Submodule ℤ A))
  let toSubmod (I : GroupWithActionIdeal (WithTrivialSelfAct A)) : Submodule ℤ A :=
    { carrier := {a : A | WithTrivialSelfAct.addEquiv A a ∈ I}
      add_mem' := fun {a b} ha hb ↦ by
        change WithTrivialSelfAct.addEquiv A (a + b) ∈ I
        rw [map_add]; exact add_mem ha hb
      zero_mem' := by
        change WithTrivialSelfAct.addEquiv A 0 ∈ I
        rw [map_zero]; exact zero_mem I
      smul_mem' := fun n {a} ha ↦ by
        change WithTrivialSelfAct.addEquiv A (n • a) ∈ I
        rw [map_zsmul]; exact zsmul_mem ha n }
  let emb : GroupWithActionIdeal (WithTrivialSelfAct A) ↪o Submodule ℤ A :=
    { toFun := toSubmod
      inj' I₁ I₂ h := GroupWithActionIdeal.ext fun x ↦ by
        have hx := SetLike.ext_iff.mp h ((WithTrivialSelfAct.addEquiv A).symm x)
        change WithTrivialSelfAct.addEquiv A ((WithTrivialSelfAct.addEquiv A).symm x) ∈ I₁ ↔
          WithTrivialSelfAct.addEquiv A ((WithTrivialSelfAct.addEquiv A).symm x) ∈ I₂ at hx
        simpa only [AddEquiv.apply_symm_apply] using hx
      map_rel_iff' {I₁ I₂} :=
        ⟨fun h x hx ↦ by
          have ha : (WithTrivialSelfAct.addEquiv A).symm x ∈ toSubmod I₁ := by
            change WithTrivialSelfAct.addEquiv A ((WithTrivialSelfAct.addEquiv A).symm x) ∈ I₁
            rwa [AddEquiv.apply_symm_apply]
          have hb : (WithTrivialSelfAct.addEquiv A).symm x ∈ toSubmod I₂ := h ha
          change WithTrivialSelfAct.addEquiv A ((WithTrivialSelfAct.addEquiv A).symm x) ∈ I₂ at hb
          rwa [AddEquiv.apply_symm_apply] at hb,
         fun h a ha ↦ h ha⟩ }
  exact ⟨Subrelation.wf (r := fun x₁ x₂ ↦ x₂ < x₁) (fun {_ _} h ↦ emb.lt_iff_lt.mpr h)
    (InvImage.wf (r := fun x₁ x₂ : Submodule ℤ A ↦ x₂ < x₁) emb hwf)⟩

/-! ### 5. Bundled Full Subcategory `ReducedGrpWithActionCat` -/

/-- Bundled category $\mathbf{rGr}^\bullet$ of reduced groups with action and action-preserving
additive group homomorphisms. -/
structure ReducedGrpWithActionCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The additive group structure on `carrier`. -/
  [strAdd : AddGroup carrier]
  /-- The self-action structure on `carrier`. -/
  [strAct : GroupWithAction carrier]
  /-- Reducedness of the self-action on `carrier`. -/
  [strRed : IsReducedGroupWithAction carrier]

attribute [instance] ReducedGrpWithActionCat.strAdd ReducedGrpWithActionCat.strAct
  ReducedGrpWithActionCat.strRed

namespace ReducedGrpWithActionCat

/-- Coercion of `ReducedGrpWithActionCat` objects to their underlying carrier type. -/
instance instCoeSort : CoeSort ReducedGrpWithActionCat (Type u) :=
  ⟨ReducedGrpWithActionCat.carrier⟩

attribute [coe] ReducedGrpWithActionCat.carrier

/-- Construct a bundled object of `ReducedGrpWithActionCat` from a type carrying `[AddGroup]`,
`[GroupWithAction]`, and `[IsReducedGroupWithAction]`. -/
abbrev of (G : Type u) [AddGroup G] [GroupWithAction G] [IsReducedGroupWithAction G] :
    ReducedGrpWithActionCat.{u} := ⟨G⟩

/-- Carrier coercion of `ReducedGrpWithActionCat.of G`. -/
theorem coe_of (G : Type u) [AddGroup G] [GroupWithAction G] [IsReducedGroupWithAction G] :
    ↑(of G) = G := rfl

/-- Morphisms in `ReducedGrpWithActionCat` wrapping `GroupWithActionHom`. -/
@[ext]
structure Hom (X Y : ReducedGrpWithActionCat.{u}) where
  /-- Underlying `GroupWithActionHom`. -/
  hom' : GroupWithActionHom X Y

/-- Category structure on `ReducedGrpWithActionCat`. -/
instance instCategory : Category ReducedGrpWithActionCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨GroupWithActionHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- `ConcreteCategory` structure on `ReducedGrpWithActionCat` over `GroupWithActionHom`. -/
instance instConcreteCategory :
    ConcreteCategory ReducedGrpWithActionCat (fun X Y ↦ GroupWithActionHom X Y) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Underlying `GroupWithActionHom` of a morphism in `ReducedGrpWithActionCat`. -/
abbrev Hom.hom {X Y : ReducedGrpWithActionCat.{u}} (f : Hom X Y) : GroupWithActionHom X Y :=
  ConcreteCategory.hom (C := ReducedGrpWithActionCat) f

/-- Bundle a `GroupWithActionHom` between reduced groups with action as a morphism in
`ReducedGrpWithActionCat`. -/
abbrev ofHom {X Y : Type u} [AddGroup X] [GroupWithAction X] [IsReducedGroupWithAction X]
    [AddGroup Y] [GroupWithAction Y] [IsReducedGroupWithAction Y]
    (f : GroupWithActionHom X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := ReducedGrpWithActionCat) f

/-- Coercion of the identity morphism in `ReducedGrpWithActionCat` to a function. -/
lemma coe_id {X : ReducedGrpWithActionCat.{u}} : (𝟙 X : X → X) = id := rfl

/-- Coercion of a composite morphism in `ReducedGrpWithActionCat` to function composition. -/
lemma coe_comp {X Y Z : ReducedGrpWithActionCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} :
    (f ≫ g : X → Z) = g ∘ f := rfl

@[ext] lemma ext {X Y : ReducedGrpWithActionCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ h

/-- Extensionality of morphisms in `ReducedGrpWithActionCat` via `GroupWithActionHom`s. -/
lemma hom_ext {X Y : ReducedGrpWithActionCat.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp] lemma hom_id {X : ReducedGrpWithActionCat.{u}} :
    (𝟙 X : X ⟶ X).hom = GroupWithActionHom.id X := rfl

@[simp] lemma hom_comp {X Y Z : ReducedGrpWithActionCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp] lemma hom_ofHom {X Y : Type u} [AddGroup X] [GroupWithAction X] [IsReducedGroupWithAction X]
    [AddGroup Y] [GroupWithAction Y] [IsReducedGroupWithAction Y]
    (f : GroupWithActionHom X Y) : (ofHom f).hom = f := rfl

@[simp] lemma ofHom_hom {X Y : ReducedGrpWithActionCat.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl

@[simp] lemma ofHom_id {X : Type u} [AddGroup X] [GroupWithAction X] [IsReducedGroupWithAction X] :
    ofHom (GroupWithActionHom.id X) = 𝟙 (of X) := rfl

@[simp] lemma ofHom_comp {X Y Z : Type u} [AddGroup X] [GroupWithAction X]
    [IsReducedGroupWithAction X] [AddGroup Y] [GroupWithAction Y] [IsReducedGroupWithAction Y]
    [AddGroup Z] [GroupWithAction Z] [IsReducedGroupWithAction Z]
    (f : GroupWithActionHom X Y) (g : GroupWithActionHom Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Evaluation of `ofHom f` at an element `x`. -/
lemma ofHom_apply {X Y : Type u} [AddGroup X] [GroupWithAction X] [IsReducedGroupWithAction X]
    [AddGroup Y] [GroupWithAction Y] [IsReducedGroupWithAction Y]
    (f : GroupWithActionHom X Y) (x : X) : ofHom f x = f x := rfl

/-- `Inhabited` instance on `ReducedGrpWithActionCat` via `of PUnit`. -/
instance instInhabited : Inhabited ReducedGrpWithActionCat.{u} := ⟨of PUnit⟩

/-- Full and faithful inclusion functor `ReducedGrpWithActionCat ⥤ GrpWithActionCat`. -/
@[expose] def forgetToGrpWithActionCat : ReducedGrpWithActionCat.{u} ⥤ GrpWithActionCat.{u} where
  obj X := GrpWithActionCat.of X
  map f := GrpWithActionCat.ofHom f.hom

@[simp] lemma forgetToGrpWithActionCat_obj (X : ReducedGrpWithActionCat.{u}) :
    forgetToGrpWithActionCat.obj X = GrpWithActionCat.of X := rfl

@[simp] lemma forgetToGrpWithActionCat_map {X Y : ReducedGrpWithActionCat.{u}} (f : X ⟶ Y) :
    forgetToGrpWithActionCat.map f = GrpWithActionCat.ofHom f.hom := rfl

/-- Witness that `forgetToGrpWithActionCat` is fully faithful. -/
def fullyFaithfulForgetToGrpWithActionCat : forgetToGrpWithActionCat.{u}.FullyFaithful where
  preimage f := ⟨f.hom⟩

/-- `forgetToGrpWithActionCat` is a full functor. -/
instance instFullForgetToGrpWithActionCat : forgetToGrpWithActionCat.{u}.Full :=
  fullyFaithfulForgetToGrpWithActionCat.full

/-- `forgetToGrpWithActionCat` is a faithful functor. -/
instance instFaithfulForgetToGrpWithActionCat : forgetToGrpWithActionCat.{u}.Faithful :=
  fullyFaithfulForgetToGrpWithActionCat.faithful

/-- Zero morphism `X ⟶ Y` in `ReducedGrpWithActionCat`. -/
instance instZeroHom (X Y : ReducedGrpWithActionCat.{u}) : Zero (X ⟶ Y) := ⟨⟨0⟩⟩

/-- Zero morphisms in `ReducedGrpWithActionCat` given by `0 : GroupWithActionHom X Y`. -/
instance instHasZeroMorphisms : HasZeroMorphisms ReducedGrpWithActionCat.{u} where
  zero _ _ := inferInstance
  zero_comp _ {_ _} f := ext fun _ ↦ map_zero f.hom
  comp_zero _ _ := ext fun _ ↦ rfl

@[simp] lemma hom_zero (X Y : ReducedGrpWithActionCat.{u}) : (0 : X ⟶ Y).hom = 0 := rfl

@[simp] lemma zero_apply (X Y : ReducedGrpWithActionCat.{u}) (x : X) : (0 : X ⟶ Y) x = 0 := rfl

/-- `forgetToGrpWithActionCat` preserves zero morphisms. -/
instance instPreservesZeroMorphismsForgetToGrpWithActionCat :
    forgetToGrpWithActionCat.{u}.PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Any subsingleton object of `ReducedGrpWithActionCat` is a zero object. -/
theorem isZero_of_subsingleton (G : ReducedGrpWithActionCat.{u}) [Subsingleton G] : IsZero G where
  unique_to _ := ⟨⟨0⟩, fun f ↦ ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero]; rfl⟩
  unique_from _ := ⟨⟨0⟩, fun _ ↦ ext fun _ ↦ Subsingleton.elim _ _⟩

/-- `ReducedGrpWithActionCat` has a zero object (`of PUnit`). -/
instance instHasZeroObject : HasZeroObject ReducedGrpWithActionCat.{u} :=
  ⟨⟨of PUnit, isZero_of_subsingleton (of PUnit)⟩⟩

/-- Construct an isomorphism in `ReducedGrpWithActionCat` from a `GroupWithActionEquiv`. -/
@[expose] def isoMk {X Y : ReducedGrpWithActionCat.{u}} (e : GroupWithActionEquiv X Y) : X ≅ Y where
  hom := ⟨e.toGroupWithActionHom⟩
  inv := ⟨e.symm.toGroupWithActionHom⟩
  hom_inv_id := ext e.symm_apply_apply
  inv_hom_id := ext e.apply_symm_apply

@[simp]
lemma isoMk_hom_apply {X Y : ReducedGrpWithActionCat.{u}} (e : GroupWithActionEquiv X Y) (x : X) :
    (isoMk e).hom x = e x := rfl

@[simp]
lemma isoMk_inv_apply {X Y : ReducedGrpWithActionCat.{u}} (e : GroupWithActionEquiv X Y) (y : Y) :
    (isoMk e).inv y = e.symm y := rfl

/-- A morphism in `ReducedGrpWithActionCat` is an isomorphism if and only if its underlying map is
bijective. -/
theorem isIso_iff_bijective {X Y : ReducedGrpWithActionCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f :=
  ⟨fun _ ↦ ⟨fun x₁ x₂ h ↦ by
      simpa using congrArg (inv f) h,
    fun y ↦ ⟨inv f y, ConcreteCategory.congr_hom (IsIso.inv_hom_id f) y⟩⟩,
   fun hf ↦ ⟨⟨(isoMk (GroupWithActionEquiv.ofBijective f.hom hf)).inv,
      (isoMk (GroupWithActionEquiv.ofBijective f.hom hf)).hom_inv_id,
      (isoMk (GroupWithActionEquiv.ofBijective f.hom hf)).inv_hom_id⟩⟩⟩

/-- In `ReducedGrpWithActionCat`, monomorphisms are precisely injective homomorphisms. -/
theorem mono_iff_injective {X Y : ReducedGrpWithActionCat.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x₁ x₂ hx ↦ ?_, fun hf ↦ ConcreteCategory.mono_of_injective f hf⟩
  have hsub : f (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
  let u : of ↥f.hom.kerSubobj ⟶ X := ⟨f.hom.kerSubobj.subtypeHom⟩
  have hu : u ≫ f = (0 : of ↥f.hom.kerSubobj ⟶ X) ≫ f := by
    rw [zero_comp]
    exact ext fun z ↦ z.property
  have hu₀ : u = 0 := (cancel_mono f).mp hu
  have hz : u ⟨x₁ - x₂, hsub⟩ = (0 : of ↥f.hom.kerSubobj ⟶ X) ⟨x₁ - x₂, hsub⟩ :=
    ConcreteCategory.congr_hom hu₀ ⟨x₁ - x₂, hsub⟩
  exact sub_eq_zero.mp hz

/-- Equalizer fork of `f g : X ⟶ Y` in `ReducedGrpWithActionCat` built on `f.hom.eqLocusSubobj`. -/
@[expose] def equalizerFork {X Y : ReducedGrpWithActionCat.{u}} (f g : X ⟶ Y) : Fork f g :=
  Fork.ofι (P := of ↥(f.hom.eqLocusSubobj g.hom))
    (ofHom (f.hom.eqLocusSubobj g.hom).subtypeHom) (ext fun z ↦ z.property)

/-- The concrete equalizer fork in `ReducedGrpWithActionCat` is a limit cone. -/
def equalizerIsLimit {X Y : ReducedGrpWithActionCat.{u}} (f g : X ⟶ Y) :
    IsLimit (equalizerFork f g) :=
  Fork.IsLimit.mk _
    (fun s ↦ ⟨{
      toAddMonoidHom := s.ι.hom.toAddMonoidHom.codRestrict
        (f.hom.eqLocusSubobj g.hom).toAddSubgroup
        (fun w ↦ ConcreteCategory.congr_hom s.condition w)
      map_act' := fun a b ↦ Subtype.ext (map_groupWithAction_act s.ι.hom a b) }⟩)
    (fun _ ↦ ext fun _ ↦ rfl)
    (fun _ _ hm ↦ ext fun w ↦ Subtype.ext (ConcreteCategory.congr_hom hm w))

/-- `ReducedGrpWithActionCat` has all equalizers (and hence all kernels). -/
instance instHasEqualizers : HasEqualizers ReducedGrpWithActionCat.{u} :=
  let _ : ∀ {X Y : ReducedGrpWithActionCat.{u}} (f g : X ⟶ Y), HasLimit (parallelPair f g) :=
    fun f g ↦ ⟨⟨⟨equalizerFork f g, equalizerIsLimit f g⟩⟩⟩
  hasEqualizers_of_hasLimit_parallelPair ReducedGrpWithActionCat.{u}

/-- Construct `IsLimit (KernelFork.ofι i w)` in `ReducedGrpWithActionCat` from injectivity of `i`
and exactness `∀ a, p a = 0 → ∃ x, i x = a`. -/
noncomputable def isLimitKernelForkOfExact {K A B : ReducedGrpWithActionCat.{u}}
    (i : K ⟶ A) (p : A ⟶ B) (w : i ≫ p = 0)
    (hi : Function.Injective i) (hexact : ∀ a : A, p a = 0 → ∃ x : K, i x = a) :
    IsLimit (KernelFork.ofι i w) :=
  KernelFork.IsLimit.ofι i w
    (fun {W} u hu ↦
      let liftFun (z : W) : K := (hexact (u z) (ConcreteCategory.congr_hom hu z)).choose
      have hspec (z : W) : i (liftFun z) = u z :=
        (hexact (u z) (ConcreteCategory.congr_hom hu z)).choose_spec
      ⟨{ toFun := liftFun
         map_zero' := hi (by rw [hspec 0, map_zero, map_zero])
         map_add' := fun z₁ z₂ ↦ hi (by rw [hspec, map_add, map_add, hspec, hspec])
         map_act' := fun z₁ z₂ ↦ hi (by
           rw [hspec, map_groupWithAction_act u.hom, map_groupWithAction_act i.hom,
             hspec, hspec]) }⟩)
    (fun u hu ↦ ext fun z ↦ (hexact (u z) (ConcreteCategory.congr_hom hu z)).choose_spec)
    (fun u hu _ hm ↦ ext fun z ↦ hi <| (ConcreteCategory.congr_hom hm z).trans
      ((hexact (u z) (ConcreteCategory.congr_hom hu z)).choose_spec).symm)

/-- For any categorical kernel fork in `ReducedGrpWithActionCat`, the kernel morphism is
injective. -/
lemma injective_of_isLimit_kernelFork {K A B : ReducedGrpWithActionCat.{u}}
    {i : K ⟶ A} {p : A ⟶ B} {w : i ≫ p = 0} (hk : IsLimit (KernelFork.ofι i w)) :
    Function.Injective i :=
  have : Mono i := mono_of_isLimit_fork hk
  (mono_iff_injective i).mp inferInstance

/-- For any categorical kernel fork in `ReducedGrpWithActionCat`, every element `a : A` with
`p a = 0` lifts to `K`. -/
lemma exists_eq_of_isLimit_kernelFork {K A B : ReducedGrpWithActionCat.{u}}
    {i : K ⟶ A} {p : A ⟶ B} {w : i ≫ p = 0} (hk : IsLimit (KernelFork.ofι i w))
    {a : A} (ha : p a = 0) : ∃ x : K, i x = a := by
  let u : of ↥p.hom.kerSubobj ⟶ A := ⟨p.hom.kerSubobj.subtypeHom⟩
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hk u (ext fun z ↦ z.property)
  exact ⟨l ⟨a, ha⟩, ConcreteCategory.congr_hom hl ⟨a, ha⟩⟩

/-- Exactness characterization of categorical kernel forks in `ReducedGrpWithActionCat`. -/
theorem nonempty_isLimit_kernelFork_iff {K A B : ReducedGrpWithActionCat.{u}}
    (i : K ⟶ A) (p : A ⟶ B) (w : i ≫ p = 0) :
    Nonempty (IsLimit (KernelFork.ofι i w)) ↔
      Function.Injective i ∧ ∀ a : A, p a = 0 → ∃ x : K, i x = a :=
  ⟨fun ⟨hk⟩ ↦ ⟨injective_of_isLimit_kernelFork hk,
     fun _ ha ↦ exists_eq_of_isLimit_kernelFork hk ha⟩,
   fun ⟨hi, hex⟩ ↦ ⟨isLimitKernelForkOfExact i p w hi hex⟩⟩

/-- Concrete pullback subobject `{p : X × Y | f p.1 = g p.2}` of a cospan in
`ReducedGrpWithActionCat`. -/
@[expose] def pullbackSubobj {X Y Z : ReducedGrpWithActionCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    GroupWithActionSubobj (X × Y) :=
  (f.hom.comp (GroupWithActionHom.fst X Y)).eqLocusSubobj
    (g.hom.comp (GroupWithActionHom.snd X Y))

@[simp, grind =]
lemma mem_pullbackSubobj {X Y Z : ReducedGrpWithActionCat.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {p : X × Y} : p ∈ pullbackSubobj f g ↔ f p.1 = g p.2 := Iff.rfl

/-- Concrete pullback cone on `of ↥(pullbackSubobj f g)` in `ReducedGrpWithActionCat`. -/
@[expose] def pullbackCone {X Y Z : ReducedGrpWithActionCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    PullbackCone f g :=
  PullbackCone.mk
    (W := of ↥(pullbackSubobj f g))
    (ofHom ((GroupWithActionHom.fst X Y).comp (pullbackSubobj f g).subtypeHom))
    (ofHom ((GroupWithActionHom.snd X Y).comp (pullbackSubobj f g).subtypeHom))
    (ext fun p ↦ p.property)

/-- The concrete pullback cone in `ReducedGrpWithActionCat` is a limit cone. -/
def pullbackIsLimit {X Y Z : ReducedGrpWithActionCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsLimit (pullbackCone f g) :=
  PullbackCone.IsLimit.mk _
    (fun s ↦ ⟨{
      toFun := fun w ↦ ⟨(s.fst w, s.snd w), ConcreteCategory.congr_hom s.condition w⟩
      map_zero' := Subtype.ext (Prod.ext (map_zero s.fst.hom) (map_zero s.snd.hom))
      map_add' := fun a b ↦ Subtype.ext (Prod.ext (map_add s.fst.hom a b) (map_add s.snd.hom a b))
      map_act' := fun a b ↦ Subtype.ext (Prod.ext (map_groupWithAction_act s.fst.hom a b)
        (map_groupWithAction_act s.snd.hom a b)) }⟩)
    (fun _ ↦ ext fun _ ↦ rfl)
    (fun _ ↦ ext fun _ ↦ rfl)
    (fun _ _ hm₁ hm₂ ↦ ext fun w ↦ Subtype.ext <| Prod.ext
      (ConcreteCategory.congr_hom hm₁ w) (ConcreteCategory.congr_hom hm₂ w))

/-- `ReducedGrpWithActionCat` has all pullbacks. -/
instance instHasPullbacks : HasPullbacks ReducedGrpWithActionCat.{u} :=
  let _ : ∀ {X Y Z : ReducedGrpWithActionCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z),
      HasLimit (cospan f g) :=
    fun f g ↦ ⟨⟨⟨pullbackCone f g, pullbackIsLimit f g⟩⟩⟩
  hasPullbacks_of_hasLimit_cospan ReducedGrpWithActionCat.{u}

end ReducedGrpWithActionCat

/-! ### 6. Concrete Positive and Negative Witnesses -/

/-- Six-element additive group $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ equipped with
the sign-inversion self-action `act x y = ⟨if y.snd = 0 then x.fst else -x.fst, x.snd⟩`, serving as
a canonical finite reduced group with action with nontrivial self-action and proper nonzero
stabilizer. -/
structure SignZMod3x2 where
  /-- Component in `ZMod 3`. -/
  fst : ZMod 3
  /-- Sign-parity component in `ZMod 2`. -/
  snd : ZMod 2
  deriving DecidableEq

namespace SignZMod3x2

/-- Extensionality for elements of `SignZMod3x2`. -/
@[ext]
theorem ext {x y : SignZMod3x2} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h₁; cases h₂; rfl

/-- Equivalence `SignZMod3x2 ≃ ZMod 3 × ZMod 2`. -/
@[expose] def equivProd : SignZMod3x2 ≃ ZMod 3 × ZMod 2 where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `SignZMod3x2` (cardinality `6`). -/
instance instFintype : Fintype SignZMod3x2 := Fintype.ofEquiv (ZMod 3 × ZMod 2) equivProd.symm

/-- Coordinatewise `AddCommGroup` structure on `SignZMod3x2`. -/
instance instAddCommGroup : AddCommGroup SignZMod3x2 where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc a b c := ext (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd)
  zero_add a := ext (zero_add a.fst) (zero_add a.snd)
  add_zero a := ext (add_zero a.fst) (add_zero a.snd)
  neg_add_cancel a := ext (neg_add_cancel a.fst) (neg_add_cancel a.snd)
  add_comm a b := ext (add_comm a.fst b.fst) (add_comm a.snd b.snd)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.fst b.fst) (sub_eq_add_neg a.snd b.snd)
  nsmul_zero a := ext (zero_nsmul a.fst) (zero_nsmul a.snd)
  nsmul_succ n a := ext (succ_nsmul a.fst n) (succ_nsmul a.snd n)
  zsmul_zero' a := ext (zero_zsmul a.fst) (zero_zsmul a.snd)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)

@[simp, grind =] lemma zero_fst : (0 : SignZMod3x2).fst = 0 := rfl

@[simp, grind =] lemma zero_snd : (0 : SignZMod3x2).snd = 0 := rfl

@[simp, grind =] lemma add_fst (x y : SignZMod3x2) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] lemma add_snd (x y : SignZMod3x2) : (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] lemma neg_fst (x : SignZMod3x2) : (-x).fst = -x.fst := rfl

@[simp, grind =] lemma neg_snd (x : SignZMod3x2) : (-x).snd = -x.snd := rfl

/-- `Nontrivial` instance on `SignZMod3x2`. -/
instance instNontrivial : Nontrivial SignZMod3x2 :=
  ⟨⟨1, 0⟩, ⟨0, 0⟩, fun h ↦ by simpa using congrArg fst h⟩

private lemma zmod2_add_cases (a b : ZMod 2) :
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
  revert a b; decide

/-- Sign-inversion `GroupWithAction` structure on `SignZMod3x2`. -/
instance instGroupWithAction : GroupWithAction SignZMod3x2 where
  act x y := ⟨if y.snd = 0 then x.fst else -x.fst, x.snd⟩
  add_act g g' h := by
    ext
    · dsimp
      split_ifs
      · rfl
      · exact neg_add_rev g.fst g'.fst |>.trans (add_comm _ _)
    · rfl
  act_add g h h' := by
    ext
    · dsimp
      rcases zmod2_add_cases h.snd h'.snd with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        simp [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide]
    · rfl
  act_zero g := by ext <;> rfl

@[simp, grind =]
lemma act_fst (x y : SignZMod3x2) :
    (GroupWithAction.act x y).fst = if y.snd = 0 then x.fst else -x.fst := rfl

@[simp, grind =]
lemma act_snd (x y : SignZMod3x2) : (GroupWithAction.act x y).snd = x.snd := rfl

/-- `SignZMod3x2` is a reduced group with action. -/
instance instIsReducedGroupWithAction : IsReducedGroupWithAction SignZMod3x2 where
  act_add_comm_of_ne_zero _ x z := add_comm (GroupWithAction.act x _) z
  act_act_self _ _ _ := rfl

/-- `SignZMod3x2` is a Noetherian group with action. -/
theorem isNoetherianGroupWithAction : IsNoetherianGroupWithAction SignZMod3x2 := inferInstance

/-- The self-action on `SignZMod3x2` is genuinely nontrivial (`act ⟨1, 0⟩ ⟨0, 1⟩ ≠ ⟨1, 0⟩`). -/
theorem exists_act_ne_self : ∃ x y : SignZMod3x2, GroupWithAction.act x y ≠ x :=
  ⟨⟨1, 0⟩, ⟨0, 1⟩, by decide⟩

/-- An element of `SignZMod3x2` belongs to `GroupWithAction.stabilizer SignZMod3x2` if and only if
its `ZMod 2` component vanishes (`ZMod 3 × {0}`). -/
theorem mem_stabilizer_iff {x : SignZMod3x2} :
    x ∈ GroupWithAction.stabilizer SignZMod3x2 ↔ x.snd = 0 := by
  refine ⟨fun hx ↦ by_contra fun hsnd ↦ ?_, fun hsnd ↦ ?_⟩
  · have hfix := congrArg fst (GroupWithAction.mem_stabilizer_iff.mp hx ⟨1, 0⟩)
    rw [act_fst, ite_eq_right hsnd] at hfix
    exact absurd hfix (by decide)
  · exact GroupWithAction.mem_stabilizer_iff.mpr fun y ↦
      ext (by rw [act_fst, ite_eq_left hsnd]) rfl

/-- The stabilizer ideal of `SignZMod3x2` is neither `⊥` nor `⊤` (`ZMod 3 × {0}`). -/
theorem stabilizer_ne_bot_and_ne_top :
    GroupWithAction.stabilizer SignZMod3x2 ≠ ⊥ ∧
      GroupWithAction.stabilizer SignZMod3x2 ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : (⟨1, 0⟩ : SignZMod3x2) ∈ GroupWithAction.stabilizer SignZMod3x2 :=
      mem_stabilizer_iff.mpr rfl
    have hzero : (⟨1, 0⟩ : SignZMod3x2) = 0 :=
      GroupWithActionIdeal.mem_bot.mp (hbot ▸ hmem)
    exact absurd (congrArg fst hzero) (by decide)
  · have hmem : (⟨0, 1⟩ : SignZMod3x2) ∈ GroupWithAction.stabilizer SignZMod3x2 :=
      htop ▸ GroupWithActionIdeal.mem_top (⟨0, 1⟩ : SignZMod3x2)
    exact absurd (mem_stabilizer_iff.mp hmem) (by decide)

/-- The derived subobject of `SignZMod3x2` coincides with its stabilizer (`ZMod 3 × {0}`). -/
theorem derivedSubobj_eq_stabilizer :
    GroupWithAction.derivedSubobj SignZMod3x2 =
      (GroupWithAction.stabilizer SignZMod3x2).toSubobj := by
  apply le_antisymm
  · exact GroupWithAction.derivedSubobj_le_stabilizer SignZMod3x2
  · intro x hx
    have hsnd : x.snd = 0 := mem_stabilizer_iff.mp hx
    have he₁ : (⟨1, 0⟩ : SignZMod3x2) ∈ GroupWithAction.derivedSubobj SignZMod3x2 := by
      have hdiff :=
        GroupWithAction.neg_add_act_mem_derivedSubobj (⟨1, 0⟩ : SignZMod3x2) ⟨0, 1⟩
      have hcalc : (-⟨1, 0⟩ + GroupWithAction.act (⟨1, 0⟩ : SignZMod3x2) ⟨0, 1⟩) = ⟨1, 0⟩ := by
        decide
      rwa [hcalc] at hdiff
    have hcases : ∀ a : ZMod 3,
        (⟨a, 0⟩ : SignZMod3x2) = 0 ∨ (⟨a, 0⟩ : SignZMod3x2) = ⟨1, 0⟩ ∨
          (⟨a, 0⟩ : SignZMod3x2) = -⟨1, 0⟩ := by decide
    rcases x with ⟨a, b⟩
    change b = 0 at hsnd
    subst hsnd
    rcases hcases a with h0 | h1 | h2
    · rw [h0]; exact zero_mem _
    · rw [h1]; exact he₁
    · rw [h2]; exact neg_mem he₁

/-- The derived subobject of `SignZMod3x2` is proper and nontrivial (`⊥ < derivedSubobj < ⊤`). -/
theorem derivedSubobj_ne_bot_and_ne_top :
    GroupWithAction.derivedSubobj SignZMod3x2 ≠ ⊥ ∧
      GroupWithAction.derivedSubobj SignZMod3x2 ≠ ⊤ := by
  rw [derivedSubobj_eq_stabilizer]
  exact ⟨fun hbot ↦ stabilizer_ne_bot_and_ne_top.1
      (GroupWithActionIdeal.ext fun x ↦ SetLike.ext_iff.mp hbot x),
    fun htop ↦ stabilizer_ne_bot_and_ne_top.2
      (GroupWithActionIdeal.ext fun x ↦ SetLike.ext_iff.mp htop x)⟩

/-- `SignZMod3x2` is not perfect as a group with action. -/
theorem not_isPerfect : ¬ GroupWithAction.IsPerfect SignZMod3x2 :=
  GroupWithAction.not_isPerfect_of_isReduced_nontrivial SignZMod3x2

end SignZMod3x2

/-- Twelve-element abelian group $\mathbb{Z}/3\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^2$
equipped with the mutual sign-inversion and order-$3$ cyclic self-action, serving as a canonical
nontrivial finite witness of a perfect group with action (`GroupWithAction.IsPerfect`) that fails
to be reduced. -/
structure CycleSignZMod3x2x2 where
  /-- Component in `ZMod 3`. -/
  fst : ZMod 3
  /-- First `ZMod 2` component. -/
  snd : ZMod 2
  /-- Second `ZMod 2` component. -/
  thd : ZMod 2
  deriving DecidableEq

namespace CycleSignZMod3x2x2

/-- Extensionality for elements of `CycleSignZMod3x2x2`. -/
@[ext]
theorem ext {x y : CycleSignZMod3x2x2} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd)
    (h₃ : x.thd = y.thd) : x = y := by
  cases x; cases y; cases h₁; cases h₂; cases h₃; rfl

/-- Equivalence `CycleSignZMod3x2x2 ≃ ZMod 3 × ZMod 2 × ZMod 2`. -/
@[expose] def equivProd : CycleSignZMod3x2x2 ≃ ZMod 3 × ZMod 2 × ZMod 2 where
  toFun x := (x.fst, x.snd, x.thd)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `CycleSignZMod3x2x2` (cardinality `12`). -/
instance instFintype : Fintype CycleSignZMod3x2x2 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 2 × ZMod 2) equivProd.symm

/-- Coordinatewise `AddCommGroup` structure on `CycleSignZMod3x2x2`. -/
instance instAddCommGroup : AddCommGroup CycleSignZMod3x2x2 where
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd, x.thd + y.thd⟩
  neg x := ⟨-x.fst, -x.snd, -x.thd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd, x.thd - y.thd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd, n • x.thd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd, n • x.thd⟩
  add_assoc a b c :=
    ext (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd) (add_assoc a.thd b.thd c.thd)
  zero_add a := ext (zero_add a.fst) (zero_add a.snd) (zero_add a.thd)
  add_zero a := ext (add_zero a.fst) (add_zero a.snd) (add_zero a.thd)
  neg_add_cancel a := ext (neg_add_cancel a.fst) (neg_add_cancel a.snd) (neg_add_cancel a.thd)
  add_comm a b := ext (add_comm a.fst b.fst) (add_comm a.snd b.snd) (add_comm a.thd b.thd)
  sub_eq_add_neg a b :=
    ext (sub_eq_add_neg a.fst b.fst) (sub_eq_add_neg a.snd b.snd) (sub_eq_add_neg a.thd b.thd)
  nsmul_zero a := ext (zero_nsmul a.fst) (zero_nsmul a.snd) (zero_nsmul a.thd)
  nsmul_succ n a := ext (succ_nsmul a.fst n) (succ_nsmul a.snd n) (succ_nsmul a.thd n)
  zsmul_zero' a := ext (zero_zsmul a.fst) (zero_zsmul a.snd) (zero_zsmul a.thd)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.fst)
    (SubNegMonoid.zsmul_succ' n a.snd) (SubNegMonoid.zsmul_succ' n a.thd)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.fst)
    (SubNegMonoid.zsmul_neg' n a.snd) (SubNegMonoid.zsmul_neg' n a.thd)

@[simp, grind =] lemma zero_fst : (0 : CycleSignZMod3x2x2).fst = 0 := rfl

@[simp, grind =] lemma zero_snd : (0 : CycleSignZMod3x2x2).snd = 0 := rfl

@[simp, grind =] lemma zero_thd : (0 : CycleSignZMod3x2x2).thd = 0 := rfl

@[simp, grind =] lemma add_fst (x y : CycleSignZMod3x2x2) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] lemma add_snd (x y : CycleSignZMod3x2x2) : (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] lemma add_thd (x y : CycleSignZMod3x2x2) : (x + y).thd = x.thd + y.thd := rfl

@[simp, grind =] lemma neg_fst (x : CycleSignZMod3x2x2) : (-x).fst = -x.fst := rfl

@[simp, grind =] lemma neg_snd (x : CycleSignZMod3x2x2) : (-x).snd = -x.snd := rfl

@[simp, grind =] lemma neg_thd (x : CycleSignZMod3x2x2) : (-x).thd = -x.thd := rfl

/-- `Nontrivial` instance on `CycleSignZMod3x2x2`. -/
instance instNontrivial : Nontrivial CycleSignZMod3x2x2 :=
  ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩, fun h ↦ by simpa using congrArg fst h⟩

/-- Mutual sign-inversion and order-$3$ cycle `GroupWithAction` structure on
`CycleSignZMod3x2x2`. -/
instance instGroupWithAction : GroupWithAction CycleSignZMod3x2x2 where
  act x y :=
    ⟨if y.snd = 0 then x.fst else -x.fst,
     if y.fst = 0 then x.snd else if y.fst = 1 then x.thd else x.snd + x.thd,
     if y.fst = 0 then x.thd else if y.fst = 1 then x.snd + x.thd else x.snd⟩
  add_act g g' h := by
    rcases g with ⟨a₁, b₁, c₁⟩
    rcases g' with ⟨a₂, b₂, c₂⟩
    rcases h with ⟨a₃, b₃, c₃⟩
    ext <;> simp only [add_fst, add_snd, add_thd]
    · revert a₁ a₂ b₃; decide
    · revert b₁ c₁ b₂ c₂ a₃; decide
    · revert b₁ c₁ b₂ c₂ a₃; decide
  act_add g h h' := by
    rcases g with ⟨a, b, c⟩
    rcases h with ⟨a₁, b₁, c₁⟩
    rcases h' with ⟨a₂, b₂, c₂⟩
    ext <;> simp only [add_fst, add_snd]
    · revert a b₁ b₂; decide
    · revert b c a₁ a₂; decide
    · revert b c a₁ a₂; decide
  act_zero g := by
    rcases g with ⟨a, b, c⟩
    ext <;> simp only [zero_fst, zero_snd] <;> simp

/-- `CycleSignZMod3x2x2` is a genuinely nontrivial perfect group with action. -/
instance instIsPerfect : GroupWithAction.IsPerfect CycleSignZMod3x2x2 := by
  refine ⟨(GroupWithActionSubobj.eq_top_iff' _).mpr fun x ↦ ?_⟩
  have he₁ : (⟨1, 0, 0⟩ : CycleSignZMod3x2x2) ∈
      GroupWithAction.derivedSubobj CycleSignZMod3x2x2 := by
    have hdiff :=
      GroupWithAction.neg_add_act_mem_derivedSubobj (⟨1, 0, 0⟩ : CycleSignZMod3x2x2) ⟨0, 1, 0⟩
    have hcalc : (-⟨1, 0, 0⟩ + GroupWithAction.act (⟨1, 0, 0⟩ : CycleSignZMod3x2x2) ⟨0, 1, 0⟩) =
        ⟨1, 0, 0⟩ := by decide
    rwa [hcalc] at hdiff
  have he₂₃ : (⟨0, 1, 1⟩ : CycleSignZMod3x2x2) ∈
      GroupWithAction.derivedSubobj CycleSignZMod3x2x2 := by
    have hdiff :=
      GroupWithAction.neg_add_act_mem_derivedSubobj (⟨0, 1, 0⟩ : CycleSignZMod3x2x2) ⟨1, 0, 0⟩
    have hcalc : (-⟨0, 1, 0⟩ + GroupWithAction.act (⟨0, 1, 0⟩ : CycleSignZMod3x2x2) ⟨1, 0, 0⟩) =
        ⟨0, 1, 1⟩ := by decide
    rwa [hcalc] at hdiff
  have he₂ : (⟨0, 1, 0⟩ : CycleSignZMod3x2x2) ∈
      GroupWithAction.derivedSubobj CycleSignZMod3x2x2 := by
    have hdiff :=
      GroupWithAction.neg_add_act_mem_derivedSubobj (⟨0, 0, 1⟩ : CycleSignZMod3x2x2) ⟨1, 0, 0⟩
    have hcalc : (-⟨0, 0, 1⟩ + GroupWithAction.act (⟨0, 0, 1⟩ : CycleSignZMod3x2x2) ⟨1, 0, 0⟩) =
        ⟨0, 1, 0⟩ := by decide
    rwa [hcalc] at hdiff
  have he₃ : (⟨0, 0, 1⟩ : CycleSignZMod3x2x2) ∈
      GroupWithAction.derivedSubobj CycleSignZMod3x2x2 := by
    have hsum : (⟨0, 1, 0⟩ : CycleSignZMod3x2x2) + ⟨0, 1, 1⟩ = ⟨0, 0, 1⟩ := by decide
    rw [← hsum]
    exact add_mem he₂ he₂₃
  have hx : x = x.fst.val • ⟨1, 0, 0⟩ + x.snd.val • ⟨0, 1, 0⟩ + x.thd.val • ⟨0, 0, 1⟩ := by
    revert x
    decide
  rw [hx]
  exact add_mem (add_mem (nsmul_mem he₁ _) (nsmul_mem he₂ _)) (nsmul_mem he₃ _)

/-- `CycleSignZMod3x2x2` fails `IsReducedGroupWithAction`. -/
theorem not_isReducedGroupWithAction : ¬ IsReducedGroupWithAction CycleSignZMod3x2x2 := by
  intro hRed
  have hact := @IsReducedGroupWithAction.act_act_self _ _ _ hRed ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
  exact absurd hact (by decide)

end CycleSignZMod3x2x2

section NegativeWitnesses

/-- Any non-abelian additive group equipped with the right conjugation self-action fails to satisfy
`IsReducedGroupWithAction`. -/
theorem not_isReducedGroupWithAction_withConjSelfAct_of_exists_add_ne {G : Type*} [AddGroup G]
    (h : ∃ x y : G, x + y ≠ y + x) : ¬ IsReducedGroupWithAction (WithConjSelfAct G) := by
  intro hRed
  obtain ⟨x, y, hxy⟩ := h
  have hcomm := @IsReducedGroupWithAction.add_comm _ _ _ hRed
    (WithConjSelfAct.ofConj x) (WithConjSelfAct.ofConj y)
  rw [← WithConjSelfAct.ofConj_add, ← WithConjSelfAct.ofConj_add] at hcomm
  exact hxy (WithConjSelfAct.ofConj.injective hcomm)

/-- Any non-abelian additive group equipped with the trivial self-action satisfies `act_act_self`
identically, yet fails `IsReducedGroupWithAction` because its addition is non-commutative. -/
theorem not_isReducedGroupWithAction_withTrivialSelfAct_of_exists_add_ne {G : Type*} [AddGroup G]
    (h : ∃ x y : G, x + y ≠ y + x) : ¬ IsReducedGroupWithAction (WithTrivialSelfAct G) := by
  intro hRed
  obtain ⟨x, y, hxy⟩ := h
  have hcomm := @IsReducedGroupWithAction.add_comm _ _ _ hRed
    (WithTrivialSelfAct.ofTrivial x) (WithTrivialSelfAct.ofTrivial y)
  rw [← WithTrivialSelfAct.ofTrivial_add, ← WithTrivialSelfAct.ofTrivial_add] at hcomm
  exact hxy (WithTrivialSelfAct.ofTrivial.injective hcomm)

private lemma perm_fin3_add_not_comm :
    ∃ a b : Additive (Equiv.Perm (Fin 3)), a + b ≠ b + a := by
  refine ⟨Additive.ofMul (Equiv.swap 0 1), Additive.ofMul (Equiv.swap 1 2), fun h ↦ ?_⟩
  have hmul : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 :=
    congrArg Additive.toMul h
  have h0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 =
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 :=
    congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hmul
  exact absurd h0 (by decide)

/-- Negative witness: `S₃` equipped with conjugation self-action is a `GroupWithAction` that fails
to satisfy `IsReducedGroupWithAction`. -/
theorem not_isReducedGroupWithAction_withConjSelfAct_perm_fin3 :
    ¬ IsReducedGroupWithAction (WithConjSelfAct (Additive (Equiv.Perm (Fin 3)))) :=
  not_isReducedGroupWithAction_withConjSelfAct_of_exists_add_ne perm_fin3_add_not_comm

/-- Negative witness: `S₃` equipped with the trivial self-action satisfies `act_act_self`
identically, yet still fails `IsReducedGroupWithAction` because its addition is non-abelian. -/
theorem not_isReducedGroupWithAction_withTrivialSelfAct_perm_fin3 :
    ¬ IsReducedGroupWithAction (WithTrivialSelfAct (Additive (Equiv.Perm (Fin 3)))) :=
  not_isReducedGroupWithAction_withTrivialSelfAct_of_exists_add_ne perm_fin3_add_not_comm

end NegativeWitnesses

end PaperLib
