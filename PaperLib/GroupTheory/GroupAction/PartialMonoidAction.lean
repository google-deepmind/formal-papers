/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Category.PartialFun
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Functorial Partial Monoid Actions, Invariant Subsets, Simplicity, and Indecomposability

This module develops functorial partial monoid actions of a monoid $M$ on a type $X$ — families of
partial functions $\alpha_m : X \rightharpoonup X$ (`X →. X`) satisfying $\alpha_1 = \mathrm{id}_X$
and $\alpha_{m n} = \alpha_m \circ \alpha_n$ inside
$\mathrm{PT}(X) = \mathrm{End}_{\mathbf{Par}}(X)$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PFun.instPartialOrder`, `PFun.instOrderBot`: scoped pointwise graph-inclusion partial order
  and everywhere-undefined bottom `⊥` on `α →. β`.
- `PartialMonoidAction`, `PartialMonoidAction.trivial`: functorial partial monoid actions of $M$
  on $X$ and the trivial action.
- `PartialMonoidAction.toEndHom`, `PartialMonoidAction.ofEndHom`,
  `PartialMonoidAction.endHomEquiv`, `PartialMonoidAction.toActionObj`,
  `PartialMonoidAction.toSingleObjFunctor`, `PartialMonoidAction.sigmaEquivAction`: categorical
  bridges to `M →* End (PartialFun.of X)`, `Action PartialFun M`, and `SingleObj M ⥤ PartialFun`.
- `PartialMonoidAction.IsTotal`, `PartialMonoidAction.ofMulAction`,
  `PartialMonoidAction.IsTotal.toMulAction`, `PartialMonoidAction.isTotalEquivMulAction`: totality
  and canonical bijection with global `MulAction M X`.
- `PartialMonoidAction.Hom`, `PartialMonoidAction.Equiv`,
  `PartialMonoidAction.Hom.toActionHom`, `PartialMonoidAction.Equiv.toActionIso`,
  `PartialMonoidAction.Equiv.toActionIsoEquiv`: equivariant total morphisms, equivalences, and
  categorical isomorphism bridges.
- `PartialMonoidAction.IsInvariant`, `PartialMonoidAction.restrict`,
  `PartialMonoidAction.subtypeHom`, `PartialMonoidAction.orbit`, `PartialMonoidAction.sum`,
  `PartialMonoidAction.IsSimple`, `PartialMonoidAction.IsIndecomposable`: invariant subsets,
  restricted subactions, orbits, disjoint-union coproducts, simplicity, and indecomposability.
- `PartialMonoidAction.boolResetAction`, `PartialMonoidAction.boolSwapBotAction`: concrete
  two-point witnesses on `Bool` over `ZMod 2` and `ZMod 3`.

## Main results

- `PFun.dom_of_comp_eq_id`, `PFun.lift_get_of_comp_eq_id`: left-invertible partial functions are
  total and equal `PFun.lift` of their `Part.get` evaluation.
- `PartialMonoidAction.ext_mem`: graph-membership extensionality for partial monoid actions.
- `PartialMonoidAction.dom_act_of_mul_eq_one`, `PartialMonoidAction.mem_act_of_mul_eq_one`,
  `PartialMonoidAction.dom_act_of_isUnit`, `PartialMonoidAction.isTotal_of_group`: totality at
  left-invertible elements, units, and group actions.
- `PartialMonoidAction.Hom.toActionHom_injective`, `PartialMonoidAction.exists_hom_subtypeVal_iff`,
  `PartialMonoidAction.IsTotal.of_hom`, `PartialMonoidAction.isEmpty_hom_of_not_isTotal`:
  faithfulness of `Hom.toActionHom`, universal property of subactions, and totality pullback.
- `PartialMonoidAction.isSimple_iff_forall_orbit_eq_univ`,
  `PartialMonoidAction.isSimple_ofMulAction_iff`,
  `PartialMonoidAction.natCard_le_natCard_of_isSimple`,
  `PartialMonoidAction.card_le_card_of_isSimple`: orbit characterization of simplicity, equivalence
  with pretransitivity for total actions, and cardinality bounds.
- `PartialMonoidAction.isIndecomposable_iff_not_exists_compl`,
  `PartialMonoidAction.isIndecomposable_iff_not_exists_equiv_sum`,
  `PartialMonoidAction.IsSimple.isIndecomposable`,
  `PartialMonoidAction.isSimple_iff_isIndecomposable_of_compl_invariant`,
  `PartialMonoidAction.isSimple_iff_isIndecomposable_of_forall_isUnit_or_bot`,
  `PartialMonoidAction.isSimple_iff_isIndecomposable_of_group`: complement and coproduct
  characterizations of indecomposability, simplicity implies indecomposability, and sharp converse
  criteria.
- `PartialMonoidAction.isIndecomposable_boolResetAction`,
  `PartialMonoidAction.not_isSimple_boolResetAction`,
  `PartialMonoidAction.isSimple_boolSwapBotAction`,
  `PartialMonoidAction.not_isTotal_boolSwapBotAction`,
  `PartialMonoidAction.isEmpty_hom_boolSwapBotAction_trivial`: separation witnesses on `Bool`.

## References

- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  `doi:10.1093/oso/9780198511946.001.0001`.
- J. Kellendonk and M. V. Lawson, *Partial actions of groups*, Internat. J. Algebra Comput.
  **14** (2004), no. 1, 87–114, `doi:10.1142/s0218196704001657`.
- R. Exel, *Partial Dynamical Systems, Fell Bundles and Applications*, Mathematical Surveys and
  Monographs **224**, Amer. Math. Soc., 2017, `doi:10.1090/surv/224`.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer-Verlag, New York,
  1998, `doi:10.1007/978-1-4757-4721-8`, ISBN `978-0-387-98403-2`, Zbl `0906.18001`.
* Ramón H. Ruiz-Medina, *A note on simple actions of small monoids*, arXiv:2607.22946 (2026)
  (source licensed under CC0 1.0).

## Tags

partial monoid action, partial transformation, invariant subset, orbit, simplicity,
indecomposability
-/

public section

open CategoryTheory

universe u

namespace PFun

section OrderBot

variable {α β γ : Type*}

/-- Pointwise graph-inclusion partial order on partial functions `α →. β`. -/
@[expose, instance_reducible] def instPartialOrder : PartialOrder (α →. β) where
  le f g := ∀ a, f a ≤ g a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ a := (h₁ a).trans (h₂ a)
  le_antisymm _ _ h₁ h₂ := funext fun a ↦ le_antisymm (h₁ a) (h₂ a)

attribute [scoped instance] instPartialOrder

/-- Everywhere undefined partial function `⊥ : α →. β` sending every input to `Part.none`. -/
@[expose, instance_reducible] def instOrderBot : OrderBot (α →. β) where
  bot _ := Part.none
  bot_le _ _ _ hb := hb.1.elim

attribute [scoped instance] instOrderBot

/-- No element belongs to the value of `⊥ : α →. β` at any input. -/
@[local simp, local grind .] theorem notMem_bot (a : α) (b : β) : b ∉ (⊥ : α →. β) a :=
  Part.notMem_none b

/-- The domain of the everywhere undefined partial function `⊥` is empty. -/
@[local simp, local grind =] theorem dom_bot : (⊥ : α →. β).Dom = ∅ := by
  ext a; simp

/-- Precomposing with `⊥` yields `⊥`. -/
@[local simp, local grind =] theorem comp_bot (f : β →. γ) : f.comp (⊥ : α →. β) = ⊥ :=
  funext fun _ ↦ Part.bind_none f

/-- Postcomposing with `⊥` yields `⊥`. -/
@[local simp, local grind =] theorem bot_comp (f : α →. β) : (⊥ : β →. γ).comp f = ⊥ :=
  funext fun _ ↦ Part.eq_none_iff.mpr fun c hc ↦
    let ⟨_, _, hcb⟩ := Part.mem_bind_iff.mp hc; Part.notMem_none c hcb

/-- Every left-invertible partial function `p : α →. β` (`q.comp p = PFun.id α`) is total. -/
theorem dom_of_comp_eq_id {p : α →. β} {q : β →. α} (hpq : q.comp p = PFun.id α) (a : α) :
    (p a).Dom := by
  have ha : ((p a).bind q).Dom := by
    change (q.comp p a).Dom; rw [hpq, PFun.id_apply]; exact Part.some_dom a
  exact ha.of_bind

/-- Any left-invertible partial function `p` equals `PFun.lift` of its `Part.get` evaluation. -/
theorem lift_get_of_comp_eq_id {p : α →. β} {q : β →. α} (hpq : q.comp p = PFun.id α) :
    PFun.lift (fun a ↦ (p a).get (dom_of_comp_eq_id hpq a)) = p :=
  funext fun a ↦ Part.some_get (dom_of_comp_eq_id hpq a)

end OrderBot

end PFun

open scoped PFun

/-! ### Partial Monoid Actions -/

/-- A *partial monoid action* of a monoid $M$ on a type $X$ is a family of partial transformations
`act m : X →. X` sending `1` to `PFun.id X` and `m * n` to `(act m).comp (act n)`. -/
@[ext]
structure PartialMonoidAction (M X : Type*) [Monoid M] where
  /-- The partial function $\alpha_m : X \rightharpoonup X$ associated with $m \in M$. -/
  act : M → (X →. X)
  /-- The identity element $1 \in M$ acts as `PFun.id X`. -/
  act_one : act 1 = PFun.id X
  /-- Multiplication in $M$ maps to Kleisli composition `(act m).comp (act n)`. -/
  act_mul : ∀ m n : M, act (m * n) = (act m).comp (act n)

namespace PartialMonoidAction

section Basic

variable {M X : Type*} [Monoid M]

/-- Extensionality of partial monoid actions by pointwise graph membership. -/
theorem ext_mem {α β : PartialMonoidAction M X}
    (h : ∀ m x y, y ∈ α.act m x ↔ y ∈ β.act m x) : α = β := by
  ext m x y; exact h m x y

variable (α : PartialMonoidAction M X)

/-- Evaluating the partial action of `1` at `x` yields `Part.some x`. -/
@[simp, grind =] theorem act_one_apply (x : X) : α.act 1 x = Part.some x :=
  congrFun α.act_one x

/-- Graph membership for the action of `1` characterizes equality `y = x`. -/
@[grind =] theorem mem_act_one_iff {x y : X} : y ∈ α.act 1 x ↔ y = x := by
  rw [α.act_one_apply, Part.mem_some_iff]

/-- The partial action of $1 \in M$ is defined at every $x \in X$. -/
@[grind .] theorem dom_act_one (x : X) : (α.act 1 x).Dom := by
  rw [α.act_one_apply]; exact Part.some_dom x

/-- Pointwise Kleisli evaluation of $\alpha_{m n}(x)$ as `(α.act n x).bind (α.act m)`. -/
theorem act_mul_apply (m n : M) (x : X) : α.act (m * n) x = (α.act n x).bind (α.act m) :=
  congrFun (α.act_mul m n) x

/-- Graph membership for `α.act (m * n) x` via an intermediate value `y ∈ α.act n x`. -/
@[grind =] theorem mem_act_mul_iff {m n : M} {x z : X} :
    z ∈ α.act (m * n) x ↔ ∃ y ∈ α.act n x, z ∈ α.act m y := by
  rw [α.act_mul_apply]; exact Part.mem_bind_iff

/-- Domain characterization for `α.act (m * n) x`. -/
theorem dom_act_mul_iff {m n : M} {x : X} :
    (α.act (m * n) x).Dom ↔ ∃ y ∈ α.act n x, (α.act m y).Dom := by
  simp only [Part.dom_iff_mem, α.mem_act_mul_iff]
  exact ⟨fun ⟨z, y, hy, hz⟩ ↦ ⟨y, hy, z, hz⟩, fun ⟨y, hy, z, hz⟩ ↦ ⟨z, y, hy, hz⟩⟩

/-- If $\alpha_{m n}(x)$ is defined, then $\alpha_n(x)$ is defined. -/
theorem dom_act_right_of_dom_act_mul {m n : M} {x : X} (h : (α.act (m * n) x).Dom) :
    (α.act n x).Dom := (α.act_mul_apply m n x ▸ h).of_bind

variable (M X) in
/-- The *trivial* partial monoid action of $M$ on $X$, sending every $m \in M$ to `PFun.id X`. -/
@[expose] def trivial : PartialMonoidAction M X :=
  ⟨fun _ ↦ PFun.id X, rfl, fun _ _ ↦ (PFun.id_comp _).symm⟩

/-- Pointwise evaluation of the trivial partial monoid action. -/
@[simp, grind =] theorem act_trivial_apply (m : M) (x : X) :
    (trivial M X).act m x = Part.some x := rfl

end Basic

/-! ### Categorical & $\mathrm{PT}(X)$ Bridges, Totality, and Invertible Elements -/

section BridgesAndTotality

variable {M : Type*} [Monoid M]

/-- View $\alpha$ on $X$ as a monoid homomorphism $M \to \mathrm{End}_{\mathbf{Par}}(X)$. -/
@[expose] def toEndHom {X : Type*} (α : PartialMonoidAction M X) : M →* End (PartialFun.of X) :=
  ⟨⟨fun m ↦ .of (α.act m), End.ext α.act_one⟩, fun m n ↦ End.ext (α.act_mul m n)⟩

/-- Pointwise evaluation of `α.toEndHom`. -/
@[simp, grind =] theorem toEndHom_apply {X : Type*} (α : PartialMonoidAction M X) (m : M) :
    α.toEndHom m = .of (α.act m) := rfl

/-- Construct a partial monoid action from $\rho : M \to \mathrm{End}_{\mathbf{Par}}(X)$. -/
@[expose] def ofEndHom {X : Type*} (ρ : M →* End (PartialFun.of X)) : PartialMonoidAction M X :=
  ⟨fun m ↦ (ρ m).asHom, congrArg End.asHom ρ.map_one, fun m n ↦ congrArg End.asHom (ρ.map_mul m n)⟩

/-- Pointwise evaluation of `ofEndHom ρ`. -/
@[simp, grind =] theorem act_ofEndHom {X : Type*} (ρ : M →* End (PartialFun.of X)) (m : M) :
    (ofEndHom ρ).act m = (ρ m).asHom := rfl

/-- Round-trip `(ofEndHom ρ).toEndHom = ρ`. -/
@[simp] theorem toEndHom_ofEndHom {X : Type*} (ρ : M →* End (PartialFun.of X)) :
    (ofEndHom ρ).toEndHom = ρ := by ext m : 1; rfl

/-- Round-trip `ofEndHom α.toEndHom = α`. -/
@[simp] theorem ofEndHom_toEndHom {X : Type*} (α : PartialMonoidAction M X) :
    ofEndHom α.toEndHom = α := rfl

/-- Bijection between partial monoid actions of $M$ on $X$ and
$M \to \mathrm{End}_{\mathbf{Par}}(X)$. -/
@[expose] def endHomEquiv {X : Type*} : PartialMonoidAction M X ≃ (M →* End (PartialFun.of X)) :=
  ⟨toEndHom, ofEndHom, fun _ ↦ rfl, toEndHom_ofEndHom⟩

/-- Forward evaluation of `endHomEquiv`. -/
@[simp, grind =] theorem endHomEquiv_apply {X : Type*} (α : PartialMonoidAction M X) :
    endHomEquiv α = α.toEndHom := rfl

/-- Inverse evaluation of `endHomEquiv`. -/
@[simp, grind =] theorem endHomEquiv_symm_apply {X : Type*} (ρ : M →* End (PartialFun.of X)) :
    endHomEquiv.symm ρ = ofEndHom ρ := rfl

/-- Bundle a partial monoid action $\alpha$ on $X$ as an $M$-object in `PartialFun`. -/
@[expose] def toActionObj {X : Type u} (α : PartialMonoidAction M X) : Action PartialFun.{u} M :=
  ⟨PartialFun.of X, α.toEndHom⟩

/-- The underlying `PartialFun` object of `α.toActionObj` is `PartialFun.of X`. -/
@[simp] theorem toActionObj_V {X : Type u} (α : PartialMonoidAction M X) :
    α.toActionObj.V = PartialFun.of X := rfl

/-- The action homomorphism of `α.toActionObj` is `α.toEndHom`. -/
@[simp] theorem toActionObj_ρ {X : Type u} (α : PartialMonoidAction M X) :
    α.toActionObj.ρ = α.toEndHom := rfl

/-- View $\alpha$ on $X$ as a functor `SingleObj M ⥤ PartialFun`. -/
@[expose] def toSingleObjFunctor {X : Type u} (α : PartialMonoidAction M X) :
    SingleObj M ⥤ PartialFun.{u} :=
  (Action.functorCategoryEquivalence PartialFun.{u} M).functor.obj α.toActionObj

/-- Object action of `α.toSingleObjFunctor`. -/
@[simp] theorem toSingleObjFunctor_obj {X : Type u} (α : PartialMonoidAction M X)
    (pt : SingleObj M) : α.toSingleObjFunctor.obj pt = PartialFun.of X := rfl

/-- Morphism action of `α.toSingleObjFunctor`. -/
@[simp] theorem toSingleObjFunctor_map {X : Type u} (α : PartialMonoidAction M X)
    {p q : SingleObj M} (m : p ⟶ q) : α.toSingleObjFunctor.map m = α.act m := rfl

/-- Equivalence between bundled pairs `(X, α)` in universe `u` and `Action PartialFun.{u} M`. -/
@[expose] def sigmaEquivAction :
    (Σ X : Type u, PartialMonoidAction M X) ≃ Action PartialFun.{u} M :=
  ⟨fun p ↦ p.2.toActionObj, fun A ↦ ⟨A.V, ofEndHom A.ρ⟩, fun ⟨_, _⟩ ↦ rfl,
   fun ⟨_, ρ⟩ ↦ congrArg (Action.mk _) (toEndHom_ofEndHom ρ)⟩

/-- Forward evaluation of `sigmaEquivAction`. -/
@[simp] theorem sigmaEquivAction_apply (p : Σ X : Type u, PartialMonoidAction M X) :
    sigmaEquivAction p = p.2.toActionObj := rfl

/-- Inverse evaluation of `sigmaEquivAction`. -/
@[simp] theorem sigmaEquivAction_symm_apply (A : Action PartialFun.{u} M) :
    sigmaEquivAction.symm A = ⟨A.V, ofEndHom A.ρ⟩ := rfl

/-- A partial monoid action $\alpha$ is *total* if $\alpha_m(x)$ is defined for all $m$ and $x$. -/
@[expose] def IsTotal {X : Type*} (α : PartialMonoidAction M X) : Prop :=
  ∀ (m : M) (x : X), (α.act m x).Dom

/-- Definitional unfolding of `α.IsTotal`. -/
lemma isTotal_def {X : Type*} (α : PartialMonoidAction M X) :
    α.IsTotal = ∀ (m : M) (x : X), (α.act m x).Dom := rfl

/-- Pointwise domain characterization of `α.IsTotal`. -/
@[grind =] theorem isTotal_iff {X : Type*} {α : PartialMonoidAction M X} :
    α.IsTotal ↔ ∀ (m : M) (x : X), (α.act m x).Dom := Iff.rfl

end BridgesAndTotality

/-- The trivial partial monoid action is total. -/
theorem isTotal_trivial (M X : Type*) [Monoid M] : (trivial M X).IsTotal :=
  fun _ x ↦ Part.some_dom x

/-- View any global `MulAction M X` as a total partial monoid action via `PFun.lift (m • ·)`. -/
@[expose] def ofMulAction (M X : Type*) [Monoid M] [MulAction M X] : PartialMonoidAction M X where
  act m := PFun.lift (m • ·)
  act_one := (congrArg PFun.lift (funext (one_smul M))).trans (PFun.coe_id X)
  act_mul m n := (congrArg PFun.lift (funext (mul_smul m n))).trans (PFun.coe_comp _ _)

/-- Pointwise evaluation of `ofMulAction M X`. -/
@[simp, grind =] theorem act_ofMulAction_apply {M X : Type*} [Monoid M] [MulAction M X]
    (m : M) (x : X) : (ofMulAction M X).act m x = Part.some (m • x) := rfl

/-- Every partial monoid action induced by a global `MulAction M X` is total. -/
theorem isTotal_ofMulAction (M X : Type*) [Monoid M] [MulAction M X] :
    (ofMulAction M X).IsTotal := fun m x ↦ Part.some_dom (m • x)

section TotalityAndUnits

variable {M X : Type*} [Monoid M]

/-- Reconstruct a global `MulAction M X` from `hα : α.IsTotal`. -/
@[expose, instance_reducible]
def IsTotal.toMulAction {α : PartialMonoidAction M X} (hα : α.IsTotal) : MulAction M X where
  smul m x := (α.act m x).get (hα m x)
  one_smul x := (Part.get_eq_iff_mem (hα 1 x)).mpr (α.mem_act_one_iff.mpr rfl)
  mul_smul m n x := (Part.get_eq_iff_mem (hα (m * n) x)).mpr <|
    α.mem_act_mul_iff.mpr ⟨(α.act n x).get (hα n x), Part.get_mem _, Part.get_mem _⟩

/-- Canonical equivalence between total partial monoid actions of $M$ on $X$ and `MulAction M X`. -/
@[expose] def isTotalEquivMulAction :
    {α : PartialMonoidAction M X // α.IsTotal} ≃ MulAction M X where
  toFun α := α.property.toMulAction
  invFun inst := @Subtype.mk _ _ (@ofMulAction M X _ inst) (@isTotal_ofMulAction M X _ inst)
  left_inv := fun ⟨α, hα⟩ ↦ Subtype.ext <| ext_mem fun m x y ↦ by
    change y ∈ Part.some ((α.act m x).get (hα m x)) ↔ y ∈ α.act m x; rw [Part.some_get]
  right_inv inst := by let _ := inst; apply MulAction.ext; ext m x; rfl

/-- Forward evaluation of `isTotalEquivMulAction`. -/
@[simp, grind =] theorem isTotalEquivMulAction_apply
    (α : {α : PartialMonoidAction M X // α.IsTotal}) :
    isTotalEquivMulAction α = α.property.toMulAction := rfl

/-- Underlying partial action of `isTotalEquivMulAction.symm inst`. -/
@[simp, grind =] theorem coe_isTotalEquivMulAction_symm_apply (inst : MulAction M X) :
    ((isTotalEquivMulAction.symm inst : {α : PartialMonoidAction M X // α.IsTotal}) :
      PartialMonoidAction M X) = @ofMulAction M X _ inst := rfl

/-- If $h g = 1$ in $M$, then $\alpha_g(x)$ is defined at every $x \in X$. -/
theorem dom_act_of_mul_eq_one (α : PartialMonoidAction M X) {h g : M}
    (h1 : h * g = 1) (x : X) : (α.act g x).Dom :=
  α.dom_act_right_of_dom_act_mul (h1.symm ▸ α.dom_act_one x)

/-- If $h g = 1$ in $M$ and $y \in \alpha_g(x)$, then $x \in \alpha_h(y)$. -/
theorem mem_act_of_mul_eq_one (α : PartialMonoidAction M X) {h g : M}
    (h1 : h * g = 1) {x y : X} (hy : y ∈ α.act g x) : x ∈ α.act h y := by
  obtain ⟨y', hy', hxy'⟩ := α.mem_act_mul_iff.mp (h1.symm ▸ α.mem_act_one_iff.mpr rfl)
  exact Part.mem_unique hy' hy ▸ hxy'

/-- Every unit $m \in M^\times$ acts as a total map on $X$. -/
theorem dom_act_of_isUnit (α : PartialMonoidAction M X) {m : M}
    (hm : IsUnit m) (x : X) : (α.act m x).Dom := by
  obtain ⟨u, rfl⟩ := hm; exact α.dom_act_of_mul_eq_one u.inv_mul x

end TotalityAndUnits

/-- Every functorial partial monoid action of a group $G$ on $X$ is total. -/
theorem isTotal_of_group {G X : Type*} [Group G] (α : PartialMonoidAction G X) : α.IsTotal :=
  fun g x ↦ α.dom_act_of_isUnit (Group.isUnit g) x

/-! ### Morphisms (`Hom`) and Equivalences (`Equiv`) -/

/-- A *morphism* between partial monoid actions $\alpha$ on $X$ and $\beta$ on $Y$ is a total map
`toFun : X → Y` satisfying `(α.act m x).map toFun = β.act m (toFun x)`. -/
structure Hom {M X Y : Type*} [Monoid M] (α : PartialMonoidAction M X)
    (β : PartialMonoidAction M Y) where
  /-- The underlying total function $X \to Y$. -/
  toFun : X → Y
  /-- Pushforward equivariance `(α.act m x).map toFun = β.act m (toFun x)`. -/
  map_act' : ∀ (m : M) (x : X), (α.act m x).map toFun = β.act m (toFun x)

namespace Hom

section Basic

variable {M X Y Z : Type*} [Monoid M]
variable {α : PartialMonoidAction M X} {β : PartialMonoidAction M Y} {γ : PartialMonoidAction M Z}

/-- `FunLike` coercion from morphisms `Hom α β` to total functions `X → Y`. -/
instance instFunLike : FunLike (Hom α β) X Y where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for morphisms `Hom α β`. -/
@[ext] theorem ext {f g : Hom α β} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Pushforward equivariance of a morphism `f : Hom α β`. -/
@[simp, grind =] theorem map_act (f : Hom α β) (m : M) (x : X) :
    (α.act m x).map f = β.act m (f x) := f.map_act' m x

/-- Graph-membership characterization of morphism pushforward. -/
theorem mem_act_map_iff (f : Hom α β) {m : M} {x : X} {w : Y} :
    w ∈ β.act m (f x) ↔ ∃ y ∈ α.act m x, f y = w := by rw [← f.map_act, Part.mem_map_iff]

/-- Domain preservation along a morphism `f : Hom α β`. -/
@[simp, grind =] theorem dom_act_map_iff (f : Hom α β) (m : M) (x : X) :
    (β.act m (f x)).Dom ↔ (α.act m x).Dom := by rw [← f.map_act, Part.map_Dom]

/-- Identity morphism on a partial monoid action $\alpha$. -/
@[expose] protected def id (α : PartialMonoidAction M X) : Hom α α :=
  ⟨_root_.id, fun _ _ ↦ Part.map_id' (fun _ ↦ rfl) _⟩

/-- Pointwise evaluation of the identity morphism `Hom.id α`. -/
@[simp] theorem id_apply (α : PartialMonoidAction M X) (x : X) : Hom.id α x = x := rfl

/-- Composition of morphisms of partial monoid actions. -/
@[expose] def comp (g : Hom β γ) (f : Hom α β) : Hom α γ :=
  ⟨g ∘ f, fun m x ↦ by rw [← Part.map_map, f.map_act, g.map_act]; rfl⟩

/-- Pointwise evaluation of morphism composition `g.comp f`. -/
@[simp] theorem comp_apply (g : Hom β γ) (f : Hom α β) (x : X) : g.comp f x = g (f x) := rfl

end Basic

section ActionBridge

variable {M : Type*} [Monoid M] {X Y : Type u}
variable {α : PartialMonoidAction M X} {β : PartialMonoidAction M Y}

/-- View `f : Hom α β` as a morphism `α.toActionObj ⟶ β.toActionObj` in `Action PartialFun M`. -/
@[expose] def toActionHom (f : Hom α β) : α.toActionObj ⟶ β.toActionObj where
  hom := PFun.lift f
  comm m := funext fun x ↦ (Part.bind_some_eq_map f (α.act m x)).trans
    ((f.map_act m x).trans (Part.bind_some (f x) (β.act m)).symm)

/-- Underlying partial function of `f.toActionHom` is `PFun.lift f`. -/
@[simp] theorem toActionHom_hom (f : Hom α β) : f.toActionHom.hom = PFun.lift (f : X → Y) := rfl

/-- `Hom.toActionHom` is injective. -/
theorem toActionHom_injective :
    Function.Injective (toActionHom : Hom α β → (α.toActionObj ⟶ β.toActionObj)) :=
  fun _ _ h ↦ DFunLike.coe_injective (PFun.lift_injective (congrArg Action.Hom.hom h))

end ActionBridge

end Hom

/-- An *equivalence* between partial monoid actions $\alpha$ on $X$ and $\beta$ on $Y$ is a
bijection `X ≃ Y` satisfying `(α.act m x).map toFun = β.act m (toFun x)`. -/
structure Equiv {M X Y : Type*} [Monoid M] (α : PartialMonoidAction M X)
    (β : PartialMonoidAction M Y) extends X ≃ Y where
  /-- Pushforward equivariance `(α.act m x).map toFun = β.act m (toFun x)`. -/
  map_act' : ∀ (m : M) (x : X), (α.act m x).map toFun = β.act m (toFun x)

namespace Equiv

section Basic

variable {M X Y Z : Type*} [Monoid M]
variable {α : PartialMonoidAction M X} {β : PartialMonoidAction M Y} {γ : PartialMonoidAction M Z}

/-- `EquivLike` instance on `Equiv α β`. -/
instance instEquivLike : EquivLike (Equiv α β) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' f g h₁ h₂ := by cases f; cases g; congr; exact EquivLike.coe_injective' _ _ h₁ h₂

/-- Pointwise extensionality for equivalences `Equiv α β`. -/
@[ext] theorem ext {e₁ e₂ : Equiv α β} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Underlying forward morphism `Hom α β` of an equivalence `e : Equiv α β`. -/
@[expose] def toHom (e : Equiv α β) : Hom α β := ⟨e, e.map_act'⟩

/-- Coercion compatibility between `e.toHom` and `e`. -/
@[simp] theorem coe_toHom (e : Equiv α β) : ⇑e.toHom = ⇑e := rfl

/-- Pushforward equivariance of an equivalence `e : Equiv α β`. -/
@[simp, grind =] theorem map_act (e : Equiv α β) (m : M) (x : X) :
    (α.act m x).map e = β.act m (e x) := e.map_act' m x

/-- Graph-membership characterization of equivalence pushforward. -/
theorem mem_act_map_iff (e : Equiv α β) {m : M} {x : X} {w : Y} :
    w ∈ β.act m (e x) ↔ ∃ y ∈ α.act m x, e y = w := e.toHom.mem_act_map_iff

/-- Domain preservation along an equivalence `e : Equiv α β`. -/
@[simp, grind =] theorem dom_act_map_iff (e : Equiv α β) (m : M) (x : X) :
    (β.act m (e x)).Dom ↔ (α.act m x).Dom := e.toHom.dom_act_map_iff m x

/-- Reflexive equivalence on $\alpha$. -/
@[expose] def refl (α : PartialMonoidAction M X) : Equiv α α :=
  ⟨_root_.Equiv.refl X, (Hom.id α).map_act⟩

/-- Pointwise evaluation of the identity equivalence `Equiv.refl α`. -/
@[simp] theorem refl_apply (α : PartialMonoidAction M X) (x : X) : Equiv.refl α x = x := rfl

/-- Symmetric inverse equivalence `Equiv β α` of `e : Equiv α β`. -/
@[expose] def symm (e : Equiv α β) : Equiv β α where
  toEquiv := e.toEquiv.symm
  map_act' m y := by
    have hy : e (e.toEquiv.symm y) = y := e.right_inv y
    conv_lhs => rw [← hy, ← e.map_act m (e.toEquiv.symm y), Part.map_map]
    exact Part.map_id' e.left_inv _

/-- Left inverse cancellation `e.symm (e x) = x`. -/
@[simp] theorem symm_apply_apply (e : Equiv α β) (x : X) : e.symm (e x) = x := e.left_inv x

/-- Right inverse cancellation `e (e.symm y) = y`. -/
@[simp] theorem apply_symm_apply (e : Equiv α β) (y : Y) : e (e.symm y) = y := e.right_inv y

/-- Transitive composition of equivalences `e₁ : Equiv α β` and `e₂ : Equiv β γ`. -/
@[expose] def trans (e₁ : Equiv α β) (e₂ : Equiv β γ) : Equiv α γ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, (e₂.toHom.comp e₁.toHom).map_act⟩

/-- Pointwise evaluation of `e₁.trans e₂`. -/
@[simp] theorem trans_apply (e₁ : Equiv α β) (e₂ : Equiv β γ) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Upgrade a bijective morphism `f : Hom α β` to an equivalence `Equiv α β`. -/
@[expose] noncomputable def ofBijective (f : Hom α β) (hf : Function.Bijective f) : Equiv α β :=
  ⟨_root_.Equiv.ofBijective f hf, f.map_act⟩

/-- Pointwise evaluation of `Equiv.ofBijective f hf`. -/
@[simp] theorem ofBijective_apply (f : Hom α β) (hf : Function.Bijective f) (x : X) :
    ofBijective f hf x = f x := rfl

/-- Totality is preserved under equivalence of partial monoid actions. -/
theorem isTotal_iff (e : Equiv α β) : α.IsTotal ↔ β.IsTotal :=
  ⟨fun hα m y ↦ by simpa only [apply_symm_apply, dom_act_map_iff] using hα m (e.symm y),
   fun hβ m x ↦ (e.dom_act_map_iff m x).mp (hβ m (e x))⟩

end Basic

section ActionIsoBridge

variable {M : Type*} [Monoid M] {X Y : Type u}
variable {α : PartialMonoidAction M X} {β : PartialMonoidAction M Y}

/-- Turn `e : Equiv α β` into an isomorphism `α.toActionObj ≅ β.toActionObj`. -/
@[expose] def toActionIso (e : Equiv α β) : α.toActionObj ≅ β.toActionObj where
  hom := e.toHom.toActionHom
  inv := e.symm.toHom.toActionHom
  hom_inv_id := Action.hom_ext _ _ <| (PFun.coe_comp _ _).symm.trans <| by
    change PFun.lift (⇑e.symm ∘ ⇑e) = PFun.id X
    rw [show (⇑e.symm ∘ ⇑e : X → X) = _root_.id from funext e.left_inv, PFun.coe_id]
  inv_hom_id := Action.hom_ext _ _ <| (PFun.coe_comp _ _).symm.trans <| by
    change PFun.lift (⇑e ∘ ⇑e.symm) = PFun.id Y
    rw [show (⇑e ∘ ⇑e.symm : Y → Y) = _root_.id from funext e.right_inv, PFun.coe_id]

/-- Reconstruct a unique equivariant bijection `Equiv α β` from any categorical isomorphism
`φ : α.toActionObj ≅ β.toActionObj` in `Action PartialFun M`. -/
@[expose] def ofActionIso (φ : α.toActionObj ≅ β.toActionObj) : Equiv α β :=
  let h₁ : PFun.comp φ.inv.hom φ.hom.hom = PFun.id X := Action.hom_inv_hom φ
  let h₂ : PFun.comp φ.hom.hom φ.inv.hom = PFun.id Y := Action.inv_hom_hom φ
  let f : X → Y := fun x ↦ (φ.hom.hom x).get (PFun.dom_of_comp_eq_id h₁ x)
  let g : Y → X := fun y ↦ (φ.inv.hom y).get (PFun.dom_of_comp_eq_id h₂ y)
  have hf : PFun.lift f = φ.hom.hom := PFun.lift_get_of_comp_eq_id h₁
  have hg : PFun.lift g = φ.inv.hom := PFun.lift_get_of_comp_eq_id h₂
  { toFun := f, invFun := g
    left_inv := fun x ↦ congrFun (PFun.lift_injective <|
      (PFun.coe_comp g f).trans ((congrArg₂ PFun.comp hg hf).trans h₁)) x
    right_inv := fun y ↦ congrFun (PFun.lift_injective <|
      (PFun.coe_comp f g).trans ((congrArg₂ PFun.comp hf hg).trans h₂)) y
    map_act' := fun m x ↦ by
      have hc : (α.act m x).bind φ.hom.hom = (φ.hom.hom x).bind (β.act m) :=
        congrFun (φ.hom.comm m) x
      rw [← hf] at hc
      exact (Part.bind_some_eq_map f (α.act m x)).symm.trans
        (hc.trans (Part.bind_some (f x) (β.act m))) }

/-- Equivalence between `Equiv α β` and categorical isomorphisms `α.toActionObj ≅ β.toActionObj`. -/
@[expose] def toActionIsoEquiv : Equiv α β ≃ (α.toActionObj ≅ β.toActionObj) :=
  ⟨toActionIso, ofActionIso, fun e ↦ by ext x; rfl,
   fun φ ↦ by ext : 2; exact PFun.lift_get_of_comp_eq_id (Action.hom_inv_hom φ)⟩

/-- Forward evaluation of `toActionIsoEquiv`. -/
@[simp] theorem toActionIsoEquiv_apply (e : Equiv α β) : toActionIsoEquiv e = e.toActionIso := rfl

/-- Inverse evaluation of `toActionIsoEquiv`. -/
@[simp] theorem toActionIsoEquiv_symm_apply (φ : α.toActionObj ≅ β.toActionObj) :
    toActionIsoEquiv.symm φ = ofActionIso φ := rfl

end ActionIsoBridge

end Equiv

/-! ### Invariant Subsets, Restricted Subactions, and Totality Inheritance -/

section InvariantAndSubactions

variable {M X Y : Type*} [Monoid M]

/-- A subset $S \subseteq X$ is *$\alpha$-invariant* if $x \in S$ and $y \in \alpha_m(x)$ imply
$y \in S$ for all $m \in M$. -/
@[expose] def IsInvariant (α : PartialMonoidAction M X) (S : Set X) : Prop :=
  ∀ (m : M), ∀ x ∈ S, ∀ y ∈ α.act m x, y ∈ S

/-- Definitional unfolding of `α.IsInvariant S`. -/
lemma isInvariant_def (α : PartialMonoidAction M X) (S : Set X) :
    α.IsInvariant S = ∀ (m : M), ∀ x ∈ S, ∀ y ∈ α.act m x, y ∈ S := rfl

/-- Unfolded characterization of `α.IsInvariant S`. -/
@[grind =] theorem isInvariant_iff {α : PartialMonoidAction M X} {S : Set X} :
    α.IsInvariant S ↔ ∀ (m : M), ∀ x ∈ S, ∀ y ∈ α.act m x, y ∈ S := Iff.rfl

/-- The empty subset $\emptyset \subseteq X$ is invariant under any partial monoid action. -/
@[simp] theorem isInvariant_empty (α : PartialMonoidAction M X) : α.IsInvariant ∅ := by
  simp [IsInvariant]

/-- The full carrier `Set.univ` is invariant under any partial monoid action. -/
@[simp] theorem isInvariant_univ (α : PartialMonoidAction M X) : α.IsInvariant Set.univ := by
  simp [IsInvariant]

/-- Binary union of $\alpha$-invariant subsets is $\alpha$-invariant. -/
theorem IsInvariant.union {α : PartialMonoidAction M X} {S T : Set X}
    (hS : α.IsInvariant S) (hT : α.IsInvariant T) : α.IsInvariant (S ∪ T) := by
  rintro m x (hx | hx) y hy; exacts [Or.inl (hS m x hx y hy), Or.inr (hT m x hx y hy)]

/-- Binary intersection of $\alpha$-invariant subsets is $\alpha$-invariant. -/
theorem IsInvariant.inter {α : PartialMonoidAction M X} {S T : Set X}
    (hS : α.IsInvariant S) (hT : α.IsInvariant T) : α.IsInvariant (S ∩ T) :=
  fun m x hx y hy ↦ ⟨hS m x hx.1 y hy, hT m x hx.2 y hy⟩

/-- Arbitrary union `⋃₀ 𝒜` of $\alpha$-invariant subsets is $\alpha$-invariant. -/
theorem isInvariant_sUnion {α : PartialMonoidAction M X} {𝒜 : Set (Set X)}
    (h : ∀ S ∈ 𝒜, α.IsInvariant S) : α.IsInvariant (⋃₀ 𝒜) :=
  fun m x ⟨S, hS𝒜, hxS⟩ y hy ↦ ⟨S, hS𝒜, h S hS𝒜 m x hxS y hy⟩

/-- Indexed union `⋃ i, s i` of $\alpha$-invariant subsets is $\alpha$-invariant. -/
theorem isInvariant_iUnion {ι : Sort*} {α : PartialMonoidAction M X} {s : ι → Set X}
    (h : ∀ i, α.IsInvariant (s i)) : α.IsInvariant (⋃ i, s i) := by
  intro m x hx y hy; rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
  exact Set.mem_iUnion.mpr ⟨i, h i m x hxi y hy⟩

/-- For a global `MulAction M X`, invariance under `ofMulAction M X` coincides with closure under
scalar multiplication. -/
theorem isInvariant_ofMulAction_iff [MulAction M X] {S : Set X} :
    (ofMulAction M X).IsInvariant S ↔ ∀ (m : M), ∀ x ∈ S, m • x ∈ S := by simp [IsInvariant]

/-- Preimages of invariant subsets along morphisms are invariant. -/
theorem Hom.isInvariant_preimage {α : PartialMonoidAction M X} {β : PartialMonoidAction M Y}
    (f : Hom α β) {T : Set Y} (hT : β.IsInvariant T) : α.IsInvariant (f ⁻¹' T) :=
  fun m x hx y hy ↦ hT m (f x) hx (f y) (f.mem_act_map_iff.mpr ⟨y, hy, rfl⟩)

/-- Equivalences preserve and reflect subset invariance via `Set.image`. -/
theorem Equiv.isInvariant_image_iff {α : PartialMonoidAction M X} {β : PartialMonoidAction M Y}
    (e : Equiv α β) {S : Set X} : β.IsInvariant (e '' S) ↔ α.IsInvariant S := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpre : α.IsInvariant (e ⁻¹' (e '' S)) := e.toHom.isInvariant_preimage h
    rwa [Set.preimage_image_eq S (EquivLike.injective e)] at hpre
  · have himg : (e : X → Y) '' S = (e.symm : Y → X) ⁻¹' S := Set.ext fun y ↦
      ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa only [← hxy, Set.mem_preimage, symm_apply_apply] using hx,
       fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    rw [himg]; exact e.symm.toHom.isInvariant_preimage h

private lemma mem_restrict_part_iff (α : PartialMonoidAction M X) {S : Set X}
    (hS : α.IsInvariant S) (k : M) (a b : S) :
    b ∈ (⟨(α.act k a.val).Dom,
      fun hd ↦ ⟨(α.act k a.val).get hd, hS k a.val a.property _ (Part.get_mem hd)⟩⟩ : Part S) ↔
      b.val ∈ α.act k a.val := by
  simp only [Part.mem_mk_iff, Subtype.ext_iff]; rfl

/-- Restrict a partial monoid action $\alpha$ on $X$ to an $\alpha$-invariant subset
$S \subseteq X$. -/
@[expose] def restrict (α : PartialMonoidAction M X) {S : Set X} (hS : α.IsInvariant S) :
    PartialMonoidAction M S where
  act m s := ⟨(α.act m s.val).Dom, fun hd ↦ ⟨(α.act m s.val).get hd,
    hS m s.val s.property _ (Part.get_mem hd)⟩⟩
  act_one := funext fun s ↦ Part.ext fun t ↦ by
    simp only [Part.mem_mk_iff, Subtype.ext_iff, α.act_one_apply, Part.some_dom, Part.get_some,
      exists_const, PFun.id_apply, Part.mem_some_iff, eq_comm]
  act_mul m n := funext fun s ↦ Part.ext fun u ↦ by
    change u ∈ (⟨(α.act (m * n) s.val).Dom, _⟩ : Part S) ↔
      u ∈ (⟨(α.act n s.val).Dom, _⟩ : Part S).bind fun t ↦ ⟨(α.act m t.val).Dom, _⟩
    rw [mem_restrict_part_iff, α.mem_act_mul_iff, Part.mem_bind_iff]
    exact ⟨fun ⟨y, hy, hu⟩ ↦ ⟨⟨y, hS n s.val s.property y hy⟩,
        (mem_restrict_part_iff α hS n s _).mpr hy, (mem_restrict_part_iff α hS m _ u).mpr hu⟩,
      fun ⟨t, ht, hu⟩ ↦ ⟨t.val,
        (mem_restrict_part_iff α hS n s t).mp ht, (mem_restrict_part_iff α hS m t u).mp hu⟩⟩

/-- Domain characterization for the restricted action `α.restrict hS`. -/
@[simp, grind =] theorem dom_act_restrict_iff (α : PartialMonoidAction M X) {S : Set X}
    (hS : α.IsInvariant S) (m : M) (s : S) :
    ((α.restrict hS).act m s).Dom ↔ (α.act m s.val).Dom := Iff.rfl

/-- Graph-membership characterization for the restricted action `α.restrict hS`. -/
@[simp, grind =] theorem mem_act_restrict_iff (α : PartialMonoidAction M X) {S : Set X}
    (hS : α.IsInvariant S) {m : M} {s t : S} :
    t ∈ (α.restrict hS).act m s ↔ t.val ∈ α.act m s.val :=
  mem_restrict_part_iff α hS m s t

/-- Canonical inclusion morphism `(S, α.restrict hS) → (X, α)` along `Subtype.val`. -/
@[expose] def subtypeHom (α : PartialMonoidAction M X) {S : Set X} (hS : α.IsInvariant S) :
    Hom (α.restrict hS) α := ⟨Subtype.val, fun m s ↦ Part.eta (α.act m s.val)⟩

/-- Pointwise evaluation of the canonical inclusion morphism `α.subtypeHom hS`. -/
@[simp] theorem subtypeHom_apply (α : PartialMonoidAction M X) {S : Set X}
    (hS : α.IsInvariant S) (s : S) : α.subtypeHom hS s = s.val := rfl

/-- Universal subaction characterization: $\beta$ on $S \subseteq X$ makes `Subtype.val : S → X` a
morphism `Hom β α` iff $S$ is $\alpha$-invariant and $\beta = \alpha.\mathrm{restrict}\;hS$. -/
theorem exists_hom_subtypeVal_iff {α : PartialMonoidAction M X} {S : Set X}
    {β : PartialMonoidAction M S} :
    (∃ f : Hom β α, ∀ s : S, f s = s.val) ↔ ∃ hS : α.IsInvariant S, β = α.restrict hS := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨hS, hβ⟩ ↦ ⟨hβ ▸ α.subtypeHom hS, fun s ↦ by subst hβ; rfl⟩⟩
  have hS : α.IsInvariant S := fun m x hx y hy ↦ by
    have hy' : y ∈ α.act m (f ⟨x, hx⟩) := by rwa [hf]
    obtain ⟨t, -, rfl⟩ := f.mem_act_map_iff.mp hy'; rw [hf]; exact t.property
  refine ⟨hS, ext_mem fun m s t ↦ ?_⟩
  rw [α.mem_act_restrict_iff hS, ← hf s, ← hf t, f.mem_act_map_iff]
  exact ⟨fun h ↦ ⟨t, h, rfl⟩,
    fun ⟨t', ht', hft⟩ ↦ Subtype.ext ((hf t').symm.trans (hft.trans (hf t))) ▸ ht'⟩

/-- Totality pulls back along any morphism `f : Hom β α`. -/
theorem IsTotal.of_hom {α : PartialMonoidAction M X} {β : PartialMonoidAction M Y}
    (f : Hom β α) (hα : α.IsTotal) : β.IsTotal :=
  fun m y ↦ (f.dom_act_map_iff m y).mp (hα m (f y))

/-- Every restriction of a total partial monoid action to an invariant subset is total. -/
theorem IsTotal.restrict {α : PartialMonoidAction M X} {S : Set X}
    (hS : α.IsInvariant S) (hα : α.IsTotal) : (α.restrict hS).IsTotal :=
  hα.of_hom (α.subtypeHom hS)

/-- A non-total partial monoid action admits no morphism into a total partial monoid action. -/
theorem isEmpty_hom_of_not_isTotal {α : PartialMonoidAction M X} {β : PartialMonoidAction M Y}
    (hβ : ¬ β.IsTotal) (hα : α.IsTotal) : IsEmpty (Hom β α) := ⟨fun f ↦ hβ (hα.of_hom f)⟩

end InvariantAndSubactions

/-! ### Orbits, Simplicity, Disjoint Unions, and Indecomposability -/

section OrbitsAndSimplicity

variable {M X Y : Type*} [Monoid M]

/-- The *orbit* $\mathcal{O}_\alpha(x) = \{y \in X \mid \exists m \in M,\; y \in \alpha_m(x)\}$. -/
@[expose] def orbit (α : PartialMonoidAction M X) (x : X) : Set X := {y | ∃ m : M, y ∈ α.act m x}

/-- Definitional unfolding of `α.orbit x`. -/
lemma orbit_def (α : PartialMonoidAction M X) (x : X) :
    α.orbit x = {y | ∃ m : M, y ∈ α.act m x} := rfl

/-- Membership characterization for `α.orbit x`. -/
@[simp, grind =] theorem mem_orbit_iff {α : PartialMonoidAction M X} {x y : X} :
    y ∈ α.orbit x ↔ ∃ m : M, y ∈ α.act m x := Iff.rfl

/-- Every point $x \in X$ belongs to its own orbit $\mathcal{O}_\alpha(x)$ via $1 \in M$. -/
theorem mem_orbit_self (α : PartialMonoidAction M X) (x : X) : x ∈ α.orbit x :=
  ⟨1, α.mem_act_one_iff.mpr rfl⟩

/-- Every orbit $\mathcal{O}_\alpha(x)$ is nonempty. -/
theorem orbit_nonempty (α : PartialMonoidAction M X) (x : X) : (α.orbit x).Nonempty :=
  ⟨x, α.mem_orbit_self x⟩

/-- Every orbit $\mathcal{O}_\alpha(x)$ is $\alpha$-invariant. -/
theorem isInvariant_orbit (α : PartialMonoidAction M X) (x : X) : α.IsInvariant (α.orbit x) :=
  fun m y ⟨n, hy⟩ _ hz ↦ ⟨m * n, α.mem_act_mul_iff.mpr ⟨y, hy, hz⟩⟩

/-- Minimality of the orbit among $\alpha$-invariant subsets containing $x$. -/
theorem orbit_subset_of_isInvariant {α : PartialMonoidAction M X} {S : Set X}
    (hS : α.IsInvariant S) {x : X} (hx : x ∈ S) : α.orbit x ⊆ S :=
  fun y ⟨m, hy⟩ ↦ hS m x hx y hy

/-- A partial monoid action $\alpha$ on $X$ is *simple* if every $\alpha$-invariant subset
$S \subseteq X$ satisfies $S = \emptyset$ or $S = \mathrm{univ}$. -/
@[expose] def IsSimple (α : PartialMonoidAction M X) : Prop :=
  ∀ S : Set X, α.IsInvariant S → S = ∅ ∨ S = Set.univ

/-- Definitional unfolding of `α.IsSimple`. -/
lemma isSimple_def (α : PartialMonoidAction M X) :
    α.IsSimple = ∀ S : Set X, α.IsInvariant S → S = ∅ ∨ S = Set.univ := rfl

/-- $\alpha$ is simple iff there exists no nonempty proper $\alpha$-invariant subset of $X$. -/
theorem isSimple_iff_not_exists_nonempty_ne_univ {α : PartialMonoidAction M X} :
    α.IsSimple ↔ ¬ ∃ S : Set X, S.Nonempty ∧ S ≠ Set.univ ∧ α.IsInvariant S := by
  refine ⟨fun h ⟨S, hne, hne_univ, hS⟩ ↦ (h S hS).elim hne.ne_empty hne_univ, fun h S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  · exact Or.inr (by_contra fun hne_univ ↦ h ⟨S, hne, hne_univ, hS⟩)

/-- Under a simple partial monoid action, every orbit equals `Set.univ`. -/
theorem IsSimple.orbit_eq_univ {α : PartialMonoidAction M X} (h : α.IsSimple) (x : X) :
    α.orbit x = Set.univ :=
  (h (α.orbit x) (α.isInvariant_orbit x)).resolve_left (α.orbit_nonempty x).ne_empty

/-- $\alpha$ is simple if and only if $\mathcal{O}_\alpha(x) = X$ for every $x \in X$. -/
theorem isSimple_iff_forall_orbit_eq_univ {α : PartialMonoidAction M X} :
    α.IsSimple ↔ ∀ x : X, α.orbit x = Set.univ := by
  refine ⟨IsSimple.orbit_eq_univ, fun horb S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Or.inl rfl
  · exact Or.inr <| Set.eq_univ_of_univ_subset <| horb x ▸ α.orbit_subset_of_isInvariant hS hx

private lemma Equiv.isSimple_imp {α : PartialMonoidAction M X} {β : PartialMonoidAction M Y}
    (e : Equiv α β) (hα : α.IsSimple) : β.IsSimple := by
  intro T hT; rcases hα (e.toHom ⁻¹' T) (e.toHom.isInvariant_preimage hT) with hemp | huniv
  · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_)
    have hx : e.symm y ∈ e.toHom ⁻¹' T := by
      simpa only [Set.mem_preimage, Equiv.coe_toHom, e.apply_symm_apply] using hy
    rw [hemp] at hx; exact hx
  · refine Or.inr (Set.eq_univ_of_forall fun y ↦ ?_)
    have hx : e.symm y ∈ e.toHom ⁻¹' T := by rw [huniv]; exact Set.mem_univ _
    simpa only [Set.mem_preimage, Equiv.coe_toHom, e.apply_symm_apply] using hx

/-- Simplicity is preserved across equivalences of partial monoid actions. -/
theorem Equiv.isSimple_iff {α : PartialMonoidAction M X} {β : PartialMonoidAction M Y}
    (e : Equiv α β) : α.IsSimple ↔ β.IsSimple := ⟨e.isSimple_imp, e.symm.isSimple_imp⟩

/-- Every partial monoid action on a subsingleton type is simple. -/
theorem isSimple_of_subsingleton [Subsingleton X] (α : PartialMonoidAction M X) : α.IsSimple :=
  isSimple_iff_forall_orbit_eq_univ.mpr fun x ↦
    Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ α.mem_orbit_self x

/-- For a global `MulAction M X`, simplicity of `ofMulAction M X` is equivalent to
`MulAction.IsPretransitive M X`. -/
theorem isSimple_ofMulAction_iff [MulAction M X] :
    (ofMulAction M X).IsSimple ↔ MulAction.IsPretransitive M X := by
  rw [isSimple_iff_forall_orbit_eq_univ]
  simp only [Set.eq_univ_iff_forall, mem_orbit_iff, act_ofMulAction_apply, Part.mem_some_iff]
  exact ⟨fun h ↦ ⟨fun x y ↦ (h x y).imp fun _ hm ↦ hm.symm⟩,
    fun h x y ↦ (h.exists_smul_eq x y).imp fun _ hm ↦ hm.symm⟩

/-- If $M$ is finite, $X$ is nonempty, and $\alpha$ is simple, then `Nat.card X ≤ Nat.card M`. -/
theorem natCard_le_natCard_of_isSimple [Finite M] [Nonempty X] {α : PartialMonoidAction M X}
    (h : α.IsSimple) : Nat.card X ≤ Nat.card M := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have horb : ∀ y : X, ∃ m : M, y ∈ α.act m x₀ :=
    fun y ↦ α.mem_orbit_iff.mp (h.orbit_eq_univ x₀ ▸ Set.mem_univ y)
  choose f hf using horb
  exact Nat.card_le_card_of_injective f fun y₁ y₂ heq ↦ Part.mem_unique (hf y₁) (heq ▸ hf y₂)

/-- Finite orbit-cardinality bound: if $M$ and $X$ are finite, $X$ is nonempty, and $\alpha$ is
simple, then `Fintype.card X ≤ Fintype.card M`. -/
theorem card_le_card_of_isSimple [Fintype M] [Fintype X] [Nonempty X]
    {α : PartialMonoidAction M X} (h : α.IsSimple) : Fintype.card X ≤ Fintype.card M := by
  simpa only [Nat.card_eq_fintype_card] using natCard_le_natCard_of_isSimple h

/-- External disjoint union $\alpha \sqcup \beta$ of partial monoid actions on `X ⊕ Y`. -/
@[expose] def sum (α : PartialMonoidAction M X) (β : PartialMonoidAction M Y) :
    PartialMonoidAction M (X ⊕ Y) where
  act m := Sum.elim (fun x ↦ (α.act m x).map Sum.inl) (fun y ↦ (β.act m y).map Sum.inr)
  act_one := funext fun w ↦ by cases w <;> simp
  act_mul m n := funext fun w ↦ by
    cases w with
    | inl x =>
      exact (congrArg (Part.map Sum.inl) (α.act_mul_apply m n x)).trans
        ((Part.map_bind _ _ _).trans (Part.bind_map _ _ _).symm)
    | inr y =>
      exact (congrArg (Part.map Sum.inr) (β.act_mul_apply m n y)).trans
        ((Part.map_bind _ _ _).trans (Part.bind_map _ _ _).symm)

/-- Action of `α.sum β` on the left summand `Sum.inl x`. -/
@[simp] theorem act_sum_inl (α : PartialMonoidAction M X) (β : PartialMonoidAction M Y)
    (m : M) (x : X) : (α.sum β).act m (Sum.inl x) = (α.act m x).map Sum.inl := rfl

/-- Action of `α.sum β` on the right summand `Sum.inr y`. -/
@[simp] theorem act_sum_inr (α : PartialMonoidAction M X) (β : PartialMonoidAction M Y)
    (m : M) (y : Y) : (α.sum β).act m (Sum.inr y) = (β.act m y).map Sum.inr := rfl

/-- Graph-membership characterization of `α.sum β` on `Sum.inl x`. -/
@[grind =] theorem mem_act_sum_inl_iff (α : PartialMonoidAction M X) (β : PartialMonoidAction M Y)
    {m : M} {x : X} {w : X ⊕ Y} :
    w ∈ (α.sum β).act m (Sum.inl x) ↔ ∃ x' ∈ α.act m x, Sum.inl x' = w := by
  rw [act_sum_inl, Part.mem_map_iff]

/-- Graph-membership characterization of `α.sum β` on `Sum.inr y`. -/
@[grind =] theorem mem_act_sum_inr_iff (α : PartialMonoidAction M X) (β : PartialMonoidAction M Y)
    {m : M} {y : Y} {w : X ⊕ Y} :
    w ∈ (α.sum β).act m (Sum.inr y) ↔ ∃ y' ∈ β.act m y, Sum.inr y' = w := by
  rw [act_sum_inr, Part.mem_map_iff]

/-- A partial monoid action $\alpha$ on $X$ is *indecomposable* if $X$ cannot be partitioned into
two nonempty proper disjoint $\alpha$-invariant subsets. -/
@[expose] def IsIndecomposable (α : PartialMonoidAction M X) : Prop :=
  ¬ ∃ S T : Set X, S.Nonempty ∧ S ≠ Set.univ ∧ T.Nonempty ∧ T ≠ Set.univ ∧
    α.IsInvariant S ∧ α.IsInvariant T ∧ Disjoint S T ∧ S ∪ T = Set.univ

/-- Definitional unfolding of `α.IsIndecomposable`. -/
lemma isIndecomposable_def (α : PartialMonoidAction M X) :
    α.IsIndecomposable = ¬ ∃ S T : Set X, S.Nonempty ∧ S ≠ Set.univ ∧ T.Nonempty ∧ T ≠ Set.univ ∧
      α.IsInvariant S ∧ α.IsInvariant T ∧ Disjoint S T ∧ S ∪ T = Set.univ := rfl

/-- Complement criterion: $\alpha$ is indecomposable iff there is no subset $S \subseteq X$ with
$S$ and $S^c$ both nonempty and $\alpha$-invariant. -/
theorem isIndecomposable_iff_not_exists_compl {α : PartialMonoidAction M X} :
    α.IsIndecomposable ↔
      ¬ ∃ S : Set X, S.Nonempty ∧ Sᶜ.Nonempty ∧ α.IsInvariant S ∧ α.IsInvariant Sᶜ := by
  rw [isIndecomposable_def]
  refine not_congr ⟨fun ⟨S, T, hSne, _, hTne, _, hS, hT, hdisj, huniv⟩ ↦ ?_,
    fun ⟨S, hSne, hScne, hS, hSc⟩ ↦ ?_⟩
  · have hcompl : T = Sᶜ := Set.ext fun x ↦ ⟨fun hxT hxS ↦ Set.disjoint_left.mp hdisj hxS hxT,
      fun hxSc ↦ (Set.eq_univ_iff_forall.mp huniv x).resolve_left hxSc⟩
    exact ⟨S, hSne, hcompl ▸ hTne, hS, hcompl ▸ hT⟩
  · exact ⟨S, Sᶜ, hSne, fun h ↦ by simp [h] at hScne, hScne,
      fun h ↦ let ⟨x, hx⟩ := hSne; (h ▸ Set.mem_univ x : x ∈ Sᶜ) hx, hS, hSc,
      disjoint_compl_right, Set.union_compl_self S⟩

/-- Coproduct characterization: $\alpha$ on $X$ is indecomposable iff $(X, \alpha)$ is not
equivalent to `β.sum γ` over nonempty types $Y, Z$ in the same universe. -/
theorem isIndecomposable_iff_not_exists_equiv_sum {X : Type u} {α : PartialMonoidAction M X} :
    α.IsIndecomposable ↔
      ¬ ∃ (Y Z : Type u) (β : PartialMonoidAction M Y) (γ : PartialMonoidAction M Z),
        Nonempty Y ∧ Nonempty Z ∧ Nonempty (Equiv (β.sum γ) α) := by
  rw [isIndecomposable_iff_not_exists_compl]
  refine not_congr ⟨fun ⟨S, hSne, hScne, hS, hSc⟩ ↦ ?_, fun ⟨Y, Z, β, γ, hY, hZ, ⟨e⟩⟩ ↦ ?_⟩
  · classical
    refine ⟨S, (Sᶜ : Set X), α.restrict hS, α.restrict hSc, hSne.to_subtype, hScne.to_subtype,
      ⟨{ toEquiv := _root_.Equiv.Set.sumCompl S, map_act' := fun m w ↦ ?_ }⟩⟩
    cases w with
    | inl s => rw [act_sum_inl, Part.map_map]; exact (α.subtypeHom hS).map_act m s
    | inr t => rw [act_sum_inr, Part.map_map]; exact (α.subtypeHom hSc).map_act m t
  · obtain ⟨y₀⟩ := hY; obtain ⟨z₀⟩ := hZ
    let S : Set X := e '' Set.range Sum.inl
    have hSc_eq : Sᶜ = e '' Set.range Sum.inr := by
      ext x; simp only [S, Set.mem_compl_iff, Set.mem_image, Set.mem_range, exists_exists_eq_and]
      obtain ⟨w, rfl⟩ := EquivLike.surjective e x; cases w <;> simp
    have hS : α.IsInvariant S := by
      rw [e.isInvariant_image_iff]; rintro m _ ⟨y, rfl⟩ w hw
      obtain ⟨y', -, rfl⟩ := (β.mem_act_sum_inl_iff γ).mp hw; exact ⟨y', rfl⟩
    have hSc : α.IsInvariant Sᶜ := by
      rw [hSc_eq, e.isInvariant_image_iff]; rintro m _ ⟨z, rfl⟩ w hw
      obtain ⟨z', -, rfl⟩ := (β.mem_act_sum_inr_iff γ).mp hw; exact ⟨z', rfl⟩
    exact ⟨S, ⟨e (Sum.inl y₀), Sum.inl y₀, ⟨y₀, rfl⟩, rfl⟩,
      hSc_eq ▸ ⟨e (Sum.inr z₀), Sum.inr z₀, ⟨z₀, rfl⟩, rfl⟩, hS, hSc⟩

private lemma Equiv.isIndecomposable_imp {α : PartialMonoidAction M X}
    {β : PartialMonoidAction M Y} (e : Equiv α β) (hα : α.IsIndecomposable) :
    β.IsIndecomposable := by
  rw [isIndecomposable_iff_not_exists_compl] at hα ⊢
  rintro ⟨T, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩, hT, hTc⟩
  refine hα ⟨e.toHom ⁻¹' T, ⟨e.symm y₁, ?_⟩, ⟨e.symm y₂, ?_⟩,
    e.toHom.isInvariant_preimage hT, e.toHom.isInvariant_preimage hTc⟩
  · simpa only [Set.mem_preimage, Equiv.coe_toHom, e.apply_symm_apply] using hy₁
  · simpa only [Set.mem_compl_iff, Set.mem_preimage, Equiv.coe_toHom, e.apply_symm_apply] using hy₂

/-- Indecomposability is preserved across equivalences of partial monoid actions. -/
theorem Equiv.isIndecomposable_iff {α : PartialMonoidAction M X} {β : PartialMonoidAction M Y}
    (e : Equiv α β) : α.IsIndecomposable ↔ β.IsIndecomposable :=
  ⟨e.isIndecomposable_imp, e.symm.isIndecomposable_imp⟩

/-- For a global `MulAction M X`, indecomposability of `ofMulAction M X` holds iff there is no
subset $S \subseteq X$ with $S, S^c$ nonempty satisfying $m \cdot x \in S \iff x \in S$. -/
theorem isIndecomposable_ofMulAction_iff [MulAction M X] :
    (ofMulAction M X).IsIndecomposable ↔
      ¬ ∃ S : Set X, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ (m : M) (x : X), m • x ∈ S ↔ x ∈ S := by
  rw [isIndecomposable_iff_not_exists_compl]
  refine not_congr <| exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [isInvariant_ofMulAction_iff, isInvariant_ofMulAction_iff]
  exact ⟨fun ⟨h₁, h₂⟩ m x ↦ ⟨fun hmx ↦ by_contra fun hx ↦ h₂ m x hx hmx, h₁ m x⟩,
    fun h ↦ ⟨fun m x hx ↦ (h m x).mpr hx, fun m x hx hmx ↦ hx ((h m x).mp hmx)⟩⟩

/-- Every simple partial monoid action is indecomposable. -/
theorem IsSimple.isIndecomposable {α : PartialMonoidAction M X} (h : α.IsSimple) :
    α.IsIndecomposable := by
  rw [isIndecomposable_iff_not_exists_compl]; rintro ⟨S, hSne, hScne, hS, _⟩
  rcases h S hS with rfl | rfl
  · exact hSne.ne_empty rfl
  · exact hScne.ne_empty Set.compl_univ

end OrbitsAndSimplicity

/-! ### Sharp Converse Criteria and Separation Witnesses on `Bool` -/

section ConverseAndWitnesses

variable {M X : Type*} [Monoid M]

/-- Converse criterion under complement invariance: if every $\alpha$-invariant subset has an
$\alpha$-invariant complement, then $\alpha$ is simple iff $\alpha$ is indecomposable. -/
theorem isSimple_iff_isIndecomposable_of_compl_invariant {α : PartialMonoidAction M X}
    (hc : ∀ S : Set X, α.IsInvariant S → α.IsInvariant Sᶜ) :
    α.IsSimple ↔ α.IsIndecomposable := by
  refine ⟨IsSimple.isIndecomposable, fun hind ↦ ?_⟩
  rw [isSimple_iff_not_exists_nonempty_ne_univ]; rintro ⟨S, hSne, hSne_univ, hS⟩
  exact isIndecomposable_iff_not_exists_compl.mp hind
    ⟨S, hSne, Set.nonempty_compl.mpr hSne_univ, hS, hc S hS⟩

/-- Unit-or-$\bot$ complement invariance: if every $m \in M$ is either a unit in $M$ or acts as
$\bot$, then the complement $S^c$ of every $\alpha$-invariant subset $S$ is $\alpha$-invariant. -/
theorem isInvariant_compl_of_forall_isUnit_or_bot {α : PartialMonoidAction M X}
    (hm : ∀ m : M, IsUnit m ∨ α.act m = ⊥) {S : Set X} (hS : α.IsInvariant S) :
    α.IsInvariant Sᶜ := by
  intro m x hx y hy hyS; rcases hm m with ⟨u, rfl⟩ | hbot
  · exact hx (hS (↑u⁻¹ : M) y hyS x (α.mem_act_of_mul_eq_one u.inv_mul hy))
  · rw [hbot] at hy; exact Part.notMem_none y hy

/-- If every $m \in M$ is either a unit in $M$ or satisfies $\alpha_m = \bot$, then $\alpha$ is
simple iff $\alpha$ is indecomposable. -/
theorem isSimple_iff_isIndecomposable_of_forall_isUnit_or_bot {α : PartialMonoidAction M X}
    (hm : ∀ m : M, IsUnit m ∨ α.act m = ⊥) : α.IsSimple ↔ α.IsIndecomposable :=
  isSimple_iff_isIndecomposable_of_compl_invariant
    (fun _ hS ↦ isInvariant_compl_of_forall_isUnit_or_bot hm hS)

/-- For any group $G$, a partial monoid action of $G$ on $X$ is simple iff it is indecomposable. -/
theorem isSimple_iff_isIndecomposable_of_group {G X : Type*} [Group G]
    (α : PartialMonoidAction G X) : α.IsSimple ↔ α.IsIndecomposable :=
  isSimple_iff_isIndecomposable_of_forall_isUnit_or_bot (fun g ↦ Or.inl (Group.isUnit g))

/-- On any nontrivial carrier $X$, the trivial partial monoid action is not indecomposable. -/
theorem not_isIndecomposable_trivial [Nontrivial X] : ¬ (trivial M X).IsIndecomposable := by
  rw [isIndecomposable_iff_not_exists_compl]; push Not
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨{x}, ⟨x, rfl⟩, ⟨y, hxy.symm⟩, fun _ _ ha _ hb ↦ Part.mem_some_iff.mp hb ▸ ha,
    fun _ _ ha _ hb ↦ Part.mem_some_iff.mp hb ▸ ha⟩

/-- On any nontrivial carrier $X$, the trivial partial monoid action is not simple. -/
theorem not_isSimple_trivial [Nontrivial X] : ¬ (trivial M X).IsSimple :=
  mt IsSimple.isIndecomposable not_isIndecomposable_trivial

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma zmod3_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

/-- Total reset action of the multiplicative monoid `ZMod 2` on `Bool`: `1` acts as `PFun.id Bool`
and `0` acts as `b ↦ Part.some true`. -/
@[expose] def boolResetAction : PartialMonoidAction (ZMod 2) Bool where
  act m := if m = 1 then PFun.id Bool else PFun.lift fun _ ↦ true
  act_one := rfl
  act_mul m n := by
    rcases zmod2_cases m with rfl | rfl <;> rcases zmod2_cases n with rfl | rfl
    · exact PFun.coe_comp (fun _ : Bool ↦ true) (fun _ : Bool ↦ true)
    · exact (PFun.comp_id _).symm
    · exact (PFun.id_comp _).symm
    · exact (PFun.id_comp _).symm

/-- `boolResetAction` is total. -/
theorem isTotal_boolResetAction : boolResetAction.IsTotal := by
  intro m _; rcases zmod2_cases m with rfl | rfl <;> exact Part.some_dom _

/-- `boolResetAction` is not simple because `{true}` is a nonempty proper invariant subset. -/
theorem not_isSimple_boolResetAction : ¬ boolResetAction.IsSimple := by
  rw [isSimple_iff_not_exists_nonempty_ne_univ]; push Not
  refine ⟨{true}, ⟨true, rfl⟩, ?_, fun m x hx y hy ↦ ?_⟩
  · intro h; have hf : false ∈ ({true} : Set Bool) := by rw [h]; exact Set.mem_univ false
    exact Bool.false_ne_true hf
  · obtain rfl : x = true := hx
    rcases zmod2_cases m with rfl | rfl <;> exact Part.mem_some_iff.mp hy

/-- `boolResetAction` is indecomposable (separating `IsIndecomposable` from `IsSimple` even on a
total two-element action). -/
theorem isIndecomposable_boolResetAction : boolResetAction.IsIndecomposable := by
  rw [isIndecomposable_iff_not_exists_compl]; rintro ⟨S, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, hS, hSc⟩
  cases b₁ with
  | false =>
    have htS : true ∈ S := hS 0 false hb₁ true (Part.mem_some true)
    cases b₂ <;> [exact hb₂ hb₁; exact hb₂ htS]
  | true =>
    cases b₂ with
    | false => exact hSc 0 false hb₂ true (Part.mem_some true) hb₁
    | true => exact hb₂ hb₁

/-- Genuinely partial action of the multiplicative monoid `ZMod 3` on `Bool`: `1` acts as
`PFun.id Bool`, `2` acts by negation `PFun.lift Bool.not`, and `0` acts as `⊥`. -/
@[expose] def boolSwapBotAction : PartialMonoidAction (ZMod 3) Bool where
  act m := if m = 1 then PFun.id Bool else if m = 2 then PFun.lift Bool.not else ⊥
  act_one := rfl
  act_mul m n := by
    rcases zmod3_cases m with rfl | rfl | rfl <;> rcases zmod3_cases n with rfl | rfl | rfl
    · exact (PFun.bot_comp _).symm
    · exact (PFun.bot_comp _).symm
    · exact (PFun.bot_comp _).symm
    · exact (PFun.comp_bot _).symm
    · exact (PFun.id_comp _).symm
    · exact (PFun.id_comp _).symm
    · exact (PFun.comp_bot _).symm
    · exact (PFun.comp_id _).symm
    · exact (PFun.coe_id Bool).symm.trans
        ((congrArg PFun.lift (funext fun b ↦ by cases b <;> rfl)).trans (PFun.coe_comp _ _))

/-- `boolSwapBotAction` is genuinely partial (`¬ IsTotal`), since `0 : ZMod 3` acts as `⊥`. -/
theorem not_isTotal_boolSwapBotAction : ¬ boolSwapBotAction.IsTotal := by
  rw [isTotal_iff]; push Not; exact ⟨0, true, Part.not_none_dom⟩

/-- `boolSwapBotAction` satisfies the unit-or-$\bot$ dichotomy on `ZMod 3` without `ZMod 3` being
a group. -/
theorem forall_isUnit_or_bot_boolSwapBotAction (m : ZMod 3) :
    IsUnit m ∨ boolSwapBotAction.act m = ⊥ := by
  rcases zmod3_cases m with rfl | rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl isUnit_one
  · exact Or.inl ⟨⟨2, 2, by decide, by decide⟩, rfl⟩

/-- `boolSwapBotAction` is simple, since `1` fixes points and `2` swaps `false` and `true`. -/
theorem isSimple_boolSwapBotAction : boolSwapBotAction.IsSimple := by
  rw [isSimple_iff_forall_orbit_eq_univ]
  intro b; ext c; simp only [mem_orbit_iff, Set.mem_univ, iff_true]
  cases b <;> cases c
  · exact ⟨1, Part.mem_some false⟩
  · exact ⟨2, Part.mem_some true⟩
  · exact ⟨2, Part.mem_some false⟩
  · exact ⟨1, Part.mem_some true⟩

/-- `boolSwapBotAction` is indecomposable. -/
theorem isIndecomposable_boolSwapBotAction : boolSwapBotAction.IsIndecomposable :=
  isSimple_boolSwapBotAction.isIndecomposable

/-- No morphism exists from the non-total `boolSwapBotAction` to the total trivial action. -/
theorem isEmpty_hom_boolSwapBotAction_trivial :
    IsEmpty (Hom boolSwapBotAction (trivial (ZMod 3) Bool)) :=
  isEmpty_hom_of_not_isTotal not_isTotal_boolSwapBotAction (isTotal_trivial (ZMod 3) Bool)

end ConverseAndWitnesses

end PartialMonoidAction
