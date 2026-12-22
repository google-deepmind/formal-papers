module

public import PaperLib.Topology.BorsukUlam.SignCharacter
public import TauCeti.Topology.Homotopy.Equivariant

/-!
# Equivariant Maps, Homotopies, Homotopy Classes, and Subgroup Restrictions

This module develops Layer 3 equivariant homotopy infrastructure for monoid and group actions on
topological spaces on top of `Mathlib.Topology.Homotopy.Basic`,
`TauCeti.Topology.Homotopy.Equivariant`, and `PaperLib.Topology.BorsukUlam.SignCharacter`:
free and fixed-point-free actions (`IsFreeAction`, `IsFixedPointFreeAction`), bundled continuous
equivariant maps and homeomorphisms (`EquivariantMap`, `EquivariantHomeomorph`), equivariant
homotopies and homotopy classes (`EquivariantHomotopy`, `EquivariantHomotopic`,
`EquivariantHomotopyClasses`), constant classes (`EquivariantHomotopyClasses.IsConstantClass`),
and subgroup-restriction constant-hit predicates (`RestrictionHitsConstant`) with `[Nontrivial]`
witnesses.

## Main declarations

* `IsFreeAction` and `IsFixedPointFreeAction`: freeness and fixed-point-freeness predicates for
  monoid actions, with `isFreeAction_iff_isCancelSMul`,
  `isFixedPointFreeAction_iff_fixedPoints_eq_empty`, `IsFreeAction.isFixedPointFreeAction`,
  `IsFreeAction.of_equivariantMap`, and `IsFixedPointFreeAction.of_equivariantMap`.
* `EquivariantMap` and `EquivariantHomeomorph`: bundled continuous `G`-equivariant maps and
  homeomorphisms with `EquivariantMap.constOfFixed`, `EquivariantMap.ofIsEmpty`, and
  `EquivariantMap.restrictSubgroup`.
* `EquivariantHomotopy`, `EquivariantHomotopic`, and `EquivariantHomotopyClasses`: equivariant
  homotopies, homotopy equivalence relation, quotient homotopy classes `[X, Y]^G`, and
  `EquivariantHomotopy.ofContraction`.
* `EquivariantHomotopyClasses.IsConstantClass` and `RestrictionHitsConstant`: constant equivariant
  homotopy classes and subgroup-restriction constant-hit predicate, with
  `RestrictionHitsConstant.mono`, `RestrictionHitsConstant.mono_bot`,
  `RestrictionHitsConstant.of_equivariantMap_left`,
  `RestrictionHitsConstant.of_equivariantMap_right`, `not_restrictionHitsConstant_bot_self`, and
  `not_restrictionHitsConstant_zmod2_self`.

## References

* Oleg R. Musin, *Finding solutions with the Borsuk-Ulam theorem*, arXiv:2610.39092 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Free and fixed-point-free monoid actions -/
section Actions

/-- A monoid action of `G` on `X` is free if no non-identity element fixes any point of `X`. -/
def IsFreeAction (G X : Type*) [Monoid G] [MulAction G X] : Prop :=
  ∀ ⦃g : G⦄ ⦃x : X⦄, g • x = x → g = 1

/-- Definitional characterization of `IsFreeAction`. -/
theorem isFreeAction_iff (G X : Type*) [Monoid G] [MulAction G X] :
    IsFreeAction G X ↔ ∀ ⦃g : G⦄ ⦃x : X⦄, g • x = x → g = 1 := Iff.rfl

/-- Under a free action, fixing any point forces the acting element to equal `1`. -/
theorem IsFreeAction.eq_one_of_smul_eq {G X : Type*} [Monoid G] [MulAction G X]
    (h : IsFreeAction G X) {g : G} {x : X} (hgx : g • x = x) : g = 1 := h hgx

/-- For a group action, `IsFreeAction G X` is equivalent to Mathlib's `IsCancelSMul G X`. -/
theorem isFreeAction_iff_isCancelSMul (G X : Type*) [Group G] [MulAction G X] :
    IsFreeAction G X ↔ IsCancelSMul G X := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  exact Iff.rfl

/-- Left translation of any group `G` on itself is a free action. -/
theorem isFreeAction_self (G : Type*) [Group G] : IsFreeAction G G :=
  fun g x h ↦ by simpa using congrArg (· * x⁻¹) h

/-- Left translation of `Multiplicative (ZMod 2)` on itself is a free action. -/
theorem isFreeAction_zmod2 : IsFreeAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
  isFreeAction_self (Multiplicative (ZMod 2))

/-- A monoid action of `G` on `X` is fixed-point-free if every point of `X` is moved by at least
one element of `G`. -/
def IsFixedPointFreeAction (G X : Type*) [Monoid G] [MulAction G X] : Prop :=
  ∀ x : X, ∃ g : G, g • x ≠ x

/-- Unfolding characterization of `IsFixedPointFreeAction`. -/
@[simp, grind =] theorem isFixedPointFreeAction_iff (G X : Type*) [Monoid G] [MulAction G X] :
    IsFixedPointFreeAction G X ↔ ∀ x : X, ∃ g : G, g • x ≠ x := Iff.rfl

/-- A monoid action of `G` on `X` is fixed-point-free if and only if
`MulAction.fixedPoints G X = ∅`. -/
theorem isFixedPointFreeAction_iff_fixedPoints_eq_empty (G X : Type*) [Monoid G] [MulAction G X] :
    IsFixedPointFreeAction G X ↔ MulAction.fixedPoints G X = ∅ := by
  rw [isFixedPointFreeAction_iff, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun x ↦ by rw [MulAction.mem_fixedPoints, not_forall]

/-- Every free action of a nontrivial monoid `G` on `X` is fixed-point-free. -/
theorem IsFreeAction.isFixedPointFreeAction {G X : Type*} [Monoid G] [Nontrivial G]
    [MulAction G X] (h : IsFreeAction G X) : IsFixedPointFreeAction G X := by
  intro x
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact ⟨g, fun hgx ↦ hg (h hgx)⟩

/-- Left translation of any nontrivial group `G` on itself is fixed-point-free. -/
theorem isFixedPointFreeAction_self (G : Type*) [Group G] [Nontrivial G] :
    IsFixedPointFreeAction G G := (isFreeAction_self G).isFixedPointFreeAction

/-- Left translation of `Multiplicative (ZMod 2)` on itself is fixed-point-free. -/
theorem isFixedPointFreeAction_zmod2_self :
    IsFixedPointFreeAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
  isFreeAction_zmod2.isFixedPointFreeAction

private lemma nontrivial_units_int : Nontrivial ℤˣ :=
  ⟨⟨1, -1, by decide⟩⟩

/-- The canonical action of `ℤˣ` on `ℤ` fixes `0 : ℤ`, hence is not fixed-point-free. -/
theorem not_isFixedPointFreeAction_units_int : ¬ IsFixedPointFreeAction ℤˣ ℤ := by
  rw [isFixedPointFreeAction_iff_fixedPoints_eq_empty]
  intro h
  have h0 : (0 : ℤ) ∈ MulAction.fixedPoints ℤˣ ℤ := fun u ↦ smul_zero u
  rw [h] at h0
  exact h0

/-- The canonical action of `ℤˣ` on `ℤ` fixes `0 : ℤ` under `-1`, hence is not free. -/
theorem not_isFreeAction_units_int : ¬ IsFreeAction ℤˣ ℤ :=
  have := nontrivial_units_int
  fun h ↦ not_isFixedPointFreeAction_units_int h.isFixedPointFreeAction

/-- Non-vacuity witness: there exist a nontrivial group and a nontrivial carrier on which the
group acts freely. -/
theorem exists_nontrivial_isFreeAction : ∃ (G X : Type) (_ : Group G) (_ : MulAction G X),
      Nontrivial G ∧ Nontrivial X ∧ IsFreeAction G X :=
  ⟨ℤˣ, ℤˣ, inferInstance, inferInstance, nontrivial_units_int, nontrivial_units_int,
    isFreeAction_self ℤˣ⟩

/-- Non-tautology witness: there exist a nontrivial group and a nontrivial carrier with a scalar
action that is not free. -/
theorem exists_nontrivial_not_isFreeAction : ∃ (G X : Type) (_ : Group G) (_ : MulAction G X),
      Nontrivial G ∧ Nontrivial X ∧ ¬ IsFreeAction G X :=
  ⟨ℤˣ, ℤ, inferInstance, inferInstance, nontrivial_units_int, inferInstance,
    not_isFreeAction_units_int⟩

/-- Non-vacuity witness: there exist a nontrivial group and a nontrivial carrier on which the
action is fixed-point-free. -/
theorem exists_nontrivial_isFixedPointFreeAction : ∃ (G X : Type) (_ : Group G) (_ : MulAction G X),
      Nontrivial G ∧ Nontrivial X ∧ IsFixedPointFreeAction G X :=
  have := nontrivial_units_int
  ⟨ℤˣ, ℤˣ, inferInstance, inferInstance, nontrivial_units_int, nontrivial_units_int,
    isFixedPointFreeAction_self ℤˣ⟩

/-- Non-tautology witness: there exist a nontrivial group and a nontrivial carrier on which the
action is not fixed-point-free. -/
theorem exists_nontrivial_not_isFixedPointFreeAction :
    ∃ (G X : Type) (_ : Group G) (_ : MulAction G X),
      Nontrivial G ∧ Nontrivial X ∧ ¬ IsFixedPointFreeAction G X :=
  ⟨ℤˣ, ℤ, inferInstance, inferInstance, nontrivial_units_int, inferInstance,
    not_isFixedPointFreeAction_units_int⟩
end Actions

/-! ### Bundled continuous equivariant maps -/
/-- A bundled continuous `G`-equivariant map between topological spaces `X` and `Y` equipped with
`G`-actions. -/
structure EquivariantMap (G X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] extends C(X, Y) where
  /-- Equivariance of the underlying continuous map with respect to scalar multiplication by `G`. -/
  map_smul' : ∀ (g : G) (x : X), toContinuousMap (g • x) = g • toContinuousMap x

namespace EquivariantMap

/-- The identity `G`-equivariant continuous map on `X`. -/
protected def id (G X : Type*) [TopologicalSpace X] [SMul G X] : EquivariantMap G X X where
  toContinuousMap := ContinuousMap.id X
  map_smul' _ _ := rfl

theorem id_def (G X : Type*) [TopologicalSpace X] [SMul G X] :
    EquivariantMap.id G X = ⟨ContinuousMap.id X, fun _ _ ↦ rfl⟩ := rfl

/-- The constant `G`-equivariant continuous map `X → Y` at a `G`-fixed point `y₀ : Y`. -/
def constOfFixed (G X : Type*) {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] (y₀ : Y) (hy₀ : ∀ g : G, g • y₀ = y₀) : EquivariantMap G X Y where
  toContinuousMap := ContinuousMap.const X y₀
  map_smul' g _ := (hy₀ g).symm

theorem constOfFixed_def (G X : Type*) {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] (y₀ : Y) (hy₀ : ∀ g : G, g • y₀ = y₀) :
    constOfFixed G X y₀ hy₀ = ⟨ContinuousMap.const X y₀, fun g _ ↦ (hy₀ g).symm⟩ := rfl

/-- The canonical `G`-equivariant continuous map out of an empty space `X`. -/
def ofIsEmpty (G X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] [IsEmpty X] : EquivariantMap G X Y where
  toContinuousMap := ⟨isEmptyElim, continuous_of_discreteTopology⟩
  map_smul' _ x := isEmptyElim x

theorem ofIsEmpty_def (G X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] [IsEmpty X] :
    ofIsEmpty G X Y = ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, fun _ x ↦ isEmptyElim x⟩ :=
  rfl

section Basic
variable {G X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]
  [SMul G X] [SMul G Y] [SMul G Z] [SMul G W]

/-- `EquivariantMap G X Y` coerces to functions `X → Y` via its underlying `ContinuousMap`. -/
instance instFunLike : FunLike (EquivariantMap G X Y) X Y where
  coe f := f.toContinuousMap
  coe_injective f₁ f₂ h := by
    cases f₁; cases f₂; congr
    exact DFunLike.coe_injective h

/-- Every `EquivariantMap` belongs to `ContinuousMapClass`. -/
instance instContinuousMapClass : ContinuousMapClass (EquivariantMap G X Y) X Y where
  map_continuous f := f.toContinuousMap.continuous

/-- Pointwise extensionality for `EquivariantMap`. -/
@[ext] theorem ext {f₁ f₂ : EquivariantMap G X Y} (h : ∀ x, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp, grind =]
theorem coe_toContinuousMap (f : EquivariantMap G X Y) : ⇑f.toContinuousMap = ⇑f := rfl

theorem toContinuousMap_apply (f : EquivariantMap G X Y) (x : X) : f.toContinuousMap x = f x := rfl

@[simp, grind =]
theorem mk_apply (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (x : X) :
    (⟨f, hf⟩ : EquivariantMap G X Y) x = f x := rfl

/-- Continuity of a bundled `EquivariantMap`. -/
protected theorem continuous (f : EquivariantMap G X Y) : Continuous f :=
  f.toContinuousMap.continuous

/-- `G`-equivariance of a bundled `EquivariantMap`. -/
@[simp, grind =]
theorem map_smul (f : EquivariantMap G X Y) (g : G) (x : X) : f (g • x) = g • f x :=
  f.map_smul' g x

@[simp, grind =] theorem id_apply (x : X) : EquivariantMap.id G X x = x := rfl

@[simp, grind =]
theorem toContinuousMap_id : (EquivariantMap.id G X).toContinuousMap = ContinuousMap.id X := rfl

/-- Composition of bundled `G`-equivariant continuous maps. -/
def comp (f₂ : EquivariantMap G Y Z) (f₁ : EquivariantMap G X Y) : EquivariantMap G X Z where
  toContinuousMap := f₂.toContinuousMap.comp f₁.toContinuousMap
  map_smul' g x := by
    change f₂ (f₁ (g • x)) = g • f₂ (f₁ x)
    rw [f₁.map_smul, f₂.map_smul]

theorem comp_def (f₂ : EquivariantMap G Y Z) (f₁ : EquivariantMap G X Y) :
    ⇑(f₂.comp f₁) = ⇑f₂ ∘ ⇑f₁ := rfl

@[simp, grind =]
theorem comp_apply (f₂ : EquivariantMap G Y Z) (f₁ : EquivariantMap G X Y) (x : X) :
    f₂.comp f₁ x = f₂ (f₁ x) := rfl

@[simp, grind =]
theorem toContinuousMap_comp (f₂ : EquivariantMap G Y Z) (f₁ : EquivariantMap G X Y) :
    (f₂.comp f₁).toContinuousMap = f₂.toContinuousMap.comp f₁.toContinuousMap := rfl

@[simp, grind =]
theorem comp_id (f : EquivariantMap G X Y) : f.comp (EquivariantMap.id G X) = f := by ext; rfl

@[simp, grind =]
theorem id_comp (f : EquivariantMap G X Y) : (EquivariantMap.id G Y).comp f = f := by ext; rfl

/-- Associativity of composition of `EquivariantMap`s. -/
theorem comp_assoc (f₃ : EquivariantMap G Z W) (f₂ : EquivariantMap G Y Z)
    (f₁ : EquivariantMap G X Y) : (f₃.comp f₂).comp f₁ = f₃.comp (f₂.comp f₁) := rfl

@[simp, grind =] theorem constOfFixed_apply (y₀ : Y) (hy₀ : ∀ g : G, g • y₀ = y₀) (x : X) :
    constOfFixed G X y₀ hy₀ x = y₀ := rfl

@[simp, grind =] theorem toContinuousMap_constOfFixed (y₀ : Y) (hy₀ : ∀ g : G, g • y₀ = y₀) :
    (constOfFixed G X y₀ hy₀).toContinuousMap = ContinuousMap.const X y₀ := rfl

/-- Precomposing a fixed-point constant `EquivariantMap` with any `EquivariantMap` yields the
fixed-point constant `EquivariantMap` on the new domain. -/
@[simp, grind =]
theorem constOfFixed_comp (y₀ : Z) (hy₀ : ∀ g : G, g • y₀ = y₀) (f : EquivariantMap G X Y) :
    (constOfFixed G Y y₀ hy₀).comp f = constOfFixed G X y₀ hy₀ := rfl

/-- Postcomposing a fixed-point constant `EquivariantMap` with an `EquivariantMap` `f` yields the
constant map at `f y₀`. -/
theorem comp_constOfFixed (f : EquivariantMap G Y Z) (y₀ : Y) (hy₀ : ∀ g : G, g • y₀ = y₀) :
    f.comp (constOfFixed G X y₀ hy₀) =
      constOfFixed G X (f y₀) (fun g ↦ by rw [← f.map_smul, hy₀]) := rfl

/-- Out of an empty topological space `X`, there is at most one `EquivariantMap G X Y`. -/
instance instSubsingletonOfIsEmpty [IsEmpty X] : Subsingleton (EquivariantMap G X Y) :=
  ⟨fun _ _ ↦ ext fun x ↦ isEmptyElim x⟩
end Basic

section RestrictSubgroup
variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- Restricting the acting group of a bundled `G`-equivariant map to a subgroup `H : Subgroup G`. -/
def restrictSubgroup (f : EquivariantMap G X Y) (H : Subgroup G) : EquivariantMap H X Y where
  toContinuousMap := f.toContinuousMap
  map_smul' h x := f.map_smul (h : G) x

theorem restrictSubgroup_def (f : EquivariantMap G X Y) (H : Subgroup G) :
    f.restrictSubgroup H = ⟨f.toContinuousMap, fun h x ↦ f.map_smul (h : G) x⟩ := rfl

@[simp, grind =]
theorem restrictSubgroup_apply (f : EquivariantMap G X Y) (H : Subgroup G) (x : X) :
    f.restrictSubgroup H x = f x := rfl

@[simp, grind =]
theorem toContinuousMap_restrictSubgroup (f : EquivariantMap G X Y) (H : Subgroup G) :
    (f.restrictSubgroup H).toContinuousMap = f.toContinuousMap := rfl

@[simp, grind =] theorem restrictSubgroup_id (H : Subgroup G) :
    (EquivariantMap.id G X).restrictSubgroup H = EquivariantMap.id H X := rfl

/-- Subgroup restriction commutes with composition of `EquivariantMap`s. -/
@[simp, grind =]
theorem restrictSubgroup_comp (f₂ : EquivariantMap G Y Z) (f₁ : EquivariantMap G X Y)
    (H : Subgroup G) :
    (f₂.comp f₁).restrictSubgroup H = (f₂.restrictSubgroup H).comp (f₁.restrictSubgroup H) := rfl

@[simp, grind =]
theorem restrictSubgroup_constOfFixed (y₀ : Y) (hy₀ : ∀ g : G, g • y₀ = y₀) (H : Subgroup G) :
    (constOfFixed G X y₀ hy₀).restrictSubgroup H =
      constOfFixed H X y₀ (fun h ↦ hy₀ (h : G)) := rfl
end RestrictSubgroup
end EquivariantMap

section AlgebraicActionPullback
variable {G X Y : Type*} [Monoid G] [MulAction G X] [MulAction G Y]

/-- Freeness of a monoid action pulls back along any `G`-equivariant function `f : X → Y`. -/
theorem IsFreeAction.of_map_smul {f : X → Y} (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hY : IsFreeAction G Y) : IsFreeAction G X := by
  intro g x hgx
  apply hY (x := f x)
  rw [← hf, hgx]

/-- Fixed-point-freeness of a monoid action pulls back along any `G`-equivariant function
`f : X → Y`. -/
theorem IsFixedPointFreeAction.of_map_smul {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (hY : IsFixedPointFreeAction G Y) :
    IsFixedPointFreeAction G X := by
  intro x
  obtain ⟨g, hg⟩ := hY (f x)
  exact ⟨g, fun hgx ↦ hg ((hf g x).symm.trans (congrArg f hgx))⟩
end AlgebraicActionPullback

section ActionPullback
variable {G X Y : Type*} [Monoid G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y]

/-- Freeness of a monoid action pulls back along any `G`-equivariant continuous map `X → Y`. -/
theorem IsFreeAction.of_equivariantMap (f : EquivariantMap G X Y) (hY : IsFreeAction G Y) :
    IsFreeAction G X :=
  hY.of_map_smul f.map_smul

/-- Fixed-point-freeness of a monoid action pulls back along any `G`-equivariant continuous map
`X → Y`. -/
theorem IsFixedPointFreeAction.of_equivariantMap (f : EquivariantMap G X Y)
    (hY : IsFixedPointFreeAction G Y) : IsFixedPointFreeAction G X :=
  hY.of_map_smul f.map_smul
end ActionPullback

/-! ### Bundled equivariant homeomorphisms -/
/-- A bundled `G`-equivariant homeomorphism between topological `G`-spaces `X` and `Y`. -/
structure EquivariantHomeomorph (G X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] extends X ≃ₜ Y where
  /-- Equivariance of the underlying homeomorphism with respect to scalar multiplication by `G`. -/
  map_smul' : ∀ (g : G) (x : X), toHomeomorph (g • x) = g • toHomeomorph x

namespace EquivariantHomeomorph

/-- The identity `EquivariantHomeomorph` on `X`. -/
protected def refl (G X : Type*) [TopologicalSpace X] [SMul G X] : EquivariantHomeomorph G X X where
  toHomeomorph := Homeomorph.refl X
  map_smul' _ _ := rfl

theorem refl_def (G X : Type*) [TopologicalSpace X] [SMul G X] :
    EquivariantHomeomorph.refl G X = ⟨Homeomorph.refl X, fun _ _ ↦ rfl⟩ := rfl

section Basic
variable {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [SMul G X] [SMul G Y] [SMul G Z]

/-- `EquivariantHomeomorph G X Y` is an `EquivLike` between `X` and `Y`. -/
instance instEquivLike : EquivLike (EquivariantHomeomorph G X Y) X Y where
  coe e := e.toHomeomorph
  inv e := e.toHomeomorph.symm
  left_inv e := e.toHomeomorph.left_inv
  right_inv e := e.toHomeomorph.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr
    exact DFunLike.coe_injective h

/-- Every `EquivariantHomeomorph` belongs to `ContinuousMapClass`. -/
instance instContinuousMapClass : ContinuousMapClass (EquivariantHomeomorph G X Y) X Y where
  map_continuous e := e.toHomeomorph.continuous

/-- Pointwise extensionality for `EquivariantHomeomorph`. -/
@[ext] theorem ext {e₁ e₂ : EquivariantHomeomorph G X Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem coe_toHomeomorph (e : EquivariantHomeomorph G X Y) : ⇑e.toHomeomorph = ⇑e := rfl

theorem toHomeomorph_apply (e : EquivariantHomeomorph G X Y) (x : X) : e.toHomeomorph x = e x := rfl

@[simp, grind =]
theorem mk_apply (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) (x : X) :
    (⟨e, he⟩ : EquivariantHomeomorph G X Y) x = e x := rfl

/-- Continuity of an `EquivariantHomeomorph`. -/
protected theorem continuous (e : EquivariantHomeomorph G X Y) : Continuous e :=
  e.toHomeomorph.continuous

/-- `G`-equivariance of an `EquivariantHomeomorph`. -/
@[simp, grind =]
theorem map_smul (e : EquivariantHomeomorph G X Y) (g : G) (x : X) : e (g • x) = g • e x :=
  e.map_smul' g x

/-- Viewing an `EquivariantHomeomorph` as a bundled `EquivariantMap`. -/
def toEquivariantMap (e : EquivariantHomeomorph G X Y) : EquivariantMap G X Y where
  toContinuousMap := ⟨e.toHomeomorph, e.toHomeomorph.continuous⟩
  map_smul' := e.map_smul'

theorem toEquivariantMap_def (e : EquivariantHomeomorph G X Y) :
    e.toEquivariantMap = ⟨⟨e.toHomeomorph, e.toHomeomorph.continuous⟩, e.map_smul'⟩ := rfl

@[simp, grind =]
theorem coe_toEquivariantMap (e : EquivariantHomeomorph G X Y) : ⇑e.toEquivariantMap = ⇑e := rfl

theorem toEquivariantMap_apply (e : EquivariantHomeomorph G X Y) (x : X) :
    e.toEquivariantMap x = e x := rfl

@[simp, grind =] theorem refl_apply (x : X) : EquivariantHomeomorph.refl G X x = x := rfl

@[simp, grind =] theorem toEquivariantMap_refl :
    (EquivariantHomeomorph.refl G X).toEquivariantMap = EquivariantMap.id G X := rfl

/-- Inverse of an `EquivariantHomeomorph`, whose `G`-equivariance follows from bijectivity. -/
def symm (e : EquivariantHomeomorph G X Y) : EquivariantHomeomorph G Y X where
  toHomeomorph := e.toHomeomorph.symm
  map_smul' g y := by
    change e.toHomeomorph.symm (g • y) = g • e.toHomeomorph.symm y
    conv_lhs => rw [← e.toHomeomorph.apply_symm_apply y]
    rw [← e.map_smul' g (e.toHomeomorph.symm y), e.toHomeomorph.symm_apply_apply]

theorem symm_def (e : EquivariantHomeomorph G X Y) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := rfl

@[simp, grind =] theorem coe_toHomeomorph_symm (e : EquivariantHomeomorph G X Y) :
    ⇑e.toHomeomorph.symm = ⇑e.symm := rfl

@[simp, grind =] theorem symm_symm (e : EquivariantHomeomorph G X Y) : e.symm.symm = e := rfl

@[simp, grind =]
theorem symm_apply_apply (e : EquivariantHomeomorph G X Y) (x : X) : e.symm (e x) = x :=
  e.toHomeomorph.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply (e : EquivariantHomeomorph G X Y) (y : Y) : e (e.symm y) = y :=
  e.toHomeomorph.apply_symm_apply y

@[simp, grind =] theorem toEquivariantMap_comp_symm (e : EquivariantHomeomorph G X Y) :
    e.toEquivariantMap.comp e.symm.toEquivariantMap = EquivariantMap.id G Y := by ext; simp

@[simp, grind =] theorem symm_toEquivariantMap_comp (e : EquivariantHomeomorph G X Y) :
    e.symm.toEquivariantMap.comp e.toEquivariantMap = EquivariantMap.id G X := by ext; simp

/-- Diagrammatic composition of `EquivariantHomeomorph`s (`X ≃ₜ_G Y` followed by `Y ≃ₜ_G Z`). -/
def trans (e₁ : EquivariantHomeomorph G X Y) (e₂ : EquivariantHomeomorph G Y Z) :
    EquivariantHomeomorph G X Z where
  toHomeomorph := e₁.toHomeomorph.trans e₂.toHomeomorph
  map_smul' g x := by
    change e₂ (e₁ (g • x)) = g • e₂ (e₁ x)
    rw [e₁.map_smul, e₂.map_smul]

theorem trans_def (e₁ : EquivariantHomeomorph G X Y) (e₂ : EquivariantHomeomorph G Y Z) :
    (e₁.trans e₂).toHomeomorph = e₁.toHomeomorph.trans e₂.toHomeomorph := rfl

@[simp, grind =]
theorem trans_apply (e₁ : EquivariantHomeomorph G X Y) (e₂ : EquivariantHomeomorph G Y Z) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp, grind =] theorem refl_trans (e : EquivariantHomeomorph G X Y) :
    (EquivariantHomeomorph.refl G X).trans e = e := by ext; rfl

@[simp, grind =] theorem trans_refl (e : EquivariantHomeomorph G X Y) :
    e.trans (EquivariantHomeomorph.refl G Y) = e := by ext; rfl

@[simp, grind =]
theorem symm_trans (e₁ : EquivariantHomeomorph G X Y) (e₂ : EquivariantHomeomorph G Y Z) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := rfl

@[simp, grind =] theorem toEquivariantMap_trans (e₁ : EquivariantHomeomorph G X Y)
    (e₂ : EquivariantHomeomorph G Y Z) :
    (e₁.trans e₂).toEquivariantMap = e₂.toEquivariantMap.comp e₁.toEquivariantMap := rfl
end Basic
end EquivariantHomeomorph

/-! ### Equivariant homotopies and homotopy classes -/
/-- A bundled `G`-equivariant homotopy between `f₀, f₁ : EquivariantMap G X Y`, i.e., a continuous
homotopy `F : I × X → Y` from `f₀` to `f₁` that is `G`-equivariant at every time `t ∈ I`. -/
structure EquivariantHomotopy {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] (f₀ f₁ : EquivariantMap G X Y)
    extends ContinuousMap.Homotopy f₀.toContinuousMap f₁.toContinuousMap where
  /-- Slicewise `G`-equivariance of the homotopy at every `t : unitInterval`. -/
  prop' : ∀ (t : unitInterval) (g : G) (x : X), toHomotopy (t, g • x) = g • toHomotopy (t, x)

namespace EquivariantHomotopy
section Basic
variable {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [SMul G X] [SMul G Y] [SMul G Z]

/-- `EquivariantHomotopy f₀ f₁` coerces to functions `unitInterval × X → Y`. -/
instance instFunLike {f₀ f₁ : EquivariantMap G X Y} :
    FunLike (EquivariantHomotopy f₀ f₁) (unitInterval × X) Y where
  coe F := ⇑F.toHomotopy
  coe_injective
  | ⟨⟨⟨_, _⟩, _, _⟩, _⟩, ⟨⟨⟨_, _⟩, _, _⟩, _⟩, rfl => rfl

/-- `EquivariantHomotopy f₀ f₁` is an instance of `ContinuousMap.HomotopyLike`. -/
instance instHomotopyLike {f₀ f₁ : EquivariantMap G X Y} :
    ContinuousMap.HomotopyLike (EquivariantHomotopy f₀ f₁)
      f₀.toContinuousMap f₁.toContinuousMap where
  map_continuous F := F.continuous_toFun
  map_zero_left F := F.map_zero_left
  map_one_left F := F.map_one_left

/-- Pointwise extensionality for `EquivariantHomotopy`. -/
@[ext] theorem ext {f₀ f₁ : EquivariantMap G X Y} {F₁ F₂ : EquivariantHomotopy f₀ f₁}
    (h : ∀ p, F₁ p = F₂ p) : F₁ = F₂ := DFunLike.ext F₁ F₂ h

@[simp, grind =]
theorem coe_toHomotopy {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁) :
    ⇑F.toHomotopy = ⇑F := rfl

/-- Coercing the underlying `ContinuousMap` of an `EquivariantHomotopy` agrees with coercing the
homotopy directly. -/
theorem coe_toContinuousMap {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁) :
    ⇑F.toContinuousMap = ⇑F := rfl

/-- Joint continuity of `F : EquivariantHomotopy f₀ f₁` on `unitInterval × X`. -/
protected theorem continuous {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁) :
    Continuous F := F.continuous_toFun

@[simp, grind =]
theorem apply_zero {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁) (x : X) :
    F (0, x) = f₀ x := F.map_zero_left x

@[simp, grind =]
theorem apply_one {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁) (x : X) :
    F (1, x) = f₁ x := F.map_one_left x

/-- Slicewise `G`-equivariance of `F : EquivariantHomotopy f₀ f₁`. -/
@[simp, grind =] theorem map_smul {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁)
    (t : unitInterval) (g : G) (x : X) : F (t, g • x) = g • F (t, x) := F.prop' t g x

/-- Constant `G`-equivariant homotopy from `f` to `f`. -/
def refl (f : EquivariantMap G X Y) : EquivariantHomotopy f f where
  toHomotopy := ContinuousMap.Homotopy.refl f.toContinuousMap
  prop' _ g x := f.map_smul g x

@[simp, grind =]
theorem refl_apply (f : EquivariantMap G X Y) (p : unitInterval × X) : refl f p = f p.2 := rfl

/-- Time-reversed `G`-equivariant homotopy from `f₁` to `f₀`. -/
def symm {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁) :
    EquivariantHomotopy f₁ f₀ where
  toHomotopy := F.toHomotopy.symm
  prop' t g x := F.prop' (unitInterval.symm t) g x

@[simp, grind =] theorem symm_apply {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁)
    (p : unitInterval × X) : F.symm p = F (unitInterval.symm p.1, p.2) := rfl

@[simp, grind =] theorem symm_symm {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁) :
    F.symm.symm = F := by ext; simp

/-- Concatenation of `G`-equivariant homotopies `F₁ : f₀ ~ f₁` and `F₂ : f₁ ~ f₂`. -/
noncomputable def trans {f₀ f₁ f₂ : EquivariantMap G X Y} (F₁ : EquivariantHomotopy f₀ f₁)
    (F₂ : EquivariantHomotopy f₁ f₂) : EquivariantHomotopy f₀ f₂ where
  toHomotopy := F₁.toHomotopy.trans F₂.toHomotopy
  prop' t g x := by
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact F₁.prop' _ g x
    · exact F₂.prop' _ g x

/-- Postcomposition of an `EquivariantHomotopy` `F : f₀ ~ f₁` with `g : EquivariantMap G Y Z`
on the left, yielding `g.comp f₀ ~ g.comp f₁`. -/
def compLeft {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁)
    (g : EquivariantMap G Y Z) : EquivariantHomotopy (g.comp f₀) (g.comp f₁) where
  toHomotopy := (ContinuousMap.Homotopy.refl g.toContinuousMap).comp F.toHomotopy
  prop' t h x := by
    change g (F (t, h • x)) = h • g (F (t, x))
    rw [F.map_smul, g.map_smul]

@[simp, grind =]
theorem compLeft_apply {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁)
    (g : EquivariantMap G Y Z) (p : unitInterval × X) : F.compLeft g p = g (F p) := rfl

/-- Precomposition of an `EquivariantHomotopy` `F : f₀ ~ f₁` with `g : EquivariantMap G X Y`
on the right, yielding `f₀.comp g ~ f₁.comp g`. -/
def compRight {f₀ f₁ : EquivariantMap G Y Z} (F : EquivariantHomotopy f₀ f₁)
    (g : EquivariantMap G X Y) : EquivariantHomotopy (f₀.comp g) (f₁.comp g) where
  toHomotopy := F.toHomotopy.compContinuousMap g.toContinuousMap
  prop' t h x := by
    change F (t, g (h • x)) = h • F (t, g x)
    rw [g.map_smul, F.map_smul]

@[simp, grind =]
theorem compRight_apply {f₀ f₁ : EquivariantMap G Y Z} (F : EquivariantHomotopy f₀ f₁)
    (g : EquivariantMap G X Y) (p : unitInterval × X) : F.compRight g p = F (p.1, g p.2) := rfl
end Basic

section RestrictSubgroup
variable {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y]

/-- Restricting the acting group of an `EquivariantHomotopy` to a subgroup `H : Subgroup G`. -/
def restrictSubgroup {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁)
    (H : Subgroup G) : EquivariantHomotopy (f₀.restrictSubgroup H) (f₁.restrictSubgroup H) where
  toHomotopy := F.toHomotopy
  prop' t h x := F.prop' t (h : G) x

@[simp, grind =]
theorem restrictSubgroup_apply {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁)
    (H : Subgroup G) (p : unitInterval × X) : F.restrictSubgroup H p = F p := rfl
end RestrictSubgroup

section ContractionBridge
variable {G X : Type*} [Monoid G] [TopologicalSpace X] [MulAction G X]

/-- Bundling an unbundled `G`-equivariant contraction `H : id ~ const X x₀` into an
`EquivariantHomotopy` from `EquivariantMap.id G X` to `EquivariantMap.constOfFixed`, using
`ContinuousMap.Homotopy.mem_fixedPoints_of_map_smul` to deduce that `x₀` is fixed by `G`. -/
def ofContraction {x₀ : X}
    (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀))
    (hH : ∀ (s : unitInterval) (g : G) (y : X), H (s, g • y) = g • H (s, y)) :
    EquivariantHomotopy (EquivariantMap.id G X)
      (EquivariantMap.constOfFixed G X x₀ (H.mem_fixedPoints_of_map_smul hH)) where
  toHomotopy := H
  prop' := hH

@[simp, grind =] theorem ofContraction_apply {x₀ : X}
    (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀))
    (hH : ∀ (s : unitInterval) (g : G) (y : X), H (s, g • y) = g • H (s, y))
    (p : unitInterval × X) : ofContraction H hH p = H p := rfl
end ContractionBridge
end EquivariantHomotopy

/-- A fixed-point-free topological monoid action admits no slicewise equivariant contraction to a
point. -/
theorem IsFixedPointFreeAction.not_exists_contraction_of_map_smul {G X : Type*} [Monoid G]
    [TopologicalSpace X] [MulAction G X] (hX : IsFixedPointFreeAction G X) (x₀ : X)
    (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀))
    (hH : ∀ (s : unitInterval) (g : G) (y : X), H (s, g • y) = g • H (s, y)) : False := by
  have hmem : x₀ ∈ MulAction.fixedPoints G X := H.mem_fixedPoints_of_map_smul hH
  rw [(isFixedPointFreeAction_iff_fixedPoints_eq_empty G X).mp hX] at hmem
  exact hmem

/-- Two `G`-equivariant maps `f₀, f₁ : EquivariantMap G X Y` are `G`-equivariantly homotopic if
there exists an `EquivariantHomotopy f₀ f₁`. -/
def EquivariantHomotopic {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] (f₀ f₁ : EquivariantMap G X Y) : Prop :=
  Nonempty (EquivariantHomotopy f₀ f₁)

theorem equivariantHomotopic_def {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] (f₀ f₁ : EquivariantMap G X Y) :
    EquivariantHomotopic f₀ f₁ = Nonempty (EquivariantHomotopy f₀ f₁) := rfl

namespace EquivariantHomotopic
section Basic
variable {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [SMul G X] [SMul G Y] [SMul G Z]

/-- Reflexivity of `EquivariantHomotopic`. -/
@[refl] theorem refl (f : EquivariantMap G X Y) : EquivariantHomotopic f f :=
  ⟨EquivariantHomotopy.refl f⟩

/-- Symmetry of `EquivariantHomotopic`. -/
@[symm] theorem symm {f₀ f₁ : EquivariantMap G X Y} (h : EquivariantHomotopic f₀ f₁) :
    EquivariantHomotopic f₁ f₀ := h.map EquivariantHomotopy.symm

/-- Transitivity of `EquivariantHomotopic`. -/
@[trans] theorem trans {f₀ f₁ f₂ : EquivariantMap G X Y} (h₁ : EquivariantHomotopic f₀ f₁)
    (h₂ : EquivariantHomotopic f₁ f₂) : EquivariantHomotopic f₀ f₂ :=
  h₁.map2 EquivariantHomotopy.trans h₂

/-- Postcomposition of `EquivariantHomotopic` with `g : EquivariantMap G Y Z` on the left. -/
theorem comp_left {f₀ f₁ : EquivariantMap G X Y} (h : EquivariantHomotopic f₀ f₁)
    (g : EquivariantMap G Y Z) : EquivariantHomotopic (g.comp f₀) (g.comp f₁) :=
  h.map (·.compLeft g)

/-- Precomposition of `EquivariantHomotopic` with `g : EquivariantMap G X Y` on the right. -/
theorem comp_right {f₀ f₁ : EquivariantMap G Y Z} (h : EquivariantHomotopic f₀ f₁)
    (g : EquivariantMap G X Y) : EquivariantHomotopic (f₀.comp g) (f₁.comp g) :=
  h.map (·.compRight g)

/-- Forgetting equivariance sends `EquivariantHomotopic` to `ContinuousMap.Homotopic`. -/
theorem toHomotopic {f₀ f₁ : EquivariantMap G X Y} (h : EquivariantHomotopic f₀ f₁) :
    ContinuousMap.Homotopic f₀.toContinuousMap f₁.toContinuousMap := h.map (·.toHomotopy)
end Basic

/-- `EquivariantHomotopic` is an equivalence relation on `EquivariantMap G X Y`. -/
theorem equivalence (G X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] : Equivalence (@EquivariantHomotopic G X Y _ _ _ _) :=
  ⟨refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Restricting the acting group to a subgroup `H : Subgroup G` preserves `EquivariantHomotopic`. -/
theorem restrictSubgroup {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] {f₀ f₁ : EquivariantMap G X Y}
    (h : EquivariantHomotopic f₀ f₁) (H : Subgroup G) :
    EquivariantHomotopic (f₀.restrictSubgroup H) (f₁.restrictSubgroup H) :=
  h.map (·.restrictSubgroup H)
end EquivariantHomotopic

/-- Setoid on `EquivariantMap G X Y` induced by `EquivariantHomotopic`. -/
def EquivariantMap.homotopicSetoid (G X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] : Setoid (EquivariantMap G X Y) where
  r := EquivariantHomotopic
  iseqv := EquivariantHomotopic.equivalence G X Y

/-- The quotient `[X, Y]^G` of bundled `G`-equivariant continuous maps `X → Y` modulo
`G`-equivariant homotopy. -/
def EquivariantHomotopyClasses (G X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] : Type _ := Quotient (EquivariantMap.homotopicSetoid G X Y)

namespace EquivariantHomotopyClasses
section Basic
variable {G X X' Y Y' Z : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Z]
  [SMul G X] [SMul G X'] [SMul G Y] [SMul G Y'] [SMul G Z]

/-- The `G`-equivariant homotopy class `[f] ∈ [X, Y]^G` of `f : EquivariantMap G X Y`. -/
def mk (f : EquivariantMap G X Y) : EquivariantHomotopyClasses G X Y :=
  Quotient.mk (EquivariantMap.homotopicSetoid G X Y) f

/-- Quotient induction principle for `EquivariantHomotopyClasses`. -/
theorem ind {motive : EquivariantHomotopyClasses G X Y → Prop}
    (h : ∀ f : EquivariantMap G X Y, motive (mk f)) (c : EquivariantHomotopyClasses G X Y) :
    motive c := Quotient.ind h c

/-- Two `EquivariantMap`s represent the same `EquivariantHomotopyClasses` element if and only if
they are `EquivariantHomotopic`. -/
@[simp, grind =] theorem mk_eq_mk_iff {f₀ f₁ : EquivariantMap G X Y} :
    mk f₀ = mk f₁ ↔ EquivariantHomotopic f₀ f₁ := Quotient.eq

/-- Precomposition `[Y, Z]^G → [X, Z]^G` along `f : EquivariantMap G X Y`. -/
def precomp (f : EquivariantMap G X Y) (c : EquivariantHomotopyClasses G Y Z) :
    EquivariantHomotopyClasses G X Z :=
  Quotient.map' (s₁ := EquivariantMap.homotopicSetoid G Y Z)
    (s₂ := EquivariantMap.homotopicSetoid G X Z)
    (fun g : EquivariantMap G Y Z ↦ g.comp f)
    (fun _ _ h ↦ EquivariantHomotopic.comp_right h f) c

@[simp, grind =] theorem precomp_mk (f : EquivariantMap G X Y) (g : EquivariantMap G Y Z) :
    precomp f (mk g) = mk (g.comp f) := rfl

@[simp, grind =] theorem precomp_id (c : EquivariantHomotopyClasses G X Y) :
    precomp (EquivariantMap.id G X) c = c := by
  induction c using ind with | h f => simp

/-- Contravariant functoriality of `EquivariantHomotopyClasses.precomp` under composition of
`EquivariantMap`s. -/
theorem precomp_comp (f₂ : EquivariantMap G Y Z) (f₁ : EquivariantMap G X Y)
    (c : EquivariantHomotopyClasses G Z Y') :
    precomp (f₂.comp f₁) c = precomp f₁ (precomp f₂ c) := by
  induction c using ind with | h g => rfl

/-- Postcomposition `[X, Y]^G → [X, Z]^G` along `g : EquivariantMap G Y Z`. -/
def postcomp (g : EquivariantMap G Y Z) (c : EquivariantHomotopyClasses G X Y) :
    EquivariantHomotopyClasses G X Z :=
  Quotient.map' (s₁ := EquivariantMap.homotopicSetoid G X Y)
    (s₂ := EquivariantMap.homotopicSetoid G X Z)
    (fun f : EquivariantMap G X Y ↦ g.comp f)
    (fun _ _ h ↦ EquivariantHomotopic.comp_left h g) c

@[simp, grind =] theorem postcomp_mk (g : EquivariantMap G Y Z) (f : EquivariantMap G X Y) :
    postcomp g (mk f) = mk (g.comp f) := rfl

@[simp, grind =] theorem postcomp_id (c : EquivariantHomotopyClasses G X Y) :
    postcomp (EquivariantMap.id G Y) c = c := by
  induction c using ind with | h f => simp

/-- Covariant functoriality of `EquivariantHomotopyClasses.postcomp` under composition of
`EquivariantMap`s. -/
theorem postcomp_comp (g₂ : EquivariantMap G Y Z) (g₁ : EquivariantMap G X Y)
    (c : EquivariantHomotopyClasses G X' X) :
    postcomp (g₂.comp g₁) c = postcomp g₂ (postcomp g₁ c) := by
  induction c using ind with | h f => rfl

/-- Postcomposition and precomposition on `EquivariantHomotopyClasses` commute. -/
theorem postcomp_precomp (g : EquivariantMap G Y Z) (f : EquivariantMap G X X')
    (c : EquivariantHomotopyClasses G X' Y) :
    postcomp g (precomp f c) = precomp f (postcomp g c) := by
  induction c using ind with | h k => rfl

/-- Bijection `[X, Y]^G ≃ [X', Y]^G` induced by an `EquivariantHomeomorph` `e : X ≃ₜ_G X'`. -/
def equivOfHomeomorphLeft (e : EquivariantHomeomorph G X X') :
    EquivariantHomotopyClasses G X Y ≃ EquivariantHomotopyClasses G X' Y where
  toFun := precomp e.symm.toEquivariantMap
  invFun := precomp e.toEquivariantMap
  left_inv c := by rw [← precomp_comp, e.symm_toEquivariantMap_comp, precomp_id]
  right_inv c := by rw [← precomp_comp, e.toEquivariantMap_comp_symm, precomp_id]

@[simp, grind =] theorem equivOfHomeomorphLeft_apply (e : EquivariantHomeomorph G X X')
    (c : EquivariantHomotopyClasses G X Y) :
    equivOfHomeomorphLeft (Y := Y) e c = precomp e.symm.toEquivariantMap c := rfl

@[simp, grind =] theorem equivOfHomeomorphLeft_symm_apply (e : EquivariantHomeomorph G X X')
    (c : EquivariantHomotopyClasses G X' Y) :
    (equivOfHomeomorphLeft (Y := Y) e).symm c = precomp e.toEquivariantMap c := rfl

/-- Bijection `[X, Y]^G ≃ [X, Y']^G` induced by an `EquivariantHomeomorph` `e : Y ≃ₜ_G Y'`. -/
def equivOfHomeomorphRight (e : EquivariantHomeomorph G Y Y') :
    EquivariantHomotopyClasses G X Y ≃ EquivariantHomotopyClasses G X Y' where
  toFun := postcomp e.toEquivariantMap
  invFun := postcomp e.symm.toEquivariantMap
  left_inv c := by rw [← postcomp_comp, e.symm_toEquivariantMap_comp, postcomp_id]
  right_inv c := by rw [← postcomp_comp, e.toEquivariantMap_comp_symm, postcomp_id]

@[simp, grind =] theorem equivOfHomeomorphRight_apply (e : EquivariantHomeomorph G Y Y')
    (c : EquivariantHomotopyClasses G X Y) :
    equivOfHomeomorphRight (X := X) e c = postcomp e.toEquivariantMap c := rfl

@[simp, grind =] theorem equivOfHomeomorphRight_symm_apply (e : EquivariantHomeomorph G Y Y')
    (c : EquivariantHomotopyClasses G X Y') :
    (equivOfHomeomorphRight (X := X) e).symm c = postcomp e.symm.toEquivariantMap c := rfl

/-- An equivariant homotopy class `c ∈ [X, Y]^G` is constant if it is represented by
`EquivariantMap.constOfFixed` at some `G`-fixed point `y₀ : Y`. -/
def IsConstantClass (c : EquivariantHomotopyClasses G X Y) : Prop :=
  ∃ (y₀ : Y) (hy₀ : ∀ g : G, g • y₀ = y₀),
    c = mk (EquivariantMap.constOfFixed G X y₀ hy₀)

/-- Characterization of `EquivariantHomotopyClasses.IsConstantClass`. -/
theorem isConstantClass_iff (c : EquivariantHomotopyClasses G X Y) : c.IsConstantClass ↔
      ∃ (y₀ : Y) (hy₀ : ∀ g : G, g • y₀ = y₀),
        c = mk (EquivariantMap.constOfFixed G X y₀ hy₀) := Iff.rfl

/-- The homotopy class of `EquivariantMap.constOfFixed G X y₀ hy₀` satisfies `IsConstantClass`. -/
@[simp] theorem isConstantClass_constOfFixed (y₀ : Y) (hy₀ : ∀ g : G, g • y₀ = y₀) :
    IsConstantClass (mk (EquivariantMap.constOfFixed G X y₀ hy₀)) :=
  ⟨y₀, hy₀, rfl⟩

/-- Precomposition preserves constant equivariant homotopy classes. -/
theorem IsConstantClass.precomp {c : EquivariantHomotopyClasses G Y Z} (hc : c.IsConstantClass)
    (f : EquivariantMap G X Y) : (precomp f c).IsConstantClass := by
  rcases hc with ⟨z₀, hz₀, rfl⟩
  exact ⟨z₀, hz₀, rfl⟩

/-- Postcomposition preserves constant equivariant homotopy classes. -/
theorem IsConstantClass.postcomp {c : EquivariantHomotopyClasses G X Y} (hc : c.IsConstantClass)
    (g : EquivariantMap G Y Z) : (postcomp g c).IsConstantClass := by
  rcases hc with ⟨y₀, hy₀, rfl⟩
  exact ⟨g y₀, fun h ↦ by rw [← g.map_smul, hy₀], rfl⟩
end Basic

section RestrictSubgroup
variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- Subgroup-restriction map `[X, Y]^G → [X, Y]^H` for `H : Subgroup G`. -/
def restrictSubgroup (H : Subgroup G) (c : EquivariantHomotopyClasses G X Y) :
    EquivariantHomotopyClasses H X Y :=
  Quotient.map' (s₁ := EquivariantMap.homotopicSetoid G X Y)
    (s₂ := EquivariantMap.homotopicSetoid H X Y)
    (fun f : EquivariantMap G X Y ↦ f.restrictSubgroup H)
    (fun _ _ h ↦ EquivariantHomotopic.restrictSubgroup h H) c

@[simp, grind =] theorem restrictSubgroup_mk (H : Subgroup G) (f : EquivariantMap G X Y) :
    restrictSubgroup H (mk f) = mk (f.restrictSubgroup H) := rfl

/-- Subgroup restriction on `EquivariantHomotopyClasses` commutes with `precomp`. -/
theorem restrictSubgroup_precomp (H : Subgroup G) (f : EquivariantMap G X Y)
    (c : EquivariantHomotopyClasses G Y Z) :
    restrictSubgroup H (precomp f c) = precomp (f.restrictSubgroup H) (restrictSubgroup H c) := by
  induction c using ind with | h g => rfl

/-- Subgroup restriction on `EquivariantHomotopyClasses` commutes with `postcomp`. -/
theorem restrictSubgroup_postcomp (H : Subgroup G) (g : EquivariantMap G Y Z)
    (c : EquivariantHomotopyClasses G X Y) :
    restrictSubgroup H (postcomp g c) = postcomp (g.restrictSubgroup H) (restrictSubgroup H c) := by
  induction c using ind with | h f => rfl
end RestrictSubgroup
end EquivariantHomotopyClasses

/-! ### Subgroup-restriction constant-hit predicate -/
section RestrictionHitsConstant

/-- `RestrictionHitsConstant G H X Y` holds when the subgroup restriction map
`[X, Y]^G → [X, Y]^H` hits at least one constant `H`-equivariant homotopy class. -/
def RestrictionHitsConstant (G : Type*) [Group G] (H : Subgroup G) (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] : Prop :=
  ∃ c : EquivariantHomotopyClasses G X Y,
    (EquivariantHomotopyClasses.restrictSubgroup H c).IsConstantClass

/-- Definitional characterization of `RestrictionHitsConstant` via `EquivariantHomotopyClasses`. -/
theorem restrictionHitsConstant_iff (G : Type*) [Group G] (H : Subgroup G) (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] :
    RestrictionHitsConstant G H X Y ↔
      ∃ c : EquivariantHomotopyClasses G X Y,
        (EquivariantHomotopyClasses.restrictSubgroup H c).IsConstantClass := Iff.rfl

/-- Concrete representative characterization of `RestrictionHitsConstant`: there exist a
`G`-equivariant continuous map `f : EquivariantMap G X Y` and an `H`-fixed point `y₀ : Y` such that
`f.restrictSubgroup H` is `H`-equivariantly homotopic to the constant map at `y₀`. -/
theorem restrictionHitsConstant_iff_exists_equivariantMap {G : Type*} [Group G]
    {H : Subgroup G} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] :
    RestrictionHitsConstant G H X Y ↔
      ∃ (f : EquivariantMap G X Y) (y₀ : Y) (hy₀ : ∀ h : H, h • y₀ = y₀),
        EquivariantHomotopic (f.restrictSubgroup H)
          (EquivariantMap.constOfFixed H X y₀ hy₀) := by
  constructor
  · rintro ⟨c, y₀, hy₀, hc⟩
    induction c using EquivariantHomotopyClasses.ind with
    | h f =>
      rw [EquivariantHomotopyClasses.restrictSubgroup_mk,
        EquivariantHomotopyClasses.mk_eq_mk_iff] at hc
      exact ⟨f, y₀, hy₀, hc⟩
  · rintro ⟨f, y₀, hy₀, hF⟩
    refine ⟨EquivariantHomotopyClasses.mk f, y₀, hy₀, ?_⟩
    rwa [EquivariantHomotopyClasses.restrictSubgroup_mk, EquivariantHomotopyClasses.mk_eq_mk_iff]

namespace RestrictionHitsConstant

/-- Monotonicity of `RestrictionHitsConstant` across subgroup inclusions `K ≤ H`. -/
theorem mono {G X Y : Type*} [Group G] {K H : Subgroup G} (hKH : K ≤ H)
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (h : RestrictionHitsConstant G H X Y) : RestrictionHitsConstant G K X Y := by
  rw [restrictionHitsConstant_iff_exists_equivariantMap] at h ⊢
  rcases h with ⟨f, y₀, hy₀, ⟨F⟩⟩
  refine ⟨f, y₀, fun k ↦ hy₀ ⟨k.val, hKH k.property⟩, ⟨?_⟩⟩
  exact
    { toContinuousMap := F.toContinuousMap
      map_zero_left := F.map_zero_left
      map_one_left := F.map_one_left
      prop' := fun t k x ↦ F.prop' t ⟨k.val, hKH k.property⟩ x }

/-- Every `G`-equivariant constant-hit over `H` restricts to a constant-hit over `⊥`. -/
theorem mono_bot {G X Y : Type*} [Group G] {H : Subgroup G}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (h : RestrictionHitsConstant G H X Y) : RestrictionHitsConstant G (⊥ : Subgroup G) X Y :=
  h.mono bot_le

/-- Contravariant pullback of `RestrictionHitsConstant` along `φ : EquivariantMap G X' X`. -/
theorem of_equivariantMap_left {G : Type*} [Group G] {H : Subgroup G} {X X' Y : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    [MulAction G X] [MulAction G X'] [MulAction G Y]
    (φ : EquivariantMap G X' X) (h : RestrictionHitsConstant G H X Y) :
    RestrictionHitsConstant G H X' Y := by
  rcases h with ⟨c, hc⟩
  refine ⟨EquivariantHomotopyClasses.precomp φ c, ?_⟩
  rw [EquivariantHomotopyClasses.restrictSubgroup_precomp]
  exact hc.precomp (φ.restrictSubgroup H)

/-- Covariant pushforward of `RestrictionHitsConstant` along `ψ : EquivariantMap G Y Y'`. -/
theorem of_equivariantMap_right {G : Type*} [Group G] {H : Subgroup G} {X Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']
    [MulAction G X] [MulAction G Y] [MulAction G Y']
    (ψ : EquivariantMap G Y Y') (h : RestrictionHitsConstant G H X Y) :
    RestrictionHitsConstant G H X Y' := by
  rcases h with ⟨c, hc⟩
  refine ⟨EquivariantHomotopyClasses.postcomp ψ c, ?_⟩
  rw [EquivariantHomotopyClasses.restrictSubgroup_postcomp]
  exact hc.postcomp (ψ.restrictSubgroup H)

/-- Invariance of `RestrictionHitsConstant` under `EquivariantHomeomorph` in the domain. -/
theorem iff_of_equivariantHomeomorph_left {G : Type*} [Group G] {H : Subgroup G}
    {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    [MulAction G X] [MulAction G X'] [MulAction G Y]
    (e : EquivariantHomeomorph G X X') :
    RestrictionHitsConstant G H X Y ↔ RestrictionHitsConstant G H X' Y :=
  ⟨of_equivariantMap_left e.symm.toEquivariantMap, of_equivariantMap_left e.toEquivariantMap⟩

/-- Invariance of `RestrictionHitsConstant` under `EquivariantHomeomorph` in the codomain. -/
theorem iff_of_equivariantHomeomorph_right {G : Type*} [Group G] {H : Subgroup G}
    {X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']
    [MulAction G X] [MulAction G Y] [MulAction G Y']
    (e : EquivariantHomeomorph G Y Y') :
    RestrictionHitsConstant G H X Y ↔ RestrictionHitsConstant G H X Y' :=
  ⟨of_equivariantMap_right e.toEquivariantMap, of_equivariantMap_right e.symm.toEquivariantMap⟩

/-- Whenever `Y` admits a `G`-fixed point `y₀ ∈ MulAction.fixedPoints G Y`, the constant
`G`-equivariant map at `y₀` witnesses `RestrictionHitsConstant G H X Y` for every subgroup `H`. -/
theorem of_fixedPoint {G : Type*} [Group G] (H : Subgroup G) (X : Type*) {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    {y₀ : Y} (hy₀ : y₀ ∈ MulAction.fixedPoints G Y) :
    RestrictionHitsConstant G H X Y := by
  have hfix : ∀ g : G, g • y₀ = y₀ := MulAction.mem_fixedPoints.mp hy₀
  refine ⟨EquivariantHomotopyClasses.mk (EquivariantMap.constOfFixed G X y₀ hfix), ?_⟩
  rw [EquivariantHomotopyClasses.restrictSubgroup_mk, EquivariantMap.restrictSubgroup_constOfFixed]
  exact EquivariantHomotopyClasses.isConstantClass_constOfFixed y₀ _
end RestrictionHitsConstant

/-- For any nontrivial discrete group `G` acting on itself by left translation, no `G`-equivariant
self-map `G → G` becomes nullhomotopic after restricting to the trivial subgroup `⊥`. -/
theorem not_restrictionHitsConstant_bot_self (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Nontrivial G] :
    ¬ RestrictionHitsConstant G (⊥ : Subgroup G) G G := by
  rw [restrictionHitsConstant_iff_exists_equivariantMap]
  rintro ⟨f, y₀, _, ⟨F⟩⟩
  have hconst : ∀ g : G, f g = y₀ := fun g ↦ by
    have hcont : Continuous (fun t : unitInterval ↦ F (t, g)) :=
      F.continuous.comp (continuous_id.prodMk continuous_const)
    have heq : F (0, g) = F (1, g) := hcont.isConst_of_preconnectedSpace 0 1
    exact (F.apply_zero g).symm.trans (heq.trans (F.apply_one g))
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hmul : g * y₀ = y₀ := by
    calc
      g * y₀ = g • f 1 := by rw [hconst 1, smul_eq_mul]
      _ = f (g • 1) := (f.map_smul g 1).symm
      _ = y₀ := hconst (g • 1)
  exact hg (by simpa using congrArg (· * y₀⁻¹) hmul)

/-- For `Multiplicative (ZMod 2)` acting on itself by left translation, the forgetful restriction
to `⊥` never hits a constant homotopy class. -/
theorem not_restrictionHitsConstant_zmod2_self :
    ¬ RestrictionHitsConstant (Multiplicative (ZMod 2)) (⊥ : Subgroup (Multiplicative (ZMod 2)))
      (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
  not_restrictionHitsConstant_bot_self (Multiplicative (ZMod 2))

/-- Positive witness on `ℤ`: under the canonical `ℤˣ`-action on discrete `ℤ`, `0 : ℤ` is fixed, so
`RestrictionHitsConstant ℤˣ H ℤ ℤ` holds for every subgroup `H : Subgroup ℤˣ`. -/
theorem restrictionHitsConstant_units_int (H : Subgroup ℤˣ) : RestrictionHitsConstant ℤˣ H ℤ ℤ :=
  RestrictionHitsConstant.of_fixedPoint H ℤ (y₀ := 0) fun u ↦ smul_zero u

/-- Non-vacuity witness: there exist a nontrivial group, subgroup, and nontrivial topological
`G`-spaces satisfying `RestrictionHitsConstant`. -/
theorem exists_nontrivial_restrictionHitsConstant :
    ∃ (G : Type) (_ : Group G) (H : Subgroup G) (X Y : Type)
      (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : MulAction G X) (_ : MulAction G Y),
      Nontrivial G ∧ Nontrivial X ∧ Nontrivial Y ∧ RestrictionHitsConstant G H X Y :=
  ⟨ℤˣ, inferInstance, ⊤, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    nontrivial_units_int, inferInstance, inferInstance, restrictionHitsConstant_units_int ⊤⟩

/-- Non-tautology witness: there exist a nontrivial group, subgroup, and nontrivial topological
`G`-spaces for which `RestrictionHitsConstant` fails. -/
theorem exists_nontrivial_not_restrictionHitsConstant :
    ∃ (G : Type) (_ : Group G) (H : Subgroup G) (X Y : Type)
      (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : MulAction G X) (_ : MulAction G Y),
      Nontrivial G ∧ Nontrivial X ∧ Nontrivial Y ∧ ¬ RestrictionHitsConstant G H X Y :=
  ⟨Multiplicative (ZMod 2), inferInstance, ⊥, Multiplicative (ZMod 2), Multiplicative (ZMod 2),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_restrictionHitsConstant_zmod2_self⟩
end RestrictionHitsConstant
