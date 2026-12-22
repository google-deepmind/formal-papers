module

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Data.Finset.NAry
public import Mathlib.GroupTheory.Submonoid.Center
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Sliding-Block Codes and the Curtis–Hedlund–Lyndon Theorem

This module develops sliding-block codes, shift-equivariant morphisms, factor maps, topological
conjugacies of subshifts, and the Curtis–Hedlund–Lyndon theorem over general monoids.

## Main declarations

* `SymbolicDynamics.FullShift.mulSlidingBlockCode` / `slidingBlockCode`: global sliding-block code
  on `G → A` with finite window `U : Finset G` and local rule `f : (U → A) → B`.
* `SymbolicDynamics.FullShift.admissibleBlocks`: set of `U`-blocks occurring on `U` in
  configurations of `X : Set (G → A)`.
* `SymbolicDynamics.FullShift.MulSubshift.restrictedSlidingBlockCode` /
  `Subshift.restrictedSlidingBlockCode`: sliding-block code on a subshift `X` induced by a
  restricted local rule on `admissibleBlocks (X : Set (G → A)) U`.
* `SymbolicDynamics.FullShift.IsMulShiftEquivariant` / `IsShiftEquivariant`,
  `MulSubshift.IsMorphism` / `Subshift.IsMorphism`, and `MulSubshift.IsFactorMap` /
  `Subshift.IsFactorMap`: shift-equivariance, subshift morphisms, and surjective factor maps.
* `SymbolicDynamics.FullShift.MulSubshiftEquiv` / `SubshiftEquiv`: topological conjugacies between
  subshifts, closed under `refl`, `symm`, and `trans`.
* `SymbolicDynamics.FullShift.MulSubshift.imageOfMorphism` / `Subshift.imageOfMorphism`: factor
  subshift formed by the range of a continuous shift-equivariant map out of a subshift over a
  compact alphabet into a Hausdorff full shift.
* `SymbolicDynamics.FullShift.continuous_and_isMulShiftEquivariant_iff_restricted` /
  `continuous_and_isShiftEquivariant_iff_restricted` and
  `continuous_and_isMulShiftEquivariant_iff_exists_mulSlidingBlockCode` /
  `continuous_and_isShiftEquivariant_iff_exists_slidingBlockCode`: the Curtis–Hedlund–Lyndon
  theorem for restricted and ambient local rules, plus full-shift and morphism characterizations.
* `SymbolicDynamics.FullShift.parityBlockCode`, `bitFlipEquiv`, `freezeZeroMap`,
  `tailZeroDetector`, and `unboundedLookaheadMap`: non-vacuity and hypothesis-separation witnesses
  on `ℕ → Bool` and `ℕ → ℕ`.

## References

* Eduardo Silva, *Subshifts and colorings on ascending HNN-extensions of finitely generated
  abelian groups*, arXiv:2103.04414 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set

namespace SymbolicDynamics.FullShift

/-! ### Admissible `U`-blocks and global sliding-block codes -/

section GlobalSlidingBlockCode

variable {A B G : Type*}

/-- The set of `X`-admissible `U`-blocks obtained by restricting configurations in `X` to `U`. -/
def admissibleBlocks (X : Set (G → A)) (U : Finset G) : Set (U → A) :=
  (fun (x : G → A) (u : U) ↦ x u.val) '' X

/-- Definitional expansion of `admissibleBlocks`. -/
theorem admissibleBlocks_def (X : Set (G → A)) (U : Finset G) :
    admissibleBlocks X U = (fun (x : G → A) (u : U) ↦ x u.val) '' X := rfl

/-- A `U`-block belongs to `admissibleBlocks X U` iff it is the `U`-restriction of some `x ∈ X`. -/
@[simp, grind =]
theorem mem_admissibleBlocks_iff {X : Set (G → A)} {U : Finset G} {w : U → A} :
    w ∈ admissibleBlocks X U ↔ ∃ x ∈ X, (fun u : U ↦ x u.val) = w := Iff.rfl

/-- The empty configuration set has no admissible `U`-blocks. -/
@[simp]
theorem admissibleBlocks_empty (U : Finset G) :
    admissibleBlocks (∅ : Set (G → A)) U = ∅ := image_empty _

/-- `admissibleBlocks X U` is nonempty if and only if `X` is nonempty. -/
@[simp]
theorem admissibleBlocks_nonempty_iff {X : Set (G → A)} {U : Finset G} :
    (admissibleBlocks X U).Nonempty ↔ X.Nonempty := image_nonempty

/-- Inclusion of configuration sets induces inclusion of admissible `U`-block sets. -/
theorem admissibleBlocks_mono {X₁ X₂ : Set (G → A)} (h : X₁ ⊆ X₂) (U : Finset G) :
    admissibleBlocks X₁ U ⊆ admissibleBlocks X₂ U := image_mono h

variable [Monoid G]

/-- Global sliding-block code on `G → A` with finite window `U` and local rule `f : (U → A) → B`. -/
@[to_additive slidingBlockCode /-- Global sliding-block code on `G → A` with finite window `U`
and local rule `f : (U → A) → B`. -/]
def mulSlidingBlockCode (U : Finset G) (f : (U → A) → B) (x : G → A) : G → B :=
  fun g ↦ f fun u ↦ x (g * u.val)

/-- Definitional expansion of `mulSlidingBlockCode`. -/
@[to_additive slidingBlockCode_def /-- Definitional expansion of `slidingBlockCode`. -/]
theorem mulSlidingBlockCode_def (U : Finset G) (f : (U → A) → B) (x : G → A) :
    mulSlidingBlockCode U f x = fun g ↦ f fun u ↦ x (g * u.val) := rfl

/-- Pointwise evaluation of `mulSlidingBlockCode U f x` at coordinate `g`. -/
@[to_additive (attr := simp, grind =) slidingBlockCode_apply
/-- Pointwise evaluation of `slidingBlockCode U f x` at coordinate `g`. -/]
theorem mulSlidingBlockCode_apply (U : Finset G) (f : (U → A) → B) (x : G → A) (g : G) :
    mulSlidingBlockCode U f x g = f fun u ↦ x (g * u.val) := rfl

/-- Pointwise congruence for `mulSlidingBlockCode` when `x₁` and `x₂` agree on `g • U`. -/
@[to_additive slidingBlockCode_apply_congr
/-- Pointwise congruence for `slidingBlockCode` when `x₁` and `x₂` agree on `g +ᵥ U`. -/]
theorem mulSlidingBlockCode_apply_congr {U : Finset G} (f : (U → A) → B) {x₁ x₂ : G → A} {g : G}
    (h : ∀ u ∈ U, x₁ (g * u) = x₂ (g * u)) :
    mulSlidingBlockCode U f x₁ g = mulSlidingBlockCode U f x₂ g :=
  congrArg f (funext fun u ↦ h u.val u.property)

/-- Every global sliding-block code commutes with `mulShift g` for every `g : G`, without any
commutativity assumption on the monoid `G`. -/
@[to_additive slidingBlockCode_shift
/-- Every global sliding-block code commutes with `shift g` for every `g : G`, without any
commutativity assumption on the additive monoid `G`. -/]
theorem mulSlidingBlockCode_mulShift (U : Finset G) (f : (U → A) → B) (g : G) (x : G → A) :
    mulSlidingBlockCode U f (mulShift g x) = mulShift g (mulSlidingBlockCode U f x) :=
  funext fun _ ↦ by simp only [mulSlidingBlockCode_apply, mulShift_apply, mul_assoc]

end GlobalSlidingBlockCode

section RestrictedAndEquivariant

variable {A B G : Type*} [TopologicalSpace A] [Monoid G]

/-- For `x : X` and `g : G`, the `g`-shifted `U`-window of `x` is an `X`-admissible `U`-block. -/
@[to_additive
/-- For `x : X` and `g : G`, the `g`-shifted `U`-window of `x` is an `X`-admissible `U`-block. -/]
theorem MulSubshift.shiftedBlock_mem_admissibleBlocks (X : MulSubshift A G) (U : Finset G)
    (x : X) (g : G) :
    (fun u : U ↦ (x : G → A) (g * u.val)) ∈ admissibleBlocks (X : Set (G → A)) U :=
  ⟨mulShift g x.val, X.mapsTo g x.property, rfl⟩

/-- Restricted sliding-block code on `X : MulSubshift A G` induced by `U : Finset G` and a
restricted local rule `f₀ : admissibleBlocks (X : Set (G → A)) U → B`. -/
@[to_additive /-- Restricted sliding-block code on `X : Subshift A G` induced by `U : Finset G` and
a restricted local rule `f₀ : admissibleBlocks (X : Set (G → A)) U → B`. -/]
def MulSubshift.restrictedSlidingBlockCode (X : MulSubshift A G) (U : Finset G)
    (f₀ : admissibleBlocks (X : Set (G → A)) U → B) (x : X) : G → B :=
  fun g ↦ f₀ ⟨fun u ↦ (x : G → A) (g * u.val), X.shiftedBlock_mem_admissibleBlocks U x g⟩

/-- Definitional expansion of `MulSubshift.restrictedSlidingBlockCode`. -/
@[to_additive /-- Definitional expansion of `Subshift.restrictedSlidingBlockCode`. -/]
theorem MulSubshift.restrictedSlidingBlockCode_def (X : MulSubshift A G) (U : Finset G)
    (f₀ : admissibleBlocks (X : Set (G → A)) U → B) (x : X) :
    X.restrictedSlidingBlockCode U f₀ x =
      fun g ↦ f₀ ⟨fun u ↦ (x : G → A) (g * u.val), X.shiftedBlock_mem_admissibleBlocks U x g⟩ := rfl

/-- Pointwise evaluation of `MulSubshift.restrictedSlidingBlockCode` at coordinate `g`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `Subshift.restrictedSlidingBlockCode` at coordinate `g`. -/]
theorem MulSubshift.restrictedSlidingBlockCode_apply (X : MulSubshift A G) (U : Finset G)
    (f₀ : admissibleBlocks (X : Set (G → A)) U → B) (x : X) (g : G) :
    X.restrictedSlidingBlockCode U f₀ x g =
      f₀ ⟨fun u ↦ (x : G → A) (g * u.val), X.shiftedBlock_mem_admissibleBlocks U x g⟩ := rfl

/-- When `B` is nonempty, every restricted sliding-block code on `X` extends to the restriction of
an ambient global sliding-block code `mulSlidingBlockCode U f`. -/
@[to_additive exists_slidingBlockCode_eq_restrictedSlidingBlockCode
/-- When `B` is nonempty, every restricted sliding-block code on `X` extends to the
restriction of an ambient global sliding-block code `slidingBlockCode U f`. -/]
theorem MulSubshift.exists_mulSlidingBlockCode_eq_restrictedSlidingBlockCode [Nonempty B]
    (X : MulSubshift A G) (U : Finset G) (f₀ : admissibleBlocks (X : Set (G → A)) U → B) :
    ∃ f : (U → A) → B, ∀ x : X, X.restrictedSlidingBlockCode U f₀ x =
      mulSlidingBlockCode U f x.val := by
  classical
  refine ⟨fun w ↦ if hw : w ∈ admissibleBlocks (X : Set (G → A)) U then f₀ ⟨w, hw⟩
    else Classical.arbitrary B, fun x ↦ funext fun g ↦ ?_⟩
  simp only [MulSubshift.restrictedSlidingBlockCode_apply, mulSlidingBlockCode_apply,
    X.shiftedBlock_mem_admissibleBlocks U x g, ↓reduceDIte]

/-- When `B` is nonempty, `Φ : X → (G → B)` arises from a restricted local rule on `U` if and only
if it is the restriction to `X` of `mulSlidingBlockCode U f` for some `f : (U → A) → B`. -/
@[to_additive exists_restrictedSlidingBlockCode_iff_exists_slidingBlockCode
/-- When `B` is nonempty, `Φ : X → (G → B)` on an additive subshift `X` arises from a
restricted local rule on `U` iff it is the restriction of `slidingBlockCode U f` for some `f`. -/]
theorem MulSubshift.exists_restrictedSlidingBlockCode_iff_exists_mulSlidingBlockCode [Nonempty B]
    (X : MulSubshift A G) (U : Finset G) (Φ : X → (G → B)) :
    (∃ f₀ : admissibleBlocks (X : Set (G → A)) U → B, Φ = X.restrictedSlidingBlockCode U f₀) ↔
      ∃ f : (U → A) → B, ∀ x : X, Φ x = mulSlidingBlockCode U f x.val := by
  refine ⟨fun ⟨f₀, hΦ⟩ ↦ ?_, fun ⟨f, hΦ⟩ ↦ ⟨fun w ↦ f w.val, funext hΦ⟩⟩
  obtain ⟨f, hf⟩ := X.exists_mulSlidingBlockCode_eq_restrictedSlidingBlockCode U f₀
  exact ⟨f, fun x ↦ (congrFun hΦ x).trans (hf x)⟩

/-- If `(X : Set (G → A))` is nonempty and `Φ : X → (G → B)` exists, then `B` is nonempty. -/
@[to_additive
/-- If `(X : Set (G → A))` is nonempty and `Φ : X → (G → B)` exists, then `B` is nonempty. -/]
theorem MulSubshift.nonempty_codomain_of_nonempty {X : MulSubshift A G}
    (hX : (X : Set (G → A)).Nonempty) (Φ : X → (G → B)) : Nonempty B :=
  hX.elim fun x hx ↦ ⟨Φ ⟨x, hx⟩ 1⟩

/-! ### Shift-equivariance, subshift morphisms, factor maps, and topological conjugacies -/

/-- A map `Φ : X → (G → B)` out of a subshift `X` is **shift-equivariant** if it intertwines
`X.restrictShift g` with `mulShift g` for every `g : G`. -/
@[to_additive /-- A map `Φ : X → (G → B)` out of an additive subshift `X` is **shift-equivariant**
if it intertwines `X.restrictShift g` with `shift g` for every `g : G`. -/]
def IsMulShiftEquivariant (X : MulSubshift A G) (Φ : X → (G → B)) : Prop :=
  ∀ (g : G) (x : X), Φ (X.restrictShift g x) = mulShift g (Φ x)

/-- Definitional expansion of `IsMulShiftEquivariant`. -/
@[to_additive /-- Definitional expansion of `IsShiftEquivariant`. -/]
theorem isMulShiftEquivariant_def (X : MulSubshift A G) (Φ : X → (G → B)) :
    IsMulShiftEquivariant X Φ = ∀ (g : G) (x : X), Φ (X.restrictShift g x) = mulShift g (Φ x) := rfl

/-- Characterization of `IsMulShiftEquivariant X Φ` as commuting with `mulShift g`. -/
@[to_additive (attr := simp, grind =)
/-- Characterization of `IsShiftEquivariant X Φ` as commuting with `shift g`. -/]
theorem isMulShiftEquivariant_iff {X : MulSubshift A G} {Φ : X → (G → B)} :
    IsMulShiftEquivariant X Φ ↔ ∀ (g : G) (x : X), Φ (X.restrictShift g x) = mulShift g (Φ x) :=
  Iff.rfl

/-- Restricting any global sliding-block code to a subshift yields a shift-equivariant map. -/
@[to_additive isShiftEquivariant_slidingBlockCode /-- Restricting any global sliding-block code to
an additive subshift yields a shift-equivariant map. -/]
theorem isMulShiftEquivariant_mulSlidingBlockCode (X : MulSubshift A G) (U : Finset G)
    (f : (U → A) → B) :
    IsMulShiftEquivariant X (fun x : X ↦ mulSlidingBlockCode U f x.val) := fun g x ↦
  mulSlidingBlockCode_mulShift U f g x.val

/-- Every restricted sliding-block code on a subshift is shift-equivariant. -/
@[to_additive /-- Every restricted sliding-block code on an additive subshift is shift-equivariant.
-/]
theorem MulSubshift.isMulShiftEquivariant_restrictedSlidingBlockCode (X : MulSubshift A G)
    (U : Finset G) (f₀ : admissibleBlocks (X : Set (G → A)) U → B) :
    IsMulShiftEquivariant X (X.restrictedSlidingBlockCode U f₀) := fun g x ↦ funext fun _ ↦ by
  simp only [MulSubshift.restrictedSlidingBlockCode_apply, MulSubshift.coe_restrictShift,
    mulShift_apply, mul_assoc]

/-- The range of any shift-equivariant map `Φ : X → (G → B)` is shift-invariant in `G → B`. -/
@[to_additive /-- The range of any shift-equivariant map `Φ : X → (G → B)` is shift-invariant in
`G → B`. -/]
theorem IsMulShiftEquivariant.mapsTo_mulShift_range {X : MulSubshift A G} {Φ : X → (G → B)}
    (hΦ : IsMulShiftEquivariant X Φ) (g : G) :
    MapsTo (mulShift g) (range Φ) (range Φ) := fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨X.restrictShift g x, hΦ g x⟩

end RestrictedAndEquivariant

namespace MulSubshift

section Morphisms

variable {A B C G : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [Monoid G]

/-- A map `Ψ : X → Y` between subshifts is a **morphism** when continuous and shift-commuting. -/
@[to_additive /-- A map `Ψ : X → Y` between additive subshifts is a **morphism** when continuous
and shift-commuting. -/]
def IsMorphism (X : MulSubshift A G) (Y : MulSubshift B G) (Ψ : X → Y) : Prop :=
  Continuous Ψ ∧ ∀ (g : G) (x : X), Ψ (X.restrictShift g x) = Y.restrictShift g (Ψ x)

/-- Definitional expansion of `MulSubshift.IsMorphism`. -/
@[to_additive /-- Definitional expansion of `Subshift.IsMorphism`. -/]
theorem isMorphism_def (X : MulSubshift A G) (Y : MulSubshift B G) (Ψ : X → Y) :
    X.IsMorphism Y Ψ =
      (Continuous Ψ ∧ ∀ (g : G) (x : X), Ψ (X.restrictShift g x) = Y.restrictShift g (Ψ x)) := rfl

/-- Characterization of `MulSubshift.IsMorphism` as continuity plus shift-commutation. -/
@[to_additive (attr := simp, grind =)
/-- Characterization of `Subshift.IsMorphism` as continuity plus shift-commutation. -/]
theorem isMorphism_iff {X : MulSubshift A G} {Y : MulSubshift B G} {Ψ : X → Y} :
    X.IsMorphism Y Ψ ↔
      Continuous Ψ ∧ ∀ (g : G) (x : X), Ψ (X.restrictShift g x) = Y.restrictShift g (Ψ x) :=
  Iff.rfl

/-- `Ψ : X → Y` is a morphism iff `Subtype.val ∘ Ψ` is continuous and shift-equivariant. -/
@[to_additive /-- `Ψ : X → Y` is a morphism of additive subshifts iff `Subtype.val ∘ Ψ` is
continuous and shift-equivariant. -/]
theorem isMorphism_iff_continuous_and_isMulShiftEquivariant {X : MulSubshift A G}
    {Y : MulSubshift B G} {Ψ : X → Y} :
    X.IsMorphism Y Ψ ↔ Continuous (Subtype.val ∘ Ψ : X → (G → B)) ∧
      IsMulShiftEquivariant X (Subtype.val ∘ Ψ : X → (G → B)) := by
  refine ⟨fun ⟨hcont, heq⟩ ↦ ⟨continuous_subtypeVal.comp hcont, fun g x ↦ ?_⟩,
    fun ⟨hcont, heq⟩ ↦ ⟨hcont.subtype_mk fun x ↦ (Ψ x).property, fun g x ↦ Subtype.ext (heq g x)⟩⟩
  simpa only [Function.comp_apply, coe_restrictShift] using congrArg Subtype.val (heq g x)

/-- The identity map on any subshift is a morphism. -/
@[to_additive /-- The identity map on any additive subshift is a morphism. -/]
theorem isMorphism_id (X : MulSubshift A G) : X.IsMorphism X id := ⟨continuous_id, fun _ _ ↦ rfl⟩

/-- Morphisms of subshifts are closed under composition. -/
@[to_additive /-- Morphisms of additive subshifts are closed under composition. -/]
theorem IsMorphism.comp {X : MulSubshift A G} {Y : MulSubshift B G} {Z : MulSubshift C G}
    {Ψ₁ : X → Y} {Ψ₂ : Y → Z} (h₂ : Y.IsMorphism Z Ψ₂) (h₁ : X.IsMorphism Y Ψ₁) :
    X.IsMorphism Z (Ψ₂ ∘ Ψ₁) :=
  ⟨h₂.1.comp h₁.1, fun g x ↦ by simp only [Function.comp_apply, h₁.2 g x, h₂.2 g (Ψ₁ x)]⟩

/-- A map `Ψ : X → Y` between subshifts is a **factor map** if it is a surjective morphism. -/
@[to_additive /-- A map `Ψ : X → Y` between additive subshifts is a **factor map** if it is a
surjective morphism. -/]
def IsFactorMap (X : MulSubshift A G) (Y : MulSubshift B G) (Ψ : X → Y) : Prop :=
  X.IsMorphism Y Ψ ∧ Function.Surjective Ψ

/-- Definitional expansion of `MulSubshift.IsFactorMap`. -/
@[to_additive /-- Definitional expansion of `Subshift.IsFactorMap`. -/]
theorem isFactorMap_def (X : MulSubshift A G) (Y : MulSubshift B G) (Ψ : X → Y) :
    X.IsFactorMap Y Ψ = (X.IsMorphism Y Ψ ∧ Function.Surjective Ψ) := rfl

/-- Characterization of `MulSubshift.IsFactorMap` as a surjective subshift morphism. -/
@[to_additive (attr := simp, grind =)
/-- Characterization of `Subshift.IsFactorMap` as a surjective additive subshift morphism. -/]
theorem isFactorMap_iff {X : MulSubshift A G} {Y : MulSubshift B G} {Ψ : X → Y} :
    X.IsFactorMap Y Ψ ↔ X.IsMorphism Y Ψ ∧ Function.Surjective Ψ := Iff.rfl

/-- The identity map on any subshift is a factor map. -/
@[to_additive /-- The identity map on any additive subshift is a factor map. -/]
theorem isFactorMap_id (X : MulSubshift A G) : X.IsFactorMap X id :=
  ⟨isMorphism_id X, Function.surjective_id⟩

/-- Factor maps between subshifts are closed under composition. -/
@[to_additive /-- Factor maps between additive subshifts are closed under composition. -/]
theorem IsFactorMap.comp {X : MulSubshift A G} {Y : MulSubshift B G} {Z : MulSubshift C G}
    {Ψ₁ : X → Y} {Ψ₂ : Y → Z} (h₂ : Y.IsFactorMap Z Ψ₂) (h₁ : X.IsFactorMap Y Ψ₁) :
    X.IsFactorMap Z (Ψ₂ ∘ Ψ₁) := ⟨h₂.1.comp h₁.1, h₂.2.comp h₁.2⟩

end Morphisms

end MulSubshift

section SubshiftConjugacyDefs

/-- A **topological conjugacy** between additive subshifts `X` and `Y` is a homeomorphism `X ≃ₜ Y`
that commutes with `restrictShift g` for every `g : G`. -/
structure SubshiftEquiv {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [AddMonoid G]
    (X : Subshift A G) (Y : Subshift B G) extends X ≃ₜ Y where
  /-- The underlying homeomorphism intertwines the restricted shift actions on `X` and `Y`. -/
  map_shift' : ∀ (g : G) (x : X), toHomeomorph (X.restrictShift g x) =
    Y.restrictShift g (toHomeomorph x)

/-- A **topological conjugacy** between multiplicative subshifts `X` and `Y` is a homeomorphism
`X ≃ₜ Y` that commutes with `restrictShift g` for every `g : G`. -/
@[to_additive existing]
structure MulSubshiftEquiv {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]
    (X : MulSubshift A G) (Y : MulSubshift B G) extends X ≃ₜ Y where
  /-- The underlying homeomorphism intertwines the restricted shift actions on `X` and `Y`. -/
  map_shift' : ∀ (g : G) (x : X), toHomeomorph (X.restrictShift g x) =
    Y.restrictShift g (toHomeomorph x)

end SubshiftConjugacyDefs

namespace MulSubshiftEquiv

variable {A B C G : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [Monoid G]

/-- The identity topological conjugacy of a subshift with itself. -/
@[to_additive /-- The identity topological conjugacy of an additive subshift with itself. -/]
def refl (X : MulSubshift A G) : MulSubshiftEquiv X X where
  toHomeomorph := Homeomorph.refl X
  map_shift' _ _ := rfl

/-- Every subshift is topologically conjugate to itself via `refl`. -/
@[to_additive /-- Every additive subshift is topologically conjugate to itself via `refl`. -/]
instance instInhabited (X : MulSubshift A G) : Inhabited (MulSubshiftEquiv X X) := ⟨refl X⟩

variable {X : MulSubshift A G} {Y : MulSubshift B G} {Z : MulSubshift C G}

/-- Topological conjugacies of subshifts coerce to equivalences of their underlying subtypes. -/
@[to_additive /-- Topological conjugacies of additive subshifts coerce to equivalences. -/]
instance instEquivLike : EquivLike (MulSubshiftEquiv X Y) X Y where
  coe e := e.toHomeomorph
  inv e := e.toHomeomorph.symm
  left_inv e := e.toHomeomorph.left_inv
  right_inv e := e.toHomeomorph.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- Evaluating the identity conjugacy `refl X` returns its argument unchanged. -/
@[to_additive (attr := simp)
/-- Evaluating the identity additive conjugacy `refl X` returns its argument unchanged. -/]
theorem refl_apply (X : MulSubshift A G) (x : X) : refl X x = x := rfl

/-- The underlying homeomorphism of `refl X` is `Homeomorph.refl X`. -/
@[to_additive (attr := simp)
/-- The underlying homeomorphism of `SubshiftEquiv.refl X` is `Homeomorph.refl X`. -/]
theorem refl_toHomeomorph (X : MulSubshift A G) :
    (refl X).toHomeomorph = Homeomorph.refl X := rfl

/-- Coercing `e.toHomeomorph` to a function coincides with coercing `e`. -/
@[to_additive (attr := simp)
/-- Coercing `e.toHomeomorph` to a function coincides with coercing `e`. -/]
theorem coe_toHomeomorph (e : MulSubshiftEquiv X Y) : (e.toHomeomorph : X → Y) = e := rfl

/-- Evaluating `e.toHomeomorph` at `x` agrees with `e x`. -/
@[to_additive (attr := simp)
/-- Evaluating `e.toHomeomorph` at `x` agrees with `e x`. -/]
theorem toHomeomorph_apply (e : MulSubshiftEquiv X Y) (x : X) : e.toHomeomorph x = e x := rfl

/-- Two topological conjugacies are equal if and only if they agree pointwise. -/
@[to_additive (attr := ext)
/-- Two topological conjugacies of additive subshifts are equal iff they agree pointwise. -/]
theorem ext {e₁ e₂ : MulSubshiftEquiv X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- A topological conjugacy commutes with `restrictShift g` for every `g : G`. -/
@[to_additive (attr := simp, grind =)
/-- A topological conjugacy of additive subshifts commutes with `restrictShift g`. -/]
theorem map_restrictShift (e : MulSubshiftEquiv X Y) (g : G) (x : X) :
    e (X.restrictShift g x) = Y.restrictShift g (e x) := e.map_shift' g x

/-- Every topological conjugacy of subshifts is continuous. -/
@[to_additive (attr := fun_prop)
/-- Every topological conjugacy of additive subshifts is continuous. -/]
protected theorem continuous (e : MulSubshiftEquiv X Y) : Continuous e := e.toHomeomorph.continuous

/-- Every topological conjugacy of subshifts is a factor map. -/
@[to_additive /-- Every topological conjugacy of additive subshifts is a factor map. -/]
theorem isFactorMap (e : MulSubshiftEquiv X Y) : X.IsFactorMap Y e :=
  ⟨⟨e.continuous, e.map_restrictShift⟩, EquivLike.surjective e⟩

/-- Every topological conjugacy of subshifts is a morphism of subshifts. -/
@[to_additive /-- Every topological conjugacy of additive subshifts is a morphism. -/]
theorem isMorphism (e : MulSubshiftEquiv X Y) : X.IsMorphism Y e := e.isFactorMap.1

/-- Construct a topological conjugacy from an explicit `Equiv` with continuous directions and a
shift-commuting forward map. -/
@[to_additive /-- Construct a topological conjugacy of additive subshifts from an explicit `Equiv`
with continuous directions and a shift-commuting forward map. -/]
def ofEquiv (e : X ≃ Y) (continuous_toFun : Continuous e) (continuous_invFun : Continuous e.symm)
    (map_shift : ∀ (g : G) (x : X), e (X.restrictShift g x) = Y.restrictShift g (e x)) :
    MulSubshiftEquiv X Y where
  toEquiv := e
  continuous_toFun := continuous_toFun
  continuous_invFun := continuous_invFun
  map_shift' := map_shift

/-- Pointwise evaluation of `ofEquiv` agrees with the underlying equivalence `e`. -/
@[to_additive (attr := simp)
/-- Pointwise evaluation of `SubshiftEquiv.ofEquiv` agrees with the underlying equivalence `e`. -/]
theorem ofEquiv_apply (e : X ≃ Y) (continuous_toFun : Continuous e)
    (continuous_invFun : Continuous e.symm)
    (map_shift : ∀ (g : G) (x : X), e (X.restrictShift g x) = Y.restrictShift g (e x)) (x : X) :
    ofEquiv e continuous_toFun continuous_invFun map_shift x = e x := rfl

/-- The inverse of a topological conjugacy is automatically shift-equivariant and hence defines a
topological conjugacy in the reverse direction. -/
@[to_additive /-- The inverse of a topological conjugacy of additive subshifts is automatically
shift-equivariant and hence defines a topological conjugacy in the reverse direction. -/]
def symm (e : MulSubshiftEquiv X Y) : MulSubshiftEquiv Y X where
  toHomeomorph := e.toHomeomorph.symm
  map_shift' g y := e.toHomeomorph.injective <| by
    rw [e.toHomeomorph.apply_symm_apply, e.toHomeomorph_apply, e.map_restrictShift,
      ← e.toHomeomorph_apply, e.toHomeomorph.apply_symm_apply]

/-- The underlying homeomorphism of `e.symm` is `e.toHomeomorph.symm`. -/
@[to_additive (attr := simp)
/-- The underlying homeomorphism of `e.symm` is `e.toHomeomorph.symm`. -/]
theorem symm_toHomeomorph (e : MulSubshiftEquiv X Y) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := rfl

/-- Left-inverse identity `e.symm (e x) = x` for a topological conjugacy. -/
@[to_additive (attr := simp)
/-- Left-inverse identity `e.symm (e x) = x` for an additive topological conjugacy. -/]
theorem symm_apply_apply (e : MulSubshiftEquiv X Y) (x : X) :
    e.symm (e x) = x := e.toHomeomorph.symm_apply_apply x

/-- Right-inverse identity `e (e.symm y) = y` for a topological conjugacy. -/
@[to_additive (attr := simp)
/-- Right-inverse identity `e (e.symm y) = y` for an additive topological conjugacy. -/]
theorem apply_symm_apply (e : MulSubshiftEquiv X Y) (y : Y) :
    e (e.symm y) = y := e.toHomeomorph.apply_symm_apply y

/-- Taking the inverse of a topological conjugacy twice recovers the original conjugacy. -/
@[to_additive (attr := simp)
/-- Taking the inverse of an additive topological conjugacy twice recovers it. -/]
theorem symm_symm (e : MulSubshiftEquiv X Y) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of topological conjugacies of subshifts. -/
@[to_additive /-- Composition of topological conjugacies of additive subshifts. -/]
def trans (e₁ : MulSubshiftEquiv X Y) (e₂ : MulSubshiftEquiv Y Z) : MulSubshiftEquiv X Z where
  toHomeomorph := e₁.toHomeomorph.trans e₂.toHomeomorph
  map_shift' g x := by
    simp only [Homeomorph.trans_apply, toHomeomorph_apply, e₁.map_restrictShift,
      e₂.map_restrictShift]

/-- Pointwise evaluation of the composite conjugacy `e₁.trans e₂`. -/
@[to_additive (attr := simp)
/-- Pointwise evaluation of the composite additive conjugacy `e₁.trans e₂`. -/]
theorem trans_apply (e₁ : MulSubshiftEquiv X Y) (e₂ : MulSubshiftEquiv Y Z) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- The underlying homeomorphism of `e₁.trans e₂` is `e₁.toHomeomorph.trans e₂.toHomeomorph`. -/
@[to_additive (attr := simp)
/-- The underlying homeomorphism of `e₁.trans e₂` is `e₁.toHomeomorph.trans e₂.toHomeomorph`. -/]
theorem trans_toHomeomorph (e₁ : MulSubshiftEquiv X Y) (e₂ : MulSubshiftEquiv Y Z) :
    (e₁.trans e₂).toHomeomorph = e₁.toHomeomorph.trans e₂.toHomeomorph := rfl

end MulSubshiftEquiv

/-! ### Continuity, identity/center-shift codes, composition, and factor subshift images -/

section ContinuityOfSlidingBlock

variable {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]

/-- Every global sliding-block code with continuous local rule `f` is continuous. -/
@[to_additive (attr := fun_prop) continuous_slidingBlockCode
/-- Every global sliding-block code with continuous local rule `f` is continuous. -/]
theorem continuous_mulSlidingBlockCode (U : Finset G) {f : (U → A) → B} (hf : Continuous f) :
    Continuous (mulSlidingBlockCode U f) :=
  continuous_pi fun g ↦ hf.comp (continuous_pi fun u ↦ continuous_apply (g * u.val))

/-- Every restricted sliding-block code with continuous local rule `f₀` is continuous. -/
@[to_additive (attr := fun_prop) /-- Every restricted sliding-block code on an additive subshift
with continuous local rule `f₀` is continuous. -/]
theorem MulSubshift.continuous_restrictedSlidingBlockCode (X : MulSubshift A G) (U : Finset G)
    {f₀ : admissibleBlocks (X : Set (G → A)) U → B} (hf₀ : Continuous f₀) :
    Continuous (X.restrictedSlidingBlockCode U f₀) :=
  continuous_pi fun g ↦ hf₀.comp <|
    (continuous_pi fun u ↦ (continuous_apply (g * u.val)).comp continuous_subtypeVal).subtype_mk
      fun x ↦ X.shiftedBlock_mem_admissibleBlocks U x g

variable [DiscreteTopology A]

/-- Over a discrete alphabet `A`, every local rule `f : (U → A) → B` induces a continuous global
sliding-block code. -/
@[to_additive continuous_slidingBlockCode_of_discrete /-- Over a discrete alphabet `A`, every local
rule `f : (U → A) → B` induces a continuous global sliding-block code. -/]
theorem continuous_mulSlidingBlockCode_of_discrete (U : Finset G) (f : (U → A) → B) :
    Continuous (mulSlidingBlockCode U f) :=
  continuous_mulSlidingBlockCode U continuous_of_discreteTopology

/-- Over a discrete alphabet `A`, every restricted local rule `f₀` on `X` induces a continuous
restricted sliding-block code. -/
@[to_additive /-- Over a discrete alphabet `A`, every restricted local rule `f₀` on an additive
subshift `X` induces a continuous restricted sliding-block code. -/]
theorem MulSubshift.continuous_restrictedSlidingBlockCode_of_discrete (X : MulSubshift A G)
    (U : Finset G) (f₀ : admissibleBlocks (X : Set (G → A)) U → B) :
    Continuous (X.restrictedSlidingBlockCode U f₀) :=
  X.continuous_restrictedSlidingBlockCode U continuous_of_discreteTopology

end ContinuityOfSlidingBlock

section SingletonAndComposition

variable {A B C G : Type*} [Monoid G]

/-- Evaluation at `{1}` induces the identity sliding-block code on `G → A`. -/
@[to_additive (attr := simp) slidingBlockCode_singleton_zero
/-- Evaluation at `{0}` induces the identity sliding-block code on `G → A`. -/]
theorem mulSlidingBlockCode_singleton_one :
    mulSlidingBlockCode ({1} : Finset G)
      (fun w : ({1} : Finset G) → A ↦ w ⟨1, Finset.mem_singleton_self 1⟩) =
      (id : (G → A) → (G → A)) :=
  funext fun _ ↦ funext fun _ ↦ by simp

/-- Evaluation at `{g₀}` sends `x` to `fun g ↦ x (g * g₀)`. -/
@[to_additive (attr := simp) slidingBlockCode_singleton_apply
/-- Evaluation at `{g₀}` sends `x` to `fun g ↦ x (g + g₀)`. -/]
theorem mulSlidingBlockCode_singleton_apply (g₀ : G) (x : G → A) (g : G) :
    mulSlidingBlockCode ({g₀} : Finset G)
      (fun w : ({g₀} : Finset G) → A ↦ w ⟨g₀, Finset.mem_singleton_self g₀⟩) x g =
      x (g * g₀) := rfl

/-- For `g₀ ∈ Submonoid.center G`, the `{g₀}` evaluation code equals `mulShift g₀`. -/
@[to_additive slidingBlockCode_singleton_of_mem_center
/-- For `g₀ ∈ AddSubmonoid.center G`, the `{g₀}` evaluation code equals `shift g₀`. -/]
theorem mulSlidingBlockCode_singleton_of_mem_center {g₀ : G} (hg₀ : g₀ ∈ Submonoid.center G) :
    mulSlidingBlockCode ({g₀} : Finset G)
      (fun w : ({g₀} : Finset G) → A ↦ w ⟨g₀, Finset.mem_singleton_self g₀⟩) =
      (mulShift g₀ : (G → A) → (G → A)) :=
  funext fun _ ↦ funext fun g ↦ by
    simp only [mulSlidingBlockCode_singleton_apply, mulShift_apply,
      Submonoid.mem_center_iff.mp hg₀ g]

/-- Composed local rule on `Finset.image₂ (· * ·) V U` for `mulSlidingBlockCode V f₂ ∘
mulSlidingBlockCode U f₁`. -/
@[to_additive compLocalRule /-- Composed local rule on `Finset.image₂ (· + ·) V U` for
`slidingBlockCode V f₂ ∘ slidingBlockCode U f₁`. -/]
def mulCompLocalRule [DecidableEq G] (U V : Finset G) (f₁ : (U → A) → B) (f₂ : (V → B) → C)
    (w : Finset.image₂ (· * ·) V U → A) : C :=
  f₂ fun v ↦ f₁ fun u ↦ w ⟨v.val * u.val, Finset.mem_image₂_of_mem v.property u.property⟩

/-- Pointwise evaluation of the composed local rule `mulCompLocalRule`. -/
@[to_additive (attr := simp, grind =) compLocalRule_apply
/-- Pointwise evaluation of the composed local rule `compLocalRule`. -/]
theorem mulCompLocalRule_apply [DecidableEq G] (U V : Finset G) (f₁ : (U → A) → B)
    (f₂ : (V → B) → C) (w : Finset.image₂ (· * ·) V U → A) :
    mulCompLocalRule U V f₁ f₂ w =
      f₂ fun v ↦ f₁ fun u ↦ w ⟨v.val * u.val, Finset.mem_image₂_of_mem v.property u.property⟩ := rfl

/-- Composing two global sliding-block codes with windows `U` and `V` yields the global
sliding-block code on the product window `Finset.image₂ (· * ·) V U`. -/
@[to_additive slidingBlockCode_comp /-- Composing two global sliding-block codes with windows `U`
and `V` yields the global sliding-block code on `Finset.image₂ (· + ·) V U`. -/]
theorem mulSlidingBlockCode_comp [DecidableEq G] (U : Finset G) (f₁ : (U → A) → B)
    (V : Finset G) (f₂ : (V → B) → C) :
    mulSlidingBlockCode V f₂ ∘ mulSlidingBlockCode U f₁ =
      mulSlidingBlockCode (Finset.image₂ (· * ·) V U) (mulCompLocalRule U V f₁ f₂) :=
  funext fun _ ↦ funext fun _ ↦ by
    simp only [Function.comp_apply, mulSlidingBlockCode_apply, mulCompLocalRule_apply, mul_assoc]

/-- Pointwise form of `mulSlidingBlockCode_comp` on a configuration `x : G → A`. -/
@[to_additive (attr := simp) slidingBlockCode_slidingBlockCode
/-- Pointwise form of `slidingBlockCode_comp` on a configuration `x : G → A`. -/]
theorem mulSlidingBlockCode_mulSlidingBlockCode [DecidableEq G] (U : Finset G) (f₁ : (U → A) → B)
    (V : Finset G) (f₂ : (V → B) → C) (x : G → A) :
    mulSlidingBlockCode V f₂ (mulSlidingBlockCode U f₁ x) =
      mulSlidingBlockCode (Finset.image₂ (· * ·) V U) (mulCompLocalRule U V f₁ f₂) x :=
  congrFun (mulSlidingBlockCode_comp U f₁ V f₂) x

/-- Without decidable equality on `G`, any composition of two global sliding-block codes is a
global sliding-block code on some finite window `W : Finset G`. -/
@[to_additive exists_slidingBlockCode_comp /-- Without decidable equality on `G`, any composition of
two additive global sliding-block codes is a global sliding-block code on some `W : Finset G`. -/]
theorem exists_mulSlidingBlockCode_comp (U : Finset G) (f₁ : (U → A) → B)
    (V : Finset G) (f₂ : (V → B) → C) :
    ∃ (W : Finset G) (f₂₁ : (W → A) → C),
      mulSlidingBlockCode V f₂ ∘ mulSlidingBlockCode U f₁ = mulSlidingBlockCode W f₂₁ := by
  classical
  exact ⟨_, _, mulSlidingBlockCode_comp U f₁ V f₂⟩

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [DecidableEq G]

/-- Continuity of local rules `f₁` and `f₂` implies continuity of `mulCompLocalRule U V f₁ f₂`. -/
@[to_additive (attr := fun_prop) continuous_compLocalRule
/-- Continuity of local rules `f₁` and `f₂` implies continuity of `compLocalRule U V f₁ f₂`. -/]
theorem continuous_mulCompLocalRule (U V : Finset G) {f₁ : (U → A) → B} {f₂ : (V → B) → C}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous (mulCompLocalRule U V f₁ f₂) :=
  hf₂.comp <| continuous_pi fun v ↦ hf₁.comp <| continuous_pi fun u ↦
    continuous_apply (⟨v.val * u.val, Finset.mem_image₂_of_mem v.property u.property⟩ :
        Finset.image₂ (· * ·) V U)

end SingletonAndComposition

section CommMonoidCenterShift

variable {A G : Type*} [CommMonoid G]

/-- Over a commutative monoid `G`, every shift `mulShift g₀` equals the singleton evaluation code
on `{g₀}`. -/
@[to_additive slidingBlockCode_singleton_eq_shift /-- Over an additive commutative monoid `G`, every
shift `shift g₀` equals the singleton evaluation code on `{g₀}`. -/]
theorem mulSlidingBlockCode_singleton_eq_mulShift (g₀ : G) :
    mulSlidingBlockCode ({g₀} : Finset G)
      (fun w : ({g₀} : Finset G) → A ↦ w ⟨g₀, Finset.mem_singleton_self g₀⟩) =
      (mulShift g₀ : (G → A) → (G → A)) :=
  mulSlidingBlockCode_singleton_of_mem_center (Submonoid.mem_center_iff.mpr fun g ↦ mul_comm g g₀)

end CommMonoidCenterShift

section FactorImageSubshift

variable {A B G : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [T2Space B]
  [Monoid G]

/-- Over a compact alphabet `A` and Hausdorff `B`, the continuous image of `X` in `G → B` is
closed. -/
@[to_additive /-- Over a compact alphabet `A` and Hausdorff `B`, the continuous image of an additive
subshift `X` in `G → B` is closed. -/]
theorem MulSubshift.isClosed_range_of_continuous (X : MulSubshift A G) {Φ : X → (G → B)}
    (hcont : Continuous Φ) : IsClosed (range Φ) :=
  (isCompact_range hcont).isClosed

/-- Factor image subshift `Φ(X) ⊆ G → B` of `X` under a continuous shift-equivariant map `Φ`. -/
@[to_additive /-- Factor image subshift `Φ(X) ⊆ G → B` of an additive subshift `X` under a
continuous shift-equivariant map `Φ`. -/]
def MulSubshift.imageOfMorphism (X : MulSubshift A G) (Φ : X → (G → B))
    (hcont : Continuous Φ) (hequiv : IsMulShiftEquivariant X Φ) : MulSubshift B G where
  carrier := range Φ
  isClosed := X.isClosed_range_of_continuous hcont
  mapsTo := hequiv.mapsTo_mulShift_range

/-- Definitional expansion of `MulSubshift.imageOfMorphism`. -/
@[to_additive /-- Definitional expansion of `Subshift.imageOfMorphism`. -/]
theorem MulSubshift.imageOfMorphism_def (X : MulSubshift A G) (Φ : X → (G → B))
    (hcont : Continuous Φ) (hequiv : IsMulShiftEquivariant X Φ) :
    X.imageOfMorphism Φ hcont hequiv =
      ⟨range Φ, X.isClosed_range_of_continuous hcont, hequiv.mapsTo_mulShift_range⟩ := rfl

/-- The underlying set of `X.imageOfMorphism Φ hcont hequiv` is `Set.range Φ`. -/
@[to_additive (attr := simp, norm_cast)
/-- The underlying set of `X.imageOfMorphism Φ hcont hequiv` is `Set.range Φ`. -/]
theorem MulSubshift.coe_imageOfMorphism (X : MulSubshift A G) (Φ : X → (G → B))
    (hcont : Continuous Φ) (hequiv : IsMulShiftEquivariant X Φ) :
    ((X.imageOfMorphism Φ hcont hequiv : MulSubshift B G) : Set (G → B)) = range Φ := rfl

/-- Membership characterization for `X.imageOfMorphism Φ hcont hequiv`. -/
@[to_additive (attr := simp, grind =)
/-- Membership characterization for `Subshift.imageOfMorphism`. -/]
theorem MulSubshift.mem_imageOfMorphism_iff {X : MulSubshift A G} {Φ : X → (G → B)}
    {hcont : Continuous Φ} {hequiv : IsMulShiftEquivariant X Φ} {y : G → B} :
    y ∈ X.imageOfMorphism Φ hcont hequiv ↔ ∃ x : X, Φ x = y := Iff.rfl

/-- `Set.rangeFactorization Φ` restricts a continuous shift-equivariant map `Φ : X → (G → B)` to a
surjective factor map onto `X.imageOfMorphism Φ hcont hequiv`. -/
@[to_additive /-- `Set.rangeFactorization Φ` restricts a continuous shift-equivariant map
`Φ : X → (G → B)` to a surjective factor map onto `X.imageOfMorphism Φ hcont hequiv`. -/]
theorem MulSubshift.isFactorMap_rangeFactorization (X : MulSubshift A G) (Φ : X → (G → B))
    (hcont : Continuous Φ) (hequiv : IsMulShiftEquivariant X Φ) :
    X.IsFactorMap (X.imageOfMorphism Φ hcont hequiv) (rangeFactorization Φ) :=
  ⟨⟨hcont.subtype_mk mem_range_self, fun g x ↦ Subtype.ext (hequiv g x)⟩,
    fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩

end FactorImageSubshift

/-! ### The Curtis–Hedlund–Lyndon Theorem -/

section CurtisHedlundLyndonForward

variable {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]

private theorem exists_finset_open_pi_const {S : Set (G → A)} {ψ : S → B}
    (hψ : Continuous ψ) (x : S) :
    ∃ (U : Finset G) (u : G → Set A), (∀ i ∈ U, IsOpen (u i) ∧ x.val i ∈ u i) ∧
      ∀ x' : S, x'.val ∈ (↑U : Set G).pi u → ψ x' = ψ x := by
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp ((isOpen_discrete {ψ x}).preimage hψ)
  obtain ⟨U, u, hu, hpi⟩ := isOpen_pi_iff.mp hV_open x.val
    (show x ∈ Subtype.val ⁻¹' V from hV_eq.symm ▸ mem_singleton _)
  refine ⟨U, u, fun i hi ↦ hu i (Finset.mem_coe.mp hi), fun x' hx' ↦ mem_singleton_iff.mp ?_⟩
  exact show x' ∈ ψ ⁻¹' {ψ x} from hV_eq ▸ (hpi hx' : x' ∈ Subtype.val ⁻¹' V)

variable [CompactSpace A] [Monoid G]

/-- Forward implication of the **Curtis–Hedlund–Lyndon theorem** (at compact-alphabet generality):
every continuous shift-equivariant map `Φ : X → (G → B)` into a discrete alphabet `B` arises from
a finite window `U : Finset G` and a restricted local rule `f₀` on `X`. -/
@[to_additive /-- Forward implication of the **Curtis–Hedlund–Lyndon theorem** (at compact-alphabet
generality): every continuous shift-equivariant map `Φ : X → (G → B)` out of an additive subshift
`X` into a discrete alphabet `B` arises from a finite window `U` and a restricted local rule. -/]
theorem exists_restrictedSlidingBlockCode_of_continuous_of_isMulShiftEquivariant
    {X : MulSubshift A G} {Φ : X → (G → B)} (hcont : Continuous Φ)
    (hequiv : IsMulShiftEquivariant X Φ) :
    ∃ (U : Finset G) (f₀ : admissibleBlocks (X : Set (G → A)) U → B),
      Φ = X.restrictedSlidingBlockCode U f₀ := by
  classical
  let ψ : X → B := fun x ↦ Φ x 1
  choose Ux ux hux_open hux_eq using
    fun x : X ↦ exists_finset_open_pi_const ((continuous_apply 1).comp hcont) x
  let O : X → Set X := fun x ↦ Subtype.val ⁻¹' ((↑(Ux x) : Set G).pi (ux x))
  have hO_open : ∀ x : X, IsOpen (O x) := fun x ↦
    (isOpen_set_pi (Ux x).finite_toSet fun i hi ↦ (hux_open x i hi).1).preimage
      continuous_subtypeVal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO_open fun x _ ↦
    mem_iUnion.mpr ⟨x, fun i hi ↦ (hux_open x i (Finset.mem_coe.mp hi)).2⟩
  let U : Finset G := t.biUnion Ux
  have hψ_const : ∀ x₁ x₂ : X, (fun u : U ↦ x₁.val u.val) = (fun u : U ↦ x₂.val u.val) →
      ψ x₁ = ψ x₂ := fun x₁ x₂ heq ↦ by
    obtain ⟨z, hzt, hx₁O⟩ := mem_iUnion₂.mp (ht (mem_univ x₁))
    refine (hux_eq z x₁ hx₁O).trans (hux_eq z x₂ (fun i hi ↦ ?_)).symm
    rw [← congrFun heq ⟨i, Finset.subset_biUnion_of_mem Ux hzt (Finset.mem_coe.mp hi)⟩]
    exact hx₁O i hi
  refine ⟨U, fun w ↦ ψ ⟨Classical.choose w.property, (Classical.choose_spec w.property).1⟩, ?_⟩
  ext x g
  have hw := X.shiftedBlock_mem_admissibleBlocks U x g
  rw [MulSubshift.restrictedSlidingBlockCode_apply,
    hψ_const _ (X.restrictShift g x) (Classical.choose_spec hw).2]
  simpa only [ψ, mulShift_apply, mul_one] using (congrFun (hequiv g x) 1).symm

end CurtisHedlundLyndonForward

section CurtisHedlundLyndon

variable {A B G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  [TopologicalSpace B] [DiscreteTopology B] [Monoid G]

/-- **Curtis–Hedlund–Lyndon Theorem** (unconditional restricted-rule form): over a finite discrete
alphabet `A` and discrete alphabet `B`, `Φ : X → (G → B)` is continuous and shift-equivariant if
and only if `Φ = X.restrictedSlidingBlockCode U f₀` for some `U : Finset G` and restricted local
rule `f₀` (holding unconditionally, including when `B` or `X` is empty). -/
@[to_additive /-- **Curtis–Hedlund–Lyndon Theorem** (unconditional restricted-rule form): over a
finite discrete alphabet `A` and discrete alphabet `B`, `Φ : X → (G → B)` out of an additive
subshift `X` is continuous and shift-equivariant iff `Φ = X.restrictedSlidingBlockCode U f₀` for
some `U` and `f₀`. -/]
theorem continuous_and_isMulShiftEquivariant_iff_restricted (X : MulSubshift A G)
    (Φ : X → (G → B)) :
    (Continuous Φ ∧ IsMulShiftEquivariant X Φ) ↔
      ∃ (U : Finset G) (f₀ : admissibleBlocks (X : Set (G → A)) U → B),
        Φ = X.restrictedSlidingBlockCode U f₀ :=
  ⟨fun ⟨hcont, hequiv⟩ ↦
      exists_restrictedSlidingBlockCode_of_continuous_of_isMulShiftEquivariant hcont hequiv,
    fun ⟨U, f₀, hΦ⟩ ↦ hΦ ▸
      ⟨X.continuous_restrictedSlidingBlockCode_of_discrete U f₀,
        X.isMulShiftEquivariant_restrictedSlidingBlockCode U f₀⟩⟩

/-- **Curtis–Hedlund–Lyndon Theorem** (ambient local-rule form under `[Nonempty B]`): when `B` is
nonempty, `Φ : X → (G → B)` is continuous and shift-equivariant if and only if it is the
restriction to `X` of `mulSlidingBlockCode U f` for some `U : Finset G` and `f : (U → A) → B`. -/
@[to_additive continuous_and_isShiftEquivariant_iff_exists_slidingBlockCode
/-- **Curtis–Hedlund–Lyndon Theorem** (ambient local-rule form under `[Nonempty B]`): when `B` is
nonempty, `Φ : X → (G → B)` out of an additive subshift `X` is continuous and shift-equivariant iff
it is the restriction to `X` of `slidingBlockCode U f` for some `U` and `f : (U → A) → B`. -/]
theorem continuous_and_isMulShiftEquivariant_iff_exists_mulSlidingBlockCode [Nonempty B]
    (X : MulSubshift A G) (Φ : X → (G → B)) :
    (Continuous Φ ∧ IsMulShiftEquivariant X Φ) ↔
      ∃ (U : Finset G) (f : (U → A) → B), ∀ x : X, Φ x = mulSlidingBlockCode U f x.val := by
  simp only [continuous_and_isMulShiftEquivariant_iff_restricted,
    X.exists_restrictedSlidingBlockCode_iff_exists_mulSlidingBlockCode]

/-- **Curtis–Hedlund–Lyndon Theorem** for nonempty subshifts `X` (requiring no explicit
`[Nonempty B]` assumption). -/
@[to_additive /-- **Curtis–Hedlund–Lyndon Theorem** for nonempty additive subshifts `X` (requiring
no explicit `[Nonempty B]` assumption). -/]
theorem continuous_and_isMulShiftEquivariant_iff_of_nonempty {X : MulSubshift A G}
    (hX : (X : Set (G → A)).Nonempty) (Φ : X → (G → B)) :
    (Continuous Φ ∧ IsMulShiftEquivariant X Φ) ↔
      ∃ (U : Finset G) (f : (U → A) → B), ∀ x : X, Φ x = mulSlidingBlockCode U f x.val :=
  have := X.nonempty_codomain_of_nonempty hX Φ
  continuous_and_isMulShiftEquivariant_iff_exists_mulSlidingBlockCode X Φ

/-- **Curtis–Hedlund–Lyndon Theorem** on the ambient full shift `(G → A) → (G → B)` (unconditional,
requiring no `Nonempty` assumption on `A` or `B`). -/
@[to_additive continuous_and_shift_comm_iff_exists_slidingBlockCode
/-- **Curtis–Hedlund–Lyndon Theorem** on the ambient full shift `(G → A) → (G → B)` (unconditional,
requiring no `Nonempty` assumption on `A` or `B`). -/]
theorem continuous_and_mulShift_comm_iff_exists_mulSlidingBlockCode (Φ : (G → A) → (G → B)) :
    (Continuous Φ ∧ ∀ (g : G) (x : G → A), Φ (mulShift g x) = mulShift g (Φ x)) ↔
      ∃ (U : Finset G) (f : (U → A) → B), Φ = mulSlidingBlockCode U f := by
  refine ⟨fun ⟨hcont, hequiv⟩ ↦ ?_, fun ⟨U, f, hΦ⟩ ↦ hΦ ▸
    ⟨continuous_mulSlidingBlockCode_of_discrete U f, mulSlidingBlockCode_mulShift U f⟩⟩
  by_cases hA : Nonempty A
  · obtain ⟨a₀⟩ := hA
    have : Nonempty B := ⟨Φ (fun _ ↦ a₀) 1⟩
    obtain ⟨U, f, hf⟩ :=
      (continuous_and_isMulShiftEquivariant_iff_exists_mulSlidingBlockCode
        (⊤ : MulSubshift A G) fun x ↦ Φ x.val).mp
        ⟨hcont.comp continuous_subtypeVal, fun g x ↦ hequiv g x.val⟩
    exact ⟨U, f, funext fun x ↦ hf ⟨x, trivial⟩⟩
  · have : IsEmpty A := not_nonempty_iff.mp hA
    exact ⟨{1}, fun w ↦ isEmptyElim (w ⟨1, Finset.mem_singleton_self 1⟩),
      funext fun x ↦ isEmptyElim (x 1)⟩

/-- Subshift-morphism **Curtis–Hedlund–Lyndon characterization** (unconditional restricted-rule
form) for `Ψ : X → Y`. -/
@[to_additive /-- Subshift-morphism **Curtis–Hedlund–Lyndon characterization** (unconditional
restricted-rule form) for `Ψ : X → Y` between additive subshifts. -/]
theorem MulSubshift.isMorphism_iff_exists_restrictedSlidingBlockCode (X : MulSubshift A G)
    (Y : MulSubshift B G) (Ψ : X → Y) :
    X.IsMorphism Y Ψ ↔
      ∃ (U : Finset G) (f₀ : admissibleBlocks (X : Set (G → A)) U → B),
        ∀ x : X, (Ψ x : G → B) = X.restrictedSlidingBlockCode U f₀ x := by
  rw [MulSubshift.isMorphism_iff_continuous_and_isMulShiftEquivariant,
    continuous_and_isMulShiftEquivariant_iff_restricted]
  simp only [funext_iff, Function.comp_apply]

/-- Subshift-morphism **Curtis–Hedlund–Lyndon characterization** (ambient local-rule form under
`[Nonempty B]`) for `Ψ : X → Y`. -/
@[to_additive isMorphism_iff_exists_slidingBlockCode /-- Subshift-morphism
**Curtis–Hedlund–Lyndon characterization** (ambient local-rule form under `[Nonempty B]`) for
`Ψ : X → Y` between additive subshifts. -/]
theorem MulSubshift.isMorphism_iff_exists_mulSlidingBlockCode [Nonempty B] (X : MulSubshift A G)
    (Y : MulSubshift B G) (Ψ : X → Y) :
    X.IsMorphism Y Ψ ↔
      ∃ (U : Finset G) (f : (U → A) → B), ∀ x : X, (Ψ x : G → B) = mulSlidingBlockCode U f x.val :=
  MulSubshift.isMorphism_iff_continuous_and_isMulShiftEquivariant.trans
    (continuous_and_isMulShiftEquivariant_iff_exists_mulSlidingBlockCode X (Subtype.val ∘ Ψ))

end CurtisHedlundLyndon

/-! ### Non-vacuity and hypothesis-separation witnesses on `ℕ → Bool` and `ℕ → ℕ` -/

section SeparationWitnesses

/-- The `2`-block XOR local rule on `{0, 1} ⊆ ℕ` sending `w` to `bne (w 0) (w 1)`. -/
def parityLocalRule (w : ({0, 1} : Finset ℕ) → Bool) : Bool :=
  bne (w ⟨0, by simp⟩) (w ⟨1, by simp⟩)

/-- Pointwise evaluation of `parityLocalRule`. -/
@[simp, grind =]
theorem parityLocalRule_apply (w : ({0, 1} : Finset ℕ) → Bool) :
    parityLocalRule w = bne (w ⟨0, by simp⟩) (w ⟨1, by simp⟩) := rfl

/-- The `2`-block XOR sliding-block code `n ↦ bne (x n) (x (n + 1))` on `ℕ → Bool`. -/
def parityBlockCode : (ℕ → Bool) → (ℕ → Bool) := slidingBlockCode {0, 1} parityLocalRule

/-- Definitional expansion of `parityBlockCode`. -/
theorem parityBlockCode_def : parityBlockCode = slidingBlockCode {0, 1} parityLocalRule := rfl

/-- Pointwise evaluation of `parityBlockCode x` at coordinate `n`. -/
@[simp, grind =]
theorem parityBlockCode_apply (x : ℕ → Bool) (n : ℕ) :
    parityBlockCode x n = bne (x n) (x (n + 1)) := by simp [parityBlockCode]

/-- `parityBlockCode` is continuous, shift-commuting, surjective, and `2`-to-`1` (not injective),
separating surjective factor maps from topological conjugacies. -/
theorem continuous_surjective_not_injective_parityBlockCode :
    Continuous parityBlockCode ∧
      (∀ (k : ℕ) (x : ℕ → Bool), parityBlockCode (shift k x) = shift k (parityBlockCode x)) ∧
      Function.Surjective parityBlockCode ∧ ¬ Function.Injective parityBlockCode := by
  refine ⟨continuous_slidingBlockCode_of_discrete {0, 1} parityLocalRule,
    slidingBlockCode_shift {0, 1} parityLocalRule, fun y ↦ ?_, fun hinj ↦ ?_⟩
  · let x : ℕ → Bool := Nat.rec false fun n acc ↦ bne acc (y n)
    refine ⟨x, funext fun n ↦ ?_⟩
    rw [parityBlockCode_apply]
    change bne (x n) (bne (x n) (y n)) = y n
    cases x n <;> cases y n <;> rfl
  · have heq : parityBlockCode (fun _ ↦ false) = parityBlockCode (fun _ ↦ true) :=
      funext fun _ ↦ by simp
    exact Bool.false_ne_true (congrFun (hinj heq) 0)

/-- Non-identity involutive `1`-block topological conjugacy on `(⊤ : Subshift Bool ℕ)` negating
each coordinate. -/
def bitFlipEquiv : SubshiftEquiv (⊤ : Subshift Bool ℕ) (⊤ : Subshift Bool ℕ) :=
  let f : (({0} : Finset ℕ) → Bool) → Bool := fun w ↦ !(w ⟨0, Finset.mem_singleton_self 0⟩)
  have hcont : Continuous fun x : (⊤ : Subshift Bool ℕ) ↦
      (⟨slidingBlockCode {0} f x.val, trivial⟩ : (⊤ : Subshift Bool ℕ)) :=
    ((continuous_slidingBlockCode_of_discrete {0} f).comp continuous_subtypeVal).subtype_mk _
  SubshiftEquiv.ofEquiv
    { toFun := fun x ↦ ⟨slidingBlockCode {0} f x.val, trivial⟩
      invFun := fun x ↦ ⟨slidingBlockCode {0} f x.val, trivial⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun n ↦ by simp [f]
      right_inv := fun x ↦ Subtype.ext <| funext fun n ↦ by simp [f] }
    hcont hcont (fun g x ↦ Subtype.ext <| by simpa using slidingBlockCode_shift {0} f g x.val)

/-- Pointwise evaluation of `bitFlipEquiv x` at coordinate `n`. -/
@[simp, grind =]
theorem coe_bitFlipEquiv_apply (x : (⊤ : Subshift Bool ℕ)) (n : ℕ) :
    (bitFlipEquiv x : ℕ → Bool) n = !(x.val n) := by simp [bitFlipEquiv]

/-- `bitFlipEquiv` is distinct from the identity conjugacy `SubshiftEquiv.refl`. -/
theorem bitFlipEquiv_ne_refl : bitFlipEquiv ≠ SubshiftEquiv.refl (⊤ : Subshift Bool ℕ) := by
  intro h
  have hval := congrArg (fun e ↦ (e ⟨fun _ ↦ false, trivial⟩ : ℕ → Bool) 0) h
  simp at hval

/-- Continuous map `(⊤ : Subshift Bool ℕ) → (ℕ → Bool)` freezing every output coordinate to `x 0`,
separating continuity from shift-equivariance. -/
def freezeZeroMap (x : (⊤ : Subshift Bool ℕ)) : ℕ → Bool := fun _ ↦ x.val 0

/-- Definitional expansion of `freezeZeroMap`. -/
theorem freezeZeroMap_def (x : (⊤ : Subshift Bool ℕ)) : freezeZeroMap x = fun _ ↦ x.val 0 := rfl

/-- Pointwise evaluation of `freezeZeroMap x` at coordinate `n`. -/
@[simp, grind =]
theorem freezeZeroMap_apply (x : (⊤ : Subshift Bool ℕ)) (n : ℕ) : freezeZeroMap x n = x.val 0 := rfl

/-- `freezeZeroMap` is continuous on `(⊤ : Subshift Bool ℕ)` and **not** shift-equivariant. -/
theorem continuous_and_not_isShiftEquivariant_freezeZeroMap :
    Continuous freezeZeroMap ∧ ¬ IsShiftEquivariant (⊤ : Subshift Bool ℕ) freezeZeroMap := by
  refine ⟨continuous_pi fun _ ↦ (continuous_apply 0).comp continuous_subtypeVal, fun heq ↦ ?_⟩
  have h0 := congrFun (heq 1 ⟨fun n ↦ decide (n = 0), trivial⟩) 0
  simp at h0

/-- Shift-equivariant map `(⊤ : Subshift Bool ℕ) → (ℕ → Bool)` detecting whether the `n`-th tail
`shift n x` is identically `false`, separating shift-equivariance from continuity. -/
def tailZeroDetector (x : (⊤ : Subshift Bool ℕ)) : ℕ → Bool := by
  classical
  exact fun n ↦ decide (shift n x.val = fun _ ↦ false)

/-- Definitional expansion of `tailZeroDetector`. -/
theorem tailZeroDetector_def (x : (⊤ : Subshift Bool ℕ)) :
    tailZeroDetector x =
      have := Classical.propDecidable
      fun n ↦ decide (shift n x.val = fun _ ↦ false) := rfl

/-- `tailZeroDetector x n` is `true` if and only if `shift n x.1` is identically `false`. -/
@[simp, grind =]
theorem tailZeroDetector_eq_true_iff {x : (⊤ : Subshift Bool ℕ)} {n : ℕ} :
    tailZeroDetector x n = true ↔ shift n x.val = fun _ ↦ false := by
  classical
  simp [tailZeroDetector]

/-- `tailZeroDetector` is shift-equivariant on `(⊤ : Subshift Bool ℕ)` and **not** continuous. -/
theorem isShiftEquivariant_and_not_continuous_tailZeroDetector :
    IsShiftEquivariant (⊤ : Subshift Bool ℕ) tailZeroDetector ∧ ¬ Continuous tailZeroDetector := by
  have hequiv : IsShiftEquivariant (⊤ : Subshift Bool ℕ) tailZeroDetector := fun k x ↦
    funext fun n ↦ Bool.eq_iff_iff.mpr <| by
      rw [tailZeroDetector_eq_true_iff, Subshift.coe_restrictShift, shift_apply,
        tailZeroDetector_eq_true_iff, ← shift_add k n x.val]
  refine ⟨hequiv, fun hcont ↦ ?_⟩
  obtain ⟨U, f, hf⟩ := (continuous_and_isShiftEquivariant_iff_exists_slidingBlockCode
    (⊤ : Subshift Bool ℕ) tailZeroDetector).mp ⟨hcont, hequiv⟩
  let M : ℕ := U.sup id + 1
  let x₀ : (⊤ : Subshift Bool ℕ) := ⟨fun _ ↦ false, trivial⟩
  let x₁ : (⊤ : Subshift Bool ℕ) := ⟨fun n ↦ decide (n = M), trivial⟩
  have hblock : slidingBlockCode U f x₀.val 0 = slidingBlockCode U f x₁.val 0 :=
    slidingBlockCode_apply_congr f fun u hu ↦ by
      simp [x₀, x₁, (Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hu)) : u ≠ M)]
  have hdet : tailZeroDetector x₀ 0 = tailZeroDetector x₁ 0 := by rw [hf x₀, hf x₁, hblock]
  have hx₀ : tailZeroDetector x₀ 0 = true := by simp [x₀]
  have hM := congrFun (tailZeroDetector_eq_true_iff.mp (hdet ▸ hx₀)) M
  simp [x₁] at hM

/-- Self-map `x ↦ (n ↦ x (n + x n))` on the infinite-alphabet full shift `ℕ → ℕ`, witnessing that
`[Finite A]` cannot be omitted from the Curtis–Hedlund–Lyndon theorem. -/
def unboundedLookaheadMap (x : ℕ → ℕ) : ℕ → ℕ := fun n ↦ x (n + x n)

/-- Definitional expansion of `unboundedLookaheadMap`. -/
theorem unboundedLookaheadMap_def (x : ℕ → ℕ) : unboundedLookaheadMap x = fun n ↦ x (n + x n) := rfl

/-- Pointwise evaluation of `unboundedLookaheadMap x` at coordinate `n`. -/
@[simp, grind =]
theorem unboundedLookaheadMap_apply (x : ℕ → ℕ) (n : ℕ) :
    unboundedLookaheadMap x n = x (n + x n) := rfl

/-- Over the infinite discrete alphabet `ℕ`, `unboundedLookaheadMap` is continuous and commutes
with `shift`, yet does **not** equal `slidingBlockCode U f` for any finite window `U : Finset ℕ`. -/
theorem continuous_and_shift_and_not_slidingBlockCode_unboundedLookaheadMap :
    Continuous unboundedLookaheadMap ∧
      (∀ (k : ℕ) (x : ℕ → ℕ),
        unboundedLookaheadMap (shift k x) = shift k (unboundedLookaheadMap x)) ∧
      ¬ ∃ (U : Finset ℕ) (f : (U → ℕ) → ℕ),
        unboundedLookaheadMap = slidingBlockCode U f := by
  refine ⟨continuous_pi fun n ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_,
    fun k x ↦ funext fun n ↦ by simp [Nat.add_assoc], ?_⟩
  · refine Filter.tendsto_iff_forall_eventually_mem.mpr fun V hV ↦ Filter.mem_of_superset
      ((isOpen_cylinder ({n, n + x n} : Finset ℕ) x).mem_nhds fun _ _ ↦ rfl) fun y hy ↦ ?_
    change y (n + y n) ∈ V
    rw [hy n (by simp), hy (n + x n) (by simp)]
    exact mem_of_mem_nhds hV
  · rintro ⟨U, f, hf⟩
    let M : ℕ := U.sup id + 1
    let x₀ : ℕ → ℕ := fun k ↦ if k = 0 then M else 0
    let x₁ : ℕ → ℕ := fun k ↦ if k = 0 then M else if k = M then 1 else 0
    have hblock : slidingBlockCode U f x₀ 0 = slidingBlockCode U f x₁ 0 :=
      slidingBlockCode_apply_congr f fun u hu ↦ by
        simp [x₀, x₁, (Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hu)) : u ≠ M)]
    have hval : unboundedLookaheadMap x₀ 0 = unboundedLookaheadMap x₁ 0 := by rw [hf, hblock]
    have hM : M ≠ 0 := by omega
    simp [x₀, x₁, hM] at hval

end SeparationWitnesses

end SymbolicDynamics.FullShift
