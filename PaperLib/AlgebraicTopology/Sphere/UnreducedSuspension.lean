module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Equiv

import TauCeti.Topology.Homotopy.Quotient

/-!
# Unreduced Suspensions of Topological Spaces

This module constructs the unreduced suspension $SX$ of an arbitrary topological space $X$ on the
canonical raw carrier $\mathrm{Bool} \oplus (I \times X)$ so that $SX$ behaves uniformly for both
nonempty and empty spaces (with $S\varnothing \simeq_t \mathrm{Bool}$ discrete on two poles), and
develops its universal descent API, polar time-reversal involution, point-set separation and
path-connectedness properties, and homotopy functoriality.

## Main declarations

- `TauCeti.unreducedSuspensionRel`, `TauCeti.unreducedSuspensionSetoid`,
  `TauCeti.UnreducedSuspension`: the explicit endpoint-collapsing relation and setoid on
  `Bool ⊕ (I × X)` and the quotient topological space $SX$.
- `TauCeti.UnreducedSuspension.north`, `TauCeti.UnreducedSuspension.south`,
  `TauCeti.UnreducedSuspension.mk`, `TauCeti.UnreducedSuspension.inductionOn`: polar points,
  bundled meridian map `C(I × X, UnreducedSuspension X)`, induction principle, and exact equality
  `iff` characterizations (`north_ne_south`, `mk_eq_north_iff`, `mk_eq_south_iff`, `mk_eq_mk_iff`).
- `TauCeti.UnreducedSuspension.desc`, `TauCeti.UnreducedSuspension.continuousMap_ext`,
  `TauCeti.UnreducedSuspension.desc_unique`, `TauCeti.UnreducedSuspension.map`,
  `TauCeti.UnreducedSuspension.flip`, `TauCeti.UnreducedSuspension.height`: universal descent out
  of $SX$, continuous-map extensionality, covariant functoriality, polar time-reversal
  homeomorphism swapping `north` and `south` via `unitInterval.symm`, and the canonical continuous
  height projection `C(UnreducedSuspension X, I)`.
- `TauCeti.UnreducedSuspension.eq_north_or_eq_south_of_isEmpty`,
  `TauCeti.UnreducedSuspension.instDiscreteTopology`,
  `TauCeti.UnreducedSuspension.homeomorphBoolOfIsEmpty`,
  `TauCeti.UnreducedSuspension.mk_surjective`, `TauCeti.UnreducedSuspension.isQuotientMap_mk`,
  `TauCeti.UnreducedSuspension.instNontrivial`, `TauCeti.UnreducedSuspension.instCompactSpace`,
  `TauCeti.UnreducedSuspension.instT2Space`, `TauCeti.UnreducedSuspension.instPathConnectedSpace`,
  `TauCeti.UnreducedSuspension.pathConnectedSpace_iff`: two-pole discrete topology and boundary
  homeomorphism $S\varnothing \simeq_t \mathrm{Bool}$ for empty $X$, meridian quotient map property
  for nonempty $X$, nontriviality, compactness, general $T_2$ separation without compactness
  hypotheses, and the sharp `PathConnectedSpace (UnreducedSuspension X) ↔ Nonempty X`
  characterization with concrete `[Nontrivial]` positive and negative witnesses.
- `ContinuousMap.Homotopy.unreducedSuspension`, `ContinuousMap.Homotopic.unreducedSuspension`,
  `ContinuousMap.HomotopyEquiv.unreducedSuspensionCongr`,
  `Homeomorph.unreducedSuspensionCongr`: homotopy invariance, homotopy-equivalence congruence, and
  homeomorphism congruence for `UnreducedSuspension`.
-/

public section

noncomputable section

open Metric Set Topology unitInterval

universe u v w

namespace TauCeti

section Carrier

/-- Canonical representative normalizer on `Bool ⊕ (I × X)` collapsing `{0} × X` to `.inl true`
(the north pole) and `{1} × X` to `.inl false` (the south pole). -/
private def unreducedSuspensionNormalize {X : Type u} (a : Bool ⊕ (I × X)) : Bool ⊕ (I × X) :=
  match a with
  | .inl b => .inl b
  | .inr p => if p.1 = 0 then .inl true else if p.1 = 1 then .inl false else .inr p

/-- The endpoint-collapsing relation on `Bool ⊕ (I × X)` identifying `(0, x)` with `.inl true`
and `(1, x)` with `.inl false`. -/
def unreducedSuspensionRel (X : Type u) (a b : Bool ⊕ (I × X)) : Prop :=
  a = b ∨
    match a, b with
    | .inl true, .inr p => p.1 = 0
    | .inr p, .inl true => p.1 = 0
    | .inl false, .inr p => p.1 = 1
    | .inr p, .inl false => p.1 = 1
    | .inr p, .inr q => (p.1 = 0 ∧ q.1 = 0) ∨ (p.1 = 1 ∧ q.1 = 1)
    | _, _ => False

/-- Explicit piecewise formula for `TauCeti.unreducedSuspensionRel`. -/
theorem unreducedSuspensionRel_def (X : Type u) (a b : Bool ⊕ (I × X)) :
    unreducedSuspensionRel X a b =
      (a = b ∨
        match a, b with
        | .inl true, .inr p => p.1 = 0
        | .inr p, .inl true => p.1 = 0
        | .inl false, .inr p => p.1 = 1
        | .inr p, .inl false => p.1 = 1
        | .inr p, .inr q => (p.1 = 0 ∧ q.1 = 0) ∨ (p.1 = 1 ∧ q.1 = 1)
        | _, _ => False) := by rfl

/-- Positive witness for `TauCeti.unreducedSuspensionRel`: the relation is reflexive on every point
of `Bool ⊕ (I × X)`. -/
theorem unreducedSuspensionRel_refl (X : Type u) (a : Bool ⊕ (I × X)) :
    unreducedSuspensionRel X a a :=
  .inl rfl

/-- Negative witness for `TauCeti.unreducedSuspensionRel`: the north-pole representative
`.inl true` and south-pole representative `.inl false` are never related. -/
theorem not_unreducedSuspensionRel_inl_true_inl_false (X : Type u) :
    ¬ unreducedSuspensionRel X (.inl true) (.inl false) := by
  rw [unreducedSuspensionRel_def]
  simp

private lemma unreducedSuspensionRel_iff_normalize {X : Type u} {a b : Bool ⊕ (I × X)} :
    unreducedSuspensionRel X a b ↔
      unreducedSuspensionNormalize a = unreducedSuspensionNormalize b := by
  rcases a with ((_ | _) | ⟨s, x⟩) <;> rcases b with ((_ | _) | ⟨t, y⟩) <;>
    simp only [unreducedSuspensionRel, unreducedSuspensionNormalize]
  all_goals try split_ifs
  all_goals simp_all [Prod.ext_iff, eq_comm, (zero_ne_one : (0 : I) ≠ 1)]

/-- The equivalence relation on `Bool ⊕ (I × X)` defining the unreduced suspension of `X`. -/
def unreducedSuspensionSetoid (X : Type u) : Setoid (Bool ⊕ (I × X)) where
  r := unreducedSuspensionRel X
  iseqv :=
    { refl _ := .inl rfl
      symm h := unreducedSuspensionRel_iff_normalize.2
        (unreducedSuspensionRel_iff_normalize.1 h).symm
      trans h₁ h₂ := unreducedSuspensionRel_iff_normalize.2
        ((unreducedSuspensionRel_iff_normalize.1 h₁).trans
          (unreducedSuspensionRel_iff_normalize.1 h₂)) }

/-- The relation of `unreducedSuspensionSetoid X` coincides with `unreducedSuspensionRel X`. -/
@[simp, grind =]
theorem unreducedSuspensionSetoid_rel_iff {X : Type u} {a b : Bool ⊕ (I × X)} :
    unreducedSuspensionSetoid X a b ↔ unreducedSuspensionRel X a b := by rfl

/-- The **unreduced suspension** $SX$ of a type $X$, defined as the quotient of
`Bool ⊕ (I × X)` identifying `(0, x)` with `.inl true` (the north pole) and `(1, x)` with
`.inl false` (the south pole). When $X$ is empty, $SX$ has two distinct points corresponding to
the two poles. -/
@[expose]
def UnreducedSuspension (X : Type u) : Type u :=
  Quotient (unreducedSuspensionSetoid X)

namespace UnreducedSuspension

/-- Quotient topology on `UnreducedSuspension X` induced from `Bool ⊕ (I × X)`. -/
instance instTopologicalSpace (X : Type u) [TopologicalSpace X] :
    TopologicalSpace (UnreducedSuspension X) :=
  inferInstanceAs (TopologicalSpace (Quotient (unreducedSuspensionSetoid X)))

/-- The north pole of `UnreducedSuspension X`, represented by `Sum.inl true`. -/
def north {X : Type u} : UnreducedSuspension X :=
  Quotient.mk (unreducedSuspensionSetoid X) (.inl true)

/-- Quotient-class definition of `TauCeti.UnreducedSuspension.north`. -/
theorem north_def (X : Type u) :
    (north : UnreducedSuspension X) = Quotient.mk (unreducedSuspensionSetoid X) (.inl true) := by
  rfl

/-- The south pole of `UnreducedSuspension X`, represented by `Sum.inl false`. -/
def south {X : Type u} : UnreducedSuspension X :=
  Quotient.mk (unreducedSuspensionSetoid X) (.inl false)

/-- Quotient-class definition of `TauCeti.UnreducedSuspension.south`. -/
theorem south_def (X : Type u) :
    (south : UnreducedSuspension X) = Quotient.mk (unreducedSuspensionSetoid X) (.inl false) := by
  rfl

/-- The north and south poles of `UnreducedSuspension X` are distinct for every `X`. -/
@[simp]
theorem north_ne_south {X : Type u} : (north : UnreducedSuspension X) ≠ south := by
  intro h
  have hrel := unreducedSuspensionRel_iff_normalize.1 (Quotient.exact h)
  simp [unreducedSuspensionNormalize] at hrel

/-- Symmetry form of `TauCeti.UnreducedSuspension.north_ne_south`. -/
@[simp]
theorem south_ne_north {X : Type u} : (south : UnreducedSuspension X) ≠ north :=
  north_ne_south.symm

/-- Every unreduced suspension has at least two distinct points (`north` and `south`). -/
instance instNontrivial (X : Type u) : Nontrivial (UnreducedSuspension X) :=
  ⟨⟨north, south, north_ne_south⟩⟩

/-- When `X` is empty, every point of `UnreducedSuspension X` is either `north` or `south`. -/
theorem eq_north_or_eq_south_of_isEmpty {X : Type u} [IsEmpty X] (z : UnreducedSuspension X) :
    z = north ∨ z = south := by
  induction z using Quotient.ind with
  | _ a =>
    rcases a with ((_ | _) | ⟨_, x⟩)
    · exact .inr rfl
    · exact .inl rfl
    · exact isEmptyElim x

end UnreducedSuspension

end Carrier

namespace UnreducedSuspension

section BasicAPI

variable {X : Type u} [TopologicalSpace X]

/-- The canonical continuous meridian map `I × X → UnreducedSuspension X` sending `(t, x)` to its
equivalence class in the unreduced suspension. -/
def mk : C(I × X, UnreducedSuspension X) :=
  ⟨fun p ↦ Quotient.mk (unreducedSuspensionSetoid X) (.inr p),
    continuous_quot_mk.comp continuous_inr⟩

/-- Quotient-class formula for `TauCeti.UnreducedSuspension.mk`. -/
theorem mk_def (p : I × X) :
    mk p = (Quotient.mk (unreducedSuspensionSetoid X) (.inr p) : UnreducedSuspension X) := by rfl

/-- At time `0`, the meridian map collapses every point `x : X` to `north`. -/
@[simp, grind =]
theorem mk_zero (x : X) : mk (0, x) = (north : UnreducedSuspension X) := by
  exact Quotient.sound
    (unreducedSuspensionRel_iff_normalize.2 (by simp [unreducedSuspensionNormalize]))

/-- At time `1`, the meridian map collapses every point `x : X` to `south`. -/
@[simp, grind =]
theorem mk_one (x : X) : mk (1, x) = (south : UnreducedSuspension X) := by
  exact Quotient.sound
    (unreducedSuspensionRel_iff_normalize.2 (by simp [unreducedSuspensionNormalize]))

/-- Induction principle for `UnreducedSuspension X` into `Prop`, covering `north`, `south`, and
cylinder points `mk p`. -/
@[elab_as_elim]
theorem inductionOn {motive : UnreducedSuspension X → Prop} (z : UnreducedSuspension X)
    (north : motive north) (south : motive south) (mk : ∀ p : I × X, motive (mk p)) :
    motive z := by
  induction z using Quotient.ind with
  | _ a =>
    rcases a with ((_ | _) | p)
    · exact south
    · exact north
    · exact mk p

/-- A meridian point `mk p` equals `north` if and only if its time coordinate is `0`. -/
@[simp, grind =]
theorem mk_eq_north_iff {p : I × X} : mk p = north ↔ p.1 = 0 := by
  change Quotient.mk (unreducedSuspensionSetoid X) (.inr p) =
    Quotient.mk (unreducedSuspensionSetoid X) (.inl true) ↔ p.1 = 0
  rw [Quotient.eq, unreducedSuspensionSetoid_rel_iff, unreducedSuspensionRel_iff_normalize]
  simp only [unreducedSuspensionNormalize]
  split_ifs with h0 h1 <;> simp_all

/-- A meridian point `mk p` equals `south` if and only if its time coordinate is `1`. -/
@[simp, grind =]
theorem mk_eq_south_iff {p : I × X} : mk p = south ↔ p.1 = 1 := by
  change Quotient.mk (unreducedSuspensionSetoid X) (.inr p) =
    Quotient.mk (unreducedSuspensionSetoid X) (.inl false) ↔ p.1 = 1
  rw [Quotient.eq, unreducedSuspensionSetoid_rel_iff, unreducedSuspensionRel_iff_normalize]
  simp only [unreducedSuspensionNormalize]
  split_ifs with h0 h1 <;> simp_all [(zero_ne_one : (0 : I) ≠ 1)]

/-- Two meridian points `mk p` and `mk q` coincide if and only if `p = q`, both have time
coordinate `0`, or both have time coordinate `1`. -/
@[grind =]
theorem mk_eq_mk_iff {p q : I × X} :
    mk p = mk q ↔ p = q ∨ (p.1 = 0 ∧ q.1 = 0) ∨ (p.1 = 1 ∧ q.1 = 1) := by
  change Quotient.mk (unreducedSuspensionSetoid X) (.inr p) =
    Quotient.mk (unreducedSuspensionSetoid X) (.inr q) ↔ _
  rw [Quotient.eq, unreducedSuspensionSetoid_rel_iff]
  simp [unreducedSuspensionRel]

end BasicAPI

section DescAndMap

variable {X : Type u} {Y : Type v} {Z : Type w}

private lemma sumElim_normalize_eq (y₁ y₀ : Y) (f : I × X → Y)
    (hf₀ : ∀ x, f (0, x) = y₁) (hf₁ : ∀ x, f (1, x) = y₀) (c : Bool ⊕ (I × X)) :
    Sum.elim (fun b : Bool ↦ if b then y₁ else y₀) f (unreducedSuspensionNormalize c) =
      Sum.elim (fun b : Bool ↦ if b then y₁ else y₀) f c := by
  rcases c with ((_ | _) | ⟨t, x⟩)
  · rfl
  · rfl
  · simp only [unreducedSuspensionNormalize, Sum.elim_inr]
    split_ifs with ht0 ht1
    · simp [ht0, hf₀ x]
    · simp [ht1, hf₁ x]
    · rfl

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Universal descent out of `UnreducedSuspension X`: given pole values `y₁, y₀ : Y` and a
continuous map `f : C(I × X, Y)` constant equal to `y₁` on `{0} × X` and `y₀` on `{1} × X`,
constructs the induced continuous map `C(UnreducedSuspension X, Y)`. -/
def desc (y₁ y₀ : Y) (f : C(I × X, Y)) (hf₀ : ∀ x, f (0, x) = y₁) (hf₁ : ∀ x, f (1, x) = y₀) :
    C(UnreducedSuspension X, Y) :=
  ⟨Quotient.lift (Sum.elim (fun b : Bool ↦ if b then y₁ else y₀) f) fun a b hab ↦ by
      rw [← sumElim_normalize_eq y₁ y₀ f hf₀ hf₁ a, ← sumElim_normalize_eq y₁ y₀ f hf₀ hf₁ b,
        unreducedSuspensionRel_iff_normalize.1 hab],
    Continuous.quotient_lift (continuous_of_discreteTopology.sumElim f.continuous) _⟩

/-- Quotient-class evaluation formula for `TauCeti.UnreducedSuspension.desc`. -/
theorem desc_def (y₁ y₀ : Y) (f : C(I × X, Y)) (hf₀ : ∀ x, f (0, x) = y₁)
    (hf₁ : ∀ x, f (1, x) = y₀) (a : Bool ⊕ (I × X)) :
    desc y₁ y₀ f hf₀ hf₁
        (Quotient.mk (unreducedSuspensionSetoid X) a : UnreducedSuspension X) =
      Sum.elim (fun b : Bool ↦ if b then y₁ else y₀) f a := by rfl

/-- Evaluation of `UnreducedSuspension.desc` at `north`. -/
@[simp, grind =]
theorem desc_north (y₁ y₀ : Y) (f : C(I × X, Y)) (hf₀ : ∀ x, f (0, x) = y₁)
    (hf₁ : ∀ x, f (1, x) = y₀) :
    desc y₁ y₀ f hf₀ hf₁ north = y₁ := by rfl

/-- Evaluation of `UnreducedSuspension.desc` at `south`. -/
@[simp, grind =]
theorem desc_south (y₁ y₀ : Y) (f : C(I × X, Y)) (hf₀ : ∀ x, f (0, x) = y₁)
    (hf₁ : ∀ x, f (1, x) = y₀) :
    desc y₁ y₀ f hf₀ hf₁ south = y₀ := by rfl

/-- Evaluation of `UnreducedSuspension.desc` on a meridian class `mk p`. -/
@[simp, grind =]
theorem desc_mk (y₁ y₀ : Y) (f : C(I × X, Y)) (hf₀ : ∀ x, f (0, x) = y₁)
    (hf₁ : ∀ x, f (1, x) = y₀) (p : I × X) :
    desc y₁ y₀ f hf₀ hf₁ (mk p) = f p := by rfl

/-- Two continuous maps out of `UnreducedSuspension X` coincide if and only if they agree at
`north`, at `south`, and on all cylinder classes `mk p`. -/
@[ext]
theorem continuousMap_ext {F G : C(UnreducedSuspension X, Y)}
    (hnorth : F north = G north) (hsouth : F south = G south)
    (hmk : ∀ p : I × X, F (mk p) = G (mk p)) : F = G := by
  ext z
  induction z using inductionOn with
  | north => exact hnorth
  | south => exact hsouth
  | mk p => exact hmk p

/-- Uniqueness of universal descent out of `UnreducedSuspension X`. -/
theorem desc_unique {y₁ y₀ : Y} {f : C(I × X, Y)} {hf₀ : ∀ x, f (0, x) = y₁}
    {hf₁ : ∀ x, f (1, x) = y₀} {F : C(UnreducedSuspension X, Y)}
    (hnorth : F north = y₁) (hsouth : F south = y₀) (hmk : ∀ p : I × X, F (mk p) = f p) :
    F = desc y₁ y₀ f hf₀ hf₁ :=
  continuousMap_ext (by simpa using hnorth) (by simpa using hsouth) (by simpa using hmk)

/-- Covariant functorial map `C(UnreducedSuspension X, UnreducedSuspension Y)` induced by a
continuous map `f : C(X, Y)`. -/
def map (f : C(X, Y)) : C(UnreducedSuspension X, UnreducedSuspension Y) :=
  desc north south (mk.comp ((ContinuousMap.id I).prodMap f))
    (fun x ↦ mk_zero (f x)) (fun x ↦ mk_one (f x))

/-- Universal-descent definition of `TauCeti.UnreducedSuspension.map`. -/
theorem map_def (f : C(X, Y)) :
    map f = desc north south (mk.comp ((ContinuousMap.id I).prodMap f))
      (fun x ↦ mk_zero (f x)) (fun x ↦ mk_one (f x)) := by rfl

/-- `UnreducedSuspension.map f` sends `north` to `north`. -/
@[simp, grind =]
theorem map_north (f : C(X, Y)) : map f north = (north : UnreducedSuspension Y) := by rfl

/-- `UnreducedSuspension.map f` sends `south` to `south`. -/
@[simp, grind =]
theorem map_south (f : C(X, Y)) : map f south = (south : UnreducedSuspension Y) := by rfl

/-- `UnreducedSuspension.map f` acts on a meridian class `mk p` by applying `f` to `p.2`. -/
@[simp, grind =]
theorem map_mk (f : C(X, Y)) (p : I × X) : map f (mk p) = mk (p.1, f p.2) := by rfl

/-- Functoriality of `UnreducedSuspension.map` on identity maps. -/
@[simp, grind =]
theorem map_id : map (ContinuousMap.id X) = ContinuousMap.id (UnreducedSuspension X) := by
  ext <;> simp

/-- Functoriality of `UnreducedSuspension.map` on compositions of continuous maps. -/
@[simp, grind =]
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) :
    UnreducedSuspension.map (g.comp f) =
      (UnreducedSuspension.map g).comp (UnreducedSuspension.map f) := by
  ext <;> simp

end DescAndMap

section FlipAndHeight

variable (X : Type u) [TopologicalSpace X]

private def flipMap : C(UnreducedSuspension X, UnreducedSuspension X) :=
  desc south north
    (mk.comp ((ContinuousMap.mk unitInterval.symm unitInterval.continuous_symm).prodMap
      (ContinuousMap.id X)))
    (fun x ↦ by simp) (fun x ↦ by simp)

private lemma flipMap_involutive : Function.Involutive (flipMap X) := by
  intro z
  induction z using inductionOn with
  | north => rfl
  | south => rfl
  | mk p => rcases p with ⟨t, x⟩; simp [flipMap]

/-- Polar time-reversal homeomorphism of `UnreducedSuspension X` swapping `north` and `south`
and sending `mk (t, x)` to `mk (σ t, x)`. -/
def flip : UnreducedSuspension X ≃ₜ UnreducedSuspension X where
  toFun := flipMap X
  invFun := flipMap X
  left_inv := flipMap_involutive X
  right_inv := flipMap_involutive X
  continuous_toFun := (flipMap X).continuous
  continuous_invFun := (flipMap X).continuous

/-- Underlying universal-descent formula for `TauCeti.UnreducedSuspension.flip`. -/
theorem flip_def :
    (flip X : UnreducedSuspension X → UnreducedSuspension X) =
      desc south north
        (mk.comp ((ContinuousMap.mk unitInterval.symm unitInterval.continuous_symm).prodMap
          (ContinuousMap.id X)))
        (fun x ↦ by simp) (fun x ↦ by simp) := by rfl

/-- Canonical continuous height function `C(UnreducedSuspension X, I)` sending `north` to `0`,
`south` to `1`, and `mk (t, x)` to `t`. -/
def height : C(UnreducedSuspension X, I) :=
  desc 0 1 ContinuousMap.fst (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Universal-descent definition of `TauCeti.UnreducedSuspension.height`. -/
theorem height_def :
    height X = desc 0 1 ContinuousMap.fst (fun _ ↦ rfl) (fun _ ↦ rfl) := by rfl

variable {X}

/-- Polar flip sends `north` to `south`. -/
@[simp, grind =]
theorem flip_north : flip X north = south := by rfl

/-- Polar flip sends `south` to `north`. -/
@[simp, grind =]
theorem flip_south : flip X south = north := by rfl

/-- Polar flip reverses the unit-interval coordinate on meridian classes. -/
@[simp, grind =]
theorem flip_mk (p : I × X) : flip X (mk p) = mk (σ p.1, p.2) := by rfl

/-- Polar flip is its own inverse homeomorphism. -/
@[simp, grind =]
theorem flip_symm : (flip X).symm = flip X := by rfl

/-- Applying polar flip twice is the identity. -/
@[simp, grind =]
theorem flip_flip (z : UnreducedSuspension X) : flip X (flip X z) = z := by
  exact flipMap_involutive X z

/-- The height of `north` is `0`. -/
@[simp, grind =]
theorem height_north : height X north = 0 := by rfl

/-- The height of `south` is `1`. -/
@[simp, grind =]
theorem height_south : height X south = 1 := by rfl

/-- The height of a meridian class `mk p` is its time coordinate `p.1`. -/
@[simp, grind =]
theorem height_mk (p : I × X) : height X (mk p) = p.1 := by rfl

/-- A point of `UnreducedSuspension X` has height `0` if and only if it is `north`. -/
@[simp, grind =]
theorem height_eq_zero_iff {z : UnreducedSuspension X} : height X z = 0 ↔ z = north := by
  induction z using inductionOn with
  | north => simp
  | south => simp [(zero_ne_one : (0 : I) ≠ 1).symm]
  | mk p => simp

/-- A point of `UnreducedSuspension X` has height `1` if and only if it is `south`. -/
@[simp, grind =]
theorem height_eq_one_iff {z : UnreducedSuspension X} : height X z = 1 ↔ z = south := by
  induction z using inductionOn with
  | north => simp [(zero_ne_one : (0 : I) ≠ 1)]
  | south => simp
  | mk p => simp

end FlipAndHeight

section BoundaryAndTopology

/-- When `X` is empty, `UnreducedSuspension X` carries the discrete topology on its two poles. -/
instance instDiscreteTopology {X : Type u} [TopologicalSpace X] [IsEmpty X] :
    DiscreteTopology (UnreducedSuspension X) :=
  discreteTopology_iff_forall_isOpen.2 fun U ↦ by
    change IsOpen (Quotient.mk (unreducedSuspensionSetoid X) ⁻¹' U)
    exact isOpen_sum_iff.2 ⟨isOpen_discrete _, isOpen_discrete _⟩

/-- When `X` is empty, `UnreducedSuspension X` is homeomorphic to the discrete two-point space
`Bool`, sending `north` to `true` and `south` to `false`. -/
def homeomorphBoolOfIsEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    UnreducedSuspension X ≃ₜ Bool where
  toFun := desc true false ⟨fun p ↦ isEmptyElim p.2, continuous_of_discreteTopology⟩
    isEmptyElim isEmptyElim
  invFun b := if b then north else south
  left_inv z := by
    rcases eq_north_or_eq_south_of_isEmpty z with rfl | rfl <;> simp
  right_inv b := by cases b <;> simp
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Universal-descent formula for `TauCeti.UnreducedSuspension.homeomorphBoolOfIsEmpty`. -/
theorem homeomorphBoolOfIsEmpty_def (X : Type u) [TopologicalSpace X] [IsEmpty X]
    (z : UnreducedSuspension X) :
    homeomorphBoolOfIsEmpty X z =
      desc true false ⟨fun p ↦ isEmptyElim p.2, continuous_of_discreteTopology⟩
        isEmptyElim isEmptyElim z := by rfl

/-- `homeomorphBoolOfIsEmpty X` sends `north` to `true`. -/
@[simp, grind =]
theorem homeomorphBoolOfIsEmpty_north (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    homeomorphBoolOfIsEmpty X north = true := by rfl

/-- `homeomorphBoolOfIsEmpty X` sends `south` to `false`. -/
@[simp, grind =]
theorem homeomorphBoolOfIsEmpty_south (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    homeomorphBoolOfIsEmpty X south = false := by rfl

/-- The inverse of `homeomorphBoolOfIsEmpty X` sends `true` to `north`. -/
@[simp, grind =]
theorem homeomorphBoolOfIsEmpty_symm_true (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    (homeomorphBoolOfIsEmpty X).symm true = north := by rfl

/-- The inverse of `homeomorphBoolOfIsEmpty X` sends `false` to `south`. -/
@[simp, grind =]
theorem homeomorphBoolOfIsEmpty_symm_false (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    (homeomorphBoolOfIsEmpty X).symm false = south := by rfl

/-- When `X` is nonempty, the meridian map `mk : I × X → UnreducedSuspension X` is surjective. -/
theorem mk_surjective {X : Type u} [TopologicalSpace X] [Nonempty X] :
    Function.Surjective (mk (X := X)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro z
  induction z using inductionOn with
  | north => exact ⟨(0, x₀), mk_zero x₀⟩
  | south => exact ⟨(1, x₀), mk_one x₀⟩
  | mk p => exact ⟨p, rfl⟩

/-- When `X` is nonempty, `mk : I × X → UnreducedSuspension X` is a topological quotient map. -/
theorem isQuotientMap_mk {X : Type u} [TopologicalSpace X] [Nonempty X] :
    IsQuotientMap (mk (X := X)) := by
  refine ⟨⟨TopologicalSpace.ext_iff.2 fun U ↦ ⟨fun hU ↦ hU.preimage mk.continuous, fun hU ↦ ?_⟩⟩,
    mk_surjective⟩
  change IsOpen (Quotient.mk (unreducedSuspensionSetoid X) ⁻¹' U)
  exact isOpen_sum_iff.2 ⟨isOpen_discrete _, hU⟩

/-- The unreduced suspension of a compact space is compact. -/
instance instCompactSpace {X : Type u} [TopologicalSpace X] [CompactSpace X] :
    CompactSpace (UnreducedSuspension X) :=
  inferInstanceAs (CompactSpace (Quotient (unreducedSuspensionSetoid X)))

private lemma isOpen_quotient_image_of_saturated {X : Type u} [TopologicalSpace X]
    {U : Set (Bool ⊕ (I × X))} (hU : IsOpen U)
    (hsat : ∀ a b, unreducedSuspensionSetoid X a b → (a ∈ U ↔ b ∈ U)) :
    IsOpen ((Quotient.mk (unreducedSuspensionSetoid X) '' U : Set (UnreducedSuspension X))) := by
  change IsOpen (Quotient.mk (unreducedSuspensionSetoid X) ⁻¹'
    (Quotient.mk (unreducedSuspensionSetoid X) '' U))
  convert hU using 1
  ext a
  exact ⟨fun ⟨b, hb, hab⟩ ↦ (hsat b a (Quotient.exact hab)).1 hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

private lemma isOpen_inr_image {X : Type u} [TopologicalSpace X] {W : Set (I × X)}
    (hW : IsOpen W) : IsOpen (Sum.inr '' W : Set (Bool ⊕ (I × X))) := by
  rw [isOpen_sum_iff]
  refine ⟨isOpen_discrete _, ?_⟩
  rwa [preimage_image_eq _ Sum.inr_injective]

private lemma saturated_inr_open {X : Type u} {W : Set (I × X)}
    (h0 : ∀ x, (0, x) ∉ W) (h1 : ∀ x, (1, x) ∉ W) :
    ∀ a b, unreducedSuspensionSetoid X a b →
      (a ∈ (Sum.inr '' W : Set (Bool ⊕ (I × X))) ↔
        b ∈ (Sum.inr '' W : Set (Bool ⊕ (I × X)))) := by
  intro a b hab
  have hnorm := unreducedSuspensionRel_iff_normalize.1 hab
  have hmem (c : Bool ⊕ (I × X)) :
      c ∈ (Sum.inr '' W : Set (Bool ⊕ (I × X))) ↔
        unreducedSuspensionNormalize c ∈ (Sum.inr '' W : Set (Bool ⊕ (I × X))) := by
    rcases c with ((_ | _) | ⟨t, x⟩)
    · rfl
    · rfl
    · simp only [unreducedSuspensionNormalize]
      split_ifs with ht0 ht1
      · simp [ht0, h0 x]
      · simp [ht1, h1 x]
      · rfl
  rw [hmem a, hmem b, hnorm]

private lemma disjoint_quotient_image_of_saturated {X : Type u} {U V : Set (Bool ⊕ (I × X))}
    (hsatU : ∀ a b, unreducedSuspensionSetoid X a b → (a ∈ U ↔ b ∈ U))
    (hdisj : Disjoint U V) :
    Disjoint ((Quotient.mk (unreducedSuspensionSetoid X) '' U : Set (UnreducedSuspension X)))
      (Quotient.mk (unreducedSuspensionSetoid X) '' V) := by
  rw [Set.disjoint_iff]
  rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
  exact Set.disjoint_left.1 hdisj ((hsatU a b (Quotient.exact hab.symm)).1 ha) hb

private lemma eq_mk_of_ne_poles {X : Type u} [TopologicalSpace X] {z : UnreducedSuspension X}
    (hn : z ≠ north) (hs : z ≠ south) :
    ∃ (t : I) (x : X), t ≠ 0 ∧ t ≠ 1 ∧ z = mk (t, x) := by
  induction z using inductionOn with
  | north => exact absurd rfl hn
  | south => exact absurd rfl hs
  | mk p =>
    rcases p with ⟨t, x⟩
    refine ⟨t, x, ?_, ?_, rfl⟩
    · rintro rfl; exact hn (mk_zero x)
    · rintro rfl; exact hs (mk_one x)

/-- The unreduced suspension of any Hausdorff ($T_2$) space is Hausdorff, without requiring
compactness of `X`. -/
instance instT2Space {X : Type u} [TopologicalSpace X] [T2Space X] :
    T2Space (UnreducedSuspension X) := by
  rw [t2Space_iff]
  intro z₁ z₂ hz
  by_cases hht : height X z₁ ≠ height X z₂
  · obtain ⟨U, V, hU, hV, hmU, hmV, hd⟩ := t2_separation hht
    exact ⟨height X ⁻¹' U, height X ⁻¹' V, hU.preimage (height X).continuous,
      hV.preimage (height X).continuous, hmU, hmV, hd.preimage (height X)⟩
  · push Not at hht
    have hn₁ : z₁ ≠ north := by rintro rfl; exact hz (height_eq_zero_iff.1 hht.symm).symm
    have hs₁ : z₁ ≠ south := by rintro rfl; exact hz (height_eq_one_iff.1 hht.symm).symm
    have hn₂ : z₂ ≠ north := by rintro rfl; exact hz (height_eq_zero_iff.1 hht)
    have hs₂ : z₂ ≠ south := by rintro rfl; exact hz (height_eq_one_iff.1 hht)
    obtain ⟨t₁, x₁, ht₁0, ht₁1, rfl⟩ := eq_mk_of_ne_poles hn₁ hs₁
    obtain ⟨t₂, x₂, ht₂0, ht₂1, rfl⟩ := eq_mk_of_ne_poles hn₂ hs₂
    have hp_ne : (t₁, x₁) ≠ (t₂, x₂) := fun hp ↦ hz (congrArg mk hp)
    obtain ⟨U₀, V₀, hU₀, hV₀, hmU₀, hmV₀, hd₀⟩ := t2_separation hp_ne
    let Ioo01 : Set (I × X) := {p : I × X | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1}
    have hIoo_open : IsOpen Ioo01 :=
      (isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_fst)).inter
        (isOpen_lt (continuous_subtypeVal.comp continuous_fst) continuous_const)
    have hm1 : (t₁, x₁) ∈ U₀ ∩ Ioo01 :=
      ⟨hmU₀, lt_of_le_of_ne t₁.property.1 fun h ↦ ht₁0 (Subtype.ext h.symm),
        lt_of_le_of_ne t₁.property.2 fun h ↦ ht₁1 (Subtype.ext h)⟩
    have hm2 : (t₂, x₂) ∈ V₀ ∩ Ioo01 :=
      ⟨hmV₀, lt_of_le_of_ne t₂.property.1 fun h ↦ ht₂0 (Subtype.ext h.symm),
        lt_of_le_of_ne t₂.property.2 fun h ↦ ht₂1 (Subtype.ext h)⟩
    have h0U : ∀ y, (0, y) ∉ U₀ ∩ Ioo01 := fun y hy ↦ by simp [Ioo01] at hy
    have h1U : ∀ y, (1, y) ∉ U₀ ∩ Ioo01 := fun y hy ↦ by simp [Ioo01] at hy
    have h0V : ∀ y, (0, y) ∉ V₀ ∩ Ioo01 := fun y hy ↦ by simp [Ioo01] at hy
    have h1V : ∀ y, (1, y) ∉ V₀ ∩ Ioo01 := fun y hy ↦ by simp [Ioo01] at hy
    refine ⟨Quotient.mk (unreducedSuspensionSetoid X) '' (Sum.inr '' (U₀ ∩ Ioo01)),
      Quotient.mk (unreducedSuspensionSetoid X) '' (Sum.inr '' (V₀ ∩ Ioo01)),
      isOpen_quotient_image_of_saturated (isOpen_inr_image (hU₀.inter hIoo_open))
        (saturated_inr_open h0U h1U),
      isOpen_quotient_image_of_saturated (isOpen_inr_image (hV₀.inter hIoo_open))
        (saturated_inr_open h0V h1V),
      ⟨.inr (t₁, x₁), mem_image_of_mem _ hm1, rfl⟩,
      ⟨.inr (t₂, x₂), mem_image_of_mem _ hm2, rfl⟩,
      disjoint_quotient_image_of_saturated (saturated_inr_open h0U h1U) ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    cases Sum.inr.inj hpq
    exact Set.disjoint_left.1 hd₀ hp.1 hq.1

private def meridianPath {X : Type u} [TopologicalSpace X] (t : I) (x : X) :
    Path (north : UnreducedSuspension X) (mk (t, x)) where
  toFun s := mk (⟨(s : ℝ) * (t : ℝ), mul_nonneg s.property.1 t.property.1,
    (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩, x)
  continuous_toFun := mk.continuous.comp
    ((Continuous.subtype_mk (continuous_subtypeVal.mul continuous_const) _).prodMk
      continuous_const)
  source' := by simp
  target' := by simp

/-- The unreduced suspension of any nonempty topological space is path-connected. -/
instance instPathConnectedSpace {X : Type u} [TopologicalSpace X] [Nonempty X] :
    PathConnectedSpace (UnreducedSuspension X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have joined_north (z : UnreducedSuspension X) : Joined north z := by
    induction z using inductionOn with
    | north => exact Joined.refl north
    | south => exact ⟨(meridianPath 1 x₀).cast rfl (mk_one x₀).symm⟩
    | mk p => exact ⟨meridianPath p.1 p.2⟩
  exact ⟨⟨north⟩, fun y z ↦ (joined_north y).symm.trans (joined_north z)⟩

/-- `UnreducedSuspension X` is path-connected if and only if `X` is nonempty. -/
theorem pathConnectedSpace_iff {X : Type u} [TopologicalSpace X] :
    PathConnectedSpace (UnreducedSuspension X) ↔ Nonempty X := by
  refine ⟨fun h ↦ ?_, fun ⟨x₀⟩ ↦
    let _ : Nonempty X := ⟨x₀⟩
    inferInstance⟩
  by_contra hne
  have : IsEmpty X := not_nonempty_iff.1 hne
  obtain ⟨γ⟩ := @PathConnectedSpace.joined _ _ h north south
  let γ' : Path (homeomorphBoolOfIsEmpty X north) (homeomorphBoolOfIsEmpty X south) :=
    γ.map (homeomorphBoolOfIsEmpty X).continuous
  have hconn : IsPreconnected (range γ') := isPreconnected_range γ'.continuous
  have ht : true ∈ range γ' := ⟨0, γ'.source.trans (homeomorphBoolOfIsEmpty_north X)⟩
  have hf : false ∈ range γ' := ⟨1, γ'.target.trans (homeomorphBoolOfIsEmpty_south X)⟩
  have hsub : range γ' ⊆ ({true} : Set Bool) ∪ {false} := by rintro (_ | _) _ <;> simp
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn {true} {false}
    (isClosed_discrete _) (isClosed_discrete _) hsub (by simp) with h₁ | h₂
  · exact Bool.noConfusion (mem_singleton_iff.1 (h₁ hf))
  · exact Bool.noConfusion (mem_singleton_iff.1 (h₂ ht))

/-- Positive `[Nontrivial]` witness: `UnreducedSuspension ℝ` is path-connected. -/
theorem pathConnectedSpace_real : PathConnectedSpace (UnreducedSuspension ℝ) :=
  inferInstance

/-- Negative `[Nontrivial]` witness: the unreduced suspension of the empty sphere
`sphere (0 : EuclideanSpace ℝ (Fin 0)) 1` is nontrivial (homeomorphic to $S^0$) and not
path-connected. -/
theorem not_pathConnectedSpace_sphere_fin_zero :
    Nontrivial (UnreducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1)) ∧
      ¬ PathConnectedSpace (UnreducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1)) := by
  refine ⟨inferInstance, ?_⟩
  rw [pathConnectedSpace_iff, not_nonempty_iff]
  refine ⟨fun x ↦ ?_⟩
  have hx : ‖(x : EuclideanSpace ℝ (Fin 0))‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
  rw [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at hx
  norm_num at hx

end BoundaryAndTopology

end UnreducedSuspension

end TauCeti

section HomotopyFunctoriality

open TauCeti

namespace ContinuousMap

section Homotopy

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}

private lemma isQuotientMap_unreducedSuspensionMk :
    IsQuotientMap (Quotient.mk (unreducedSuspensionSetoid X) :
      Bool ⊕ (I × X) → UnreducedSuspension X) :=
  @isQuotientMap_quot_mk _ _ (unreducedSuspensionSetoid X)

private def rawSuspensionMap (h : C(X, Y)) : C(Bool ⊕ (I × X), UnreducedSuspension Y) where
  toFun := Sum.elim
    (fun b : Bool ↦ if b then UnreducedSuspension.north else UnreducedSuspension.south)
    (fun p : I × X ↦ UnreducedSuspension.mk (p.1, h p.2))
  continuous_toFun := continuous_of_discreteTopology.sumElim
    (UnreducedSuspension.mk.continuous.comp
      (continuous_fst.prodMk (h.continuous.comp continuous_snd)))

private def rawSuspensionHomotopy (H : f.Homotopy g) :
    (rawSuspensionMap f).Homotopy (rawSuspensionMap g) where
  toFun q :=
    Sum.elim
      (fun b : Bool ↦
        if b then (UnreducedSuspension.north : UnreducedSuspension Y)
        else UnreducedSuspension.south)
      (fun p : I × X ↦ UnreducedSuspension.mk (p.1, H (q.1, p.2)))
      q.2
  continuous_toFun := by
    rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
    refine ⟨?_, ?_⟩
    · change Continuous ((fun b : Bool ↦
          if b then (UnreducedSuspension.north : UnreducedSuspension Y)
          else UnreducedSuspension.south) ∘ Prod.snd)
      exact continuous_of_discreteTopology.comp continuous_snd
    · exact UnreducedSuspension.mk.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  map_zero_left a := by rcases a with ((_ | _) | ⟨t, x⟩) <;> simp [rawSuspensionMap]
  map_one_left a := by rcases a with ((_ | _) | ⟨t, x⟩) <;> simp [rawSuspensionMap]

private lemma rawSuspensionHomotopy_eq_of_rel (H : f.Homotopy g) (s : I)
    (a b : Bool ⊕ (I × X))
    (hab : (Quotient.mk (unreducedSuspensionSetoid X) a : UnreducedSuspension X) =
      Quotient.mk (unreducedSuspensionSetoid X) b) :
    rawSuspensionHomotopy H (s, a) = rawSuspensionHomotopy H (s, b) := by
  change Sum.elim _ (fun p : I × X ↦ UnreducedSuspension.mk (p.1, H (s, p.2))) a =
    Sum.elim _ (fun p : I × X ↦ UnreducedSuspension.mk (p.1, H (s, p.2))) b
  rcases Quotient.exact hab with rfl | hrel
  · rfl
  · rcases a with ((_ | _) | ⟨t₁, x₁⟩) <;> rcases b with ((_ | _) | ⟨t₂, x₂⟩) <;>
      simp only at hrel
    · simp [hrel]
    · simp [hrel]
    · simp [hrel]
    · simp [hrel]
    · rcases hrel with ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩ <;> simp [ht₁, ht₂]

/-- A homotopy `H : f.Homotopy g` induces a homotopy between `UnreducedSuspension.map f` and
`UnreducedSuspension.map g` fixing both poles throughout the homotopy. -/
def Homotopy.unreducedSuspension (H : f.Homotopy g) :
    (UnreducedSuspension.map f).Homotopy (UnreducedSuspension.map g) :=
  isQuotientMap_unreducedSuspensionMk.liftHomotopy (rawSuspensionHomotopy H)
    (rawSuspensionHomotopy_eq_of_rel H)
    (fun a ↦ by
      rcases a with ((_ | _) | p)
      · exact UnreducedSuspension.map_south f
      · exact UnreducedSuspension.map_north f
      · exact UnreducedSuspension.map_mk f p)
    (fun a ↦ by
      rcases a with ((_ | _) | p)
      · exact UnreducedSuspension.map_south g
      · exact UnreducedSuspension.map_north g
      · exact UnreducedSuspension.map_mk g p)

/-- The suspended homotopy `H.unreducedSuspension` fixes `north` at every time `s : I`. -/
@[simp, grind =]
theorem Homotopy.unreducedSuspension_apply_north (H : f.Homotopy g) (s : I) :
    H.unreducedSuspension (s, UnreducedSuspension.north) = UnreducedSuspension.north := by
  exact isQuotientMap_unreducedSuspensionMk.liftHomotopy_apply
    (rawSuspensionHomotopy H) _ _ _ s (.inl true)

/-- The suspended homotopy `H.unreducedSuspension` fixes `south` at every time `s : I`. -/
@[simp, grind =]
theorem Homotopy.unreducedSuspension_apply_south (H : f.Homotopy g) (s : I) :
    H.unreducedSuspension (s, UnreducedSuspension.south) = UnreducedSuspension.south := by
  exact isQuotientMap_unreducedSuspensionMk.liftHomotopy_apply
    (rawSuspensionHomotopy H) _ _ _ s (.inl false)

/-- On meridian classes, `H.unreducedSuspension` applies `H (s, ·)` to the space coordinate. -/
@[simp, grind =]
theorem Homotopy.unreducedSuspension_apply_mk (H : f.Homotopy g) (s : I) (p : I × X) :
    H.unreducedSuspension (s, UnreducedSuspension.mk p) =
      UnreducedSuspension.mk (p.1, H (s, p.2)) := by
  exact isQuotientMap_unreducedSuspensionMk.liftHomotopy_apply
    (rawSuspensionHomotopy H) _ _ _ s (.inr p)

/-- Homotopic continuous maps induce homotopic maps on unreduced suspensions. -/
theorem Homotopic.unreducedSuspension (h : f.Homotopic g) :
    (UnreducedSuspension.map f).Homotopic (UnreducedSuspension.map g) :=
  h.elim fun H ↦ ⟨H.unreducedSuspension⟩

end Homotopy

section HomotopyEquiv

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homotopy equivalence `X ≃ₕ Y` induces a homotopy equivalence between `UnreducedSuspension X`
and `UnreducedSuspension Y`. -/
def HomotopyEquiv.unreducedSuspensionCongr (e : X ≃ₕ Y) :
    UnreducedSuspension X ≃ₕ UnreducedSuspension Y where
  toFun := UnreducedSuspension.map e.toFun
  invFun := UnreducedSuspension.map e.invFun
  left_inv := by
    rw [← UnreducedSuspension.map_comp, ← UnreducedSuspension.map_id]
    exact e.left_inv.unreducedSuspension
  right_inv := by
    rw [← UnreducedSuspension.map_comp, ← UnreducedSuspension.map_id]
    exact e.right_inv.unreducedSuspension

/-- Underlying forward map of `ContinuousMap.HomotopyEquiv.unreducedSuspensionCongr`. -/
theorem HomotopyEquiv.unreducedSuspensionCongr_def (e : X ≃ₕ Y) :
    e.unreducedSuspensionCongr.toFun = UnreducedSuspension.map e.toFun := by rfl

/-- Evaluation of `e.unreducedSuspensionCongr` equals `UnreducedSuspension.map e.toFun`. -/
@[simp, grind =]
theorem HomotopyEquiv.unreducedSuspensionCongr_apply (e : X ≃ₕ Y) (z : UnreducedSuspension X) :
    e.unreducedSuspensionCongr z = UnreducedSuspension.map e.toFun z := by rfl

/-- `HomotopyEquiv.unreducedSuspensionCongr` commutes with `.symm`. -/
@[simp, grind =]
theorem HomotopyEquiv.unreducedSuspensionCongr_symm (e : X ≃ₕ Y) :
    e.unreducedSuspensionCongr.symm = e.symm.unreducedSuspensionCongr := by rfl

end HomotopyEquiv

end ContinuousMap

namespace Homeomorph

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A homeomorphism `X ≃ₜ Y` induces a homeomorphism between `UnreducedSuspension X` and
`UnreducedSuspension Y`. -/
def unreducedSuspensionCongr (e : X ≃ₜ Y) : UnreducedSuspension X ≃ₜ UnreducedSuspension Y where
  toFun := UnreducedSuspension.map e.toContinuousMap
  invFun := UnreducedSuspension.map e.symm.toContinuousMap
  left_inv z := by
    change ((UnreducedSuspension.map e.symm.toContinuousMap).comp
      (UnreducedSuspension.map e.toContinuousMap)) z = z
    rw [← UnreducedSuspension.map_comp, e.symm_comp_toContinuousMap, UnreducedSuspension.map_id,
      ContinuousMap.id_apply]
  right_inv z := by
    change ((UnreducedSuspension.map e.toContinuousMap).comp
      (UnreducedSuspension.map e.symm.toContinuousMap)) z = z
    rw [← UnreducedSuspension.map_comp, e.toContinuousMap_comp_symm, UnreducedSuspension.map_id,
      ContinuousMap.id_apply]
  continuous_toFun := (UnreducedSuspension.map e.toContinuousMap).continuous
  continuous_invFun := (UnreducedSuspension.map e.symm.toContinuousMap).continuous

/-- Underlying map formula for `Homeomorph.unreducedSuspensionCongr`. -/
theorem unreducedSuspensionCongr_def (e : X ≃ₜ Y) :
    (e.unreducedSuspensionCongr : UnreducedSuspension X → UnreducedSuspension Y) =
      UnreducedSuspension.map e.toContinuousMap := by rfl

/-- Evaluation of `Homeomorph.unreducedSuspensionCongr` equals `UnreducedSuspension.map`. -/
@[simp, grind =]
theorem unreducedSuspensionCongr_apply (e : X ≃ₜ Y) (z : UnreducedSuspension X) :
    e.unreducedSuspensionCongr z = UnreducedSuspension.map e.toContinuousMap z := by rfl

/-- `Homeomorph.unreducedSuspensionCongr` preserves `north`. -/
theorem unreducedSuspensionCongr_north (e : X ≃ₜ Y) :
    e.unreducedSuspensionCongr UnreducedSuspension.north = UnreducedSuspension.north := by
  simp

/-- `Homeomorph.unreducedSuspensionCongr` preserves `south`. -/
theorem unreducedSuspensionCongr_south (e : X ≃ₜ Y) :
    e.unreducedSuspensionCongr UnreducedSuspension.south = UnreducedSuspension.south := by
  simp

/-- `Homeomorph.unreducedSuspensionCongr` acts on cylinder classes via `e`. -/
theorem unreducedSuspensionCongr_mk (e : X ≃ₜ Y) (p : I × X) :
    e.unreducedSuspensionCongr (UnreducedSuspension.mk p) =
      UnreducedSuspension.mk (p.1, e p.2) := by
  simp

/-- `Homeomorph.unreducedSuspensionCongr` commutes with `.symm`. -/
@[simp, grind =]
theorem unreducedSuspensionCongr_symm (e : X ≃ₜ Y) :
    e.unreducedSuspensionCongr.symm = e.symm.unreducedSuspensionCongr := by rfl

/-- `Homeomorph.unreducedSuspensionCongr` sends the identity homeomorphism to the identity. -/
@[simp, grind =]
theorem unreducedSuspensionCongr_refl :
    (Homeomorph.refl X).unreducedSuspensionCongr = Homeomorph.refl (UnreducedSuspension X) := by
  ext z
  simp

/-- Functoriality of `Homeomorph.unreducedSuspensionCongr` under composition of homeomorphisms. -/
theorem unreducedSuspensionCongr_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    (e₁.trans e₂).unreducedSuspensionCongr =
      e₁.unreducedSuspensionCongr.trans e₂.unreducedSuspensionCongr := by
  ext z
  change UnreducedSuspension.map (e₂.toContinuousMap.comp e₁.toContinuousMap) z = _
  rw [UnreducedSuspension.map_comp]
  rfl

end Homeomorph

end HomotopyFunctoriality
