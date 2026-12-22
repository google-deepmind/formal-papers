module

public import Mathlib.Dynamics.SymbolicDynamics.Basic

/-!
# Subshift Lattice, Forbidden-Pattern Characterization, and Subshifts of Finite Type

This module extends `Mathlib.Dynamics.SymbolicDynamics.Basic` with the complete-lattice,
topological, forbidden-pattern, and finite-type structure of subshifts over monoids and
left-cancellative monoids.

## Main declarations

* `SymbolicDynamics.FullShift.mapsTo_mulShift_closure` /
  `SymbolicDynamics.FullShift.mapsTo_shift_closure`: topological closure preserves shift
  invariance of configuration sets.
* `SymbolicDynamics.FullShift.MulSubshift.restrictShift` /
  `SymbolicDynamics.FullShift.Subshift.restrictShift`: continuous restriction of the shift
  action to a subshift.
* `SymbolicDynamics.FullShift.MulSubshift.ofInvariantClosure` /
  `SymbolicDynamics.FullShift.Subshift.ofInvariantClosure`: subshift formed by taking the closure
  of a shift-invariant set of configurations.
* `SymbolicDynamics.FullShift.MulSubshift.hull` /
  `SymbolicDynamics.FullShift.Subshift.hull`: smallest subshift containing an arbitrary set of
  configurations.
* `CompleteLattice (MulSubshift A G)` and `CompleteLattice (Subshift A G)`, together with
  `CompactSpace X` whenever `[CompactSpace A]`.
* `SymbolicDynamics.FullShift.forbiddenPatterns`: set of all finite patterns not occurring in the
  language of a set of configurations on their support.
* `SymbolicDynamics.FullShift.MulSubshift.ofForbidden_forbiddenPatterns` and
  `SymbolicDynamics.FullShift.isClosed_and_mapsTo_mulShift_iff_exists_mulForbidden`:
  characterization of closed shift-invariant subsets (subshifts) over discrete alphabets and
  left-cancellative monoids as sets avoiding a family of forbidden patterns.
* `SymbolicDynamics.FullShift.MulSubshift.IsOfFiniteType` /
  `SymbolicDynamics.FullShift.Subshift.IsOfFiniteType` and
  `SymbolicDynamics.FullShift.MulSubshift.HasWindow` /
  `SymbolicDynamics.FullShift.Subshift.HasWindow`: subshifts of finite type, equivalence with
  bounded-window presentations over finite alphabets, and closure under `⊤`, `⊥`, and `⊓`.
* `SymbolicDynamics.FullShift.goldenMeanSubshift` and
  `SymbolicDynamics.FullShift.sunnySideUpSubshift`: nonempty proper subshifts on `ℕ → Bool`
  separating `Subshift.IsOfFiniteType` from general subshifts.
-/

@[expose] public section

noncomputable section

open Set

namespace SymbolicDynamics.FullShift

/-! ### Closure of shift-invariant sets -/

section OrbitInvariance

variable {A G : Type*} [Monoid G]

/-- The union of all shift translates of a set of configurations is invariant under every shift. -/
@[to_additive
/-- The union of all additive shift translates of a set of configurations is shift-invariant. -/]
theorem mapsTo_mulShift_iUnion_orbit (s : Set (G → A)) (h : G) :
    MapsTo (mulShift h) (⋃ g : G, mulShift g '' s) (⋃ g : G, mulShift g '' s) := by
  rintro _ ⟨_, ⟨g, rfl⟩, x, hx, rfl⟩
  refine mem_iUnion.mpr ⟨g * h, ?_⟩
  rw [← mulShift_mul g h x]
  exact mem_image_of_mem _ hx

@[to_additive]
private theorem subset_iUnion_mulShift_orbit (s : Set (G → A)) :
    s ⊆ ⋃ g : G, mulShift g '' s := fun x hx ↦
  mem_iUnion.mpr ⟨1, x, hx, mulShift_one x⟩

end OrbitInvariance

section ClosureInvariance

variable {A G : Type*} [TopologicalSpace A] [Monoid G]

/-- If a set of configurations is mapped into itself by `mulShift g`, then so is its topological
closure in the product topology on `G → A`. -/
@[to_additive
/-- If a set of configurations is mapped into itself by `shift g`, then so is its topological
closure in the product topology on `G → A`. -/]
theorem mapsTo_mulShift_closure {s : Set (G → A)} {g : G} (hs : MapsTo (mulShift g) s s) :
    MapsTo (mulShift g) (closure s) (closure s) :=
  hs.closure (continuous_mulShift g)

end ClosureInvariance

/-! ### `SetLike`, restricted shift, complete lattice, and compactness of subshifts -/

namespace MulSubshift

section Lattice

variable {A G : Type*} [TopologicalSpace A] [Monoid G]

/-- Subshifts over a multiplicative monoid are identified with their underlying sets of allowed
configurations. -/
@[to_additive
/-- Subshifts over an additive monoid are identified with their underlying sets of allowed
configurations. -/]
instance instSetLike : SetLike (MulSubshift A G) (G → A) where
  coe := MulSubshift.carrier
  coe_injective X Y h := by cases X; cases Y; congr

/-- Subshifts over a multiplicative monoid are partially ordered by inclusion of configuration
sets. -/
@[to_additive
/-- Subshifts over an additive monoid are partially ordered by inclusion of configuration sets. -/]
instance instPartialOrder : PartialOrder (MulSubshift A G) := .ofSetLike (MulSubshift A G)

/-- Membership in `X.carrier` coincides with membership in the subshift `X`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `X.carrier` coincides with membership in the additive subshift `X`. -/]
theorem mem_carrier {X : MulSubshift A G} {x : G → A} : x ∈ X.carrier ↔ x ∈ X := Iff.rfl

/-- Two subshifts are equal if and only if they contain the same configurations. -/
@[to_additive (attr := ext)
/-- Two additive subshifts are equal if and only if they contain the same configurations. -/]
theorem ext {X Y : MulSubshift A G} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y := SetLike.ext h

/-- Restriction of the left-translation shift `mulShift g` to a subshift `X`. -/
@[to_additive
/-- Restriction of the left-translation shift `shift g` to a subshift `X`. -/]
def restrictShift (X : MulSubshift A G) (g : G) (x : X) : X :=
  ⟨mulShift g x.val, X.mapsTo g x.property⟩

/-- Explicit formula for `MulSubshift.restrictShift`. -/
@[to_additive
/-- Explicit formula for `Subshift.restrictShift`. -/]
theorem restrictShift_def (X : MulSubshift A G) (g : G) (x : X) :
    X.restrictShift g x = ⟨mulShift g x.val, X.mapsTo g x.property⟩ := rfl

/-- Coercion of `X.restrictShift g x` to `G → A` equals `mulShift g x`. -/
@[to_additive (attr := simp, grind =)
/-- Coercion of `X.restrictShift g x` to `G → A` equals `shift g x`. -/]
theorem coe_restrictShift (X : MulSubshift A G) (g : G) (x : X) :
    ((X.restrictShift g x : X) : G → A) = mulShift g x := rfl

/-- Shifting by the identity element `1 : G` acts as the identity on `X`. -/
@[to_additive (attr := simp)
/-- Shifting by `0 : G` acts as the identity on `X`. -/]
theorem restrictShift_one (X : MulSubshift A G) (x : X) :
    X.restrictShift 1 x = x :=
  Subtype.ext (mulShift_one x.val)

/-- Composition of restricted shifts corresponds to multiplication in `G`. -/
@[to_additive
/-- Composition of restricted shifts corresponds to addition in `G`. -/]
theorem restrictShift_mul (X : MulSubshift A G) (g₁ g₂ : G) (x : X) :
    X.restrictShift (g₁ * g₂) x = X.restrictShift g₂ (X.restrictShift g₁ x) :=
  Subtype.ext (mulShift_mul g₁ g₂ x.val)

/-- The restricted shift map on a subshift is continuous with respect to the subspace topology. -/
@[to_additive (attr := fun_prop)
/-- The restricted shift map on an additive subshift is continuous with respect to the subspace
topology. -/]
theorem continuous_restrictShift (X : MulSubshift A G) (g : G) :
    Continuous (X.restrictShift g) :=
  ((continuous_mulShift g).comp continuous_subtypeVal).subtype_mk _

/-- The subshift formed by taking the topological closure of a shift-invariant set of
configurations. -/
@[to_additive
/-- The additive subshift formed by taking the topological closure of a shift-invariant set of
configurations. -/]
def ofInvariantClosure (s : Set (G → A)) (hs : ∀ g : G, MapsTo (mulShift g) s s) :
    MulSubshift A G where
  carrier := closure s
  isClosed := isClosed_closure
  mapsTo g := mapsTo_mulShift_closure (hs g)

/-- Definitional expansion of `MulSubshift.ofInvariantClosure`. -/
@[to_additive
/-- Definitional expansion of `Subshift.ofInvariantClosure`. -/]
theorem ofInvariantClosure_def (s : Set (G → A)) (hs : ∀ g : G, MapsTo (mulShift g) s s) :
    ofInvariantClosure s hs =
      ⟨closure s, isClosed_closure, fun g ↦ mapsTo_mulShift_closure (hs g)⟩ := rfl

/-- The underlying set of `ofInvariantClosure s hs` is `closure s`. -/
@[to_additive (attr := simp, norm_cast)
/-- The underlying set of `Subshift.ofInvariantClosure s hs` is `closure s`. -/]
theorem coe_ofInvariantClosure (s : Set (G → A)) (hs : ∀ g : G, MapsTo (mulShift g) s s) :
    ((ofInvariantClosure s hs : MulSubshift A G) : Set (G → A)) = closure s := rfl

/-- A configuration belongs to `ofInvariantClosure s hs` if and only if it lies in `closure s`. -/
@[to_additive (attr := simp, grind =)
/-- A configuration belongs to `Subshift.ofInvariantClosure s hs` iff it lies in `closure s`. -/]
theorem mem_ofInvariantClosure_iff {s : Set (G → A)} {hs : ∀ g : G, MapsTo (mulShift g) s s}
    {x : G → A} : x ∈ ofInvariantClosure s hs ↔ x ∈ closure s := Iff.rfl

/-- The smallest subshift containing an arbitrary set `s` of configurations, constructed as the
closure of the shift-orbit union `⋃ g : G, mulShift g '' s`. -/
@[to_additive
/-- The smallest additive subshift containing an arbitrary set `s` of configurations, constructed
as the closure of the shift-orbit union `⋃ g : G, shift g '' s`. -/]
def hull (s : Set (G → A)) : MulSubshift A G :=
  ofInvariantClosure (⋃ g : G, mulShift g '' s) (mapsTo_mulShift_iUnion_orbit s)

/-- Definitional expansion of `MulSubshift.hull`. -/
@[to_additive
/-- Definitional expansion of `Subshift.hull`. -/]
theorem hull_def (s : Set (G → A)) :
    hull s = ofInvariantClosure (⋃ g : G, mulShift g '' s) (mapsTo_mulShift_iUnion_orbit s) := rfl

/-- The underlying set of `hull s` is `closure (⋃ g : G, mulShift g '' s)`. -/
@[to_additive (attr := simp, norm_cast)
/-- The underlying set of `Subshift.hull s` is `closure (⋃ g : G, shift g '' s)`. -/]
theorem coe_hull (s : Set (G → A)) :
    ((hull s : MulSubshift A G) : Set (G → A)) = closure (⋃ g : G, mulShift g '' s) := rfl

/-- Membership in `hull s` coincides with membership in `closure (⋃ g : G, mulShift g '' s)`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `Subshift.hull s` coincides with membership in
`closure (⋃ g : G, shift g '' s)`. -/]
theorem mem_hull_iff {s : Set (G → A)} {x : G → A} :
    x ∈ hull s ↔ x ∈ closure (⋃ g : G, mulShift g '' s) := Iff.rfl

/-- Every set of configurations is contained in its subshift hull. -/
@[to_additive
/-- Every set of configurations is contained in its additive subshift hull. -/]
theorem subset_hull (s : Set (G → A)) : s ⊆ (hull s : Set (G → A)) :=
  (subset_iUnion_mulShift_orbit s).trans subset_closure

/-- Galois-insertion property: `hull s ≤ X` if and only if `s ⊆ X`. -/
@[to_additive (attr := simp)
/-- Galois-insertion property: `Subshift.hull s ≤ X` if and only if `s ⊆ X`. -/]
theorem hull_le_iff {s : Set (G → A)} {X : MulSubshift A G} : hull s ≤ X ↔ s ⊆ X := by
  refine ⟨(subset_hull s).trans, fun h ↦ closure_minimal ?_ X.isClosed⟩
  exact iUnion_subset fun g ↦ image_subset_iff.mpr fun x hx ↦ X.mapsTo g (h hx)

/-- The top subshift is the full shift `mulFullShift A G`. -/
@[to_additive
/-- The top additive subshift is the full shift `fullShift A G`. -/]
instance instTop : Top (MulSubshift A G) := ⟨mulFullShift A G⟩

/-- The underlying set of `⊤ : MulSubshift A G` is `Set.univ`. -/
@[to_additive (attr := simp, norm_cast)
/-- The underlying set of `⊤ : Subshift A G` is `Set.univ`. -/]
theorem coe_top : ((⊤ : MulSubshift A G) : Set (G → A)) = univ := rfl

/-- The underlying set of `mulFullShift A G` is `Set.univ`. -/
@[to_additive (attr := simp) coe_fullShift
/-- The underlying set of `fullShift A G` is `Set.univ`. -/]
theorem coe_mulFullShift : ((mulFullShift A G : MulSubshift A G) : Set (G → A)) = univ := rfl

/-- Every configuration belongs to the top subshift `⊤`. -/
@[to_additive (attr := simp)
/-- Every configuration belongs to the top additive subshift `⊤`. -/]
theorem mem_top (x : G → A) : x ∈ (⊤ : MulSubshift A G) := trivial

/-- A subshift has carrier `Set.univ` if and only if it equals `⊤`. -/
@[to_additive (attr := simp)
/-- An additive subshift has carrier `Set.univ` if and only if it equals `⊤`. -/]
theorem coe_eq_univ {X : MulSubshift A G} : (X : Set (G → A)) = univ ↔ X = ⊤ :=
  SetLike.coe_injective.eq_iff' rfl

/-- The bottom subshift is the empty subshift. -/
@[to_additive
/-- The bottom additive subshift is the empty subshift. -/]
instance instBot : Bot (MulSubshift A G) :=
  ⟨⟨∅, isClosed_empty, fun _ ↦ mapsTo_empty _ _⟩⟩

/-- The underlying set of `⊥ : MulSubshift A G` is `∅`. -/
@[to_additive (attr := simp, norm_cast)
/-- The underlying set of `⊥ : Subshift A G` is `∅`. -/]
theorem coe_bot : ((⊥ : MulSubshift A G) : Set (G → A)) = ∅ := rfl

/-- No configuration belongs to the empty subshift `⊥`. -/
@[to_additive (attr := simp)
/-- No configuration belongs to the empty additive subshift `⊥`. -/]
theorem notMem_bot (x : G → A) : x ∉ (⊥ : MulSubshift A G) := id

/-- A subshift has empty carrier if and only if it equals `⊥`. -/
@[to_additive (attr := simp)
/-- An additive subshift has empty carrier if and only if it equals `⊥`. -/]
theorem coe_eq_empty {X : MulSubshift A G} : (X : Set (G → A)) = ∅ ↔ X = ⊥ :=
  SetLike.coe_injective.eq_iff' rfl

/-- A subshift is nonempty as a set if and only if it is distinct from `⊥`. -/
@[to_additive
/-- An additive subshift is nonempty as a set if and only if it is distinct from `⊥`. -/]
theorem coe_nonempty {X : MulSubshift A G} : (X : Set (G → A)).Nonempty ↔ X ≠ ⊥ :=
  ne_empty_iff_nonempty.symm.trans coe_eq_empty.not

/-- Binary intersection of subshifts. -/
@[to_additive
/-- Binary intersection of additive subshifts. -/]
instance instMin : Min (MulSubshift A G) :=
  ⟨fun X Y ↦ ⟨X ∩ Y, X.isClosed.inter Y.isClosed, fun g ↦ (X.mapsTo g).inter_inter (Y.mapsTo g)⟩⟩

/-- The underlying set of `X ⊓ Y` is the intersection `X ∩ Y`. -/
@[to_additive (attr := simp, norm_cast)
/-- The underlying set of `X ⊓ Y` for additive subshifts is `X ∩ Y`. -/]
theorem coe_inf (X Y : MulSubshift A G) : (↑(X ⊓ Y) : Set (G → A)) = ↑X ∩ ↑Y := rfl

/-- A configuration belongs to `X ⊓ Y` if and only if it belongs to both `X` and `Y`. -/
@[to_additive (attr := simp, grind =)
/-- A configuration belongs to `X ⊓ Y` iff it belongs to both additive subshifts `X` and `Y`. -/]
theorem mem_inf {X Y : MulSubshift A G} {x : G → A} : x ∈ X ⊓ Y ↔ x ∈ X ∧ x ∈ Y := Iff.rfl

/-- Binary union of subshifts (finite unions of closed shift-invariant sets are closed and
shift-invariant). -/
@[to_additive
/-- Binary union of additive subshifts (finite unions of closed shift-invariant sets are closed and
shift-invariant). -/]
instance instMax : Max (MulSubshift A G) :=
  ⟨fun X Y ↦ ⟨X ∪ Y, X.isClosed.union Y.isClosed, fun g ↦ (X.mapsTo g).union_union (Y.mapsTo g)⟩⟩

/-- The underlying set of `X ⊔ Y` is the union `X ∪ Y`. -/
@[to_additive (attr := simp, norm_cast)
/-- The underlying set of `X ⊔ Y` for additive subshifts is `X ∪ Y`. -/]
theorem coe_sup (X Y : MulSubshift A G) : (↑(X ⊔ Y) : Set (G → A)) = ↑X ∪ ↑Y := rfl

/-- A configuration belongs to `X ⊔ Y` if and only if it belongs to `X` or `Y`. -/
@[to_additive (attr := simp, grind =)
/-- A configuration belongs to `X ⊔ Y` iff it belongs to `X` or `Y`. -/]
theorem mem_sup {X Y : MulSubshift A G} {x : G → A} : x ∈ X ⊔ Y ↔ x ∈ X ∨ x ∈ Y := Iff.rfl

/-- Arbitrary intersection of subshifts. -/
@[to_additive
/-- Arbitrary intersection of additive subshifts. -/]
instance instInfSet : InfSet (MulSubshift A G) :=
  ⟨fun S ↦
    { carrier := ⋂ X ∈ S, (X : Set (G → A))
      isClosed := isClosed_biInter fun X _ ↦ X.isClosed
      mapsTo := fun g _ hx ↦
        mem_iInter₂.mpr fun X hX ↦ X.mapsTo g (mem_iInter₂.mp hx X hX) }⟩

/-- The underlying set of `sInf S` is the intersection `⋂ X ∈ S, (X : Set (G → A))`. -/
@[to_additive (attr := simp, norm_cast)
/-- The underlying set of `sInf S` for additive subshifts is `⋂ X ∈ S, (X : Set (G → A))`. -/]
theorem coe_sInf (S : Set (MulSubshift A G)) :
    (↑(sInf S) : Set (G → A)) = ⋂ X ∈ S, (X : Set (G → A)) := rfl

/-- A configuration belongs to `sInf S` if and only if it belongs to every `X ∈ S`. -/
@[to_additive (attr := simp, grind =)
/-- A configuration belongs to `sInf S` if and only if it belongs to every `X ∈ S`. -/]
theorem mem_sInf {S : Set (MulSubshift A G)} {x : G → A} :
    x ∈ sInf S ↔ ∀ X ∈ S, x ∈ X := mem_iInter₂

/-- Arbitrary supremum of subshifts, given by the closure of the union of their carriers. -/
@[to_additive
/-- Arbitrary supremum of additive subshifts, given by the closure of the union of their
carriers. -/]
instance instSupSet : SupSet (MulSubshift A G) :=
  ⟨fun S ↦ ofInvariantClosure (⋃ X ∈ S, (X : Set (G → A))) fun g _ hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨X, hX, hxX⟩
    exact mem_iUnion₂.mpr ⟨X, hX, X.mapsTo g hxX⟩⟩

/-- The underlying set of `sSup S` is `closure (⋃ X ∈ S, (X : Set (G → A)))`. -/
@[to_additive (attr := simp, norm_cast)
/-- The underlying set of `sSup S` for additive subshifts is
`closure (⋃ X ∈ S, (X : Set (G → A)))`. -/]
theorem coe_sSup (S : Set (MulSubshift A G)) :
    (↑(sSup S) : Set (G → A)) = closure (⋃ X ∈ S, (X : Set (G → A))) := rfl

/-- Subshifts over a multiplicative monoid form a complete lattice under set inclusion, with
intersections as meets, binary unions as binary joins, and closures of unions as arbitrary
suprema. -/
@[to_additive
/-- Subshifts over an additive monoid form a complete lattice under set inclusion, with
intersections as meets, binary unions as binary joins, and closures of unions as arbitrary
suprema. -/]
instance instCompleteLattice : CompleteLattice (MulSubshift A G) where
  sup := (· ⊔ ·)
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  inf := (· ⊓ ·)
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter
  sSup := SupSet.sSup
  isLUB_sSup _ :=
    ⟨fun _ hX ↦ (subset_biUnion_of_mem hX).trans subset_closure,
      fun Y hY ↦ closure_minimal (iUnion₂_subset hY) Y.isClosed⟩
  sInf := InfSet.sInf
  isGLB_sInf _ :=
    ⟨fun _ hX ↦ biInter_subset_of_mem hX,
      fun _ hY ↦ subset_iInter₂ hY⟩
  top := ⊤
  le_top _ := subset_univ _
  bot := ⊥
  bot_le _ := empty_subset _

end Lattice

section Compact

variable {A G : Type*} [TopologicalSpace A] [CompactSpace A] [Monoid G]

/-- Every subshift over a compact alphabet is compact in the subspace topology. -/
@[to_additive
/-- Every additive subshift over a compact alphabet is compact in the subspace topology. -/]
instance instCompactSpace (X : MulSubshift A G) : CompactSpace X :=
  isCompact_iff_compactSpace.mp X.isClosed.isCompact

end Compact

end MulSubshift

/-! ### Pattern, `fromConfig`, `mulForbidden`, and `ofForbidden` API -/

namespace Pattern

section Basic

variable {A G : Type*} [Inhabited A]

/-- Two patterns with the same support that agree on every coordinate of that support are equal. -/
theorem ext_of_support {p q : Pattern A G} (hs : p.support = q.support)
    (hc : ∀ g ∈ p.support, p.config g = q.config g) : p = q := by
  cases p with | mk pcfg psup pcond =>
  cases q with | mk qcfg qsup qcond =>
  simp only at hs hc
  subst hs
  simp only [mk.injEq, and_true]
  funext g
  by_cases hg : g ∈ psup
  · exact hc g hg
  · rw [pcond g hg, qcond g hg]

/-- The support of `Pattern.fromConfig x U` is `U`. -/
@[simp, grind =]
theorem fromConfig_support (x : G → A) (U : Finset G) :
    (fromConfig x U).support = U := by
  classical
  rfl

/-- Coordinatewise formula for `Pattern.fromConfig` on elements of `U`. -/
theorem fromConfig_config_of_mem (x : G → A) (U : Finset G) {g : G} (hg : g ∈ U) :
    (fromConfig x U).config g = x g := by
  classical
  change (if g ∈ U then x g else default) = x g
  exact ite_eq_left hg

/-- The unique pattern with empty support, taking `default` everywhere. -/
def emptyPattern : Pattern A G where
  config _ := default
  support := ∅
  condition _ _ := rfl

/-- Definitional expansion of `Pattern.emptyPattern`. -/
theorem emptyPattern_def :
    (emptyPattern : Pattern A G) = ⟨fun _ ↦ default, ∅, fun _ _ ↦ rfl⟩ := rfl

/-- The support of `Pattern.emptyPattern` is empty. -/
@[simp, grind =]
theorem emptyPattern_support : (emptyPattern : Pattern A G).support = ∅ := rfl

/-- Every coordinate of `Pattern.emptyPattern` equals `default`. -/
@[simp, grind =]
theorem emptyPattern_config (g : G) : (emptyPattern : Pattern A G).config g = default := rfl

end Basic

section Monoid

variable {A G : Type*} [Inhabited A] [Monoid G]

/-- Characterization of `p.mulOccursInAt x g` by coordinatewise agreement on `p.support`. -/
@[to_additive (attr := simp, grind =) occursInAt_iff
/-- Characterization of `p.occursInAt x g` by coordinatewise agreement on `p.support`. -/]
theorem mulOccursInAt_iff {p : Pattern A G} {x : G → A} {g : G} :
    p.mulOccursInAt x g ↔ ∀ h ∈ p.support, x (g * h) = p.config h := Iff.rfl

/-- Restricting a configuration `x` to `U` yields a pattern occurring in `x` at `1`. -/
@[to_additive occursInAt_zero_fromConfig
/-- Restricting a configuration `x` to `U` yields a pattern occurring in `x` at `0`. -/]
theorem mulOccursInAt_one_fromConfig (x : G → A) (U : Finset G) :
    (fromConfig x U).mulOccursInAt x 1 := by
  rw [mulOccursInAt_iff, fromConfig_support]
  intro h hh
  rw [one_mul, fromConfig_config_of_mem x U hh]

/-- A pattern `p` occurs in `x` at `g` if and only if restricting `mulShift g x` to `p.support`
recovers `p`. -/
@[to_additive fromConfig_shift_eq_iff_occursInAt
/-- A pattern `p` occurs in `x` at `g` if and only if restricting `shift g x` to `p.support`
recovers `p`. -/]
theorem fromConfig_mulShift_eq_iff_mulOccursInAt {p : Pattern A G} {x : G → A} {g : G} :
    fromConfig (mulShift g x) p.support = p ↔ p.mulOccursInAt x g := by
  refine ⟨fun h u hu ↦ ?_, fun h ↦ ext_of_support (fromConfig_support _ _) fun u hu ↦ ?_⟩
  · have hu' := congrArg (fun q ↦ q.config u) h
    simpa [fromConfig_config_of_mem _ _ hu] using hu'
  · have hu' : u ∈ p.support := by rwa [fromConfig_support] at hu
    rw [fromConfig_config_of_mem _ _ hu', mulShift_apply, h u hu']

/-- The empty pattern occurs at every position of every configuration. -/
@[to_additive occursInAt_emptyPattern
/-- The empty pattern occurs at every position of every configuration. -/]
theorem mulOccursInAt_emptyPattern (x : G → A) (g : G) :
    (emptyPattern : Pattern A G).mulOccursInAt x g := fun _ hh ↦
  (Finset.notMem_empty _ hh).elim

end Monoid

end Pattern

section ForbiddenAPI

variable {A G : Type*} [Inhabited A] [Monoid G]

/-- A configuration lies in `mulForbidden F` iff no pattern in `F` occurs in it at any `g : G`. -/
@[to_additive (attr := simp, grind =) mem_forbidden_iff
/-- A configuration lies in `forbidden F` iff no pattern in `F` occurs in it at any `g : G`. -/]
theorem mem_mulForbidden_iff {F : Set (Pattern A G)} {x : G → A} :
    x ∈ mulForbidden F ↔ ∀ p ∈ F, ∀ g : G, ¬ p.mulOccursInAt x g := Iff.rfl

/-- Forbidding no patterns yields the full configuration space `Set.univ`. -/
@[to_additive (attr := simp) forbidden_empty
/-- Forbidding no patterns yields the full configuration space `Set.univ`. -/]
theorem mulForbidden_empty : mulForbidden (∅ : Set (Pattern A G)) = univ := by
  ext x
  simp

/-- Forbidding the empty pattern eliminates every configuration. -/
@[to_additive (attr := simp) forbidden_singleton_emptyPattern
/-- Forbidding the empty pattern eliminates every configuration. -/]
theorem mulForbidden_singleton_emptyPattern :
    mulForbidden ({Pattern.emptyPattern} : Set (Pattern A G)) = ∅ := by
  ext x
  simp only [mem_mulForbidden_iff, mem_singleton_iff, forall_eq,
    Pattern.mulOccursInAt_emptyPattern, not_true_eq_false, mem_empty_iff_false, iff_false,
    not_forall]
  exact ⟨1, id⟩

/-- The avoidance set of a union of pattern families equals the intersection of their avoidance
sets. -/
@[to_additive (attr := simp) forbidden_union
/-- The avoidance set of a union of pattern families equals the intersection of their avoidance
sets. -/]
theorem mulForbidden_union (F₁ F₂ : Set (Pattern A G)) :
    mulForbidden (F₁ ∪ F₂) = mulForbidden F₁ ∩ mulForbidden F₂ := by
  ext x
  simp only [mem_mulForbidden_iff, mem_union, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (.inl hp), fun p hp ↦ h p (.inr hp)⟩,
    fun h p hp ↦ hp.elim (h.1 p) (h.2 p)⟩

/-- `mulForbidden` is antitone with respect to inclusion of forbidden pattern sets. -/
@[to_additive forbidden_anti
/-- `forbidden` is antitone with respect to inclusion of forbidden pattern sets. -/]
theorem mulForbidden_anti {F₁ F₂ : Set (Pattern A G)} (h : F₁ ⊆ F₂) :
    mulForbidden F₂ ⊆ mulForbidden F₁ := fun _ hx p hp ↦ hx p (h hp)

end ForbiddenAPI

section OfForbiddenAPI

variable {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
  [Monoid G] [IsLeftCancelMul G]

/-- The underlying configuration set of `MulSubshift.ofForbidden F` is `mulForbidden F`. -/
@[to_additive (attr := simp, norm_cast)
/-- The underlying configuration set of `Subshift.ofForbidden F` is `forbidden F`. -/]
theorem MulSubshift.coe_ofForbidden (F : Set (Pattern A G)) :
    ((MulSubshift.ofForbidden F : MulSubshift A G) : Set (G → A)) = mulForbidden F := rfl

/-- Membership characterization for `MulSubshift.ofForbidden F`. -/
@[to_additive (attr := simp, grind =)
/-- Membership characterization for `Subshift.ofForbidden F`. -/]
theorem MulSubshift.mem_ofForbidden_iff {F : Set (Pattern A G)} {x : G → A} :
    x ∈ MulSubshift.ofForbidden F ↔ ∀ p ∈ F, ∀ g : G, ¬ p.mulOccursInAt x g := Iff.rfl

/-- Forbidding the empty set of patterns produces the top subshift `⊤`. -/
@[to_additive (attr := simp)
/-- Forbidding the empty set of patterns produces the top additive subshift `⊤`. -/]
theorem MulSubshift.ofForbidden_empty :
    MulSubshift.ofForbidden (∅ : Set (Pattern A G)) = ⊤ := by
  ext x
  simp

/-- Forbidding `{Pattern.emptyPattern}` produces the empty subshift `⊥`. -/
@[to_additive (attr := simp)
/-- Forbidding `{Pattern.emptyPattern}` produces the empty additive subshift `⊥`. -/]
theorem MulSubshift.ofForbidden_singleton_emptyPattern :
    MulSubshift.ofForbidden ({Pattern.emptyPattern} : Set (Pattern A G)) = ⊥ := by
  rw [← MulSubshift.coe_eq_empty, MulSubshift.coe_ofForbidden, mulForbidden_singleton_emptyPattern]

/-- `MulSubshift.ofForbidden` maps binary unions of pattern sets to binary meets of subshifts. -/
@[to_additive (attr := simp)
/-- `Subshift.ofForbidden` maps binary unions of pattern sets to binary meets of additive
subshifts. -/]
theorem MulSubshift.ofForbidden_union (F₁ F₂ : Set (Pattern A G)) :
    MulSubshift.ofForbidden (F₁ ∪ F₂) =
      MulSubshift.ofForbidden F₁ ⊓ MulSubshift.ofForbidden F₂ := by
  apply SetLike.coe_injective
  simp [mulForbidden_union]

/-- `MulSubshift.ofForbidden` is antitone from sets of patterns to the lattice of subshifts. -/
@[to_additive
/-- `Subshift.ofForbidden` is antitone from sets of patterns to the lattice of additive
subshifts. -/]
theorem MulSubshift.ofForbidden_anti {F₁ F₂ : Set (Pattern A G)} (h : F₁ ⊆ F₂) :
    MulSubshift.ofForbidden F₂ ≤ MulSubshift.ofForbidden F₁ :=
  mulForbidden_anti h

end OfForbiddenAPI

/-! ### Forbidden-pattern characterization of subshifts -/

section ForbiddenPatternsDef

variable {A G : Type*} [Inhabited A]

/-- Membership in `LanguageOn X U` holds iff `p` is the `U`-restriction of some `x ∈ X`. -/
@[simp, grind =]
theorem mem_languageOn_iff {X : Set (G → A)} {U : Finset G} {p : Pattern A G} :
    p ∈ LanguageOn X U ↔ ∃ x ∈ X, Pattern.fromConfig x U = p := Iff.rfl

/-- The set of all finite patterns forbidden in a configuration set `X`, consisting of those
patterns `p` that do not belong to the language of `X` on `p.support`. -/
def forbiddenPatterns (X : Set (G → A)) : Set (Pattern A G) :=
  {p : Pattern A G | p ∉ LanguageOn X p.support}

/-- Definitional expansion of `forbiddenPatterns`. -/
theorem forbiddenPatterns_def (X : Set (G → A)) :
    forbiddenPatterns X = {p : Pattern A G | p ∉ LanguageOn X p.support} := rfl

/-- Membership characterization for `forbiddenPatterns X`. -/
@[simp, grind =]
theorem mem_forbiddenPatterns_iff {X : Set (G → A)} {p : Pattern A G} :
    p ∈ forbiddenPatterns X ↔ p ∉ LanguageOn X p.support := Iff.rfl

end ForbiddenPatternsDef

section CylinderComplement

variable {A G : Type*} [TopologicalSpace A]

/-- If `S` is closed in the product topology on `G → A` and `x ∉ S`, then some finite cylinder
around `x` is disjoint from `S`. -/
theorem exists_cylinder_disjoint_of_isClosed_of_notMem {S : Set (G → A)} (hS : IsClosed S)
    {x : G → A} (hx : x ∉ S) : ∃ U : Finset G, Disjoint (cylinder U x) S := by
  obtain ⟨U, u, hu, hpi⟩ := isOpen_pi_iff.mp hS.isOpen_compl x hx
  refine ⟨U, Set.disjoint_left.mpr fun y hy ↦ hpi fun i hi ↦ ?_⟩
  have hiy : y i = x i := hy i (Finset.mem_coe.mp hi)
  rw [hiy]
  exact (hu i (Finset.mem_coe.mp hi)).2

end CylinderComplement

section ForbiddenRecovery

variable {A G : Type*} [Inhabited A] [Monoid G]

/-- Every shift-invariant set of configurations avoids all of its own `forbiddenPatterns`. -/
@[to_additive subset_forbidden_forbiddenPatterns
/-- Every shift-invariant set of configurations avoids all of its own `forbiddenPatterns`. -/]
theorem subset_mulForbidden_forbiddenPatterns {S : Set (G → A)}
    (hmaps : ∀ g : G, MapsTo (mulShift g) S S) :
    S ⊆ mulForbidden (forbiddenPatterns S) := by
  intro x hx p hp g hoc
  refine hp ⟨mulShift g x, hmaps g hx, ?_⟩
  exact Pattern.fromConfig_mulShift_eq_iff_mulOccursInAt.mpr hoc

end ForbiddenRecovery

section ClosedForbiddenRecovery

variable {A G : Type*} [TopologicalSpace A] [Inhabited A] [Monoid G]

/-- For a closed set `S ⊆ G → A`, any configuration avoiding `forbiddenPatterns S` lies in `S`. -/
@[to_additive forbidden_forbiddenPatterns_subset
/-- For a closed set `S ⊆ G → A`, any configuration avoiding `forbiddenPatterns S` lies in `S`. -/]
theorem mulForbidden_forbiddenPatterns_subset {S : Set (G → A)} (hS : IsClosed S) :
    mulForbidden (forbiddenPatterns S) ⊆ S := by
  intro x hx
  by_contra hxS
  obtain ⟨U, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem hS hxS
  have hp_forb : Pattern.fromConfig x U ∈ forbiddenPatterns S := by
    rw [mem_forbiddenPatterns_iff, Pattern.fromConfig_support, mem_languageOn_iff]
    rintro ⟨y, hyS, hy_eq⟩
    have hy_cyl : y ∈ cylinder U x := fun i hi ↦ by
      have hcfg := congrArg (fun q ↦ q.config i) hy_eq
      rwa [Pattern.fromConfig_config_of_mem y U hi,
        Pattern.fromConfig_config_of_mem x U hi] at hcfg
    exact hdisj.le_bot ⟨hy_cyl, hyS⟩
  exact hx (Pattern.fromConfig x U) hp_forb 1 (Pattern.mulOccursInAt_one_fromConfig x U)

/-- Every closed shift-invariant set of configurations equals the avoidance set of its forbidden
patterns. -/
@[to_additive forbidden_forbiddenPatterns_eq
/-- Every closed shift-invariant set of configurations equals the avoidance set of its forbidden
patterns. -/]
theorem mulForbidden_forbiddenPatterns_eq {S : Set (G → A)} (hS : IsClosed S)
    (hmaps : ∀ g : G, MapsTo (mulShift g) S S) :
    mulForbidden (forbiddenPatterns S) = S :=
  Subset.antisymm (mulForbidden_forbiddenPatterns_subset hS)
    (subset_mulForbidden_forbiddenPatterns hmaps)

/-- The carrier of any subshift equals the avoidance set of its `forbiddenPatterns`. -/
@[to_additive (attr := simp) Subshift.forbidden_forbiddenPatterns
/-- The carrier of any additive subshift equals the avoidance set of its `forbiddenPatterns`. -/]
theorem MulSubshift.mulForbidden_forbiddenPatterns (X : MulSubshift A G) :
    mulForbidden (forbiddenPatterns (X : Set (G → A))) = (X : Set (G → A)) :=
  mulForbidden_forbiddenPatterns_eq X.isClosed X.mapsTo

end ClosedForbiddenRecovery

section ForbiddenCharacterization

variable {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
  [Monoid G] [IsLeftCancelMul G]

/-- Every subshift over a discrete alphabet and left-cancellative monoid is canonically recovered
from its set of forbidden patterns via `MulSubshift.ofForbidden`. -/
@[to_additive (attr := simp)
/-- Every additive subshift over a discrete alphabet and left-cancellative additive monoid is
canonically recovered from its set of forbidden patterns via `Subshift.ofForbidden`. -/]
theorem MulSubshift.ofForbidden_forbiddenPatterns (X : MulSubshift A G) :
    MulSubshift.ofForbidden (forbiddenPatterns (X : Set (G → A))) = X :=
  SetLike.coe_injective (MulSubshift.mulForbidden_forbiddenPatterns X)

/-- **Forbidden-pattern characterization of subshifts**: over a discrete alphabet `A` and a
left-cancellative monoid `G`, a subset `S ⊆ G → A` is closed and shift-invariant if and only if
`S = mulForbidden F` for some set `F` of finite patterns. -/
@[to_additive isClosed_and_mapsTo_shift_iff_exists_forbidden
/-- **Forbidden-pattern characterization of subshifts**: over a discrete alphabet `A` and a
left-cancellative additive monoid `G`, a subset `S ⊆ G → A` is closed and shift-invariant if and
only if `S = forbidden F` for some set `F` of finite patterns. -/]
theorem isClosed_and_mapsTo_mulShift_iff_exists_mulForbidden {S : Set (G → A)} :
    (IsClosed S ∧ ∀ g : G, MapsTo (mulShift g) S S) ↔
      ∃ F : Set (Pattern A G), S = mulForbidden F :=
  ⟨fun ⟨hS, hmaps⟩ ↦ ⟨forbiddenPatterns S, (mulForbidden_forbiddenPatterns_eq hS hmaps).symm⟩,
    fun ⟨F, hF⟩ ↦ hF ▸ ⟨isClosed_mulForbidden F, Pattern.mapsTo_mulShift_mulForbidden F⟩⟩

/-- Every subshift over a discrete alphabet and left-cancellative monoid admits a forbidden-pattern
presentation. -/
@[to_additive
/-- Every additive subshift over a discrete alphabet and left-cancellative additive monoid admits a
forbidden-pattern presentation. -/]
theorem MulSubshift.exists_eq_ofForbidden (X : MulSubshift A G) :
    ∃ F : Set (Pattern A G), X = MulSubshift.ofForbidden F :=
  ⟨forbiddenPatterns (X : Set (G → A)), (MulSubshift.ofForbidden_forbiddenPatterns X).symm⟩

end ForbiddenCharacterization

/-! ### Subshifts of finite type and bounded-window presentations -/

section FiniteSupportPatterns

variable {A G : Type*} [Finite A] [Inhabited A]

/-- Over a finite alphabet `A`, the set of patterns whose support is contained in a fixed finite
window `W : Finset G` is finite. -/
theorem finite_setOfPred_pattern_support_subset (W : Finset G) :
    ({p : Pattern A G | p.support ⊆ W}).Finite := by
  classical
  have hsub : {p : Pattern A G | p.support ⊆ W} ⊆
      ⋃ U ∈ W.powerset, {p : Pattern A G | p.support = U} := fun p hp ↦
    mem_biUnion (Finset.mem_powerset.mpr hp) rfl
  exact (W.powerset.finite_toSet.biUnion fun U _ ↦
    finite_setOfPred_pattern_support_eq U).subset hsub

end FiniteSupportPatterns

namespace MulSubshift

section SFT

variable {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
  [Monoid G] [IsLeftCancelMul G]

/-- A subshift `X` is **of finite type** if it can be presented by forbidding a finite set of
patterns. -/
@[to_additive
/-- An additive subshift `X` is **of finite type** if it can be presented by forbidding a finite
set of patterns. -/]
def IsOfFiniteType (X : MulSubshift A G) : Prop :=
  ∃ F : Finset (Pattern A G), X = MulSubshift.ofForbidden (↑F : Set (Pattern A G))

/-- Definitional expansion of `MulSubshift.IsOfFiniteType`. -/
@[to_additive
/-- Definitional expansion of `Subshift.IsOfFiniteType`. -/]
theorem isOfFiniteType_def (X : MulSubshift A G) :
    X.IsOfFiniteType =
      ∃ F : Finset (Pattern A G), X = MulSubshift.ofForbidden (↑F : Set (Pattern A G)) := rfl

/-- A subshift is of finite type iff it equals `MulSubshift.ofForbidden F` for a finite `F`. -/
@[to_additive (attr := simp, grind =)
/-- An additive subshift is of finite type iff it equals `Subshift.ofForbidden F` for a finite
`F`. -/]
theorem isOfFiniteType_iff {X : MulSubshift A G} :
    X.IsOfFiniteType ↔
      ∃ F : Finset (Pattern A G), X = MulSubshift.ofForbidden (↑F : Set (Pattern A G)) := Iff.rfl

/-- A subshift `X` **has window** `W : Finset G` if it is presented by a (possibly infinite) set of
forbidden patterns whose supports are all subsets of `W`. -/
@[to_additive
/-- An additive subshift `X` **has window** `W : Finset G` if it is presented by a (possibly
infinite) set of forbidden patterns whose supports are all subsets of `W`. -/]
def HasWindow (X : MulSubshift A G) (W : Finset G) : Prop :=
  ∃ F : Set (Pattern A G), (∀ p ∈ F, p.support ⊆ W) ∧ X = MulSubshift.ofForbidden F

/-- Definitional expansion of `MulSubshift.HasWindow`. -/
@[to_additive
/-- Definitional expansion of `Subshift.HasWindow`. -/]
theorem hasWindow_def (X : MulSubshift A G) (W : Finset G) :
    X.HasWindow W =
      ∃ F : Set (Pattern A G), (∀ p ∈ F, p.support ⊆ W) ∧ X = MulSubshift.ofForbidden F := rfl

/-- Characterization of `X.HasWindow W` via forbidden patterns with supports contained in `W`. -/
@[to_additive (attr := simp, grind =)
/-- Characterization of `Subshift.HasWindow` via forbidden patterns supported in `W`. -/]
theorem hasWindow_iff {X : MulSubshift A G} {W : Finset G} :
    X.HasWindow W ↔
      ∃ F : Set (Pattern A G), (∀ p ∈ F, p.support ⊆ W) ∧ X = MulSubshift.ofForbidden F := Iff.rfl

/-- Enlarging the window preserves `HasWindow`. -/
@[to_additive
/-- Enlarging the window preserves `Subshift.HasWindow`. -/]
theorem HasWindow.mono {X : MulSubshift A G} {W₁ W₂ : Finset G} (hX : X.HasWindow W₁)
    (hW : W₁ ⊆ W₂) : X.HasWindow W₂ := by
  rcases hX with ⟨F, hF, hXF⟩
  exact ⟨F, fun p hp ↦ (hF p hp).trans hW, hXF⟩

/-- Every subshift of finite type admits a finite window `W : Finset G`. -/
@[to_additive
/-- Every additive subshift of finite type admits a finite window `W : Finset G`. -/]
theorem IsOfFiniteType.exists_hasWindow {X : MulSubshift A G} (hX : X.IsOfFiniteType) :
    ∃ W : Finset G, X.HasWindow W := by
  classical
  rcases hX with ⟨F, hF⟩
  refine ⟨F.biUnion Pattern.support, ↑F, fun p hp ↦ ?_, hF⟩
  exact Finset.subset_biUnion_of_mem Pattern.support (Finset.mem_coe.mp hp)

/-- The full shift `⊤` is a subshift of finite type (with empty forbidden set). -/
@[to_additive
/-- The additive full shift `⊤` is a subshift of finite type (with empty forbidden set). -/]
theorem isOfFiniteType_top : (⊤ : MulSubshift A G).IsOfFiniteType :=
  ⟨∅, by simp⟩

/-- The empty subshift `⊥` is a subshift of finite type (forbidding the empty pattern). -/
@[to_additive
/-- The empty additive subshift `⊥` is a subshift of finite type (forbidding the empty pattern). -/]
theorem isOfFiniteType_bot : (⊥ : MulSubshift A G).IsOfFiniteType :=
  ⟨{Pattern.emptyPattern}, by simp⟩

/-- The intersection of two subshifts of finite type is a subshift of finite type. -/
@[to_additive
/-- The intersection of two additive subshifts of finite type is a subshift of finite type. -/]
theorem IsOfFiniteType.inf {X Y : MulSubshift A G} (hX : X.IsOfFiniteType)
    (hY : Y.IsOfFiniteType) : (X ⊓ Y).IsOfFiniteType := by
  classical
  rcases hX with ⟨F₁, rfl⟩
  rcases hY with ⟨F₂, rfl⟩
  refine ⟨F₁ ∪ F₂, ?_⟩
  rw [Finset.coe_union, MulSubshift.ofForbidden_union]

end SFT

section FiniteAlphabetSFT

variable {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
  [Monoid G] [IsLeftCancelMul G]

/-- Over a finite alphabet `A`, any subshift admitting a finite window `W` is of finite type. -/
@[to_additive
/-- Over a finite alphabet `A`, any additive subshift admitting a finite window `W` is of finite
type. -/]
theorem HasWindow.isOfFiniteType {X : MulSubshift A G} {W : Finset G} (hW : X.HasWindow W) :
    X.IsOfFiniteType := by
  rcases hW with ⟨F, hFW, rfl⟩
  have hfin : F.Finite := (finite_setOfPred_pattern_support_subset W).subset hFW
  exact ⟨hfin.toFinset, by simp⟩

/-- Over a finite alphabet `A`, a subshift is of finite type if and only if it admits a finite
window `W : Finset G`. -/
@[to_additive
/-- Over a finite alphabet `A`, an additive subshift is of finite type if and only if it admits a
finite window `W : Finset G`. -/]
theorem isOfFiniteType_iff_exists_hasWindow {X : MulSubshift A G} :
    X.IsOfFiniteType ↔ ∃ W : Finset G, X.HasWindow W :=
  ⟨IsOfFiniteType.exists_hasWindow, fun ⟨_, hW⟩ ↦ hW.isOfFiniteType⟩

end FiniteAlphabetSFT

end MulSubshift

/-! ### Golden-mean and sunny-side-up separation witnesses on `ℕ → Bool` -/

section SeparationWitnesses

/-- The forbidden two-letter pattern `11` on `{0, 1} ⊆ ℕ` defining the golden-mean subshift. -/
def goldenMeanPattern : Pattern Bool ℕ where
  config n := decide (n = 0 ∨ n = 1)
  support := {0, 1}
  condition n hn := by
    have hn' : ¬ (n = 0 ∨ n = 1) := by simpa using hn
    exact decide_eq_false hn'

/-- Definitional expansion of `goldenMeanPattern`. -/
theorem goldenMeanPattern_def :
    goldenMeanPattern =
      ⟨fun n ↦ decide (n = 0 ∨ n = 1), {0, 1}, goldenMeanPattern.condition⟩ := rfl

/-- The support of `goldenMeanPattern` is `{0, 1}`. -/
@[simp, grind =]
theorem goldenMeanPattern_support : goldenMeanPattern.support = ({0, 1} : Finset ℕ) := rfl

/-- Coordinatewise values of `goldenMeanPattern`. -/
@[simp, grind =]
theorem goldenMeanPattern_config (n : ℕ) :
    goldenMeanPattern.config n = decide (n = 0 ∨ n = 1) := rfl

/-- The **golden-mean subshift** on `ℕ → Bool`, consisting of all sequences with no two
consecutive `true` entries. -/
def goldenMeanSubshift : Subshift Bool ℕ :=
  Subshift.ofForbidden {goldenMeanPattern}

/-- Definitional expansion of `goldenMeanSubshift`. -/
theorem goldenMeanSubshift_def :
    goldenMeanSubshift = Subshift.ofForbidden {goldenMeanPattern} := rfl

/-- A sequence lies in `goldenMeanSubshift` iff it has no two consecutive `true` entries. -/
@[simp, grind =]
theorem mem_goldenMeanSubshift_iff {x : ℕ → Bool} :
    x ∈ goldenMeanSubshift ↔ ∀ n : ℕ, ¬ (x n = true ∧ x (n + 1) = true) := by
  simp only [goldenMeanSubshift, Subshift.mem_ofForbidden_iff, mem_singleton_iff, forall_eq,
    Pattern.occursInAt_iff, goldenMeanPattern_support, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, add_zero, goldenMeanPattern_config]
  rfl

/-- The alternating sequence `101010…` belongs to `goldenMeanSubshift`. -/
theorem alternating_mem_goldenMeanSubshift :
    (fun n : ℕ ↦ decide (n % 2 = 0)) ∈ goldenMeanSubshift := by
  rw [mem_goldenMeanSubshift_iff]
  intro n ⟨h0, h1⟩
  have hn0 : n % 2 = 0 := of_decide_eq_true h0
  have hn1 : (n + 1) % 2 = 0 := of_decide_eq_true h1
  omega

/-- `goldenMeanSubshift` is strictly larger than the empty subshift `⊥`. -/
theorem bot_lt_goldenMeanSubshift : ⊥ < goldenMeanSubshift :=
  bot_lt_iff_ne_bot.mpr <| Subshift.coe_nonempty.mp ⟨_, alternating_mem_goldenMeanSubshift⟩

/-- `goldenMeanSubshift` is strictly contained in the full shift `⊤`. -/
theorem goldenMeanSubshift_lt_top : goldenMeanSubshift < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  have hmem : (fun _ : ℕ ↦ true) ∈ goldenMeanSubshift := by
    rw [htop]
    exact Subshift.mem_top _
  exact mem_goldenMeanSubshift_iff.mp hmem 0 ⟨rfl, rfl⟩

/-- `goldenMeanSubshift` is a subshift of finite type. -/
theorem goldenMeanSubshift_isOfFiniteType : goldenMeanSubshift.IsOfFiniteType :=
  ⟨{goldenMeanPattern}, by simp [goldenMeanSubshift]⟩

/-- Positive witness: there exists a nonempty proper subshift on `ℕ → Bool` of finite type. -/
theorem exists_proper_subshift_isOfFiniteType :
    ∃ X : Subshift Bool ℕ, ⊥ < X ∧ X < ⊤ ∧ X.IsOfFiniteType :=
  ⟨goldenMeanSubshift, bot_lt_goldenMeanSubshift, goldenMeanSubshift_lt_top,
    goldenMeanSubshift_isOfFiniteType⟩

/-- The **sunny-side-up subshift** on `ℕ → Bool`, consisting of all sequences containing at most
one `true` entry across all coordinates. -/
def sunnySideUpSubshift : Subshift Bool ℕ where
  carrier := {x : ℕ → Bool | ∀ i j : ℕ, i ≠ j → ¬ (x i = true ∧ x j = true)}
  isClosed := by
    have heq : {x : ℕ → Bool | ∀ i j : ℕ, i ≠ j → ¬ (x i = true ∧ x j = true)} =
        ⋂ (i : ℕ) (j : ℕ) (_ : i ≠ j),
          ({x : ℕ → Bool | x i = true} ∩ {x : ℕ → Bool | x j = true})ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_inter_iff]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    have hi : Continuous fun x : ℕ → Bool ↦ x i := continuous_apply i
    have hj : Continuous fun x : ℕ → Bool ↦ x j := continuous_apply j
    exact IsOpen.isClosed_compl
      (((isOpen_discrete ({true} : Set Bool)).preimage hi).inter
        ((isOpen_discrete ({true} : Set Bool)).preimage hj))
  mapsTo g x hx i j hij htrue :=
    hx (g + i) (g + j) (fun h ↦ hij (Nat.add_left_cancel h)) htrue

/-- Definitional expansion of `sunnySideUpSubshift`. -/
theorem sunnySideUpSubshift_def :
    (sunnySideUpSubshift : Set (ℕ → Bool)) =
      {x : ℕ → Bool | ∀ i j : ℕ, i ≠ j → ¬ (x i = true ∧ x j = true)} := rfl

/-- A sequence lies in `sunnySideUpSubshift` iff it has at most one `true` entry. -/
@[simp, grind =]
theorem mem_sunnySideUpSubshift_iff {x : ℕ → Bool} :
    x ∈ sunnySideUpSubshift ↔ ∀ i j : ℕ, i ≠ j → ¬ (x i = true ∧ x j = true) := Iff.rfl

/-- Every sequence with a single `true` at position `k` belongs to `sunnySideUpSubshift`. -/
theorem single_true_mem_sunnySideUpSubshift (k : ℕ) :
    (fun n : ℕ ↦ decide (n = k)) ∈ sunnySideUpSubshift := by
  rw [mem_sunnySideUpSubshift_iff]
  intro i j hij ⟨hi, hj⟩
  have hik : i = k := of_decide_eq_true hi
  have hjk : j = k := of_decide_eq_true hj
  exact hij (hik.trans hjk.symm)

/-- The all-`true` sequence does not belong to `sunnySideUpSubshift`. -/
theorem const_true_notMem_sunnySideUpSubshift :
    (fun _ : ℕ ↦ true) ∉ sunnySideUpSubshift := fun h ↦
  h 0 1 (by decide) ⟨rfl, rfl⟩

/-- `sunnySideUpSubshift` is strictly larger than the empty subshift `⊥`. -/
theorem bot_lt_sunnySideUpSubshift : ⊥ < sunnySideUpSubshift :=
  bot_lt_iff_ne_bot.mpr <| Subshift.coe_nonempty.mp ⟨_, single_true_mem_sunnySideUpSubshift 0⟩

/-- `sunnySideUpSubshift` is strictly contained in the full shift `⊤`. -/
theorem sunnySideUpSubshift_lt_top : sunnySideUpSubshift < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ const_true_notMem_sunnySideUpSubshift ?_
  rw [htop]
  exact Subshift.mem_top _

/-- The sunny-side-up subshift on `ℕ → Bool` is **not** a subshift of finite type: no finite set
of forbidden patterns can rule out pairs of `true` entries at arbitrarily large separation. -/
theorem not_sunnySideUpSubshift_isOfFiniteType : ¬ sunnySideUpSubshift.IsOfFiniteType := by
  rw [Subshift.isOfFiniteType_iff]
  rintro ⟨F, hF⟩
  classical
  let W : Finset ℕ := F.biUnion Pattern.support
  let M : ℕ := W.sup id + 1
  have hlt_M : ∀ p ∈ F, ∀ h ∈ p.support, h < M := fun p hp h hh ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨p, hp, hh⟩))
  let x : ℕ → Bool := fun n ↦ decide (n = 0 ∨ n = M)
  have hx_notMem : x ∉ sunnySideUpSubshift := fun hx ↦
    hx 0 M (by omega) ⟨by simp [x], by simp [x]⟩
  have hx_mem : x ∈ Subshift.ofForbidden (↑F : Set (Pattern Bool ℕ)) := by
    rw [Subshift.mem_ofForbidden_iff]
    intro p hp g hoc
    have hpF : p ∈ F := Finset.mem_coe.mp hp
    by_cases hg : g = 0
    · subst hg
      have hy := single_true_mem_sunnySideUpSubshift 0
      rw [hF, Subshift.mem_ofForbidden_iff] at hy
      refine hy p hp 0 (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
      have hhM : h ≠ M := Nat.ne_of_lt (hlt_M p hpF h hh)
      have hxy : decide (0 + h = 0) = x (0 + h) := by simp [x, hhM]
      rw [hxy, Pattern.occursInAt_iff.mp hoc h hh]
    · have hz := single_true_mem_sunnySideUpSubshift M
      rw [hF, Subshift.mem_ofForbidden_iff] at hz
      refine hz p hp g (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
      have hgh0 : g + h ≠ 0 := by omega
      have hxz : decide (g + h = M) = x (g + h) := by
        dsimp only [x]
        simp only [hgh0, false_or]
      rw [hxz, Pattern.occursInAt_iff.mp hoc h hh]
  exact hx_notMem (hF ▸ hx_mem)

/-- Negative witness: there exists a nonempty proper subshift on `ℕ → Bool` that is not of finite
type. -/
theorem exists_proper_subshift_not_isOfFiniteType :
    ∃ X : Subshift Bool ℕ, ⊥ < X ∧ X < ⊤ ∧ ¬ X.IsOfFiniteType :=
  ⟨sunnySideUpSubshift, bot_lt_sunnySideUpSubshift, sunnySideUpSubshift_lt_top,
    not_sunnySideUpSubshift_isOfFiniteType⟩

end SeparationWitnesses

end SymbolicDynamics.FullShift
