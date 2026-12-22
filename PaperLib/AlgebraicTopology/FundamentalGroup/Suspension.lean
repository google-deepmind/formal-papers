module

public import PaperLib.AlgebraicTopology.FundamentalGroup.MappingCone
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Unreduced Suspensions and Fundamental-Group Connectivity

This module constructs the unreduced suspension `TauCeti.TopSuspension X` of an arbitrary
topological space `X` with unconditional north and south poles, identifies `TopSuspension X`
homeomorphically with `TauCeti.MappingCone (ContinuousMap.const X ())`, proves that
`TopSuspension X` is path-connected for `[Nonempty X]` and simply connected for
`[PathConnectedSpace X]`, and establishes the explicit boundary witness
`TauCeti.topSuspensionBoolHomeomorphCircle : TopSuspension Bool ≃ₜ Circle` showing that
path-connectedness of `X` cannot be weakened to nonemptiness.

## Main declarations

- `TauCeti.TopSuspension`, `TauCeti.TopSuspension.north`, `TauCeti.TopSuspension.south`,
  `TauCeti.TopSuspension.meridian`, `TauCeti.TopSuspension.equator`, `TauCeti.TopSuspension.lift`,
  `TauCeti.TopSuspension.lift_equator`, `TauCeti.TopSuspension.hom_ext`,
  `TauCeti.TopSuspension.lift_unique`, `TauCeti.TopSuspension.map`,
  `TauCeti.TopSuspension.homeomorphMappingConeConst`
- `TauCeti.TopSuspension.instPathConnectedSpace`, `TauCeti.TopSuspension.instSimplyConnectedSpace`,
  `TauCeti.simplyConnectedSpace_topSuspension_circle`
- `TauCeti.topSuspensionBoolHomeomorphCircle`,
  `TauCeti.topSuspensionBoolFundamentalGroupMulEquiv`,
  `TauCeti.not_simplyConnectedSpace_topSuspension_bool`
-/

public section

noncomputable section

namespace TauCeti

open Set Topology unitInterval

universe u v w

/-! ### Part 3: Unreduced Suspensions -/

private def suspensionNormalize (X : Type u)
    (a : ULift.{u} Bool ⊕ I × X) : ULift.{u} Bool ⊕ I × X :=
  match a with
  | .inl b => .inl b
  | .inr p => if p.1 = 0 then .inl ⟨false⟩ else if p.1 = 1 then .inl ⟨true⟩ else .inr p

/-- The underlying carrier of the unreduced suspension of any type `X : Type u`, formed as the
quotient of `ULift Bool ⊕ I × X` collapsing `{0} × X` to the north pole `TopSuspension.north X`
and `{1} × X` to the south pole `TopSuspension.south X`. When `[TopologicalSpace X]` is available,
`TopSuspension.instTopologicalSpace` attaches the quotient topology. -/
def TopSuspension (X : Type u) : Type u :=
  Quotient (Setoid.ker (suspensionNormalize X))

namespace TopSuspension

section Poles

variable (X : Type u)

/-- The north pole of `TopSuspension X`, corresponding to `{0} × X`. -/
def north : TopSuspension X := Quotient.mk _ (.inl ⟨false⟩)

/-- The south pole of `TopSuspension X`, corresponding to `{1} × X`. -/
def south : TopSuspension X := Quotient.mk _ (.inl ⟨true⟩)

/-- `TopSuspension X` is pointed by `TopSuspension.north X`. -/
instance instInhabited : Inhabited (TopSuspension X) := ⟨north X⟩

end Poles

section PolesDistinct

variable {X : Type u}

/-- The north and south poles of `TopSuspension X` are distinct for every type `X`. -/
@[simp] theorem north_ne_south : north X ≠ south X := fun h ↦ by
  have h' : suspensionNormalize X (.inl ⟨false⟩) = suspensionNormalize X (.inl ⟨true⟩) :=
    Quotient.exact h
  simp [suspensionNormalize] at h'

/-- The south pole of `TopSuspension X` is distinct from its north pole. -/
@[simp] theorem south_ne_north : south X ≠ north X := north_ne_south.symm

/-- For every type `X`, `TopSuspension X` is nontrivial (with distinct poles `north X` and
`south X`). -/
instance instNontrivial : Nontrivial (TopSuspension X) := ⟨⟨north X, south X, north_ne_south⟩⟩

end PolesDistinct

section ExplicitCarrier

variable (X : Type u) [TopologicalSpace X]

/-- Quotient topology on `TopSuspension X`. -/
@[no_expose] instance instTopologicalSpace : TopologicalSpace (TopSuspension X) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (suspensionNormalize X))))

/-- The meridian quotient map `I × X → TopSuspension X`. -/
def meridian : C(I × X, TopSuspension X) :=
  ⟨fun p ↦ Quotient.mk _ (.inr p), continuous_quot_mk.comp continuous_inr⟩

/-- The equatorial inclusion `X → TopSuspension X` sending `x` to `meridian X (1 / 2, x)`. -/
def equator : C(X, TopSuspension X) :=
  (meridian X).comp ⟨fun x ↦ (⟨1 / 2, by norm_num, by norm_num⟩, x), by fun_prop⟩

/-- Definitional expansion of the equatorial inclusion `TopSuspension.equator X`. -/
lemma equator_def :
    equator X = (meridian X).comp ⟨fun x ↦ (⟨1 / 2, by norm_num, by norm_num⟩, x), by fun_prop⟩ :=
  (rfl)

end ExplicitCarrier

section Basic

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- Evaluating `TopSuspension.equator X` at `x` gives the midpoint meridian
`meridian X (1 / 2, x)`. -/
@[grind =] lemma equator_apply (x : X) :
    equator X x = meridian X (⟨1 / 2, by norm_num, by norm_num⟩, x) := (rfl)

/-- At parameter `0`, the meridian `meridian X (0, x)` collapses to the north pole `north X`. -/
@[simp, grind =] lemma meridian_zero (x : X) : meridian X (0, x) = north X :=
  (Quotient.eq (r := Setoid.ker (suspensionNormalize X))).2 (by simp [suspensionNormalize])

/-- At parameter `1`, the meridian `meridian X (1, x)` collapses to the south pole `south X`. -/
@[simp, grind =] lemma meridian_one (x : X) : meridian X (1, x) = south X :=
  (Quotient.eq (r := Setoid.ker (suspensionNormalize X))).2
    (by simp [suspensionNormalize, one_ne_zero])

/-- A meridian point `meridian X (s, x)` equals the north pole `north X` if and only if
`s = 0`. -/
@[simp, grind =] lemma meridian_eq_north_iff {s : I} {x : X} :
    meridian X (s, x) = north X ↔ s = 0 :=
  (Quotient.eq (r := Setoid.ker (suspensionNormalize X))).trans <| by
    simp only [Setoid.ker_def, suspensionNormalize]; split_ifs with hs0 hs1 <;> simp [hs0]

/-- The north pole `north X` equals a meridian point `meridian X (s, x)` if and only if
`s = 0`. -/
@[simp, grind =] lemma north_eq_meridian_iff {s : I} {x : X} :
    north X = meridian X (s, x) ↔ s = 0 := by rw [eq_comm, meridian_eq_north_iff]

/-- A meridian point `meridian X (s, x)` equals the south pole `south X` if and only if
`s = 1`. -/
@[simp, grind =] lemma meridian_eq_south_iff {s : I} {x : X} :
    meridian X (s, x) = south X ↔ s = 1 :=
  (Quotient.eq (r := Setoid.ker (suspensionNormalize X))).trans <| by
    simp only [Setoid.ker_def, suspensionNormalize]; split_ifs with hs0 hs1
    · subst hs0; simp [zero_ne_one]
    · simp [hs1]
    · simp [hs1]

/-- The south pole `south X` equals a meridian point `meridian X (s, x)` if and only if
`s = 1`. -/
@[simp, grind =] lemma south_eq_meridian_iff {s : I} {x : X} :
    south X = meridian X (s, x) ↔ s = 1 := by rw [eq_comm, meridian_eq_south_iff]

/-- Two meridian points `meridian X (s, x)` and `meridian X (t, y)` coincide if and only if both
lie at `0`, both lie at `1`, or `(s, x) = (t, y)`. -/
@[grind =] lemma meridian_eq_meridian_iff {s t : I} {x y : X} :
    meridian X (s, x) = meridian X (t, y) ↔
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) ∨ (s = t ∧ x = y) :=
  (Quotient.eq (r := Setoid.ker (suspensionNormalize X))).trans <| by
    simp only [Setoid.ker_def, suspensionNormalize]
    split_ifs with hs0 hs1 ht0 ht1 ht1 ht0 ht1 <;>
      simp_all [Prod.ext_iff, eq_comm, zero_ne_one]

/-- Two equatorial points `equator X x` and `equator X y` coincide if and only if `x = y`. -/
@[simp, grind =] lemma equator_inj {x y : X} : equator X x = equator X y ↔ x = y := by
  rw [equator_apply, equator_apply, meridian_eq_meridian_iff]
  have h0 : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 0 := fun h ↦ by
    have h' : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h; norm_num at h'
  have h1 : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 1 := fun h ↦ by
    have h' : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h; norm_num at h'
  refine ⟨?_, fun h ↦ Or.inr (Or.inr ⟨rfl, h⟩)⟩
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩); exacts [(h0 h).elim, (h1 h).elim, h]

/-- The equatorial inclusion `TopSuspension.equator X : X → TopSuspension X` is injective. -/
lemma equator_injective : Function.Injective (equator X) := fun _ _ h ↦ equator_inj.1 h

/-- Induction principle for `TopSuspension X`. -/
@[elab_as_elim]
lemma ind {p : TopSuspension X → Prop} (hnorth : p (north X)) (hsouth : p (south X))
    (hmeridian : ∀ q : I × X, p (meridian X q)) (z : TopSuspension X) : p z := by
  induction z using Quotient.ind with
  | _ a => cases a with
    | inl b => cases b with | up b => cases b; exacts [hnorth, hsouth]
    | inr q => exact hmeridian q

/-- `TopSuspension X` is the topological quotient of `ULift Bool ⊕ I × X`. -/
theorem isQuotientMap_sumElim :
    IsQuotientMap
      (Sum.elim (fun b : ULift.{u} Bool ↦ cond b.down (south X) (north X)) (⇑(meridian X))) := by
  have h : (Sum.elim (fun b : ULift.{u} Bool ↦ cond b.down (south X) (north X))
      (⇑(meridian X))) = Quotient.mk (Setoid.ker (suspensionNormalize X)) := by
    funext a; cases a with
    | inl b => cases b with | up b => cases b <;> rfl
    | inr _ => rfl
  exact h ▸ isQuotientMap_quot_mk

/-- A subset of `TopSuspension X` is open if and only if its preimage under `meridian X` is
open. -/
theorem isOpen_iff {S : Set (TopSuspension X)} : IsOpen S ↔ IsOpen (meridian X ⁻¹' S) := by
  rw [← isQuotientMap_sumElim.isOpen_preimage, isOpen_sum_iff]
  exact and_iff_right (isOpen_discrete _)

/-- A subset of `TopSuspension X` is closed if and only if its preimage under `meridian X` is
closed. -/
theorem isClosed_iff {S : Set (TopSuspension X)} : IsClosed S ↔ IsClosed (meridian X ⁻¹' S) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

section Lift

variable {W : Type w} [TopologicalSpace W]

private lemma sumElim_suspensionNormalize {wN wS : W} {g : C(I × X, W)}
    (hg0 : ∀ x : X, g (0, x) = wN) (hg1 : ∀ x : X, g (1, x) = wS)
    (a : ULift.{u} Bool ⊕ I × X) :
    Sum.elim (fun b : ULift.{u} Bool ↦ cond b.down wS wN) (⇑g) (suspensionNormalize X a) =
      Sum.elim (fun b : ULift.{u} Bool ↦ cond b.down wS wN) (⇑g) a := by
  rcases a with _ | p; · rfl
  simp only [suspensionNormalize, Sum.elim_inr]; split_ifs with hp0 hp1
  · rw [Sum.elim_inl, ← hg0 p.2, ← hp0]; rfl
  · rw [Sum.elim_inl, ← hg1 p.2, ← hp1]; rfl
  · rfl

/-- Universal property of `TopSuspension X`: two points `wN wS : W` and a map `g : C(I × X, W)`
collapsing `{0} × X` to `wN` and `{1} × X` to `wS` descend to `C(TopSuspension X, W)`. -/
def lift (wN wS : W) (g : C(I × X, W))
    (hg0 : ∀ x : X, g (0, x) = wN) (hg1 : ∀ x : X, g (1, x) = wS) :
    C(TopSuspension X, W) :=
  ⟨Quotient.lift (Sum.elim (fun b : ULift.{u} Bool ↦ cond b.down wS wN) (⇑g))
      fun a b hab ↦ by
        rw [← sumElim_suspensionNormalize hg0 hg1 a,
          ← sumElim_suspensionNormalize hg0 hg1 b, hab],
    Continuous.quotient_lift (continuous_of_discreteTopology.sumElim g.continuous) _⟩

/-- Evaluating `TopSuspension.lift` at the north pole `north X` returns `wN`. -/
@[simp, grind =] lemma lift_north (wN wS : W) (g : C(I × X, W))
    (hg0 : ∀ x : X, g (0, x) = wN) (hg1 : ∀ x : X, g (1, x) = wS) :
    lift wN wS g hg0 hg1 (north X) = wN := (rfl)

/-- Evaluating `TopSuspension.lift` at the south pole `south X` returns `wS`. -/
@[simp, grind =] lemma lift_south (wN wS : W) (g : C(I × X, W))
    (hg0 : ∀ x : X, g (0, x) = wN) (hg1 : ∀ x : X, g (1, x) = wS) :
    lift wN wS g hg0 hg1 (south X) = wS := (rfl)

/-- Evaluating `TopSuspension.lift` at a meridian point `meridian X p` returns `g p`. -/
@[simp, grind =] lemma lift_meridian (wN wS : W) (g : C(I × X, W))
    (hg0 : ∀ x : X, g (0, x) = wN) (hg1 : ∀ x : X, g (1, x) = wS) (p : I × X) :
    lift wN wS g hg0 hg1 (meridian X p) = g p := (rfl)

/-- Evaluating `TopSuspension.lift` at an equatorial point `equator X x` returns
`g (1 / 2, x)`. -/
@[simp, grind =] lemma lift_equator (wN wS : W) (g : C(I × X, W))
    (hg0 : ∀ x : X, g (0, x) = wN) (hg1 : ∀ x : X, g (1, x) = wS) (x : X) :
    lift wN wS g hg0 hg1 (equator X x) = g (⟨1 / 2, by norm_num, by norm_num⟩, x) := (rfl)

/-- Extensionality for continuous maps out of `TopSuspension X`. -/
@[ext] theorem hom_ext {F G : C(TopSuspension X, W)}
    (hnorth : F (north X) = G (north X)) (hsouth : F (south X) = G (south X))
    (hmeridian : ∀ p : I × X, F (meridian X p) = G (meridian X p)) : F = G :=
  ContinuousMap.ext fun z ↦ ind hnorth hsouth hmeridian z

/-- Uniqueness of the universal suspension lift `TopSuspension.lift`. -/
theorem lift_unique {wN wS : W} {g : C(I × X, W)}
    (hg0 : ∀ x : X, g (0, x) = wN) (hg1 : ∀ x : X, g (1, x) = wS)
    {F : C(TopSuspension X, W)} (hnorth : F (north X) = wN) (hsouth : F (south X) = wS)
    (hmeridian : ∀ p : I × X, F (meridian X p) = g p) : F = lift wN wS g hg0 hg1 :=
  hom_ext (hnorth.trans (lift_north wN wS g hg0 hg1).symm)
    (hsouth.trans (lift_south wN wS g hg0 hg1).symm)
    fun p ↦ (hmeridian p).trans (lift_meridian wN wS g hg0 hg1 p).symm

end Lift

/-- Functoriality of `TopSuspension`: `f : C(X, Y)` induces
`C(TopSuspension X, TopSuspension Y)`. -/
def map (f : C(X, Y)) : C(TopSuspension X, TopSuspension Y) :=
  lift (north Y) (south Y) ((meridian Y).comp (ContinuousMap.prodMap (.id I) f))
    (fun x ↦ meridian_zero (f x)) (fun x ↦ meridian_one (f x))

/-- Definitional expansion of `TopSuspension.map f`. -/
lemma map_def (f : C(X, Y)) :
    map f = lift (north Y) (south Y) ((meridian Y).comp (ContinuousMap.prodMap (.id I) f))
      (fun x ↦ meridian_zero (f x)) (fun x ↦ meridian_one (f x)) := (rfl)

/-- `TopSuspension.map f` sends the north pole `north X` to `north Y`. -/
@[simp, grind =] lemma map_north (f : C(X, Y)) : map f (north X) = north Y := (rfl)

/-- `TopSuspension.map f` sends the south pole `south X` to `south Y`. -/
@[simp, grind =] lemma map_south (f : C(X, Y)) : map f (south X) = south Y := (rfl)

/-- `TopSuspension.map f` acts on meridians by `meridian X (s, x) ↦ meridian Y (s, f x)`. -/
@[simp, grind =] lemma map_meridian (f : C(X, Y)) (s : I) (x : X) :
    map f (meridian X (s, x)) = meridian Y (s, f x) := (rfl)

/-- `TopSuspension.map f` commutes with the equatorial inclusions:
`map f (equator X x) = equator Y (f x)`. -/
@[simp, grind =] lemma map_equator (f : C(X, Y)) (x : X) :
    map f (equator X x) = equator Y (f x) := (rfl)

/-- `TopSuspension.map` preserves the identity continuous map. -/
@[simp, grind =] lemma map_id : map (ContinuousMap.id X) = ContinuousMap.id (TopSuspension X) := by
  ext <;> rfl

/-- `TopSuspension.map` preserves composition of continuous maps. -/
@[simp, grind =] lemma map_comp {Z : Type w} [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    TopSuspension.map (g.comp f) = (TopSuspension.map g).comp (TopSuspension.map f) := by
  ext <;> rfl

/-- When `X` is nonempty, `TopSuspension X` is path-connected. -/
instance instPathConnectedSpace [Nonempty X] : PathConnectedSpace (TopSuspension X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have join_north (z : TopSuspension X) : Joined (north X) z :=
    ind (Joined.refl _)
      ⟨⟨⟨fun t ↦ meridian X (t, x₀), by fun_prop⟩, meridian_zero x₀, meridian_one x₀⟩⟩
      (fun q ↦ ⟨⟨⟨fun t ↦ meridian X (t * q.1, q.2), by fun_prop⟩, by simp, by simp⟩⟩) z
  exact { nonempty := ⟨north X⟩, joined := fun z₁ z₂ ↦ (join_north z₁).symm.trans (join_north z₂) }

/-! #### Simple Connectedness of `TopSuspension X` via `MappingCone` -/

/-- Homeomorphism between `TopSuspension X` and `MappingCone (ContinuousMap.const X ())` sending
`north X ↦ apex`, `south X ↦ mkBase ()`, and `meridian X (s, x) ↦ mkCyl (s, x)`. -/
def homeomorphMappingConeConst :
    TopSuspension X ≃ₜ MappingCone (ContinuousMap.const X ()) where
  toFun := lift (MappingCone.apex _) (MappingCone.mkBase _ ())
    (MappingCone.mkCyl _) MappingCone.mkCyl_zero MappingCone.mkCyl_one
  invFun := MappingCone.lift (north X) (meridian X)
    (ContinuousMap.const Unit (south X)) meridian_zero
    (fun x ↦ (meridian_one x).trans (ContinuousMap.const_apply _ _).symm)
  left_inv z := ind (MappingCone.lift_apex _ _)
    (MappingCone.lift_mkBase _ _ ())
    (MappingCone.lift_mkCyl _ _) z
  right_inv z := MappingCone.ind
    ((congrArg _ (MappingCone.lift_apex _ _)).trans (lift_north _ _ _ _ _))
    (fun q ↦ (congrArg _ (MappingCone.lift_mkCyl _ _ q)).trans (lift_meridian _ _ _ _ _ q))
    (fun u ↦ by
      cases u
      exact (congrArg _ (MappingCone.lift_mkBase _ _ ())).trans (lift_south _ _ _ _ _)) z
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- `homeomorphMappingConeConst` sends the north pole `north X` to the mapping-cone apex. -/
@[simp, grind =] lemma homeomorphMappingConeConst_north :
    homeomorphMappingConeConst (north X) = MappingCone.apex (ContinuousMap.const X ()) := (rfl)

/-- `homeomorphMappingConeConst` sends the south pole `south X` to the mapping-cone base point
`mkBase _ ()`. -/
@[simp, grind =] lemma homeomorphMappingConeConst_south :
    homeomorphMappingConeConst (south X) = MappingCone.mkBase (ContinuousMap.const X ()) () := (rfl)

/-- `homeomorphMappingConeConst` sends each meridian point `meridian X p` to the cylinder point
`MappingCone.mkCyl _ p`. -/
@[simp, grind =] lemma homeomorphMappingConeConst_meridian (p : I × X) :
    homeomorphMappingConeConst (meridian X p) =
      MappingCone.mkCyl (ContinuousMap.const X ()) p := (rfl)

/-- The inverse of `homeomorphMappingConeConst` sends the mapping-cone apex to `north X`. -/
@[simp, grind =] lemma homeomorphMappingConeConst_symm_apex :
    (homeomorphMappingConeConst (X := X)).symm (MappingCone.apex (ContinuousMap.const X ())) =
      north X :=
  MappingCone.lift_apex _ _

/-- The inverse of `homeomorphMappingConeConst` sends each cylinder point `MappingCone.mkCyl _ p`
to `meridian X p`. -/
@[simp, grind =] lemma homeomorphMappingConeConst_symm_mkCyl (p : I × X) :
    (homeomorphMappingConeConst (X := X)).symm (MappingCone.mkCyl (ContinuousMap.const X ()) p) =
      meridian X p :=
  MappingCone.lift_mkCyl _ _ p

/-- The inverse of `homeomorphMappingConeConst` sends every base point `MappingCone.mkBase _ u`
to `south X`. -/
@[simp, grind =] lemma homeomorphMappingConeConst_symm_mkBase (u : Unit) :
    (homeomorphMappingConeConst (X := X)).symm (MappingCone.mkBase (ContinuousMap.const X ()) u) =
      south X :=
  MappingCone.lift_mkBase _ _ u

/-- When `X` is path-connected, its unreduced suspension `TopSuspension X` is simply connected. -/
instance instSimplyConnectedSpace [PathConnectedSpace X] :
    SimplyConnectedSpace (TopSuspension X) := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := X)
  let c : C(X, Unit) := ContinuousMap.const X ()
  have hsc : SimplyConnectedSpace (MappingCone c) :=
    MappingCone.simplyConnectedSpace_of_surjective_map c (x₀ := x₀) fun g ↦
      ⟨1, (map_one _).trans (Subsingleton.elim 1 g)⟩
  exact (homeomorphMappingConeConst (X := X)).toHomotopyEquiv.simplyConnectedSpace

end Basic

end TopSuspension

/-! ### Boundary Witness: `TopSuspension Bool ≃ₜ Circle` -/

private def boolMeridianToCircle : C(I × Bool, Circle) :=
  ⟨fun p ↦ Circle.exp ((cond p.2 Real.pi (-Real.pi)) * (p.1 : ℝ)),
    Circle.exp.continuous.comp
      (((continuous_of_discreteTopology (f := fun b : Bool ↦ cond b Real.pi (-Real.pi))).comp
        continuous_snd).mul (continuous_subtypeVal.comp continuous_fst))⟩

private def boolSuspensionToCircle : C(TopSuspension Bool, Circle) :=
  TopSuspension.lift 1 (-1) boolMeridianToCircle
    (fun b ↦ by cases b <;> simp [boolMeridianToCircle])
    (fun b ↦ by
      cases b
      · ext1; change Complex.exp ((-Real.pi * 1 : ℝ) * Complex.I) = -1
        have h : ((-Real.pi * 1 : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by push_cast; ring
        rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      · ext1; change Complex.exp ((Real.pi * 1 : ℝ) * Complex.I) = -1
        simp [Complex.exp_pi_mul_I])

private def circleAngleI (z : Circle) : I :=
  ⟨Real.arccos (z : ℂ).re / Real.pi,
    div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩

private lemma continuous_circleAngleI : Continuous circleAngleI :=
  ((Real.continuous_arccos.comp
    (Complex.continuous_re.comp continuous_subtypeVal)).div_const Real.pi).subtype_mk _

private def circleToBoolSuspension (z : Circle) : TopSuspension Bool :=
  if 0 ≤ (z : ℂ).im then TopSuspension.meridian Bool (circleAngleI z, true)
  else TopSuspension.meridian Bool (circleAngleI z, false)

private lemma meridian_circleAngleI_eq_of_im_zero {z : Circle} (hz : (z : ℂ).im = 0) :
    TopSuspension.meridian Bool (circleAngleI z, true) =
      TopSuspension.meridian Bool (circleAngleI z, false) := by
  have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
  rw [hz] at hnorm
  rcases mul_eq_zero.mp (show ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 by linarith) with h1 | h2
  · have h0 : circleAngleI z = 0 := by ext; simp [circleAngleI, sub_eq_zero.mp h1]
    rw [h0, TopSuspension.meridian_zero, TopSuspension.meridian_zero]
  · have h1' : circleAngleI z = 1 := by
      ext; simp [circleAngleI, eq_neg_of_add_eq_zero_left h2, Real.pi_ne_zero]
    rw [h1', TopSuspension.meridian_one, TopSuspension.meridian_one]

private lemma continuous_circleToBoolSuspension : Continuous circleToBoolSuspension := by
  have hc (b : Bool) :
      Continuous (fun z : Circle ↦ TopSuspension.meridian Bool (circleAngleI z, b)) :=
    (TopSuspension.meridian Bool).continuous.comp (continuous_circleAngleI.prodMk continuous_const)
  exact Continuous.if_le (hc true) (hc false) continuous_const
    (Complex.continuous_im.comp continuous_subtypeVal)
    fun _ hz ↦ meridian_circleAngleI_eq_of_im_zero hz.symm

private lemma circleAngleI_exp_mul (s : I) (b : Bool) :
    circleAngleI (Circle.exp ((cond b Real.pi (-Real.pi)) * (s : ℝ))) = s := by
  have hs1 : 0 ≤ Real.pi * (s : ℝ) := mul_nonneg Real.pi_pos.le s.property.1
  have hs2 : Real.pi * (s : ℝ) ≤ Real.pi := by nlinarith [Real.pi_pos, s.property.2]
  have hre : ((Circle.exp ((cond b Real.pi (-Real.pi)) * (s : ℝ)) : Circle) : ℂ).re =
      Real.cos (Real.pi * (s : ℝ)) := by
    cases b
    · change (Complex.exp ((-Real.pi * (s : ℝ) : ℝ) * Complex.I)).re = _
      rw [show ((-Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I =
        (-(Real.pi * (s : ℝ)) : ℝ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · change (Complex.exp ((Real.pi * (s : ℝ) : ℝ) * Complex.I)).re = _
      exact Complex.exp_ofReal_mul_I_re _
  ext; simp only [circleAngleI, hre, Real.arccos_cos hs1 hs2]; field_simp [Real.pi_ne_zero]

private lemma leftInverse_circleToBoolSuspension :
    Function.LeftInverse circleToBoolSuspension boolSuspensionToCircle := by
  intro w; refine TopSuspension.ind ?_ ?_ (fun ⟨s, b⟩ ↦ ?_) w
  · change circleToBoolSuspension 1 = TopSuspension.north Bool
    have h0 : circleAngleI 1 = 0 := by ext; simp [circleAngleI]
    simp [circleToBoolSuspension, h0]
  · change circleToBoolSuspension (-1) = TopSuspension.south Bool
    have h1 : circleAngleI (-1) = 1 := by ext; simp [circleAngleI, Real.pi_ne_zero]
    simp [circleToBoolSuspension, h1]
  · have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le s.property.1)
      (by nlinarith [Real.pi_pos, s.property.2])
    cases b
    · let z : Circle := Circle.exp (-Real.pi * (s : ℝ))
      have hang : circleAngleI z = s := circleAngleI_exp_mul s false
      change circleToBoolSuspension z = TopSuspension.meridian Bool (s, false)
      have him : (z : ℂ).im = -Real.sin (Real.pi * (s : ℝ)) := by
        rw [show (z : ℂ) = Complex.exp ((-(Real.pi * (s : ℝ)) : ℝ) * Complex.I) by
          rw [Circle.coe_exp]; congr 2; push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      by_cases h0 : (z : ℂ).im = 0
      · simp only [circleToBoolSuspension, h0, le_refl, ↓reduceIte]
        rw [meridian_circleAngleI_eq_of_im_zero h0, hang]
      · simp only [circleToBoolSuspension, not_le.mpr (lt_of_le_of_ne (by linarith) h0),
          ↓reduceIte, hang]
    · let z : Circle := Circle.exp (Real.pi * (s : ℝ))
      have hang : circleAngleI z = s := circleAngleI_exp_mul s true
      change circleToBoolSuspension z = TopSuspension.meridian Bool (s, true)
      have him : 0 ≤ (z : ℂ).im := by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]; exact hsin
      simp only [circleToBoolSuspension, him, ↓reduceIte, hang]

private lemma rightInverse_circleToBoolSuspension :
    Function.RightInverse circleToBoolSuspension boolSuspensionToCircle := by
  intro z
  have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
  have hcos : Real.cos (Real.arccos (z : ℂ).re) = (z : ℂ).re :=
    Real.cos_arccos (by nlinarith [sq_nonneg (z : ℂ).im]) (by nlinarith [sq_nonneg (z : ℂ).im])
  have htheta : Real.pi * (circleAngleI z : ℝ) = Real.arccos (z : ℂ).re := by
    change Real.pi * (Real.arccos (z : ℂ).re / Real.pi) = Real.arccos (z : ℂ).re
    field_simp [Real.pi_ne_zero]
  have hsin_sq : √(1 - (z : ℂ).re ^ 2) = |(z : ℂ).im| := by
    rw [show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases him : 0 ≤ (z : ℂ).im
  · simp only [circleToBoolSuspension, him, ↓reduceIte]
    change Circle.exp (Real.pi * (circleAngleI z : ℝ)) = z
    ext1; rw [htheta, Circle.coe_exp]
    exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, hcos])
      (by rw [Complex.exp_ofReal_mul_I_im, Real.sin_arccos, hsin_sq, abs_of_nonneg him])
  · simp only [circleToBoolSuspension, him, ↓reduceIte]
    change Circle.exp (-Real.pi * (circleAngleI z : ℝ)) = z
    ext1; rw [show -Real.pi * (circleAngleI z : ℝ) = -Real.arccos (z : ℂ).re by linarith,
      Circle.coe_exp]
    exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcos])
      (by rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arccos, hsin_sq,
        abs_of_neg (not_le.mp him), neg_neg])

/-- Explicit homeomorphism `TopSuspension Bool ≃ₜ Circle` sending `north Bool ↦ 1`,
`south Bool ↦ -1`, `meridian Bool (s, true) ↦ Circle.exp (π * s)`, and
`meridian Bool (s, false) ↦ Circle.exp (-π * s)`. -/
def topSuspensionBoolHomeomorphCircle : TopSuspension Bool ≃ₜ Circle where
  toFun := boolSuspensionToCircle
  invFun := circleToBoolSuspension
  left_inv := leftInverse_circleToBoolSuspension
  right_inv := rightInverse_circleToBoolSuspension
  continuous_toFun := boolSuspensionToCircle.continuous
  continuous_invFun := continuous_circleToBoolSuspension

/-- `topSuspensionBoolHomeomorphCircle` sends the north pole `north Bool` to `1 : Circle`. -/
@[simp, grind =] lemma topSuspensionBoolHomeomorphCircle_north :
    topSuspensionBoolHomeomorphCircle (TopSuspension.north Bool) = 1 := (rfl)

/-- `topSuspensionBoolHomeomorphCircle` sends the south pole `south Bool` to `-1 : Circle`. -/
@[simp, grind =] lemma topSuspensionBoolHomeomorphCircle_south :
    topSuspensionBoolHomeomorphCircle (TopSuspension.south Bool) = -1 := (rfl)

/-- `topSuspensionBoolHomeomorphCircle` maps the `true`-meridian `meridian Bool (s, true)` to the
upper semicircle `Circle.exp (π * s)`. -/
@[simp, grind =] lemma topSuspensionBoolHomeomorphCircle_meridian_true (s : I) :
    topSuspensionBoolHomeomorphCircle (TopSuspension.meridian Bool (s, true)) =
      Circle.exp (Real.pi * (s : ℝ)) := (rfl)

/-- `topSuspensionBoolHomeomorphCircle` maps the `false`-meridian `meridian Bool (s, false)` to
the lower semicircle `Circle.exp (-π * s)`. -/
@[simp, grind =] lemma topSuspensionBoolHomeomorphCircle_meridian_false (s : I) :
    topSuspensionBoolHomeomorphCircle (TopSuspension.meridian Bool (s, false)) =
      Circle.exp (-Real.pi * (s : ℝ)) := (rfl)

/-- The inverse of `topSuspensionBoolHomeomorphCircle` sends `1 : Circle` to `north Bool`. -/
@[simp, grind =] lemma topSuspensionBoolHomeomorphCircle_symm_one :
    topSuspensionBoolHomeomorphCircle.symm 1 = TopSuspension.north Bool :=
  topSuspensionBoolHomeomorphCircle.symm_apply_eq.mpr
    topSuspensionBoolHomeomorphCircle_north.symm

/-- The inverse of `topSuspensionBoolHomeomorphCircle` sends `-1 : Circle` to `south Bool`. -/
@[simp, grind =] lemma topSuspensionBoolHomeomorphCircle_symm_neg_one :
    topSuspensionBoolHomeomorphCircle.symm (-1) = TopSuspension.south Bool :=
  topSuspensionBoolHomeomorphCircle.symm_apply_eq.mpr
    topSuspensionBoolHomeomorphCircle_south.symm

/-- Explicit fundamental-group isomorphism
`π₁(TopSuspension Bool, north Bool) ≃* Multiplicative ℤ` showing that the path-connectedness
hypothesis on `X` in `TopSuspension.instSimplyConnectedSpace` is sharp. -/
def topSuspensionBoolFundamentalGroupMulEquiv :
    FundamentalGroup (TopSuspension Bool) (TopSuspension.north Bool) ≃* Multiplicative ℤ :=
  (FundamentalGroup.homeomorphMulEquivOfEq topSuspensionBoolHomeomorphCircle
    topSuspensionBoolHomeomorphCircle_north).trans (Circle.fundamentalGroupMulEquiv 1)

/-- Definitional expansion of `TauCeti.topSuspensionBoolFundamentalGroupMulEquiv`. -/
lemma topSuspensionBoolFundamentalGroupMulEquiv_def :
    topSuspensionBoolFundamentalGroupMulEquiv =
      (FundamentalGroup.homeomorphMulEquivOfEq topSuspensionBoolHomeomorphCircle
        topSuspensionBoolHomeomorphCircle_north).trans (Circle.fundamentalGroupMulEquiv 1) := (rfl)

/-- Explicit evaluation formula for `topSuspensionBoolFundamentalGroupMulEquiv`. -/
@[simp, grind =]
lemma topSuspensionBoolFundamentalGroupMulEquiv_apply
    (g : FundamentalGroup (TopSuspension Bool) (TopSuspension.north Bool)) :
    topSuspensionBoolFundamentalGroupMulEquiv g =
      Circle.fundamentalGroupMulEquiv 1
        (FundamentalGroup.mapOfEq
          ⟨topSuspensionBoolHomeomorphCircle, topSuspensionBoolHomeomorphCircle.continuous⟩
          topSuspensionBoolHomeomorphCircle_north g) := by
  rw [topSuspensionBoolFundamentalGroupMulEquiv_def, MulEquiv.trans_apply,
    FundamentalGroup.homeomorphMulEquivOfEq_apply]
  have hf : topSuspensionBoolHomeomorphCircle.toContinuousMap =
      ⟨topSuspensionBoolHomeomorphCircle, topSuspensionBoolHomeomorphCircle.continuous⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  simp only [hf]

/-- Explicit evaluation formula for the inverse
`topSuspensionBoolFundamentalGroupMulEquiv.symm`. -/
@[simp, grind =]
lemma topSuspensionBoolFundamentalGroupMulEquiv_symm_apply (n : Multiplicative ℤ) :
    topSuspensionBoolFundamentalGroupMulEquiv.symm n =
      FundamentalGroup.mapOfEq
        ⟨topSuspensionBoolHomeomorphCircle.symm,
          topSuspensionBoolHomeomorphCircle.symm.continuous⟩
        topSuspensionBoolHomeomorphCircle_symm_one
        ((Circle.fundamentalGroupMulEquiv 1).symm n) := by
  rw [topSuspensionBoolFundamentalGroupMulEquiv_def, MulEquiv.symm_trans_apply,
    FundamentalGroup.homeomorphMulEquivOfEq_symm_apply]
  have hf : topSuspensionBoolHomeomorphCircle.symm.toContinuousMap =
      ⟨topSuspensionBoolHomeomorphCircle.symm,
        topSuspensionBoolHomeomorphCircle.symm.continuous⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  simp only [hf]

/-- Positive `[Nontrivial]` witness: although `Circle` has nontrivial fundamental group (and is
not simply connected), it is path-connected, so its `[Nontrivial]` unreduced suspension
`TopSuspension Circle` is simply connected (contrasting with
`not_simplyConnectedSpace_topSuspension_bool`). -/
theorem simplyConnectedSpace_topSuspension_circle :
    SimplyConnectedSpace (TopSuspension Circle) :=
  TopSuspension.instSimplyConnectedSpace

/-- Non-tautology / sharpness witness: the unreduced suspension `TopSuspension Bool` of the
disconnected two-point discrete space `Bool` is path-connected and `[Nontrivial]`, yet fails to be
simply connected. -/
theorem not_simplyConnectedSpace_topSuspension_bool :
    ¬ SimplyConnectedSpace (TopSuspension Bool) :=
  fun _ ↦ Circle.not_simplyConnectedSpace
    topSuspensionBoolHomeomorphCircle.symm.toHomotopyEquiv.simplyConnectedSpace

end TauCeti

end
