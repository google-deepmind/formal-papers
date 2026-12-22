module

public import PaperLib.Combinatorics.SeparationSystem.Defs
public import Mathlib.Data.ENat.Basic
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Data.ENat.Monoid
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Bounds.Image

/-!
# Relative Bounds, Submodular Sublevel Systems, Regular Tree Sets, and the Abstract Fish Lemma

Relative direction predicates (`PointsTowards`, `PointsAway`), the three-case characterization of
nestedness, regular tree sets, structural submodularity of sublevel sets of symmetric submodular
order functions (using `TauCeti.IsSubmodular`), relative infima and suprema (`IsGLB` / `IsLUB`) in
separation posets, the abstract fish lemma, and sharpness of the crossing hypothesis in the fish
lemma.

## Main declarations

- `Separation.PointsTowards`, `Separation.PointsAway`, `Separation.PointsTowards.symm`,
  `Separation.PointsAway.symm`, `Separation.pointsAway_iff_pointsTowards_sepInv`,
  `Separation.areNested_iff_comparable_or_pointsTowards_or_pointsAway`.
- `Separation.IsRegularTreeSet`, `Separation.IsRegularTreeSet.isTreeSet`,
  `Separation.IsRegularTreeSet.subset`, `Separation.SepIso.mapUnoriented_isRegularTreeSet_iff`,
  `Separation.SepSub.isRegularTreeSet_toAmbientUnoriented_image_iff`,
  `Separation.IsNestedSet.isRegularTreeSet_of_distinguishes`.
- `Separation.isSepClosed_sublevel_lt`, `Separation.isStructurallySubmodular_sublevel_lt`,
  `Separation.isSepClosed_sublevel_le`, `Separation.isStructurallySubmodular_sublevel_le`,
  `Separation.isSepClosed_enatSublevel_lt`, `Separation.isStructurallySubmodular_enatSublevel_lt`.
- `Separation.isGLB_iff_isLUB_sepInv`, `Separation.isLUB_iff_isGLB_sepInv`,
  `Separation.isLUB_pair_iff_isGLB_sepInv`, `Separation.isGLB_pair_iff_isLUB_sepInv`,
  `Separation.SepIso.isGLB_image_iff`, `Separation.SepIso.isLUB_image_iff`,
  `Separation.SepIso.isGLB_pair_iff`, `Separation.SepIso.isLUB_pair_iff`,
  `Separation.SepSub.isGLB_of_ambient`, `Separation.SepSub.isLUB_of_ambient`,
  `Separation.SepSub.isGLB_pair_of_ambient`, `Separation.SepSub.isLUB_pair_of_ambient`,
  `Separation.SepSub.isLUB_pair_sup`, `Separation.SepSub.isGLB_pair_inf`.
- `Separation.AreCrossing.isNested_of_isLUB`, `Separation.AreCrossing.isNested_of_isGLB`,
  `Separation.fish_lub`, `Separation.fish_glb`,
  `Separation.fishSharpnessSet`, `Separation.isSepClosed_fishSharpnessSet`,
  `Separation.exists_nested_isLUB_areCrossing`.

## References

* Christian Elbracht, Jay Lilian Kneip, *A canonical tree-of-tangles theorem for structurally
  submodular separation systems*, arXiv:2009.02091 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace Separation

/-! ### Relative Direction Predicates, Three-Case Nestedness, and Regular Tree Sets -/

section DirectionAndRegularDefs
variable {α : Type*} [PartialOrder α] [SepInvolution α]

/-- Oriented separations `a` and `b` *point towards each other* if `a ≤ sepInv b`. -/
def PointsTowards (a b : α) : Prop := a ≤ sepInv b

theorem pointsTowards_def (a b : α) : PointsTowards a b = (a ≤ sepInv b) := by rfl

@[simp, grind =] theorem pointsTowards_iff {a b : α} : PointsTowards a b ↔ a ≤ sepInv b := Iff.rfl

/-- Oriented separations `a` and `b` *point away from each other* if `sepInv a ≤ b`. -/
def PointsAway (a b : α) : Prop := sepInv a ≤ b

theorem pointsAway_def (a b : α) : PointsAway a b = (sepInv a ≤ b) := by rfl

@[simp, grind =] theorem pointsAway_iff {a b : α} : PointsAway a b ↔ sepInv a ≤ b := Iff.rfl

/-- Two oriented separations `a` and `b` point away from each other if and only if their inverses
`sepInv a` and `sepInv b` point towards each other. -/
theorem pointsAway_iff_pointsTowards_sepInv {a b : α} :
    PointsAway a b ↔ PointsTowards (sepInv a) (sepInv b) := by
  simp

/-- A tree set `N` of unoriented separations is *regular* if none of its members has a degenerate
orientation. -/
def IsRegularTreeSet (N : Set (UnorientedSep α)) : Prop :=
  IsTreeSet N ∧ ∀ ⦃r⦄, r ∈ N → ∀ ⦃a⦄, a ∈ r → ¬ IsDegenerate a

theorem isRegularTreeSet_def (N : Set (UnorientedSep α)) :
    IsRegularTreeSet N = (IsTreeSet N ∧ ∀ ⦃r⦄, r ∈ N → ∀ ⦃a⦄, a ∈ r → ¬ IsDegenerate a) := by
  rfl

theorem isRegularTreeSet_iff {N : Set (UnorientedSep α)} :
    IsRegularTreeSet N ↔ IsTreeSet N ∧ ∀ ⦃r⦄, r ∈ N → ∀ ⦃a⦄, a ∈ r → ¬ IsDegenerate a := Iff.rfl

/-- Every regular tree set is a tree set. -/
theorem IsRegularTreeSet.isTreeSet {N : Set (UnorientedSep α)} (hN : IsRegularTreeSet N) :
    IsTreeSet N :=
  hN.1

/-- Subsets of regular tree sets are regular tree sets. -/
theorem IsRegularTreeSet.subset {M N : Set (UnorientedSep α)} (hN : IsRegularTreeSet N)
    (hMN : M ⊆ N) : IsRegularTreeSet M :=
  ⟨hN.1.subset hMN, fun _ hr _ ha ↦ hN.2 (hMN hr) ha⟩

/-- Every nested set `N` whose elements each distinguish at least one pair of consistent
orientations of a separation-closed set `S` is a regular tree set. -/
theorem IsNestedSet.isRegularTreeSet_of_distinguishes {S : Set α} {N : Set (UnorientedSep α)}
    (hS : IsSepClosed S) (hN : IsNestedSet N)
    (hdist : ∀ s ∈ N, ∃ P Q, IsOrientationOn S P ∧ IsConsistent P ∧
      IsOrientationOn S Q ∧ IsConsistent Q ∧ Distinguishes s P Q) :
    IsRegularTreeSet N := by
  refine ⟨hN.isTreeSet_of_distinguishes hS hdist, fun r hr a har hdeg ↦ ?_⟩
  rw [isDegenerate_iff] at hdeg
  obtain ⟨_, _, _, _, _, _, hdist_r⟩ := hdist r hr
  obtain ⟨x, hxr, -, -, hnex⟩ := distinguishes_iff.mp hdist_r
  rcases UnorientedSep.eq_or_eq_sepInv_of_mem har hxr with rfl | rfl
  · exact hnex hdeg.symm
  · exact hnex (by simpa [eq_comm] using hdeg)

end DirectionAndRegularDefs

section DirectionOrderReversing
variable {α : Type*} [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]

/-- Under an order-reversing involution, `PointsTowards` is symmetric. -/
theorem PointsTowards.symm {a b : α} (h : PointsTowards a b) : PointsTowards b a :=
  le_sepInv_iff_sepInv_le.mp h

/-- Under an order-reversing involution, `PointsAway` is symmetric. -/
theorem PointsAway.symm {a b : α} (h : PointsAway a b) : PointsAway b a :=
  sepInv_le_iff_le_sepInv.mp h

/-- Three-case characterization of nestedness: two oriented separations in a separation system are
nested if and only if they are comparable, point towards each other, or point away from each
other. -/
theorem areNested_iff_comparable_or_pointsTowards_or_pointsAway {a b : α} :
    AreNested a b ↔ (a ≤ b ∨ b ≤ a) ∨ PointsTowards a b ∨ PointsAway a b := by
  rw [areNested_iff, pointsTowards_iff, pointsAway_iff, sepInv_le_iff_le_sepInv]
  tauto

end DirectionOrderReversing

section DirectionAndRegularIso
variable {α β : Type*} [PartialOrder α] [SepInvolution α] [PartialOrder β] [SepInvolution β]

@[simp high] theorem SepIso.map_pointsTowards_iff (e : SepIso α β) {a b : α} :
    PointsTowards (e a) (e b) ↔ PointsTowards a b := by
  simp only [pointsTowards_iff, ← e.map_sepInv, map_le_map_iff]

@[simp high] theorem SepIso.map_pointsAway_iff (e : SepIso α β) {a b : α} :
    PointsAway (e a) (e b) ↔ PointsAway a b := by
  simp only [pointsAway_iff, ← e.map_sepInv, map_le_map_iff]

private lemma isRegularTreeSet_mapUnoriented (e : SepIso α β) {N : Set (UnorientedSep α)}
    (hN : IsRegularTreeSet N) : IsRegularTreeSet (e.mapUnoriented '' N) := by
  refine ⟨e.mapUnoriented_isTreeSet_iff.mpr hN.1, ?_⟩
  rintro _ ⟨r, hr, rfl⟩ b hb hdeg
  rw [isDegenerate_iff] at hdeg
  have ha : e.symm b ∈ r := (e.mem_mapUnoriented_iff (a := e.symm b)).mp (by simpa using hb)
  refine hN.2 hr ha ((isDegenerate_iff _).mpr ?_)
  rw [← e.symm.map_sepInv, hdeg]

@[simp] theorem SepIso.mapUnoriented_isRegularTreeSet_iff (e : SepIso α β)
    {N : Set (UnorientedSep α)} :
    IsRegularTreeSet (e.mapUnoriented '' N) ↔ IsRegularTreeSet N :=
  ⟨fun h ↦ by
      simpa [← SepIso.mapUnoriented_symm, Set.image_image] using
        isRegularTreeSet_mapUnoriented e.symm h,
    isRegularTreeSet_mapUnoriented e⟩

end DirectionAndRegularIso

section RegularSepSub
variable {α : Type*} [PartialOrder α] [SepInvolution α] {S : Set α} {hS : IsSepClosed S}

@[simp] theorem SepSub.isRegularTreeSet_toAmbientUnoriented_image_iff
    {N : Set (UnorientedSep (SepSub S hS))} :
    IsRegularTreeSet (SepSub.toAmbientUnoriented '' N) ↔ IsRegularTreeSet N := by
  rw [isRegularTreeSet_iff, isRegularTreeSet_iff, SepSub.isTreeSet_toAmbientUnoriented_image_iff]
  refine and_congr_right' ⟨fun h r hr x hx hdeg ↦ ?_, fun h ↦ ?_⟩
  · refine h ⟨r, hr, rfl⟩ (SepSub.mem_toAmbientUnoriented_iff.mpr hx) ?_
    rw [isDegenerate_iff] at hdeg ⊢
    simpa using congrArg SepSub.val hdeg
  · rintro _ ⟨r, hr, rfl⟩ a ha hdeg
    let x : SepSub S hS := ⟨a, hS.mem_of_mem_unorientedSet (SepSub.toAmbientUnoriented_mem r) ha⟩
    have hx : x ∈ r := (SepSub.mem_toAmbientUnoriented_iff (x := x)).mp ha
    refine h hr hx ((isDegenerate_iff _).mpr ?_)
    exact SepSub.ext ((isDegenerate_iff _).mp hdeg)

end RegularSepSub

/-! ### Submodular Order Functions Inducing Structural Submodularity -/

section SubmodularOrderFunctions

/-- For any `sepInv`-invariant order function `f : U → β`, the strict sublevel set
`{a : U | f a < k}` is separation-closed. -/
theorem isSepClosed_sublevel_lt {U β : Type*} [SepInvolution U] [LT β]
    {f : U → β} (hf_symm : ∀ a, f (sepInv a) = f a) (k : β) :
    IsSepClosed {a : U | f a < k} := by
  intro a ha
  simpa [hf_symm a] using ha

/-- For any `sepInv`-invariant order function `f : U → β`, the non-strict sublevel set
`{a : U | f a ≤ k}` is separation-closed. -/
theorem isSepClosed_sublevel_le {U β : Type*} [SepInvolution U] [LE β]
    {f : U → β} (hf_symm : ∀ a, f (sepInv a) = f a) (k : β) :
    IsSepClosed {a : U | f a ≤ k} := by
  intro a ha
  simpa [hf_symm a] using ha

private lemma add_le_add_of_strictMono {β : Type*} [LinearOrder β] [AddCommMonoid β]
    [AddLeftStrictMono β] {a b c d : β} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h₁ : a + c ≤ a + d := by
    rcases eq_or_lt_of_le hcd with rfl | hlt
    · exact le_rfl
    · exact (add_lt_add_right hlt a).le
  have h₂ : a + d ≤ b + d := by
    rw [add_comm a d, add_comm b d]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (add_lt_add_right hlt d).le
  exact h₁.trans h₂

private lemma add_lt_add_of_strictMono {β : Type*} [LinearOrder β] [AddCommMonoid β]
    [AddLeftStrictMono β] {a b c d : β} (hab : a < b) (hcd : c < d) : a + c < b + d := by
  have h₁ : a + c < a + d := add_lt_add_right hcd a
  have h₂ : a + d < b + d := by
    rw [add_comm a d, add_comm b d]
    exact add_lt_add_right hab d
  exact h₁.trans h₂

/-- If `f : U → β` is submodular (`TauCeti.IsSubmodular f`), then for every threshold `k : β` the
strict sublevel set `{a : U | f a < k}` is structurally submodular in `U`. -/
theorem isStructurallySubmodular_sublevel_lt {U β : Type*} [Lattice U]
    [LinearOrder β] [AddCommMonoid β] [AddLeftStrictMono β]
    {f : U → β} (hf_sub : TauCeti.IsSubmodular f) (k : β) :
    IsStructurallySubmodular {a : U | f a < k} := by
  rw [isStructurallySubmodular_iff]
  intro a b ha hb
  by_contra h
  rw [not_or] at h
  have hsup : k ≤ f (a ⊔ b) := not_lt.mp h.1
  have hinf : k ≤ f (a ⊓ b) := not_lt.mp h.2
  have hlo : k + k ≤ f (a ⊔ b) + f (a ⊓ b) := add_le_add_of_strictMono hsup hinf
  have hhi : f a + f b < k + k := add_lt_add_of_strictMono ha hb
  exact lt_irrefl (k + k) ((hlo.trans (hf_sub.apply a b)).trans_lt hhi)

/-- If `f : U → β` is submodular (`TauCeti.IsSubmodular f`), then for every threshold `k : β` the
non-strict sublevel set `{a : U | f a ≤ k}` is structurally submodular in `U`. -/
theorem isStructurallySubmodular_sublevel_le {U β : Type*} [Lattice U]
    [LinearOrder β] [AddCommMonoid β] [AddLeftStrictMono β]
    {f : U → β} (hf_sub : TauCeti.IsSubmodular f) (k : β) :
    IsStructurallySubmodular {a : U | f a ≤ k} := by
  rw [isStructurallySubmodular_iff]
  intro a b ha hb
  by_contra h
  rw [not_or] at h
  have hsup : k < f (a ⊔ b) := not_le.mp h.1
  have hinf : k < f (a ⊓ b) := not_le.mp h.2
  have hlo : k + k < f (a ⊔ b) + f (a ⊓ b) := add_lt_add_of_strictMono hsup hinf
  have hhi : f a + f b ≤ k + k := add_le_add_of_strictMono ha hb
  exact lt_irrefl (k + k) (hlo.trans_le ((hf_sub.apply a b).trans hhi))

/-- For any `sepInv`-invariant extended-natural order function `f : U → ℕ∞` and finite threshold
`k : ℕ`, the sublevel set `{a : U | f a < (k : ℕ∞)}` is separation-closed. -/
theorem isSepClosed_enatSublevel_lt {U : Type*} [SepInvolution U]
    {f : U → ℕ∞} (hf_symm : ∀ a, f (sepInv a) = f a) (k : ℕ) :
    IsSepClosed {a : U | f a < (k : ℕ∞)} :=
  isSepClosed_sublevel_lt hf_symm (k : ℕ∞)

/-- If an extended-natural order function `f : U → ℕ∞` is submodular (`TauCeti.IsSubmodular f`),
then for every finite threshold `k : ℕ` the bounded-order sublevel set `{a : U | f a < (k : ℕ∞)}`
is structurally submodular in `U`. -/
theorem isStructurallySubmodular_enatSublevel_lt {U : Type*} [Lattice U]
    {f : U → ℕ∞} (hf_sub : TauCeti.IsSubmodular f) (k : ℕ) :
    IsStructurallySubmodular {a : U | f a < (k : ℕ∞)} := by
  rw [isStructurallySubmodular_iff]
  intro a b ha hb
  change f a < (k : ℕ∞) at ha
  change f b < (k : ℕ∞) at hb
  have ha_top : f a ≠ ⊤ := ne_of_lt (ha.trans_le le_top)
  have hb_top : f b ≠ ⊤ := ne_of_lt (hb.trans_le le_top)
  lift f a to ℕ using ha_top with m hm
  lift f b to ℕ using hb_top with n hn
  have hmk : m < k := ENat.natCast_lt_natCast.mp (hm ▸ ha)
  have hnk : n < k := ENat.natCast_lt_natCast.mp (hn ▸ hb)
  by_contra h
  rw [not_or] at h
  have hsup : (k : ℕ∞) ≤ f (a ⊔ b) := not_lt.mp h.1
  have hinf : (k : ℕ∞) ≤ f (a ⊓ b) := not_lt.mp h.2
  have hsum : ((k + k : ℕ) : ℕ∞) ≤ ((m + n : ℕ) : ℕ∞) := by
    calc
      ((k + k : ℕ) : ℕ∞) = (k : ℕ∞) + (k : ℕ∞) := ENat.natCast_add k k
      _ ≤ f (a ⊔ b) + f (a ⊓ b) := add_le_add hsup hinf
      _ ≤ (m : ℕ∞) + (n : ℕ∞) := by simpa [← hm, ← hn] using hf_sub.apply a b
      _ = ((m + n : ℕ) : ℕ∞) := (ENat.natCast_add m n).symm
  exact absurd (ENat.natCast_le_natCast.mp hsum) (not_le.mpr (Nat.add_lt_add hmk hnk))

end SubmodularOrderFunctions

/-! ### Relative Infima and Suprema in Separation Posets -/

section RelativeBoundsDuality
variable {α : Type*} [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]

/-- Relative De Morgan duality: `u` is the greatest lower bound of `M` if and only if `sepInv u`
is the least upper bound of `sepInv '' M`. -/
theorem isGLB_iff_isLUB_sepInv {M : Set α} {u : α} :
    IsGLB M u ↔ IsLUB (sepInv '' M) (sepInv u) := by
  rw [isGLB_iff_le_iff, isLUB_iff_le_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · simpa [upperBounds, lowerBounds, sepInv_le_iff_le_sepInv] using h (sepInv y)
  · simpa [upperBounds, lowerBounds] using h (sepInv x)

/-- Relative De Morgan duality: `v` is the least upper bound of `M` if and only if `sepInv v` is
the greatest lower bound of `sepInv '' M`. -/
theorem isLUB_iff_isGLB_sepInv {M : Set α} {v : α} :
    IsLUB M v ↔ IsGLB (sepInv '' M) (sepInv v) := by
  have himg : sepInv '' (sepInv '' M) = M := by
    ext x
    simp
  rw [isGLB_iff_isLUB_sepInv, himg, sepInv_idem]

/-- Binary relative De Morgan duality for suprema: `v` is the supremum of `{a, b}` if and only if
`sepInv v` is the infimum of `{sepInv a, sepInv b}`. -/
theorem isLUB_pair_iff_isGLB_sepInv {a b v : α} :
    IsLUB {a, b} v ↔ IsGLB {sepInv a, sepInv b} (sepInv v) := by
  simpa [Set.image_pair] using isLUB_iff_isGLB_sepInv (M := {a, b}) (v := v)

/-- Binary relative De Morgan duality for infima: `u` is the infimum of `{a, b}` if and only if
`sepInv u` is the supremum of `{sepInv a, sepInv b}`. -/
theorem isGLB_pair_iff_isLUB_sepInv {a b u : α} :
    IsGLB {a, b} u ↔ IsLUB {sepInv a, sepInv b} (sepInv u) := by
  simpa [Set.image_pair] using isGLB_iff_isLUB_sepInv (M := {a, b}) (u := u)

end RelativeBoundsDuality

section RelativeBoundsIso
variable {α β : Type*} [PartialOrder α] [SepInvolution α] [PartialOrder β] [SepInvolution β]

/-- Separation isomorphisms preserve and reflect greatest lower bounds of subsets. -/
@[simp] theorem SepIso.isGLB_image_iff (e : SepIso α β) {M : Set α} {u : α} :
    IsGLB (e '' M) (e u) ↔ IsGLB M u :=
  ⟨IsGLB.of_image (map_le_map_iff e), fun h ↦ by
    have h' : IsGLB (e.symm '' (e '' M)) (e.symm (e u)) := by
      have himg : e.symm '' (e '' M) = M := by
        ext a
        exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
          fun ha ↦ ⟨e a, ⟨a, ha, rfl⟩, e.symm_apply_apply a⟩⟩
      rwa [himg, e.symm_apply_apply]
    exact IsGLB.of_image (map_le_map_iff e.symm) h'⟩

/-- Separation isomorphisms preserve and reflect least upper bounds of subsets. -/
@[simp] theorem SepIso.isLUB_image_iff (e : SepIso α β) {M : Set α} {v : α} :
    IsLUB (e '' M) (e v) ↔ IsLUB M v :=
  ⟨IsLUB.of_image (map_le_map_iff e), fun h ↦ by
    have h' : IsLUB (e.symm '' (e '' M)) (e.symm (e v)) := by
      have himg : e.symm '' (e '' M) = M := by
        ext a
        exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
          fun ha ↦ ⟨e a, ⟨a, ha, rfl⟩, e.symm_apply_apply a⟩⟩
      rwa [himg, e.symm_apply_apply]
    exact IsLUB.of_image (map_le_map_iff e.symm) h'⟩

/-- Separation isomorphisms preserve and reflect binary infima. -/
@[simp] theorem SepIso.isGLB_pair_iff (e : SepIso α β) {a b u : α} :
    IsGLB {e a, e b} (e u) ↔ IsGLB {a, b} u := by
  simpa only [Set.image_pair, Set.image_singleton] using
    e.isGLB_image_iff (M := {a, b}) (u := u)

/-- Separation isomorphisms preserve and reflect binary suprema. -/
@[simp] theorem SepIso.isLUB_pair_iff (e : SepIso α β) {a b v : α} :
    IsLUB {e a, e b} (e v) ↔ IsLUB {a, b} v := by
  simpa only [Set.image_pair, Set.image_singleton] using
    e.isLUB_image_iff (M := {a, b}) (v := v)

end RelativeBoundsIso

section RelativeBoundsSepSub
variable {α : Type*} [PartialOrder α] [SepInvolution α] {S : Set α} {hS : IsSepClosed S}

/-- If `M ⊆ S` has greatest lower bound `u ∈ S` in the ambient poset `α`, then `⟨u, hu⟩` is the
greatest lower bound of `{x : SepSub S hS | x.val ∈ M}` in `SepSub S hS`. -/
theorem SepSub.isGLB_of_ambient {M : Set α} {u : α} (hMS : M ⊆ S) (hu : u ∈ S)
    (hglb : IsGLB M u) :
    IsGLB {x : SepSub S hS | x.val ∈ M} ⟨u, hu⟩ := by
  refine ⟨fun x hx ↦ hglb.1 hx, fun t ht ↦ ?_⟩
  exact hglb.2 fun m hm ↦ @ht ⟨m, hMS hm⟩ hm

/-- If `M ⊆ S` has least upper bound `v ∈ S` in the ambient poset `α`, then `⟨v, hv⟩` is the
least upper bound of `{x : SepSub S hS | x.val ∈ M}` in `SepSub S hS`. -/
theorem SepSub.isLUB_of_ambient {M : Set α} {v : α} (hMS : M ⊆ S) (hv : v ∈ S)
    (hlub : IsLUB M v) :
    IsLUB {x : SepSub S hS | x.val ∈ M} ⟨v, hv⟩ := by
  refine ⟨fun x hx ↦ hlub.1 hx, fun t ht ↦ ?_⟩
  exact hlub.2 fun m hm ↦ @ht ⟨m, hMS hm⟩ hm

/-- Binary ambient-infimum compatibility for `SepSub S hS`. -/
theorem SepSub.isGLB_pair_of_ambient {a b u : α} (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S)
    (hglb : IsGLB {a, b} u) :
    IsGLB ({⟨a, ha⟩, ⟨b, hb⟩} : Set (SepSub S hS)) ⟨u, hu⟩ := by
  have hset : {x : SepSub S hS | x.val ∈ ({a, b} : Set α)} = {⟨a, ha⟩, ⟨b, hb⟩} := by
    ext x
    simp [← SepSub.val_inj]
  rw [← hset]
  exact SepSub.isGLB_of_ambient (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)) hu hglb

/-- Binary ambient-supremum compatibility for `SepSub S hS`. -/
theorem SepSub.isLUB_pair_of_ambient {a b v : α} (ha : a ∈ S) (hb : b ∈ S) (hv : v ∈ S)
    (hlub : IsLUB {a, b} v) :
    IsLUB ({⟨a, ha⟩, ⟨b, hb⟩} : Set (SepSub S hS)) ⟨v, hv⟩ := by
  have hset : {x : SepSub S hS | x.val ∈ ({a, b} : Set α)} = {⟨a, ha⟩, ⟨b, hb⟩} := by
    ext x
    simp [← SepSub.val_inj]
  rw [← hset]
  exact SepSub.isLUB_of_ambient (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)) hv hlub

end RelativeBoundsSepSub

section RelativeBoundsAmbientLattice
variable {U : Type*} [Lattice U] [SepInvolution U] {S : Set U} {hS : IsSepClosed S}

/-- If `a, b ∈ S` have ambient join `a ⊔ b ∈ S` in a separation universe `U`, then `⟨a ⊔ b, hsup⟩`
is the relative supremum of `{⟨a, ha⟩, ⟨b, hb⟩}` in `SepSub S hS`. -/
theorem SepSub.isLUB_pair_sup {a b : U} (ha : a ∈ S) (hb : b ∈ S) (hsup : a ⊔ b ∈ S) :
    IsLUB ({⟨a, ha⟩, ⟨b, hb⟩} : Set (SepSub S hS)) ⟨a ⊔ b, hsup⟩ :=
  SepSub.isLUB_pair_of_ambient ha hb hsup isLUB_pair

/-- If `a, b ∈ S` have ambient meet `a ⊓ b ∈ S` in a separation universe `U`, then `⟨a ⊓ b, hinf⟩`
is the relative infimum of `{⟨a, ha⟩, ⟨b, hb⟩}` in `SepSub S hS`. -/
theorem SepSub.isGLB_pair_inf {a b : U} (ha : a ∈ S) (hb : b ∈ S) (hinf : a ⊓ b ∈ S) :
    IsGLB ({⟨a, ha⟩, ⟨b, hb⟩} : Set (SepSub S hS)) ⟨a ⊓ b, hinf⟩ :=
  SepSub.isGLB_pair_of_ambient ha hb hinf isGLB_pair

end RelativeBoundsAmbientLattice

/-! ### The Abstract Fish Lemma and Sharpness of the Crossing Hypothesis -/

section AbstractFishLemma
variable {α : Type*} [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]

/-- Oriented supremum form of the abstract fish lemma: if `a` and `b` cross, an unoriented
separation `t` is nested with both `UnorientedSep.mk a` and `UnorientedSep.mk b`, and `v` is the
supremum of `{a, b}` in `α`, then `t` is nested with `UnorientedSep.mk v`. -/
theorem AreCrossing.isNested_of_isLUB {a b v : α} {t : UnorientedSep α}
    (hcross : AreCrossing a b)
    (hta : t.IsNested (UnorientedSep.mk a)) (htb : t.IsNested (UnorientedSep.mk b))
    (hlub : IsLUB {a, b} v) :
    t.IsNested (UnorientedSep.mk v) := by
  induction t using UnorientedSep.inductionOn with | h c =>
  rw [UnorientedSep.isNested_mk_iff] at hta htb ⊢
  have hav : a ≤ v := hlub.1 (Set.mem_insert a {b})
  have hbv : b ≤ v := hlub.1 (Set.mem_insert_of_mem a rfl)
  have ha_cases : c ≤ v ∨ sepInv c ≤ v ∨ a ≤ c ∨ a ≤ sepInv c := by
    rcases areNested_iff.mp hta with hca | hca | hac | hac
    · exact Or.inl (hca.trans hav)
    · exact Or.inr (Or.inr (Or.inr (le_sepInv_iff_sepInv_le.mp hca)))
    · exact Or.inr (Or.inr (Or.inl hac))
    · exact Or.inr (Or.inl ((sepInv_le_iff_le_sepInv.mp hac).trans hav))
  rcases ha_cases with hcv | hcv | hac | hac
  · exact AreNested.of_le hcv
  · exact areNested_sepInv_left.mp (AreNested.of_le hcv)
  · rcases areNested_iff.mp htb with hcb | hcb | hbc | hbc
    · exact AreNested.of_le (hcb.trans hbv)
    · exact (areCrossing_iff.mp hcross (AreNested.of_le_sepInv (hac.trans hcb))).elim
    · exact (AreNested.of_le
        (hlub.2 (by rintro _ (rfl | rfl); exacts [hac, hbc]))).symm
    · exact areNested_sepInv_left.mp (AreNested.of_le ((sepInv_le_iff_le_sepInv.mp hbc).trans hbv))
  · rcases areNested_iff.mp htb with hcb | hcb | hbc | hbc
    · exact AreNested.of_le (hcb.trans hbv)
    · have hvinv : v ≤ sepInv c := hlub.2 (by
        rintro _ (rfl | rfl)
        exacts [hac, le_sepInv_iff_sepInv_le.mp hcb])
      exact (AreNested.of_le_sepInv hvinv).symm
    · have hba : b ≤ sepInv a := hbc.trans (le_sepInv_iff_sepInv_le.mp hac)
      exact (areCrossing_iff.mp hcross (AreNested.of_le_sepInv hba).symm).elim
    · exact areNested_sepInv_left.mp (AreNested.of_le ((sepInv_le_iff_le_sepInv.mp hbc).trans hbv))

/-- Oriented infimum form of the abstract fish lemma: if `a` and `b` cross, an unoriented
separation `t` is nested with both `UnorientedSep.mk a` and `UnorientedSep.mk b`, and `u` is the
infimum of `{a, b}` in `α`, then `t` is nested with `UnorientedSep.mk u`. -/
theorem AreCrossing.isNested_of_isGLB {a b u : α} {t : UnorientedSep α}
    (hcross : AreCrossing a b)
    (hta : t.IsNested (UnorientedSep.mk a)) (htb : t.IsNested (UnorientedSep.mk b))
    (hglb : IsGLB {a, b} u) :
    t.IsNested (UnorientedSep.mk u) := by
  have hlub : IsLUB {sepInv a, sepInv b} (sepInv u) := isGLB_pair_iff_isLUB_sepInv.mp hglb
  have hcross' : AreCrossing (sepInv a) (sepInv b) := by simpa using hcross
  have hta' : t.IsNested (UnorientedSep.mk (sepInv a)) := by simpa using hta
  have htb' : t.IsNested (UnorientedSep.mk (sepInv b)) := by simpa using htb
  simpa using hcross'.isNested_of_isLUB hta' htb' hlub

/-- Unoriented supremum form of the abstract fish lemma: if `r` and `s` cross, `t` is nested with
both `r` and `s`, and orientations `a ∈ r` and `b ∈ s` admit a supremum `v` in `α`, then
`UnorientedSep.mk v` is nested with `t`. -/
theorem fish_lub {r s t : UnorientedSep α} (hcross : r.IsCrossing s)
    (htr : t.IsNested r) (hts : t.IsNested s) {a b v : α}
    (har : a ∈ r) (hbs : b ∈ s) (hlub : IsLUB {a, b} v) :
    (UnorientedSep.mk v).IsNested t := by
  rw [UnorientedSep.eq_mk_of_mem har] at hcross htr
  rw [UnorientedSep.eq_mk_of_mem hbs] at hcross hts
  exact ((UnorientedSep.isCrossing_mk_iff.mp hcross).isNested_of_isLUB htr hts hlub).symm

/-- Unoriented infimum form of the abstract fish lemma: if `r` and `s` cross, `t` is nested with
both `r` and `s`, and orientations `a ∈ r` and `b ∈ s` admit an infimum `u` in `α`, then
`UnorientedSep.mk u` is nested with `t`. -/
theorem fish_glb {r s t : UnorientedSep α} (hcross : r.IsCrossing s)
    (htr : t.IsNested r) (hts : t.IsNested s) {a b u : α}
    (har : a ∈ r) (hbs : b ∈ s) (hglb : IsGLB {a, b} u) :
    (UnorientedSep.mk u).IsNested t := by
  rw [UnorientedSep.eq_mk_of_mem har] at hcross htr
  rw [UnorientedSep.eq_mk_of_mem hbs] at hcross hts
  exact ((UnorientedSep.isCrossing_mk_iff.mp hcross).isNested_of_isGLB htr hts hglb).symm

end AbstractFishLemma

section FishSharpness

/-- Concrete 10-element subset of `Set (Fin 5)` witnessing that the crossing hypothesis on `a` and
`b` in the abstract fish lemma cannot be omitted. -/
def fishSharpnessSet : Set (Set (Fin 5)) :=
  {∅, Set.univ, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {0, 2}, {1, 3, 4}, {0, 1, 3}, {2, 4}}

theorem fishSharpnessSet_def :
    fishSharpnessSet =
      {∅, Set.univ, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {0, 2}, {1, 3, 4}, {0, 1, 3},
        {2, 4}} := by
  rfl

private lemma compl_eq_of_fin5 {A B : Set (Fin 5)}
    (h0 : (0 : Fin 5) ∈ A ↔ (0 : Fin 5) ∉ B)
    (h1 : (1 : Fin 5) ∈ A ↔ (1 : Fin 5) ∉ B)
    (h2 : (2 : Fin 5) ∈ A ↔ (2 : Fin 5) ∉ B)
    (h3 : (3 : Fin 5) ∈ A ↔ (3 : Fin 5) ∉ B)
    (h4 : (4 : Fin 5) ∈ A ↔ (4 : Fin 5) ∉ B) :
    Aᶜ = B := by
  ext i
  match i with
  | 0 => exact not_iff_comm.mp h0.symm
  | 1 => exact not_iff_comm.mp h1.symm
  | 2 => exact not_iff_comm.mp h2.symm
  | 3 => exact not_iff_comm.mp h3.symm
  | 4 => exact not_iff_comm.mp h4.symm

/-- `fishSharpnessSet` is closed under set complementation `sepInv` on `Set (Fin 5)`. -/
theorem isSepClosed_fishSharpnessSet : IsSepClosed fishSharpnessSet := by
  rw [isSepClosed_iff, fishSharpnessSet_def]
  rintro Y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · simp
  · simp
  · rw [sepInv_set_eq, compl_eq_of_fin5 (B := {1, 2, 3, 4})
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp
  · rw [sepInv_set_eq, compl_eq_of_fin5 (B := {0})
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp
  · rw [sepInv_set_eq, compl_eq_of_fin5 (B := {0, 2, 3, 4})
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp
  · rw [sepInv_set_eq, compl_eq_of_fin5 (B := {1})
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp
  · rw [sepInv_set_eq, compl_eq_of_fin5 (B := {1, 3, 4})
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp
  · rw [sepInv_set_eq, compl_eq_of_fin5 (B := {0, 2})
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp
  · rw [sepInv_set_eq, compl_eq_of_fin5 (B := {2, 4})
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp
  · rw [sepInv_set_eq, compl_eq_of_fin5 (B := {0, 1, 3})
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp

/-- Sharpness of the crossing hypothesis in the abstract fish lemma: there exist separations
`a, b, c, v` in `SepSub fishSharpnessSet isSepClosed_fishSharpnessSet` such that `a` and `b` are
nested, `c` is nested with both `a` and `b`, `v` is the supremum of `{a, b}` in the subsystem, and
yet `c` and `v` cross. -/
theorem exists_nested_isLUB_areCrossing :
    ∃ a b c v : SepSub fishSharpnessSet isSepClosed_fishSharpnessSet,
      AreNested a b ∧ AreNested c a ∧ AreNested c b ∧ IsLUB {a, b} v ∧ AreCrossing c v := by
  let a : SepSub fishSharpnessSet isSepClosed_fishSharpnessSet :=
    ⟨{0}, by simp [fishSharpnessSet_def]⟩
  let b : SepSub fishSharpnessSet isSepClosed_fishSharpnessSet :=
    ⟨{1}, by simp [fishSharpnessSet_def]⟩
  let c : SepSub fishSharpnessSet isSepClosed_fishSharpnessSet :=
    ⟨{0, 2}, by simp [fishSharpnessSet_def]⟩
  let v : SepSub fishSharpnessSet isSepClosed_fishSharpnessSet :=
    ⟨{0, 1, 3}, by simp [fishSharpnessSet_def]⟩
  refine ⟨a, b, c, v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SepSub.areNested_iff]
    refine AreNested.of_le_sepInv ?_
    change ({0} : Set (Fin 5)) ⊆ ({1} : Set (Fin 5))ᶜ
    rintro x rfl
    change (0 : Fin 5) ≠ 1
    decide
  · rw [SepSub.areNested_iff]
    refine (AreNested.of_le ?_).symm
    change ({0} : Set (Fin 5)) ⊆ {0, 2}
    rintro x rfl
    exact Or.inl rfl
  · rw [SepSub.areNested_iff]
    refine (AreNested.of_le_sepInv ?_).symm
    change ({1} : Set (Fin 5)) ⊆ ({0, 2} : Set (Fin 5))ᶜ
    rintro x rfl
    simp
  · refine ⟨?_, fun t ht ↦ ?_⟩
    · rintro x (rfl | rfl)
      · change ({0} : Set (Fin 5)) ⊆ {0, 1, 3}
        rintro i rfl
        exact Or.inl rfl
      · change ({1} : Set (Fin 5)) ⊆ {0, 1, 3}
        rintro i rfl
        exact Or.inr (Or.inl rfl)
    · have h0 : (0 : Fin 5) ∈ t.val := ht (Set.mem_insert a {b}) rfl
      have h1 : (1 : Fin 5) ∈ t.val := ht (Set.mem_insert_of_mem a rfl) rfl
      have hsub : ∀ Y : Set (Fin 5), Y ∈ fishSharpnessSet →
          (0 : Fin 5) ∈ Y → (1 : Fin 5) ∈ Y → ({0, 1, 3} : Set (Fin 5)) ⊆ Y := by
        rw [fishSharpnessSet_def]
        rintro Y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) hY0 hY1
        · exact False.elim hY0
        · exact Set.subset_univ _
        · exact absurd hY1 (by decide)
        · exact absurd hY0 (by decide)
        · exact absurd hY0 (by decide)
        · exact absurd hY1 (by decide)
        · exact absurd hY1 (by decide)
        · exact absurd hY0 (by decide)
        · exact subset_rfl
        · exact absurd hY0 (by decide)
      exact hsub t.val t.mem h0 h1
  · rw [SepSub.areCrossing_iff, areCrossing_iff, areNested_iff]
    change ¬ (({0, 2} : Set (Fin 5)) ⊆ {0, 1, 3} ∨
      ({0, 2} : Set (Fin 5)) ⊆ ({0, 1, 3} : Set (Fin 5))ᶜ ∨
      ({0, 1, 3} : Set (Fin 5)) ⊆ {0, 2} ∨
      ({0, 1, 3} : Set (Fin 5))ᶜ ⊆ {0, 2})
    rintro (hcv | hcv | hvc | hvc)
    · have h2 : (2 : Fin 5) ∈ ({0, 1, 3} : Set (Fin 5)) := hcv (Or.inr rfl)
      exact absurd h2 (by decide)
    · have h0 : (0 : Fin 5) ∈ ({0, 1, 3} : Set (Fin 5))ᶜ := hcv (Or.inl rfl)
      exact h0 (Or.inl rfl)
    · have h1 : (1 : Fin 5) ∈ ({0, 2} : Set (Fin 5)) := hvc (Or.inr (Or.inl rfl))
      exact absurd h1 (by decide)
    · have h4 : (4 : Fin 5) ∈ ({0, 2} : Set (Fin 5)) := hvc (by simp)
      exact absurd h4 (by decide)

end FishSharpness

end Separation
