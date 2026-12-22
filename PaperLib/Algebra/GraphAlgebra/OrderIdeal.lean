module

public import PaperLib.Combinatorics.Quiver.InfinitePath
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Row-Finite Quivers, Hereditary Saturated Sets, and Monoid Order-Ideals

This module develops row-finite quivers, hereditary and saturated vertex subsets of arbitrary
quivers, and order-ideals of additive commutative monoids, together with their complete-lattice
structures and nontrivial separation witnesses:

1. **Row-finite quivers and hereditary saturated vertex sets (`namespace Quiver`)**:
   `Quiver.IsRowFinite`, `Quiver.IsHereditarySet`, `Quiver.IsSaturatedSet`,
   `Quiver.IsHereditarySaturated`, closure laws under $\emptyset$, `Set.univ`, binary
   intersections, `sInter`, and `iInter`, the bundled type `Quiver.HereditarySaturatedSet` with
   `SetLike` and `CompleteLattice` (`sInf` equal to set-theoretic intersection), and nontrivial
   positive and negative witnesses on `Quiver.DisjointTwoLoopsQuiver`, `Quiver.CompleteTwoQuiver`,
   and `Quiver.InfiniteEmitterTwoQuiver`.
2. **Order-ideals of additive commutative monoids (`namespace AddCommMonoid`)**:
   `AddCommMonoid.IsOrderIdeal`, the bundled type `AddCommMonoid.OrderIdeal` with `SetLike` and
   `CompleteLattice` (`sInf` equal to set-theoretic intersection), scalar and finite-sum
   closure/reflection laws, homomorphic pullback `AddCommMonoid.OrderIdeal.comap`, and nontrivial
   positive and negative witnesses on `ℕ × ℕ`.

## Main declarations

* `Quiver.IsRowFinite`, `Quiver.IsHereditarySet`, `Quiver.IsSaturatedSet`,
  `Quiver.IsHereditarySaturated`, `Quiver.HereditarySaturatedSet`,
  `Quiver.HereditarySaturatedSet.instCompleteLattice`, `Quiver.HereditarySaturatedSet.coe_sInf`.
* `AddCommMonoid.IsOrderIdeal`, `AddCommMonoid.OrderIdeal`, `AddCommMonoid.OrderIdeal.comap`,
  `AddCommMonoid.OrderIdeal.instCompleteLattice`, `AddCommMonoid.OrderIdeal.coe_sInf`.
-/

public section

universe u v

/-! ### 1. Row-finite quivers and hereditary saturated vertex sets -/

namespace Quiver

section HereditarySaturated

variable {V : Type u} [Quiver.{v} V]

variable (V) in
/-- A quiver `V` is *row-finite* if the outgoing star `Quiver.Star u` is finite for every vertex
`u : V`. -/
@[expose] def IsRowFinite : Prop :=
  ∀ u : V, Finite (Star u)

variable (V) in
/-- Definitional unfolding of `Quiver.IsRowFinite`. -/
lemma isRowFinite_def :
    IsRowFinite V = ∀ u : V, Finite (Star u) := (rfl)

/-- A quiver `V` is row-finite if and only if `Quiver.Star u` is finite for every `u : V`. -/
@[simp, grind =] theorem isRowFinite_iff :
    IsRowFinite V ↔ ∀ u : V, Finite (Star u) := Iff.rfl

/-- Every quiver with finitely many vertices and finite hom-types is row-finite. -/
theorem isRowFinite_of_finite [Finite V] [∀ u v : V, Finite (u ⟶ v)] : IsRowFinite V :=
  fun u ↦ instFiniteStar u

/-- In a row-finite quiver, the outgoing star of every vertex is finite. -/
theorem IsRowFinite.finite_star (hrow : IsRowFinite V) (u : V) : Finite (Star u) :=
  hrow u

/-- In a row-finite quiver, a vertex is regular if and only if it is not a sink. -/
theorem IsRowFinite.isRegularVertex_iff_not_isSink (hrow : IsRowFinite V) {u : V} :
    IsRegularVertex u ↔ ¬ TauCeti.Quiver.IsSink u :=
  @Quiver.isRegularVertex_iff_not_isSink V _ u (hrow u)

/-- A subset `H : Set V` is *hereditary* if `u ∈ H` and `Nonempty (u ⟶ v)` imply `v ∈ H`. -/
@[expose] def IsHereditarySet (H : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ H → Nonempty (u ⟶ v) → v ∈ H

/-- Definitional unfolding of `Quiver.IsHereditarySet`. -/
lemma isHereditarySet_def (H : Set V) :
    IsHereditarySet H = ∀ ⦃u v : V⦄, u ∈ H → Nonempty (u ⟶ v) → v ∈ H := (rfl)

/-- A vertex subset `H` is hereditary iff it is closed under following nonempty hom-types. -/
@[simp, grind =] theorem isHereditarySet_iff {H : Set V} :
    IsHereditarySet H ↔ ∀ ⦃u v : V⦄, u ∈ H → Nonempty (u ⟶ v) → v ∈ H := Iff.rfl

/-- Hereditary vertex subsets are closed along individual outgoing arrows. -/
theorem IsHereditarySet.mem_of_hom {H : Set V} (hH : IsHereditarySet H) {u v : V}
    (hu : u ∈ H) (e : u ⟶ v) : v ∈ H :=
  hH hu ⟨e⟩

/-- Hereditary vertex subsets are closed along arbitrary directed paths. -/
theorem IsHereditarySet.mem_of_path {H : Set V} (hH : IsHereditarySet H) {u v : V}
    (hu : u ∈ H) (p : Path u v) : v ∈ H := by
  induction p with
  | nil => exact hu
  | cons _ e ih => exact hH.mem_of_hom ih e

/-- The empty vertex subset `∅` is hereditary. -/
theorem isHereditarySet_empty : IsHereditarySet (∅ : Set V) :=
  fun _ _ hu _ ↦ False.elim hu

/-- The full vertex set `Set.univ` is hereditary. -/
theorem isHereditarySet_univ : IsHereditarySet (Set.univ : Set V) :=
  fun _ _ _ _ ↦ trivial

/-- The intersection of two hereditary vertex subsets is hereditary. -/
theorem IsHereditarySet.inter {H₁ H₂ : Set V} (h₁ : IsHereditarySet H₁)
    (h₂ : IsHereditarySet H₂) : IsHereditarySet (H₁ ∩ H₂) :=
  fun _ _ ⟨hu₁, hu₂⟩ he ↦ ⟨h₁ hu₁ he, h₂ hu₂ he⟩

/-- Arbitrary `sInter` intersections of hereditary vertex subsets are hereditary. -/
theorem isHereditarySet_sInter {𝒜 : Set (Set V)} (h𝒜 : ∀ H ∈ 𝒜, IsHereditarySet H) :
    IsHereditarySet (⋂₀ 𝒜) :=
  fun _ _ hu he H hH ↦ h𝒜 H hH (hu H hH) he

/-- Arbitrary indexed intersections of hereditary vertex subsets are hereditary. -/
theorem isHereditarySet_iInter {ι : Sort*} {H : ι → Set V} (hH : ∀ i, IsHereditarySet (H i)) :
    IsHereditarySet (⋂ i, H i) :=
  fun _ _ hu he ↦ Set.mem_iInter.mpr fun i ↦ hH i (Set.mem_iInter.mp hu i) he

/-- A subset `H : Set V` is *saturated* if every regular vertex `u` whose outgoing star heads all
lie in `H` also belongs to `H`. -/
@[expose] def IsSaturatedSet (H : Set V) : Prop :=
  ∀ ⦃u : V⦄, IsRegularVertex u → (∀ s : Star u, s.1 ∈ H) → u ∈ H

/-- Definitional unfolding of `Quiver.IsSaturatedSet`. -/
lemma isSaturatedSet_def (H : Set V) :
    IsSaturatedSet H = ∀ ⦃u : V⦄, IsRegularVertex u → (∀ s : Star u, s.1 ∈ H) → u ∈ H := (rfl)

/-- A vertex subset `H` is saturated iff every regular vertex whose outgoing heads lie in `H`
also lies in `H`. -/
@[simp, grind =] theorem isSaturatedSet_iff {H : Set V} :
    IsSaturatedSet H ↔ ∀ ⦃u : V⦄, IsRegularVertex u → (∀ s : Star u, s.1 ∈ H) → u ∈ H := Iff.rfl

/-- The empty vertex subset `∅` is saturated. -/
theorem isSaturatedSet_empty : IsSaturatedSet (∅ : Set V) :=
  fun _ ⟨⟨s₀⟩, _⟩ hs ↦ False.elim (hs s₀)

/-- The full vertex set `Set.univ` is saturated. -/
theorem isSaturatedSet_univ : IsSaturatedSet (Set.univ : Set V) :=
  fun _ _ _ ↦ trivial

/-- The intersection of two saturated vertex subsets is saturated. -/
theorem IsSaturatedSet.inter {H₁ H₂ : Set V} (h₁ : IsSaturatedSet H₁) (h₂ : IsSaturatedSet H₂) :
    IsSaturatedSet (H₁ ∩ H₂) :=
  fun _ hu hs ↦ ⟨h₁ hu fun s ↦ (hs s).1, h₂ hu fun s ↦ (hs s).2⟩

/-- Arbitrary `sInter` intersections of saturated vertex subsets are saturated. -/
theorem isSaturatedSet_sInter {𝒜 : Set (Set V)} (h𝒜 : ∀ H ∈ 𝒜, IsSaturatedSet H) :
    IsSaturatedSet (⋂₀ 𝒜) :=
  fun _ hu hs H hH ↦ h𝒜 H hH hu fun s ↦ hs s H hH

/-- Arbitrary indexed intersections of saturated vertex subsets are saturated. -/
theorem isSaturatedSet_iInter {ι : Sort*} {H : ι → Set V} (hH : ∀ i, IsSaturatedSet (H i)) :
    IsSaturatedSet (⋂ i, H i) :=
  fun _ hu hs ↦ Set.mem_iInter.mpr fun i ↦ hH i hu fun s ↦ Set.mem_iInter.mp (hs s) i

/-- A subset `H : Set V` is *hereditary and saturated* if it is both hereditary and saturated. -/
@[expose] def IsHereditarySaturated (H : Set V) : Prop :=
  IsHereditarySet H ∧ IsSaturatedSet H

/-- Definitional unfolding of `Quiver.IsHereditarySaturated`. -/
lemma isHereditarySaturated_def (H : Set V) :
    IsHereditarySaturated H = (IsHereditarySet H ∧ IsSaturatedSet H) := (rfl)

/-- A vertex subset `H` is hereditary-saturated iff it is both hereditary and saturated. -/
@[simp, grind =] theorem isHereditarySaturated_iff {H : Set V} :
    IsHereditarySaturated H ↔ IsHereditarySet H ∧ IsSaturatedSet H := Iff.rfl

/-- Every hereditary-saturated vertex subset is hereditary. -/
theorem IsHereditarySaturated.isHereditarySet {H : Set V} (hH : IsHereditarySaturated H) :
    IsHereditarySet H := hH.1

/-- Every hereditary-saturated vertex subset is saturated. -/
theorem IsHereditarySaturated.isSaturatedSet {H : Set V} (hH : IsHereditarySaturated H) :
    IsSaturatedSet H := hH.2

/-- The empty vertex subset `∅` is hereditary and saturated. -/
theorem isHereditarySaturated_empty : IsHereditarySaturated (∅ : Set V) :=
  ⟨isHereditarySet_empty, isSaturatedSet_empty⟩

/-- The full vertex set `Set.univ` is hereditary and saturated. -/
theorem isHereditarySaturated_univ : IsHereditarySaturated (Set.univ : Set V) :=
  ⟨isHereditarySet_univ, isSaturatedSet_univ⟩

/-- The intersection of two hereditary-saturated vertex subsets is hereditary and saturated. -/
theorem IsHereditarySaturated.inter {H₁ H₂ : Set V} (h₁ : IsHereditarySaturated H₁)
    (h₂ : IsHereditarySaturated H₂) : IsHereditarySaturated (H₁ ∩ H₂) :=
  ⟨h₁.1.inter h₂.1, h₁.2.inter h₂.2⟩

/-- Arbitrary `sInter` intersections of hereditary-saturated subsets are hereditary-saturated. -/
theorem isHereditarySaturated_sInter {𝒜 : Set (Set V)}
    (h𝒜 : ∀ H ∈ 𝒜, IsHereditarySaturated H) : IsHereditarySaturated (⋂₀ 𝒜) :=
  ⟨isHereditarySet_sInter fun H hH ↦ (h𝒜 H hH).1,
   isSaturatedSet_sInter fun H hH ↦ (h𝒜 H hH).2⟩

/-- Arbitrary indexed intersections of hereditary-saturated subsets are hereditary-saturated. -/
theorem isHereditarySaturated_iInter {ι : Sort*} {H : ι → Set V}
    (hH : ∀ i, IsHereditarySaturated (H i)) : IsHereditarySaturated (⋂ i, H i) :=
  ⟨isHereditarySet_iInter fun i ↦ (hH i).1, isSaturatedSet_iInter fun i ↦ (hH i).2⟩

variable (V) in
/-- The complete lattice $\mathcal{H}_Q$ of hereditary saturated vertex subsets of a quiver `V`. -/
@[expose] def HereditarySaturatedSet : Type u :=
  {H : Set V // IsHereditarySaturated H}

variable (V) in
/-- Definitional unfolding of `Quiver.HereditarySaturatedSet`. -/
lemma hereditarySaturatedSet_def :
    HereditarySaturatedSet V = {H : Set V // IsHereditarySaturated H} := (rfl)

namespace HereditarySaturatedSet

/-- `SetLike` instance identifying each `HereditarySaturatedSet V` with its underlying `Set V`. -/
instance instSetLike : SetLike (HereditarySaturatedSet V) V :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Partial order on `HereditarySaturatedSet V` by set inclusion. -/
instance instPartialOrder : PartialOrder (HereditarySaturatedSet V) :=
  .ofSetLike (HereditarySaturatedSet V)

/-- Two hereditary saturated vertex sets are equal if they contain the same vertices. -/
@[ext] theorem ext {H₁ H₂ : HereditarySaturatedSet V} (h : ∀ v : V, v ∈ H₁ ↔ v ∈ H₂) :
    H₁ = H₂ :=
  SetLike.ext h

/-- Construct a `HereditarySaturatedSet V` from a subset `H : Set V` and its proof. -/
@[expose] def ofSet (H : Set V) (hH : IsHereditarySaturated H) : HereditarySaturatedSet V :=
  ⟨H, hH⟩

/-- Definitional unfolding of `HereditarySaturatedSet.ofSet`. -/
lemma ofSet_def (H : Set V) (hH : IsHereditarySaturated H) : ofSet H hH = ⟨H, hH⟩ := (rfl)

/-- The underlying vertex set of `ofSet H hH` is `H`. -/
@[simp, norm_cast] theorem coe_ofSet (H : Set V) (hH : IsHereditarySaturated H) :
    (ofSet H hH : Set V) = H := (rfl)

/-- Membership in `ofSet H hH` agrees with membership in `H`. -/
@[simp, grind =] theorem mem_ofSet {H : Set V} {hH : IsHereditarySaturated H} {v : V} :
    v ∈ ofSet H hH ↔ v ∈ H := Iff.rfl

/-- The underlying set of a `HereditarySaturatedSet V` is hereditary and saturated. -/
theorem isHereditarySaturated (H : HereditarySaturatedSet V) :
    IsHereditarySaturated (H : Set V) := H.property

/-- The underlying set of a `HereditarySaturatedSet V` is hereditary. -/
theorem isHereditarySet (H : HereditarySaturatedSet V) : IsHereditarySet (H : Set V) := H.property.1

/-- The underlying set of a `HereditarySaturatedSet V` is saturated. -/
theorem isSaturatedSet (H : HereditarySaturatedSet V) : IsSaturatedSet (H : Set V) := H.property.2

/-- Hereditary closure of `H : HereditarySaturatedSet V` along a single arrow. -/
theorem mem_of_hom (H : HereditarySaturatedSet V) {u v : V} (hu : u ∈ H) (e : u ⟶ v) : v ∈ H :=
  H.isHereditarySet.mem_of_hom hu e

/-- Hereditary closure of `H : HereditarySaturatedSet V` along a directed path. -/
theorem mem_of_path (H : HereditarySaturatedSet V) {u v : V} (hu : u ∈ H) (p : Path u v) :
    v ∈ H :=
  H.isHereditarySet.mem_of_path hu p

/-- Saturation of `H : HereditarySaturatedSet V` at a regular vertex `u`. -/
theorem mem_of_star (H : HereditarySaturatedSet V) {u : V} (hu : IsRegularVertex u)
    (hs : ∀ s : Star u, s.1 ∈ H) : u ∈ H :=
  H.isSaturatedSet hu hs

/-- Top element `⊤ = Set.univ` of `HereditarySaturatedSet V`. -/
instance instTop : Top (HereditarySaturatedSet V) :=
  ⟨⟨Set.univ, isHereditarySaturated_univ⟩⟩

/-- Bottom element `⊥ = ∅` of `HereditarySaturatedSet V`. -/
instance instBot : Bot (HereditarySaturatedSet V) :=
  ⟨⟨∅, isHereditarySaturated_empty⟩⟩

/-- `HereditarySaturatedSet V` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (HereditarySaturatedSet V) := ⟨⊥⟩

/-- Binary intersection `H₁ ⊓ H₂` of hereditary saturated vertex sets. -/
instance instMin : Min (HereditarySaturatedSet V) :=
  ⟨fun H₁ H₂ ↦ ⟨(H₁ : Set V) ∩ H₂, H₁.property.inter H₂.property⟩⟩

/-- Arbitrary infimum `sInf 𝒜` of hereditary saturated vertex sets, given by set intersection. -/
instance instInfSet : InfSet (HereditarySaturatedSet V) :=
  ⟨fun 𝒜 ↦ ⟨⋂ H ∈ 𝒜, (H : Set V),
    isHereditarySaturated_iInter fun H ↦ isHereditarySaturated_iInter fun _ ↦ H.property⟩⟩

/-- Binary supremum `H₁ ⊔ H₂` of hereditary saturated vertex sets (hull of the union). -/
instance instMax : Max (HereditarySaturatedSet V) :=
  ⟨fun H₁ H₂ ↦ sInf {K : HereditarySaturatedSet V | H₁ ≤ K ∧ H₂ ≤ K}⟩

/-- Arbitrary supremum `sSup 𝒜` of hereditary saturated vertex sets. -/
instance instSupSet : SupSet (HereditarySaturatedSet V) :=
  ⟨fun 𝒜 ↦ sInf {K : HereditarySaturatedSet V | ∀ H ∈ 𝒜, H ≤ K}⟩

/-- The underlying set of `⊤ : HereditarySaturatedSet V` is `Set.univ`. -/
@[simp, norm_cast] theorem coe_top : ((⊤ : HereditarySaturatedSet V) : Set V) = Set.univ := (rfl)

/-- Every vertex belongs to `⊤ : HereditarySaturatedSet V`. -/
@[simp] theorem mem_top (v : V) : v ∈ (⊤ : HereditarySaturatedSet V) := trivial

/-- The underlying set of `⊥ : HereditarySaturatedSet V` is `∅`. -/
@[simp, norm_cast] theorem coe_bot : ((⊥ : HereditarySaturatedSet V) : Set V) = ∅ := (rfl)

/-- No vertex belongs to `⊥ : HereditarySaturatedSet V`. -/
@[simp] theorem notMem_bot (v : V) : v ∉ (⊥ : HereditarySaturatedSet V) := id

/-- The underlying set of `H₁ ⊓ H₂` is the set intersection `(H₁ : Set V) ∩ H₂`. -/
@[simp, norm_cast] theorem coe_inf (H₁ H₂ : HereditarySaturatedSet V) :
    ((H₁ ⊓ H₂ : HereditarySaturatedSet V) : Set V) = (H₁ : Set V) ∩ H₂ := (rfl)

/-- A vertex belongs to `H₁ ⊓ H₂` iff it belongs to both `H₁` and `H₂`. -/
@[simp, grind =] theorem mem_inf {H₁ H₂ : HereditarySaturatedSet V} {v : V} :
    v ∈ H₁ ⊓ H₂ ↔ v ∈ H₁ ∧ v ∈ H₂ := Iff.rfl

/-- Arbitrary infima in `HereditarySaturatedSet V` coincide with set-theoretic intersections. -/
@[simp, norm_cast] theorem coe_sInf (𝒜 : Set (HereditarySaturatedSet V)) :
    ((sInf 𝒜 : HereditarySaturatedSet V) : Set V) = ⋂ H ∈ 𝒜, (H : Set V) := (rfl)

/-- A vertex belongs to `sInf 𝒜` iff it belongs to every `H ∈ 𝒜`. -/
@[simp, grind =] theorem mem_sInf {𝒜 : Set (HereditarySaturatedSet V)} {v : V} :
    v ∈ sInf 𝒜 ↔ ∀ H ∈ 𝒜, v ∈ H := Set.mem_iInter₂

/-- Complete lattice structure on `HereditarySaturatedSet V` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (HereditarySaturatedSet V) where
  __ := instPartialOrder
  top := ⊤
  le_top _ _ _ := trivial
  bot := ⊥
  bot_le _ _ hv := False.elim hv
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  le_inf _ _ _ h₁ h₂ _ hv := ⟨h₁ hv, h₂ hv⟩
  sInf := InfSet.sInf
  isGLB_sInf _ := ⟨fun _ hH _ hv ↦ Set.mem_iInter₂.mp hv _ hH,
    fun _ hB _ hv ↦ Set.mem_iInter₂.mpr fun _ hH ↦ hB hH hv⟩
  sup := (· ⊔ ·)
  le_sup_left _ _ _ hv := Set.mem_iInter₂.mpr fun _ hK ↦ hK.1 hv
  le_sup_right _ _ _ hv := Set.mem_iInter₂.mpr fun _ hK ↦ hK.2 hv
  sup_le _ _ K h₁ h₂ _ hv := Set.mem_iInter₂.mp hv K ⟨h₁, h₂⟩
  sSup := SupSet.sSup
  isLUB_sSup _ := ⟨fun _ hH _ hv ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hK _ hH hv,
    fun K hK _ hv ↦ Set.mem_iInter₂.mp hv K hK⟩

end HereditarySaturatedSet

end HereditarySaturated

section HereditarySaturatedWitnesses

/-- `CompleteTwoQuiver` is row-finite. -/
theorem isRowFinite_completeTwoQuiver : IsRowFinite CompleteTwoQuiver :=
  isRowFinite_of_finite

/-- `DisjointTwoLoopsQuiver` is row-finite. -/
theorem isRowFinite_disjointTwoLoopsQuiver : IsRowFinite DisjointTwoLoopsQuiver :=
  isRowFinite_of_finite

/-- Combined nontrivial positive and negative existence witness for `Quiver.IsRowFinite`. -/
theorem exists_nontrivial_isRowFinite_and_not :
    (∃ (V : Type) (_ : Quiver.{0} V) (_ : Nontrivial V), IsRowFinite V) ∧
    (∃ (V : Type) (_ : Quiver.{0} V) (_ : Nontrivial V), ¬ IsRowFinite V) := by
  refine ⟨⟨CompleteTwoQuiver, inferInstance, inferInstance, isRowFinite_completeTwoQuiver⟩,
    ⟨InfiniteEmitterTwoQuiver, inferInstance, inferInstance, fun h ↦ ?_⟩⟩
  let u : InfiniteEmitterTwoQuiver := false
  exact @not_finite (@Star InfiniteEmitterTwoQuiver _ u)
    isInfiniteEmitter_infiniteEmitterTwoQuiver_false (h u)

/-- Positive nontrivial witness: on `DisjointTwoLoopsQuiver`, `{false}` is nonempty, proper,
hereditary, and saturated. -/
theorem isHereditarySaturated_disjointTwoLoopsQuiver_singleton_false :
    IsHereditarySaturated ({(false : DisjointTwoLoopsQuiver)} : Set DisjointTwoLoopsQuiver) := by
  refine ⟨fun u v hu ⟨e⟩ ↦ e.down ▸ hu, fun u _ hs ↦ ?_⟩
  exact hs ⟨u, (⟨rfl⟩ : u ⟶ u)⟩

/-- On `CompleteTwoQuiver`, `{false}` is saturated (since every vertex emits an arrow to `true`),
separating `IsSaturatedSet` from `IsHereditarySet`. -/
theorem isSaturatedSet_completeTwoQuiver_singleton_false :
    IsSaturatedSet ({(false : CompleteTwoQuiver)} : Set CompleteTwoQuiver) := by
  intro u _ hs
  let w : CompleteTwoQuiver := true
  have hw : w ∈ ({(false : CompleteTwoQuiver)} : Set CompleteTwoQuiver) :=
    hs ⟨w, (() : u ⟶ w)⟩
  exact False.elim (Bool.noConfusion (Set.mem_singleton_iff.mp hw))

/-- Negative nontrivial witness: on `CompleteTwoQuiver`, `{false}` is neither hereditary nor
hereditary-saturated. -/
theorem not_isHereditarySet_completeTwoQuiver_singleton_false :
    ¬ IsHereditarySet ({(false : CompleteTwoQuiver)} : Set CompleteTwoQuiver) := by
  intro h
  let u : CompleteTwoQuiver := false
  let v : CompleteTwoQuiver := true
  have hv : v ∈ ({(false : CompleteTwoQuiver)} : Set CompleteTwoQuiver) :=
    h.mem_of_hom (u := u) (v := v) (Set.mem_singleton u) ()
  exact Bool.noConfusion (Set.mem_singleton_iff.mp hv)

/-- On `CompleteTwoQuiver`, `{false}` is not hereditary-saturated. -/
theorem not_isHereditarySaturated_completeTwoQuiver_singleton_false :
    ¬ IsHereditarySaturated ({(false : CompleteTwoQuiver)} : Set CompleteTwoQuiver) :=
  fun h ↦ not_isHereditarySet_completeTwoQuiver_singleton_false h.1

/-- Combined nontrivial positive and negative existence witness for `Quiver.IsHereditarySet`. -/
theorem exists_nontrivial_isHereditarySet_and_not :
    (∃ (V : Type) (_ : Quiver.{0} V) (_ : Nontrivial V) (H : Set V),
      H.Nonempty ∧ H ≠ Set.univ ∧ IsHereditarySet H) ∧
    (∃ (V : Type) (_ : Quiver.{0} V) (_ : Nontrivial V) (H : Set V),
      ¬ IsHereditarySet H) := by
  refine ⟨⟨DisjointTwoLoopsQuiver, inferInstance, inferInstance,
      {(false : DisjointTwoLoopsQuiver)}, ⟨(false : DisjointTwoLoopsQuiver), rfl⟩, ?_,
      isHereditarySaturated_disjointTwoLoopsQuiver_singleton_false.1⟩,
    ⟨CompleteTwoQuiver, inferInstance, inferInstance, {(false : CompleteTwoQuiver)},
      not_isHereditarySet_completeTwoQuiver_singleton_false⟩⟩
  intro huniv
  have ht : (true : DisjointTwoLoopsQuiver) ∈
      ({(false : DisjointTwoLoopsQuiver)} : Set DisjointTwoLoopsQuiver) :=
    huniv.symm ▸ Set.mem_univ _
  exact Bool.noConfusion (Set.mem_singleton_iff.mp ht)

/-- Combined nontrivial positive and negative existence witness for `Quiver.IsSaturatedSet`. -/
theorem exists_nontrivial_isSaturatedSet_and_not :
    (∃ (V : Type) (_ : Quiver.{0} V) (_ : Nontrivial V) (H : Set V),
      H.Nonempty ∧ H ≠ Set.univ ∧ IsSaturatedSet H) ∧
    (∃ (V : Type) (_ : Quiver.{0} V) (_ : Nontrivial V) (H : Set V),
      ¬ IsSaturatedSet H) := by
  refine ⟨⟨CompleteTwoQuiver, inferInstance, inferInstance,
      {(false : CompleteTwoQuiver)}, ⟨(false : CompleteTwoQuiver), rfl⟩, ?_,
      isSaturatedSet_completeTwoQuiver_singleton_false⟩, ?_⟩
  · intro huniv
    have ht : (true : CompleteTwoQuiver) ∈
        ({(false : CompleteTwoQuiver)} : Set CompleteTwoQuiver) :=
      huniv.symm ▸ Set.mem_univ _
    exact Bool.noConfusion (Set.mem_singleton_iff.mp ht)
  · let q : Quiver.{0} Bool := ⟨fun _ b ↦ PLift (b = true)⟩
    refine ⟨Bool, q, inferInstance, {true}, fun hsat ↦ ?_⟩
    have hfin : @Finite (@Star Bool q false) := by
      have hsub : ∀ b : Bool, Subsingleton (@Quiver.Hom Bool q false b) :=
        fun _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
      exact @instFiniteStar Bool q false inferInstance fun b ↦ @Finite.of_subsingleton _ (hsub b)
    have hreg : @IsRegularVertex Bool q false := ⟨⟨⟨true, ⟨rfl⟩⟩⟩, hfin⟩
    have hmem : false ∈ ({true} : Set Bool) :=
      @hsat false hreg fun s ↦ Set.mem_singleton_iff.mpr s.2.down
    exact Bool.noConfusion (Set.mem_singleton_iff.mp hmem)

/-- Combined nontrivial positive and negative existence witness for `IsHereditarySaturated`. -/
theorem exists_nontrivial_isHereditarySaturated_and_not :
    (∃ (V : Type) (_ : Quiver.{0} V) (_ : Nontrivial V) (H : Set V),
      H.Nonempty ∧ H ≠ Set.univ ∧ IsHereditarySaturated H) ∧
    (∃ (V : Type) (_ : Quiver.{0} V) (_ : Nontrivial V) (H : Set V),
      ¬ IsHereditarySaturated H) := by
  refine ⟨⟨DisjointTwoLoopsQuiver, inferInstance, inferInstance,
      {(false : DisjointTwoLoopsQuiver)}, ⟨(false : DisjointTwoLoopsQuiver), rfl⟩, ?_,
      isHereditarySaturated_disjointTwoLoopsQuiver_singleton_false⟩,
    ⟨CompleteTwoQuiver, inferInstance, inferInstance, {(false : CompleteTwoQuiver)},
      not_isHereditarySaturated_completeTwoQuiver_singleton_false⟩⟩
  intro huniv
  have ht : (true : DisjointTwoLoopsQuiver) ∈
      ({(false : DisjointTwoLoopsQuiver)} : Set DisjointTwoLoopsQuiver) :=
    huniv.symm ▸ Set.mem_univ _
  exact Bool.noConfusion (Set.mem_singleton_iff.mp ht)

end HereditarySaturatedWitnesses

end Quiver

/-! ### 2. Order-ideals of additive commutative monoids -/

namespace AddCommMonoid

section OrderIdeal

variable {M : Type*} [AddCommMonoid M]

/-- A subset `I : Set M` of an additive commutative monoid `M` is an *order-ideal* if `0 ∈ I`,
`I` is closed under addition, and `x + y ∈ I` implies `x ∈ I` for all `x, y : M`. -/
@[expose] def IsOrderIdeal (I : Set M) : Prop :=
  0 ∈ I ∧ (∀ ⦃x y : M⦄, x ∈ I → y ∈ I → x + y ∈ I) ∧ ∀ ⦃x y : M⦄, x + y ∈ I → x ∈ I

/-- Definitional unfolding of `AddCommMonoid.IsOrderIdeal`. -/
lemma isOrderIdeal_def (I : Set M) :
    IsOrderIdeal I =
      (0 ∈ I ∧ (∀ ⦃x y : M⦄, x ∈ I → y ∈ I → x + y ∈ I) ∧ ∀ ⦃x y : M⦄, x + y ∈ I → x ∈ I) :=
  (rfl)

/-- A subset `I` of `M` is an order-ideal iff it contains `0`, is closed under addition, and is
downward closed with respect to additive summands. -/
@[simp, grind =] theorem isOrderIdeal_iff {I : Set M} :
    IsOrderIdeal I ↔
      0 ∈ I ∧ (∀ ⦃x y : M⦄, x ∈ I → y ∈ I → x + y ∈ I) ∧ ∀ ⦃x y : M⦄, x + y ∈ I → x ∈ I :=
  Iff.rfl

/-- The full set `Set.univ` is an order-ideal of `M`. -/
theorem isOrderIdeal_univ : IsOrderIdeal (Set.univ : Set M) :=
  ⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- The intersection of two order-ideals of `M` is an order-ideal. -/
theorem IsOrderIdeal.inter {I₁ I₂ : Set M} (h₁ : IsOrderIdeal I₁) (h₂ : IsOrderIdeal I₂) :
    IsOrderIdeal (I₁ ∩ I₂) :=
  ⟨⟨h₁.1, h₂.1⟩,
   fun _ _ hx hy ↦ ⟨h₁.2.1 hx.1 hy.1, h₂.2.1 hx.2 hy.2⟩,
   fun _ _ hxy ↦ ⟨h₁.2.2 hxy.1, h₂.2.2 hxy.2⟩⟩

/-- Arbitrary `sInter` intersections of order-ideals of `M` are order-ideals. -/
theorem isOrderIdeal_sInter {𝒜 : Set (Set M)} (h𝒜 : ∀ I ∈ 𝒜, IsOrderIdeal I) :
    IsOrderIdeal (⋂₀ 𝒜) :=
  ⟨fun I hI ↦ (h𝒜 I hI).1,
   fun _ _ hx hy I hI ↦ (h𝒜 I hI).2.1 (hx I hI) (hy I hI),
   fun _ _ hxy I hI ↦ (h𝒜 I hI).2.2 (hxy I hI)⟩

/-- Arbitrary indexed intersections of order-ideals of `M` are order-ideals. -/
theorem isOrderIdeal_iInter {ι : Sort*} {I : ι → Set M} (hI : ∀ i, IsOrderIdeal (I i)) :
    IsOrderIdeal (⋂ i, I i) :=
  ⟨Set.mem_iInter.mpr fun i ↦ (hI i).1,
   fun _ _ hx hy ↦ Set.mem_iInter.mpr fun i ↦
     (hI i).2.1 (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i),
   fun _ _ hxy ↦ Set.mem_iInter.mpr fun i ↦ (hI i).2.2 (Set.mem_iInter.mp hxy i)⟩

/-- Preimages of order-ideals along additive monoid homomorphisms are order-ideals. -/
theorem IsOrderIdeal.preimage {N : Type*} [AddCommMonoid N] {I : Set N} (hI : IsOrderIdeal I)
    (φ : M →+ N) : IsOrderIdeal (φ ⁻¹' I) :=
  ⟨by simpa using hI.1,
   fun x y hx hy ↦ by change φ (x + y) ∈ I; rw [map_add]; exact hI.2.1 hx hy,
   fun x y hxy ↦ by
     have hadd : φ x + φ y ∈ I := by rwa [← map_add]
     exact hI.2.2 hadd⟩

variable (M) in
/-- The complete lattice $\mathcal{O}(M)$ of order-ideals of an additive commutative monoid `M`. -/
@[expose] def OrderIdeal : Type _ :=
  {I : Set M // IsOrderIdeal I}

variable (M) in
/-- Definitional unfolding of `AddCommMonoid.OrderIdeal`. -/
lemma orderIdeal_def :
    OrderIdeal M = {I : Set M // IsOrderIdeal I} := (rfl)

namespace OrderIdeal

/-- `SetLike` instance identifying each `OrderIdeal M` with its underlying `Set M`. -/
instance instSetLike : SetLike (OrderIdeal M) M :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Partial order on `OrderIdeal M` by set inclusion. -/
instance instPartialOrder : PartialOrder (OrderIdeal M) :=
  .ofSetLike (OrderIdeal M)

/-- Two order-ideals of `M` are equal if they have the same elements. -/
@[ext] theorem ext {I₁ I₂ : OrderIdeal M} (h : ∀ x : M, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Construct an `OrderIdeal M` from a subset `I : Set M` and its proof. -/
@[expose] def ofSet (I : Set M) (hI : IsOrderIdeal I) : OrderIdeal M :=
  ⟨I, hI⟩

/-- Definitional unfolding of `OrderIdeal.ofSet`. -/
lemma ofSet_def (I : Set M) (hI : IsOrderIdeal I) : ofSet I hI = ⟨I, hI⟩ := (rfl)

/-- The underlying set of `ofSet I hI` is `I`. -/
@[simp, norm_cast] theorem coe_ofSet (I : Set M) (hI : IsOrderIdeal I) :
    (ofSet I hI : Set M) = I := (rfl)

/-- Membership in `ofSet I hI` agrees with membership in `I`. -/
@[simp, grind =] theorem mem_ofSet {I : Set M} {hI : IsOrderIdeal I} {x : M} :
    x ∈ ofSet I hI ↔ x ∈ I := Iff.rfl

/-- The underlying set of an `OrderIdeal M` satisfies `IsOrderIdeal`. -/
theorem isOrderIdeal (I : OrderIdeal M) : IsOrderIdeal (I : Set M) := I.property

/-- Every order-ideal `I` contains `0`. -/
@[simp] theorem zero_mem (I : OrderIdeal M) : (0 : M) ∈ I := I.property.1

/-- An order-ideal `I` is closed under addition. -/
theorem add_mem (I : OrderIdeal M) {x y : M} (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I :=
  I.property.2.1 hx hy

/-- If `x + y ∈ I`, then the left summand `x` belongs to `I`. -/
theorem mem_of_add_left (I : OrderIdeal M) {x y : M} (hxy : x + y ∈ I) : x ∈ I :=
  I.property.2.2 hxy

/-- If `x + y ∈ I`, then the right summand `y` belongs to `I`. -/
theorem mem_of_add_right (I : OrderIdeal M) {x y : M} (hxy : x + y ∈ I) : y ∈ I :=
  I.property.2.2 (add_comm x y ▸ hxy)

/-- A sum `x + y` belongs to an order-ideal `I` iff both `x` and `y` belong to `I`. -/
@[simp, grind =] theorem add_mem_iff (I : OrderIdeal M) {x y : M} :
    x + y ∈ I ↔ x ∈ I ∧ y ∈ I :=
  ⟨fun h ↦ ⟨I.mem_of_add_left h, I.mem_of_add_right h⟩, fun ⟨hx, hy⟩ ↦ I.add_mem hx hy⟩

/-- An order-ideal `I` is closed under natural-number scalar multiplication. -/
theorem nsmul_mem (I : OrderIdeal M) (n : ℕ) {x : M} (hx : x ∈ I) : n • x ∈ I := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact I.add_mem ih hx

/-- If `n • x ∈ I` for a positive natural number `n`, then `x ∈ I`. -/
theorem mem_of_nsmul_pos (I : OrderIdeal M) {n : ℕ} (hn : 0 < n) {x : M} (hx : n • x ∈ I) :
    x ∈ I := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [succ_nsmul'] at hx
  exact I.mem_of_add_left hx

/-- For `0 < n`, `n • x ∈ I` if and only if `x ∈ I`. -/
@[simp] theorem nsmul_mem_iff_of_pos (I : OrderIdeal M) {n : ℕ} (hn : 0 < n) {x : M} :
    n • x ∈ I ↔ x ∈ I :=
  ⟨I.mem_of_nsmul_pos hn, I.nsmul_mem n⟩

/-- An order-ideal `I` is closed under finite `Finset` sums. -/
theorem sum_mem (I : OrderIdeal M) {ι : Type*} (s : Finset ι) (f : ι → M)
    (hf : ∀ i ∈ s, f i ∈ I) : ∑ i ∈ s, f i ∈ I := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact I.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If a `Finset` sum lies in an order-ideal `I`, then each summand lies in `I`. -/
theorem mem_of_sum_mem (I : OrderIdeal M) {ι : Type*} {s : Finset ι} {f : ι → M}
    (hsum : ∑ i ∈ s, f i ∈ I) {i₀ : ι} (hi₀ : i₀ ∈ s) : f i₀ ∈ I := by
  classical
  rw [← Finset.add_sum_erase s f hi₀] at hsum
  exact I.mem_of_add_left hsum

/-- An order-ideal `I` is closed under `finsum`. -/
theorem finsum_mem (I : OrderIdeal M) {ι : Type*} (f : ι → M) (hf : ∀ i, f i ∈ I) :
    ∑ᶠ i, f i ∈ I :=
  finsum_induction (· ∈ I) I.zero_mem (fun _ _ hx hy ↦ I.add_mem hx hy) hf

/-- If a `finsum` over a finite index type `ι` lies in `I`, then every summand lies in `I`. -/
theorem mem_of_finsum_mem (I : OrderIdeal M) {ι : Type*} [Finite ι] {f : ι → M}
    (hsum : ∑ᶠ i, f i ∈ I) (i₀ : ι) : f i₀ ∈ I := by
  cases nonempty_fintype ι
  rw [finsum_eq_sum_of_fintype] at hsum
  exact I.mem_of_sum_mem hsum (Finset.mem_univ i₀)

/-- Pullback of an order-ideal along an additive monoid homomorphism. -/
@[expose] def comap {N : Type*} [AddCommMonoid N] (φ : M →+ N) (I : OrderIdeal N) : OrderIdeal M :=
  ⟨φ ⁻¹' I, I.property.preimage φ⟩

/-- Definitional unfolding of `OrderIdeal.comap`. -/
lemma comap_def {N : Type*} [AddCommMonoid N] (φ : M →+ N) (I : OrderIdeal N) :
    I.comap φ = ⟨φ ⁻¹' I, I.property.preimage φ⟩ := (rfl)

/-- The underlying set of `I.comap φ` is the preimage `φ ⁻¹' I`. -/
@[simp, norm_cast] theorem coe_comap {N : Type*} [AddCommMonoid N] (φ : M →+ N)
    (I : OrderIdeal N) : ((I.comap φ : OrderIdeal M) : Set M) = φ ⁻¹' I := (rfl)

/-- Membership in `I.comap φ` holds iff `φ x ∈ I`. -/
@[simp, grind =] theorem mem_comap {N : Type*} [AddCommMonoid N] {φ : M →+ N}
    {I : OrderIdeal N} {x : M} : x ∈ I.comap φ ↔ φ x ∈ I := Iff.rfl

/-- Pulling back along `AddMonoidHom.id M` fixes every order-ideal. -/
@[simp] theorem comap_id (I : OrderIdeal M) : I.comap (AddMonoidHom.id M) = I :=
  ext fun _ ↦ Iff.rfl

/-- Pulling back an order-ideal along a composition of homomorphisms iterates `comap`. -/
theorem comap_comp {N P : Type*} [AddCommMonoid N] [AddCommMonoid P]
    (ψ : N →+ P) (φ : M →+ N) (I : OrderIdeal P) :
    I.comap (ψ.comp φ) = (I.comap ψ).comap φ :=
  ext fun _ ↦ Iff.rfl

/-- Top order-ideal `⊤ = Set.univ`. -/
instance instTop : Top (OrderIdeal M) :=
  ⟨⟨Set.univ, isOrderIdeal_univ⟩⟩

/-- Arbitrary infimum `sInf 𝒜` of order-ideals, given by set intersection. -/
instance instInfSet : InfSet (OrderIdeal M) :=
  ⟨fun 𝒜 ↦ ⟨⋂ I ∈ 𝒜, (I : Set M),
    isOrderIdeal_iInter fun I ↦ isOrderIdeal_iInter fun _ ↦ I.property⟩⟩

/-- Bottom order-ideal `⊥`, given by the intersection of all order-ideals of `M`. -/
instance instBot : Bot (OrderIdeal M) :=
  ⟨sInf Set.univ⟩

/-- `OrderIdeal M` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (OrderIdeal M) := ⟨⊤⟩

/-- Binary intersection `I₁ ⊓ I₂` of order-ideals. -/
instance instMin : Min (OrderIdeal M) :=
  ⟨fun I₁ I₂ ↦ ⟨(I₁ : Set M) ∩ I₂, I₁.property.inter I₂.property⟩⟩

/-- Binary supremum `I₁ ⊔ I₂` of order-ideals. -/
instance instMax : Max (OrderIdeal M) :=
  ⟨fun I₁ I₂ ↦ sInf {K : OrderIdeal M | I₁ ≤ K ∧ I₂ ≤ K}⟩

/-- Arbitrary supremum `sSup 𝒜` of order-ideals. -/
instance instSupSet : SupSet (OrderIdeal M) :=
  ⟨fun 𝒜 ↦ sInf {K : OrderIdeal M | ∀ I ∈ 𝒜, I ≤ K}⟩

/-- The underlying set of `⊤ : OrderIdeal M` is `Set.univ`. -/
@[simp, norm_cast] theorem coe_top : ((⊤ : OrderIdeal M) : Set M) = Set.univ := (rfl)

/-- Every element of `M` belongs to `⊤ : OrderIdeal M`. -/
@[simp] theorem mem_top (x : M) : x ∈ (⊤ : OrderIdeal M) := trivial

/-- The underlying set of `I₁ ⊓ I₂` is the set intersection `(I₁ : Set M) ∩ I₂`. -/
@[simp, norm_cast] theorem coe_inf (I₁ I₂ : OrderIdeal M) :
    ((I₁ ⊓ I₂ : OrderIdeal M) : Set M) = (I₁ : Set M) ∩ I₂ := (rfl)

/-- An element belongs to `I₁ ⊓ I₂` iff it belongs to both `I₁` and `I₂`. -/
@[simp, grind =] theorem mem_inf {I₁ I₂ : OrderIdeal M} {x : M} :
    x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl

/-- Arbitrary infima in `OrderIdeal M` coincide with set-theoretic intersections. -/
@[simp, norm_cast] theorem coe_sInf (𝒜 : Set (OrderIdeal M)) :
    ((sInf 𝒜 : OrderIdeal M) : Set M) = ⋂ I ∈ 𝒜, (I : Set M) := (rfl)

/-- An element belongs to `sInf 𝒜` iff it belongs to every `I ∈ 𝒜`. -/
@[simp, grind =] theorem mem_sInf {𝒜 : Set (OrderIdeal M)} {x : M} :
    x ∈ sInf 𝒜 ↔ ∀ I ∈ 𝒜, x ∈ I := Set.mem_iInter₂

/-- Complete lattice structure on `OrderIdeal M` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (OrderIdeal M) where
  __ := instPartialOrder
  top := ⊤
  le_top _ _ _ := trivial
  bot := ⊥
  bot_le I _ hx := Set.mem_iInter₂.mp hx I trivial
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sInf := InfSet.sInf
  isGLB_sInf _ := ⟨fun _ hI _ hx ↦ Set.mem_iInter₂.mp hx _ hI,
    fun _ hB _ hx ↦ Set.mem_iInter₂.mpr fun _ hI ↦ hB hI hx⟩
  sup := (· ⊔ ·)
  le_sup_left _ _ _ hx := Set.mem_iInter₂.mpr fun _ hK ↦ hK.1 hx
  le_sup_right _ _ _ hx := Set.mem_iInter₂.mpr fun _ hK ↦ hK.2 hx
  sup_le _ _ K h₁ h₂ _ hx := Set.mem_iInter₂.mp hx K ⟨h₁, h₂⟩
  sSup := SupSet.sSup
  isLUB_sSup _ := ⟨fun _ hI _ hx ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hK _ hI hx,
    fun K hK _ hx ↦ Set.mem_iInter₂.mp hx K hK⟩

end OrderIdeal

end OrderIdeal

section OrderIdealWitnesses

/-- Positive nontrivial witness on `ℕ × ℕ`: `{p : ℕ × ℕ | p.2 = 0}` is a proper order-ideal. -/
theorem isOrderIdeal_fstAxis_natProd :
    IsOrderIdeal {p : ℕ × ℕ | p.2 = 0} :=
  ⟨rfl,
   fun _ _ hx hy ↦ by simp only [Set.mem_ofPred_eq, Prod.snd_add] at hx hy ⊢; omega,
   fun _ _ hxy ↦ by simp only [Set.mem_ofPred_eq, Prod.snd_add] at hxy ⊢; omega⟩

/-- Negative nontrivial witness on `ℕ × ℕ`: the diagonal `{p : ℕ × ℕ | p.1 = p.2}` is an additive
submonoid that is not an order-ideal. -/
theorem not_isOrderIdeal_diag_natProd :
    ¬ IsOrderIdeal {p : ℕ × ℕ | p.1 = p.2} := by
  intro h
  have hmem : (1, 0) + (0, 1) ∈ ({p : ℕ × ℕ | p.1 = p.2} : Set (ℕ × ℕ)) := rfl
  have h10 : (1, 0) ∈ ({p : ℕ × ℕ | p.1 = p.2} : Set (ℕ × ℕ)) := h.2.2 hmem
  exact Nat.one_ne_zero h10

/-- Combined nontrivial positive and negative existence witness for `AddCommMonoid.IsOrderIdeal`. -/
theorem exists_nontrivial_isOrderIdeal_and_not :
    (∃ (M : Type) (_ : AddCommMonoid M) (_ : Nontrivial M) (I : Set M),
      I.Nonempty ∧ I ≠ Set.univ ∧ IsOrderIdeal I) ∧
    (∃ (M : Type) (_ : AddCommMonoid M) (_ : Nontrivial M) (I : Set M),
      ¬ IsOrderIdeal I) := by
  refine ⟨⟨ℕ × ℕ, inferInstance, inferInstance, {p : ℕ × ℕ | p.2 = 0}, ⟨(1, 0), rfl⟩, ?_,
      isOrderIdeal_fstAxis_natProd⟩,
    ⟨ℕ × ℕ, inferInstance, inferInstance, {p : ℕ × ℕ | p.1 = p.2},
      not_isOrderIdeal_diag_natProd⟩⟩
  intro huniv
  have h01 : ((0, 1) : ℕ × ℕ) ∈ ({p : ℕ × ℕ | p.2 = 0} : Set (ℕ × ℕ)) :=
    huniv.symm ▸ Set.mem_univ _
  exact Nat.one_ne_zero h01

end OrderIdealWitnesses

end AddCommMonoid
