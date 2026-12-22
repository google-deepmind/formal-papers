module

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.Combinatorics.Ramsey.RationalPartition
public import PaperLib.Combinatorics.Ramsey.Syndetic

import Mathlib.Topology.Algebra.Semigroup

/-!
# Stone–Čech Ultrafilter Semigroups, Piecewise Syndetic Sets, and Central Sets

This module develops multiplicative Stone–Čech ultrafilter multiplication `Ultrafilter.betaMul`
paired via `@[to_additive]` with `Ultrafilter.ultraAdd` without installing orphan global algebraic
instances on `Ultrafilter α`, clopen basic neighborhoods `Ultrafilter.basicSet`, left ideals,
minimal left ideals, idempotents, and minimal idempotents in `Ultrafilter S` together with the
Ellis–Numakura structure theorem, general semigroup piecewise syndetic sets
(`Set.IsSemigroupPiecewiseSyndetic`, `Set.IsAddSemigroupPiecewiseSyndetic`) and central sets
(`Set.IsSemigroupCentral`, `Set.IsAddSemigroupCentral`), their Stone–Čech characterizations and
partition regularity, bridges between `(ℕ, +)` and `(ℕ+, +)` size notions, infinitude and
finite-difference invariance in infinite cancellative semigroups, and `[Nontrivial]` separation
witnesses.

## Main declarations

- `Ultrafilter.betaMul`, `Ultrafilter.basicSet`, `Ultrafilter.IsMulLeftIdeal`,
  `Ultrafilter.IsMinimalMulLeftIdeal`, `Ultrafilter.IsUltraMulIdempotent`,
  `Ultrafilter.IsMinimalUltraMulIdempotent`, `Ultrafilter.exists_isMinimalMulLeftIdeal_subset`,
  `Ultrafilter.betaMul_eq_self_of_mem_isMinimalMulLeftIdeal`: Stone–Čech semigroup operation,
  clopen basic sets, left ideals, idempotents, and Ellis–Numakura structure theorems (with
  `@[to_additive]` counterparts).
- `Set.IsSemigroupPiecewiseSyndetic`, `Set.IsAddSemigroupPiecewiseSyndetic`,
  `Set.IsSemigroupCentral`, `Set.IsAddSemigroupCentral`,
  `Set.isThickSet_iff_exists_isMinimalMulLeftIdeal_subset`,
  `Set.isSyndeticSet_iff_forall_isMinimalMulLeftIdeal`,
  `Set.isSemigroupPiecewiseSyndetic_iff_exists_isMinimalMulLeftIdeal`,
  `Set.isSemigroupPiecewiseSyndetic_iff_exists_isSyndeticSet_inter_isThickSet`,
  `Set.exists_isSemigroupPiecewiseSyndetic_of_finite_cover`,
  `Set.exists_isSemigroupCentral_of_finite_cover`: semigroup largeness characterizations and
  partition regularity.
- `Set.IsSemigroupPiecewiseSyndetic.infinite`, `Set.isSemigroupPiecewiseSyndetic_diff_finite_iff`,
  `Set.isAddThickSet_iff_isThick_nat`, `Set.isAddSyndeticSet_iff_isSyndetic_nat`,
  `Set.isAddSemigroupPiecewiseSyndetic_iff_isPiecewiseSyndetic_nat`,
  `Set.isAddThickSet_pnat_iff_image_val`, `Set.isAddSyndeticSet_pnat_iff_image_val`,
  `Set.isAddSemigroupPiecewiseSyndetic_pnat_iff_image_val`,
  `Set.isAddSemigroupPiecewiseSyndetic_image_mul_left_iff`,
  `Set.isAddSemigroupPiecewiseSyndetic_pnat_image_mul_left_iff`: cancellative infinitude, bridges
  between `(ℕ, +)` and `(ℕ+, +)`, and positive-dilation invariance.

## References

* Matt Bowen, *Monochromatic products and sums in 2-colorings of N*, arXiv:2205.12921 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set

/-! ### 1. Stone–Čech Multiplication, Clopen Basic Sets, Left Ideals, and Ellis–Numakura Theory -/

namespace Ultrafilter

section UltraMul

/-- Multiplicative Stone–Čech semigroup operation on `Ultrafilter α`, defined without installing a
global orphan `Mul` instance: `s ∈ betaMul p q ↔ {x | {y | x * y ∈ s} ∈ q} ∈ p`. -/
@[to_additive existing ultraAdd]
def betaMul {α : Type*} [Mul α] (p q : Ultrafilter α) : Ultrafilter α :=
  p.bind fun x ↦ q.map (x * ·)

/-- Explicit monadic-bind definition of `Ultrafilter.betaMul`. -/
@[to_additive existing ultraAdd_def]
lemma betaMul_def {α : Type*} [Mul α] (p q : Ultrafilter α) :
    betaMul p q = p.bind fun x ↦ q.map (x * ·) := by rfl

/-- Membership characterization for `Ultrafilter.betaMul`. -/
@[to_additive existing mem_ultraAdd, simp, grind =]
lemma mem_betaMul {α : Type*} [Mul α] {p q : Ultrafilter α} {s : Set α} :
    s ∈ betaMul p q ↔ {x | {y | x * y ∈ s} ∈ q} ∈ p := Filter.mem_bind'


/-- Membership characterization for `Ultrafilter.betaMul` in terms of `Set.leftPreimageSet`. -/
@[to_additive mem_ultraAdd_leftAddPreimageSet
  /-- Membership characterization for `Ultrafilter.ultraAdd` in terms of
  `Set.leftAddPreimageSet`. -/]
lemma mem_betaMul_leftPreimageSet {α : Type*} [Semigroup α] {p q : Ultrafilter α} {s : Set α} :
    s ∈ betaMul p q ↔ {x | Set.leftPreimageSet x s ∈ q} ∈ p := by
  simp only [mem_betaMul, Set.leftPreimageSet_def]

/-- Left principal ultrafilter action for `Ultrafilter.betaMul`. -/
@[to_additive existing ultraAdd_pure_left, simp, grind =]
lemma betaMul_pure_left {α : Type*} [Mul α] (x : α) (q : Ultrafilter α) :
    betaMul (pure x) q = q.map (x * ·) := Ultrafilter.ext fun _ ↦ Iff.rfl

/-- Right principal ultrafilter action for `Ultrafilter.betaMul`. -/
@[to_additive (attr := grind =) ultraAdd_pure_right
  /-- Right principal ultrafilter action for `Ultrafilter.ultraAdd`. -/]
lemma betaMul_pure_right {α : Type*} [Mul α] (p : Ultrafilter α) (y : α) :
    betaMul p (pure y) = p.map (· * y) := by
  ext s
  simp only [mem_betaMul, mem_pure, Set.mem_ofPred_eq, Ultrafilter.mem_map]
  rfl

/-- On principal ultrafilters, `Ultrafilter.betaMul` agrees with multiplication in `α`. -/
@[to_additive existing ultraAdd_pure_pure]
lemma betaMul_pure_pure {α : Type*} [Mul α] (x y : α) :
    betaMul (pure x) (pure y) = pure (x * y) := by
  rw [betaMul_pure_left, Ultrafilter.map_pure]

/-- Associativity of `Ultrafilter.betaMul` for any multiplicative semigroup `α`. -/
@[to_additive existing ultraAdd_assoc]
lemma betaMul_assoc {α : Type*} [Semigroup α] (p q r : Ultrafilter α) :
    betaMul (betaMul p q) r = betaMul p (betaMul q r) :=
  Ultrafilter.ext fun _ ↦ by simp only [mem_betaMul, Set.mem_ofPred_eq, mul_assoc]

/-- Right-translation `p ↦ betaMul p q` is continuous on `Ultrafilter α`. -/
@[to_additive existing continuous_ultraAdd_left]
theorem continuous_betaMul_left {α : Type*} [Mul α] (q : Ultrafilter α) :
    Continuous (fun p : Ultrafilter α ↦ betaMul p q) :=
  continuous_generateFrom_iff.mpr fun _ ⟨s, hs⟩ ↦
    hs ▸ ultrafilter_isOpen_basic {x | {y | x * y ∈ s} ∈ q}

/-- Left-translation by a principal ultrafilter `q ↦ betaMul (pure x) q` is continuous. -/
@[to_additive existing continuous_ultraAdd_pure]
theorem continuous_betaMul_pure {α : Type*} [Mul α] (x : α) :
    Continuous (fun q : Ultrafilter α ↦ betaMul (pure x) q) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨s, rfl⟩; convert ultrafilter_isOpen_basic ((x * ·) ⁻¹' s) using 1; ext q; simp

/-- If `betaMul p q = r` and `A ∈ r` in a semigroup `S`, then
`{s : S | Set.leftPreimageSet s A ∈ q} ∈ p`. -/
@[to_additive mem_setOf_leftAddPreimageSet_mem_of_ultraAdd_eq
  /-- If `ultraAdd p q = r` and `A ∈ r` in an additive semigroup `S`, then
  `{s : S | Set.leftAddPreimageSet s A ∈ q} ∈ p`. -/]
theorem mem_setOf_leftPreimageSet_mem_of_betaMul_eq {S : Type*} [Semigroup S]
    {p q r : Ultrafilter S} {A : Set S} (heq : betaMul p q = r) (hA : A ∈ r) :
    {s : S | Set.leftPreimageSet s A ∈ q} ∈ p := by
  rwa [← mem_betaMul_leftPreimageSet, heq]

end UltraMul

section BasicSet

/-- The basic clopen set `{p : Ultrafilter α | A ∈ p}` of ultrafilters containing `A ⊆ α`. -/
def basicSet {α : Type*} (A : Set α) : Set (Ultrafilter α) := {p : Ultrafilter α | A ∈ p}

/-- Definitional unfolding of `Ultrafilter.basicSet`. -/
lemma basicSet_def {α : Type*} (A : Set α) : basicSet A = {p : Ultrafilter α | A ∈ p} := by rfl

/-- Membership characterization for `Ultrafilter.basicSet`. -/
@[simp, grind =]
lemma mem_basicSet_iff {α : Type*} {A : Set α} {p : Ultrafilter α} :
    p ∈ basicSet A ↔ A ∈ p := Iff.rfl

/-- Every basic set `Ultrafilter.basicSet A` is open in the Stone–Čech topology. -/
theorem isOpen_basicSet {α : Type*} (A : Set α) : IsOpen (basicSet A) :=
  ultrafilter_isOpen_basic A

/-- Every basic set `Ultrafilter.basicSet A` is closed in the Stone–Čech topology. -/
theorem isClosed_basicSet {α : Type*} (A : Set α) : IsClosed (basicSet A) :=
  ultrafilter_isClosed_basic A

/-- Every basic set `Ultrafilter.basicSet A` is clopen in the Stone–Čech topology. -/
theorem isClopen_basicSet {α : Type*} (A : Set α) : IsClopen (basicSet A) :=
  ⟨isClosed_basicSet A, isOpen_basicSet A⟩

/-- `Ultrafilter.basicSet Set.univ` is `Set.univ`. -/
@[simp, grind =]
lemma basicSet_univ {α : Type*} : basicSet (Set.univ : Set α) = Set.univ := by
  ext p; exact iff_of_true Filter.univ_mem trivial

/-- `Ultrafilter.basicSet ∅` is `∅`. -/
@[simp, grind =]
lemma basicSet_empty {α : Type*} : basicSet (∅ : Set α) = ∅ := by ext p; simp

/-- `Ultrafilter.basicSet` preserves binary intersections. -/
@[simp, grind =]
lemma basicSet_inter {α : Type*} (A B : Set α) :
    basicSet (A ∩ B) = basicSet A ∩ basicSet B := by ext p; exact Filter.inter_mem_iff

/-- `Ultrafilter.basicSet` preserves binary unions. -/
@[simp, grind =]
lemma basicSet_union {α : Type*} (A B : Set α) :
    basicSet (A ∪ B) = basicSet A ∪ basicSet B := by ext p; exact Ultrafilter.union_mem_iff

/-- `Ultrafilter.basicSet` commutes with set complementation. -/
@[simp, grind =]
lemma basicSet_compl {α : Type*} (A : Set α) : basicSet Aᶜ = (basicSet A)ᶜ := by
  ext p; exact Ultrafilter.compl_mem_iff_notMem

/-- `Ultrafilter.basicSet` commutes with finite indexed unions. -/
lemma basicSet_biUnion {α ι : Type*} (s : Finset ι) (f : ι → Set α) :
    basicSet (⋃ i ∈ s, f i) = ⋃ i ∈ s, basicSet (f i) := by
  ext p
  simp only [mem_basicSet_iff, Set.mem_iUnion, exists_prop]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    simp only [Finset.mem_cons]
    constructor
    · intro h
      have hp : f a ∪ ⋃ i ∈ t, f i ∈ p := by
        convert h using 1; ext x; simp
      rcases Ultrafilter.union_mem_iff.mp hp with ha | ht
      · exact ⟨a, Or.inl rfl, ha⟩
      · obtain ⟨i, hit, hi⟩ := ih.mp (by simpa using ht)
        exact ⟨i, Or.inr hit, hi⟩
    · rintro ⟨i, rfl | hit, hi⟩
      · exact Filter.mem_of_superset hi fun x hx ↦ Set.mem_iUnion₂.mpr ⟨i, Or.inl rfl, hx⟩
      · exact Filter.mem_of_superset hi fun x hx ↦ Set.mem_iUnion₂.mpr ⟨i, Or.inr hit, hx⟩

/-- `Ultrafilter.basicSet A` is nonempty if and only if `A` is nonempty. -/
@[simp, grind =]
lemma nonempty_basicSet_iff {α : Type*} {A : Set α} : (basicSet A).Nonempty ↔ A.Nonempty :=
  ⟨fun ⟨_, hp⟩ ↦ Filter.nonempty_of_mem hp, fun ⟨x, hx⟩ ↦ ⟨pure x, hx⟩⟩

end BasicSet

section IdealsAndIdempotents

/-- A subset `L ⊆ Ultrafilter S` is a multiplicative left ideal if `L` is nonempty and closed under
left multiplication `betaMul q p` for all `q : Ultrafilter S` and `p ∈ L`. -/
@[to_additive
  /-- A subset `L ⊆ Ultrafilter S` is an additive left ideal if `L` is nonempty and closed under
  left addition `ultraAdd q p` for all `q : Ultrafilter S` and `p ∈ L`. -/]
def IsMulLeftIdeal {S : Type*} [Mul S] (L : Set (Ultrafilter S)) : Prop :=
  L.Nonempty ∧ ∀ q : Ultrafilter S, ∀ p ∈ L, betaMul q p ∈ L

/-- Definitional unfolding of `Ultrafilter.IsMulLeftIdeal`. -/
@[to_additive /-- Definitional unfolding of `Ultrafilter.IsAddLeftIdeal`. -/]
lemma isMulLeftIdeal_def {S : Type*} [Mul S] (L : Set (Ultrafilter S)) :
    IsMulLeftIdeal L = (L.Nonempty ∧ ∀ q : Ultrafilter S, ∀ p ∈ L, betaMul q p ∈ L) := by rfl

/-- Characterization of `Ultrafilter.IsMulLeftIdeal`. -/
@[to_additive (attr := simp, grind =) /-- Characterization of `Ultrafilter.IsAddLeftIdeal`. -/]
lemma isMulLeftIdeal_iff {S : Type*} [Mul S] {L : Set (Ultrafilter S)} :
    IsMulLeftIdeal L ↔ L.Nonempty ∧ ∀ q : Ultrafilter S, ∀ p ∈ L, betaMul q p ∈ L := Iff.rfl

/-- Every multiplicative left ideal of `Ultrafilter S` is nonempty. -/
@[to_additive /-- Every additive left ideal of `Ultrafilter S` is nonempty. -/]
theorem IsMulLeftIdeal.nonempty {S : Type*} [Mul S] {L : Set (Ultrafilter S)}
    (hL : IsMulLeftIdeal L) : L.Nonempty := hL.1

/-- Left multiplication by any `q : Ultrafilter S` preserves a multiplicative left ideal `L`. -/
@[to_additive IsAddLeftIdeal.ultraAdd_mem
  /-- Left addition by any `q : Ultrafilter S` preserves an additive left ideal `L`. -/]
theorem IsMulLeftIdeal.betaMul_mem {S : Type*} [Mul S] {L : Set (Ultrafilter S)}
    (hL : IsMulLeftIdeal L) (q : Ultrafilter S) {p : Ultrafilter S} (hp : p ∈ L) :
    betaMul q p ∈ L := hL.2 q p hp

/-- For nonempty `S`, `Set.univ` is a multiplicative left ideal of `Ultrafilter S`. -/
@[to_additive /-- For nonempty `S`, `Set.univ` is an additive left ideal of `Ultrafilter S`. -/]
theorem isMulLeftIdeal_univ {S : Type*} [Mul S] [Nonempty S] :
    IsMulLeftIdeal (Set.univ : Set (Ultrafilter S)) :=
  let ⟨s₀⟩ := ‹Nonempty S›
  ⟨⟨pure s₀, Set.mem_univ _⟩, fun _ _ _ ↦ Set.mem_univ _⟩

/-- In a semigroup `S`, every principal left orbit `Set.range (betaMul · p)` is a multiplicative
left ideal of `Ultrafilter S`. -/
@[to_additive isAddLeftIdeal_range_ultraAdd
  /-- In an additive semigroup `S`, every principal left orbit `Set.range (ultraAdd · p)` is an
  additive left ideal of `Ultrafilter S`. -/]
theorem isMulLeftIdeal_range_betaMul {S : Type*} [Semigroup S] (p : Ultrafilter S) :
    IsMulLeftIdeal (Set.range (fun q ↦ betaMul q p)) :=
  ⟨⟨betaMul p p, p, rfl⟩, fun q _ ⟨r, hr⟩ ↦ ⟨betaMul q r, (betaMul_assoc q r p).trans
    (congrArg (betaMul q) hr)⟩⟩

/-- A subset `L ⊆ Ultrafilter S` is a minimal multiplicative left ideal if `L` is a multiplicative
left ideal and contains no proper multiplicative left ideal. -/
@[to_additive
  /-- A subset `L ⊆ Ultrafilter S` is a minimal additive left ideal if `L` is an additive left
  ideal and contains no proper additive left ideal. -/]
def IsMinimalMulLeftIdeal {S : Type*} [Mul S] (L : Set (Ultrafilter S)) : Prop :=
  IsMulLeftIdeal L ∧ ∀ ⦃J : Set (Ultrafilter S)⦄, J ⊆ L → IsMulLeftIdeal J → J = L

/-- Definitional unfolding of `Ultrafilter.IsMinimalMulLeftIdeal`. -/
@[to_additive /-- Definitional unfolding of `Ultrafilter.IsMinimalAddLeftIdeal`. -/]
lemma isMinimalMulLeftIdeal_def {S : Type*} [Mul S] (L : Set (Ultrafilter S)) :
    IsMinimalMulLeftIdeal L =
      (IsMulLeftIdeal L ∧ ∀ ⦃J : Set (Ultrafilter S)⦄, J ⊆ L → IsMulLeftIdeal J → J = L) := by rfl

/-- Characterization of `Ultrafilter.IsMinimalMulLeftIdeal`. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `Ultrafilter.IsMinimalAddLeftIdeal`. -/]
lemma isMinimalMulLeftIdeal_iff {S : Type*} [Mul S] {L : Set (Ultrafilter S)} :
    IsMinimalMulLeftIdeal L ↔
      IsMulLeftIdeal L ∧ ∀ ⦃J : Set (Ultrafilter S)⦄, J ⊆ L → IsMulLeftIdeal J → J = L := Iff.rfl

/-- Every minimal multiplicative left ideal is a multiplicative left ideal. -/
@[to_additive /-- Every minimal additive left ideal is an additive left ideal. -/]
theorem IsMinimalMulLeftIdeal.isMulLeftIdeal {S : Type*} [Mul S] {L : Set (Ultrafilter S)}
    (hL : IsMinimalMulLeftIdeal L) : IsMulLeftIdeal L := hL.1

/-- Every minimal multiplicative left ideal is nonempty. -/
@[to_additive /-- Every minimal additive left ideal is nonempty. -/]
theorem IsMinimalMulLeftIdeal.nonempty {S : Type*} [Mul S] {L : Set (Ultrafilter S)}
    (hL : IsMinimalMulLeftIdeal L) : L.Nonempty := hL.1.nonempty

/-- Left multiplication preserves membership in a minimal multiplicative left ideal. -/
@[to_additive IsMinimalAddLeftIdeal.ultraAdd_mem
  /-- Left addition preserves membership in a minimal additive left ideal. -/]
theorem IsMinimalMulLeftIdeal.betaMul_mem {S : Type*} [Mul S] {L : Set (Ultrafilter S)}
    (hL : IsMinimalMulLeftIdeal L) (q : Ultrafilter S) {p : Ultrafilter S} (hp : p ∈ L) :
    betaMul q p ∈ L := hL.1.betaMul_mem q hp

/-- Any multiplicative left ideal contained in a minimal multiplicative left ideal equals it. -/
@[to_additive
  /-- Any additive left ideal contained in a minimal additive left ideal equals it. -/]
theorem IsMinimalMulLeftIdeal.eq_of_subset {S : Type*} [Mul S] {L J : Set (Ultrafilter S)}
    (hL : IsMinimalMulLeftIdeal L) (hJL : J ⊆ L) (hJ : IsMulLeftIdeal J) : J = L :=
  hL.2 hJL hJ

/-- Two minimal multiplicative left ideals of `Ultrafilter S` are either equal or disjoint. -/
@[to_additive
  /-- Two minimal additive left ideals of `Ultrafilter S` are either equal or disjoint. -/]
theorem IsMinimalMulLeftIdeal.eq_or_disjoint {S : Type*} [Mul S] {L₁ L₂ : Set (Ultrafilter S)}
    (hL₁ : IsMinimalMulLeftIdeal L₁) (hL₂ : IsMinimalMulLeftIdeal L₂) :
    L₁ = L₂ ∨ Disjoint L₁ L₂ := by
  by_cases hdis : Disjoint L₁ L₂
  · exact Or.inr hdis
  · obtain ⟨x, hx₁, hx₂⟩ := Set.not_disjoint_iff.mp hdis
    have hI : IsMulLeftIdeal (L₁ ∩ L₂) :=
      ⟨⟨x, hx₁, hx₂⟩, fun q p hp ↦ ⟨hL₁.betaMul_mem q hp.1, hL₂.betaMul_mem q hp.2⟩⟩
    exact Or.inl ((hL₁.eq_of_subset Set.inter_subset_left hI).symm.trans
      (hL₂.eq_of_subset Set.inter_subset_right hI))

/-- An ultrafilter `e : Ultrafilter S` is multiplicatively idempotent if `betaMul e e = e`. -/
@[to_additive
  /-- An ultrafilter `e : Ultrafilter S` is additively idempotent if `ultraAdd e e = e`. -/]
def IsUltraMulIdempotent {S : Type*} [Mul S] (e : Ultrafilter S) : Prop :=
  betaMul e e = e

/-- Definitional unfolding of `Ultrafilter.IsUltraMulIdempotent`. -/
@[to_additive /-- Definitional unfolding of `Ultrafilter.IsUltraAddIdempotent`. -/]
lemma isUltraMulIdempotent_def {S : Type*} [Mul S] (e : Ultrafilter S) :
    IsUltraMulIdempotent e = (betaMul e e = e) := by rfl

/-- Characterization of `Ultrafilter.IsUltraMulIdempotent`. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `Ultrafilter.IsUltraAddIdempotent`. -/]
lemma isUltraMulIdempotent_iff {S : Type*} [Mul S] {e : Ultrafilter S} :
    IsUltraMulIdempotent e ↔ betaMul e e = e := Iff.rfl

/-- Equation projection for `Ultrafilter.IsUltraMulIdempotent`. -/
@[to_additive /-- Equation projection for `Ultrafilter.IsUltraAddIdempotent`. -/]
lemma IsUltraMulIdempotent.eq {S : Type*} [Mul S] {e : Ultrafilter S}
    (he : IsUltraMulIdempotent e) : betaMul e e = e := he

/-- If `e` is a multiplicatively idempotent ultrafilter on a semigroup `S` and `A ∈ e`, then
`{s : S | Set.leftPreimageSet s A ∈ e} ∈ e`. -/
@[to_additive mem_setOf_leftAddPreimageSet_mem
  /-- If `e` is an additively idempotent ultrafilter on an additive semigroup `S` and `A ∈ e`, then
  `{s : S | Set.leftAddPreimageSet s A ∈ e} ∈ e`. -/]
theorem IsUltraMulIdempotent.mem_setOf_leftPreimageSet_mem {S : Type*} [Semigroup S]
    {e : Ultrafilter S} (he : IsUltraMulIdempotent e) {A : Set S} (hA : A ∈ e) :
    {s : S | Set.leftPreimageSet s A ∈ e} ∈ e :=
  mem_setOf_leftPreimageSet_mem_of_betaMul_eq he hA

/-- An ultrafilter `e : Ultrafilter S` is a minimal multiplicative idempotent if `e` is an
idempotent belonging to some minimal multiplicative left ideal of `Ultrafilter S`. -/
@[to_additive
  /-- An ultrafilter `e : Ultrafilter S` is a minimal additive idempotent if `e` is an idempotent
  belonging to some minimal additive left ideal of `Ultrafilter S`. -/]
def IsMinimalUltraMulIdempotent {S : Type*} [Mul S] (e : Ultrafilter S) : Prop :=
  ∃ L : Set (Ultrafilter S), IsMinimalMulLeftIdeal L ∧ e ∈ L ∧ IsUltraMulIdempotent e

/-- Definitional unfolding of `Ultrafilter.IsMinimalUltraMulIdempotent`. -/
@[to_additive /-- Definitional unfolding of `Ultrafilter.IsMinimalUltraAddIdempotent`. -/]
lemma isMinimalUltraMulIdempotent_def {S : Type*} [Mul S] (e : Ultrafilter S) :
    IsMinimalUltraMulIdempotent e =
      (∃ L : Set (Ultrafilter S),
        IsMinimalMulLeftIdeal L ∧ e ∈ L ∧ IsUltraMulIdempotent e) := by rfl

/-- Characterization of `Ultrafilter.IsMinimalUltraMulIdempotent`. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `Ultrafilter.IsMinimalUltraAddIdempotent`. -/]
lemma isMinimalUltraMulIdempotent_iff {S : Type*} [Mul S] {e : Ultrafilter S} :
    IsMinimalUltraMulIdempotent e ↔
      ∃ L : Set (Ultrafilter S), IsMinimalMulLeftIdeal L ∧ e ∈ L ∧ IsUltraMulIdempotent e :=
  Iff.rfl

/-- Every minimal multiplicative idempotent ultrafilter is multiplicatively idempotent. -/
@[to_additive
  /-- Every minimal additive idempotent ultrafilter is additively idempotent. -/]
theorem IsMinimalUltraMulIdempotent.isUltraMulIdempotent {S : Type*} [Mul S] {e : Ultrafilter S}
    (he : IsMinimalUltraMulIdempotent e) : IsUltraMulIdempotent e :=
  let ⟨_, _, _, h⟩ := he; h

/-- Any multiplicative idempotent belonging to a minimal multiplicative left ideal is a minimal
multiplicative idempotent. -/
@[to_additive
  /-- Any additive idempotent belonging to a minimal additive left ideal is a minimal additive
  idempotent. -/]
theorem IsMinimalMulLeftIdeal.isMinimalUltraMulIdempotent {S : Type*} [Mul S]
    {L : Set (Ultrafilter S)} (hL : IsMinimalMulLeftIdeal L) {e : Ultrafilter S} (heL : e ∈ L)
    (he : IsUltraMulIdempotent e) : IsMinimalUltraMulIdempotent e :=
  ⟨L, hL, heL, he⟩

end IdealsAndIdempotents

section EllisNumakura

variable {S : Type*} [Semigroup S]

/-- For every `p` in a minimal multiplicative left ideal `L` of `Ultrafilter S`, the principal left
ideal `Set.range (betaMul · p)` equals `L`. -/
@[to_additive range_ultraAdd_eq_of_mem_isMinimalAddLeftIdeal]
theorem range_betaMul_eq_of_mem_isMinimalMulLeftIdeal {L : Set (Ultrafilter S)}
    (hL : IsMinimalMulLeftIdeal L) {p : Ultrafilter S} (hp : p ∈ L) :
    Set.range (fun q ↦ betaMul q p) = L := by
  have hJ : IsMulLeftIdeal (Set.range (fun q ↦ betaMul q p)) :=
    isMulLeftIdeal_range_betaMul p
  have hJsub : Set.range (fun q ↦ betaMul q p) ⊆ L := by
    rintro _ ⟨q, rfl⟩; exact hL.betaMul_mem q hp
  exact hL.eq_of_subset hJsub hJ

/-- Every minimal multiplicative left ideal of `Ultrafilter S` is closed in the Stone–Čech
topology. -/
@[to_additive]
theorem IsMinimalMulLeftIdeal.isClosed {L : Set (Ultrafilter S)} (hL : IsMinimalMulLeftIdeal L) :
    IsClosed L := by
  obtain ⟨p, hp⟩ := hL.nonempty
  rw [← range_betaMul_eq_of_mem_isMinimalMulLeftIdeal hL hp]
  exact (isCompact_range (continuous_betaMul_left p)).isClosed

/-- Every minimal multiplicative left ideal of `Ultrafilter S` is compact. -/
@[to_additive]
theorem IsMinimalMulLeftIdeal.isCompact {L : Set (Ultrafilter S)} (hL : IsMinimalMulLeftIdeal L) :
    IsCompact L :=
  hL.isClosed.isCompact

/-- Every minimal multiplicative left ideal of `Ultrafilter S` contains a multiplicative
idempotent. -/
@[to_additive]
theorem IsMinimalMulLeftIdeal.exists_isUltraMulIdempotent_mem {L : Set (Ultrafilter S)}
    (hL : IsMinimalMulLeftIdeal L) : ∃ e ∈ L, IsUltraMulIdempotent e := by
  let M := {p : Ultrafilter S // p ∈ L}
  let : Semigroup M :=
    { mul := fun p q ↦ ⟨betaMul p.val q.val, hL.betaMul_mem p.val q.property⟩
      mul_assoc := fun p q r ↦ Subtype.ext (betaMul_assoc p.val q.val r.val) }
  have : CompactSpace M := isCompact_iff_compactSpace.mp hL.isCompact
  have : Nonempty M := nonempty_subtype.mpr hL.nonempty
  obtain ⟨⟨e, heL⟩, he_idem⟩ := exists_idempotent_of_compact_t2_of_continuous_mul_left (M := M)
    fun q ↦ ((continuous_betaMul_left q.val).comp continuous_subtypeVal).subtype_mk _
  exact ⟨e, heL, Subtype.ext_iff.mp he_idem⟩

/-- **Ellis–Numakura theorem for `Ultrafilter S`**: every multiplicative left ideal
`I ⊆ Ultrafilter S` contains a minimal multiplicative left ideal `L ⊆ I`, and `L` contains a
multiplicative idempotent `e ∈ L`. -/
@[to_additive]
theorem exists_isMinimalMulLeftIdeal_subset {I : Set (Ultrafilter S)} (hI : IsMulLeftIdeal I) :
    ∃ L ⊆ I, IsMinimalMulLeftIdeal L ∧ ∃ e ∈ L, IsUltraMulIdempotent e := by
  obtain ⟨p₀, hp₀⟩ := hI.nonempty
  let P : Set (Ultrafilter S) := Set.range (fun q ↦ betaMul q p₀)
  have hP_sub : P ⊆ I := by rintro _ ⟨q, rfl⟩; exact hI.betaMul_mem q hp₀
  have hP_closed : IsClosed P := (isCompact_range (continuous_betaMul_left p₀)).isClosed
  let F : Set (Set (Ultrafilter S)) := {J | J ⊆ P ∧ IsMulLeftIdeal J ∧ IsClosed J}
  have hzorn : ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ F, ∀ s ∈ c, lb ⊆ s := by
    intro c hcF hchain hcne
    have : Nonempty c := hcne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun s : c ↦ (s : Set (Ultrafilter S))) := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact ⟨⟨s₁, hs₁⟩, Subset.rfl, h12⟩
      · exact ⟨⟨s₂, hs₂⟩, h21, Subset.rfl⟩
    have hne : (⋂ s : c, (s : Set (Ultrafilter S))).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c ↦ (s : Set (Ultrafilter S))) hdir (fun s ↦ (hcF s.property).2.1.nonempty)
        (fun s ↦ (hcF s.property).2.2.isCompact) (fun s ↦ (hcF s.property).2.2)
    rcases hcne with ⟨s₀, hs₀⟩
    refine ⟨⋂ s ∈ c, s, ⟨(Set.biInter_subset_of_mem hs₀).trans (hcF hs₀).1,
      ⟨by rwa [Set.biInter_eq_iInter], fun q p hp ↦ ?_⟩,
      isClosed_biInter fun s hs ↦ (hcF hs).2.2⟩, fun s hs ↦ Set.biInter_subset_of_mem hs⟩
    rw [Set.mem_iInter₂] at hp ⊢
    exact fun s hs ↦ (hcF hs).2.1.betaMul_mem q (hp s hs)
  obtain ⟨L, hLP, hLmin_cl⟩ :=
    zorn_superset_nonempty F hzorn P ⟨Subset.rfl, isMulLeftIdeal_range_betaMul p₀, hP_closed⟩
  have hLmin : IsMinimalMulLeftIdeal L := by
    refine ⟨hLmin_cl.prop.2.1, fun J hJL hJ ↦ ?_⟩
    obtain ⟨x, hxJ⟩ := hJ.nonempty
    let Px : Set (Ultrafilter S) := Set.range (fun q ↦ betaMul q x)
    have hPx_sub : Px ⊆ J := by rintro _ ⟨q, rfl⟩; exact hJ.betaMul_mem q hxJ
    have hPx_F : Px ∈ F := ⟨(hPx_sub.trans hJL).trans hLP, isMulLeftIdeal_range_betaMul x,
      (isCompact_range (continuous_betaMul_left x)).isClosed⟩
    have hPx_sub_L : L ⊆ Px := hLmin_cl.le_of_le hPx_F (hPx_sub.trans hJL)
    exact Subset.antisymm hJL (hPx_sub_L.trans hPx_sub)
  exact ⟨L, hLP.trans hP_sub, hLmin, hLmin.exists_isUltraMulIdempotent_mem⟩

/-- For any nonempty semigroup `S`, `Ultrafilter S` admits a minimal multiplicative left ideal. -/
@[to_additive]
theorem exists_isMinimalMulLeftIdeal [Nonempty S] :
    ∃ L : Set (Ultrafilter S), IsMinimalMulLeftIdeal L := by
  obtain ⟨L, _, hL, _⟩ := exists_isMinimalMulLeftIdeal_subset (isMulLeftIdeal_univ (S := S))
  exact ⟨L, hL⟩

/-- For any nonempty semigroup `S`, `Ultrafilter S` admits a minimal multiplicative idempotent. -/
@[to_additive]
theorem exists_isMinimalUltraMulIdempotent [Nonempty S] :
    ∃ e : Ultrafilter S, IsMinimalUltraMulIdempotent e := by
  obtain ⟨L, _, hL, e, heL, he⟩ :=
    exists_isMinimalMulLeftIdeal_subset (isMulLeftIdeal_univ (S := S))
  exact ⟨e, L, hL, heL, he⟩

/-- Right-unit absorption in a minimal multiplicative left ideal: if `L` is a minimal multiplicative
left ideal of `Ultrafilter S`, `p ∈ L`, and `e ∈ L` is multiplicatively idempotent, then
`betaMul p e = p`. -/
@[to_additive ultraAdd_eq_self_of_mem_isMinimalAddLeftIdeal]
theorem betaMul_eq_self_of_mem_isMinimalMulLeftIdeal {L : Set (Ultrafilter S)}
    (hL : IsMinimalMulLeftIdeal L) {p e : Ultrafilter S} (hp : p ∈ L) (he : e ∈ L)
    (he_idem : IsUltraMulIdempotent e) : betaMul p e = p := by
  have hmem : p ∈ Set.range (fun q ↦ betaMul q e) := by
    rwa [range_betaMul_eq_of_mem_isMinimalMulLeftIdeal hL he]
  obtain ⟨q, rfl⟩ := hmem
  rw [betaMul_assoc, he_idem.eq]

/-- In a semigroup `S`, `e : Ultrafilter S` is a minimal multiplicative idempotent if and only if
`e` is multiplicatively idempotent and minimal in the idempotent order
`betaMul f e = f ∧ betaMul e f = f`. -/
@[to_additive]
theorem isMinimalUltraMulIdempotent_iff_forall {e : Ultrafilter S} :
    IsMinimalUltraMulIdempotent e ↔
      IsUltraMulIdempotent e ∧
        ∀ f : Ultrafilter S, IsUltraMulIdempotent f →
          betaMul f e = f ∧ betaMul e f = f → f = e := by
  constructor
  · rintro ⟨L, hL, heL, he⟩
    refine ⟨he, fun f hf ⟨hfe, hef⟩ ↦ ?_⟩
    have hfL : f ∈ L := hfe ▸ hL.betaMul_mem f heL
    have hef_eq : betaMul e f = e :=
      betaMul_eq_self_of_mem_isMinimalMulLeftIdeal hL heL hfL hf
    exact hef.symm.trans hef_eq
  · rintro ⟨he, hmin⟩
    obtain ⟨L, hLsub, hL, g, hgL, hg⟩ :=
      exists_isMinimalMulLeftIdeal_subset (isMulLeftIdeal_range_betaMul e)
    have hge : betaMul g e = g := by
      obtain ⟨q, hq⟩ := hLsub hgL
      rw [← hq, betaMul_assoc, he.eq]
    have heg_idem : IsUltraMulIdempotent (betaMul e g) := by
      calc betaMul (betaMul e g) (betaMul e g)
          = betaMul e (betaMul (betaMul g e) g) := by simp only [betaMul_assoc]
        _ = betaMul e (betaMul g g) := by rw [hge]
        _ = betaMul e g := by rw [hg.eq]
    have heg_le : betaMul (betaMul e g) e = betaMul e g ∧
        betaMul e (betaMul e g) = betaMul e g :=
      ⟨by rw [betaMul_assoc, hge], by rw [← betaMul_assoc, he.eq]⟩
    have he_eq : betaMul e g = e := hmin (betaMul e g) heg_idem heg_le
    have heL : e ∈ L := he_eq ▸ hL.betaMul_mem e hgL
    exact ⟨L, hL, heL, he⟩

/-- In a semigroup `S`, `e : Ultrafilter S` is a minimal multiplicative idempotent if and only if
`e` is multiplicatively idempotent and `Set.range (betaMul · e)` is a minimal multiplicative left
ideal. -/
@[to_additive]
theorem isMinimalUltraMulIdempotent_iff_isMinimalMulLeftIdeal_range {e : Ultrafilter S} :
    IsMinimalUltraMulIdempotent e ↔
      IsUltraMulIdempotent e ∧ IsMinimalMulLeftIdeal (Set.range (fun q ↦ betaMul q e)) := by
  constructor
  · rintro ⟨L, hL, heL, he⟩
    exact ⟨he, (range_betaMul_eq_of_mem_isMinimalMulLeftIdeal hL heL).symm ▸ hL⟩
  · rintro ⟨he, hL⟩
    exact ⟨Set.range (fun q ↦ betaMul q e), hL, ⟨e, he⟩, he⟩

end EllisNumakura

end Ultrafilter

/-! ### 2. Piecewise Syndetic Sets, Central Sets, and Stone–Čech Characterizations -/

namespace Set

section SemigroupSizeDefinitions

variable {S : Type*} [Semigroup S]

/-- A subset `A ⊆ S` of a semigroup `S` is piecewise syndetic if there exists a finite subset
`F ⊆ S` such that the finite union `⋃ t ∈ F, Set.leftPreimageSet t A` is thick. -/
@[to_additive
  /-- A subset `A ⊆ S` of an additive semigroup `S` is additively piecewise syndetic if there exists
  a finite subset `F ⊆ S` such that the finite union `⋃ t ∈ F, Set.leftAddPreimageSet t A` is
  additively thick. -/]
def IsSemigroupPiecewiseSyndetic (A : Set S) : Prop :=
  ∃ F : Finset S, IsThickSet (⋃ t ∈ F, leftPreimageSet t A)

/-- Definitional unfolding of `Set.IsSemigroupPiecewiseSyndetic`. -/
@[to_additive
  /-- Definitional unfolding of `Set.IsAddSemigroupPiecewiseSyndetic`. -/]
lemma isSemigroupPiecewiseSyndetic_def (A : Set S) :
    IsSemigroupPiecewiseSyndetic A =
      (∃ F : Finset S, IsThickSet (⋃ t ∈ F, leftPreimageSet t A)) := by rfl

/-- Characterization of `Set.IsSemigroupPiecewiseSyndetic`. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `Set.IsAddSemigroupPiecewiseSyndetic`. -/]
lemma isSemigroupPiecewiseSyndetic_iff {A : Set S} :
    IsSemigroupPiecewiseSyndetic A ↔ ∃ F : Finset S, IsThickSet (⋃ t ∈ F, leftPreimageSet t A) :=
  Iff.rfl

/-- Upward closure of `Set.IsSemigroupPiecewiseSyndetic`. -/
@[to_additive /-- Upward closure of `Set.IsAddSemigroupPiecewiseSyndetic`. -/]
theorem IsSemigroupPiecewiseSyndetic.mono {A B : Set S}
    (hA : IsSemigroupPiecewiseSyndetic A) (hAB : A ⊆ B) :
    IsSemigroupPiecewiseSyndetic B :=
  let ⟨F, hF⟩ := hA
  ⟨F, hF.mono (Set.iUnion₂_mono fun _ _ _ hx ↦ hAB hx)⟩

/-- A subset `A ⊆ S` of a semigroup `S` is central if `A ∈ e` for some minimal multiplicative
idempotent ultrafilter `e : Ultrafilter S`. -/
@[to_additive
  /-- A subset `A ⊆ S` of an additive semigroup `S` is additively central if `A ∈ e` for some
  minimal additive idempotent ultrafilter `e : Ultrafilter S`. -/]
def IsSemigroupCentral (A : Set S) : Prop :=
  ∃ e : Ultrafilter S, Ultrafilter.IsMinimalUltraMulIdempotent e ∧ A ∈ e

/-- Definitional unfolding of `Set.IsSemigroupCentral`. -/
@[to_additive
  /-- Definitional unfolding of `Set.IsAddSemigroupCentral`. -/]
lemma isSemigroupCentral_def (A : Set S) :
    IsSemigroupCentral A =
      (∃ e : Ultrafilter S, Ultrafilter.IsMinimalUltraMulIdempotent e ∧ A ∈ e) := by rfl

/-- Characterization of `Set.IsSemigroupCentral`. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `Set.IsAddSemigroupCentral`. -/]
lemma isSemigroupCentral_iff {A : Set S} :
    IsSemigroupCentral A ↔ ∃ e : Ultrafilter S, Ultrafilter.IsMinimalUltraMulIdempotent e ∧ A ∈ e :=
  Iff.rfl

/-- Upward closure of `Set.IsSemigroupCentral`. -/
@[to_additive /-- Upward closure of `Set.IsAddSemigroupCentral`. -/]
theorem IsSemigroupCentral.mono {A B : Set S} (hA : IsSemigroupCentral A)
    (hAB : A ⊆ B) : IsSemigroupCentral B :=
  let ⟨e, he, hAe⟩ := hA
  ⟨e, he, Filter.mem_of_superset hAe hAB⟩

end SemigroupSizeDefinitions

section UltrafilterCharacterizations

variable {S : Type*} [Semigroup S]

/-- **Stone–Čech characterization of thick sets**: a subset `T ⊆ S` of a semigroup `S` is thick if
and only if there exists a minimal multiplicative left ideal `L ⊆ Ultrafilter S` such that `T ∈ p`
for every `p ∈ L`. -/
@[to_additive isAddThickSet_iff_exists_isMinimalAddLeftIdeal_subset
  /-- **Stone–Čech characterization of additively thick sets**: a subset `T ⊆ S` of an additive
  semigroup `S` is additively thick if and only if there exists a minimal additive left ideal
  `L ⊆ Ultrafilter S` such that `T ∈ p` for every `p ∈ L`. -/]
theorem isThickSet_iff_exists_isMinimalMulLeftIdeal_subset {T : Set S} :
    IsThickSet T ↔
      ∃ L : Set (Ultrafilter S), Ultrafilter.IsMinimalMulLeftIdeal L ∧ ∀ p ∈ L, T ∈ p := by
  classical
  constructor
  · intro hT
    obtain ⟨s₀, _⟩ := hT ∅
    let 𝒮 : Set (Set S) := Set.range (fun t : S ↦ leftPreimageSet t T)
    have hfin : ∀ U : Finset (Set S), (U : Set (Set S)) ⊆ 𝒮 → (⋂₀ (U : Set (Set S))).Nonempty := by
      intro U hU
      have hex : ∀ u : U, ∃ t : S, leftPreimageSet t T = u.val := fun u ↦ hU u.property
      choose g hg using hex
      obtain ⟨x, hx⟩ := hT (Finset.univ.image g)
      refine ⟨x, Set.mem_sInter.mpr fun B hB ↦ ?_⟩
      have hmem : g ⟨B, hB⟩ ∈ Finset.univ.image g := Finset.mem_image_of_mem g (Finset.mem_univ _)
      have hxB := hx _ hmem
      have hsub : leftPreimageSet (g ⟨B, hB⟩) T = B := hg ⟨B, hB⟩
      rw [← hsub, mem_leftPreimageSet_iff]
      exact hxB
    obtain ⟨q, hq⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty 𝒮 hfin
    have hq_mem : ∀ t : S, leftPreimageSet t T ∈ q := fun t ↦ hq ⟨t, rfl⟩
    have hsub_basic : Set.range (fun r ↦ Ultrafilter.betaMul r q) ⊆ Ultrafilter.basicSet T := by
      rintro _ ⟨r, rfl⟩
      rw [Ultrafilter.mem_basicSet_iff, Ultrafilter.mem_betaMul_leftPreimageSet]
      have huniv : {x : S | leftPreimageSet x T ∈ q} = Set.univ :=
        Set.eq_univ_of_forall hq_mem
      rw [huniv]
      exact Filter.univ_mem
    obtain ⟨L, hLsub, hL, _⟩ := Ultrafilter.exists_isMinimalMulLeftIdeal_subset
      (Ultrafilter.isMulLeftIdeal_range_betaMul q)
    exact ⟨L, hL, fun p hp ↦ hsub_basic (hLsub hp)⟩
  · rintro ⟨L, hL, hLT⟩ F
    obtain ⟨p, hpL⟩ := hL.nonempty
    have hmem : ∀ t ∈ F, leftPreimageSet t T ∈ p := by
      intro t _
      have htp : Ultrafilter.betaMul (pure t) p ∈ L := hL.betaMul_mem (pure t) hpL
      have hT_mem : T ∈ Ultrafilter.betaMul (pure t) p := hLT _ htp
      rwa [Ultrafilter.betaMul_pure_left, Ultrafilter.mem_map, ← leftPreimageSet_eq_preimage]
        at hT_mem
    have hinter : (⋂ t ∈ F, leftPreimageSet t T) ∈ p :=
      (Filter.biInter_finset_mem F).mpr hmem
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hinter
    exact ⟨s, fun t ht ↦ Set.mem_iInter₂.mp hs t ht⟩

/-- **Stone–Čech characterization of syndetic sets**: a subset `A ⊆ S` of a semigroup `S` is
syndetic if and only if every minimal multiplicative left ideal `L ⊆ Ultrafilter S` contains an
ultrafilter `p ∈ L` with `A ∈ p`. -/
@[to_additive isAddSyndeticSet_iff_forall_isMinimalAddLeftIdeal
  /-- **Stone–Čech characterization of additively syndetic sets**: a subset `A ⊆ S` of an additive
  semigroup `S` is additively syndetic if and only if every minimal additive left ideal
  `L ⊆ Ultrafilter S` contains an ultrafilter `p ∈ L` with `A ∈ p`. -/]
theorem isSyndeticSet_iff_forall_isMinimalMulLeftIdeal {A : Set S} :
    IsSyndeticSet A ↔
      ∀ L : Set (Ultrafilter S), Ultrafilter.IsMinimalMulLeftIdeal L → ∃ p ∈ L, A ∈ p := by
  constructor
  · intro hA L hL
    obtain ⟨q, hqL⟩ := hL.nonempty
    obtain ⟨F, hF⟩ := isSyndeticSet_iff_iUnion_eq_univ.mp hA
    have hcov : q ∈ Ultrafilter.basicSet (⋃ t ∈ F, leftPreimageSet t A) := by
      rw [hF]; exact Filter.univ_mem
    rw [Ultrafilter.basicSet_biUnion, Set.mem_iUnion₂] at hcov
    obtain ⟨t, _, htq⟩ := hcov
    refine ⟨Ultrafilter.betaMul (pure t) q, hL.betaMul_mem (pure t) hqL, ?_⟩
    rwa [Ultrafilter.betaMul_pure_left, Ultrafilter.mem_map, ← leftPreimageSet_eq_preimage]
  · intro h
    rw [isSyndeticSet_iff_not_isThickSet_compl]
    intro hAc
    obtain ⟨L, hL, hLAc⟩ := isThickSet_iff_exists_isMinimalMulLeftIdeal_subset.mp hAc
    obtain ⟨p, hpL, hAp⟩ := h L hL
    exact (Ultrafilter.compl_mem_iff_notMem.mp (hLAc p hpL)) hAp

@[to_additive exists_addSyndetic_inter_addThick_of_isAddSemigroupPiecewiseSyndetic]
private theorem exists_syndetic_inter_thick_of_isSemigroupPiecewiseSyndetic {A : Set S}
    (hA : IsSemigroupPiecewiseSyndetic A) :
    ∃ Y Z : Set S, IsSyndeticSet Y ∧ IsThickSet Z ∧ A = Y ∩ Z := by
  classical
  obtain ⟨G, hW⟩ := hA
  set W : Set S := ⋃ t ∈ G, leftPreimageSet t A
  obtain ⟨g₀, _⟩ := hW ∅
  refine ⟨A ∪ Wᶜ, A ∪ W, ⟨insert g₀ (G.image (· * g₀)), fun s ↦ ?_⟩,
    hW.mono Set.subset_union_right, ?_⟩
  · by_cases hgs : g₀ * s ∈ W
    · obtain ⟨t, htG, hts⟩ := Set.mem_iUnion₂.mp hgs
      rw [mem_leftPreimageSet_iff, ← mul_assoc] at hts
      exact ⟨t * g₀, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ htG), Or.inl hts⟩
    · exact ⟨g₀, Finset.mem_insert_self _ _, Or.inr hgs⟩
  · ext x
    constructor
    · intro hx; exact ⟨Or.inl hx, Or.inl hx⟩
    · rintro ⟨hx | hxWc, hx | hxW⟩
      · exact hx
      · exact hx
      · exact hx
      · exact False.elim (hxWc hxW)

@[to_additive]
private theorem isSemigroupPiecewiseSyndetic_of_exists_isMinimalMulLeftIdeal {A : Set S}
    (h : ∃ L : Set (Ultrafilter S), Ultrafilter.IsMinimalMulLeftIdeal L ∧ ∃ p ∈ L, A ∈ p) :
    IsSemigroupPiecewiseSyndetic A := by
  obtain ⟨L, hL, p, hpL, hAp⟩ := h
  have hcover : L ⊆ ⋃ t : S, Ultrafilter.basicSet (leftPreimageSet t A) := by
    intro q hqL
    have hp_range : p ∈ Set.range (fun r ↦ Ultrafilter.betaMul r q) := by
      rw [Ultrafilter.range_betaMul_eq_of_mem_isMinimalMulLeftIdeal hL hqL]
      exact hpL
    obtain ⟨r, hrq⟩ := hp_range
    have hmem_r : {t : S | leftPreimageSet t A ∈ q} ∈ r :=
      Ultrafilter.mem_setOf_leftPreimageSet_mem_of_betaMul_eq hrq hAp
    obtain ⟨t, ht⟩ := Filter.nonempty_of_mem hmem_r
    exact Set.mem_iUnion.mpr ⟨t, ht⟩
  obtain ⟨G, hG⟩ := hL.isCompact.elim_finite_subcover
    (fun t : S ↦ Ultrafilter.basicSet (leftPreimageSet t A))
    (fun t ↦ Ultrafilter.isOpen_basicSet (leftPreimageSet t A)) hcover
  rw [← Ultrafilter.basicSet_biUnion] at hG
  exact ⟨G, isThickSet_iff_exists_isMinimalMulLeftIdeal_subset.mpr ⟨L, hL, fun q hqL ↦ hG hqL⟩⟩

/-- **Stone–Čech characterization of piecewise syndetic sets**: a subset `A ⊆ S` of a semigroup `S`
is piecewise syndetic if and only if there exist a minimal multiplicative left ideal
`L ⊆ Ultrafilter S` and an ultrafilter `p ∈ L` such that `A ∈ p`. -/
@[to_additive
  /-- **Stone–Čech characterization of additively piecewise syndetic sets**: a subset `A ⊆ S` of an
  additive semigroup `S` is additively piecewise syndetic if and only if there exist a minimal
  additive left ideal `L ⊆ Ultrafilter S` and an ultrafilter `p ∈ L` such that `A ∈ p`. -/]
theorem isSemigroupPiecewiseSyndetic_iff_exists_isMinimalMulLeftIdeal {A : Set S} :
    IsSemigroupPiecewiseSyndetic A ↔
      ∃ L : Set (Ultrafilter S), Ultrafilter.IsMinimalMulLeftIdeal L ∧ ∃ p ∈ L, A ∈ p := by
  refine ⟨fun hA ↦ ?_, isSemigroupPiecewiseSyndetic_of_exists_isMinimalMulLeftIdeal⟩
  obtain ⟨Y, Z, hY, hZ, rfl⟩ := exists_syndetic_inter_thick_of_isSemigroupPiecewiseSyndetic hA
  obtain ⟨L, hL, hLZ⟩ := isThickSet_iff_exists_isMinimalMulLeftIdeal_subset.mp hZ
  obtain ⟨p, hpL, hYp⟩ := isSyndeticSet_iff_forall_isMinimalMulLeftIdeal.mp hY L hL
  exact ⟨L, hL, p, hpL, Filter.inter_mem hYp (hLZ p hpL)⟩

/-- Any member of an ultrafilter belonging to a minimal multiplicative left ideal is piecewise
syndetic. -/
@[to_additive
  /-- Any member of an ultrafilter belonging to a minimal additive left ideal is additively
  piecewise syndetic. -/]
theorem isSemigroupPiecewiseSyndetic_of_mem_of_isMinimalMulLeftIdeal {L : Set (Ultrafilter S)}
    (hL : Ultrafilter.IsMinimalMulLeftIdeal L) {p : Ultrafilter S} (hp : p ∈ L) {A : Set S}
    (hA : A ∈ p) : IsSemigroupPiecewiseSyndetic A :=
  isSemigroupPiecewiseSyndetic_iff_exists_isMinimalMulLeftIdeal.mpr ⟨L, hL, p, hp, hA⟩

/-- **Syndetic-inter-thick characterization of piecewise syndetic sets**: a subset `A ⊆ S` of a
semigroup `S` is piecewise syndetic if and only if `A = Y ∩ Z` for some syndetic set `Y` and thick
set `Z`. -/
@[to_additive isAddSemigroupPiecewiseSyndetic_iff_exists_isAddSyndeticSet_inter_isAddThickSet
  /-- **Syndetic-inter-thick characterization of additively piecewise syndetic sets**: a subset
  `A ⊆ S` of an additive semigroup `S` is additively piecewise syndetic if and only if `A = Y ∩ Z`
  for some additively syndetic set `Y` and additively thick set `Z`. -/]
theorem isSemigroupPiecewiseSyndetic_iff_exists_isSyndeticSet_inter_isThickSet {A : Set S} :
    IsSemigroupPiecewiseSyndetic A ↔ ∃ Y Z : Set S, IsSyndeticSet Y ∧ IsThickSet Z ∧ A = Y ∩ Z := by
  refine ⟨exists_syndetic_inter_thick_of_isSemigroupPiecewiseSyndetic, ?_⟩
  rintro ⟨Y, Z, hY, hZ, rfl⟩
  obtain ⟨L, hL, hLZ⟩ := isThickSet_iff_exists_isMinimalMulLeftIdeal_subset.mp hZ
  obtain ⟨p, hpL, hYp⟩ := isSyndeticSet_iff_forall_isMinimalMulLeftIdeal.mp hY L hL
  exact isSemigroupPiecewiseSyndetic_of_mem_of_isMinimalMulLeftIdeal hL hpL
    (Filter.inter_mem hYp (hLZ p hpL))

/-- The intersection of a syndetic set and a thick set in a semigroup `S` is piecewise syndetic. -/
@[to_additive
  /-- The intersection of an additively syndetic set and an additively thick set in an additive
  semigroup `S` is additively piecewise syndetic. -/]
theorem IsSyndeticSet.isSemigroupPiecewiseSyndetic_inter {Y Z : Set S}
    (hY : IsSyndeticSet Y) (hZ : IsThickSet Z) :
    IsSemigroupPiecewiseSyndetic (Y ∩ Z) :=
  isSemigroupPiecewiseSyndetic_iff_exists_isSyndeticSet_inter_isThickSet.mpr ⟨Y, Z, hY, hZ, rfl⟩

/-- Every syndetic subset of a nonempty semigroup `S` is piecewise syndetic. -/
@[to_additive
  /-- Every additively syndetic subset of a nonempty additive semigroup `S` is additively piecewise
  syndetic. -/]
theorem IsSyndeticSet.isSemigroupPiecewiseSyndetic [Nonempty S] {A : Set S} (hA : IsSyndeticSet A) :
    IsSemigroupPiecewiseSyndetic A := by
  simpa only [Set.inter_univ] using hA.isSemigroupPiecewiseSyndetic_inter isThickSet_univ

/-- Every thick subset of a semigroup `S` is piecewise syndetic. -/
@[to_additive
  /-- Every additively thick subset of an additive semigroup `S` is additively piecewise
  syndetic. -/]
theorem IsThickSet.isSemigroupPiecewiseSyndetic {T : Set S} (hT : IsThickSet T) :
    IsSemigroupPiecewiseSyndetic T := by
  obtain ⟨s₀, _⟩ := hT ∅
  have : Nonempty S := ⟨s₀⟩
  simpa only [Set.univ_inter] using isSyndeticSet_univ.isSemigroupPiecewiseSyndetic_inter hT

/-- In a nonempty semigroup `S`, `Set.univ` is piecewise syndetic. -/
@[to_additive
  /-- In a nonempty additive semigroup `S`, `Set.univ` is additively piecewise syndetic. -/]
theorem isSemigroupPiecewiseSyndetic_univ [Nonempty S] :
    IsSemigroupPiecewiseSyndetic (Set.univ : Set S) :=
  isThickSet_univ.isSemigroupPiecewiseSyndetic

/-- The empty set is never piecewise syndetic in a semigroup `S`. -/
@[to_additive
  /-- The empty set is never additively piecewise syndetic in an additive semigroup `S`. -/]
theorem not_isSemigroupPiecewiseSyndetic_empty : ¬ IsSemigroupPiecewiseSyndetic (∅ : Set S) := by
  rw [isSemigroupPiecewiseSyndetic_iff_exists_isMinimalMulLeftIdeal]
  rintro ⟨_, _, p, _, hmem⟩
  exact p.empty_notMem hmem

/-- **Binary partition regularity of piecewise syndetic sets**: `A ∪ B` is piecewise syndetic if and
only if `A` is piecewise syndetic or `B` is piecewise syndetic. -/
@[to_additive
  /-- **Binary partition regularity of additively piecewise syndetic sets**: `A ∪ B` is additively
  piecewise syndetic if and only if `A` is additively piecewise syndetic or `B` is additively
  piecewise syndetic. -/]
theorem isSemigroupPiecewiseSyndetic_union_iff {A B : Set S} :
    IsSemigroupPiecewiseSyndetic (A ∪ B) ↔
      IsSemigroupPiecewiseSyndetic A ∨ IsSemigroupPiecewiseSyndetic B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hA ↦ hA.mono Set.subset_union_left)
    (fun hB ↦ hB.mono Set.subset_union_right)⟩
  obtain ⟨L, hL, p, hpL, hab⟩ := isSemigroupPiecewiseSyndetic_iff_exists_isMinimalMulLeftIdeal.mp h
  rcases Ultrafilter.union_mem_iff.mp hab with hAp | hBp
  · exact Or.inl (isSemigroupPiecewiseSyndetic_of_mem_of_isMinimalMulLeftIdeal hL hpL hAp)
  · exact Or.inr (isSemigroupPiecewiseSyndetic_of_mem_of_isMinimalMulLeftIdeal hL hpL hBp)

/-- If a piecewise syndetic set `A ⊆ S` is covered by a finite indexed union `⋃ i ∈ s, f i`, then
some `A ∩ f i` (and in particular `f i`) is piecewise syndetic. -/
@[to_additive
  /-- If an additively piecewise syndetic set `A ⊆ S` is covered by a finite indexed union
  `⋃ i ∈ s, f i`, then some `A ∩ f i` (and in particular `f i`) is additively piecewise
  syndetic. -/]
theorem exists_isSemigroupPiecewiseSyndetic_of_biUnion_eq {ι : Type*} {s : Finset ι} {f : ι → Set S}
    {A : Set S} (hA : IsSemigroupPiecewiseSyndetic A) (hcov : A ⊆ ⋃ i ∈ s, f i) :
    ∃ i ∈ s, IsSemigroupPiecewiseSyndetic (A ∩ f i) := by
  obtain ⟨L, hL, p, hpL, hAp⟩ := isSemigroupPiecewiseSyndetic_iff_exists_isMinimalMulLeftIdeal.mp hA
  have hunion : p ∈ Ultrafilter.basicSet (⋃ i ∈ s, f i) := Filter.mem_of_superset hAp hcov
  rw [Ultrafilter.basicSet_biUnion, Set.mem_iUnion₂] at hunion
  obtain ⟨i, his, hfip⟩ := hunion
  exact ⟨i, his, isSemigroupPiecewiseSyndetic_of_mem_of_isMinimalMulLeftIdeal hL hpL
    (Filter.inter_mem hAp hfip)⟩

/-- Partition regularity of `Set.IsSemigroupPiecewiseSyndetic` under finite colorings of a piecewise
syndetic set `A ⊆ S`. -/
@[to_additive
  /-- Partition regularity of `Set.IsAddSemigroupPiecewiseSyndetic` under finite colorings of an
  additively piecewise syndetic set `A ⊆ S`. -/]
theorem exists_isSemigroupPiecewiseSyndetic_inter_of_finite_cover {κ : Type*} [Finite κ] {A : Set S}
    (hA : IsSemigroupPiecewiseSyndetic A) (c : S → κ) :
    ∃ k : κ, IsSemigroupPiecewiseSyndetic (A ∩ {s : S | c s = k}) := by
  let : Fintype κ := Fintype.ofFinite κ
  obtain ⟨k, _, hk⟩ := exists_isSemigroupPiecewiseSyndetic_of_biUnion_eq (s := Finset.univ)
    (f := fun k ↦ {s : S | c s = k}) hA fun x _ ↦
      Set.mem_iUnion₂.mpr ⟨c x, Finset.mem_univ _, rfl⟩
  exact ⟨k, hk⟩

/-- Every finite coloring of a nonempty semigroup `S` has a piecewise syndetic color class. -/
@[to_additive
  /-- Every finite coloring of a nonempty additive semigroup `S` has an additively piecewise
  syndetic color class. -/]
theorem exists_isSemigroupPiecewiseSyndetic_of_finite_cover {κ : Type*} [Nonempty S] [Finite κ]
    (c : S → κ) : ∃ k : κ, IsSemigroupPiecewiseSyndetic {s : S | c s = k} := by
  obtain ⟨k, hk⟩ :=
    exists_isSemigroupPiecewiseSyndetic_inter_of_finite_cover isSemigroupPiecewiseSyndetic_univ c
  rw [Set.univ_inter] at hk
  exact ⟨k, hk⟩

/-- Every central set in a semigroup `S` is piecewise syndetic. -/
@[to_additive
  /-- Every additively central set in an additive semigroup `S` is additively piecewise
  syndetic. -/]
theorem IsSemigroupCentral.isSemigroupPiecewiseSyndetic {A : Set S} (hA : IsSemigroupCentral A) :
    IsSemigroupPiecewiseSyndetic A := by
  obtain ⟨e, ⟨L, hL, heL, _⟩, hAe⟩ := hA
  exact isSemigroupPiecewiseSyndetic_of_mem_of_isMinimalMulLeftIdeal hL heL hAe

/-- In a nonempty semigroup `S`, `Set.univ` is central. -/
@[to_additive
  /-- In a nonempty additive semigroup `S`, `Set.univ` is additively central. -/]
theorem isSemigroupCentral_univ [Nonempty S] : IsSemigroupCentral (Set.univ : Set S) := by
  obtain ⟨e, he⟩ := Ultrafilter.exists_isMinimalUltraMulIdempotent (S := S)
  exact ⟨e, he, Filter.univ_mem⟩

/-- The empty set is never central in a semigroup `S`. -/
@[to_additive
  /-- The empty set is never additively central in an additive semigroup `S`. -/]
theorem not_isSemigroupCentral_empty : ¬ IsSemigroupCentral (∅ : Set S) :=
  fun h ↦ not_isSemigroupPiecewiseSyndetic_empty h.isSemigroupPiecewiseSyndetic

/-- For any central set `A ⊆ S` and finite coloring `c : S → κ`, some color fiber
`A ∩ {s | c s = k}` is central. -/
@[to_additive
  /-- For any additively central set `A ⊆ S` and finite coloring `c : S → κ`, some color fiber
  `A ∩ {s | c s = k}` is additively central. -/]
theorem exists_isSemigroupCentral_inter_of_finite_cover {κ : Type*} [Finite κ] {A : Set S}
    (hA : IsSemigroupCentral A) (c : S → κ) :
    ∃ k : κ, IsSemigroupCentral (A ∩ {s : S | c s = k}) := by
  let : Fintype κ := Fintype.ofFinite κ
  obtain ⟨e, he, hAe⟩ := hA
  have hcov : e ∈ Ultrafilter.basicSet (⋃ k ∈ (Finset.univ : Finset κ), {s : S | c s = k}) := by
    refine Filter.mem_of_superset Filter.univ_mem fun x _ ↦ ?_
    exact Set.mem_iUnion₂.mpr ⟨c x, Finset.mem_univ _, rfl⟩
  rw [Ultrafilter.basicSet_biUnion, Set.mem_iUnion₂] at hcov
  obtain ⟨k, _, hke⟩ := hcov
  exact ⟨k, e, he, Filter.inter_mem hAe hke⟩

/-- Every finite coloring of a nonempty semigroup `S` admits a central color class. -/
@[to_additive
  /-- Every finite coloring of a nonempty additive semigroup `S` admits an additively central color
  class. -/]
theorem exists_isSemigroupCentral_of_finite_cover {κ : Type*} [Nonempty S] [Finite κ] (c : S → κ) :
    ∃ k : κ, IsSemigroupCentral {s : S | c s = k} := by
  obtain ⟨k, hk⟩ := exists_isSemigroupCentral_inter_of_finite_cover isSemigroupCentral_univ c
  rw [Set.univ_inter] at hk
  exact ⟨k, hk⟩

/-- In any semigroup `S`, if `Set.leftPreimageSet a A` is piecewise syndetic, then `A` is piecewise
syndetic. -/
@[to_additive IsAddSemigroupPiecewiseSyndetic.of_leftAddPreimageSet
  /-- In any additive semigroup `S`, if `Set.leftAddPreimageSet a A` is additively piecewise
  syndetic, then `A` is additively piecewise syndetic. -/]
theorem IsSemigroupPiecewiseSyndetic.of_leftPreimageSet {a : S} {A : Set S}
    (h : IsSemigroupPiecewiseSyndetic (leftPreimageSet a A)) : IsSemigroupPiecewiseSyndetic A := by
  classical
  obtain ⟨F, hF⟩ := h
  refine ⟨F.image (a * ·), hF.mono ?_⟩
  intro x hx
  obtain ⟨t, htF, htx⟩ := Set.mem_iUnion₂.mp hx
  rw [mem_leftPreimageSet_iff, mem_leftPreimageSet_iff, ← mul_assoc] at htx
  exact Set.mem_iUnion₂.mpr ⟨a * t, Finset.mem_image_of_mem _ htF, htx⟩

end UltrafilterCharacterizations

section CommSemigroupTranslation

variable {S : Type*} [CommSemigroup S]

/-- In a commutative semigroup `S`, `Set.leftPreimageSet a A` is piecewise syndetic if and only if
`A` is piecewise syndetic. -/
@[to_additive (attr := grind =) isAddSemigroupPiecewiseSyndetic_leftAddPreimageSet_iff
  /-- In a commutative additive semigroup `S`, `Set.leftAddPreimageSet a A` is additively piecewise
  syndetic if and only if `A` is additively piecewise syndetic. -/]
theorem isSemigroupPiecewiseSyndetic_leftPreimageSet_iff {a : S} {A : Set S} :
    IsSemigroupPiecewiseSyndetic (leftPreimageSet a A) ↔ IsSemigroupPiecewiseSyndetic A := by
  refine ⟨IsSemigroupPiecewiseSyndetic.of_leftPreimageSet, fun ⟨F, hF⟩ ↦ ⟨F, ?_⟩⟩
  refine (hF.preimage_mul_left a).mono fun x hx ↦ ?_
  rw [mem_leftPreimageSet_iff] at hx
  obtain ⟨t, htF, htx⟩ := Set.mem_iUnion₂.mp hx
  rw [mem_leftPreimageSet_iff, ← mul_assoc, mul_comm t a, mul_assoc] at htx
  exact Set.mem_iUnion₂.mpr ⟨t, htF, htx⟩

end CommSemigroupTranslation

/-! ### 3. Cancellative Infinitude and `(ℕ, +)` / `(ℕ+, +)` Size Bridges -/

section CancellativeInfinite

variable {S : Type*} [Semigroup S]

/-- Every piecewise syndetic subset of an infinite cancellative semigroup is infinite. -/
@[to_additive
  /-- Every additively piecewise syndetic subset of an infinite additively cancellative semigroup
  is infinite. -/]
theorem IsSemigroupPiecewiseSyndetic.infinite [IsCancelMul S] [Infinite S] {A : Set S}
    (hA : IsSemigroupPiecewiseSyndetic A) : A.Infinite := by
  intro hAfin
  obtain ⟨F, hF⟩ := hA
  obtain ⟨H, hHcard⟩ := (Set.infinite_univ (α := S)).exists_subset_card_eq
    (F.card * hAfin.toFinset.card + 1)
  obtain ⟨s, hs⟩ := hF H
  have hex : ∀ h : H, ∃ t ∈ F, t * (h.val * s) ∈ A := fun h ↦ by
    simpa only [Set.mem_iUnion, mem_leftPreimageSet_iff, exists_prop] using hs h.val h.property
  choose t htF htA using hex
  let g : H → F × hAfin.toFinset := fun h ↦
    (⟨t h, htF h⟩, ⟨t h * (h.val * s), hAfin.mem_toFinset.mpr (htA h)⟩)
  have hg_inj : Function.Injective g := fun h₁ h₂ heq ↦ by
    have ht_eq : t h₁ = t h₂ := congrArg (Subtype.val ∘ Prod.fst) heq
    have hprod_eq : t h₁ * (h₁.val * s) = t h₂ * (h₂.val * s) :=
      congrArg (Subtype.val ∘ Prod.snd) heq
    rw [ht_eq] at hprod_eq
    exact Subtype.ext (mul_right_cancel (mul_left_cancel hprod_eq))
  have hle := Fintype.card_le_of_injective g hg_inj
  simp only [Fintype.card_coe, Fintype.card_prod] at hle; omega

/-- Every central subset of an infinite cancellative semigroup is infinite. -/
@[to_additive
  /-- Every additively central subset of an infinite additively cancellative semigroup is
  infinite. -/]
theorem IsSemigroupCentral.infinite [IsCancelMul S] [Infinite S]
    {A : Set S} (hA : IsSemigroupCentral A) :
    A.Infinite := hA.isSemigroupPiecewiseSyndetic.infinite

/-- Removing a finite subset from a piecewise syndetic subset of an infinite cancellative semigroup
preserves piecewise syndeticity. -/
@[to_additive
  /-- Removing a finite subset from an additively piecewise syndetic subset of an infinite
  additively cancellative semigroup preserves additive piecewise syndeticity. -/]
theorem IsSemigroupPiecewiseSyndetic.diff_finite [IsCancelMul S] [Infinite S] {A B : Set S}
    (hA : IsSemigroupPiecewiseSyndetic A) (hB : B.Finite) :
    IsSemigroupPiecewiseSyndetic (A \ B) := by
  have hcov : A ⊆ (A \ B) ∪ (A ∩ B) := fun x hx ↦ by
    by_cases hxB : x ∈ B <;> [exact Or.inr ⟨hx, hxB⟩; exact Or.inl ⟨hx, hxB⟩]
  rcases isSemigroupPiecewiseSyndetic_union_iff.mp (hA.mono hcov) with hdiff | hinter
  · exact hdiff
  · exact False.elim (hinter.infinite (hB.subset Set.inter_subset_right))

/-- For any finite subset `B` of an infinite cancellative semigroup `S`, `A \ B` is piecewise
syndetic if and only if `A` is piecewise syndetic. -/
@[to_additive
  /-- For any finite subset `B` of an infinite additively cancellative semigroup `S`, `A \ B` is
  additively piecewise syndetic if and only if `A` is additively piecewise syndetic. -/]
theorem isSemigroupPiecewiseSyndetic_diff_finite_iff [IsCancelMul S] [Infinite S] {A B : Set S}
    (hB : B.Finite) : IsSemigroupPiecewiseSyndetic (A \ B) ↔ IsSemigroupPiecewiseSyndetic A :=
  ⟨fun h ↦ h.mono Set.sdiff_subset, fun h ↦ h.diff_finite hB⟩

end CancellativeInfinite

section NatAndPNatBridges

/-- On `(ℕ, +)`, `Set.IsAddThickSet T` coincides with `Set.IsThick T`. -/
theorem isAddThickSet_iff_isThick_nat {T : Set ℕ} : IsAddThickSet T ↔ T.IsThick := by
  constructor
  · intro hT n; obtain ⟨a, ha⟩ := hT (Finset.range n)
    exact ⟨a, fun i hi ↦ by rw [add_comm]; exact ha i (Finset.mem_range.mpr hi)⟩
  · intro hT F; obtain ⟨a, ha⟩ := hT (F.sup id + 1)
    refine ⟨a, fun t ht ↦ ?_⟩
    rw [add_comm]; exact ha t (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))

/-- On `(ℕ, +)`, `Set.IsAddSyndeticSet A` coincides with `Set.IsSyndetic A`. -/
theorem isAddSyndeticSet_iff_isSyndetic_nat {A : Set ℕ} : IsAddSyndeticSet A ↔ A.IsSyndetic := by
  rw [isAddSyndeticSet_iff_not_isAddThickSet_compl, isSyndetic_iff_not_isThick_compl,
    isAddThickSet_iff_isThick_nat]

/-- On `(ℕ, +)`, `Set.IsAddSemigroupPiecewiseSyndetic A` coincides with
`Set.IsPiecewiseSyndetic A`. -/
theorem isAddSemigroupPiecewiseSyndetic_iff_isPiecewiseSyndetic_nat {A : Set ℕ} :
    IsAddSemigroupPiecewiseSyndetic A ↔ A.IsPiecewiseSyndetic := by
  simp only [isAddSemigroupPiecewiseSyndetic_iff_exists_isAddSyndeticSet_inter_isAddThickSet,
    isPiecewiseSyndetic_iff_exists_syndetic_inter_thick, isAddSyndeticSet_iff_isSyndetic_nat,
    isAddThickSet_iff_isThick_nat]

/-- Bridge between `(ℕ+, +)` and `(ℕ, +)` for thick sets: `T : Set ℕ+` is additively thick if and
only if `(PNat.val : ℕ+ → ℕ) '' T` is additively thick in `ℕ`. -/
theorem isAddThickSet_pnat_iff_image_val {T : Set ℕ+} :
    IsAddThickSet T ↔ IsAddThickSet ((PNat.val : ℕ+ → ℕ) '' T) := by
  classical
  constructor
  · intro hT F; obtain ⟨s₀, hs₀⟩ := hT (F.image Nat.succPNat)
    refine ⟨(s₀ : ℕ) + 1, fun t ht ↦ ⟨(t.succPNat + s₀ : ℕ+),
      hs₀ t.succPNat (Finset.mem_image_of_mem _ ht), ?_⟩⟩
    change (t + 1) + (s₀ : ℕ) = t + ((s₀ : ℕ) + 1); omega
  · intro himg F; obtain ⟨s, hs⟩ := himg (F.image (fun t : ℕ+ ↦ (t : ℕ) + 1))
    refine ⟨s.succPNat, fun t ht ↦ ?_⟩
    obtain ⟨u, huT, hueq⟩ := hs _ (Finset.mem_image_of_mem _ ht)
    have hut : u = t + s.succPNat := PNat.eq (by change (u : ℕ) = (t : ℕ) + (s + 1); omega)
    rwa [← hut]

/-- Bridge between `(ℕ+, +)` and `(ℕ, +)` for syndetic sets: `A : Set ℕ+` is additively syndetic if
and only if `(PNat.val : ℕ+ → ℕ) '' A` is additively syndetic in `ℕ`. -/
theorem isAddSyndeticSet_pnat_iff_image_val {A : Set ℕ+} :
    IsAddSyndeticSet A ↔ IsAddSyndeticSet ((PNat.val : ℕ+ → ℕ) '' A) := by
  classical
  constructor
  · rintro ⟨F, hF⟩; refine ⟨F.image (fun t : ℕ+ ↦ (t : ℕ) + 1), fun n ↦ ?_⟩
    obtain ⟨t, htF, htn⟩ := hF n.succPNat
    refine ⟨(t : ℕ) + 1, Finset.mem_image_of_mem _ htF, t + n.succPNat, htn, ?_⟩
    change (t : ℕ) + (n + 1) = ((t : ℕ) + 1) + n; omega
  · rintro ⟨F, hF⟩; refine ⟨F.image Nat.succPNat, fun s ↦ ?_⟩
    obtain ⟨m, hmF, u, huA, hueq⟩ := hF ((s : ℕ) + 1)
    refine ⟨m.succPNat, Finset.mem_image_of_mem _ hmF, ?_⟩
    have hus : u = m.succPNat + s := PNat.eq (by change (u : ℕ) = (m + 1) + (s : ℕ); omega)
    rwa [← hus]

private lemma image_preimage_pnatVal (B : Set ℕ) :
    (PNat.val : ℕ+ → ℕ) '' ((PNat.val : ℕ+ → ℕ) ⁻¹' B) = B \ {0} := by
  ext n; exact ⟨by rintro ⟨x, hxB, rfl⟩; exact ⟨hxB, x.ne_zero⟩,
    by rintro ⟨hnB, hn0⟩; exact ⟨⟨n, Nat.pos_of_ne_zero hn0⟩, hnB, rfl⟩⟩

/-- Pullback equivalence along `PNat.val : ℕ+ → ℕ` for additively thick sets. -/
theorem isAddThickSet_preimage_val_pnat_iff {B : Set ℕ} :
    IsAddThickSet ((PNat.val : ℕ+ → ℕ) ⁻¹' B) ↔ IsAddThickSet B := by
  rw [isAddThickSet_pnat_iff_image_val, image_preimage_pnatVal]
  refine ⟨fun h ↦ h.mono Set.sdiff_subset, fun hB F ↦ ?_⟩
  obtain ⟨s, hs⟩ := (hB.preimage_add_left 1) F
  refine ⟨s + 1, fun t ht ↦ ?_⟩
  have heq : t + (s + 1) = 1 + (t + s) := by omega
  exact ⟨heq ▸ hs t ht, by simp⟩

/-- Pullback equivalence along `PNat.val : ℕ+ → ℕ` for additively syndetic sets. -/
theorem isAddSyndeticSet_preimage_val_pnat_iff {B : Set ℕ} :
    IsAddSyndeticSet ((PNat.val : ℕ+ → ℕ) ⁻¹' B) ↔ IsAddSyndeticSet B := by
  classical
  rw [isAddSyndeticSet_pnat_iff_image_val, image_preimage_pnatVal]
  refine ⟨fun h ↦ h.mono Set.sdiff_subset, ?_⟩
  rintro ⟨F, hF⟩; refine ⟨F.image (· + 1), fun n ↦ ?_⟩
  obtain ⟨m, hmF, hmn⟩ := hF (n + 1)
  have heq : (m + 1) + n = m + (n + 1) := by omega
  exact ⟨m + 1, Finset.mem_image_of_mem _ hmF, heq ▸ hmn, by simp⟩

/-- Pullback equivalence along `PNat.val : ℕ+ → ℕ` for additively piecewise syndetic sets. -/
theorem isAddSemigroupPiecewiseSyndetic_preimage_val_pnat_iff {B : Set ℕ} :
    IsAddSemigroupPiecewiseSyndetic ((PNat.val : ℕ+ → ℕ) ⁻¹' B) ↔
      IsAddSemigroupPiecewiseSyndetic B := by
  constructor
  · intro h
    obtain ⟨Y, Z, hY, hZ, heq⟩ :=
      isAddSemigroupPiecewiseSyndetic_iff_exists_isAddSyndeticSet_inter_isAddThickSet.mp h
    have himg :
        IsAddSemigroupPiecewiseSyndetic ((PNat.val : ℕ+ → ℕ) '' ((PNat.val : ℕ+ → ℕ) ⁻¹' B)) := by
      rw [heq, Set.image_inter PNat.coe_injective]
      exact (isAddSyndeticSet_pnat_iff_image_val.mp hY).isAddSemigroupPiecewiseSyndetic_inter
        (isAddThickSet_pnat_iff_image_val.mp hZ)
    rw [image_preimage_pnatVal] at himg; exact himg.mono Set.sdiff_subset
  · intro hB
    obtain ⟨Y, Z, hY, hZ, rfl⟩ :=
      isAddSemigroupPiecewiseSyndetic_iff_exists_isAddSyndeticSet_inter_isAddThickSet.mp hB
    exact (isAddSyndeticSet_preimage_val_pnat_iff.mpr hY).isAddSemigroupPiecewiseSyndetic_inter
      (isAddThickSet_preimage_val_pnat_iff.mpr hZ)

/-- Bridge between `(ℕ+, +)` and `(ℕ, +)` for piecewise syndetic sets: `A : Set ℕ+` is additively
piecewise syndetic if and only if `(PNat.val : ℕ+ → ℕ) '' A` is additively piecewise syndetic in
`ℕ`. -/
theorem isAddSemigroupPiecewiseSyndetic_pnat_iff_image_val {A : Set ℕ+} :
    IsAddSemigroupPiecewiseSyndetic A ↔
      IsAddSemigroupPiecewiseSyndetic ((PNat.val : ℕ+ → ℕ) '' A) := by
  rw [← isAddSemigroupPiecewiseSyndetic_preimage_val_pnat_iff,
    Set.preimage_image_eq A PNat.coe_injective]

/-- Positive-dilation invariance of additive piecewise syndeticity on `ℕ`: for any `k > 0` and
`X : Set ℕ`, `(k * ·) '' X` is additively piecewise syndetic if and only if `X` is additively
piecewise syndetic. -/
theorem isAddSemigroupPiecewiseSyndetic_image_mul_left_iff {k : ℕ} (hk : 0 < k) {X : Set ℕ} :
    IsAddSemigroupPiecewiseSyndetic ((k * ·) '' X) ↔ IsAddSemigroupPiecewiseSyndetic X := by
  classical
  rw [isAddSemigroupPiecewiseSyndetic_iff_isPiecewiseSyndetic_nat,
    isAddSemigroupPiecewiseSyndetic_iff_isPiecewiseSyndetic_nat]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, fun n ↦ ?_⟩
    obtain ⟨K, hKX, hKcard, hKgap⟩ := hd n
    let H : Finset ℕ := K.image (· / k)
    have hdiv : ∀ u ∈ K, u / k ∈ X ∧ k * (u / k) = u := fun u huK ↦ by
      obtain ⟨x, hxX, rfl⟩ := hKX huK
      exact ⟨by rwa [Nat.mul_div_right x hk], by rw [Nat.mul_div_right x hk]⟩
    have hKH : H.image (k * ·) = K := by
      ext u
      simp only [H, Finset.mem_image]
      exact ⟨by rintro ⟨w, ⟨v, hvK, rfl⟩, rfl⟩; rwa [(hdiv v hvK).2],
        fun huK ↦ ⟨u / k, ⟨u, huK, rfl⟩, (hdiv u huK).2⟩⟩
    refine ⟨H, fun x hxH ↦ ?_, ?_, ?_⟩
    · obtain ⟨u, huK, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxH)
      exact (hdiv u huK).1
    · have hcard_img : (H.image (k * ·)).card = H.card :=
        Finset.card_image_of_injective H (mul_right_injective₀ hk.ne')
      rw [hKH] at hcard_img; omega
    · rw [Finset.hasBoundedGaps_iff]
      intro x hxH y hyH hxy hcons
      have hkxK : k * x ∈ K := hKH ▸ Finset.mem_image_of_mem _ hxH
      have hkyK : k * y ∈ K := hKH ▸ Finset.mem_image_of_mem _ hyH
      have hconsK : ∀ w ∈ K, ¬ (k * x < w ∧ w < k * y) := by
        intro w hwK ⟨h1, h2⟩
        have hwH : w / k ∈ H := Finset.mem_image_of_mem _ hwK
        have hwk : k * (w / k) = w := (hdiv w hwK).2
        have h1' : x < w / k := Nat.lt_of_mul_lt_mul_left (a := k) (by rw [hwk]; exact h1)
        have h2' : w / k < y := Nat.lt_of_mul_lt_mul_left (a := k) (by rw [hwk]; exact h2)
        exact hcons (w / k) hwH ⟨h1', h2'⟩
      have hle := hKgap (k * x) hkxK (k * y) hkyK (Nat.mul_lt_mul_of_pos_left hxy hk) hconsK
      have hmul : k * (y - x) ≤ k * d := by
        calc k * (y - x) = k * y - k * x := Nat.mul_sub_left_distrib k y x
          _ ≤ d := hle
          _ ≤ k * d := Nat.le_mul_of_pos_left d hk
      exact Nat.le_of_mul_le_mul_left hmul hk
  · rintro ⟨d, hd⟩
    refine ⟨k * d, fun n ↦ ?_⟩
    obtain ⟨H, hHX, hHcard, hHgap⟩ := hd n
    refine ⟨H.image (k * ·), ?_, ?_, ?_⟩
    · rw [Finset.coe_image]; exact Set.image_mono hHX
    · rw [Finset.card_image_of_injective H (mul_right_injective₀ hk.ne'), hHcard]
    · rw [Finset.hasBoundedGaps_iff]
      intro u hu v hv huv hcons
      obtain ⟨x, hxH, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hyH, rfl⟩ := Finset.mem_image.mp hv
      have hxy : x < y := Nat.lt_of_mul_lt_mul_left huv
      have hconsH : ∀ z ∈ H, ¬ (x < z ∧ z < y) := fun z hz ⟨h1, h2⟩ ↦
        hcons (k * z) (Finset.mem_image_of_mem _ hz)
          ⟨Nat.mul_lt_mul_of_pos_left h1 hk, Nat.mul_lt_mul_of_pos_left h2 hk⟩
      have hle := hHgap x hxH y hyH hxy hconsH
      have hsub : k * y - k * x = k * (y - x) := (Nat.mul_sub_left_distrib k y x).symm
      rw [hsub]
      exact Nat.mul_le_mul_left k hle

/-- Positive-dilation invariance of additive piecewise syndeticity on `ℕ+`: for any `k : ℕ+` and
`A : Set ℕ+`, `(k * ·) '' A` is additively piecewise syndetic if and only if `A` is additively
piecewise syndetic. -/
theorem isAddSemigroupPiecewiseSyndetic_pnat_image_mul_left_iff (k : ℕ+) {A : Set ℕ+} :
    IsAddSemigroupPiecewiseSyndetic ((k * ·) '' A) ↔ IsAddSemigroupPiecewiseSyndetic A := by
  have himg_eq :
      (PNat.val : ℕ+ → ℕ) '' ((k * ·) '' A) = ((k : ℕ) * ·) '' ((PNat.val : ℕ+ → ℕ) '' A) := by
    ext n; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨(a : ℕ), ⟨a, ha, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨k * a, ⟨a, ha, rfl⟩, rfl⟩⟩
  rw [isAddSemigroupPiecewiseSyndetic_pnat_iff_image_val, himg_eq,
    isAddSemigroupPiecewiseSyndetic_image_mul_left_iff k.pos,
    ← isAddSemigroupPiecewiseSyndetic_pnat_iff_image_val]

end NatAndPNatBridges

end Set

/-! ### 4. `[Nontrivial]` Positive and Negative Separation Witnesses -/

section NonVacuityWitnesses

namespace Ultrafilter

/-- The basic set of even positive integers in `Ultrafilter ℕ+` is a proper multiplicative left
ideal. -/
theorem isMulLeftIdeal_basicSet_even_pnat :
    IsMulLeftIdeal (basicSet {n : ℕ+ | 2 ∣ (n : ℕ)}) ∧
      basicSet {n : ℕ+ | 2 ∣ (n : ℕ)} ≠ Set.univ := by
  refine ⟨⟨⟨pure 2, by simp⟩, fun q p hp ↦ ?_⟩, fun huniv ↦ ?_⟩
  · rw [mem_basicSet_iff] at hp ⊢; rw [mem_betaMul]
    have huniv_x : {x : ℕ+ | {y : ℕ+ | x * y ∈ {n : ℕ+ | 2 ∣ (n : ℕ)}} ∈ p} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Filter.mem_of_superset hp
        fun y hy ↦ dvd_mul_of_dvd_right hy (x : ℕ)
    rw [huniv_x]; exact Filter.univ_mem
  · have h1 : (pure (1 : ℕ+) : Ultrafilter ℕ+) ∈ basicSet {n : ℕ+ | 2 ∣ (n : ℕ)} := by
      rw [huniv]; trivial
    simp at h1

/-- Positive and negative `[Nontrivial]` witnesses for `Ultrafilter.IsMulLeftIdeal` on `ℕ+`. -/
theorem exists_nontrivial_isMulLeftIdeal_and_not :
    (∃ L : Set (Ultrafilter ℕ+), IsMulLeftIdeal L ∧ L ≠ Set.univ) ∧
      ∃ L : Set (Ultrafilter ℕ+), L.Nonempty ∧ ¬ IsMulLeftIdeal L := by
  refine ⟨⟨basicSet {n : ℕ+ | 2 ∣ (n : ℕ)}, isMulLeftIdeal_basicSet_even_pnat⟩,
    ⟨{pure 1}, Set.singleton_nonempty _, fun h ↦ ?_⟩⟩
  have hmem := h.betaMul_mem (pure 2) (Set.mem_singleton (pure 1))
  rw [betaMul_pure_pure, Set.mem_singleton_iff] at hmem
  exact absurd (congrArg PNat.val (Ultrafilter.pure_injective hmem)) (by decide)

/-- Positive and negative `[Nontrivial]` witnesses for `Ultrafilter.IsMinimalMulLeftIdeal` on `ℕ+`:
some proper subset is a minimal multiplicative left ideal, whereas the left ideal `Set.univ` is not
minimal. -/
theorem exists_nontrivial_isMinimalMulLeftIdeal_and_not :
    (∃ L : Set (Ultrafilter ℕ+), IsMinimalMulLeftIdeal L ∧ L ≠ Set.univ) ∧
      (IsMulLeftIdeal (Set.univ : Set (Ultrafilter ℕ+)) ∧
        ¬ IsMinimalMulLeftIdeal (Set.univ : Set (Ultrafilter ℕ+))) := by
  obtain ⟨hJ, hJ_ne⟩ := isMulLeftIdeal_basicSet_even_pnat
  obtain ⟨L, hLJ, hLmin, _⟩ := exists_isMinimalMulLeftIdeal_subset hJ
  refine ⟨⟨L, hLmin, fun huniv ↦ hJ_ne (Set.eq_univ_of_subset hLJ huniv)⟩, isMulLeftIdeal_univ,
    fun hmin_univ ↦ hJ_ne (hmin_univ.eq_of_subset (Set.subset_univ _) hJ)⟩

/-- Strict separation on `ℕ+` between `Ultrafilter.IsUltraMulIdempotent`,
`Ultrafilter.IsMinimalUltraMulIdempotent`, and non-idempotents: `pure 2` is not idempotent, `pure 1`
is multiplicatively idempotent but not a minimal multiplicative idempotent, and minimal
multiplicative idempotents exist. -/
theorem exists_nontrivial_betaMulIdempotent_separation :
    (∃ e : Ultrafilter ℕ+, IsMinimalUltraMulIdempotent e) ∧
      (IsUltraMulIdempotent (pure (1 : ℕ+)) ∧ ¬ IsMinimalUltraMulIdempotent (pure (1 : ℕ+))) ∧
      ¬ IsUltraMulIdempotent (pure (2 : ℕ+)) := by
  refine ⟨exists_isMinimalUltraMulIdempotent, ⟨?_, ?_⟩, ?_⟩
  · rw [isUltraMulIdempotent_iff, betaMul_pure_pure, mul_one]
  · rw [isMinimalUltraMulIdempotent_iff_isMinimalMulLeftIdeal_range]
    rintro ⟨_, hmin⟩
    have hrange : Set.range (fun q : Ultrafilter ℕ+ ↦ betaMul q (pure 1)) = Set.univ := by
      ext q; exact iff_of_true ⟨q, by simp [betaMul_pure_right]⟩ trivial
    rw [hrange] at hmin
    exact exists_nontrivial_isMinimalMulLeftIdeal_and_not.2.2 hmin
  · rw [isUltraMulIdempotent_iff, betaMul_pure_pure]
    intro h; exact absurd (congrArg PNat.val (Ultrafilter.pure_injective h)) (by decide)

/-- Strict separation on `ℕ` between `Ultrafilter.IsUltraAddIdempotent`,
`Ultrafilter.IsMinimalUltraAddIdempotent`, and non-idempotents: `pure 1` is not idempotent, `pure 0`
is additively idempotent but not a minimal additive idempotent, and minimal additive idempotents
exist. -/
theorem exists_nontrivial_ultraAddIdempotent_separation :
    (∃ e : Ultrafilter ℕ, IsMinimalUltraAddIdempotent e) ∧
      (IsUltraAddIdempotent (pure (0 : ℕ)) ∧ ¬ IsMinimalUltraAddIdempotent (pure (0 : ℕ))) ∧
      ¬ IsUltraAddIdempotent (pure (1 : ℕ)) := by
  have hJ : IsAddLeftIdeal (basicSet {n : ℕ | 1 ≤ n}) ∧ basicSet {n : ℕ | 1 ≤ n} ≠ Set.univ := by
    refine ⟨⟨⟨pure 1, by simp⟩, fun q p hp ↦ ?_⟩, fun huniv ↦ ?_⟩
    · rw [mem_basicSet_iff] at hp ⊢; rw [mem_ultraAdd]
      have huniv_x : {x : ℕ | {y : ℕ | x + y ∈ {n : ℕ | 1 ≤ n}} ∈ p} = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ Filter.mem_of_superset hp
          fun y hy ↦ by change 1 ≤ x + y; exact Nat.le_add_left_of_le hy
      rw [huniv_x]; exact Filter.univ_mem
    · have h0 : (pure (0 : ℕ) : Ultrafilter ℕ) ∈ basicSet {n : ℕ | 1 ≤ n} := by
        rw [huniv]; trivial
      simp at h0
  refine ⟨exists_isMinimalUltraAddIdempotent, ⟨?_, ?_⟩, ?_⟩
  · rw [isUltraAddIdempotent_iff, ultraAdd_pure_pure]
  · rw [isMinimalUltraAddIdempotent_iff_isMinimalAddLeftIdeal_range]
    rintro ⟨_, hmin⟩
    have hrange : Set.range (fun q : Ultrafilter ℕ ↦ ultraAdd q (pure 0)) = Set.univ := by
      ext q; exact iff_of_true ⟨q, by simp [ultraAdd_pure_right]⟩ trivial
    rw [hrange] at hmin
    exact hJ.2 (hmin.eq_of_subset (Set.subset_univ _) hJ.1)
  · rw [isUltraAddIdempotent_iff, ultraAdd_pure_pure]
    intro h; exact absurd (Ultrafilter.pure_injective h) (by decide)

end Ultrafilter

namespace Set

/-- Strict separation on `ℤ` for `Set.IsAddSemigroupPiecewiseSyndetic`:
`{x : ℤ | 0 ≤ x ∧ x % 2 = 0}` is
additively piecewise syndetic, yet neither additively syndetic nor additively thick, while the
singleton `{0}` is not additively piecewise syndetic. -/
theorem exists_int_isAddSemigroupPiecewiseSyndetic_separation :
    IsAddSemigroupPiecewiseSyndetic {x : ℤ | 0 ≤ x ∧ x % 2 = 0} ∧
      ¬ IsAddSyndeticSet {x : ℤ | 0 ≤ x ∧ x % 2 = 0} ∧
      ¬ IsAddThickSet {x : ℤ | 0 ≤ x ∧ x % 2 = 0} ∧
      ¬ IsAddSemigroupPiecewiseSyndetic ({(0 : ℤ)} : Set ℤ) := by
  have heven_syn : IsAddSyndeticSet {x : ℤ | x % 2 = 0} := by
    refine ⟨{0, 1}, fun s ↦ ?_⟩
    by_cases h : s % 2 = 0
    · exact ⟨0, by simp, by simpa using h⟩
    · exact ⟨1, by simp, by simp only [Set.mem_ofPred_eq]; omega⟩
  have hnonneg_thick : IsAddThickSet {x : ℤ | 0 ≤ x} := fun F ↦ by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ t ∈ F, m ≤ t := by
      induction F using Finset.cons_induction with
      | empty => exact ⟨0, by simp⟩
      | cons a s _ ih =>
        obtain ⟨m, hm⟩ := ih
        exact ⟨min a m, fun t ht ↦ (Finset.mem_cons.mp ht).elim
          (fun h ↦ h ▸ min_le_left a m) (fun h ↦ le_trans (min_le_right a m) (hm t h))⟩
    exact ⟨-m, fun t ht ↦ by have := hm t ht; simp only [Set.mem_ofPred_eq]; omega⟩
  have hps : IsAddSemigroupPiecewiseSyndetic {x : ℤ | 0 ≤ x ∧ x % 2 = 0} := by
    have heq : {x : ℤ | 0 ≤ x ∧ x % 2 = 0} = {x : ℤ | x % 2 = 0} ∩ {x : ℤ | 0 ≤ x} := by
      ext x; simp [and_comm]
    exact heq ▸ heven_syn.isAddSemigroupPiecewiseSyndetic_inter hnonneg_thick
  refine ⟨hps, ?_, ?_, fun h0 ↦ h0.infinite (Set.finite_singleton 0)⟩
  · rintro ⟨F, hF⟩
    have h_ub : ∃ M : ℤ, ∀ t ∈ F, t ≤ M := by
      clear hF
      induction F using Finset.cons_induction with
      | empty => exact ⟨0, by simp⟩
      | cons a s _ ih =>
        obtain ⟨M, hM⟩ := ih
        exact ⟨max a M, fun t ht ↦ (Finset.mem_cons.mp ht).elim
          (fun h ↦ h ▸ le_max_left a M) (fun h ↦ le_trans (hM t h) (le_max_right a M))⟩
    obtain ⟨M, hM⟩ := h_ub
    obtain ⟨t, htF, hmem⟩ := hF (-M - 1)
    have htM := hM t htF; simp only [Set.mem_ofPred_eq] at hmem; omega
  · intro hthick
    obtain ⟨s, hs⟩ := hthick {0, 1}
    have h0 := hs 0 (by simp); have h1 := hs 1 (by simp)
    simp only [Set.mem_ofPred_eq] at h0 h1; omega

/-- Proper multiplicative central witness and negative non-central witness on `(ℕ+, *)`:
`{n : ℕ+ | 2 ∣ (n : ℕ)}` is central and distinct from `Set.univ`, whereas `{(1 : ℕ+)}` is neither
central nor piecewise syndetic. -/
theorem isSemigroupCentral_even_pnat_and_not_singleton :
    (IsSemigroupCentral {n : ℕ+ | 2 ∣ (n : ℕ)} ∧ {n : ℕ+ | 2 ∣ (n : ℕ)} ≠ Set.univ) ∧
      ¬ IsSemigroupCentral ({(1 : ℕ+)} : Set ℕ+) ∧
      ¬ IsSemigroupPiecewiseSyndetic ({(1 : ℕ+)} : Set ℕ+) := by
  obtain ⟨hJ, _⟩ := Ultrafilter.isMulLeftIdeal_basicSet_even_pnat
  obtain ⟨L, hLJ, hLmin, e, heL, he_idem⟩ := Ultrafilter.exists_isMinimalMulLeftIdeal_subset hJ
  have hne_univ : {n : ℕ+ | 2 ∣ (n : ℕ)} ≠ Set.univ := fun huniv ↦ by
    have h1 : (1 : ℕ+) ∈ {n : ℕ+ | 2 ∣ (n : ℕ)} := by rw [huniv]; trivial
    simp at h1
  have hnot_ps : ¬ IsSemigroupPiecewiseSyndetic ({(1 : ℕ+)} : Set ℕ+) :=
    fun h ↦ h.infinite (Set.finite_singleton 1)
  exact ⟨⟨⟨e, ⟨L, hLmin, heL, he_idem⟩, hLJ heL⟩, hne_univ⟩,
    fun h ↦ hnot_ps h.isSemigroupPiecewiseSyndetic, hnot_ps⟩

/-- Strict separation on `(ℕ, +)` between `Set.IsAddSemigroupPiecewiseSyndetic` and
`Set.IsAddSemigroupCentral`: `{n : ℕ | 1 ≤ n}` is a proper additively central set, whereas odd
`{n : ℕ | n % 2 = 1}` are additively syndetic (hence additively piecewise syndetic) yet belong to no
additively idempotent ultrafilter (and in particular are not additively central). -/
theorem exists_nat_isAddSemigroupCentral_and_odd_not_isAddSemigroupCentral :
    (IsAddSemigroupCentral {n : ℕ | 1 ≤ n} ∧ {n : ℕ | 1 ≤ n} ≠ Set.univ) ∧
      (IsAddSyndeticSet {n : ℕ | n % 2 = 1} ∧
        IsAddSemigroupPiecewiseSyndetic {n : ℕ | n % 2 = 1} ∧
        ¬ IsAddSemigroupCentral {n : ℕ | n % 2 = 1}) := by
  have hJ : Ultrafilter.IsAddLeftIdeal (Ultrafilter.basicSet {n : ℕ | 1 ≤ n}) := by
    refine ⟨⟨pure 1, by simp⟩, fun q p hp ↦ ?_⟩
    rw [Ultrafilter.mem_basicSet_iff] at hp ⊢; rw [Ultrafilter.mem_ultraAdd]
    have huniv_x : {x : ℕ | {y : ℕ | x + y ∈ {n : ℕ | 1 ≤ n}} ∈ p} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Filter.mem_of_superset hp
        fun y hy ↦ by change 1 ≤ x + y; exact Nat.le_add_left_of_le hy
    rw [huniv_x]; exact Filter.univ_mem
  obtain ⟨L, hLJ, hLmin, e, heL, he_idem⟩ := Ultrafilter.exists_isMinimalAddLeftIdeal_subset hJ
  have hpos_ne : {n : ℕ | 1 ≤ n} ≠ Set.univ := fun huniv ↦ by
    have h0 : (0 : ℕ) ∈ {n : ℕ | 1 ≤ n} := by rw [huniv]; trivial
    simp at h0
  have hodd_syn : IsAddSyndeticSet {n : ℕ | n % 2 = 1} := by
    refine ⟨{0, 1}, fun n ↦ ?_⟩
    by_cases h : n % 2 = 1
    · exact ⟨0, by simp, by simpa using h⟩
    · exact ⟨1, by simp, by simp only [Set.mem_ofPred_eq]; omega⟩
  refine ⟨⟨⟨e, ⟨L, hLmin, heL, he_idem⟩, hLJ heL⟩, hpos_ne⟩, hodd_syn,
    hodd_syn.isAddSemigroupPiecewiseSyndetic, ?_⟩
  rintro ⟨u, hu_min, hodd_u⟩
  have hstar : {x : ℕ | leftAddPreimageSet x {n : ℕ | n % 2 = 1} ∈ u} ∈ u :=
    hu_min.isUltraAddIdempotent.mem_setOf_leftAddPreimageSet_mem hodd_u
  obtain ⟨x, hx_odd, hx_pre⟩ := Filter.nonempty_of_mem (Filter.inter_mem hodd_u hstar)
  obtain ⟨y, hy_odd, hxy_odd⟩ := Filter.nonempty_of_mem (Filter.inter_mem hodd_u hx_pre)
  rw [mem_leftAddPreimageSet_iff] at hxy_odd
  simp only [Set.mem_ofPred_eq] at hx_odd hy_odd hxy_odd; omega

end Set

end NonVacuityWitnesses
