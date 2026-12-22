module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Order.Interval.Set.Infinite

/-!
# Locally Finite Point Configurations and Distinct Tuple Peeling

This module develops the set-theoretic foundation for locally finite simple point configurations on
bornological and pseudometric spaces:

- `ProbabilityTheory.IsLocallyFiniteSet`: locally finite subsets `ω ⊆ S` whose intersection with
  every bounded set is finite, closure operations, equivalence with bounded measurable windows on
  pseudometric Borel spaces, and nontrivial positive and negative witnesses.
- `ProbabilityTheory.PointConfig`: the configuration space `Ω(S)` with set-theoretic operations
  (`empty`, `singleton`, `insertPt`, `erasePt`, `eraseSet`, `union`, `window`, `concat`) and finite
  additivity of bounded window counts (`ncard_biUnion_inter`).
- `ProbabilityTheory.distinctTuples`, `ProbabilityTheory.distinctTuplesOneEquiv`,
  `ProbabilityTheory.tsum_distinctTuples_succ_eq`: ordered pairwise-distinct `m`-tuples, order-`1`
  equivalence, nontrivial witnesses, and last-coordinate peeling recursion for extended nonnegative
  sums.

## Main declarations

- `ProbabilityTheory.IsLocallyFiniteSet`, `ProbabilityTheory.isLocallyFiniteSet_iff`,
  `ProbabilityTheory.isLocallyFiniteSet_iff_measurableSet`,
  `ProbabilityTheory.exists_isLocallyFiniteSet`,
  `ProbabilityTheory.exists_not_isLocallyFiniteSet`.
- `ProbabilityTheory.PointConfig`, `ProbabilityTheory.PointConfig.empty`,
  `ProbabilityTheory.PointConfig.singleton`, `ProbabilityTheory.PointConfig.insertPt`,
  `ProbabilityTheory.PointConfig.erasePt`, `ProbabilityTheory.PointConfig.eraseSet`,
  `ProbabilityTheory.PointConfig.union`, `ProbabilityTheory.PointConfig.window`,
  `ProbabilityTheory.PointConfig.concat`, `ProbabilityTheory.PointConfig.ncard_biUnion_inter`.
- `ProbabilityTheory.distinctTuples`, `ProbabilityTheory.distinctTuplesOneEquiv`,
  `ProbabilityTheory.exists_mem_distinctTuples_two`,
  `ProbabilityTheory.exists_not_mem_distinctTuples_two`,
  `ProbabilityTheory.tsum_distinctTuples_succ_eq`.

## References

* Yuri Kondratiev, *Random zeros entire functions*, arXiv:2208.00515 (2022) (source licensed
  under CC BY 4.0).
-/
public section

noncomputable section

open Bornology Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Locally finite point sets and configuration operations -/

section LocallyFiniteConfigurations

/-- A subset `ω ⊆ S` of a bornological space is locally finite if its intersection `ω ∩ Λ` with
every bounded subset `Λ ⊆ S` is finite. -/
def IsLocallyFiniteSet {S : Type*} [Bornology S] (ω : Set S) : Prop :=
  ∀ ⦃Λ : Set S⦄, IsBounded Λ → (ω ∩ Λ).Finite

/-- Characterization of a locally finite subset `ω ⊆ S` via finiteness of `ω ∩ Λ` on bounded
sets `Λ`. -/
@[grind =]
theorem isLocallyFiniteSet_iff {S : Type*} [Bornology S] {ω : Set S} :
    IsLocallyFiniteSet ω ↔ ∀ ⦃Λ : Set S⦄, IsBounded Λ → (ω ∩ Λ).Finite :=
  Iff.rfl

/-- The empty subset of a bornological space is locally finite. -/
@[simp]
theorem isLocallyFiniteSet_empty (S : Type*) [Bornology S] :
    IsLocallyFiniteSet (∅ : Set S) :=
  fun _ _ ↦ by simp

/-- Every subset of a locally finite set is locally finite. -/
theorem IsLocallyFiniteSet.subset {S : Type*} [Bornology S] {ω₁ ω₂ : Set S}
    (h : IsLocallyFiniteSet ω₂) (hsub : ω₁ ⊆ ω₂) : IsLocallyFiniteSet ω₁ :=
  fun _ hΛb ↦ (h hΛb).subset (inter_subset_inter_left _ hsub)

/-- The union of two locally finite sets is locally finite. -/
theorem IsLocallyFiniteSet.union {S : Type*} [Bornology S] {ω₁ ω₂ : Set S}
    (h₁ : IsLocallyFiniteSet ω₁) (h₂ : IsLocallyFiniteSet ω₂) :
    IsLocallyFiniteSet (ω₁ ∪ ω₂) := fun _ hΛb ↦ by
  rw [union_inter_distrib_right]
  exact (h₁ hΛb).union (h₂ hΛb)

/-- Intersecting a locally finite set on the right with any subset preserves local finiteness. -/
theorem IsLocallyFiniteSet.inter_left {S : Type*} [Bornology S] {ω : Set S}
    (h : IsLocallyFiniteSet ω) (s : Set S) : IsLocallyFiniteSet (ω ∩ s) :=
  h.subset inter_subset_left

/-- Intersecting any subset with a locally finite set preserves local finiteness. -/
theorem IsLocallyFiniteSet.inter_right {S : Type*} [Bornology S] (s : Set S) {ω : Set S}
    (h : IsLocallyFiniteSet ω) : IsLocallyFiniteSet (s ∩ ω) :=
  h.subset inter_subset_right

/-- Removing an arbitrary subset `s` from a locally finite set preserves local finiteness. -/
theorem IsLocallyFiniteSet.sdiff {S : Type*} [Bornology S] {ω : Set S}
    (h : IsLocallyFiniteSet ω) (s : Set S) : IsLocallyFiniteSet (ω \ s) :=
  h.subset sdiff_subset

/-- Every finite subset of a bornological space is locally finite. -/
theorem IsLocallyFiniteSet.of_finite {S : Type*} [Bornology S] {ω : Set S} (h : ω.Finite) :
    IsLocallyFiniteSet ω :=
  fun _ _ ↦ h.subset inter_subset_left

/-- Every singleton subset of a bornological space is locally finite. -/
@[simp]
theorem isLocallyFiniteSet_singleton {S : Type*} [Bornology S] (x : S) :
    IsLocallyFiniteSet ({x} : Set S) :=
  IsLocallyFiniteSet.of_finite (finite_singleton x)

/-- Inserting a single point into a locally finite set preserves local finiteness. -/
theorem IsLocallyFiniteSet.insert {S : Type*} [Bornology S] (x : S) {ω : Set S}
    (h : IsLocallyFiniteSet ω) : IsLocallyFiniteSet (insert x ω) :=
  singleton_union ▸ (isLocallyFiniteSet_singleton x).union h

/-- On a pseudometric space with measurable open sets, local finiteness against all bounded sets is
equivalent to finiteness against all bounded measurable sets. -/
theorem isLocallyFiniteSet_iff_measurableSet {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {ω : Set S} :
    IsLocallyFiniteSet ω ↔
      ∀ ⦃Λ : Set S⦄, IsBounded Λ → MeasurableSet Λ → (ω ∩ Λ).Finite := by
  refine ⟨fun h Λ hΛb _ ↦ h hΛb, fun h Λ hΛb ↦ ?_⟩
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    obtain ⟨r, hr⟩ := hΛb.subset_closedBall x₀
    exact (h Metric.isBounded_closedBall measurableSet_closedBall).subset
      (inter_subset_inter_right _ hr)
  · have : IsEmpty S := not_nonempty_iff.mp hne
    exact Set.toFinite _

/-- Non-vacuity witness: there exists a nontrivial bornological space carrying a nonempty locally
finite subset. -/
theorem exists_isLocallyFiniteSet :
    ∃ (S : Type) (_ : Nontrivial S) (_ : Bornology S) (ω : Set S),
      ω.Nonempty ∧ IsLocallyFiniteSet ω :=
  ⟨ℝ, inferInstance, inferInstance, {0}, singleton_nonempty 0, isLocallyFiniteSet_singleton 0⟩

/-- Non-tautology witness: there exists a nontrivial bornological space carrying a subset that is
not locally finite. -/
theorem exists_not_isLocallyFiniteSet :
    ∃ (S : Type) (_ : Nontrivial S) (_ : Bornology S) (ω : Set S), ¬ IsLocallyFiniteSet ω := by
  refine ⟨ℝ, inferInstance, inferInstance, Icc 0 1, fun h ↦ ?_⟩
  have hfin : (Icc (0 : ℝ) 1 ∩ Icc 0 1).Finite := h (Metric.isBounded_Icc 0 1)
  rw [inter_self] at hfin
  exact (Icc_infinite (zero_lt_one : (0 : ℝ) < 1)) hfin

/-- The space `Ω(S)` of locally finite simple point configurations on a bornological space `S`,
represented as subsets `pts ⊆ S` whose intersection with every bounded set is finite. -/
@[ext]
structure PointConfig (S : Type*) [Bornology S] where
  /-- Underlying point subset of the configuration. -/
  pts : Set S
  /-- Local finiteness of the underlying point subset. -/
  isLocallyFinite : IsLocallyFiniteSet pts

namespace PointConfig

variable {S : Type*} [Bornology S]

/-- The underlying point set of `PointConfig.mk ω hω` is `ω`. -/
@[simp]
theorem pts_mk (ω : Set S) (hω : IsLocallyFiniteSet ω) : (mk ω hω).pts = ω := (rfl)

/-- Every point configuration has finite intersection with every bounded set `Λ`. -/
theorem finite_inter (ω : PointConfig S) {Λ : Set S} (hΛb : IsBounded Λ) :
    (ω.pts ∩ Λ).Finite :=
  ω.isLocallyFinite hΛb

/-- The empty point configuration `∅ ∈ Ω(S)`. -/
def empty : PointConfig S := ⟨∅, isLocallyFiniteSet_empty S⟩

/-- Defining equation for `PointConfig.empty`. -/
theorem empty_def : (empty : PointConfig S) = ⟨∅, isLocallyFiniteSet_empty S⟩ := (rfl)

/-- The underlying point set of `PointConfig.empty` is `∅`. -/
@[simp, grind =]
theorem pts_empty : (empty : PointConfig S).pts = ∅ := (rfl)

/-- `PointConfig S` is inhabited by `PointConfig.empty`. -/
instance instInhabited : Inhabited (PointConfig S) := ⟨empty⟩

/-- Single-point configuration `{x} ∈ Ω(S)`. -/
def singleton (x : S) : PointConfig S := ⟨{x}, isLocallyFiniteSet_singleton x⟩

/-- Defining equation for `PointConfig.singleton`. -/
theorem singleton_def (x : S) : singleton x = ⟨{x}, isLocallyFiniteSet_singleton x⟩ := (rfl)

/-- The underlying point set of `PointConfig.singleton x` is `{x}`. -/
@[simp, grind =]
theorem pts_singleton (x : S) : (singleton x).pts = {x} := (rfl)

/-- Point insertion `ω ∪ {x} ∈ Ω(S)`. -/
def insertPt (x : S) (ω : PointConfig S) : PointConfig S :=
  ⟨insert x ω.pts, ω.isLocallyFinite.insert x⟩

/-- Defining equation for `PointConfig.insertPt`. -/
theorem insertPt_def (x : S) (ω : PointConfig S) :
    insertPt x ω = ⟨insert x ω.pts, ω.isLocallyFinite.insert x⟩ := (rfl)

/-- The underlying point set of `insertPt x ω` is `insert x ω.pts`. -/
@[simp, grind =]
theorem pts_insertPt (x : S) (ω : PointConfig S) : (insertPt x ω).pts = insert x ω.pts := (rfl)

/-- Inserting `x` into the empty configuration produces `singleton x`. -/
@[simp, grind =]
theorem insertPt_empty (x : S) : insertPt x empty = singleton x := by
  ext; simp

/-- Inserting the same point `x` twice is idempotent. -/
@[simp, grind =]
theorem insertPt_idem (x : S) (ω : PointConfig S) :
    insertPt x (insertPt x ω) = insertPt x ω := by
  ext; simp

/-- Inserting a point `x` already belonging to `ω.pts` leaves `ω` unchanged. -/
theorem insertPt_of_mem {x : S} {ω : PointConfig S} (hx : x ∈ ω.pts) :
    insertPt x ω = ω := by
  ext; simp [insert_eq_of_mem hx]

/-- Single-point deletion `ω \ {x} ∈ Ω(S)`. -/
def erasePt (x : S) (ω : PointConfig S) : PointConfig S :=
  ⟨ω.pts \ {x}, ω.isLocallyFinite.sdiff {x}⟩

/-- Defining equation for `PointConfig.erasePt`. -/
theorem erasePt_def (x : S) (ω : PointConfig S) :
    erasePt x ω = ⟨ω.pts \ {x}, ω.isLocallyFinite.sdiff {x}⟩ := (rfl)

/-- The underlying point set of `erasePt x ω` is `ω.pts \ {x}`. -/
@[simp, grind =]
theorem pts_erasePt (x : S) (ω : PointConfig S) : (erasePt x ω).pts = ω.pts \ {x} := (rfl)

/-- Deleting a point from the empty configuration yields `empty`. -/
@[simp, grind =]
theorem erasePt_empty (x : S) : erasePt x (empty : PointConfig S) = empty := by
  ext; simp

/-- Deleting the same point `x` twice is idempotent. -/
@[simp, grind =]
theorem erasePt_idem (x : S) (ω : PointConfig S) :
    erasePt x (erasePt x ω) = erasePt x ω := by
  ext; simp

/-- Deleting a point `x ∉ ω.pts` leaves `ω` unchanged. -/
theorem erasePt_of_notMem {x : S} {ω : PointConfig S} (hx : x ∉ ω.pts) :
    erasePt x ω = ω := by
  ext y
  simp only [pts_erasePt, Set.mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]
  rintro hy rfl; exact hx hy

/-- Deleting and re-inserting a point `x ∈ ω.pts` recovers `ω`. -/
theorem insertPt_erasePt_of_mem {x : S} {ω : PointConfig S} (hx : x ∈ ω.pts) :
    insertPt x (erasePt x ω) = ω := by
  ext; simp [insert_eq_of_mem hx]

/-- Inserting and then deleting a point `x ∉ ω.pts` recovers `ω`. -/
theorem erasePt_insertPt_of_notMem {x : S} {ω : PointConfig S} (hx : x ∉ ω.pts) :
    erasePt x (insertPt x ω) = ω := by
  ext y
  simp only [pts_erasePt, pts_insertPt, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun hy ↦ ⟨Or.inr hy, fun h ↦ hx (h ▸ hy)⟩⟩

/-- Point-set deletion `ω \ s ∈ Ω(S)` for an arbitrary subset `s ⊆ S`. -/
def eraseSet (s : Set S) (ω : PointConfig S) : PointConfig S :=
  ⟨ω.pts \ s, ω.isLocallyFinite.sdiff s⟩

/-- Defining equation for `PointConfig.eraseSet`. -/
theorem eraseSet_def (s : Set S) (ω : PointConfig S) :
    eraseSet s ω = ⟨ω.pts \ s, ω.isLocallyFinite.sdiff s⟩ := (rfl)

/-- The underlying point set of `eraseSet s ω` is `ω.pts \ s`. -/
@[simp, grind =]
theorem pts_eraseSet (s : Set S) (ω : PointConfig S) : (eraseSet s ω).pts = ω.pts \ s := (rfl)

/-- Deleting the empty set leaves any configuration unchanged. -/
@[simp, grind =]
theorem eraseSet_empty_set (ω : PointConfig S) : eraseSet ∅ ω = ω := by
  ext; simp

/-- Deleting any subset from the empty configuration yields `empty`. -/
@[simp, grind =]
theorem eraseSet_empty_config (s : Set S) : eraseSet s (empty : PointConfig S) = empty := by
  ext; simp

/-- Deleting a singleton set `{x}` agrees with `erasePt x`. -/
@[simp, grind =]
theorem eraseSet_singleton (x : S) (ω : PointConfig S) :
    eraseSet {x} ω = erasePt x ω := (rfl)

/-- Iterated set deletion `eraseSet s₂ (eraseSet s₁ ω)` equals `eraseSet (s₁ ∪ s₂) ω`. -/
theorem eraseSet_eraseSet (s₁ s₂ : Set S) (ω : PointConfig S) :
    eraseSet s₂ (eraseSet s₁ ω) = eraseSet (s₁ ∪ s₂) ω := by
  ext; simp [sdiff_sdiff_left]

/-- Union `ω₁ ∪ ω₂ ∈ Ω(S)` of two locally finite configurations. -/
def union (ω₁ ω₂ : PointConfig S) : PointConfig S :=
  ⟨ω₁.pts ∪ ω₂.pts, ω₁.isLocallyFinite.union ω₂.isLocallyFinite⟩

/-- Defining equation for `PointConfig.union`. -/
theorem union_def (ω₁ ω₂ : PointConfig S) :
    ω₁.union ω₂ = ⟨ω₁.pts ∪ ω₂.pts, ω₁.isLocallyFinite.union ω₂.isLocallyFinite⟩ := (rfl)

/-- The underlying point set of `ω₁.union ω₂` is `ω₁.pts ∪ ω₂.pts`. -/
@[simp, grind =]
theorem pts_union (ω₁ ω₂ : PointConfig S) : (ω₁.union ω₂).pts = ω₁.pts ∪ ω₂.pts := (rfl)

/-- `PointConfig.empty` is a left identity for `PointConfig.union`. -/
@[simp, grind =]
theorem empty_union (ω : PointConfig S) : empty.union ω = ω := by
  ext; simp

/-- `PointConfig.empty` is a right identity for `PointConfig.union`. -/
@[simp, grind =]
theorem union_empty (ω : PointConfig S) : ω.union empty = ω := by
  ext; simp

/-- Configuration union is commutative. -/
theorem union_comm (ω₁ ω₂ : PointConfig S) : ω₁.union ω₂ = ω₂.union ω₁ := by
  ext; simp [Set.union_comm]

/-- Configuration union is associative. -/
theorem union_assoc (ω₁ ω₂ ω₃ : PointConfig S) :
    (ω₁.union ω₂).union ω₃ = ω₁.union (ω₂.union ω₃) := by
  ext; simp [Set.union_assoc]

/-- Restriction `ω_Λ = ω ∩ Λ ∈ Ω(S)` of a configuration `ω` to a subset `Λ ⊆ S`. -/
def window (Λ : Set S) (ω : PointConfig S) : PointConfig S :=
  ⟨ω.pts ∩ Λ, ω.isLocallyFinite.inter_left Λ⟩

/-- Defining equation for `PointConfig.window`. -/
theorem window_def (Λ : Set S) (ω : PointConfig S) :
    ω.window Λ = ⟨ω.pts ∩ Λ, ω.isLocallyFinite.inter_left Λ⟩ := (rfl)

/-- The underlying point set of `ω.window Λ` is `ω.pts ∩ Λ`. -/
@[simp, grind =]
theorem pts_window (Λ : Set S) (ω : PointConfig S) : (ω.window Λ).pts = ω.pts ∩ Λ := (rfl)

/-- Restricting the empty configuration to any window yields `empty`. -/
@[simp, grind =]
theorem empty_window (Λ : Set S) : (empty : PointConfig S).window Λ = empty := by
  ext; simp

/-- Restricting any configuration to the empty window yields `empty`. -/
@[simp, grind =]
theorem window_empty (ω : PointConfig S) : ω.window ∅ = empty := by
  ext; simp

/-- Restricting any configuration to `univ` leaves it unchanged. -/
@[simp, grind =]
theorem window_univ (ω : PointConfig S) : ω.window univ = ω := by
  ext; simp

/-- Iterated window restriction `(ω.window Λ₁).window Λ₂` equals `ω.window (Λ₁ ∩ Λ₂)`. -/
@[simp, grind =]
theorem window_window (Λ₁ Λ₂ : Set S) (ω : PointConfig S) :
    (ω.window Λ₁).window Λ₂ = ω.window (Λ₁ ∩ Λ₂) := by
  ext; simp [inter_assoc]

/-- Interior–exterior window concatenation `ω_Λ γ_{Λᶜ} = (ω ∩ Λ) ∪ (γ ∩ Λᶜ) ∈ Ω(S)`. -/
def concat (Λ : Set S) (ω γ : PointConfig S) : PointConfig S :=
  (ω.window Λ).union (γ.window Λᶜ)

/-- Defining equation for `PointConfig.concat`. -/
theorem concat_def (Λ : Set S) (ω γ : PointConfig S) :
    concat Λ ω γ = (ω.window Λ).union (γ.window Λᶜ) := (rfl)

/-- The underlying point set of `concat Λ ω γ` is `(ω.pts ∩ Λ) ∪ (γ.pts ∩ Λᶜ)`. -/
@[simp, grind =]
theorem pts_concat (Λ : Set S) (ω γ : PointConfig S) :
    (concat Λ ω γ).pts = (ω.pts ∩ Λ) ∪ (γ.pts ∩ Λᶜ) := (rfl)

/-- Concatenation along the empty window returns the exterior configuration `γ`. -/
@[simp, grind =]
theorem concat_empty_window (ω γ : PointConfig S) : concat ∅ ω γ = γ := by
  ext; simp

/-- Concatenation along `univ` returns the interior configuration `ω`. -/
@[simp, grind =]
theorem concat_univ_window (ω γ : PointConfig S) : concat univ ω γ = ω := by
  ext; simp

/-- Concatenating a configuration with itself along any window `Λ` recovers `ω`. -/
@[simp, grind =]
theorem concat_self (Λ : Set S) (ω : PointConfig S) : concat Λ ω ω = ω := by
  ext x
  by_cases hx : x ∈ Λ
  · exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ Or.inl ⟨h, hx⟩⟩
  · exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ Or.inr ⟨h, hx⟩⟩

/-- Restricting `concat Λ ω γ` to `Λ` recovers `ω.window Λ`. -/
@[simp, grind =]
theorem window_concat_self (Λ : Set S) (ω γ : PointConfig S) :
    (concat Λ ω γ).window Λ = ω.window Λ := by
  ext x; by_cases hx : x ∈ Λ <;> simp [hx]

/-- Restricting `concat Λ ω γ` to `Λᶜ` recovers `γ.window Λᶜ`. -/
@[simp, grind =]
theorem window_compl_concat_self (Λ : Set S) (ω γ : PointConfig S) :
    (concat Λ ω γ).window Λᶜ = γ.window Λᶜ := by
  ext x; by_cases hx : x ∈ Λ <;> simp [hx]

/-- Pre-restricting the interior argument of `concat Λ` to `Λ` is redundant. -/
@[simp, grind =]
theorem concat_window_left (Λ : Set S) (ω γ : PointConfig S) :
    concat Λ (ω.window Λ) γ = concat Λ ω γ := by
  ext; simp

/-- Pre-restricting the exterior argument of `concat Λ` to `Λᶜ` is redundant. -/
@[simp, grind =]
theorem concat_window_compl_right (Λ : Set S) (ω γ : PointConfig S) :
    concat Λ ω (γ.window Λᶜ) = concat Λ ω γ := by
  ext; simp

/-- Finite additivity of local configuration counts over a finite family of bounded sets whose
intersections with `ω.pts` are pairwise disjoint. -/
theorem ncard_biUnion_inter {ι : Type*} (ω : PointConfig S) {t : Finset ι} {B : ι → Set S}
    (hdisj : (t : Set ι).PairwiseDisjoint fun i ↦ ω.pts ∩ B i)
    (hBb : ∀ i ∈ t, IsBounded (B i)) :
    (⋃ i ∈ t, ω.pts ∩ B i).ncard = ∑ i ∈ t, (ω.pts ∩ B i).ncard :=
  (t.finite_toSet.ncard_biUnion (fun i hi ↦ ω.finite_inter (hBb i hi)) hdisj).trans
    (finsum_mem_coe_finset _ t)

end PointConfig

/-! ### Ordered distinct `m`-tuples and coordinate peeling -/

/-- The set `ξ^{(m)}_≠` of ordered `m`-tuples `x : Fin m → S` with pairwise distinct coordinates
all belonging to `ξ ⊆ S`. -/
def distinctTuples {S : Type*} (m : ℕ) (ξ : Set S) : Set (Fin m → S) :=
  {x : Fin m → S | Function.Injective x ∧ range x ⊆ ξ}

/-- Membership characterization for `distinctTuples m ξ`: injectivity and range containment in
`ξ`. -/
@[simp, grind =]
theorem mem_distinctTuples_iff {S : Type*} {m : ℕ} {ξ : Set S} {x : Fin m → S} :
    x ∈ distinctTuples m ξ ↔ Function.Injective x ∧ range x ⊆ ξ :=
  Iff.rfl

/-- For `m = 0`, `distinctTuples 0 ξ` is the singleton `{Fin.elim0}`. -/
@[simp, grind =]
theorem distinctTuples_zero {S : Type*} (ξ : Set S) :
    distinctTuples 0 ξ = {Fin.elim0} := by
  ext x
  simp only [mem_distinctTuples_iff, mem_singleton_iff]
  exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i,
    fun h ↦ ⟨fun i ↦ Fin.elim0 i, by rintro _ ⟨i, _⟩; exact Fin.elim0 i⟩⟩

/-- For positive tuple length `m + 1`, `distinctTuples (m + 1) ∅` is empty. -/
@[simp, grind =]
theorem distinctTuples_succ_empty {S : Type*} (m : ℕ) :
    distinctTuples (m + 1) (∅ : Set S) = ∅ := by
  ext x
  simp only [mem_distinctTuples_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ hsub
  exact hsub ⟨0, rfl⟩

/-- Monotonicity of `distinctTuples m` under inclusion of the ambient point set `ξ`. -/
theorem distinctTuples_mono {S : Type*} (m : ℕ) {ξ₁ ξ₂ : Set S} (h : ξ₁ ⊆ ξ₂) :
    distinctTuples m ξ₁ ⊆ distinctTuples m ξ₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans h⟩

/-- If `ξ` is finite, then `distinctTuples m ξ` is finite for every `m : ℕ`. -/
theorem finite_distinctTuples {S : Type*} (m : ℕ) {ξ : Set S} (hξ : ξ.Finite) :
    (distinctTuples m ξ).Finite := by
  have : Finite ξ := hξ
  let f : (Fin m → ξ) → (Fin m → S) := fun u i ↦ (u i).val
  refine (Set.finite_range f).subset fun x hx ↦ ?_
  exact ⟨fun i ↦ ⟨x i, hx.2 ⟨i, rfl⟩⟩, rfl⟩

/-- Canonical equivalence between `distinctTuples 1 ξ` and the subtype `ξ`. -/
def distinctTuplesOneEquiv {S : Type*} (ξ : Set S) : distinctTuples 1 ξ ≃ ξ where
  toFun u := ⟨u.val 0, u.property.2 ⟨0, rfl⟩⟩
  invFun x := ⟨fun _ ↦ x.val, fun i j _ ↦ Subsingleton.elim i j,
    by rintro _ ⟨_, rfl⟩; exact x.property⟩
  left_inv u := Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
  right_inv _ := (rfl)

/-- Coercion of `distinctTuplesOneEquiv ξ u` to `S` evaluates `u` at `0 : Fin 1`. -/
@[simp, grind =]
theorem coe_distinctTuplesOneEquiv_apply {S : Type*} (ξ : Set S) (u : distinctTuples 1 ξ) :
    (distinctTuplesOneEquiv ξ u : S) = u.val 0 := (rfl)

/-- Coercion of `(distinctTuplesOneEquiv ξ).symm x` at any index `i : Fin 1` equals `x.1`. -/
@[simp, grind =]
theorem coe_distinctTuplesOneEquiv_symm_apply {S : Type*} (ξ : Set S) (x : ξ) (i : Fin 1) :
    (((distinctTuplesOneEquiv ξ).symm x).val i : S) = x.val := (rfl)

/-- Non-vacuity witness for `distinctTuples` of order `2` on a nontrivial type. -/
theorem exists_mem_distinctTuples_two :
    ∃ (S : Type) (_ : Nontrivial S) (ξ : Set S) (x : Fin 2 → S),
      ξ.Finite ∧ x ∈ distinctTuples 2 ξ := by
  refine ⟨ℝ, inferInstance, {0, 1}, ![0, 1], (finite_singleton (1 : ℝ)).insert 0, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rintro z ⟨i, rfl⟩
    fin_cases i <;> simp

/-- Non-tautology witness: a constant pair in a nonempty set does not belong to
`distinctTuples 2 ξ`. -/
theorem exists_not_mem_distinctTuples_two :
    ∃ (S : Type) (_ : Nontrivial S) (ξ : Set S) (x : Fin 2 → S),
      range x ⊆ ξ ∧ x ∉ distinctTuples 2 ξ := by
  refine ⟨ℝ, inferInstance, {0}, fun _ ↦ 0, ?_, ?_⟩
  · rintro _ ⟨_, rfl⟩; exact mem_singleton 0
  · intro ⟨hinj, _⟩
    exact absurd (hinj (rfl : (0 : ℝ) = 0)) (by decide : (0 : Fin 2) ≠ 1)

/-- Last-coordinate peeling identity for sums over `distinctTuples (m + 1) ω.pts` with residual
configuration `ω.eraseSet (range z)`. -/
theorem tsum_distinctTuples_succ_eq {S : Type*} [Bornology S] {m : ℕ} (ω : PointConfig S)
    (Φ : (Fin (m + 1) → S) → PointConfig S → ℝ≥0∞) :
    (∑' z : distinctTuples (m + 1) ω.pts, Φ z.val (ω.eraseSet (range z.val))) =
      ∑' y : ω.pts, ∑' x : distinctTuples m (ω.erasePt y.val).pts,
        Φ (Fin.snoc x.val y.val) ((ω.erasePt y.val).eraseSet (range x.val)) := by
  rw [← tsum_sigma]
  let f_sig : (Σ y : ω.pts, distinctTuples m (ω.erasePt y.val).pts) →
      distinctTuples (m + 1) ω.pts := fun ⟨y, x⟩ ↦
    ⟨Fin.snoc x.val y.val,
      ⟨fun i j hij ↦ by
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · simp only [Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (x.property.1 hij)
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact False.elim ((x.property.2 ⟨i', rfl⟩).2 hij)
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact False.elim ((x.property.2 ⟨j', rfl⟩).2 hij.symm)
        · rfl,
       by
        rintro z ⟨j, rfl⟩
        rcases Fin.eq_castSucc_or_eq_last j with ⟨i', rfl⟩ | rfl
        · simp only [Fin.snoc_castSucc]; exact (x.property.2 ⟨i', rfl⟩).1
        · simp only [Fin.snoc_last]; exact y.property⟩⟩
  have hf_bij : Function.Bijective f_sig := by
    refine ⟨?_, ?_⟩
    · rintro ⟨y₁, x₁⟩ ⟨y₂, x₂⟩ heq
      have hfn : Fin.snoc (α := fun _ ↦ S) x₁.val y₁.val = Fin.snoc (α :=
        fun _ ↦ S) x₂.val y₂.val :=
        congrArg Subtype.val heq
      have hy : y₁ = y₂ := Subtype.ext (by
        have hl := congrFun hfn (Fin.last m)
        rwa [Fin.snoc_last, Fin.snoc_last] at hl)
      subst hy
      congr 1
      apply Subtype.ext; ext i
      have hc := congrFun hfn i.castSucc
      rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at hc
    · intro ⟨z, hz_inj, hz_sub⟩
      refine ⟨⟨⟨z (Fin.last m), hz_sub ⟨Fin.last m, rfl⟩⟩,
        ⟨Fin.init z, ⟨fun i₁ i₂ h ↦ Fin.castSucc_inj.mp (hz_inj h), by
          rintro w ⟨i, rfl⟩
          exact ⟨hz_sub ⟨i.castSucc, rfl⟩,
            fun hw ↦ Fin.castSucc_ne_last i (hz_inj hw)⟩⟩⟩⟩, ?_⟩
      apply Subtype.ext; ext j
      change Fin.snoc (α := fun _ ↦ S) (Fin.init z) (z (Fin.last m)) j = z j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · simp [Fin.init, Fin.snoc_castSucc]
      · simp [Fin.snoc_last]
  rw [← (Equiv.ofBijective f_sig hf_bij).tsum_eq]
  refine tsum_congr fun ⟨y, x⟩ ↦ ?_
  have her_eq : ω.eraseSet (range (Equiv.ofBijective f_sig hf_bij ⟨y, x⟩).val) =
      (ω.erasePt y.val).eraseSet (range x.val) := by
    ext z
    simp only [PointConfig.pts_eraseSet, PointConfig.pts_erasePt, Set.mem_sdiff, mem_range,
      mem_singleton_iff]
    constructor
    · rintro ⟨hzω, hnot⟩
      exact ⟨⟨hzω, fun hzy ↦ hnot ⟨Fin.last m, by
          change Fin.snoc (α := fun _ ↦ S) x.val y.val (Fin.last m) = z
          simp [Fin.snoc_last, hzy]⟩⟩,
        fun ⟨i, hi⟩ ↦ hnot ⟨i.castSucc, by
          change Fin.snoc (α := fun _ ↦ S) x.val y.val i.castSucc = z
          simp [Fin.snoc_castSucc, hi]⟩⟩
    · rintro ⟨⟨hzω, hzy⟩, hnot_i⟩
      refine ⟨hzω, fun ⟨j, hj⟩ ↦ ?_⟩
      change Fin.snoc (α := fun _ ↦ S) x.val y.val j = z at hj
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc] at hj; exact hnot_i ⟨i, hj⟩
      · rw [Fin.snoc_last] at hj; exact hzy hj.symm
  rw [her_eq]
  rfl

end LocallyFiniteConfigurations

end ProbabilityTheory
