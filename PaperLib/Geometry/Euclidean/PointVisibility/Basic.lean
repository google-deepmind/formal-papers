module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Point-Set Visibility, Islands, Convex Holes, and Collinear Subsets

Universe-polymorphic discrete-geometry primitives for finite point configurations `P : Finset E` in
a real vector space `E`, built on `Mathlib`'s `IsVisible`, `convexHull`, `ConvexIndependent`, and
`Collinear`:

* **Pointwise and pairwise visibility**: `EuclideanGeometry.AreVisibleIn` (defined via
  `IsVisible ℝ (P : Set E) p q`), `EuclideanGeometry.IsPairwiseVisibleIn`, open and closed
  segment characterizations, closest-blocker existence on normed spaces, and collinear-triple
  obstructions.
* **Islands in point sets**: `EuclideanGeometry.IsIslandIn` (`\mathrm{conv}(S) \cap P = S`),
  transitivity, ambient restriction, and lifting of pairwise visibility from islands.
* **Convex position and `k`-holes**: `EuclideanGeometry.IsInConvexPosition` and
  `EuclideanGeometry.IsKHoleIn`, proving that every island in convex position (and hence every
  `k`-hole) is pairwise visible in the ambient point set.
* **Collinear subsets and visibility neighborhoods**: `EuclideanGeometry.HasCollinearSubset`,
  self-visibility of point sets with no three collinear points, and open/closed visibility
  neighborhoods `EuclideanGeometry.visibleNeighborhood` and
  `EuclideanGeometry.closedVisibleNeighborhood`.

## Main declarations

* `EuclideanGeometry.AreVisibleIn`, `EuclideanGeometry.exists_mem_segment_areVisibleIn`.
* `EuclideanGeometry.IsPairwiseVisibleIn`,
  `EuclideanGeometry.IsPairwiseVisibleIn.not_collinear_triple_subset`,
  `EuclideanGeometry.IsPairwiseVisibleIn.card_inter_triple_le_two`.
* `EuclideanGeometry.IsIslandIn`, `EuclideanGeometry.IsIslandIn.trans`,
  `EuclideanGeometry.IsIslandIn.isPairwiseVisibleIn_of_isPairwiseVisibleIn`.
* `EuclideanGeometry.IsInConvexPosition`, `EuclideanGeometry.IsKHoleIn`,
  `EuclideanGeometry.IsKHoleIn.isPairwiseVisibleIn`.
* `EuclideanGeometry.HasCollinearSubset`,
  `EuclideanGeometry.isPairwiseVisibleIn_self_of_not_hasCollinearSubset_three`.
* `EuclideanGeometry.visibleNeighborhood`, `EuclideanGeometry.closedVisibleNeighborhood`.

## References

* Sophie Leuchtner, Carlos M. Nicolas, Andrew Suk, *A note on visible islands*, arXiv:2109.00022
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Mutual visibility in a finite point set -/

/-- Two points `p` and `q` in a finite point set `P` are visible in `P` if both belong to `P` and
`p` sees `q` through `(P : Set E)` in the sense of `IsVisible ℝ (P : Set E) p q` (no point of `P`
lies strictly between `p` and `q`). -/
def AreVisibleIn (P : Finset E) (p q : E) : Prop :=
  p ∈ P ∧ q ∈ P ∧ IsVisible ℝ (P : Set E) p q

theorem areVisibleIn_def (P : Finset E) (p q : E) :
    AreVisibleIn P p q ↔ p ∈ P ∧ q ∈ P ∧ IsVisible ℝ (P : Set E) p q := by
  rfl

@[grind =]
theorem areVisibleIn_iff {P : Finset E} {p q : E} :
    AreVisibleIn P p q ↔ p ∈ P ∧ q ∈ P ∧ IsVisible ℝ (P : Set E) p q := by
  rfl

/-- First-endpoint membership projection of `AreVisibleIn`. -/
theorem AreVisibleIn.left_mem {P : Finset E} {p q : E} (h : AreVisibleIn P p q) : p ∈ P := by
  exact h.1

/-- Second-endpoint membership projection of `AreVisibleIn`. -/
theorem AreVisibleIn.right_mem {P : Finset E} {p q : E} (h : AreVisibleIn P p q) : q ∈ P := by
  exact h.2.1

/-- Underlying `IsVisible` projection of `AreVisibleIn`. -/
theorem AreVisibleIn.isVisible {P : Finset E} {p q : E} (h : AreVisibleIn P p q) :
    IsVisible ℝ (P : Set E) p q := by
  exact h.2.2

/-- Every point of `P` is visible to itself in `P`. -/
theorem areVisibleIn_self {P : Finset E} {p : E} (hp : p ∈ P) : AreVisibleIn P p p :=
  ⟨hp, hp, IsVisible.rfl⟩

@[simp]
theorem areVisibleIn_self_iff {P : Finset E} {p : E} : AreVisibleIn P p p ↔ p ∈ P :=
  ⟨fun h ↦ h.1, areVisibleIn_self⟩

/-- Distinct points `p ≠ q` are visible in `P` if and only if both lie in `P` and
`openSegment ℝ p q` is disjoint from `P`. -/
theorem areVisibleIn_iff_of_ne {P : Finset E} {p q : E} (hpq : p ≠ q) :
    AreVisibleIn P p q ↔ p ∈ P ∧ q ∈ P ∧ Disjoint (openSegment ℝ p q) (P : Set E) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [isVisible_iff_lineMap hpq, openSegment_eq_image_lineMap, Set.disjoint_left]
  constructor
  · rintro h _ ⟨δ, hδ, rfl⟩ hrP
    exact h δ hδ hrP
  · intro h δ hδ hrP
    exact h ⟨δ, hδ, rfl⟩ hrP

/-- Open-segment characterization of `AreVisibleIn`. -/
theorem areVisibleIn_iff_openSegment {P : Finset E} {p q : E} :
    AreVisibleIn P p q ↔
      p ∈ P ∧ q ∈ P ∧ (p = q ∨ Disjoint (openSegment ℝ p q) (P : Set E)) := by
  by_cases hpq : p = q
  · subst hpq
    simp [AreVisibleIn]
  · simp [areVisibleIn_iff_of_ne hpq, hpq]

/-- Pointwise open-segment characterization of visibility in `P`. -/
theorem areVisibleIn_iff_forall_notMem_openSegment {P : Finset E} {p q : E} :
    AreVisibleIn P p q ↔
      p ∈ P ∧ q ∈ P ∧ ∀ r ∈ P, r ≠ p → r ≠ q → r ∉ openSegment ℝ p q := by
  rw [areVisibleIn_iff_openSegment]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h r hr hrp _ hrseg ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | hdisj
    · rw [openSegment_same, Set.mem_singleton_iff] at hrseg
      exact hrp hrseg
    · exact Set.disjoint_left.mp hdisj hrseg hr
  · by_cases hpq : p = q
    · exact Or.inl hpq
    · refine Or.inr (Set.disjoint_left.mpr fun r hrseg hrP ↦ ?_)
      have hrp : r ≠ p := by
        rintro rfl
        exact hpq (left_mem_openSegment_iff.mp hrseg)
      have hrq : r ≠ q := by
        rintro rfl
        exact hpq (right_mem_openSegment_iff.mp hrseg)
      exact h r hrP hrp hrq hrseg

/-- Closed-segment characterization of visibility in `P`. -/
theorem areVisibleIn_iff_forall_notMem_segment {P : Finset E} {p q : E} :
    AreVisibleIn P p q ↔
      p ∈ P ∧ q ∈ P ∧ ∀ r ∈ P, r ≠ p → r ≠ q → r ∉ segment ℝ p q := by
  rw [areVisibleIn_iff_forall_notMem_openSegment]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h r hr hrp hrq hrseg ↦
      h r hr hrp hrq (mem_openSegment_of_ne_left_right hrp.symm hrq.symm hrseg),
     fun h r hr hrp hrq hrseg ↦
      h r hr hrp hrq (openSegment_subset_segment ℝ p q hrseg)⟩

/-- Segment-intersection characterization of visibility in `P`. -/
theorem areVisibleIn_iff_segment_inter_eq {P : Finset E} {p q : E} :
    AreVisibleIn P p q ↔
      p ∈ P ∧ q ∈ P ∧ segment ℝ p q ∩ (P : Set E) = {p, q} := by
  rw [areVisibleIn_iff_forall_notMem_segment]
  refine and_congr_right fun hp ↦ and_congr_right fun hq ↦
    ⟨fun h ↦ ?_, fun h r hr hrp hrq hrs ↦ ?_⟩
  · apply Set.Subset.antisymm
    · rintro r ⟨hrs, hrP⟩
      by_contra hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      exact h r hrP hne.1 hne.2 hrs
    · rintro r (rfl | rfl)
      · exact ⟨left_mem_segment ℝ r q, hp⟩
      · exact ⟨right_mem_segment ℝ p r, hq⟩
  · have hmem : r ∈ ({p, q} : Set E) := h ▸ ⟨hrs, hr⟩
    rcases hmem with rfl | rfl
    · exact hrp rfl
    · exact hrq rfl

/-- Visibility in `P` is symmetric. -/
theorem AreVisibleIn.symm {P : Finset E} {p q : E} (h : AreVisibleIn P p q) :
    AreVisibleIn P q p :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem areVisibleIn_comm {P : Finset E} {p q : E} :
    AreVisibleIn P p q ↔ AreVisibleIn P q p :=
  ⟨AreVisibleIn.symm, AreVisibleIn.symm⟩

/-- Visibility is preserved when shrinking the ambient point set while retaining both endpoints. -/
theorem AreVisibleIn.mono {P P' : Finset E} {p q : E} (h : AreVisibleIn P p q)
    (hsub : P' ⊆ P) (hp : p ∈ P') (hq : q ∈ P') : AreVisibleIn P' p q :=
  ⟨hp, hq, h.2.2.mono (Finset.coe_subset.mpr hsub)⟩

/-! ### Pairwise visible subsets -/

/-- A subset `S` of a finite point set `P` is pairwise visible in `P` if `S ⊆ P` and every pair of
points in `S` satisfies `IsVisible ℝ (P : Set E)`. -/
def IsPairwiseVisibleIn (P S : Finset E) : Prop :=
  S ⊆ P ∧ ∀ p ∈ S, ∀ q ∈ S, IsVisible ℝ (P : Set E) p q

theorem isPairwiseVisibleIn_def (P S : Finset E) :
    IsPairwiseVisibleIn P S ↔ S ⊆ P ∧ ∀ p ∈ S, ∀ q ∈ S, IsVisible ℝ (P : Set E) p q := by
  rfl

@[grind =]
theorem isPairwiseVisibleIn_iff {P S : Finset E} :
    IsPairwiseVisibleIn P S ↔ S ⊆ P ∧ ∀ p ∈ S, ∀ q ∈ S, IsVisible ℝ (P : Set E) p q := by
  rfl

/-- Ambient-subset projection of `IsPairwiseVisibleIn`. -/
theorem IsPairwiseVisibleIn.subset_ambient {P S : Finset E} (h : IsPairwiseVisibleIn P S) :
    S ⊆ P := by
  exact h.1

/-- Characterization of `IsPairwiseVisibleIn` via `AreVisibleIn` on all pairs in `S`. -/
theorem isPairwiseVisibleIn_iff_forall_areVisibleIn {P S : Finset E} :
    IsPairwiseVisibleIn P S ↔ S ⊆ P ∧ ∀ p ∈ S, ∀ q ∈ S, AreVisibleIn P p q := by
  refine and_congr_right fun hSP ↦
    ⟨fun h p hp q hq ↦ ⟨hSP hp, hSP hq, h p hp q hq⟩,
     fun h p hp q hq ↦ (h p hp q hq).2.2⟩

/-- Open-segment disjointness characterization of `IsPairwiseVisibleIn`. -/
theorem isPairwiseVisibleIn_iff_disjoint_openSegment {P S : Finset E} :
    IsPairwiseVisibleIn P S ↔
      S ⊆ P ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (openSegment ℝ p q) (P : Set E) := by
  rw [isPairwiseVisibleIn_iff_forall_areVisibleIn]
  refine and_congr_right fun hSP ↦ ⟨fun h p hp q hq hpq ↦ ?_, fun h p hp q hq ↦ ?_⟩
  · exact ((areVisibleIn_iff_of_ne hpq).mp (h p hp q hq)).2.2
  · by_cases hpq : p = q
    · subst hpq
      exact areVisibleIn_self (hSP hp)
    · exact (areVisibleIn_iff_of_ne hpq).mpr ⟨hSP hp, hSP hq, h p hp q hq hpq⟩

/-- Any two elements of a pairwise visible subset `S` of `P` are visible in `P`. -/
theorem IsPairwiseVisibleIn.areVisibleIn {P S : Finset E}
    (h : IsPairwiseVisibleIn P S) {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    AreVisibleIn P p q :=
  ⟨h.1 hp, h.1 hq, h.2 p hp q hq⟩

/-- Pairwise visibility is closed under taking subsets. -/
theorem IsPairwiseVisibleIn.subset {P S S' : Finset E}
    (h : IsPairwiseVisibleIn P S) (hsub : S' ⊆ S) : IsPairwiseVisibleIn P S' :=
  ⟨hsub.trans h.1, fun p hp q hq ↦ h.2 p (hsub hp) q (hsub hq)⟩

/-- Pairwise visibility persists when shrinking the ambient set `P` to `Q` containing `S`. -/
theorem IsPairwiseVisibleIn.mono_ambient {P Q S : Finset E}
    (h : IsPairwiseVisibleIn P S) (hSQ : S ⊆ Q) (hQP : Q ⊆ P) : IsPairwiseVisibleIn Q S :=
  ⟨hSQ, fun p hp q hq ↦ (h.2 p hp q hq).mono (Finset.coe_subset.mpr hQP)⟩

@[simp]
theorem isPairwiseVisibleIn_empty (P : Finset E) : IsPairwiseVisibleIn P ∅ :=
  ⟨Finset.empty_subset P, by simp⟩

@[simp]
theorem isPairwiseVisibleIn_singleton {P : Finset E} {p : E} :
    IsPairwiseVisibleIn P {p} ↔ p ∈ P := by
  simp [IsPairwiseVisibleIn]

/-- Any subset `S ⊆ P` of cardinality at most `1` is pairwise visible in `P`. -/
theorem isPairwiseVisibleIn_of_card_le_one {P S : Finset E}
    (hSP : S ⊆ P) (hcard : S.card ≤ 1) : IsPairwiseVisibleIn P S := by
  refine ⟨hSP, fun p hp q hq ↦ ?_⟩
  obtain rfl : p = q := Finset.card_le_one.mp hcard p hp q hq
  exact IsVisible.rfl

/-- Two points `{p, q}` form a pairwise visible subset of `P` if and only if
`AreVisibleIn P p q`. -/
theorem isPairwiseVisibleIn_pair_iff {P : Finset E} [DecidableEq E] {p q : E} :
    IsPairwiseVisibleIn P {p, q} ↔ AreVisibleIn P p q := by
  rw [isPairwiseVisibleIn_iff_forall_areVisibleIn]
  constructor
  · intro ⟨_, hall⟩
    exact hall p (by simp) q (by simp)
  · intro h
    refine ⟨Finset.insert_subset_iff.mpr ⟨h.1, Finset.singleton_subset_iff.mpr h.2.1⟩, ?_⟩
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact areVisibleIn_self h.1
    · exact h
    · exact h.symm
    · exact areVisibleIn_self h.2.1

/-- Adding a point `p ∈ P` to a pairwise visible subset `S` preserves pairwise visibility if and
only if `p` is visible in `P` to every point of `S`. -/
theorem isPairwiseVisibleIn_insert_iff {P S : Finset E} [DecidableEq E] {p : E} :
    IsPairwiseVisibleIn P (insert p S) ↔
      p ∈ P ∧ IsPairwiseVisibleIn P S ∧ ∀ q ∈ S, AreVisibleIn P p q := by
  rw [isPairwiseVisibleIn_iff_forall_areVisibleIn, isPairwiseVisibleIn_iff_forall_areVisibleIn]
  constructor
  · intro ⟨hsub, hall⟩
    have hp : p ∈ P := hsub (Finset.mem_insert_self p S)
    refine ⟨hp, ⟨(Finset.subset_insert p S).trans hsub, fun a ha b hb ↦
      hall a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)⟩,
      fun q hq ↦ hall p (Finset.mem_insert_self p S) q (Finset.mem_insert_of_mem hq)⟩
  · intro ⟨hp, ⟨hSP, hS⟩, hpS⟩
    refine ⟨Finset.insert_subset hp hSP, fun a ha b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haS <;>
      rcases Finset.mem_insert.mp hb with rfl | hbS
    · exact areVisibleIn_self hp
    · exact hpS b hbS
    · exact (hpS a haS).symm
    · exact hS a haS b hbS

/-- If `u` lies strictly between `q` and `v` (`u ∈ openSegment ℝ q v`) and `u ∈ P`, then no
pairwise visible subset `S` of `P` can contain all three of `q`, `u`, and `v`. -/
theorem IsPairwiseVisibleIn.not_triple_subset_of_mem_openSegment
    {P S : Finset E} (hS : IsPairwiseVisibleIn P S) {q u v : E}
    (huP : u ∈ P) (hqv : q ≠ v) (hu : u ∈ openSegment ℝ q v) :
    ¬ ({q, u, v} : Set E) ⊆ (S : Set E) := by
  intro hsub
  have hdisj := (isPairwiseVisibleIn_iff_disjoint_openSegment.mp hS).2
    q (hsub (by simp)) v (hsub (by simp)) hqv
  exact Set.disjoint_left.mp hdisj hu huP

/-- If `{q, u, v}` are three pairwise distinct collinear points in `P`, then no pairwise visible
subset `S` of `P` contains `{q, u, v}`. -/
theorem IsPairwiseVisibleIn.not_collinear_triple_subset
    {P S : Finset E} (hS : IsPairwiseVisibleIn P S) {q u v : E}
    (hqP : q ∈ P) (huP : u ∈ P) (hvP : v ∈ P)
    (hqu : q ≠ u) (hqv : q ≠ v) (huv : u ≠ v)
    (hcol : Collinear ℝ ({q, u, v} : Set E)) :
    ¬ ({q, u, v} : Set E) ⊆ (S : Set E) := by
  intro hsub
  have hdisj := (isPairwiseVisibleIn_iff_disjoint_openSegment.mp hS).2
  have hqS : q ∈ S := hsub (by simp)
  have huS : u ∈ S := hsub (by simp)
  have hvS : v ∈ S := hsub (by simp)
  rcases hcol.wbtw_or_wbtw_or_wbtw with hw | hw | hw
  · exact Set.disjoint_left.mp (hdisj q hqS v hvS hqv)
      (mem_openSegment_of_ne_left_right hqu huv.symm hw.mem_segment) huP
  · exact Set.disjoint_left.mp (hdisj u huS q hqS hqu.symm)
      (mem_openSegment_of_ne_left_right huv hqv hw.mem_segment) hvP
  · exact Set.disjoint_left.mp (hdisj v hvS u huS huv.symm)
      (mem_openSegment_of_ne_left_right hqv.symm hqu.symm hw.mem_segment) hqP

/-- At most two members of a collinear triple `{q, u, v}` of distinct points in `P` can belong to
a pairwise visible subset `S` of `P`. -/
theorem IsPairwiseVisibleIn.card_inter_triple_le_two
    {P S : Finset E} [DecidableEq E] (hS : IsPairwiseVisibleIn P S) {q u v : E}
    (hqP : q ∈ P) (huP : u ∈ P) (hvP : v ∈ P)
    (hqu : q ≠ u) (hqv : q ≠ v) (huv : u ≠ v)
    (hcol : Collinear ℝ ({q, u, v} : Set E)) :
    (S ∩ ({q, u, v} : Finset E)).card ≤ 2 := by
  let T : Finset E := {q, u, v}
  change (S ∩ T).card ≤ 2
  have hTcard : T.card = 3 := by simp [T, hqu, hqv, huv]
  by_contra hlt
  have heq : S ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hTS : T ⊆ S := heq ▸ Finset.inter_subset_left
  refine hS.not_collinear_triple_subset hqP huP hvP hqu hqv huv hcol ?_
  simpa [T] using Finset.coe_subset.mpr hTS

/-! ### Islands in finite point sets -/

/-- A subset `S` of a finite point set `P` is an island in `P` if `S ⊆ P` and
`\mathrm{conv}(S) \cap P = S`. -/
def IsIslandIn (P S : Finset E) : Prop :=
  S ⊆ P ∧ convexHull ℝ (S : Set E) ∩ (P : Set E) = (S : Set E)

theorem isIslandIn_def (P S : Finset E) :
    IsIslandIn P S ↔ S ⊆ P ∧ convexHull ℝ (S : Set E) ∩ (P : Set E) = (S : Set E) := by
  rfl

@[grind =]
theorem isIslandIn_iff {P S : Finset E} :
    IsIslandIn P S ↔ S ⊆ P ∧ convexHull ℝ (S : Set E) ∩ (P : Set E) = (S : Set E) := by
  rfl

/-- Ambient-subset projection of `IsIslandIn`. -/
theorem IsIslandIn.subset_ambient {P S : Finset E} (h : IsIslandIn P S) : S ⊆ P := by
  exact h.1

/-- Pointwise characterization of islands. -/
theorem isIslandIn_iff_subset {P S : Finset E} :
    IsIslandIn P S ↔ S ⊆ P ∧ ∀ p ∈ P, p ∈ convexHull ℝ (S : Set E) → p ∈ S := by
  refine and_congr_right fun hSP ↦ ⟨fun h p hpP hpconv ↦ ?_, fun h ↦ ?_⟩
  · have hmem : p ∈ (S : Set E) := h ▸ ⟨hpconv, hpP⟩
    exact hmem
  · apply Set.Subset.antisymm
    · rintro p ⟨hpconv, hpP⟩
      exact h p hpP hpconv
    · intro p hpS
      exact ⟨subset_convexHull ℝ _ hpS, hSP hpS⟩

/-- Every point of `P` lying in `convexHull ℝ ↑S` for an island `S` in `P` belongs to `S`. -/
theorem IsIslandIn.mem_of_mem_convexHull {P S : Finset E}
    (h : IsIslandIn P S) {p : E} (hpP : p ∈ P) (hpconv : p ∈ convexHull ℝ (S : Set E)) :
    p ∈ S :=
  (isIslandIn_iff_subset.mp h).2 p hpP hpconv

@[simp]
theorem isIslandIn_empty (P : Finset E) : IsIslandIn P ∅ := by
  simp [IsIslandIn]

@[simp]
theorem isIslandIn_self (P : Finset E) : IsIslandIn P P := by
  rw [isIslandIn_iff_subset]
  exact ⟨Finset.Subset.refl P, fun p hp _ ↦ hp⟩

@[simp]
theorem isIslandIn_singleton {P : Finset E} {p : E} : IsIslandIn P {p} ↔ p ∈ P := by
  rw [isIslandIn_iff_subset]
  simp

/-- Transitivity of islands: an island in an island of `P` is an island in `P`. -/
theorem IsIslandIn.trans {P Q S : Finset E}
    (hPQ : IsIslandIn P Q) (hQS : IsIslandIn Q S) : IsIslandIn P S := by
  rw [isIslandIn_iff_subset]
  refine ⟨hQS.1.trans hPQ.1, fun p hpP hpconv ↦ ?_⟩
  have hpconvQ : p ∈ convexHull ℝ (Q : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr hQS.1) hpconv
  exact hQS.mem_of_mem_convexHull (hPQ.mem_of_mem_convexHull hpP hpconvQ) hpconv

/-- Restriction of islands to intermediate ambient subsets. -/
theorem IsIslandIn.mono_ambient {P Q S : Finset E}
    (hPS : IsIslandIn P S) (hSQ : S ⊆ Q) (hQP : Q ⊆ P) : IsIslandIn Q S := by
  rw [isIslandIn_iff_subset]
  exact ⟨hSQ, fun p hpQ hpconv ↦ hPS.mem_of_mem_convexHull (hQP hpQ) hpconv⟩

/-- Lifting visibility from an island `Q` to the ambient point set `P`. -/
theorem IsIslandIn.areVisibleIn_of_mem {P Q : Finset E}
    (hPQ : IsIslandIn P Q) {p q : E} (hvis : AreVisibleIn Q p q) :
    AreVisibleIn P p q := by
  rw [areVisibleIn_iff_forall_notMem_openSegment] at hvis ⊢
  rcases hvis with ⟨hpQ, hqQ, hopen⟩
  refine ⟨hPQ.1 hpQ, hPQ.1 hqQ, fun r hrP hrp hrq hropen ↦ ?_⟩
  have hrconv : r ∈ convexHull ℝ (Q : Set E) :=
    segment_subset_convexHull hpQ hqQ (openSegment_subset_segment ℝ p q hropen)
  exact hopen r (hPQ.mem_of_mem_convexHull hrP hrconv) hrp hrq hropen

/-- Lifting pairwise visibility from an island `Q` to the ambient point set `P`. -/
theorem IsIslandIn.isPairwiseVisibleIn_of_isPairwiseVisibleIn {P Q S : Finset E}
    (hPQ : IsIslandIn P Q) (hQS : IsPairwiseVisibleIn Q S) : IsPairwiseVisibleIn P S := by
  rw [isPairwiseVisibleIn_iff_forall_areVisibleIn] at hQS ⊢
  exact ⟨hQS.1.trans hPQ.1, fun p hp q hq ↦ hPQ.areVisibleIn_of_mem (hQS.2 p hp q hq)⟩

/-! ### Convex position and `k`-holes -/

/-- A finite point set `Q` is in convex position if its points are convex independent over `ℝ`. -/
def IsInConvexPosition (Q : Finset E) : Prop :=
  ConvexIndependent ℝ (Subtype.val : ↥(Q : Set E) → E)

theorem isInConvexPosition_def (Q : Finset E) :
    IsInConvexPosition Q ↔ ConvexIndependent ℝ (Subtype.val : ↥(Q : Set E) → E) := by
  rfl

@[simp, grind =]
theorem isInConvexPosition_iff {Q : Finset E} :
    IsInConvexPosition Q ↔ ∀ x ∈ Q, x ∉ convexHull ℝ ((Q : Set E) \ {x}) := by
  rw [IsInConvexPosition, convexIndependent_set_iff_notMem_convexHull_sdiff]
  simp

/-- Convex position is closed under taking subsets. -/
theorem IsInConvexPosition.subset {Q Q' : Finset E}
    (h : IsInConvexPosition Q) (hsub : Q' ⊆ Q) : IsInConvexPosition Q' := by
  exact ConvexIndependent.mono h (Finset.coe_subset.mpr hsub)

/-- A subset `Q` of a finite point set `P` is a `k`-hole in `P` if `Q ⊆ P`, `Q.card = k`, `Q` is
in convex position, and `Q` is an island in `P`. -/
def IsKHoleIn (k : ℕ) (P Q : Finset E) : Prop :=
  Q ⊆ P ∧ Q.card = k ∧ IsInConvexPosition Q ∧ IsIslandIn P Q

theorem isKHoleIn_def (k : ℕ) (P Q : Finset E) :
    IsKHoleIn k P Q ↔ Q ⊆ P ∧ Q.card = k ∧ IsInConvexPosition Q ∧ IsIslandIn P Q := by
  rfl

@[simp, grind =]
theorem isKHoleIn_iff {k : ℕ} {P Q : Finset E} :
    IsKHoleIn k P Q ↔ Q ⊆ P ∧ Q.card = k ∧ IsInConvexPosition Q ∧ IsIslandIn P Q := by
  rfl

/-- Ambient-subset projection of `IsKHoleIn`. -/
theorem IsKHoleIn.subset_ambient {k : ℕ} {P Q : Finset E} (h : IsKHoleIn k P Q) : Q ⊆ P := by
  exact h.1

/-- Cardinality projection of `IsKHoleIn`. -/
theorem IsKHoleIn.card_eq {k : ℕ} {P Q : Finset E} (h : IsKHoleIn k P Q) : Q.card = k := by
  exact h.2.1

/-- Convex-position projection of `IsKHoleIn`. -/
theorem IsKHoleIn.isInConvexPosition {k : ℕ} {P Q : Finset E} (h : IsKHoleIn k P Q) :
    IsInConvexPosition Q := by
  exact h.2.2.1

/-- Island projection of `IsKHoleIn`. -/
theorem IsKHoleIn.isIslandIn {k : ℕ} {P Q : Finset E} (h : IsKHoleIn k P Q) :
    IsIslandIn P Q := by
  exact h.2.2.2

/-- Every island in convex position is pairwise visible in the ambient point set. -/
theorem IsInConvexPosition.isPairwiseVisibleIn_of_isIslandIn {P Q : Finset E}
    (hconv : IsInConvexPosition Q) (hisl : IsIslandIn P Q) : IsPairwiseVisibleIn P Q := by
  rw [isPairwiseVisibleIn_iff_disjoint_openSegment]
  refine ⟨hisl.1, fun p hpQ q hqQ hpq ↦ Set.disjoint_left.mpr fun r hropen hrP ↦ ?_⟩
  have hrQ : r ∈ Q :=
    hisl.mem_of_mem_convexHull hrP
      (segment_subset_convexHull hpQ hqQ (openSegment_subset_segment ℝ p q hropen))
  have hrp : r ≠ p := by
    rintro rfl
    exact hpq (left_mem_openSegment_iff.mp hropen)
  have hrq : r ≠ q := by
    rintro rfl
    exact hpq (right_mem_openSegment_iff.mp hropen)
  have hp_sdiff : p ∈ (Q : Set E) \ {r} := ⟨hpQ, hrp.symm⟩
  have hq_sdiff : q ∈ (Q : Set E) \ {r} := ⟨hqQ, hrq.symm⟩
  have hr_mem : r ∈ convexHull ℝ ((Q : Set E) \ {r}) :=
    segment_subset_convexHull hp_sdiff hq_sdiff (openSegment_subset_segment ℝ p q hropen)
  exact (isInConvexPosition_iff.mp hconv r hrQ) hr_mem

/-- Every `k`-hole `Q` in `P` consists of `k` pairwise visible points in `P`. -/
theorem IsKHoleIn.isPairwiseVisibleIn {k : ℕ} {P Q : Finset E} (h : IsKHoleIn k P Q) :
    IsPairwiseVisibleIn P Q :=
  h.2.2.1.isPairwiseVisibleIn_of_isIslandIn h.2.2.2

/-! ### Collinear subsets and visibility neighborhoods -/

/-- A finite point set `P` contains `ℓ` collinear points if there exists a subset `L ⊆ P` of
cardinality `ℓ` such that `(L : Set E)` is collinear over `ℝ`. -/
def HasCollinearSubset (ℓ : ℕ) (P : Finset E) : Prop :=
  ∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set E)

theorem hasCollinearSubset_def (ℓ : ℕ) (P : Finset E) :
    HasCollinearSubset ℓ P ↔ ∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set E) := by
  rfl

@[simp, grind =]
theorem hasCollinearSubset_iff {ℓ : ℕ} {P : Finset E} :
    HasCollinearSubset ℓ P ↔ ∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set E) := by
  rfl

/-- Equivalence between finding an exact `ℓ`-element collinear subset and a collinear subset of
size at least `ℓ`. -/
theorem hasCollinearSubset_iff_exists_le_card {ℓ : ℕ} {P : Finset E} :
    HasCollinearSubset ℓ P ↔ ∃ L ⊆ P, ℓ ≤ L.card ∧ Collinear ℝ (L : Set E) := by
  refine ⟨fun ⟨L, hLP, hcard, hcol⟩ ↦ ⟨L, hLP, hcard.ge, hcol⟩, fun ⟨L, hLP, hle, hcol⟩ ↦ ?_⟩
  obtain ⟨L', hL'L, hcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨L', hL'L.trans hLP, hcard, hcol.subset (Finset.coe_subset.mpr hL'L)⟩

/-- Monotonicity of `HasCollinearSubset` in the ambient point set `P`. -/
theorem HasCollinearSubset.mono {ℓ : ℕ} {P P' : Finset E}
    (h : HasCollinearSubset ℓ P) (hsub : P ⊆ P') : HasCollinearSubset ℓ P' := by
  rcases h with ⟨L, hLP, hcard, hcol⟩
  exact ⟨L, hLP.trans hsub, hcard, hcol⟩

/-- Antimonotonicity of `HasCollinearSubset` in the threshold `ℓ`. -/
theorem HasCollinearSubset.anti_left {ℓ₁ ℓ₂ : ℕ} {P : Finset E}
    (hle : ℓ₁ ≤ ℓ₂) (h : HasCollinearSubset ℓ₂ P) : HasCollinearSubset ℓ₁ P := by
  rw [hasCollinearSubset_iff_exists_le_card] at h ⊢
  rcases h with ⟨L, hLP, hcard, hcol⟩
  exact ⟨L, hLP, hle.trans hcard, hcol⟩

/-- Any finite point set of cardinality at least `ℓ` with `ℓ ≤ 2` contains `ℓ` collinear points. -/
theorem hasCollinearSubset_of_le_two {ℓ : ℕ} {P : Finset E}
    (hℓ : ℓ ≤ 2) (hcard : ℓ ≤ P.card) : HasCollinearSubset ℓ P := by
  classical
  obtain ⟨L, hLP, hLcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨L, hLP, hLcard, ?_⟩
  have hle2 : L.card ≤ 2 := hLcard ▸ hℓ
  interval_cases hL : L.card
  · rw [Finset.card_eq_zero.mp hL, Finset.coe_empty]
    exact collinear_empty ℝ (V := E) E
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hL
    rw [hp, Finset.coe_singleton]
    exact collinear_singleton ℝ p
  · obtain ⟨p, q, _, hpq⟩ := Finset.card_eq_two.mp hL
    rw [hpq, Finset.coe_insert, Finset.coe_singleton]
    exact collinear_pair ℝ p q

/-- If `P` contains no three collinear points, then `P` is pairwise visible in itself. -/
theorem isPairwiseVisibleIn_self_of_not_hasCollinearSubset_three
    {P : Finset E} (hcol : ¬ HasCollinearSubset 3 P) :
    IsPairwiseVisibleIn P P := by
  classical
  rw [isPairwiseVisibleIn_iff_disjoint_openSegment]
  refine ⟨Finset.Subset.refl P, fun p hp q hq hpq ↦ Set.disjoint_left.mpr fun r hropen hrP ↦ ?_⟩
  have hrP' : r ∈ P := Finset.mem_coe.mp hrP
  have hrp : r ≠ p := by
    rintro rfl
    exact hpq (left_mem_openSegment_iff.mp hropen)
  have hrq : r ≠ q := by
    rintro rfl
    exact hpq (right_mem_openSegment_iff.mp hropen)
  refine hcol ⟨{r, p, q}, ?_, ?_, ?_⟩
  · simp [Finset.insert_subset_iff, hrP', hp, hq]
  · simp [hrp, hrq, hpq]
  · rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    have hrline : r ∈ line[ℝ, p, q] :=
      affineSegment_subset_affineSpan ℝ p q
        (affineSegment_eq_segment ℝ p q ▸ openSegment_subset_segment ℝ p q hropen)
    exact collinear_insert_of_mem_affineSpan_pair hrline

/-- Open visibility neighborhood of a point `p` in `P`: the points `q ∈ P` distinct from `p` that
are visible to `p` in `P`. -/
noncomputable def visibleNeighborhood (P : Finset E) (p : E) : Finset E :=
  @Finset.filter E (fun q ↦ q ≠ p ∧ AreVisibleIn P p q) (Classical.decPred _) P

theorem visibleNeighborhood_def (P : Finset E) (p : E) :
    visibleNeighborhood P p =
      @Finset.filter E (fun q ↦ q ≠ p ∧ AreVisibleIn P p q) (Classical.decPred _) P := by
  rfl

@[simp, grind =]
theorem mem_visibleNeighborhood_iff {P : Finset E} {p q : E} :
    q ∈ visibleNeighborhood P p ↔ q ∈ P ∧ q ≠ p ∧ AreVisibleIn P p q := by
  simp [visibleNeighborhood]

/-- Every visible neighbor of `p` in `P` belongs to `P`. -/
theorem visibleNeighborhood_subset (P : Finset E) (p : E) :
    visibleNeighborhood P p ⊆ P :=
  fun _ hq ↦ (mem_visibleNeighborhood_iff.mp hq).1

/-- No point belongs to its own open visibility neighborhood. -/
theorem notMem_visibleNeighborhood_self (P : Finset E) (p : E) :
    p ∉ visibleNeighborhood P p := by
  simp

/-- Closed visibility neighborhood of `p` in `P`: all points `q ∈ P` satisfying
`AreVisibleIn P p q` (including `p` itself when `p ∈ P`). -/
noncomputable def closedVisibleNeighborhood (P : Finset E) (p : E) : Finset E :=
  @Finset.filter E (fun q ↦ AreVisibleIn P p q) (Classical.decPred _) P

theorem closedVisibleNeighborhood_def (P : Finset E) (p : E) :
    closedVisibleNeighborhood P p =
      @Finset.filter E (fun q ↦ AreVisibleIn P p q) (Classical.decPred _) P := by
  rfl

@[simp, grind =]
theorem mem_closedVisibleNeighborhood_iff {P : Finset E} {p q : E} :
    q ∈ closedVisibleNeighborhood P p ↔ AreVisibleIn P p q := by
  simp only [closedVisibleNeighborhood, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

/-- Every open visible neighbor belongs to the closed visibility neighborhood. -/
theorem visibleNeighborhood_subset_closedVisibleNeighborhood (P : Finset E) (p : E) :
    visibleNeighborhood P p ⊆ closedVisibleNeighborhood P p :=
  fun _ hq ↦ mem_closedVisibleNeighborhood_iff.mpr (mem_visibleNeighborhood_iff.mp hq).2.2

end Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closest-blocker theorem: for any two distinct points `p, q ∈ P` in a real normed space, there
exists a point `q' ∈ P` distinct from `p` lying on `segment ℝ p q` such that `p` and `q'` are
visible in `P`. -/
theorem exists_mem_segment_areVisibleIn {P : Finset E} {p q : E}
    (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    ∃ q' ∈ P, q' ≠ p ∧ q' ∈ segment ℝ p q ∧ AreVisibleIn P p q' := by
  classical
  let Cand : Finset E := (P.erase p).filter (fun r ↦ r ∈ segment ℝ p q)
  have hqCand : q ∈ Cand := by
    simp [Cand, Finset.mem_erase, hpq.symm, hq, right_mem_segment ℝ p q]
  obtain ⟨q', hq'Cand, hmin⟩ := Cand.exists_min_image (fun r ↦ dist p r) ⟨q, hqCand⟩
  simp only [Cand, Finset.mem_filter, Finset.mem_erase] at hq'Cand
  rcases hq'Cand with ⟨⟨hq'ne, hq'P⟩, hq'seg⟩
  refine ⟨q', hq'P, hq'ne, hq'seg, ?_⟩
  rw [areVisibleIn_iff_forall_notMem_openSegment]
  refine ⟨hp, hq'P, fun r hrP hrp _ hropen ↦ ?_⟩
  have hrseg_pq' : r ∈ segment ℝ p q' := openSegment_subset_segment ℝ p q' hropen
  have hrseg_pq : r ∈ segment ℝ p q :=
    (convex_segment p q).segment_subset (left_mem_segment ℝ p q) hq'seg hrseg_pq'
  have hrCand : r ∈ Cand := by
    simp [Cand, Finset.mem_erase, hrp, hrP, hrseg_pq]
  have hle : dist p q' ≤ dist p r := hmin r hrCand
  rw [openSegment_eq_image'] at hropen
  rcases hropen with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hdist_r : dist p (p + t • (q' - p)) = t * dist p q' := by
    rw [dist_eq_norm, dist_eq_norm, show p - (p + t • (q' - p)) = (-t) • (q' - p) by module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0, norm_sub_rev]
  have hpos : 0 < dist p q' := dist_pos.mpr hq'ne.symm
  nlinarith

end Normed

end EuclideanGeometry
