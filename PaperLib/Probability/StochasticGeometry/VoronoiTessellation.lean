module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Metric Voronoi Tessellations, Delaunay Pairs, and Inner-Product Half-Space Convexity

This module develops closed and open Voronoi cells, Delaunay site pairs, empty-ball and infimal
distance characterizations, space-covering theorems, isometric equivariance, and real
inner-product bisector half-space convexity:

- **Voronoi cells and Delaunay pairs (`Metric.voronoiCell`, `Metric.openVoronoiCell`,
  `Metric.IsDelaunayPair`)**: defined for an arbitrary site subset $S \subseteq X$ of a
  pseudometric space $X$, together with membership, self-membership, empty/singleton/insert
  identities, antitonicity in the site set, and union-to-intersection laws.
- **Metric structure, empty-ball duality, and space covering**: closedness of every closed Voronoi
  cell (`Metric.isClosed_voronoiCell`), openness of open Voronoi cells when $S \setminus \{x\}$ or
  $S$ is finite (`Metric.isOpen_openVoronoiCell_of_finite_diff`,
  `Metric.isOpen_openVoronoiCell_of_finite`), pairwise disjointness of open Voronoi cells at
  distinct sites (`Metric.disjoint_openVoronoiCell`), empty-open-ball duality
  (`Metric.mem_voronoiCell_iff_disjoint_ball`), closed-ball intersection characterization of open
  Voronoi cells (`Metric.mem_openVoronoiCell_iff_subset_singleton`,
  `Metric.mem_openVoronoiCell_iff_inter_closedBall_eq_singleton`), infimal extended-distance and
  real-distance characterizations (`Metric.mem_voronoiCell_iff_edist_le_infEdist`,
  `Metric.edist_eq_infEdist_of_mem_voronoiCell`, `Metric.mem_voronoiCell_iff_edist_eq_infEdist`,
  `Metric.mem_voronoiCell_iff_dist_le_infDist`, `Metric.dist_eq_infDist_of_mem_voronoiCell`,
  `Metric.mem_voronoiCell_iff_dist_eq_infDist`), space-covering theorems for nonempty finite site
  sets and nonempty closed site sets in proper spaces (`Metric.iUnion_voronoiCell_of_finite`,
  `Metric.iUnion_voronoiCell_of_isClosed`), and empty-circum-ball Delaunay characterizations
  (`Metric.nonempty_inter_voronoiCell_iff_exists_disjoint_ball`,
  `Metric.isDelaunayPair_iff_exists_disjoint_ball`).
- **Isometric equivariance, bisector half-spaces, and convexity**: equivariance of closed and open
  Voronoi cells and Delaunay pairs under isometric equivalences
  (`Metric.voronoiCell_image_isometryEquiv`, `Metric.openVoronoiCell_image_isometryEquiv`,
  `Metric.isDelaunayPair_image_isometryEquiv_iff`) and vector translations
  (`Metric.voronoiCell_vadd`, `Metric.openVoronoiCell_vadd`, `Metric.isDelaunayPair_vadd_iff`),
  closed and open real inner-product bisector half-spaces (`Metric.bisectorHalfSpace`,
  `Metric.openBisectorHalfSpace`) with distance-comparison equivalences
  (`Metric.dist_le_dist_iff_mem_bisectorHalfSpace`, `Metric.dist_lt_dist_iff_two_mul_inner_lt`,
  `Metric.dist_lt_dist_iff_mem_openBisectorHalfSpace`), half-space intersection representations
  (`Metric.voronoiCell_eq_biInter_bisectorHalfSpace`,
  `Metric.openVoronoiCell_eq_biInter_openBisectorHalfSpace`), convexity of closed and open Voronoi
  cells (`Metric.convex_voronoiCell`, `Metric.convex_openVoronoiCell`), and explicit
  one-dimensional evaluations and separation witnesses on $\mathbb{R}$.

## Main declarations

- `Metric.voronoiCell`: the closed Voronoi cell
  $\{y \in X : \forall z \in S,\; d(y, x) \le d(y, z)\}$ of $x \in X$ relative to $S \subseteq X$.
- `Metric.openVoronoiCell`: the open Voronoi cell
  $\{y \in X : \forall z \in S,\; z \ne x \to d(y, x) < d(y, z)\}$ of $x \in X$ relative to
  $S \subseteq X$.
- `Metric.IsDelaunayPair`: predicate asserting that two distinct sites $x, z \in S$ have
  overlapping closed Voronoi cells.
- `Metric.mem_voronoiCell_iff_disjoint_ball`, `Metric.mem_openVoronoiCell_iff_subset_singleton`:
  empty-ball characterizations of closed and open Voronoi cells.
- `Metric.mem_voronoiCell_iff_edist_le_infEdist`,
  `Metric.edist_eq_infEdist_of_mem_voronoiCell`,
  `Metric.mem_voronoiCell_iff_dist_eq_infDist`: infimal distance characterizations of closed
  Voronoi cells.
- `Metric.iUnion_voronoiCell_of_finite`, `Metric.iUnion_voronoiCell_of_isClosed`: space-covering
  theorems for Voronoi tessellations.
- `Metric.nonempty_inter_voronoiCell_iff_exists_disjoint_ball`,
  `Metric.isDelaunayPair_iff_exists_disjoint_ball`: empty-circum-ball Delaunay duality.
- `Metric.voronoiCell_image_isometryEquiv`, `Metric.openVoronoiCell_image_isometryEquiv`,
  `Metric.isDelaunayPair_image_isometryEquiv_iff`, `Metric.voronoiCell_vadd`,
  `Metric.openVoronoiCell_vadd`: isometric and translational equivariance.
- `Metric.bisectorHalfSpace`, `Metric.openBisectorHalfSpace`,
  `Metric.voronoiCell_eq_biInter_bisectorHalfSpace`,
  `Metric.openVoronoiCell_eq_biInter_openBisectorHalfSpace`, `Metric.convex_voronoiCell`,
  `Metric.convex_openVoronoiCell`: bisector half-spaces and convexity in real inner product spaces.

## References

* Sanket S. Kalamkar, François Baccelli, Fuad M. Abinader Jr., Andrea S. Marcano Fani, Luis G.
  Uzeda Garcia, *Beam Management in 5G: A Stochastic Geometry Analysis*, arXiv:2012.03181 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise RealInnerProductSpace

namespace Metric

/-! ### Closed and Open Voronoi Cells and Delaunay Site Pairs -/

section PseudoMetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The closed Voronoi cell of a point $x \in X$ relative to a site set $S \subseteq X$ in a
pseudometric space, consisting of all points $y \in X$ whose distance to $x$ is at most their
distance to every site $z \in S$. -/
def voronoiCell (S : Set X) (x : X) : Set X :=
  {y | ∀ z ∈ S, dist y x ≤ dist y z}

/-- Definitional equality for `Metric.voronoiCell`. -/
lemma voronoiCell_def (S : Set X) (x : X) :
    voronoiCell S x = {y | ∀ z ∈ S, dist y x ≤ dist y z} := by
  rfl

/-- Membership characterization for `Metric.voronoiCell`. -/
@[simp, grind =]
lemma mem_voronoiCell_iff {S : Set X} {x y : X} :
    y ∈ voronoiCell S x ↔ ∀ z ∈ S, dist y x ≤ dist y z := by
  rfl

/-- Every point belongs to its own closed Voronoi cell relative to any site set $S$.
Tagged `@[simp high]` so `x ∈ voronoiCell S x` simplifies directly to `True` before
`mem_voronoiCell_iff` expands the universal quantifier. -/
@[simp high]
lemma self_mem_voronoiCell (S : Set X) (x : X) : x ∈ voronoiCell S x := by
  simp only [mem_voronoiCell_iff, dist_self, dist_nonneg, implies_true]

/-- The closed Voronoi cell relative to the empty site set is the entire space. -/
@[simp, grind =]
lemma voronoiCell_empty (x : X) : voronoiCell (∅ : Set X) x = Set.univ := by
  ext y
  simp

/-- The closed Voronoi cell of $x$ relative to the singleton $\{x\}$ is the entire space. -/
@[simp, grind =]
lemma voronoiCell_singleton_self (x : X) : voronoiCell ({x} : Set X) x = Set.univ := by
  ext y
  simp

/-- Inserting the center $x$ into the site set $S$ leaves `voronoiCell S x` unchanged. -/
@[simp]
lemma voronoiCell_insert_self (S : Set X) (x : X) :
    voronoiCell (insert x S) x = voronoiCell S x := by
  ext y
  simp

/-- Enlarging the site set shrinks the closed Voronoi cell of $x$. -/
lemma voronoiCell_antitone (x : X) : Antitone (fun S : Set X ↦ voronoiCell S x) :=
  fun _ _ hST _ hy z hzT ↦ hy z (hST hzT)

/-- The closed Voronoi cell relative to a binary union $S \cup T$ is the intersection of the
closed Voronoi cells relative to $S$ and $T$. -/
lemma voronoiCell_union (S T : Set X) (x : X) :
    voronoiCell (S ∪ T) x = voronoiCell S x ∩ voronoiCell T x := by
  ext y
  simp only [mem_voronoiCell_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨hS, hT⟩ z hz ↦ hz.elim (hS z) (hT z)⟩

/-- The closed Voronoi cell relative to an indexed union $\bigcup_i S_i$ is the intersection
$\bigcap_i \mathrm{voronoiCell}(S_i, x)$. -/
lemma voronoiCell_iUnion {ι : Sort*} (S : ι → Set X) (x : X) :
    voronoiCell (⋃ i, S i) x = ⋂ i, voronoiCell (S i) x := by
  ext y
  simp only [mem_voronoiCell_iff, Set.mem_iUnion, Set.mem_iInter, forall_exists_index]
  exact ⟨fun h i z hz ↦ h z i hz, fun h z i hz ↦ h i z hz⟩

/-- The open Voronoi cell of a point $x \in X$ relative to a site set $S \subseteq X$ in a
pseudometric space, consisting of all points $y \in X$ strictly closer to $x$ than to every site
$z \in S$ with $z \ne x$. -/
def openVoronoiCell (S : Set X) (x : X) : Set X :=
  {y | ∀ z ∈ S, z ≠ x → dist y x < dist y z}

/-- Definitional equality for `Metric.openVoronoiCell`. -/
lemma openVoronoiCell_def (S : Set X) (x : X) :
    openVoronoiCell S x = {y | ∀ z ∈ S, z ≠ x → dist y x < dist y z} := by
  rfl

/-- Membership characterization for `Metric.openVoronoiCell`. -/
@[simp, grind =]
lemma mem_openVoronoiCell_iff {S : Set X} {x y : X} :
    y ∈ openVoronoiCell S x ↔ ∀ z ∈ S, z ≠ x → dist y x < dist y z := by
  rfl

/-- The open Voronoi cell relative to the empty site set is the entire space. -/
@[simp, grind =]
lemma openVoronoiCell_empty (x : X) : openVoronoiCell (∅ : Set X) x = Set.univ := by
  ext y
  simp

/-- The open Voronoi cell of $x$ relative to the singleton $\{x\}$ is the entire space. -/
@[simp, grind =]
lemma openVoronoiCell_singleton_self (x : X) : openVoronoiCell ({x} : Set X) x = Set.univ := by
  ext y
  simp

/-- Inserting the center $x$ into the site set $S$ leaves `openVoronoiCell S x` unchanged. -/
@[simp]
lemma openVoronoiCell_insert_self (S : Set X) (x : X) :
    openVoronoiCell (insert x S) x = openVoronoiCell S x := by
  ext y
  simp

/-- Enlarging the site set shrinks the open Voronoi cell of $x$. -/
lemma openVoronoiCell_antitone (x : X) : Antitone (fun S : Set X ↦ openVoronoiCell S x) :=
  fun _ _ hST _ hy z hzT hzx ↦ hy z (hST hzT) hzx

/-- The open Voronoi cell relative to a binary union $S \cup T$ is the intersection of the open
Voronoi cells relative to $S$ and $T$. -/
lemma openVoronoiCell_union (S T : Set X) (x : X) :
    openVoronoiCell (S ∪ T) x = openVoronoiCell S x ∩ openVoronoiCell T x := by
  ext y
  simp only [mem_openVoronoiCell_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨hS, hT⟩ z hz ↦ hz.elim (hS z) (hT z)⟩

/-- The open Voronoi cell relative to an indexed union $\bigcup_i S_i$ is the intersection
$\bigcap_i \mathrm{openVoronoiCell}(S_i, x)$. -/
lemma openVoronoiCell_iUnion {ι : Sort*} (S : ι → Set X) (x : X) :
    openVoronoiCell (⋃ i, S i) x = ⋂ i, openVoronoiCell (S i) x := by
  ext y
  simp only [mem_openVoronoiCell_iff, Set.mem_iUnion, Set.mem_iInter, forall_exists_index]
  exact ⟨fun h i z hz ↦ h z i hz, fun h z i hz ↦ h i z hz⟩

/-- Every open Voronoi cell is contained in the corresponding closed Voronoi cell. -/
lemma openVoronoiCell_subset_voronoiCell (S : Set X) (x : X) :
    openVoronoiCell S x ⊆ voronoiCell S x := by
  intro y hy z hz
  by_cases hzx : z = x
  · subst hzx
    exact le_rfl
  · exact (hy z hz hzx).le

/-- Two points $x, z \in X$ form a Delaunay pair of a site set $S \subseteq X$ if both belong to
$S$, they are distinct, and their closed Voronoi cells relative to $S$ have nonempty
intersection. -/
def IsDelaunayPair (S : Set X) (x z : X) : Prop :=
  x ∈ S ∧ z ∈ S ∧ x ≠ z ∧ (voronoiCell S x ∩ voronoiCell S z).Nonempty

/-- Definitional equality for `Metric.IsDelaunayPair`. -/
lemma isDelaunayPair_def (S : Set X) (x z : X) :
    IsDelaunayPair S x z =
      (x ∈ S ∧ z ∈ S ∧ x ≠ z ∧ (voronoiCell S x ∩ voronoiCell S z).Nonempty) := by
  rfl

/-- Unfolding equivalence for `Metric.IsDelaunayPair`. -/
@[simp, grind =]
lemma isDelaunayPair_iff {S : Set X} {x z : X} :
    IsDelaunayPair S x z ↔
      x ∈ S ∧ z ∈ S ∧ x ≠ z ∧ (voronoiCell S x ∩ voronoiCell S z).Nonempty := by
  rfl

/-- First site-membership projection of `Metric.IsDelaunayPair`. -/
lemma IsDelaunayPair.left_mem {S : Set X} {x z : X} (h : IsDelaunayPair S x z) : x ∈ S :=
  h.1

/-- Second site-membership projection of `Metric.IsDelaunayPair`. -/
lemma IsDelaunayPair.right_mem {S : Set X} {x z : X} (h : IsDelaunayPair S x z) : z ∈ S :=
  h.2.1

/-- Distinctness projection of `Metric.IsDelaunayPair`. -/
lemma IsDelaunayPair.ne {S : Set X} {x z : X} (h : IsDelaunayPair S x z) : x ≠ z :=
  h.2.2.1

/-- Shared Voronoi witness projection of `Metric.IsDelaunayPair`. -/
lemma IsDelaunayPair.nonempty_inter {S : Set X} {x z : X} (h : IsDelaunayPair S x z) :
    (voronoiCell S x ∩ voronoiCell S z).Nonempty :=
  h.2.2.2

/-- Symmetry of the Delaunay pair relation. -/
lemma IsDelaunayPair.symm {S : Set X} {x z : X} (h : IsDelaunayPair S x z) :
    IsDelaunayPair S z x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, Set.inter_comm (voronoiCell S x) (voronoiCell S z) ▸ h.2.2.2⟩

/-- Commutativity equivalence for `Metric.IsDelaunayPair`. -/
lemma isDelaunayPair_comm {S : Set X} {x z : X} :
    IsDelaunayPair S x z ↔ IsDelaunayPair S z x :=
  ⟨IsDelaunayPair.symm, IsDelaunayPair.symm⟩

/-- Irreflexivity of `Metric.IsDelaunayPair`.
Tagged `@[simp high]` so `¬ IsDelaunayPair S x x` simplifies directly before `isDelaunayPair_iff`
expands the conjunction. -/
@[simp high]
lemma not_isDelaunayPair_self (S : Set X) (x : X) : ¬ IsDelaunayPair S x x := by
  simp only [isDelaunayPair_iff, ne_eq, not_true_eq_false, false_and, and_false, not_false_eq_true]

/-! ### Metric Topology, Empty-Ball Duality, Covering, and Delaunay Circum-Balls -/

/-- Every closed Voronoi cell in a pseudometric space is topologically closed. -/
theorem isClosed_voronoiCell (S : Set X) (x : X) : IsClosed (voronoiCell S x) := by
  have heq : voronoiCell S x = ⋂ z ∈ S, {y | dist y x ≤ dist y z} := by
    ext y
    simp
  rw [heq]
  exact isClosed_biInter fun _ _ ↦ isClosed_le (by fun_prop) (by fun_prop)

/-- Whenever $S \setminus \{x\}$ is finite, the open Voronoi cell `openVoronoiCell S x` is
topologically open. -/
theorem isOpen_openVoronoiCell_of_finite_diff {S : Set X} {x : X} (hS : (S \ {x}).Finite) :
    IsOpen (openVoronoiCell S x) := by
  have heq : openVoronoiCell S x = ⋂ z ∈ S \ {x}, {y | dist y x < dist y z} := by
    ext y
    simp only [mem_openVoronoiCell_iff, Set.mem_iInter, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, and_imp]
  rw [heq]
  exact hS.isOpen_biInter fun _ _ ↦ isOpen_lt (by fun_prop) (by fun_prop)

/-- For any finite site set $S \subseteq X$, every open Voronoi cell `openVoronoiCell S x` is
topologically open. -/
theorem isOpen_openVoronoiCell_of_finite {S : Set X} (hS : S.Finite) (x : X) :
    IsOpen (openVoronoiCell S x) :=
  isOpen_openVoronoiCell_of_finite_diff (hS.sdiff)

/-- Open Voronoi cells associated with distinct sites $x_1, x_2 \in S$ are disjoint. -/
theorem disjoint_openVoronoiCell {S : Set X} {x₁ x₂ : X} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hne : x₁ ≠ x₂) : Disjoint (openVoronoiCell S x₁) (openVoronoiCell S x₂) := by
  refine Set.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
  exact ((hy₁ x₂ hx₂ hne.symm).trans (hy₂ x₁ hx₁ hne)).false

/-- Empty-open-ball characterization of the closed Voronoi cell: $y \in \mathrm{voronoiCell}(S, x)$
if and only if $S$ is disjoint from the open ball $B(y, d(y, x))$. -/
theorem mem_voronoiCell_iff_disjoint_ball {S : Set X} {x y : X} :
    y ∈ voronoiCell S x ↔ Disjoint S (Metric.ball y (dist y x)) := by
  simp only [mem_voronoiCell_iff, Set.disjoint_left, Metric.mem_ball', not_lt]

/-- Infimal extended-distance characterization of the closed Voronoi cell:
$y \in \mathrm{voronoiCell}(S, x)$ if and only if $\mathrm{edist}(y, x) \le \mathrm{infEDist}(y, S)$
(including at $S = \emptyset$, where $\mathrm{infEDist}(y, \emptyset) = \infty$). -/
theorem mem_voronoiCell_iff_edist_le_infEdist {S : Set X} {x y : X} :
    y ∈ voronoiCell S x ↔ edist y x ≤ Metric.infEDist y S := by
  rw [mem_voronoiCell_iff, Metric.le_infEDist]
  refine forall₂_congr fun z _ ↦ ?_
  rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

/-- If $x \in S$ and $y \in \mathrm{voronoiCell}(S, x)$, then $x$ achieves the infimal extended
distance from $y$ to $S$. -/
theorem edist_eq_infEdist_of_mem_voronoiCell {S : Set X} {x y : X}
    (hx : x ∈ S) (hy : y ∈ voronoiCell S x) :
    edist y x = Metric.infEDist y S :=
  le_antisymm (mem_voronoiCell_iff_edist_le_infEdist.1 hy) (Metric.infEDist_le_edist_of_mem hx)

/-- For a site $x \in S$, $y \in \mathrm{voronoiCell}(S, x)$ holds if and only if
$\mathrm{edist}(y, x) = \mathrm{infEDist}(y, S)$. -/
theorem mem_voronoiCell_iff_edist_eq_infEdist {S : Set X} {x y : X} (hx : x ∈ S) :
    y ∈ voronoiCell S x ↔ edist y x = Metric.infEDist y S :=
  ⟨edist_eq_infEdist_of_mem_voronoiCell hx, fun h ↦ mem_voronoiCell_iff_edist_le_infEdist.2 h.le⟩

/-- Infimal real-distance characterization of the closed Voronoi cell for a nonempty site set $S$:
$y \in \mathrm{voronoiCell}(S, x)$ if and only if $d(y, x) \le \mathrm{infDist}(y, S)$. -/
theorem mem_voronoiCell_iff_dist_le_infDist {S : Set X} (hne : S.Nonempty) {x y : X} :
    y ∈ voronoiCell S x ↔ dist y x ≤ Metric.infDist y S := by
  rw [mem_voronoiCell_iff, Metric.le_infDist hne]

/-- If $x \in S$ and $y \in \mathrm{voronoiCell}(S, x)$, then $x$ achieves the infimal real
distance from $y$ to $S$. -/
theorem dist_eq_infDist_of_mem_voronoiCell {S : Set X} {x y : X}
    (hx : x ∈ S) (hy : y ∈ voronoiCell S x) :
    dist y x = Metric.infDist y S :=
  le_antisymm ((mem_voronoiCell_iff_dist_le_infDist ⟨x, hx⟩).1 hy)
    (Metric.infDist_le_dist_of_mem hx)

/-- For a site $x \in S$, $y \in \mathrm{voronoiCell}(S, x)$ holds if and only if
$d(y, x) = \mathrm{infDist}(y, S)$. -/
theorem mem_voronoiCell_iff_dist_eq_infDist {S : Set X} {x y : X} (hx : x ∈ S) :
    y ∈ voronoiCell S x ↔ dist y x = Metric.infDist y S :=
  ⟨dist_eq_infDist_of_mem_voronoiCell hx,
    fun h ↦ (mem_voronoiCell_iff_dist_le_infDist ⟨x, hx⟩).2 h.le⟩

/-- For any finite nonempty site set $S \subseteq X$, the closed Voronoi cells indexed by $S$ cover
the entire space $X$. -/
theorem iUnion_voronoiCell_of_finite {S : Set X} (hfin : S.Finite) (hne : S.Nonempty) :
    (⋃ x ∈ S, voronoiCell S x) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨x, hxS, hdist⟩ := hfin.isCompact.exists_infDist_eq_dist hne y
  refine ⟨x, hxS, fun z hzS ↦ ?_⟩
  rw [← hdist]
  exact Metric.infDist_le_dist_of_mem hzS

/-- In a proper pseudometric space, for any closed nonempty site set $S \subseteq X$, the closed
Voronoi cells indexed by $S$ cover the entire space $X$. -/
theorem iUnion_voronoiCell_of_isClosed [ProperSpace X] {S : Set X}
    (hclosed : IsClosed S) (hne : S.Nonempty) :
    (⋃ x ∈ S, voronoiCell S x) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨x, hxS, hdist⟩ := hclosed.exists_infDist_eq_dist hne y
  refine ⟨x, hxS, fun z hzS ↦ ?_⟩
  rw [← hdist]
  exact Metric.infDist_le_dist_of_mem hzS

/-- Empty-circum-ball characterization of overlapping closed Voronoi cells for two sites
$x, z \in S$: `voronoiCell S x ∩ voronoiCell S z` is nonempty if and only if there exists a point
$c \in X$ equidistant from $x$ and $z$ whose open ball $B(c, d(c, x))$ is disjoint from $S$. -/
theorem nonempty_inter_voronoiCell_iff_exists_disjoint_ball {S : Set X} {x z : X}
    (hx : x ∈ S) (hz : z ∈ S) :
    (voronoiCell S x ∩ voronoiCell S z).Nonempty ↔
      ∃ c : X, dist c x = dist c z ∧ Disjoint S (Metric.ball c (dist c x)) := by
  constructor
  · rintro ⟨c, hcx, hcz⟩
    exact ⟨c, le_antisymm (hcx z hz) (hcz x hx), mem_voronoiCell_iff_disjoint_ball.1 hcx⟩
  · rintro ⟨c, hdist, hdisj⟩
    refine ⟨c, mem_voronoiCell_iff_disjoint_ball.2 hdisj, ?_⟩
    rw [mem_voronoiCell_iff_disjoint_ball, ← hdist]
    exact hdisj

/-- Delaunay empty-circum-ball theorem: $x$ and $z$ form a Delaunay pair in $S$ if and only if
$x \in S$, $z \in S$, $x \ne z$, and there exists a circumcenter $c \in X$ equidistant from $x$
and $z$ whose open ball $B(c, d(c, x))$ contains no point of $S$. -/
theorem isDelaunayPair_iff_exists_disjoint_ball {S : Set X} {x z : X} :
    IsDelaunayPair S x z ↔
      x ∈ S ∧ z ∈ S ∧ x ≠ z ∧
        ∃ c : X, dist c x = dist c z ∧ Disjoint S (Metric.ball c (dist c x)) := by
  rw [isDelaunayPair_iff]
  exact and_congr_right fun hx ↦ and_congr_right fun hz ↦ and_congr_right fun _ ↦
    nonempty_inter_voronoiCell_iff_exists_disjoint_ball hx hz

/-! ### Isometric Equivariance -/

/-- Closed Voronoi cells are equivariant under isometric equivalences $e : X \simeq_i Y$. -/
theorem voronoiCell_image_isometryEquiv (e : X ≃ᵢ Y) (S : Set X) (x : X) :
    voronoiCell (e '' S) (e x) = e '' voronoiCell S x := by
  ext y
  constructor
  · intro hy
    refine ⟨e.symm y, fun z hz ↦ ?_, e.apply_symm_apply y⟩
    have h := hy (e z) ⟨z, hz, rfl⟩
    simpa only [← e.dist_eq, e.apply_symm_apply] using h
  · rintro ⟨w, hw, rfl⟩ z ⟨u, hu, rfl⟩
    simpa only [e.dist_eq] using hw u hu

/-- Open Voronoi cells are equivariant under isometric equivalences $e : X \simeq_i Y$. -/
theorem openVoronoiCell_image_isometryEquiv (e : X ≃ᵢ Y) (S : Set X) (x : X) :
    openVoronoiCell (e '' S) (e x) = e '' openVoronoiCell S x := by
  ext y
  constructor
  · intro hy
    refine ⟨e.symm y, fun z hz hzx ↦ ?_, e.apply_symm_apply y⟩
    have h := hy (e z) ⟨z, hz, rfl⟩ (e.injective.ne hzx)
    simpa only [← e.dist_eq, e.apply_symm_apply] using h
  · rintro ⟨w, hw, rfl⟩ z ⟨u, hu, rfl⟩ hne
    exact (e.dist_eq w x).trans_lt ((hw u hu fun h ↦ hne (congrArg e h)).trans_eq
      (e.dist_eq w u).symm)

/-- The Delaunay pair relation is invariant under isometric equivalences $e : X \simeq_i Y$. -/
theorem isDelaunayPair_image_isometryEquiv_iff (e : X ≃ᵢ Y) {S : Set X} {x z : X} :
    IsDelaunayPair (e '' S) (e x) (e z) ↔ IsDelaunayPair S x z := by
  simp only [isDelaunayPair_iff, e.injective.mem_set_image, e.injective.ne_iff,
    voronoiCell_image_isometryEquiv, ← Set.image_inter e.injective, Set.image_nonempty]

end PseudoMetricSpace

/-! ### Separation Properties in Genuine Metric Spaces -/

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-- In a metric space, every point belongs to its own open Voronoi cell relative to any site set
$S$. Tagged `@[simp high]` so `x ∈ openVoronoiCell S x` simplifies directly to `True` before
`mem_openVoronoiCell_iff` expands the universal quantifier. -/
@[simp high]
lemma self_mem_openVoronoiCell (S : Set X) (x : X) : x ∈ openVoronoiCell S x := by
  simp only [mem_openVoronoiCell_iff, dist_self, dist_pos]
  exact fun _ _ hzx ↦ hzx.symm

/-- Closed-ball characterization of the open Voronoi cell in a metric space:
$y \in \mathrm{openVoronoiCell}(S, x)$ if and only if
$S \cap \overline{B}(y, d(y, x)) \subseteq \{x\}$. -/
theorem mem_openVoronoiCell_iff_subset_singleton {S : Set X} {x y : X} :
    y ∈ openVoronoiCell S x ↔ S ∩ Metric.closedBall y (dist y x) ⊆ {x} := by
  constructor
  · rintro hy z ⟨hzS, hzb⟩
    rw [Set.mem_singleton_iff]
    by_contra hzx
    exact (hy z hzS hzx).not_ge (Metric.mem_closedBall'.1 hzb)
  · intro h z hzS hzx
    by_contra! hle
    exact hzx (Set.mem_singleton_iff.1 (h ⟨hzS, Metric.mem_closedBall'.2 hle⟩))

/-- When $x \in S$ in a metric space, $y \in \mathrm{openVoronoiCell}(S, x)$ if and only if the
closed ball $\overline{B}(y, d(y, x))$ meets $S$ in the exact singleton $\{x\}$. -/
theorem mem_openVoronoiCell_iff_inter_closedBall_eq_singleton {S : Set X} {x y : X} (hx : x ∈ S) :
    y ∈ openVoronoiCell S x ↔ S ∩ Metric.closedBall y (dist y x) = {x} := by
  rw [mem_openVoronoiCell_iff_subset_singleton]
  exact ⟨fun h ↦ Set.Subset.antisymm h
      (Set.singleton_subset_iff.2 ⟨hx, Metric.mem_closedBall'.2 le_rfl⟩),
    fun h ↦ h.subset⟩

end MetricSpace

/-! ### Translational Equivariance on Normed Additive Groups -/

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Translation equivariance of closed Voronoi cells under vector addition `v +ᵥ ·`. -/
theorem voronoiCell_vadd (v : E) (S : Set E) (x : E) :
    voronoiCell (v +ᵥ S) (v +ᵥ x) = v +ᵥ voronoiCell S x := by
  have h := voronoiCell_image_isometryEquiv (IsometryEquiv.constVAdd v) S x
  have hcoe : ⇑(IsometryEquiv.constVAdd v : E ≃ᵢ E) = (v +ᵥ ·) := rfl
  simpa only [hcoe, Set.image_vadd] using h

/-- Translation equivariance of open Voronoi cells under vector addition `v +ᵥ ·`. -/
theorem openVoronoiCell_vadd (v : E) (S : Set E) (x : E) :
    openVoronoiCell (v +ᵥ S) (v +ᵥ x) = v +ᵥ openVoronoiCell S x := by
  have h := openVoronoiCell_image_isometryEquiv (IsometryEquiv.constVAdd v) S x
  have hcoe : ⇑(IsometryEquiv.constVAdd v : E ≃ᵢ E) = (v +ᵥ ·) := rfl
  simpa only [hcoe, Set.image_vadd] using h

/-- Translation invariance of the Delaunay pair relation under vector addition `v +ᵥ ·`. -/
theorem isDelaunayPair_vadd_iff (v : E) {S : Set E} {x z : E} :
    IsDelaunayPair (v +ᵥ S) (v +ᵥ x) (v +ᵥ z) ↔ IsDelaunayPair S x z := by
  have h := isDelaunayPair_image_isometryEquiv_iff (IsometryEquiv.constVAdd v) (S := S)
    (x := x) (z := z)
  have hcoe : ⇑(IsometryEquiv.constVAdd v : E ≃ᵢ E) = (v +ᵥ ·) := rfl
  simpa only [hcoe, Set.image_vadd] using h

end NormedAddCommGroup

/-! ### Bisector Half-Spaces and Convexity in Real Inner Product Spaces -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed bisector half-space of $x$ against $z$ in a real inner product space $E$:
$\{y \in E : 2 \langle y, z - x \rangle \le \lVert z \rVert^2 - \lVert x \rVert^2\}$. -/
def bisectorHalfSpace (x z : E) : Set E :=
  {y | 2 * ⟪y, z - x⟫ ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2}

/-- Definitional equality for `Metric.bisectorHalfSpace`. -/
lemma bisectorHalfSpace_def (x z : E) :
    bisectorHalfSpace x z = {y | 2 * ⟪y, z - x⟫ ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2} := by
  rfl

/-- Membership characterization for `Metric.bisectorHalfSpace`. -/
@[simp, grind =]
lemma mem_bisectorHalfSpace_iff {x z y : E} :
    y ∈ bisectorHalfSpace x z ↔ 2 * ⟪y, z - x⟫ ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2 := by
  rfl

/-- The degenerate closed bisector half-space of $x$ against itself is the entire space $E$. -/
@[simp, grind =]
lemma bisectorHalfSpace_self (x : E) : bisectorHalfSpace x x = Set.univ := by
  ext y
  simp

/-- The open bisector half-space of $x$ against $z$ in a real inner product space $E$:
$\{y \in E : 2 \langle y, z - x \rangle < \lVert z \rVert^2 - \lVert x \rVert^2\}$. -/
def openBisectorHalfSpace (x z : E) : Set E :=
  {y | 2 * ⟪y, z - x⟫ < ‖z‖ ^ 2 - ‖x‖ ^ 2}

/-- Definitional equality for `Metric.openBisectorHalfSpace`. -/
lemma openBisectorHalfSpace_def (x z : E) :
    openBisectorHalfSpace x z = {y | 2 * ⟪y, z - x⟫ < ‖z‖ ^ 2 - ‖x‖ ^ 2} := by
  rfl

/-- Membership characterization for `Metric.openBisectorHalfSpace`. -/
@[simp, grind =]
lemma mem_openBisectorHalfSpace_iff {x z y : E} :
    y ∈ openBisectorHalfSpace x z ↔ 2 * ⟪y, z - x⟫ < ‖z‖ ^ 2 - ‖x‖ ^ 2 := by
  rfl

/-- The degenerate open bisector half-space of $x$ against itself is empty. -/
@[simp, grind =]
lemma openBisectorHalfSpace_self (x : E) : openBisectorHalfSpace x x = ∅ := by
  ext y
  simp

private lemma isLinearMap_two_mul_inner (v : E) :
    IsLinearMap ℝ (fun y : E ↦ 2 * ⟪y, v⟫) where
  map_add a b := by
    rw [inner_add_left]
    ring
  map_smul c a := by
    rw [real_inner_smul_left]
    simp [mul_left_comm]

/-- Every closed bisector half-space in a real inner product space is convex. -/
theorem convex_bisectorHalfSpace (x z : E) : Convex ℝ (bisectorHalfSpace x z) :=
  convex_halfSpace_le (isLinearMap_two_mul_inner (z - x)) (‖z‖ ^ 2 - ‖x‖ ^ 2)

/-- Every closed bisector half-space in a real inner product space is topologically closed. -/
theorem isClosed_bisectorHalfSpace (x z : E) : IsClosed (bisectorHalfSpace x z) :=
  isClosed_le (continuous_const.mul (continuous_id.inner continuous_const)) continuous_const

/-- Every open bisector half-space in a real inner product space is convex. -/
theorem convex_openBisectorHalfSpace (x z : E) : Convex ℝ (openBisectorHalfSpace x z) :=
  convex_halfSpace_lt (isLinearMap_two_mul_inner (z - x)) (‖z‖ ^ 2 - ‖x‖ ^ 2)

/-- Every open bisector half-space in a real inner product space is topologically open. -/
theorem isOpen_openBisectorHalfSpace (x z : E) : IsOpen (openBisectorHalfSpace x z) :=
  isOpen_lt (continuous_const.mul (continuous_id.inner continuous_const)) continuous_const

/-- Every open bisector half-space is contained in the corresponding closed bisector half-space. -/
lemma openBisectorHalfSpace_subset_bisectorHalfSpace (x z : E) :
    openBisectorHalfSpace x z ⊆ bisectorHalfSpace x z :=
  fun _ hy ↦ mem_bisectorHalfSpace_iff.2 (mem_openBisectorHalfSpace_iff.1 hy).le

/-- In a real inner product space, $d(y, x) \le d(y, z)$ holds if and only if $y$ lies in the
closed bisector half-space `bisectorHalfSpace x z`. -/
theorem dist_le_dist_iff_mem_bisectorHalfSpace {x z y : E} :
    dist y x ≤ dist y z ↔ y ∈ bisectorHalfSpace x z := by
  rw [mem_bisectorHalfSpace_iff, dist_eq_norm, dist_eq_norm]
  have hsq : ‖y - x‖ ≤ ‖y - z‖ ↔ ‖y - x‖ ^ 2 ≤ ‖y - z‖ ^ 2 :=
    ⟨fun h ↦ by nlinarith [norm_nonneg (y - x), norm_nonneg (y - z)],
     fun h ↦ by nlinarith [norm_nonneg (y - x), norm_nonneg (y - z)]⟩
  rw [hsq, norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- Every point $x$ belongs to its closed bisector half-space against any $z \in E$.
Tagged `@[simp high]` so `x ∈ bisectorHalfSpace x z` simplifies directly to `True` before
`mem_bisectorHalfSpace_iff` expands the inner-product inequality. -/
@[simp high]
lemma self_mem_bisectorHalfSpace (x z : E) : x ∈ bisectorHalfSpace x z :=
  dist_le_dist_iff_mem_bisectorHalfSpace.1 ((dist_self x).trans_le dist_nonneg)

/-- In a real inner product space, $d(y, x) < d(y, z)$ holds if and only if
$2 \langle y, z - x \rangle < \lVert z \rVert^2 - \lVert x \rVert^2$. -/
theorem dist_lt_dist_iff_two_mul_inner_lt {x z y : E} :
    dist y x < dist y z ↔ 2 * ⟪y, z - x⟫ < ‖z‖ ^ 2 - ‖x‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖y - x‖ < ‖y - z‖ ↔ ‖y - x‖ ^ 2 < ‖y - z‖ ^ 2 :=
    ⟨fun h ↦ by nlinarith [norm_nonneg (y - x), norm_nonneg (y - z)],
     fun h ↦ by nlinarith [norm_nonneg (y - x), norm_nonneg (y - z)]⟩
  rw [hsq, norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- In a real inner product space, $d(y, x) < d(y, z)$ holds if and only if $y$ lies in the open
bisector half-space `openBisectorHalfSpace x z`. -/
theorem dist_lt_dist_iff_mem_openBisectorHalfSpace {x z y : E} :
    dist y x < dist y z ↔ y ∈ openBisectorHalfSpace x z :=
  dist_lt_dist_iff_two_mul_inner_lt

/-- Half-space intersection representation of the closed Voronoi cell in a real inner product
space: $\mathrm{voronoiCell}(S, x) = \bigcap_{z \in S} \mathrm{bisectorHalfSpace}(x, z)$. -/
theorem voronoiCell_eq_biInter_bisectorHalfSpace (S : Set E) (x : E) :
    voronoiCell S x = ⋂ z ∈ S, bisectorHalfSpace x z := by
  ext y
  simp only [mem_voronoiCell_iff, Set.mem_iInter, dist_le_dist_iff_mem_bisectorHalfSpace]

/-- Half-space intersection representation of the open Voronoi cell in a real inner product space:
`openVoronoiCell S x` equals the intersection of `openBisectorHalfSpace x z` over
$z \in S \setminus \{x\}$. -/
theorem openVoronoiCell_eq_biInter_openBisectorHalfSpace (S : Set E) (x : E) :
    openVoronoiCell S x = ⋂ z ∈ S \ {x}, openBisectorHalfSpace x z := by
  ext y
  simp only [mem_openVoronoiCell_iff, Set.mem_iInter, Set.mem_sdiff, Set.mem_singleton_iff,
    and_imp, dist_lt_dist_iff_mem_openBisectorHalfSpace]

/-- Every closed Voronoi cell in a real inner product space is convex. -/
theorem convex_voronoiCell (S : Set E) (x : E) : Convex ℝ (voronoiCell S x) := by
  rw [voronoiCell_eq_biInter_bisectorHalfSpace]
  exact convex_iInter₂ fun z _ ↦ convex_bisectorHalfSpace x z

/-- Every open Voronoi cell in a real inner product space is convex. -/
theorem convex_openVoronoiCell (S : Set E) (x : E) : Convex ℝ (openVoronoiCell S x) := by
  rw [openVoronoiCell_eq_biInter_openBisectorHalfSpace]
  exact convex_iInter₂ fun z _ ↦ convex_openBisectorHalfSpace x z

end InnerProductSpace

/-! ### Explicit One-Dimensional Evaluations and Separation Witnesses on $\mathbb{R}$ -/

section RealWitnesses

/-- On $\mathbb{R}$ with the two-point site set $\{-1, 1\}$, the closed Voronoi cell of $-1$ is
$(-\infty, 0]$. -/
theorem voronoiCell_real_neg_one_one_left :
    voronoiCell {(-1 : ℝ), 1} (-1) = Set.Iic 0 := by
  ext y
  rw [voronoiCell_eq_biInter_bisectorHalfSpace]
  simp only [Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, mem_bisectorHalfSpace_iff, Real.inner_apply, Real.norm_eq_abs, Set.mem_Iic]
  norm_num
  constructor <;> intro h <;> linarith

/-- On $\mathbb{R}$ with the two-point site set $\{-1, 1\}$, the closed Voronoi cell of $1$ is
$[0, \infty)$. -/
theorem voronoiCell_real_neg_one_one_right :
    voronoiCell {(-1 : ℝ), 1} 1 = Set.Ici 0 := by
  ext y
  rw [voronoiCell_eq_biInter_bisectorHalfSpace]
  simp only [Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, mem_bisectorHalfSpace_iff, Real.inner_apply, Real.norm_eq_abs, Set.mem_Ici]
  norm_num

/-- On $\mathbb{R}$ with the two-point site set $\{-1, 1\}$, the open Voronoi cell of $-1$ is
$(-\infty, 0)$. -/
theorem openVoronoiCell_real_neg_one_one_left :
    openVoronoiCell {(-1 : ℝ), 1} (-1) = Set.Iio 0 := by
  ext y
  simp only [mem_openVoronoiCell_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    ne_eq, not_true_eq_false, IsEmpty.forall_iff, forall_eq, true_and,
    dist_lt_dist_iff_two_mul_inner_lt, Real.inner_apply, Real.norm_eq_abs, Set.mem_Iio]
  norm_num
  constructor <;> intro h <;> linarith

/-- On $\mathbb{R}$ with the two-point site set $\{-1, 1\}$, the open Voronoi cell of $1$ is
$(0, \infty)$. -/
theorem openVoronoiCell_real_neg_one_one_right :
    openVoronoiCell {(-1 : ℝ), 1} 1 = Set.Ioi 0 := by
  ext y
  simp only [mem_openVoronoiCell_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    ne_eq, not_true_eq_false, IsEmpty.forall_iff, forall_eq, and_true,
    dist_lt_dist_iff_two_mul_inner_lt, Real.inner_apply, Real.norm_eq_abs, Set.mem_Ioi]
  norm_num

/-- Positive Delaunay witness on $\mathbb{R}$: in the two-point configuration $\{-1, 1\}$, the
sites $-1$ and $1$ form a Delaunay pair meeting at the circumcenter $0$. -/
theorem isDelaunayPair_real_neg_one_one :
    IsDelaunayPair {(-1 : ℝ), 1} (-1) 1 := by
  rw [isDelaunayPair_iff, voronoiCell_real_neg_one_one_left, voronoiCell_real_neg_one_one_right]
  exact ⟨by simp, by simp, by norm_num, 0, by simp⟩

/-- Negative Delaunay witness on $\mathbb{R}$: inserting the intermediate site $0$ into
$\{-1, 0, 1\}$ separates the closed Voronoi cells of $-1$ and $1$, so $-1$ and $1$ do not form a
Delaunay pair. -/
theorem not_isDelaunayPair_real_neg_one_zero_one :
    ¬ IsDelaunayPair {(-1 : ℝ), 0, 1} (-1) 1 := by
  rw [isDelaunayPair_iff]
  rintro ⟨_, _, _, c, hcx, hcz⟩
  have hx0 : dist c (-1) ≤ dist c 0 := hcx 0 (by simp)
  have hz0 : dist c 1 ≤ dist c 0 := hcz 0 (by simp)
  rw [dist_le_dist_iff_mem_bisectorHalfSpace, mem_bisectorHalfSpace_iff, Real.inner_apply,
    Real.norm_eq_abs, Real.norm_eq_abs] at hx0 hz0
  norm_num at hx0 hz0
  linarith

end RealWitnesses

end Metric

end
