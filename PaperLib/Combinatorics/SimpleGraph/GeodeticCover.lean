module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import Mathlib.Combinatorics.SimpleGraph.Paths

import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Strong Edge Geodetic Coverings

Strong edge geodetic path assignments, strong edge geodetic sets, the strong edge geodetic number
$\mathrm{sg_e}(G)$ (Manuel, Klavžar, Xavier, Arokiaraj, and Thomas, *Open Math.* **15** (2017),
1225–1235), basic structural/metric properties, and exact path-graph evaluations on canonical
`SimpleGraph` carriers.

## Main declarations

* `SimpleGraph.IsStrongEdgeGeodeticAssign`, `SimpleGraph.asymmWalkAssign`,
  `SimpleGraph.isStrongEdgeGeodeticAssign_asymmWalkAssign`, `SimpleGraph.symmWalkAssign`,
  `SimpleGraph.isStrongEdgeGeodeticAssign_symmWalkAssign`, `SimpleGraph.assignedPairEdges`,
  `SimpleGraph.IsStrongEdgeGeodeticAssign.assignedPairEdges_eq_of_eq_some`,
  `SimpleGraph.IsStrongEdgeGeodeticAssign.assignedPairEdges_diag_eq_empty`,
  `SimpleGraph.IsStrongEdgeGeodeticAssign.exists_offDiag_pair_mem_assignedPairEdges`,
  `SimpleGraph.IsStrongEdgeGeodeticAssign.edgeSet_subset_biUnion_assignedPairEdges`.
* `SimpleGraph.IsStrongEdgeGeodeticSet`, `SimpleGraph.isStrongEdgeGeodeticSet_univ`,
  `SimpleGraph.IsStrongEdgeGeodeticSet.mono`, `SimpleGraph.isStrongEdgeGeodeticSet_bot`,
  `SimpleGraph.isStrongEdgeGeodeticSet_empty_iff`,
  `SimpleGraph.Connected.isStrongEdgeGeodeticSet_iff_total`,
  `SimpleGraph.Iso.isStrongEdgeGeodeticSet_image_iff`,
  `SimpleGraph.Iso.isStrongEdgeGeodeticSet_preimage_iff`,
  `SimpleGraph.Walk.mem_or_mem_of_length_le_two_of_mem_edges`,
  `SimpleGraph.IsStrongEdgeGeodeticSet.mem_or_mem_of_adj_of_edist_le_two`.
* `SimpleGraph.strongEdgeGeodeticNum`, `SimpleGraph.exists_isStrongEdgeGeodeticSet_card_eq`,
  `SimpleGraph.strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet`,
  `SimpleGraph.le_strongEdgeGeodeticNum_iff`, `SimpleGraph.strongEdgeGeodeticNum_eq_iff`,
  `SimpleGraph.strongEdgeGeodeticNum_le_card`, `SimpleGraph.strongEdgeGeodeticNum_bot`,
  `SimpleGraph.strongEdgeGeodeticNum_eq_zero_iff`,
  `SimpleGraph.two_le_strongEdgeGeodeticNum_of_ne_bot`, `SimpleGraph.Iso.strongEdgeGeodeticNum_eq`.
* `SimpleGraph.isStrongEdgeGeodeticSet_pathGraph_endpoints`,
  `SimpleGraph.strongEdgeGeodeticNum_pathGraph`,
  `SimpleGraph.strongEdgeGeodeticNum_pathGraph_of_le_one`,
  `SimpleGraph.isStrongEdgeGeodeticSet_pathGraph_three_endpoints`,
  `SimpleGraph.not_isStrongEdgeGeodeticSet_pathGraph_three_zero_one`.

## References

* Sandi Klavžar, Eva Zmazek, *Strong Edge Geodetic Problem on Complete Multipartite Graphs and
  some Extremal Graphs for the Problem*, arXiv:2312.11199 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped ENNReal

namespace SimpleGraph

/-! ### 1. Strong Edge Geodetic Assignments, Symmetric Builders, and Pair Edge Sets -/

section Assign
variable {V : Type*}

/-- A partial walk family `P : ∀ u v : V, Option (G.Walk u v)` is a **strong edge geodetic
assignment** for `X ⊆ V` in `G` if `P` commutes with walk reversal, every assigned walk
`P u v = some p` is a geodesic in `G` with endpoints in `X`, and every edge of `G` belongs to
`p.edges` for some assigned walk `p`. -/
def IsStrongEdgeGeodeticAssign (G : SimpleGraph V) (X : Set V)
    (P : ∀ u v : V, Option (G.Walk u v)) : Prop :=
  (∀ u v, P v u = (P u v).map Walk.reverse) ∧
    (∀ u v p, P u v = some p → u ∈ X ∧ v ∈ X ∧ p.IsGeodesic) ∧
    (∀ e ∈ G.edgeSet, ∃ u v p, P u v = some p ∧ e ∈ p.edges)

/-- Definitional expansion of `SimpleGraph.IsStrongEdgeGeodeticAssign`. -/
theorem isStrongEdgeGeodeticAssign_def (G : SimpleGraph V) (X : Set V)
    (P : ∀ u v : V, Option (G.Walk u v)) :
    G.IsStrongEdgeGeodeticAssign X P =
      ((∀ u v, P v u = (P u v).map Walk.reverse) ∧
        (∀ u v p, P u v = some p → u ∈ X ∧ v ∈ X ∧ p.IsGeodesic) ∧
        (∀ e ∈ G.edgeSet, ∃ u v p, P u v = some p ∧ e ∈ p.edges)) := by rfl

/-- Logical characterization of `SimpleGraph.IsStrongEdgeGeodeticAssign`. -/
@[simp, grind =]
theorem isStrongEdgeGeodeticAssign_iff {G : SimpleGraph V} {X : Set V}
    {P : ∀ u v : V, Option (G.Walk u v)} :
    G.IsStrongEdgeGeodeticAssign X P ↔
      (∀ u v, P v u = (P u v).map Walk.reverse) ∧
        (∀ u v p, P u v = some p → u ∈ X ∧ v ∈ X ∧ p.IsGeodesic) ∧
        (∀ e ∈ G.edgeSet, ∃ u v p, P u v = some p ∧ e ∈ p.edges) := Iff.rfl

/-- Reversal symmetry of a strong edge geodetic assignment. -/
theorem IsStrongEdgeGeodeticAssign.symm_map {G : SimpleGraph V} {X : Set V}
    {P : ∀ u v : V, Option (G.Walk u v)} (hP : G.IsStrongEdgeGeodeticAssign X P) (u v : V) :
    P v u = (P u v).map Walk.reverse := hP.1 u v

/-- The start vertex of any walk assigned by `P` belongs to `X`. -/
theorem IsStrongEdgeGeodeticAssign.mem_left {G : SimpleGraph V} {X : Set V}
    {P : ∀ u v : V, Option (G.Walk u v)} (hP : G.IsStrongEdgeGeodeticAssign X P)
    {u v : V} {p : G.Walk u v} (hp : P u v = some p) : u ∈ X := (hP.2.1 u v p hp).1

/-- The end vertex of any walk assigned by `P` belongs to `X`. -/
theorem IsStrongEdgeGeodeticAssign.mem_right {G : SimpleGraph V} {X : Set V}
    {P : ∀ u v : V, Option (G.Walk u v)} (hP : G.IsStrongEdgeGeodeticAssign X P)
    {u v : V} {p : G.Walk u v} (hp : P u v = some p) : v ∈ X := (hP.2.1 u v p hp).2.1

/-- Every walk assigned by a strong edge geodetic assignment is a geodesic. -/
theorem IsStrongEdgeGeodeticAssign.isGeodesic {G : SimpleGraph V} {X : Set V}
    {P : ∀ u v : V, Option (G.Walk u v)} (hP : G.IsStrongEdgeGeodeticAssign X P)
    {u v : V} {p : G.Walk u v} (hp : P u v = some p) : p.IsGeodesic := (hP.2.1 u v p hp).2.2

/-- Every edge of `G` is traversed by some walk assigned by `P`. -/
theorem IsStrongEdgeGeodeticAssign.exists_mem_edges {G : SimpleGraph V} {X : Set V}
    {P : ∀ u v : V, Option (G.Walk u v)} (hP : G.IsStrongEdgeGeodeticAssign X P)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : ∃ u v p, P u v = some p ∧ e ∈ p.edges := hP.2.2 e he

/-- A strong edge geodetic assignment for `X` remains valid for any superset `Y ⊇ X`. -/
theorem IsStrongEdgeGeodeticAssign.mono {G : SimpleGraph V} {X Y : Set V}
    {P : ∀ u v : V, Option (G.Walk u v)} (hP : G.IsStrongEdgeGeodeticAssign X P) (hXY : X ⊆ Y) :
    G.IsStrongEdgeGeodeticAssign Y P :=
  ⟨hP.symm_map,
    fun _ _ _ hp ↦ ⟨hXY (hP.mem_left hp), hXY (hP.mem_right hp), hP.isGeodesic hp⟩,
    fun _ he ↦ hP.exists_mem_edges he⟩

/-- Symmetric walk assignment induced by a partial walk family `F` defined along an asymmetric
binary relation `r : V → V → Prop`: evaluates to `F u v h` when `r u v` holds, to
`(F v u h').map Walk.reverse` when `r v u` holds, and to `none` otherwise. -/
noncomputable def asymmWalkAssign {G : SimpleGraph V} (r : V → V → Prop)
    (hr : ∀ ⦃u v⦄, r u v → ¬ r v u) (F : ∀ u v : V, r u v → Option (G.Walk u v)) (u v : V) :
    Option (G.Walk u v) := by
  classical
  exact if h : r u v then
    if h' : r v u then (hr h h').elim else F u v h
  else if h' : r v u then (F v u h').map Walk.reverse else none

/-- On pairs satisfying `r u v`, `asymmWalkAssign` returns `F u v h`. -/
@[simp] theorem asymmWalkAssign_of_rel {G : SimpleGraph V} {r : V → V → Prop}
    {hr : ∀ ⦃u v⦄, r u v → ¬ r v u} {F : ∀ u v : V, r u v → Option (G.Walk u v)} {u v : V}
    (h : r u v) : asymmWalkAssign r hr F u v = F u v h := by
  classical simp [asymmWalkAssign, h, hr h]

/-- On reversed pairs satisfying `r v u`, `asymmWalkAssign` returns `(F v u h).map Walk.reverse`. -/
@[simp] theorem asymmWalkAssign_of_rel_swap {G : SimpleGraph V} {r : V → V → Prop}
    {hr : ∀ ⦃u v⦄, r u v → ¬ r v u} {F : ∀ u v : V, r u v → Option (G.Walk u v)} {u v : V}
    (h : r v u) : asymmWalkAssign r hr F u v = (F v u h).map Walk.reverse := by
  classical have hnot : ¬ r u v := fun huv ↦ hr huv h; simp [asymmWalkAssign, h, hnot]

/-- When neither `r u v` nor `r v u` holds, `asymmWalkAssign` returns `none`. -/
@[simp] theorem asymmWalkAssign_of_not_rel {G : SimpleGraph V} {r : V → V → Prop}
    {hr : ∀ ⦃u v⦄, r u v → ¬ r v u} {F : ∀ u v : V, r u v → Option (G.Walk u v)} {u v : V}
    (h₁ : ¬ r u v) (h₂ : ¬ r v u) : asymmWalkAssign r hr F u v = none := by
  classical simp [asymmWalkAssign, h₁, h₂]

/-- `asymmWalkAssign` commutes with walk reversal on all pairs `(u, v)`. -/
theorem asymmWalkAssign_reverse {G : SimpleGraph V} (r : V → V → Prop)
    (hr : ∀ ⦃u v⦄, r u v → ¬ r v u) (F : ∀ u v : V, r u v → Option (G.Walk u v)) (u v : V) :
    asymmWalkAssign r hr F v u = (asymmWalkAssign r hr F u v).map Walk.reverse := by
  classical
  by_cases huv : r u v
  · rw [asymmWalkAssign_of_rel huv, asymmWalkAssign_of_rel_swap huv]
  · by_cases hvu : r v u
    · rw [asymmWalkAssign_of_rel hvu, asymmWalkAssign_of_rel_swap hvu, Option.map_map]
      rcases F v u hvu with _ | q <;> simp
    · rw [asymmWalkAssign_of_not_rel hvu huv, asymmWalkAssign_of_not_rel huv hvu]; rfl

/-- Characterization of `IsStrongEdgeGeodeticAssign` for `asymmWalkAssign`: it suffices to check
endpoint membership, geodesic optimality, and edge coverage on `r`-oriented pairs. -/
theorem isStrongEdgeGeodeticAssign_asymmWalkAssign {G : SimpleGraph V} {X : Set V}
    {r : V → V → Prop} {hr : ∀ ⦃u v⦄, r u v → ¬ r v u}
    {F : ∀ u v : V, r u v → Option (G.Walk u v)} :
    G.IsStrongEdgeGeodeticAssign X (asymmWalkAssign r hr F) ↔
      (∀ (u v : V) (h : r u v) (p : G.Walk u v),
        F u v h = some p → u ∈ X ∧ v ∈ X ∧ p.IsGeodesic) ∧
        (∀ e ∈ G.edgeSet, ∃ (u v : V) (h : r u v) (p : G.Walk u v),
          F u v h = some p ∧ e ∈ p.edges) := by
  classical
  refine ⟨fun hP ↦ ⟨fun u v h p hp ↦ ?_, fun e he ↦ ?_⟩,
    fun ⟨hgeo, hcov⟩ ↦ ⟨asymmWalkAssign_reverse r hr F, fun u v p hp ↦ ?_, fun e he ↦ ?_⟩⟩
  · have hp' : asymmWalkAssign r hr F u v = some p := by rwa [asymmWalkAssign_of_rel h]
    exact ⟨hP.mem_left hp', hP.mem_right hp', hP.isGeodesic hp'⟩
  · obtain ⟨u, v, p, hp, hep⟩ := hP.exists_mem_edges he
    by_cases huv : r u v
    · rw [asymmWalkAssign_of_rel huv] at hp; exact ⟨u, v, huv, p, hp, hep⟩
    · by_cases hvu : r v u
      · rw [asymmWalkAssign_of_rel_swap hvu, Option.map_eq_some_iff] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        rw [Walk.edges_reverse, List.mem_reverse] at hep
        exact ⟨v, u, hvu, q, hq, hep⟩
      · rw [asymmWalkAssign_of_not_rel huv hvu] at hp; cases hp
  · by_cases huv : r u v
    · rw [asymmWalkAssign_of_rel huv] at hp; exact hgeo u v huv p hp
    · by_cases hvu : r v u
      · rw [asymmWalkAssign_of_rel_swap hvu, Option.map_eq_some_iff] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        obtain ⟨hv, hu, hqgeo⟩ := hgeo v u hvu q hq
        exact ⟨hu, hv, hqgeo.reverse⟩
      · rw [asymmWalkAssign_of_not_rel huv hvu] at hp; cases hp
  · obtain ⟨u, v, huv, p, hp, hep⟩ := hcov e he
    exact ⟨u, v, p, (asymmWalkAssign_of_rel huv).trans hp, hep⟩

/-- Symmetric walk assignment on a linearly ordered vertex type `V`, extending a partial walk
family specified on strictly increasing pairs `u < v`. -/
noncomputable def symmWalkAssign [LinearOrder V] {G : SimpleGraph V}
    (F : ∀ u v : V, u < v → Option (G.Walk u v)) (u v : V) : Option (G.Walk u v) :=
  asymmWalkAssign (· < ·) (fun _ _ ↦ lt_asymm) F u v

/-- Definitional expansion of `SimpleGraph.symmWalkAssign` in terms of `asymmWalkAssign`. -/
theorem symmWalkAssign_def [LinearOrder V] {G : SimpleGraph V}
    (F : ∀ u v : V, u < v → Option (G.Walk u v)) (u v : V) :
    symmWalkAssign F u v = asymmWalkAssign (· < ·) (fun _ _ ↦ lt_asymm) F u v := by rfl

/-- On strictly increasing pairs `u < v`, `symmWalkAssign F u v` equals `F u v h`. -/
@[simp] theorem symmWalkAssign_of_lt [LinearOrder V] {G : SimpleGraph V}
    {F : ∀ u v : V, u < v → Option (G.Walk u v)} {u v : V} (h : u < v) :
    symmWalkAssign F u v = F u v h := asymmWalkAssign_of_rel h

/-- On strictly decreasing pairs `v < u`, `symmWalkAssign F u v` reverses `F v u h`. -/
@[simp] theorem symmWalkAssign_of_gt [LinearOrder V] {G : SimpleGraph V}
    {F : ∀ u v : V, u < v → Option (G.Walk u v)} {u v : V} (h : v < u) :
    symmWalkAssign F u v = (F v u h).map Walk.reverse := asymmWalkAssign_of_rel_swap h

/-- On diagonal pairs `(u, u)`, `symmWalkAssign F u u` is `none`. -/
@[simp] theorem symmWalkAssign_self [LinearOrder V] {G : SimpleGraph V}
    (F : ∀ u v : V, u < v → Option (G.Walk u v)) (u : V) :
    symmWalkAssign F u u = none := asymmWalkAssign_of_not_rel (lt_irrefl u) (lt_irrefl u)

/-- `symmWalkAssign` commutes with walk reversal on all pairs `(u, v)`. -/
theorem symmWalkAssign_reverse [LinearOrder V] {G : SimpleGraph V}
    (F : ∀ u v : V, u < v → Option (G.Walk u v)) (u v : V) :
    symmWalkAssign F v u = (symmWalkAssign F u v).map Walk.reverse :=
  asymmWalkAssign_reverse (· < ·) (fun _ _ ↦ lt_asymm) F u v

/-- Characterization of `IsStrongEdgeGeodeticAssign` for `symmWalkAssign` on a linearly ordered
vertex type. -/
theorem isStrongEdgeGeodeticAssign_symmWalkAssign [LinearOrder V] {G : SimpleGraph V} {X : Set V}
    {F : ∀ u v : V, u < v → Option (G.Walk u v)} :
    G.IsStrongEdgeGeodeticAssign X (symmWalkAssign F) ↔
      (∀ (u v : V) (h : u < v) (p : G.Walk u v),
        F u v h = some p → u ∈ X ∧ v ∈ X ∧ p.IsGeodesic) ∧
        (∀ e ∈ G.edgeSet, ∃ (u v : V) (h : u < v) (p : G.Walk u v),
          F u v h = some p ∧ e ∈ p.edges) :=
  isStrongEdgeGeodeticAssign_asymmWalkAssign

/-- The set of edges traversed by walks assigned to an unordered pair `q : Sym2 V` under `P`. -/
def assignedPairEdges {G : SimpleGraph V} (P : ∀ u v : V, Option (G.Walk u v)) (q : Sym2 V) :
    Set (Sym2 V) :=
  {e | ∃ u v p, q = s(u, v) ∧ P u v = some p ∧ e ∈ p.edges}

/-- Definitional expansion of `SimpleGraph.assignedPairEdges`. -/
theorem assignedPairEdges_def {G : SimpleGraph V} (P : ∀ u v : V, Option (G.Walk u v))
    (q : Sym2 V) :
    assignedPairEdges P q = {e | ∃ u v p, q = s(u, v) ∧ P u v = some p ∧ e ∈ p.edges} := by rfl

/-- Membership characterization for `SimpleGraph.assignedPairEdges`. -/
@[simp, grind =] theorem mem_assignedPairEdges_iff {G : SimpleGraph V}
    {P : ∀ u v : V, Option (G.Walk u v)} {q e : Sym2 V} :
    e ∈ assignedPairEdges P q ↔ ∃ u v p, q = s(u, v) ∧ P u v = some p ∧ e ∈ p.edges := Iff.rfl

/-- Under a strong edge geodetic assignment `P`, if `P u v = some p`, then
`assignedPairEdges P s(u, v)` is precisely the set of edges of `p`. -/
theorem IsStrongEdgeGeodeticAssign.assignedPairEdges_eq_of_eq_some {G : SimpleGraph V} {X : Set V}
    {P : ∀ u v : V, Option (G.Walk u v)} (hP : G.IsStrongEdgeGeodeticAssign X P)
    {u v : V} {p : G.Walk u v} (hp : P u v = some p) :
    assignedPairEdges P s(u, v) = {e | e ∈ p.edges} := by
  ext e; simp only [mem_assignedPairEdges_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun he ↦ ⟨u, v, p, rfl, hp, he⟩⟩
  rintro ⟨u', v', p', hq, hp', he⟩
  rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hp] at hp'; cases Option.some.inj hp'; exact he
  · rw [hP.symm_map u v, hp, Option.map_some] at hp'
    cases Option.some.inj hp'
    rwa [Walk.edges_reverse, List.mem_reverse] at he

/-- Under a strong edge geodetic assignment `P`, no edges are assigned to diagonal pairs `s(u, u)`
because every geodesic from `u` to `u` has length `0`. -/
theorem IsStrongEdgeGeodeticAssign.assignedPairEdges_diag_eq_empty {G : SimpleGraph V} {X : Set V}
    {P : ∀ u v : V, Option (G.Walk u v)} (hP : G.IsStrongEdgeGeodeticAssign X P) (u : V) :
    assignedPairEdges P s(u, u) = ∅ := by
  ext e; simp only [mem_assignedPairEdges_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨u', v', p, hq, hp, he⟩
  have huv : u' = u ∧ v' = u := by simpa [Sym2.eq_iff] using hq.symm
  rcases huv with ⟨rfl, rfl⟩
  have hlen : p.length = 0 := by
    have hgeo := hP.isGeodesic hp; rwa [Walk.isGeodesic_iff, dist_self] at hgeo
  rw [List.eq_nil_of_length_eq_zero (p.length_edges.trans hlen)] at he; cases he

/-- Under a strong edge geodetic assignment `P` for `X`, every edge of `G` belongs to
`assignedPairEdges P s(u, v)` for two distinct vertices `u, v ∈ X`. -/
theorem IsStrongEdgeGeodeticAssign.exists_offDiag_pair_mem_assignedPairEdges {G : SimpleGraph V}
    {X : Set V} {P : ∀ u v : V, Option (G.Walk u v)} (hP : G.IsStrongEdgeGeodeticAssign X P)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ ∃ p : G.Walk u v,
      P u v = some p ∧ e ∈ assignedPairEdges P s(u, v) ∧ e ∈ p.edges := by
  obtain ⟨u, v, p, hp, hep⟩ := hP.exists_mem_edges he
  have he_pair : e ∈ assignedPairEdges P s(u, v) := ⟨u, v, p, rfl, hp, hep⟩
  have hne : u ≠ v := fun h ↦ by
    subst h; rw [hP.assignedPairEdges_diag_eq_empty u] at he_pair; exact he_pair
  exact ⟨u, hP.mem_left hp, v, hP.mem_right hp, hne, p, hp, he_pair, hep⟩

/-- Under a strong edge geodetic assignment `P` for `X`, `G.edgeSet` is covered by the union of
`assignedPairEdges P q` over non-diagonal unordered pairs `q` with vertices in `X`. -/
theorem IsStrongEdgeGeodeticAssign.edgeSet_subset_biUnion_assignedPairEdges {G : SimpleGraph V}
    {X : Set V} {P : ∀ u v : V, Option (G.Walk u v)} (hP : G.IsStrongEdgeGeodeticAssign X P) :
    G.edgeSet ⊆ ⋃ q ∈ {q : Sym2 V | ¬ q.IsDiag ∧ ∀ x ∈ q, x ∈ X}, assignedPairEdges P q := by
  intro e he
  obtain ⟨u, hu, v, hv, hne, _, _, he_pair, _⟩ := hP.exists_offDiag_pair_mem_assignedPairEdges he
  refine Set.mem_iUnion₂.mpr ⟨s(u, v), ⟨(Sym2.mk_isDiag_iff).not.mpr hne, ?_⟩, he_pair⟩
  intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

end Assign

/-! ### 2. Strong Edge Geodetic Sets -/

section GeodeticSet
variable {V W : Type*}

private def sym2OrientRel (u v : V) : Prop := u ≠ v ∧ Quot.out s(u, v) = (u, v)

private lemma sym2OrientRel_asymm {u v : V} (h : sym2OrientRel u v) : ¬ sym2OrientRel v u := by
  rintro ⟨_, hvu⟩
  have heq : (u, v) = (v, u) := by rw [← h.2, Sym2.eq_swap, hvu]
  exact h.1 (Prod.mk.inj heq).1

private lemma sym2OrientRel_or_swap {u v : V} (hne : u ≠ v) :
    sym2OrientRel u v ∨ sym2OrientRel v u := by
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hne, Prod.ext h1 h2⟩
  · exact Or.inr ⟨hne.symm, Sym2.eq_swap (a := v) (b := u) ▸ Prod.ext h1 h2⟩

/-- A subset `X ⊆ V` is a **strong edge geodetic set** of `G` if `G` admits a strong edge geodetic
assignment for `X`. -/
def IsStrongEdgeGeodeticSet (G : SimpleGraph V) (X : Set V) : Prop :=
  ∃ P, G.IsStrongEdgeGeodeticAssign X P

/-- Definitional expansion of `SimpleGraph.IsStrongEdgeGeodeticSet`. -/
theorem isStrongEdgeGeodeticSet_def (G : SimpleGraph V) (X : Set V) :
    G.IsStrongEdgeGeodeticSet X = ∃ P, G.IsStrongEdgeGeodeticAssign X P := by rfl

-- `@[simp]` omitted on `isStrongEdgeGeodeticSet_iff` so `isStrongEdgeGeodeticSet_univ`,
-- `isStrongEdgeGeodeticSet_bot`, and `isStrongEdgeGeodeticSet_empty_iff` remain in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsStrongEdgeGeodeticSet`. -/
@[grind =] theorem isStrongEdgeGeodeticSet_iff {G : SimpleGraph V} {X : Set V} :
    G.IsStrongEdgeGeodeticSet X ↔ ∃ P, G.IsStrongEdgeGeodeticAssign X P := Iff.rfl

/-- The full vertex set `Set.univ` is always a strong edge geodetic set of `G` (covering every edge
by its single-edge geodesic). -/
@[simp] theorem isStrongEdgeGeodeticSet_univ (G : SimpleGraph V) :
    G.IsStrongEdgeGeodeticSet Set.univ := by
  classical
  let F : ∀ u v : V, sym2OrientRel u v → Option (G.Walk u v) :=
    fun u v _ ↦ if hadj : G.Adj u v then some (Walk.cons hadj Walk.nil) else none
  refine ⟨asymmWalkAssign sym2OrientRel (fun _ _ ↦ sym2OrientRel_asymm) F, ?_⟩
  rw [isStrongEdgeGeodeticAssign_asymmWalkAssign]
  refine ⟨fun u v _ p hp ↦ ?_, fun e he ↦ ?_⟩
  · dsimp only [F] at hp; split_ifs at hp with hadj; cases Option.some.inj hp
    exact ⟨trivial, trivial, Walk.isGeodesic_cons_nil hadj⟩
  · induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := G.mem_edgeSet.mp he
      rcases sym2OrientRel_or_swap hadj.ne with hxy | hyx
      · exact ⟨x, y, hxy, Walk.cons hadj Walk.nil, by simp [F, hadj], by simp⟩
      · exact ⟨y, x, hyx, Walk.cons hadj.symm Walk.nil, by simp [F, hadj.symm],
          by simp [Sym2.eq_swap]⟩

/-- Strong edge geodetic sets are upward closed: if `X ⊆ Y` and `X` is a strong edge geodetic set
of `G`, then `Y` is a strong edge geodetic set of `G`. -/
theorem IsStrongEdgeGeodeticSet.mono {G : SimpleGraph V} {X Y : Set V}
    (hX : G.IsStrongEdgeGeodeticSet X) (hXY : X ⊆ Y) : G.IsStrongEdgeGeodeticSet Y :=
  let ⟨P, hP⟩ := hX; ⟨P, hP.mono hXY⟩

/-- Every subset `X ⊆ V` is a strong edge geodetic set of the edgeless graph `⊥`. -/
@[simp] theorem isStrongEdgeGeodeticSet_bot (X : Set V) :
    (⊥ : SimpleGraph V).IsStrongEdgeGeodeticSet X := by
  refine ⟨fun _ _ ↦ none, fun _ _ ↦ rfl, ?_, ?_⟩
  · rintro _ _ _ ⟨⟩
  · intro e he
    induction e using Sym2.ind with
    | _ a b => exact ((⊥ : SimpleGraph V).mem_edgeSet.mp he).elim

/-- The empty set `∅` is a strong edge geodetic set of `G` if and only if `G = ⊥`. -/
@[simp] theorem isStrongEdgeGeodeticSet_empty_iff {G : SimpleGraph V} :
    G.IsStrongEdgeGeodeticSet ∅ ↔ G = ⊥ := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun h ↦ h ▸ isStrongEdgeGeodeticSet_bot ∅⟩
  ext u v; simp only [bot_adj, iff_false]; intro hadj
  obtain ⟨a, _, _, hp, _⟩ := hP.exists_mem_edges (G.mem_edgeSet.mpr hadj)
  exact hP.mem_left hp

private noncomputable def Connected.symmGeodesicWalk {G : SimpleGraph V} (hconn : G.Connected)
    (u v : V) : G.Walk u v := by
  classical
  exact if h : u = v then Walk.nil.copy rfl h
  else if sym2OrientRel u v then hconn.geodesicWalk u v
  else (hconn.geodesicWalk v u).reverse

private lemma Connected.isGeodesic_symmGeodesicWalk {G : SimpleGraph V} (hconn : G.Connected)
    (u v : V) : (hconn.symmGeodesicWalk u v).IsGeodesic := by
  classical
  dsimp only [Connected.symmGeodesicWalk]; split_ifs with huv
  · subst huv; exact Walk.isGeodesic_nil
  · exact hconn.isGeodesic_geodesicWalk u v
  · exact (hconn.isGeodesic_geodesicWalk v u).reverse

private lemma Connected.symmGeodesicWalk_reverse {G : SimpleGraph V} (hconn : G.Connected)
    (u v : V) : hconn.symmGeodesicWalk v u = (hconn.symmGeodesicWalk u v).reverse := by
  classical
  by_cases huv : u = v
  · subst huv; simp [Connected.symmGeodesicWalk]
  · have hvu : v ≠ u := Ne.symm huv
    rcases sym2OrientRel_or_swap huv with hrel | hrel
    · have hnot : ¬ sym2OrientRel v u := sym2OrientRel_asymm hrel
      simp [Connected.symmGeodesicWalk, huv, hvu, hrel, hnot]
    · have hnot : ¬ sym2OrientRel u v := sym2OrientRel_asymm hrel
      simp [Connected.symmGeodesicWalk, huv, hvu, hrel, hnot]

/-- In a connected simple graph `G`, a subset `X ⊆ V` is a strong edge geodetic set if and only if
there exists a total walk family `P : ∀ u v : V, G.Walk u v` commuting with reversal whose
restrictions to `X × X` are geodesics covering `G.edgeSet`. -/
theorem Connected.isStrongEdgeGeodeticSet_iff_total {G : SimpleGraph V} (hconn : G.Connected)
    {X : Set V} :
    G.IsStrongEdgeGeodeticSet X ↔
      ∃ P : ∀ u v : V, G.Walk u v,
        (∀ u v, P v u = (P u v).reverse) ∧
          (∀ u ∈ X, ∀ v ∈ X, (P u v).IsGeodesic) ∧
          (∀ e ∈ G.edgeSet, ∃ u ∈ X, ∃ v ∈ X, e ∈ (P u v).edges) := by
  classical
  refine ⟨fun ⟨P₀, hP₀⟩ ↦ ?_, fun ⟨P, hsym, hgeo, hcov⟩ ↦ ?_⟩
  · let P : ∀ u v : V, G.Walk u v := fun u v ↦ (P₀ u v).getD (hconn.symmGeodesicWalk u v)
    refine ⟨P, fun u v ↦ ?_, fun u _ v _ ↦ ?_, fun e he ↦ ?_⟩
    · dsimp only [P]; rw [hP₀.symm_map u v]
      rcases P₀ u v with _ | p
      · exact hconn.symmGeodesicWalk_reverse u v
      · rfl
    · dsimp only [P]
      cases hp : P₀ u v with
      | none => exact hconn.isGeodesic_symmGeodesicWalk u v
      | some p => exact hP₀.isGeodesic hp
    · obtain ⟨u, v, p, hp, hep⟩ := hP₀.exists_mem_edges he
      exact ⟨u, hP₀.mem_left hp, v, hP₀.mem_right hp, by simpa [P, hp] using hep⟩
  · let P' : ∀ u v : V, Option (G.Walk u v) :=
      fun u v ↦ if u ∈ X ∧ v ∈ X then some (P u v) else none
    refine ⟨P', fun u v ↦ ?_, fun u v p hp ↦ ?_, fun e he ↦ ?_⟩
    · dsimp only [P']
      by_cases huv : u ∈ X ∧ v ∈ X
      · simp [huv, hsym u v]
      · have hvu : ¬ (v ∈ X ∧ u ∈ X) := fun h ↦ huv ⟨h.2, h.1⟩
        simp [huv, hvu]
    · dsimp only [P'] at hp; split_ifs at hp with huv; cases Option.some.inj hp
      exact ⟨huv.1, huv.2, hgeo u huv.1 v huv.2⟩
    · obtain ⟨u, hu, v, hv, hep⟩ := hcov e he
      exact ⟨u, v, P u v, by simp [P', hu, hv], hep⟩

private lemma Iso.isStrongEdgeGeodeticSet_image {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {X : Set V} (hX : G.IsStrongEdgeGeodeticSet X) :
    H.IsStrongEdgeGeodeticSet (e '' X) := by
  obtain ⟨P, hP⟩ := hX
  let PH : ∀ x y : W, Option (H.Walk x y) := fun x y ↦
    (P (e.symm x) (e.symm y)).map fun p ↦
      (p.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)
  refine ⟨PH, fun x y ↦ ?_, fun x y q hq ↦ ?_, fun f hf ↦ ?_⟩
  · dsimp only [PH]; rw [hP.symm_map (e.symm x) (e.symm y), Option.map_map, Option.map_map]
    rcases P (e.symm x) (e.symm y) with _ | p
    · rfl
    · simp [Walk.reverse_map]
  · dsimp only [PH] at hq; rw [Option.map_eq_some_iff] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    refine ⟨⟨e.symm x, hP.mem_left hp, e.apply_symm_apply x⟩,
      ⟨e.symm y, hP.mem_right hp, e.apply_symm_apply y⟩, ?_⟩
    have hmap : (p.map e.toHom).IsGeodesic := (hP.isGeodesic hp).map_iso e
    rw [Walk.isGeodesic_iff] at hmap ⊢; simpa [e.apply_symm_apply] using hmap
  · induction f using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj (e.symm x) (e.symm y) := e.symm.map_adj_iff.mpr (H.mem_edgeSet.mp hf)
      obtain ⟨u, v, p, hp, hep⟩ := hP.exists_mem_edges (G.mem_edgeSet.mpr hadj)
      have hcov : ∀ (x' y' : W) (hu : e.symm x' = u) (hv : e.symm y' = v),
          ∃ q, PH x' y' = some q ∧ s(x, y) ∈ q.edges := by
        rintro x' y' rfl rfl
        refine ⟨(p.map e.toHom).copy (e.apply_symm_apply x') (e.apply_symm_apply y'),
          by simp [PH, hp], ?_⟩
        rw [Walk.edges_copy, Walk.edges_map, List.mem_map]
        exact ⟨s(e.symm x, e.symm y), hep, by simp [e.apply_symm_apply]⟩
      obtain ⟨q, hq, heq⟩ := hcov (e u) (e v) (e.symm_apply_apply u) (e.symm_apply_apply v)
      exact ⟨e u, e v, q, hq, heq⟩

/-- Graph isomorphism invariance of strong edge geodetic sets under set images. -/
theorem Iso.isStrongEdgeGeodeticSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (X : Set V) : H.IsStrongEdgeGeodeticSet (e '' X) ↔ G.IsStrongEdgeGeodeticSet X :=
  ⟨fun h ↦ e.toEquiv.symm_image_image X ▸ e.symm.isStrongEdgeGeodeticSet_image h,
    e.isStrongEdgeGeodeticSet_image⟩

/-- Graph isomorphism invariance of strong edge geodetic sets under set preimages. -/
theorem Iso.isStrongEdgeGeodeticSet_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (Y : Set W) :
    G.IsStrongEdgeGeodeticSet (e ⁻¹' Y) ↔ H.IsStrongEdgeGeodeticSet Y := by
  change G.IsStrongEdgeGeodeticSet (e.toEquiv ⁻¹' Y) ↔ H.IsStrongEdgeGeodeticSet Y
  rw [← e.toEquiv.image_symm_eq_preimage Y]; exact e.symm.isStrongEdgeGeodeticSet_image_iff Y

/-- Every edge traversed by a walk of length at most `2` is incident to at least one endpoint of
the walk. -/
theorem Walk.mem_or_mem_of_length_le_two_of_mem_edges {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hlen : p.length ≤ 2) {e : Sym2 V} (he : e ∈ p.edges) : u ∈ e ∨ v ∈ e := by
  cases p with
  | nil => simp at he
  | @cons _ w _ _ q =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact Or.inl (Sym2.mem_mk_left u w)
    · cases q with
      | nil => simp at he
      | cons _ r =>
        cases r with
        | nil =>
          rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
          subst he; exact Or.inr (Sym2.mem_mk_right _ _)
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega

/-- If `X` is a strong edge geodetic set of `G` and every reachable pair of vertices in `X` has
extended distance at most `2`, then `X` is a vertex cover of `G`. -/
theorem IsStrongEdgeGeodeticSet.mem_or_mem_of_adj_of_edist_le_two {G : SimpleGraph V} {X : Set V}
    (hX : G.IsStrongEdgeGeodeticSet X)
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, G.Reachable u v → G.edist u v ≤ 2)
    {a b : V} (hadj : G.Adj a b) : a ∈ X ∨ b ∈ X := by
  obtain ⟨P, hP⟩ := hX
  obtain ⟨u, v, p, hp, he⟩ := hP.exists_mem_edges (G.mem_edgeSet.mpr hadj)
  have hu : u ∈ X := hP.mem_left hp
  have hv : v ∈ X := hP.mem_right hp
  have hlen : p.length ≤ 2 := Nat.cast_le.mp <| by
    rw [(Walk.isGeodesic_iff_edist p).mp (hP.isGeodesic hp)]; exact hdiam u hu v hv ⟨p⟩
  rcases p.mem_or_mem_of_length_le_two_of_mem_edges hlen he with hu_mem | hv_mem
  · rcases Sym2.mem_iff.mp hu_mem with rfl | rfl <;> [exact Or.inl hu; exact Or.inr hu]
  · rcases Sym2.mem_iff.mp hv_mem with rfl | rfl <;> [exact Or.inl hv; exact Or.inr hv]

end GeodeticSet

/-! ### 3. Strong Edge Geodetic Number -/

section GeodeticNum
variable {V W : Type*}

/-- The **strong edge geodetic number** $\mathrm{sg_e}(G)$ of a finite simple graph `G` is the
minimum cardinality of a finite subset `U : Finset V` whose underlying set is a strong edge
geodetic set of `G`. -/
noncomputable def strongEdgeGeodeticNum [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | k ≤ Fintype.card V ∧
    ∃ U : Finset V, G.IsStrongEdgeGeodeticSet (U : Set V) ∧ U.card = k}

/-- Infimum characterization of `SimpleGraph.strongEdgeGeodeticNum`. -/
theorem strongEdgeGeodeticNum_def [Fintype V] (G : SimpleGraph V) :
    G.strongEdgeGeodeticNum =
      sInf {k : ℕ | ∃ U : Finset V, G.IsStrongEdgeGeodeticSet (U : Set V) ∧ U.card = k} := by
  rw [strongEdgeGeodeticNum]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨U, hU, hc⟩ ↦ ⟨hc ▸ U.card_le_univ, U, hU, hc⟩⟩

/-- Every finite simple graph `G` possesses a strong edge geodetic finset `U` attaining
`U.card = G.strongEdgeGeodeticNum`. -/
theorem exists_isStrongEdgeGeodeticSet_card_eq [Fintype V] (G : SimpleGraph V) :
    ∃ U : Finset V, G.IsStrongEdgeGeodeticSet (U : Set V) ∧ U.card = G.strongEdgeGeodeticNum := by
  rw [strongEdgeGeodeticNum_def]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ U : Finset V,
    G.IsStrongEdgeGeodeticSet (U : Set V) ∧ U.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

/-- If `U` is a strong edge geodetic finset of `G`, then `G.strongEdgeGeodeticNum ≤ U.card`. -/
theorem strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet [Fintype V] {G : SimpleGraph V}
    {U : Finset V} (hU : G.IsStrongEdgeGeodeticSet (U : Set V)) :
    G.strongEdgeGeodeticNum ≤ U.card := by
  rw [strongEdgeGeodeticNum_def]; exact Nat.sInf_le ⟨U, hU, rfl⟩

/-- `k ≤ G.strongEdgeGeodeticNum` if and only if `k ≤ U.card` for every strong edge geodetic finset
`U` of `G`. -/
theorem le_strongEdgeGeodeticNum_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.strongEdgeGeodeticNum ↔
      ∀ U : Finset V, G.IsStrongEdgeGeodeticSet (U : Set V) → k ≤ U.card :=
  ⟨fun hk _ hU ↦ hk.trans (strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet hU),
    fun h ↦ let ⟨U, hU, hcard⟩ := G.exists_isStrongEdgeGeodeticSet_card_eq; hcard ▸ h U hU⟩

/-- `G.strongEdgeGeodeticNum = k` if and only if `G` has a strong edge geodetic finset of
cardinality `k` and every strong edge geodetic finset has cardinality at least `k`. -/
theorem strongEdgeGeodeticNum_eq_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.strongEdgeGeodeticNum = k ↔
      (∃ U : Finset V, G.IsStrongEdgeGeodeticSet (U : Set V) ∧ U.card = k) ∧
        ∀ U : Finset V, G.IsStrongEdgeGeodeticSet (U : Set V) → k ≤ U.card :=
  ⟨fun h ↦ h ▸ ⟨G.exists_isStrongEdgeGeodeticSet_card_eq, le_strongEdgeGeodeticNum_iff.mp le_rfl⟩,
    fun ⟨⟨_, hU, hcard⟩, hle⟩ ↦ le_antisymm
      ((strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet hU).trans_eq hcard)
      (le_strongEdgeGeodeticNum_iff.mpr hle)⟩

/-- For every finite simple graph `G`, `G.strongEdgeGeodeticNum ≤ Fintype.card V`. -/
theorem strongEdgeGeodeticNum_le_card [Fintype V] (G : SimpleGraph V) :
    G.strongEdgeGeodeticNum ≤ Fintype.card V := by
  simpa using strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet (G := G) (U := Finset.univ)
    (by simp)

/-- The strong edge geodetic number of the edgeless graph `⊥` is `0`. -/
@[simp] theorem strongEdgeGeodeticNum_bot [Fintype V] :
    (⊥ : SimpleGraph V).strongEdgeGeodeticNum = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet
      (G := (⊥ : SimpleGraph V)) (U := ∅) (by simp)

/-- `G.strongEdgeGeodeticNum = 0` if and only if `G = ⊥`. -/
theorem strongEdgeGeodeticNum_eq_zero_iff [Fintype V] {G : SimpleGraph V} :
    G.strongEdgeGeodeticNum = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ strongEdgeGeodeticNum_bot⟩
  obtain ⟨U, hU, hcard⟩ := G.exists_isStrongEdgeGeodeticSet_card_eq
  rw [h0, Finset.card_eq_zero] at hcard; subst hcard; simpa using hU

/-- Every finite simple graph `G` with at least one edge (`G ≠ ⊥`) satisfies
`2 ≤ G.strongEdgeGeodeticNum`. -/
theorem two_le_strongEdgeGeodeticNum_of_ne_bot [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    2 ≤ G.strongEdgeGeodeticNum := by
  rw [le_strongEdgeGeodeticNum_iff]
  intro U ⟨P, hP⟩
  have hex : ∃ a b : V, G.Adj a b := by
    by_contra! h; apply hG; ext a b; simp [h a b]
  obtain ⟨a, b, hadj⟩ := hex
  obtain ⟨u, hu, v, hv, hne, _⟩ :=
    hP.exists_offDiag_pair_mem_assignedPairEdges (G.mem_edgeSet.mpr hadj)
  exact Finset.one_lt_card.mpr ⟨u, Finset.mem_coe.mp hu, v, Finset.mem_coe.mp hv, hne⟩

private lemma Iso.strongEdgeGeodeticNum_le [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    H.strongEdgeGeodeticNum ≤ G.strongEdgeGeodeticNum := by
  obtain ⟨U, hU, hcard⟩ := G.exists_isStrongEdgeGeodeticSet_card_eq
  let U' : Finset W := U.map e.toEquiv.toEmbedding
  have hU' : H.IsStrongEdgeGeodeticSet (U' : Set W) := by
    simpa [U', Finset.coe_map] using (e.isStrongEdgeGeodeticSet_image_iff (U : Set V)).mpr hU
  exact (strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet hU').trans_eq
    ((Finset.card_map _).trans hcard)

/-- Graph isomorphism invariance of `SimpleGraph.strongEdgeGeodeticNum`. -/
theorem Iso.strongEdgeGeodeticNum_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.strongEdgeGeodeticNum = H.strongEdgeGeodeticNum :=
  le_antisymm e.symm.strongEdgeGeodeticNum_le e.strongEdgeGeodeticNum_le

end GeodeticNum

/-! ### 4. Path-Graph Evaluations and Concrete Benchmark Witnesses -/

section Benchmarks

private lemma mem_edges_walk_pathGraph_endpoints {n : ℕ} (hn : 2 ≤ n)
    (p : (pathGraph n).Walk ⟨0, by omega⟩ ⟨n - 1, by omega⟩) {e : Sym2 (Fin n)}
    (he : e ∈ (pathGraph n).edgeSet) : e ∈ p.edges := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : (pathGraph n).Adj a b := (pathGraph n).mem_edgeSet.mp he
    rcases le_total a b with hab | hba
    · let d : (hasse (Fin n)).Dart := ⟨(a, b), hadj⟩
      have hd : d ∈ p.darts := Walk.mem_darts_hasse_of_ge_of_le_of_le p (d := d)
        (Nat.zero_le a.val) hab (by change b.val ≤ n - 1; omega)
      exact List.mem_map_of_mem hd
    · let d : (hasse (Fin n)).Dart := ⟨(b, a), hadj.symm⟩
      have hd : d ∈ p.darts := Walk.mem_darts_hasse_of_ge_of_le_of_le p (d := d)
        (Nat.zero_le b.val) hba (by change a.val ≤ n - 1; omega)
      have hmem : s(b, a) ∈ p.edges := List.mem_map_of_mem hd
      rwa [Sym2.eq_swap] at hmem

/-- For every `n ≥ 2`, the two-endpoint subset `{0, n - 1}` is a strong edge geodetic set of
`pathGraph n`. -/
theorem isStrongEdgeGeodeticSet_pathGraph_endpoints {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsStrongEdgeGeodeticSet
      ({(⟨0, by omega⟩ : Fin n), ⟨n - 1, by omega⟩} : Set (Fin n)) := by
  classical
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨n - 1, by omega⟩
  have hlt : u₀ < u₁ := by change 0 < n - 1; omega
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  let p₀ : (pathGraph n).Walk u₀ u₁ := hconn.geodesicWalk u₀ u₁
  let F : ∀ u v : Fin n, u < v → Option ((pathGraph n).Walk u v) := fun u v _ ↦
    if h : u = u₀ ∧ v = u₁ then some (p₀.copy h.1.symm h.2.symm) else none
  refine ⟨symmWalkAssign F, ?_⟩
  rw [isStrongEdgeGeodeticAssign_symmWalkAssign]
  refine ⟨fun u v _ p hp ↦ ?_, fun e he ↦ ?_⟩
  · dsimp only [F] at hp; split_ifs at hp with h; cases Option.some.inj hp
    rcases h with ⟨rfl, rfl⟩
    exact ⟨Set.mem_insert u₀ _, Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁),
      hconn.isGeodesic_geodesicWalk u₀ u₁⟩
  · exact ⟨u₀, u₁, hlt, p₀, by simp [F], mem_edges_walk_pathGraph_endpoints hn p₀ he⟩

/-- For every `n ≥ 2`, the strong edge geodetic number of `pathGraph n` equals `2`. -/
theorem strongEdgeGeodeticNum_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).strongEdgeGeodeticNum = 2 := by
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨n - 1, by omega⟩
  have hne : u₀ ≠ u₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [u₀, u₁] at hv; omega
  have hU : (pathGraph n).IsStrongEdgeGeodeticSet (({u₀, u₁} : Finset (Fin n)) : Set (Fin n)) := by
    simpa [u₀, u₁] using isStrongEdgeGeodeticSet_pathGraph_endpoints hn
  have hle : (pathGraph n).strongEdgeGeodeticNum ≤ 2 :=
    (strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet hU).trans_eq (Finset.card_pair hne)
  have hne_bot : pathGraph n ≠ ⊥ := fun hbot ↦ by
    have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp [pathGraph_adj]
    rw [hbot] at hadj; exact hadj
  exact le_antisymm hle (two_le_strongEdgeGeodeticNum_of_ne_bot hne_bot)

/-- For `n ≤ 1`, the path graph `pathGraph n` is edgeless and has strong edge geodetic number `0`.
-/
theorem strongEdgeGeodeticNum_pathGraph_of_le_one {n : ℕ} (hn : n ≤ 1) :
    (pathGraph n).strongEdgeGeodeticNum = 0 := by
  rw [strongEdgeGeodeticNum_eq_zero_iff]
  ext u v
  simp only [pathGraph_adj, bot_adj, iff_false]
  have hu := u.isLt
  have hv := v.isLt
  omega

/-- Positive witness on `pathGraph 3`: the endpoint pair `{0, 2}` is a strong edge geodetic set of
`pathGraph 3`. -/
theorem isStrongEdgeGeodeticSet_pathGraph_three_endpoints :
    (pathGraph 3).IsStrongEdgeGeodeticSet ({0, 2} : Set (Fin 3)) :=
  isStrongEdgeGeodeticSet_pathGraph_endpoints (by decide)

/-- Negative witness on `pathGraph 3`: `{0, 1}` is not a strong edge geodetic set of `pathGraph 3`
because every geodesic walk between vertices of `{0, 1}` has length at most `1` and cannot traverse
the edge `{1, 2}`. -/
theorem not_isStrongEdgeGeodeticSet_pathGraph_three_zero_one :
    ¬ (pathGraph 3).IsStrongEdgeGeodeticSet ({0, 1} : Set (Fin 3)) := by
  rintro ⟨P, hP⟩
  obtain ⟨u, v, p, hp, he⟩ := hP.exists_mem_edges
    ((pathGraph 3).mem_edgeSet.mpr (by decide : (pathGraph 3).Adj 1 2))
  have hu : u = 0 ∨ u = 1 := hP.mem_left hp
  have hv : v = 0 ∨ v = 1 := hP.mem_right hp
  have hlen : p.length ≤ 1 := by
    rw [Walk.isGeodesic_iff.mp (hP.isGeodesic hp)]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · simp
    · exact Nat.le_of_eq (dist_eq_one_iff_adj.mpr (by decide))
    · exact Nat.le_of_eq (dist_eq_one_iff_adj.mpr (by decide))
    · simp
  cases p with
  | nil => simp at he
  | @cons _ w _ hadj q =>
    cases q with
    | nil =>
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hu hv
    | cons _ _ => simp at hlen

end Benchmarks

end SimpleGraph
