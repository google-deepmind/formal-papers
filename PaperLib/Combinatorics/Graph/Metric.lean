/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Degree
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Lattice
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Extended Metric, Graph Distance, and Geodesic Walks on Multigraphs

This module develops the intrinsic extended distance (`Graph.edist`), natural-number graph distance
(`Graph.dist`), and geodesic (shortest-path) predicate (`Graph.Walk.IsGeodesic`) for multigraphs
`G : Graph α β` (allowing parallel edges and loops, and without finiteness or connectedness
assumptions).

At ambient points outside `V(G)`, `Graph.edist` evaluates to `⊤` so that `G.edist x y ≠ ⊤` holds
precisely when `G.Reachable x y`, even at `x = y`. Unlike simple graphs, a loop at `x` yields
`G.Adj x x` while `G.edist x x = 0`, so unit distance characterizes `x ≠ y ∧ G.Adj x y`. We prove
the extended triangle inequality, symmetry, subwalk and `takeUntil`/`dropUntil` optimality,
concatenation characterization of geodesics, homomorphism and isomorphism invariance, bridges to
`SimpleGraph.edist` and `SimpleGraph.dist` via `Graph.ofSimpleGraph` and `G.toSimpleGraph`, and
finiteness of fixed-length walks and geodesics on locally finite multigraphs.

## Main declarations

* `Graph.edist`, `Graph.dist`: extended (`ℕ∞`-valued) and natural-number (`ℕ`-valued) multigraph
  distances.
* `Graph.Walk.IsGeodesic`: predicate that `p : G.Walk x y` starts in `V(G)` and has minimum
  length (`p.length = G.dist x y`, equivalently `(p.length : ℕ∞) = G.edist x y`).
* `Graph.edist_ne_top_iff_reachable`, `Graph.edist_eq_zero_iff`,
  `Graph.edist_eq_one_iff_ne_and_adj`, `Graph.edist_comm`, `Graph.edist_triangle`: fundamental
  extended metric properties on multigraphs.
* `Graph.Reachable.coe_dist_eq_edist`, `Graph.Reachable.exists_walk_length_eq_dist`,
  `Graph.Reachable.exists_path_of_dist`, `Graph.Reachable.dist_triangle_left`,
  `Graph.Reachable.dist_triangle_right`: `ℕ`-distance API and geodesic path existence.
* `Graph.Walk.IsGeodesic.isPath`, `Graph.Walk.IsGeodesic.reverse`,
  `Graph.Walk.IsGeodesic.takeUntil`, `Graph.Walk.IsGeodesic.dropUntil`,
  `Graph.Walk.isGeodesic_append_iff`, `Graph.Walk.IsGeodesic.mem_support_edist_add`:
  structural decomposition of multigraph geodesics.
* `Graph.edist_ofSimpleGraph`, `Graph.dist_ofSimpleGraph`, `Graph.edist_toSimpleGraph`,
  `Graph.dist_toSimpleGraph`: distance bridges between multigraphs and simple graphs.
* `Graph.finite_walk_length_eq`, `Graph.Walk.finite_isGeodesic`: local-finiteness theorem for
  fixed-length and geodesic walk sets without global finiteness assumptions.

## References

* Itai Benjamini, Elad Tzalik, *On the Number of Shortest Paths in Graphs*, arXiv:2311.10014
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph Sym2

universe u v u' v'

namespace Graph

/-! ### Extended Distance and Natural-Number Distance -/

section Metric

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable (G : Graph α β) {H : Graph α' β'} {x y z : α}

/-- The extended distance between two vertices in a multigraph `G`, equal to the minimum length of
a walk from `x` to `y` when `x ∈ V(G)` (and `⊤` if no walk exists or `x ∉ V(G)`). -/
noncomputable def edist (x y : α) : ℕ∞ :=
  @dite _ (x ∈ V(G)) (Classical.propDecidable _)
    (fun _ ↦ ⨅ p : G.Walk x y, (p.length : ℕ∞)) (fun _ ↦ ⊤)

/-- Unfolding characterization of `Graph.edist`. -/
theorem edist_def (x y : α) :
    G.edist x y =
      @dite _ (x ∈ V(G)) (Classical.propDecidable _)
        (fun _ ↦ ⨅ p : G.Walk x y, (p.length : ℕ∞)) (fun _ ↦ ⊤) := (rfl)

/-- The natural-number graph distance `(G.edist x y).toNat` between `x` and `y` in `G` (taking
the value `0` when `x` and `y` are not mutually reachable). -/
noncomputable def dist (x y : α) : ℕ :=
  (G.edist x y).toNat

/-- Unfolding characterization of `Graph.dist`. -/
theorem dist_def (x y : α) : G.dist x y = (G.edist x y).toNat := (rfl)

variable {G}

/-- For `x ∈ V(G)`, `G.edist x y` is the infimum of cast walk lengths `G.Walk x y → ℕ∞`. -/
theorem edist_eq_sInf (hx : x ∈ V(G)) :
    G.edist x y = sInf (Set.range fun p : G.Walk x y ↦ (p.length : ℕ∞)) := by
  rw [edist_def]
  split_ifs
  rfl

/-- Outside `V(G)`, `G.edist x y` evaluates to `⊤`. -/
theorem edist_eq_top_of_notMem (hx : x ∉ V(G)) : G.edist x y = ⊤ := by
  rw [edist_def]
  split_ifs
  rfl

/-- Unreachable points have `G.edist x y = ⊤`. -/
theorem edist_eq_top_of_not_reachable (h : ¬ G.Reachable x y) : G.edist x y = ⊤ := by
  by_cases hx : x ∈ V(G)
  · have hemp : IsEmpty (G.Walk x y) := ⟨fun p ↦ h (p.reachable hx)⟩
    rw [edist_def]
    split_ifs
    exact iInf_of_empty _
  · exact edist_eq_top_of_notMem hx

/-- Finite `G.edist x y ≠ ⊤` implies `G.Reachable x y`. -/
theorem reachable_of_edist_ne_top (h : G.edist x y ≠ ⊤) : G.Reachable x y := by
  by_contra hnr
  exact h (edist_eq_top_of_not_reachable hnr)

/-- Extended distance is finite iff `x` and `y` are reachable in `G`. -/
@[simp]
theorem edist_ne_top_iff_reachable : G.edist x y ≠ ⊤ ↔ G.Reachable x y :=
  ⟨reachable_of_edist_ne_top, fun hr ↦ by
    obtain ⟨hx, ⟨p⟩⟩ := reachable_def.mp hr
    rw [edist_eq_sInf hx]
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top p.length)
      (csInf_le (OrderBot.bddBelow _) ⟨p, rfl⟩)⟩

/-- Every reachable pair admits a walk whose cast length attains `G.edist x y`. -/
theorem Reachable.exists_walk_length_eq_edist (hr : G.Reachable x y) :
    ∃ p : G.Walk x y, (p.length : ℕ∞) = G.edist x y := by
  obtain ⟨hx, hne⟩ := reachable_def.mp hr
  rw [edist_eq_sInf hx]
  exact csInf_mem (Set.range_nonempty_iff_nonempty.mpr hne)

/-- Finite extended distance implies existence of a length-minimizing walk. -/
theorem exists_walk_of_edist_ne_top (h : G.edist x y ≠ ⊤) :
    ∃ p : G.Walk x y, (p.length : ℕ∞) = G.edist x y :=
  (reachable_of_edist_ne_top h).exists_walk_length_eq_edist

/-- Extended distance is bounded above by the length of any walk starting in `V(G)`. -/
theorem edist_le (hx : x ∈ V(G)) (p : G.Walk x y) : G.edist x y ≤ p.length := by
  rw [edist_eq_sInf hx]
  exact csInf_le (OrderBot.bddBelow _) ⟨p, rfl⟩

/-- Dot-notation upper bound `G.edist x y ≤ p.length` for a walk `p` starting in `V(G)`. -/
theorem Walk.edist_le (p : G.Walk x y) (hx : x ∈ V(G)) : G.edist x y ≤ p.length :=
  Graph.edist_le hx p

/-- Extended distance vanishes iff `x = y` and `x ∈ V(G)`. -/
@[simp]
theorem edist_eq_zero_iff : G.edist x y = 0 ↔ x = y ∧ x ∈ V(G) := by
  refine ⟨fun h ↦ ?_, fun ⟨hxy, hx⟩ ↦ ?_⟩
  · have hr := reachable_of_edist_ne_top (by rw [h]; exact ENat.zero_ne_top)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    rw [h] at hp
    exact ⟨Walk.eq_of_length_eq_zero (Nat.cast_eq_zero.mp hp), hr.left_mem⟩
  · subst hxy
    exact le_antisymm (by simpa using edist_le hx (Walk.nil : G.Walk x x)) bot_le

/-- Self extended distance is `0` for every vertex `x ∈ V(G)`. -/
@[simp]
theorem edist_self {x : α} (hx : x ∈ V(G)) : G.edist x x = 0 :=
  edist_eq_zero_iff.mpr ⟨rfl, hx⟩

/-- Distinct points have strictly positive extended distance. -/
theorem edist_pos_of_ne (hne : x ≠ y) : 0 < G.edist x y :=
  pos_iff_ne_zero.mpr fun h ↦ hne (edist_eq_zero_iff.mp h).1

/-- Extended graph distance is symmetric. -/
theorem edist_comm : G.edist x y = G.edist y x := by
  by_cases hr : G.Reachable x y
  · refine le_antisymm ?_ ?_
    · obtain ⟨p, hp⟩ := hr.symm.exists_walk_length_eq_edist
      rw [← hp, ← Walk.length_reverse]
      exact edist_le hr.left_mem p.reverse
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
      rw [← hp, ← Walk.length_reverse]
      exact edist_le hr.right_mem p.reverse
  · have hnr : ¬ G.Reachable y x := fun h ↦ hr h.symm
    rw [edist_eq_top_of_not_reachable hr, edist_eq_top_of_not_reachable hnr]

/-- Triangle inequality for extended multigraph distance. -/
theorem edist_triangle : G.edist x z ≤ G.edist x y + G.edist y z := by
  by_cases hxy : G.Reachable x y
  · by_cases hyz : G.Reachable y z
    · obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_edist
      obtain ⟨q, hq⟩ := hyz.exists_walk_length_eq_edist
      rw [← hp, ← hq, ← Nat.cast_add, ← Walk.length_append]
      exact edist_le hxy.left_mem (p.append q)
    · simp [edist_eq_top_of_not_reachable hyz]
  · simp [edist_eq_top_of_not_reachable hxy]

/-- Any link between `x` and `y` gives `G.edist x y ≤ 1`. -/
theorem IsLink.edist_le_one {e : β} (h : G.IsLink e x y) : G.edist x y ≤ 1 := by
  simpa using edist_le h.left_mem h.toWalk

/-- Adjacent vertices satisfy `G.edist x y ≤ 1`. -/
theorem Adj.edist_le_one (h : G.Adj x y) : G.edist x y ≤ 1 :=
  let ⟨_, he⟩ := h; he.edist_le_one

/-- In a multigraph (possibly with loops), `G.edist x y = 1` if and only if `x ≠ y` and
`G.Adj x y`. -/
theorem edist_eq_one_iff_ne_and_adj : G.edist x y = 1 ↔ x ≠ y ∧ G.Adj x y := by
  refine ⟨fun h ↦ ?_, fun ⟨hne, hadj⟩ ↦ ?_⟩
  · have hne : x ≠ y := fun heq ↦ by
      subst heq
      have hx : x ∈ V(G) := (reachable_of_edist_ne_top (by rw [h]; exact ENat.one_ne_top)).left_mem
      rw [edist_self hx] at h
      exact zero_ne_one h
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (by rw [h]; exact ENat.one_ne_top)
    rw [h] at hp
    have hlen : p.length = 1 := Nat.cast_eq_one.mp hp
    cases p with
    | nil => simp at hlen
    | cons e hlink q =>
      simp only [Walk.length_cons, Nat.add_eq_right] at hlen
      cases Walk.eq_of_length_eq_zero hlen
      exact ⟨hne, hlink.adj⟩
  · exact le_antisymm hadj.edist_le_one (Order.one_le_iff_pos.mpr (edist_pos_of_ne hne))

/-- In a loopless multigraph, `G.edist x y = 1` iff `G.Adj x y`. -/
@[simp]
theorem edist_eq_one_iff_adj [G.Loopless] : G.edist x y = 1 ↔ G.Adj x y := by
  rw [edist_eq_one_iff_ne_and_adj]
  exact ⟨And.right, fun h ↦ ⟨h.ne, h⟩⟩

/-- For `x ∈ V(G)`, `G.dist x y` is the infimum of walk lengths `G.Walk x y → ℕ`. -/
theorem dist_eq_sInf (hx : x ∈ V(G)) :
    G.dist x y = sInf (Set.range (Walk.length : G.Walk x y → ℕ)) := by
  rw [dist_def, edist_def]
  split_ifs
  exact ENat.iInf_toNat

/-- For reachable vertices, casting `G.dist x y` to `ℕ∞` recovers `G.edist x y`. -/
@[grind =]
theorem Reachable.coe_dist_eq_edist (h : G.Reachable x y) : (G.dist x y : ℕ∞) = G.edist x y :=
  ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr h)

/-- Every reachable pair is joined by a walk of length `G.dist x y`. -/
theorem Reachable.exists_walk_length_eq_dist (hr : G.Reachable x y) :
    ∃ p : G.Walk x y, p.length = G.dist x y := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
  rw [← hr.coe_dist_eq_edist] at hp
  exact ⟨p, Nat.cast_injective hp⟩

/-- Natural-number distance is bounded above by the length of any walk starting in `V(G)`. -/
theorem dist_le (hx : x ∈ V(G)) (p : G.Walk x y) : G.dist x y ≤ p.length := by
  rw [dist_eq_sInf hx]
  exact Nat.sInf_le ⟨p, rfl⟩

/-- Dot-notation upper bound `G.dist x y ≤ p.length` for a walk `p` starting in `V(G)`. -/
theorem Walk.dist_le (p : G.Walk x y) (hx : x ∈ V(G)) : G.dist x y ≤ p.length :=
  Graph.dist_le hx p

/-- Cast `G.dist x y` never exceeds `G.edist x y`. -/
theorem natCast_dist_le_edist : (G.dist x y : ℕ∞) ≤ G.edist x y :=
  ENat.natCast_toNat_le_self _

/-- Unreachable points satisfy `G.dist x y = 0`. -/
theorem dist_eq_zero_of_not_reachable (h : ¬ G.Reachable x y) : G.dist x y = 0 := by
  rw [dist_def, edist_eq_top_of_not_reachable h, ENat.toNat_top]

/-- Characterization of when the totalized distance `G.dist x y` equals `0`. -/
@[simp]
theorem dist_eq_zero_iff_eq_or_not_reachable :
    G.dist x y = 0 ↔ (x = y ∧ x ∈ V(G)) ∨ ¬ G.Reachable x y := by
  by_cases hr : G.Reachable x y
  · rw [or_iff_left (not_not.mpr hr), ← Nat.cast_inj (R := ℕ∞), hr.coe_dist_eq_edist,
      Nat.cast_zero, edist_eq_zero_iff]
  · simp [hr, dist_eq_zero_of_not_reachable]

/-- Diagonal natural-number distance `G.dist x x` is `0`. -/
@[simp, grind =]
theorem dist_self (x : α) : G.dist x x = 0 := by
  by_cases hx : x ∈ V(G)
  · simp [hx]
  · simp [dist_eq_zero_of_not_reachable (fun h ↦ hx h.left_mem)]

/-- For reachable vertices, `G.dist x y = 0` iff `x = y`. -/
theorem Reachable.dist_eq_zero_iff (hr : G.Reachable x y) : G.dist x y = 0 ↔ x = y := by
  simp [hr, hr.left_mem]

/-- Reachable distinct vertices have strictly positive `G.dist x y`. -/
theorem Reachable.pos_dist_of_ne (h : G.Reachable x y) (hne : x ≠ y) : 0 < G.dist x y :=
  Nat.pos_of_ne_zero (fun h0 ↦ hne (h.dist_eq_zero_iff.mp h0))

/-- Natural-number graph distance is symmetric. -/
theorem dist_comm : G.dist x y = G.dist y x := by
  rw [dist_def, dist_def, edist_comm]

/-- Triangle inequality for `G.dist` assuming `G.Reachable x y`. -/
theorem Reachable.dist_triangle_left (h : G.Reachable x y) (z : α) :
    G.dist x z ≤ G.dist x y + G.dist y z := by
  by_cases hxz : G.Reachable x z
  · have hyz : G.Reachable y z := h.symm.trans hxz
    rw [← ENat.natCast_le_natCast, ENat.natCast_add, hxz.coe_dist_eq_edist,
      h.coe_dist_eq_edist, hyz.coe_dist_eq_edist]
    exact edist_triangle
  · simp [dist_eq_zero_of_not_reachable hxz]

/-- Triangle inequality for `G.dist` assuming `G.Reachable y z`. -/
theorem Reachable.dist_triangle_right (h : G.Reachable y z) (x : α) :
    G.dist x z ≤ G.dist x y + G.dist y z := by
  by_cases hxz : G.Reachable x z
  · have hxy : G.Reachable x y := hxz.trans h.symm
    rw [← ENat.natCast_le_natCast, ENat.natCast_add, hxz.coe_dist_eq_edist,
      hxy.coe_dist_eq_edist, h.coe_dist_eq_edist]
    exact edist_triangle
  · simp [dist_eq_zero_of_not_reachable hxz]

/-- In a multigraph, `G.dist x y = 1` iff `x ≠ y` and `G.Adj x y`. -/
theorem dist_eq_one_iff_ne_and_adj : G.dist x y = 1 ↔ x ≠ y ∧ G.Adj x y := by
  rw [dist_def, ENat.toNat_eq_iff (by decide), Nat.cast_one, edist_eq_one_iff_ne_and_adj]

/-- In a loopless multigraph, `G.dist x y = 1` iff `G.Adj x y`. -/
@[simp]
theorem dist_eq_one_iff_adj [G.Loopless] : G.dist x y = 1 ↔ G.Adj x y := by
  rw [dist_eq_one_iff_ne_and_adj]
  exact ⟨And.right, fun h ↦ ⟨h.ne, h⟩⟩

/-- Distances from `x` to adjacent vertices `y, z` differ by at most `1`. -/
theorem Adj.diff_dist_adj (hadj : G.Adj y z) :
    G.dist x z = G.dist x y ∨ G.dist x z = G.dist x y + 1 ∨ G.dist x z = G.dist x y - 1 := by
  by_cases hxz : G.Reachable x z
  · have hyz : G.Reachable y z := let ⟨_, he⟩ := hadj; he.reachable
    have hxy : G.Reachable x y := hxz.trans hyz.symm
    have h1 : G.dist y z ≤ 1 := by
      rw [dist_def]
      exact ENat.toNat_le_of_le_natCast (by simpa using hadj.edist_le_one)
    have h2 : G.dist z y ≤ 1 := by
      rw [dist_def]
      exact ENat.toNat_le_of_le_natCast (by simpa using hadj.symm.edist_le_one)
    have hle1 : G.dist x z ≤ G.dist x y + G.dist y z := hyz.dist_triangle_right x
    have hle2 : G.dist x y ≤ G.dist x z + G.dist z y := hxz.dist_triangle_left y
    omega
  · have hnxy : ¬ G.Reachable x y := fun h ↦ hxz (h.trans (let ⟨_, he⟩ := hadj; he.reachable))
    simp [dist_eq_zero_of_not_reachable hxz, dist_eq_zero_of_not_reachable hnxy]

end Metric

/-! ### Geodesic Walks, Paths, Subwalk Optimality, and Morphisms -/

section Geodesics

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G G' : Graph α β} {H : Graph α' β'} {x y z v : α}

/-- A multigraph walk `p : G.Walk x y` is geodesic if it starts at an actual vertex of `G` and
attains the minimum walk length `G.dist x y`. -/
def Walk.IsGeodesic (p : G.Walk x y) : Prop :=
  x ∈ V(G) ∧ p.length = G.dist x y

/-- Unfolding characterization of `Graph.Walk.IsGeodesic`. -/
theorem Walk.isGeodesic_def (p : G.Walk x y) :
    p.IsGeodesic ↔ x ∈ V(G) ∧ p.length = G.dist x y := Iff.rfl

/-- Characterization of `Graph.Walk.IsGeodesic`. -/
@[grind =]
theorem Walk.isGeodesic_iff (p : G.Walk x y) :
    p.IsGeodesic ↔ x ∈ V(G) ∧ p.length = G.dist x y := Iff.rfl

/-- A walk `p : G.Walk x y` is geodesic iff `(p.length : ℕ∞) = G.edist x y`. -/
theorem Walk.isGeodesic_iff_coe_length_eq_edist (p : G.Walk x y) :
    p.IsGeodesic ↔ (p.length : ℕ∞) = G.edist x y := by
  refine ⟨fun ⟨hx, hlen⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [hlen, (p.reachable hx).coe_dist_eq_edist]
  · have hr : G.Reachable x y := reachable_of_edist_ne_top (h ▸ ENat.natCast_ne_top p.length)
    exact ⟨hr.left_mem, Nat.cast_injective (h.trans hr.coe_dist_eq_edist.symm)⟩

/-- A walk `p : G.Walk x y` from `x ∈ V(G)` is geodesic iff no walk from `x` to `y` is shorter. -/
theorem Walk.isGeodesic_iff_forall_le (p : G.Walk x y) :
    p.IsGeodesic ↔ x ∈ V(G) ∧ ∀ q : G.Walk x y, p.length ≤ q.length := by
  refine ⟨fun ⟨hx, hp⟩ ↦ ⟨hx, fun q ↦ hp ▸ Graph.dist_le hx q⟩, fun ⟨hx, hle⟩ ↦ ?_⟩
  obtain ⟨q, hq⟩ := (p.reachable hx).exists_walk_length_eq_dist
  exact ⟨hx, le_antisymm (hq ▸ hle q) (Graph.dist_le hx p)⟩

/-- Endpoints of a geodesic walk are mutually reachable. -/
theorem Walk.IsGeodesic.reachable {p : G.Walk x y} (hp : p.IsGeodesic) : G.Reachable x y :=
  p.reachable hp.1

/-- A geodesic walk has length equal to `G.dist x y`. -/
theorem Walk.IsGeodesic.length_eq_dist {p : G.Walk x y} (hp : p.IsGeodesic) :
    p.length = G.dist x y := hp.2

/-- Cast length of a geodesic walk equals `G.edist x y`. -/
theorem Walk.IsGeodesic.coe_length_eq_edist {p : G.Walk x y} (hp : p.IsGeodesic) :
    (p.length : ℕ∞) = G.edist x y :=
  (Walk.isGeodesic_iff_coe_length_eq_edist p).mp hp

/-- The trivial walk at `x` is geodesic iff `x ∈ V(G)`. -/
@[simp]
theorem Walk.isGeodesic_nil_iff {x : α} : (Walk.nil : G.Walk x x).IsGeodesic ↔ x ∈ V(G) := by
  simp [Walk.isGeodesic_iff]

/-- Endpoint coercion preserves geodesicity of a walk. -/
@[simp]
theorem Walk.isGeodesic_copy {x y x' y' : α} (p : G.Walk x y) (hx : x = x') (hy : y = y') :
    (p.copy hx hy).IsGeodesic ↔ p.IsGeodesic := by
  subst hx hy
  simp

/-- Any walk from `x ∈ V(G)` attaining `G.dist x y` is a simple path (has nodup support). -/
theorem Walk.isPath_of_length_eq_dist (p : G.Walk x y) (hx : x ∈ V(G))
    (hp : p.length = G.dist x y) : p.IsPath := by
  classical
  have hle : p.length ≤ p.bypass.length := by
    rw [hp]
    exact Graph.dist_le hx p.bypass
  have hbp : p.bypass = p := by
    have hlen : p.bypass.length = p.length := le_antisymm (Walk.length_bypass_le_length p) hle
    exact Walk.ext_edges ((Walk.edges_bypass_sublist_edges p).eq_of_length (by
      rw [Walk.length_edges, Walk.length_edges, hlen]))
  rw [← hbp]
  exact Walk.bypass_isPath p

/-- Every geodesic walk is a simple path. -/
theorem Walk.IsGeodesic.isPath {p : G.Walk x y} (hp : p.IsGeodesic) : p.IsPath :=
  Walk.isPath_of_length_eq_dist p hp.1 hp.2

/-- Reachable vertices are joined by a simple path of length `G.dist x y`. -/
theorem Reachable.exists_path_of_dist (hr : G.Reachable x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = G.dist x y := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact ⟨p, Walk.isPath_of_length_eq_dist p hr.left_mem hp, hp⟩

/-- Reachable vertices are joined by a geodesic walk. -/
theorem Reachable.exists_isGeodesic (hr : G.Reachable x y) :
    ∃ p : G.Walk x y, p.IsGeodesic := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact ⟨p, hr.left_mem, hp⟩

/-- The reverse of a geodesic walk is geodesic. -/
theorem Walk.IsGeodesic.reverse {p : G.Walk x y} (hp : p.IsGeodesic) : p.reverse.IsGeodesic := by
  rw [Walk.isGeodesic_iff_coe_length_eq_edist, Walk.length_reverse, edist_comm]
  exact hp.coe_length_eq_edist

/-- Walk reversal preserves geodesicity. -/
@[simp]
theorem Walk.isGeodesic_reverse {p : G.Walk x y} : p.reverse.IsGeodesic ↔ p.IsGeodesic :=
  ⟨fun h ↦ by simpa using h.reverse, Walk.IsGeodesic.reverse⟩

/-- The left factor of a geodesic concatenation is geodesic. -/
theorem Walk.IsGeodesic.append_left {p : G.Walk x v} {q : G.Walk v y}
    (hpq : (p.append q).IsGeodesic) : p.IsGeodesic := by
  have hx : x ∈ V(G) := hpq.1
  refine ⟨hx, le_antisymm ?_ (Graph.dist_le hx p)⟩
  by_contra! hgt
  obtain ⟨r, hr⟩ := (p.reachable hx).exists_walk_length_eq_dist
  have hlen : (r.append q).length < (p.append q).length := by
    rw [Walk.length_append, Walk.length_append, hr]
    omega
  exact hlen.not_ge ((Walk.isGeodesic_iff_forall_le _).mp hpq |>.2 (r.append q))

/-- The right factor of a geodesic concatenation is geodesic. -/
theorem Walk.IsGeodesic.append_right {p : G.Walk x v} {q : G.Walk v y}
    (hpq : (p.append q).IsGeodesic) : q.IsGeodesic := by
  have hrev : (q.reverse.append p.reverse).IsGeodesic := by
    rw [← Walk.reverse_append]
    exact hpq.reverse
  exact Walk.isGeodesic_reverse.mp hrev.append_left

/-- A concatenation `p.append q` is geodesic iff both factors are geodesic and extended distances
add along the midpoint. -/
theorem Walk.isGeodesic_append_iff {p : G.Walk x v} {q : G.Walk v y} :
    (p.append q).IsGeodesic ↔
      p.IsGeodesic ∧ q.IsGeodesic ∧ G.edist x v + G.edist v y = G.edist x y := by
  constructor
  · intro hpq
    have hp := hpq.append_left
    have hq := hpq.append_right
    refine ⟨hp, hq, ?_⟩
    rw [← hp.coe_length_eq_edist, ← hq.coe_length_eq_edist, ← hpq.coe_length_eq_edist,
      Walk.length_append, Nat.cast_add]
  · rintro ⟨hp, hq, hadd⟩
    rw [Walk.isGeodesic_iff_coe_length_eq_edist, Walk.length_append, Nat.cast_add,
      hp.coe_length_eq_edist, hq.coe_length_eq_edist, hadd]

/-- The prefix `p.takeUntil v hv` of a geodesic walk `p` is geodesic. -/
theorem Walk.IsGeodesic.takeUntil [DecidableEq α] {p : G.Walk x y} (hp : p.IsGeodesic)
    (hv : v ∈ p.support) : (p.takeUntil v hv).IsGeodesic := by
  have hp' : ((p.takeUntil v hv).append (p.dropUntil v hv)).IsGeodesic := by
    rwa [Walk.takeUntil_append_dropUntil]
  exact hp'.append_left

/-- The suffix `p.dropUntil v hv` of a geodesic walk `p` is geodesic. -/
theorem Walk.IsGeodesic.dropUntil [DecidableEq α] {p : G.Walk x y} (hp : p.IsGeodesic)
    (hv : v ∈ p.support) : (p.dropUntil v hv).IsGeodesic := by
  have hp' : ((p.takeUntil v hv).append (p.dropUntil v hv)).IsGeodesic := by
    rwa [Walk.takeUntil_append_dropUntil]
  exact hp'.append_right

/-- Extended distances add at every vertex `v ∈ p.support` along a geodesic walk `p`. -/
theorem Walk.IsGeodesic.mem_support_edist_add {p : G.Walk x y} (hp : p.IsGeodesic)
    (hv : v ∈ p.support) : G.edist x v + G.edist v y = G.edist x y := by
  classical
  have hp' : ((p.takeUntil v hv).append (p.dropUntil v hv)).IsGeodesic := by
    rwa [Walk.takeUntil_append_dropUntil]
  exact (Walk.isGeodesic_append_iff.mp hp').2.2

/-- Natural-number distances add at every vertex `v ∈ p.support` along a geodesic walk `p`. -/
theorem Walk.IsGeodesic.mem_support_dist_add {p : G.Walk x y} (hp : p.IsGeodesic)
    (hv : v ∈ p.support) : G.dist x v + G.dist v y = G.dist x y := by
  classical
  have h1 := hp.takeUntil hv
  have h2 := hp.dropUntil hv
  rw [← h1.length_eq_dist, ← h2.length_eq_dist, ← hp.length_eq_dist, ← Walk.length_append,
    Walk.takeUntil_append_dropUntil]

/-- Every multigraph homomorphism is `1`-Lipschitz for `Graph.edist` on `V(G)`. -/
theorem Hom.edist_le (φ : G.Hom H) {x y : V(G)} :
    H.edist (φ.vertexFun x) (φ.vertexFun y) ≤ G.edist x.val y.val := by
  by_cases hxy : G.Reachable x.val y.val
  · obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_edist
    rw [← hp, ← φ.length_mapWalk p x.property]
    exact Graph.edist_le (φ.vertexFun x).property (φ.mapWalk p x.property)
  · rw [edist_eq_top_of_not_reachable hxy]
    exact le_top

/-- Multigraph isomorphisms preserve `Graph.edist`. -/
@[simp]
theorem Iso.edist_eq (Φ : G.Iso H) (x y : V(G)) :
    H.edist (Φ.vertexEquiv x) (Φ.vertexEquiv y) = G.edist x.val y.val := by
  refine le_antisymm ?_ ?_
  · have h := Φ.toHom.edist_le (x := x) (y := y)
    rwa [Φ.toHom_vertexFun x, Φ.toHom_vertexFun y] at h
  · have h := Φ.symm.toHom.edist_le (x := Φ.vertexEquiv x) (y := Φ.vertexEquiv y)
    rwa [Φ.symm.toHom_vertexFun, Φ.symm.toHom_vertexFun,
      Φ.symm_vertexEquiv_apply_vertexEquiv, Φ.symm_vertexEquiv_apply_vertexEquiv] at h

/-- Multigraph isomorphisms preserve `Graph.dist`. -/
@[simp]
theorem Iso.dist_eq (Φ : G.Iso H) (x y : V(G)) :
    H.dist (Φ.vertexEquiv x) (Φ.vertexEquiv y) = G.dist x.val y.val := by
  rw [dist_def, dist_def, Φ.edist_eq]

/-- Passing to a supergraph `G ≤ G'` cannot increase `Graph.edist`. -/
@[gcongr]
theorem edist_anti (h : G ≤ G') {x y : α} : G'.edist x y ≤ G.edist x y := by
  by_cases hx : x ∈ V(G)
  · have hx' : x ∈ V(G') := h.vertexSet_mono hx
    by_cases hxy : G.Reachable x y
    · obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_edist
      rw [← hp, ← Walk.length_mapLe (h := h) p]
      exact edist_le hx' (p.mapLe h)
    · rw [edist_eq_top_of_not_reachable hxy]
      exact le_top
  · rw [edist_eq_top_of_notMem hx]
    exact le_top

end Geodesics

/-! ### SimpleGraph Bridges and Locally Finite Walk Finiteness -/

section BridgesAndFiniteness

variable {α : Type u} {β : Type v} {x y : α}

/-- Extended distance in `Graph.ofSimpleGraph H` agrees with `SimpleGraph.edist H`. -/
@[simp]
theorem edist_ofSimpleGraph (H : SimpleGraph α) (x y : α) :
    (Graph.ofSimpleGraph H).edist x y = H.edist x y := by
  refine le_antisymm ?_ ?_
  · by_cases hxy : H.Reachable x y
    · obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_edist
      rw [← hp, ← SimpleGraph.Walk.length_toGraph]
      exact edist_le (by simp) p.toGraph
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hxy]
      exact le_top
  · by_cases hxy : (Graph.ofSimpleGraph H).Reachable x y
    · obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_edist
      rw [← hp, ← Walk.length_toSimpleGraph]
      exact SimpleGraph.edist_le p.toSimpleGraph
    · rw [edist_eq_top_of_not_reachable hxy]
      exact le_top

/-- Natural-number distance in `Graph.ofSimpleGraph H` agrees with `SimpleGraph.dist H`. -/
@[simp]
theorem dist_ofSimpleGraph (H : SimpleGraph α) (x y : α) :
    (Graph.ofSimpleGraph H).dist x y = H.dist x y := by
  rw [dist_def, edist_ofSimpleGraph, SimpleGraph.dist]

/-- A simple-graph walk `p` lifts to a geodesic multigraph walk iff `p.length = H.dist x y`. -/
theorem Walk.isGeodesic_toGraph_iff {H : SimpleGraph α} (p : H.Walk x y) :
    p.toGraph.IsGeodesic ↔ p.length = H.dist x y := by
  simp [Walk.isGeodesic_iff]

/-- A walk `p` in `Graph.ofSimpleGraph H` projects to a geodesic simple-graph walk iff `p` is
geodesic. -/
theorem Walk.isGeodesic_toSimpleGraph_iff {H : SimpleGraph α}
    (p : (Graph.ofSimpleGraph H).Walk x y) :
    p.toSimpleGraph.length = H.dist x y ↔ p.IsGeodesic := by
  simp [Walk.isGeodesic_iff]

private theorem edist_toSimpleGraph_le_path_length (G : Graph α β) {a c : α}
    (p : G.Walk a c) (hp : p.IsPath) (ha : a ∈ V(G)) (hc : c ∈ V(G)) :
    G.toSimpleGraph.edist ⟨a, ha⟩ ⟨c, hc⟩ ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c e h q ih =>
    have hne_ab : a ≠ b := by
      intro hab
      subst hab
      exact absurd q.start_mem_support ((Walk.isPath_cons e h q).mp hp).2
    have hbV : b ∈ V(G) := h.right_mem
    have hqpath : q.IsPath := ((Walk.isPath_cons e h q).mp hp).1
    have hadj : G.toSimpleGraph.Adj ⟨a, ha⟩ ⟨b, hbV⟩ :=
      (G.toSimpleGraph_adj ⟨a, ha⟩ ⟨b, hbV⟩).mpr ⟨fun heq ↦ hne_ab (congrArg Subtype.val heq), e, h⟩
    have h1 : G.toSimpleGraph.edist ⟨a, ha⟩ ⟨b, hbV⟩ = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    calc G.toSimpleGraph.edist ⟨a, ha⟩ ⟨c, hc⟩
        ≤ G.toSimpleGraph.edist ⟨a, ha⟩ ⟨b, hbV⟩ +
            G.toSimpleGraph.edist ⟨b, hbV⟩ ⟨c, hc⟩ := SimpleGraph.edist_triangle
      _ ≤ 1 + (q.length : ℕ∞) := by rw [h1]; exact add_le_add le_rfl (ih hqpath hbV hc)
      _ = ((Walk.cons e h q).length : ℕ∞) := by simp [add_comm]

/-- Passing to the underlying simple graph `G.toSimpleGraph` on `V(G)` preserves `edist`. -/
@[simp]
theorem edist_toSimpleGraph (G : Graph α β) (u v : V(G)) :
    G.toSimpleGraph.edist u v = G.edist u.val v.val := by
  refine le_antisymm ?_ ?_
  · by_cases huv : G.Reachable u.val v.val
    · obtain ⟨p, hp⟩ := huv.exists_path_of_dist
      rw [← huv.coe_dist_eq_edist, ← hp.2]
      exact edist_toSimpleGraph_le_path_length G p hp.1 u.property v.property
    · rw [edist_eq_top_of_not_reachable huv]
      exact le_top
  · by_cases huv : G.toSimpleGraph.Reachable u v
    · obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_edist
      rw [← hp, ← SimpleGraph.Walk.length_liftToGraph]
      exact edist_le u.property p.liftToGraph
    · rw [SimpleGraph.edist_eq_top_of_not_reachable huv]
      exact le_top

/-- Passing to the underlying simple graph `G.toSimpleGraph` on `V(G)` preserves `dist`. -/
@[simp]
theorem dist_toSimpleGraph (G : Graph α β) (u v : V(G)) :
    G.toSimpleGraph.dist u v = G.dist u.val v.val := by
  rw [SimpleGraph.dist, edist_toSimpleGraph, dist_def]

/-- Lifting a walk `p` in `G.toSimpleGraph` yields a geodesic walk in `G` iff `p` attains
`G.toSimpleGraph.dist u v`. -/
theorem Walk.isGeodesic_liftToGraph_iff {G : Graph α β} {u v : V(G)}
    (p : G.toSimpleGraph.Walk u v) :
    p.liftToGraph.IsGeodesic ↔ p.length = G.toSimpleGraph.dist u v := by
  simp [Walk.isGeodesic_iff, u.property]

private theorem finite_sigma_walk_length_eq (G : Graph α β)
    (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite) (k : ℕ) :
    ∀ x : α, x ∈ V(G) → ({w : Σ y : α, G.Walk x y | w.2.length = k}).Finite := by
  classical
  induction k with
  | zero =>
    intro x _
    refine (Set.finite_singleton (⟨x, Walk.nil⟩ : Σ y : α, G.Walk x y)).subset ?_
    rintro ⟨y, p⟩ hp
    simp only [Set.mem_ofPred_eq] at hp
    cases p with
    | nil => rfl
    | cons _ _ _ => simp at hp
  | succ k ih =>
    intro x hx
    let S : Set (Σ y : α, G.Walk x y) :=
      ⋃ e ∈ G.incidenceSet x, ⋃ (w : {z : α // G.IsLink e x z}),
        (fun u : Σ y : α, G.Walk w.val y ↦ ⟨u.1, Walk.cons e w.property u.2⟩) ''
          {u : Σ y : α, G.Walk w.val y | u.2.length = k}
    have hSfin : S.Finite := by
      refine (hfin x hx).biUnion fun e _ ↦ ?_
      have : Subsingleton {z : α // G.IsLink e x z} :=
        ⟨fun a b ↦ Subtype.ext (a.property.right_unique b.property)⟩
      exact Set.finite_iUnion fun w ↦ (ih w.val w.property.right_mem).image _
    refine hSfin.subset ?_
    rintro ⟨y, p⟩ hp
    simp only [Set.mem_ofPred_eq] at hp
    cases p with
    | nil => simp at hp
    | @cons _ w _ e h q =>
      simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hp
      refine Set.mem_biUnion ((G.mem_incidenceSet x e).mpr h.inc_left) ?_
      refine Set.mem_iUnion.mpr ⟨⟨w, h⟩, ?_⟩
      exact ⟨⟨y, q⟩, hp, rfl⟩

/-- If every vertex reachable from `x` (in fact, every `v ∈ V(G)`) has a finite incidence set,
there are only finitely many walks of length `k` from `x` to `y`. -/
theorem finite_walk_length_eq (G : Graph α β) (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite)
    (hx : x ∈ V(G)) (y : α) (k : ℕ) :
    ({p : G.Walk x y | p.length = k}).Finite := by
  let f : G.Walk x y → Σ z : α, G.Walk x z := fun p ↦ ⟨y, p⟩
  have hinj : Function.Injective f := fun p q h ↦ by
    cases h
    rfl
  refine Set.Finite.of_finite_image
    ((finite_sigma_walk_length_eq G hfin k x hx).subset ?_) hinj.injOn
  rintro ⟨z, p⟩ ⟨q, hq, hfz⟩
  cases hfz
  exact hq

/-- On any locally finite multigraph (every `v ∈ V(G)` has finite incidence set), there are only
finitely many geodesic walks from `x` to `y`. -/
theorem Walk.finite_isGeodesic (G : Graph α β) (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite)
    (x y : α) : ({p : G.Walk x y | p.IsGeodesic}).Finite := by
  by_cases hx : x ∈ V(G)
  · exact (finite_walk_length_eq G hfin hx y (G.dist x y)).subset fun _ hp ↦ hp.2
  · suffices h : ({p : G.Walk x y | p.IsGeodesic}) = ∅ by
      rw [h]
      exact Set.finite_empty
    exact Set.eq_empty_of_forall_notMem fun p hp ↦ hx hp.1

/-- Under a uniform extended-degree bound `∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)`, there are only
finitely many geodesic walks from `x` to `y`. -/
theorem Walk.finite_isGeodesic_of_eDegree_le (G : Graph α β) (Δ : ℕ)
    (hdeg : ∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) (x y : α) :
    ({p : G.Walk x y | p.IsGeodesic}).Finite :=
  Walk.finite_isGeodesic G
    (fun v hv ↦ (G.finite_incidenceSet_iff_eDegree_lt_top v).mpr
      (lt_of_le_of_lt (hdeg v hv) (ENat.natCast_lt_top Δ)))
    x y

end BridgesAndFiniteness

/-! ### Non-Vacuity and Multigraph Witnesses -/

section Witnesses

/-- On the 3-edge banana multigraph `Graph.banana 0 1 Set.univ` (`Fin 2`, `Fin 3`), the distance
between `0` and `1` is `1` and there are exactly `3` geodesic walks from `0` to `1`. -/
theorem edist_banana_ne_eq_one :
    let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))
    G.edist 0 1 = 1 ∧ G.dist 0 1 = 1 ∧ ({p : G.Walk 0 1 | p.IsGeodesic}).ncard = 3 := by
  classical
  dsimp only
  set G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hadj : G.Adj 0 1 := ⟨(0 : Fin 3), by simp [G]⟩
  have hed : G.edist 0 1 = 1 := edist_eq_one_iff_ne_and_adj.mpr ⟨h01, hadj⟩
  have hd : G.dist 0 1 = 1 := by simp [dist_def, hed]
  let f : Fin 3 → {p : G.Walk 0 1 | p.IsGeodesic} := fun e ↦
    ⟨Walk.cons e (by simp [G]) .nil,
      ⟨by simp [G], by simp [hd]⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · have he := congrArg (fun x ↦ x.val.edges) hab
      simpa [f] using he
    · have hlen : p.length = 1 := hp.2.trans hd
      cases p with
      | @cons _ w _ e h q =>
        simp only [Walk.length_cons, Nat.add_eq_right] at hlen
        cases Walk.eq_of_length_eq_zero hlen
        have hq : q = .nil := Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hlen)
        subst hq
        exact ⟨e, Subtype.ext (by simp [f])⟩
  have hcard : ({p : G.Walk 0 1 | p.IsGeodesic}).ncard = 3 := by
    rw [← Nat.card_coe_set_eq, (Nat.card_congr (Equiv.ofBijective f hbij)).symm]
    simp
  exact ⟨hed, hd, hcard⟩

/-- On a single-loop bouquet `Graph.bouquet 0 Set.univ`, `G.Adj 0 0` holds while `G.edist 0 0 = 0`,
showing that `x ≠ y` is essential in `Graph.edist_eq_one_iff_ne_and_adj`. -/
theorem edist_bouquet_self_eq_zero :
    let G := Graph.bouquet (0 : Fin 2) (Set.univ : Set (Fin 1))
    G.Adj 0 0 ∧ G.edist 0 0 = 0 := by
  dsimp only
  set G := Graph.bouquet (0 : Fin 2) (Set.univ : Set (Fin 1))
  refine ⟨⟨(0 : Fin 1), by simp [G]⟩, edist_self (by simp [G])⟩

/-- On an edgeless multigraph, distinct points have `G.edist x y = ⊤` and `G.dist x y = 0`. -/
theorem edist_noEdge_of_ne_eq_top {X : Set (Fin 2)} {x y : Fin 2} (hne : x ≠ y) :
    (Graph.noEdge X (Fin 1)).edist x y = ⊤ ∧ (Graph.noEdge X (Fin 1)).dist x y = 0 := by
  have hnr : ¬ (Graph.noEdge X (Fin 1)).Reachable x y := by
    intro hr
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
    cases p with
    | nil => exact hne rfl
    | cons _ h _ => simp at h
  exact ⟨edist_eq_top_of_not_reachable hnr, dist_eq_zero_of_not_reachable hnr⟩

end Witnesses

end Graph
