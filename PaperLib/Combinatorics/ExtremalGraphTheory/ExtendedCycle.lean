module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ENat.Lattice
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-!
# Extended Cycles, Path Order, Independent Degree Sums, and Dirac's Bound

This module develops the unified cycle and path theory needed for generalized cycle domination on
finite and arbitrary simple graphs under standard Lean axioms:

1. **Extended cycles (`SimpleGraph.ExtCycle`)**: vertices as cycles of order `1`, edges as cycles
   of order `2`, and simple graph cycles (`Walk.IsCycle`) as cycles of order `≥ 3`, together with
   `SimpleGraph.HasExtCycleOfLength` and `SimpleGraph.extCircumference`.
2. **Longest path orders (`SimpleGraph.HasPathOfOrder`, `SimpleGraph.longestPathOrder`)**:
   vertex-count path existence and longest path order, with `extCircumference ≤ longestPathOrder`
   and finite characterizations for empty and edgeless graphs.
3. **Cycle domination classes**: `IsLongest`, `IsHamiltonian`, `IsDominating`, `IsDCycle`,
   `IsPDCycle`, and `IsCDCycle`, together with their characterizations via `extCircumference` and
   `longestPathOrder` on `G.induce C.vertsᶜ`.
4. **Independent degree-sum invariant (`SimpleGraph.indepDegreeSum`)**: minimum degree sum over
   `k`-element independent sets (`⊤ : ℕ∞` when `G.indepNum < k`), matching `G.minDegree` at
   `k = 1`.
5. **Dirac's cycle bound**: every finite simple graph with `2 ≤ G.minDegree` contains a simple
   cycle of length at least `G.minDegree + 1` (`SimpleGraph.minDegree_add_one_le_circumference`),
   and every nonempty finite simple graph satisfies
   `G.minDegree + 1 ≤ G.extCircumference` (`SimpleGraph.minDegree_add_one_le_extCircumference`).

## Main declarations

* `SimpleGraph.ExtCycle`, `SimpleGraph.ExtCycle.verts`, `SimpleGraph.ExtCycle.order`,
  `SimpleGraph.ExtCycle.order_eq_ncard_verts`, `SimpleGraph.ExtCycle.map`: extended cycles and
  order/vertex-set API.
* `SimpleGraph.HasExtCycleOfLength`, `SimpleGraph.extCircumference`,
  `SimpleGraph.extCircumference_eq_circumference_of_not_isAcyclic`,
  `SimpleGraph.extCircumference_le_one_iff`, `SimpleGraph.extCircumference_eq_zero_iff`: extended
  cycle existence and circumference.
* `SimpleGraph.HasPathOfOrder`, `SimpleGraph.longestPathOrder`,
  `SimpleGraph.extCircumference_le_longestPathOrder`, `SimpleGraph.longestPathOrder_le_one_iff`,
  `SimpleGraph.longestPathOrder_eq_zero_iff`: path-order existence and longest path order.
* `SimpleGraph.ExtCycle.IsLongest`, `SimpleGraph.exists_extCycle_isLongest`,
  `SimpleGraph.ExtCycle.IsHamiltonian`, `SimpleGraph.ExtCycle.IsDominating`,
  `SimpleGraph.ExtCycle.IsDCycle`, `SimpleGraph.ExtCycle.IsPDCycle`,
  `SimpleGraph.ExtCycle.IsCDCycle`: generalized domination predicates and characterizations.
* `SimpleGraph.indepDegreeSum`, `SimpleGraph.indepDegreeSum_eq_top_of_indepNum_lt`,
  `SimpleGraph.indepDegreeSum_one_eq_minDegree`: independent-set degree-sum invariant.
* `SimpleGraph.nontrivial_of_one_le_minDegree`, `SimpleGraph.minDegree_add_one_le_circumference`,
  `SimpleGraph.minDegree_add_one_le_extCircumference`,
  `SimpleGraph.minDegree_add_one_le_extCircumference_of_one_le`: Dirac's `δ + 1` cycle bound.

## References

* Zhora Nikoghosyan, *A Note on Large Cycles in Graphs Around Conjectures of Bondy and Jung*,
  arXiv:2211.16446 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Extended cycles (`order 1, 2, ≥ 3`) and extended circumference -/

section ExtendedCycles

universe u v

/-- An *extended cycle* in a simple graph `G`: either a single vertex (order `1`), an edge
(order `2`), or a simple closed cycle walk `p.IsCycle` (order `p.length ≥ 3`). -/
inductive ExtCycle {V : Type u} (G : SimpleGraph V) : Type u
  | vertex (v : V) : ExtCycle G
  | edge {u v : V} (h : G.Adj u v) : ExtCycle G
  | cycle {u : V} (p : G.Walk u u) (hp : p.IsCycle) : ExtCycle G

/-- The set of vertices lying on an extended cycle `C`. -/
def ExtCycle.verts {V : Type u} {G : SimpleGraph V} : G.ExtCycle → Set V
  | .vertex v => {v}
  | .edge (u := u) (v := v) _ => {u, v}
  | .cycle p _ => p.toSubgraph.verts

/-- Vertex set of a single-vertex extended cycle. -/
@[simp]
theorem ExtCycle.verts_vertex {V : Type u} {G : SimpleGraph V} (v : V) :
    (ExtCycle.vertex (G := G) v).verts = {v} := by rfl

/-- Vertex set of a single-edge extended cycle. -/
@[simp]
theorem ExtCycle.verts_edge {V : Type u} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (ExtCycle.edge (G := G) h).verts = {u, v} := by rfl

/-- Vertex set of a simple closed-walk extended cycle. -/
@[simp]
theorem ExtCycle.verts_cycle {V : Type u} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (hp : p.IsCycle) : (ExtCycle.cycle p hp).verts = p.toSubgraph.verts := by rfl

/-- The order (number of vertices) of an extended cycle `C`. -/
def ExtCycle.order {V : Type u} {G : SimpleGraph V} : G.ExtCycle → ℕ
  | .vertex _ => 1
  | .edge _ => 2
  | .cycle p _ => p.length

/-- Order of a single-vertex extended cycle. -/
@[simp]
theorem ExtCycle.order_vertex {V : Type u} {G : SimpleGraph V} (v : V) :
    (ExtCycle.vertex (G := G) v).order = 1 := by rfl

/-- Order of a single-edge extended cycle. -/
@[simp]
theorem ExtCycle.order_edge {V : Type u} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (ExtCycle.edge (G := G) h).order = 2 := by rfl

/-- Order of a simple closed-walk extended cycle. -/
@[simp]
theorem ExtCycle.order_cycle {V : Type u} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (hp : p.IsCycle) : (ExtCycle.cycle p hp).order = p.length := by rfl

/-- Every extended cycle has order at least `1`. -/
theorem ExtCycle.one_le_order {V : Type u} {G : SimpleGraph V} (C : G.ExtCycle) :
    1 ≤ C.order := by
  cases C with
  | vertex _ => simp
  | edge _ => simp
  | cycle p hp => have := hp.three_le_length; simp; omega

/-- The vertex set of every extended cycle is nonempty. -/
theorem ExtCycle.verts_nonempty {V : Type u} {G : SimpleGraph V} (C : G.ExtCycle) :
    C.verts.Nonempty := by
  cases C with
  | vertex v => exact ⟨v, rfl⟩
  | @edge u _ _ => exact ⟨u, by simp⟩
  | cycle p _ => exact ⟨_, p.mem_verts_toSubgraph.mpr p.start_mem_support⟩

/-- The vertex set of every extended cycle is finite. -/
theorem ExtCycle.verts_finite {V : Type u} {G : SimpleGraph V} (C : G.ExtCycle) :
    C.verts.Finite := by
  cases C with
  | vertex v => exact Set.finite_singleton v
  | @edge u v _ => exact Set.toFinite {u, v}
  | cycle p _ =>
    have hsub : p.toSubgraph.verts = {x | x ∈ p.support} := by
      ext x; exact p.mem_verts_toSubgraph
    rw [ExtCycle.verts_cycle, hsub]
    exact List.finite_toSet p.support

/-- The order of an extended cycle equals the cardinality `ncard` of its vertex set. -/
theorem ExtCycle.order_eq_ncard_verts {V : Type u} {G : SimpleGraph V} (C : G.ExtCycle) :
    C.order = C.verts.ncard := by
  classical
  cases C with
  | vertex v => simp
  | edge h =>
    rw [ExtCycle.order_edge, ExtCycle.verts_edge, Set.ncard_pair h.ne]
  | cycle p hp =>
    rw [ExtCycle.order_cycle, ExtCycle.verts_cycle]
    have hset : p.toSubgraph.verts = (p.support.tail.toFinset : Set V) := by
      ext x
      rw [p.mem_verts_toSubgraph, Finset.mem_coe, List.mem_toFinset]
      constructor
      · intro hx
        rw [← p.cons_support_tail hp.not_nil, p.support_tail_of_not_nil hp.not_nil,
          List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact p.end_mem_tail_support hp.not_nil
        · exact hmem
      · exact List.mem_of_mem_tail
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup,
      List.length_tail, p.length_support, Nat.add_sub_cancel]

/-- Transport an extended cycle along an injective graph homomorphism. -/
def ExtCycle.map {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) : G.ExtCycle → H.ExtCycle
  | .vertex v => .vertex (f v)
  | .edge h => .edge (f.map_rel h)
  | .cycle p hp => .cycle (p.map f) (hp.map hf)

/-- Mapping an extended cycle along an injective homomorphism preserves its order. -/
@[simp]
theorem ExtCycle.order_map {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (C : G.ExtCycle) :
    (C.map f hf).order = C.order := by
  cases C <;> simp [ExtCycle.map]

/-- Vertex set of a mapped extended cycle is the image of the original vertex set. -/
@[simp]
theorem ExtCycle.verts_map {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (C : G.ExtCycle) :
    (C.map f hf).verts = f '' C.verts := by
  cases C with
  | vertex v => simp [ExtCycle.map]
  | edge h => simp [ExtCycle.map]
  | cycle p hp =>
    ext y
    simp only [ExtCycle.map, ExtCycle.verts_cycle, Walk.mem_verts_toSubgraph,
      Walk.support_map, List.mem_map, Set.mem_image]

/-- Pull back an extended cycle whose vertices lie in `s : Set V` to `G.induce s`. -/
def ExtCycle.induce {V : Type u} {G : SimpleGraph V} (s : Set V)
    (C : G.ExtCycle) (hC : C.verts ⊆ s) : (G.induce s).ExtCycle :=
  match C with
  | .vertex v => .vertex ⟨v, hC rfl⟩
  | .edge (u := u) (v := v) h =>
    .edge (show (G.induce s).Adj ⟨u, hC (by simp)⟩ ⟨v, hC (by simp)⟩ from h)
  | .cycle p hp =>
    .cycle (p.induce s fun x hx ↦ hC (p.mem_verts_toSubgraph.mpr hx))
      (by
        have hmap : ((p.induce s fun x hx ↦
            hC (p.mem_verts_toSubgraph.mpr hx)).map (Embedding.induce s).toHom).IsCycle := by
          simpa using hp
        exact Walk.IsCycle.of_map hmap)

/-- Pulling back an extended cycle into an induced subgraph preserves its order. -/
@[simp]
theorem ExtCycle.order_induce {V : Type u} {G : SimpleGraph V} (s : Set V)
    (C : G.ExtCycle) (hC : C.verts ⊆ s) : (C.induce s hC).order = C.order := by
  cases C with
  | vertex _ => rfl
  | edge _ => rfl
  | cycle p hp =>
    let q := p.induce s fun x hx ↦ hC (p.mem_verts_toSubgraph.mpr hx)
    change q.length = p.length
    calc q.length
        = (q.map (Embedding.induce s).toHom).length := (Walk.length_map _ _).symm
      _ = p.length := congrArg Walk.length (Walk.map_induce _ _)

/-- A simple graph `G` has an extended cycle of order `m`. -/
def HasExtCycleOfLength {V : Type u} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ C : G.ExtCycle, C.order = m

/-- Definitional expansion of `SimpleGraph.HasExtCycleOfLength`. -/
theorem hasExtCycleOfLength_def {V : Type u} (G : SimpleGraph V) (m : ℕ) :
    G.HasExtCycleOfLength m = ∃ C : G.ExtCycle, C.order = m := by rfl

/-- Logical characterization of `SimpleGraph.HasExtCycleOfLength`. -/
@[simp, grind =]
theorem hasExtCycleOfLength_iff {V : Type u} (G : SimpleGraph V) (m : ℕ) :
    G.HasExtCycleOfLength m ↔ ∃ C : G.ExtCycle, C.order = m := by rfl

/-- A graph contains an extended cycle of order `1` if and only if its vertex type is nonempty. -/
theorem hasExtCycleOfLength_one_iff {V : Type u} {G : SimpleGraph V} :
    G.HasExtCycleOfLength 1 ↔ Nonempty V := by
  constructor
  · rintro ⟨C, _⟩
    exact ⟨C.verts_nonempty.some⟩
  · rintro ⟨v⟩
    exact ⟨.vertex v, rfl⟩

/-- A graph contains an extended cycle of order `2` if and only if it has at least one edge. -/
theorem hasExtCycleOfLength_two_iff {V : Type u} {G : SimpleGraph V} :
    G.HasExtCycleOfLength 2 ↔ ∃ u v : V, G.Adj u v := by
  constructor
  · rintro ⟨C, hC⟩
    cases C with
    | vertex _ => simp at hC
    | @edge u v h => exact ⟨u, v, h⟩
    | cycle p hp => have := hp.three_le_length; simp at hC; omega
  · rintro ⟨u, v, h⟩
    exact ⟨.edge h, rfl⟩

/-- For `3 ≤ m`, extended cycles of order `m` coincide with ordinary simple graph cycles of
length `m`. -/
theorem hasExtCycleOfLength_iff_hasCycleOfLength {V : Type u} {G : SimpleGraph V}
    {m : ℕ} (hm : 3 ≤ m) :
    G.HasExtCycleOfLength m ↔ G.HasCycleOfLength m := by
  constructor
  · rintro ⟨C, hC⟩
    cases C with
    | vertex _ => simp at hC; omega
    | edge _ => simp at hC; omega
    | cycle p hp => exact ⟨_, p, hp, hC⟩
  · rintro ⟨u, p, hp, hlen⟩
    exact ⟨.cycle p hp, hlen⟩

/-- Every ordinary cycle of length `m` is an extended cycle of order `m`. -/
theorem HasCycleOfLength.hasExtCycleOfLength {V : Type u} {G : SimpleGraph V} {m : ℕ}
    (h : G.HasCycleOfLength m) : G.HasExtCycleOfLength m :=
  (hasExtCycleOfLength_iff_hasCycleOfLength h.three_le).mpr h

/-- Every extended cycle order is at least `1`. -/
theorem HasExtCycleOfLength.one_le {V : Type u} {G : SimpleGraph V} {m : ℕ}
    (h : G.HasExtCycleOfLength m) : 1 ≤ m := by
  obtain ⟨C, rfl⟩ := h
  exact C.one_le_order

/-- On a finite graph, every extended cycle order is bounded above by `Nat.card V`. -/
theorem HasExtCycleOfLength.le_natCard {V : Type u} [Finite V] {G : SimpleGraph V} {m : ℕ}
    (h : G.HasExtCycleOfLength m) : m ≤ Nat.card V := by
  obtain ⟨C, rfl⟩ := h
  rw [C.order_eq_ncard_verts, ← Set.ncard_univ V]
  exact Set.ncard_le_ncard (Set.subset_univ _)

/-- Injective graph homomorphisms preserve `HasExtCycleOfLength`. -/
theorem HasExtCycleOfLength.map {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f) {m : ℕ}
    (h : G.HasExtCycleOfLength m) : H.HasExtCycleOfLength m := by
  obtain ⟨C, rfl⟩ := h
  exact ⟨C.map f hf, C.order_map f hf⟩

/-- Graph isomorphisms preserve and reflect `HasExtCycleOfLength`. -/
theorem Iso.hasExtCycleOfLength_iff {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {m : ℕ} :
    G.HasExtCycleOfLength m ↔ H.HasExtCycleOfLength m :=
  ⟨fun h ↦ h.map e.toHom e.injective, fun h ↦ h.map e.symm.toHom e.symm.injective⟩

/-- The *extended circumference* of a simple graph `G`: the supremum in `ℕ` of the orders of
extended cycles in `G` (`0` if `V` is empty, `1` if `V` is nonempty and `G = ⊥`, `2` if `G` is
acyclic with at least one edge, and `G.circumference` otherwise). -/
noncomputable def extCircumference {V : Type u} (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | G.HasExtCycleOfLength m}

/-- Definitional expansion of `SimpleGraph.extCircumference`. -/
theorem extCircumference_def {V : Type u} (G : SimpleGraph V) :
    G.extCircumference = sSup {m : ℕ | G.HasExtCycleOfLength m} := by rfl

private lemma bddAbove_hasExtCycleOfLength {V : Type u} [Finite V] (G : SimpleGraph V) :
    BddAbove {m : ℕ | G.HasExtCycleOfLength m} :=
  ⟨Nat.card V, fun _ hm ↦ hm.le_natCard⟩

/-- On a finite graph, the order of any extended cycle is at most `G.extCircumference`. -/
theorem HasExtCycleOfLength.le_extCircumference {V : Type u} [Finite V]
    {G : SimpleGraph V} {m : ℕ} (h : G.HasExtCycleOfLength m) :
    m ≤ G.extCircumference :=
  le_csSup (bddAbove_hasExtCycleOfLength G) h

/-- The order of an extended cycle `C` in a finite graph is at most `G.extCircumference`. -/
theorem ExtCycle.order_le_extCircumference {V : Type u} [Finite V]
    {G : SimpleGraph V} (C : G.ExtCycle) : C.order ≤ G.extCircumference :=
  HasExtCycleOfLength.le_extCircumference ⟨C, rfl⟩

/-- On a finite graph, `G.extCircumference ≤ Nat.card V`. -/
theorem extCircumference_le_natCard {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.extCircumference ≤ Nat.card V :=
  csSup_le' fun _ hm ↦ hm.le_natCard

/-- Upper-bound characterization of `G.extCircumference` on a finite graph. -/
theorem extCircumference_le_iff {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℕ} :
    G.extCircumference ≤ ℓ ↔ ∀ m : ℕ, G.HasExtCycleOfLength m → m ≤ ℓ :=
  ⟨fun h _ hm ↦ hm.le_extCircumference.trans h, fun h ↦ csSup_le' h⟩

/-- Every nonempty finite graph has an extended cycle of order `G.extCircumference`. -/
theorem exists_extCycle_order_eq_extCircumference {V : Type u} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : G.HasExtCycleOfLength G.extCircumference :=
  Nat.sSup_mem ⟨1, hasExtCycleOfLength_one_iff.mpr inferInstance⟩
    (bddAbove_hasExtCycleOfLength G)

/-- A finite graph has extended circumference `0` if and only if its vertex type is empty. -/
@[simp]
theorem extCircumference_eq_zero_iff {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.extCircumference = 0 ↔ IsEmpty V := by
  constructor
  · intro h
    by_contra hne
    rw [not_isEmpty_iff] at hne
    have h1 : 1 ≤ G.extCircumference :=
      (hasExtCycleOfLength_one_iff.mpr hne).le_extCircumference
    omega
  · intro hempty
    have he : {m : ℕ | G.HasExtCycleOfLength m} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨C, _⟩
      exact hempty.false C.verts_nonempty.some
    rw [extCircumference_def, he, sSup_empty, Nat.bot_eq_zero]

/-- A finite graph has extended circumference at most `1` if and only if it is edgeless. -/
theorem extCircumference_le_one_iff {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.extCircumference ≤ 1 ↔ G = ⊥ := by
  constructor
  · intro h
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    have h2 : 2 ≤ G.extCircumference :=
      (hasExtCycleOfLength_two_iff.mpr ⟨u, v, hadj⟩).le_extCircumference
    omega
  · rintro rfl
    rw [extCircumference_le_iff]
    rintro m ⟨C, rfl⟩
    cases C with
    | vertex _ => simp
    | edge h => exact absurd h (by simp)
    | cycle p hp => exact absurd (hp.isCircuit.ne_bot) (by simp)

/-- In a finite graph, ordinary circumference is at most extended circumference. -/
theorem circumference_le_extCircumference {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.circumference ≤ G.extCircumference := by
  by_cases h : G.IsAcyclic
  · rw [circumference_eq_zero_of_isAcyclic h]
    exact Nat.zero_le _
  · exact (hasCycleOfLength_circumference h).hasExtCycleOfLength.le_extCircumference

/-- In a non-acyclic finite graph, `G.extCircumference = G.circumference`. -/
theorem extCircumference_eq_circumference_of_not_isAcyclic {V : Type u} [Finite V]
    {G : SimpleGraph V} (h : ¬ G.IsAcyclic) :
    G.extCircumference = G.circumference := by
  refine le_antisymm ?_ (circumference_le_extCircumference G)
  rw [extCircumference_le_iff]
  intro m hm
  rcases Nat.lt_or_ge m 3 with hlt | hge
  · exact (by omega : m ≤ 3).trans (three_le_circumference h)
  · exact ((hasExtCycleOfLength_iff_hasCycleOfLength hge).mp hm).le_circumference

/-- Graph isomorphisms preserve `SimpleGraph.extCircumference`. -/
theorem Iso.extCircumference_eq {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.extCircumference = H.extCircumference := by
  simp only [extCircumference_def, e.hasExtCycleOfLength_iff]

end ExtendedCycles

/-! ### 2. Longest path order -/

section LongestPaths

universe u v

/-- A simple graph `G` contains a simple path on `m` vertices (`p.IsPath` with
`p.support.length = m`). -/
def HasPathOfOrder {V : Type u} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = m

/-- Definitional expansion of `SimpleGraph.HasPathOfOrder`. -/
theorem hasPathOfOrder_def {V : Type u} (G : SimpleGraph V) (m : ℕ) :
    G.HasPathOfOrder m = ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = m := by rfl

/-- Logical characterization of `SimpleGraph.HasPathOfOrder`. -/
@[simp, grind =]
theorem hasPathOfOrder_iff {V : Type u} (G : SimpleGraph V) (m : ℕ) :
    G.HasPathOfOrder m ↔ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = m := by rfl

/-- Every simple path order is at least `1`. -/
theorem HasPathOfOrder.one_le {V : Type u} {G : SimpleGraph V} {m : ℕ}
    (h : G.HasPathOfOrder m) : 1 ≤ m := by
  obtain ⟨_, _, p, _, rfl⟩ := h
  rw [Walk.length_support]
  exact Nat.le_add_left 1 p.length

/-- A graph has a path of order `1` if and only if its vertex type is nonempty. -/
theorem hasPathOfOrder_one_iff {V : Type u} {G : SimpleGraph V} :
    G.HasPathOfOrder 1 ↔ Nonempty V := by
  constructor
  · rintro ⟨u, _⟩; exact ⟨u⟩
  · rintro ⟨u⟩; exact ⟨u, u, .nil, Walk.IsPath.nil, rfl⟩

/-- A graph has a path of order `2` if and only if it has at least one edge. -/
theorem hasPathOfOrder_two_iff {V : Type u} {G : SimpleGraph V} :
    G.HasPathOfOrder 2 ↔ ∃ u v : V, G.Adj u v := by
  constructor
  · rintro ⟨u, v, p, _, hlen⟩
    cases p with
    | nil => simp at hlen
    | cons h _ => exact ⟨u, _, h⟩
  · rintro ⟨u, v, h⟩
    exact ⟨u, v, h.toWalk, h.isPath_toWalk, rfl⟩

/-- On a finite graph, any path order is bounded above by `Nat.card V`. -/
theorem HasPathOfOrder.le_natCard {V : Type u} [Finite V] {G : SimpleGraph V} {m : ℕ}
    (h : G.HasPathOfOrder m) : m ≤ Nat.card V := by
  cases nonempty_fintype V
  obtain ⟨_, _, p, hp, rfl⟩ := h
  rw [Nat.card_eq_fintype_card]
  exact hp.support_nodup.length_le_card

/-- Injective graph homomorphisms preserve `HasPathOfOrder`. -/
theorem HasPathOfOrder.map {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {m : ℕ} (h : G.HasPathOfOrder m) :
    H.HasPathOfOrder m := by
  obtain ⟨u, v, p, hp, rfl⟩ := h
  exact ⟨f u, f v, p.map f, hp.map hf, by simp⟩

/-- Graph isomorphisms preserve and reflect `HasPathOfOrder`. -/
theorem Iso.hasPathOfOrder_iff {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {m : ℕ} :
    G.HasPathOfOrder m ↔ H.HasPathOfOrder m :=
  ⟨fun h ↦ h.map e.toHom e.injective, fun h ↦ h.map e.symm.toHom e.symm.injective⟩

/-- Every extended cycle of order `m` yields a simple path on `m` vertices. -/
theorem HasExtCycleOfLength.hasPathOfOrder {V : Type u} {G : SimpleGraph V} {m : ℕ}
    (h : G.HasExtCycleOfLength m) : G.HasPathOfOrder m := by
  obtain ⟨C, rfl⟩ := h
  cases C with
  | vertex v => exact ⟨v, v, .nil, Walk.IsPath.nil, rfl⟩
  | edge h => exact ⟨_, _, h.toWalk, h.isPath_toWalk, rfl⟩
  | cycle p hp =>
    refine ⟨_, _, p.tail, hp.isPath_tail, ?_⟩
    rw [ExtCycle.order_cycle, Walk.length_support, Walk.length_tail_add_one hp.not_nil]

/-- The *longest path order* of a simple graph `G`: the supremum in `ℕ` of vertex counts of
simple paths in `G` (`0` when `V` is empty). -/
noncomputable def longestPathOrder {V : Type u} (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | G.HasPathOfOrder m}

/-- Definitional expansion of `SimpleGraph.longestPathOrder`. -/
theorem longestPathOrder_def {V : Type u} (G : SimpleGraph V) :
    G.longestPathOrder = sSup {m : ℕ | G.HasPathOfOrder m} := by rfl

private lemma bddAbove_hasPathOfOrder {V : Type u} [Finite V] (G : SimpleGraph V) :
    BddAbove {m : ℕ | G.HasPathOfOrder m} :=
  ⟨Nat.card V, fun _ hm ↦ hm.le_natCard⟩

/-- On a finite graph, any path order is at most `G.longestPathOrder`. -/
theorem HasPathOfOrder.le_longestPathOrder {V : Type u} [Finite V] {G : SimpleGraph V} {m : ℕ}
    (h : G.HasPathOfOrder m) : m ≤ G.longestPathOrder :=
  le_csSup (bddAbove_hasPathOfOrder G) h

/-- On a finite graph, `G.longestPathOrder ≤ Nat.card V`. -/
theorem longestPathOrder_le_natCard {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.longestPathOrder ≤ Nat.card V :=
  csSup_le' fun _ hm ↦ hm.le_natCard

/-- Upper-bound characterization of `G.longestPathOrder` on a finite graph. -/
theorem longestPathOrder_le_iff {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℕ} :
    G.longestPathOrder ≤ ℓ ↔ ∀ m : ℕ, G.HasPathOfOrder m → m ≤ ℓ :=
  ⟨fun h _ hm ↦ hm.le_longestPathOrder.trans h, fun h ↦ csSup_le' h⟩

/-- On a finite graph, `G.extCircumference ≤ G.longestPathOrder`. -/
theorem extCircumference_le_longestPathOrder {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.extCircumference ≤ G.longestPathOrder :=
  extCircumference_le_iff.mpr fun _ hm ↦ hm.hasPathOfOrder.le_longestPathOrder

/-- A finite graph has longest path order `0` if and only if its vertex type is empty. -/
@[simp]
theorem longestPathOrder_eq_zero_iff {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.longestPathOrder = 0 ↔ IsEmpty V := by
  constructor
  · intro h
    by_contra hne
    rw [not_isEmpty_iff] at hne
    have h1 : 1 ≤ G.longestPathOrder :=
      (hasPathOfOrder_one_iff.mpr hne).le_longestPathOrder
    omega
  · intro hempty
    have he : {m : ℕ | G.HasPathOfOrder m} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, _⟩
      exact hempty.false u
    rw [longestPathOrder_def, he, sSup_empty, Nat.bot_eq_zero]

/-- A finite graph has longest path order at most `1` if and only if it is edgeless. -/
theorem longestPathOrder_le_one_iff {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.longestPathOrder ≤ 1 ↔ G = ⊥ := by
  constructor
  · intro h
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    have h2 : 2 ≤ G.longestPathOrder :=
      (hasPathOfOrder_two_iff.mpr ⟨u, v, hadj⟩).le_longestPathOrder
    omega
  · rintro rfl
    rw [longestPathOrder_le_iff]
    rintro m ⟨u, v, p, _, rfl⟩
    cases p with
    | nil => simp
    | cons h _ => exact absurd h (by simp)

/-- Graph isomorphisms preserve `SimpleGraph.longestPathOrder`. -/
theorem Iso.longestPathOrder_eq {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.longestPathOrder = H.longestPathOrder := by
  simp only [longestPathOrder_def, e.hasPathOfOrder_iff]

end LongestPaths

/-! ### 3. Cycle domination classes (`Hamilton`, `Dominating`, `D_λ`, `PD_λ`, `CD_λ`) -/

section CycleDominationClasses

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- An extended cycle `C` in `G` is *longest* if its order equals `G.extCircumference`. -/
def ExtCycle.IsLongest (C : G.ExtCycle) : Prop :=
  C.order = G.extCircumference

/-- Definitional expansion of `SimpleGraph.ExtCycle.IsLongest`. -/
theorem ExtCycle.isLongest_def (C : G.ExtCycle) :
    C.IsLongest = (C.order = G.extCircumference) := by rfl

/-- Logical characterization of `SimpleGraph.ExtCycle.IsLongest`. -/
@[simp, grind =]
theorem ExtCycle.isLongest_iff (C : G.ExtCycle) :
    C.IsLongest ↔ C.order = G.extCircumference := by rfl

/-- An extended cycle `C` in a finite graph is longest iff every extended cycle has order at most
`C.order`. -/
theorem ExtCycle.isLongest_iff_forall_le [Finite V] (C : G.ExtCycle) :
    C.IsLongest ↔ ∀ D : G.ExtCycle, D.order ≤ C.order := by
  constructor
  · intro h D
    rw [(C.isLongest_iff).mp h]
    exact D.order_le_extCircumference
  · intro h
    exact le_antisymm C.order_le_extCircumference
      (extCircumference_le_iff.mpr fun _ ⟨D, hD⟩ ↦ hD ▸ h D)

/-- Every nonempty finite simple graph contains an extended cycle attaining `G.extCircumference`. -/
theorem exists_extCycle_isLongest [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ C : G.ExtCycle, C.IsLongest :=
  G.exists_extCycle_order_eq_extCircumference

/-- An extended cycle `C` is a *Hamilton cycle* (under extended cycles) if
`C.verts = Set.univ`. -/
def ExtCycle.IsHamiltonian (C : G.ExtCycle) : Prop :=
  C.verts = Set.univ

/-- Definitional expansion of `SimpleGraph.ExtCycle.IsHamiltonian`. -/
theorem ExtCycle.isHamiltonian_def (C : G.ExtCycle) :
    C.IsHamiltonian = (C.verts = Set.univ) := by rfl

/-- Logical characterization of `SimpleGraph.ExtCycle.IsHamiltonian`. -/
@[simp, grind =]
theorem ExtCycle.isHamiltonian_iff (C : G.ExtCycle) :
    C.IsHamiltonian ↔ C.verts = Set.univ := by rfl

/-- An extended cycle `C` is Hamiltonian iff `(G.induce C.vertsᶜ).extCircumference = 0`. -/
theorem ExtCycle.isHamiltonian_iff_extCircumference_delete_eq_zero [Finite V]
    (C : G.ExtCycle) :
    C.IsHamiltonian ↔ (G.induce C.vertsᶜ).extCircumference = 0 := by
  rw [ExtCycle.isHamiltonian_iff, extCircumference_eq_zero_iff, isEmpty_subtype]
  simp [Set.eq_univ_iff_forall]

/-- An extended cycle `C` is Hamiltonian iff `(G.induce C.vertsᶜ).longestPathOrder = 0`. -/
theorem ExtCycle.isHamiltonian_iff_longestPathOrder_delete_eq_zero [Finite V]
    (C : G.ExtCycle) :
    C.IsHamiltonian ↔ (G.induce C.vertsᶜ).longestPathOrder = 0 := by
  rw [ExtCycle.isHamiltonian_iff, longestPathOrder_eq_zero_iff, isEmpty_subtype]
  simp [Set.eq_univ_iff_forall]

/-- An extended cycle `C` is a *dominating cycle* if `C.vertsᶜ` is an independent set in `G`. -/
def ExtCycle.IsDominating (C : G.ExtCycle) : Prop :=
  G.IsIndepSet C.vertsᶜ

/-- Definitional expansion of `SimpleGraph.ExtCycle.IsDominating`. -/
theorem ExtCycle.isDominating_def (C : G.ExtCycle) :
    C.IsDominating = G.IsIndepSet C.vertsᶜ := by rfl

/-- Logical characterization of `SimpleGraph.ExtCycle.IsDominating`. -/
@[simp, grind =]
theorem ExtCycle.isDominating_iff (C : G.ExtCycle) :
    C.IsDominating ↔ G.IsIndepSet C.vertsᶜ := by rfl

private theorem induce_eq_bot_iff_isIndepSet (s : Set V) :
    G.induce s = ⊥ ↔ G.IsIndepSet s := by
  constructor
  · intro h x hx y hy hxy hadj
    have : (G.induce s).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
    rw [h] at this
    exact this
  · intro h
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
    intro hadj
    exact h hx hy hadj.ne hadj

/-- An extended cycle `C` is dominating iff `(G.induce C.vertsᶜ).extCircumference ≤ 1`. -/
theorem ExtCycle.isDominating_iff_extCircumference_delete_le_one [Finite V]
    (C : G.ExtCycle) :
    C.IsDominating ↔ (G.induce C.vertsᶜ).extCircumference ≤ 1 := by
  rw [ExtCycle.isDominating_iff, extCircumference_le_one_iff, induce_eq_bot_iff_isIndepSet]

/-- An extended cycle `C` is dominating iff `(G.induce C.vertsᶜ).longestPathOrder ≤ 1`. -/
theorem ExtCycle.isDominating_iff_longestPathOrder_delete_le_one [Finite V]
    (C : G.ExtCycle) :
    C.IsDominating ↔ (G.induce C.vertsᶜ).longestPathOrder ≤ 1 := by
  rw [ExtCycle.isDominating_iff, longestPathOrder_le_one_iff, induce_eq_bot_iff_isIndepSet]

/-- An extended cycle `C` is a *`D_λ`-cycle* if every connected component of `G - C` has at most
`λ - 1` vertices. -/
def ExtCycle.IsDCycle (C : G.ExtCycle) (lam : ℕ) : Prop :=
  ∀ H : (G.induce C.vertsᶜ).ConnectedComponent, Nat.card H.supp ≤ lam - 1

/-- Definitional expansion of `SimpleGraph.ExtCycle.IsDCycle`. -/
theorem ExtCycle.isDCycle_def (C : G.ExtCycle) (lam : ℕ) :
    C.IsDCycle lam =
      ∀ H : (G.induce C.vertsᶜ).ConnectedComponent, Nat.card H.supp ≤ lam - 1 := by rfl

/-- Logical characterization of `SimpleGraph.ExtCycle.IsDCycle`. -/
@[simp, grind =]
theorem ExtCycle.isDCycle_iff (C : G.ExtCycle) (lam : ℕ) :
    C.IsDCycle lam ↔
      ∀ H : (G.induce C.vertsᶜ).ConnectedComponent, Nat.card H.supp ≤ lam - 1 := by rfl

/-- An extended cycle `C` is a `D_1`-cycle if and only if it is Hamiltonian. -/
theorem ExtCycle.isDCycle_one_iff [Finite V] (C : G.ExtCycle) :
    C.IsDCycle 1 ↔ C.IsHamiltonian := by
  rw [ExtCycle.isDCycle_iff, ExtCycle.isHamiltonian_iff, Set.eq_univ_iff_forall]
  constructor
  · intro h x
    by_contra hx
    let H := (G.induce C.vertsᶜ).connectedComponentMk ⟨x, hx⟩
    have hcard := h H
    have hpos : 1 ≤ Nat.card H.supp := by
      have : Nonempty H.supp := ⟨⟨⟨x, hx⟩, rfl⟩⟩
      exact Finite.card_pos
    omega
  · intro h H
    obtain ⟨⟨x, hx⟩, _⟩ := H.nonempty_supp
    exact (hx (h x)).elim

/-- An extended cycle `C` is a `D_2`-cycle if and only if it is a dominating cycle. -/
theorem ExtCycle.isDCycle_two_iff [Finite V] (C : G.ExtCycle) :
    C.IsDCycle 2 ↔ C.IsDominating := by
  rw [ExtCycle.isDCycle_iff, ExtCycle.isDominating_iff]
  constructor
  · intro h x hx y hy hxy hadj
    let H := (G.induce C.vertsᶜ).connectedComponentMk ⟨x, hx⟩
    have hxH : (⟨x, hx⟩ : ↑C.vertsᶜ) ∈ H.supp := rfl
    have hyH : (⟨y, hy⟩ : ↑C.vertsᶜ) ∈ H.supp := by
      change (G.induce C.vertsᶜ).connectedComponentMk ⟨y, hy⟩ = H
      have hadj' : (G.induce C.vertsᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
      exact ConnectedComponent.eq.mpr hadj'.reachable.symm
    have hne : (⟨x, hx⟩ : ↑C.vertsᶜ) ≠ ⟨y, hy⟩ := fun h' ↦ hxy (congrArg Subtype.val h')
    have : Fintype H.supp := Fintype.ofFinite _
    have h2 : 2 ≤ Nat.card H.supp := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨⟨⟨x, hx⟩, hxH⟩, ⟨⟨y, hy⟩, hyH⟩, by simp [hne]⟩
    have h1 := h H
    omega
  · intro h H
    have hsub : Subsingleton H.supp := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have hab : (G.induce C.vertsᶜ).Reachable a.val b.val :=
        ConnectedComponent.exact (a.property.trans b.property.symm)
      obtain ⟨p⟩ := hab
      have hwalk : ∀ {x y : ↑C.vertsᶜ}, (G.induce C.vertsᶜ).Walk x y → x = y := by
        intro x y w
        cases w with
        | nil => rfl
        | @cons _ z _ hadj _ =>
          exact False.elim (h x.property z.property (fun heq ↦ hadj.ne (Subtype.ext heq)) hadj)
      exact hwalk p
    exact Finite.card_le_one_iff_subsingleton.mpr hsub

/-- An extended cycle `C` is a *`PD_λ`-cycle* if every simple path of order at least `λ` in `G`
meets `C.verts`. -/
def ExtCycle.IsPDCycle (C : G.ExtCycle) (lam : ℕ) : Prop :=
  ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → lam ≤ p.support.length →
    ∃ x ∈ p.support, x ∈ C.verts

/-- Definitional expansion of `SimpleGraph.ExtCycle.IsPDCycle`. -/
theorem ExtCycle.isPDCycle_def (C : G.ExtCycle) (lam : ℕ) :
    C.IsPDCycle lam =
      ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → lam ≤ p.support.length →
        ∃ x ∈ p.support, x ∈ C.verts := by rfl

/-- Logical characterization of `SimpleGraph.ExtCycle.IsPDCycle`. -/
@[simp, grind =]
theorem ExtCycle.isPDCycle_iff (C : G.ExtCycle) (lam : ℕ) :
    C.IsPDCycle lam ↔
      ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → lam ≤ p.support.length →
        ∃ x ∈ p.support, x ∈ C.verts := by rfl

/-- For `1 ≤ lam`, an extended cycle `C` is a `PD_λ`-cycle iff the longest path order of
`G - C` is at most `lam - 1`. -/
theorem ExtCycle.isPDCycle_iff_longestPathOrder_delete_le [Finite V]
    (C : G.ExtCycle) {lam : ℕ} (hlam : 1 ≤ lam) :
    C.IsPDCycle lam ↔ (G.induce C.vertsᶜ).longestPathOrder ≤ lam - 1 := by
  rw [ExtCycle.isPDCycle_iff, longestPathOrder_le_iff]
  constructor
  · intro h m ⟨u, v, p, hp, hm⟩
    by_contra! hlt
    let p' : G.Walk u.val v.val := p.map (Embedding.induce (G := G) C.vertsᶜ).toHom
    have hp' : p'.IsPath := hp.map (Embedding.induce (G := G) C.vertsᶜ).injective
    have hlen' : lam ≤ p'.support.length := by
      have hsup : p'.support.length = p.support.length := by
        change (p.map (Embedding.induce (G := G) C.vertsᶜ).toHom).support.length = p.support.length
        rw [Walk.support_map, List.length_map]
      omega
    obtain ⟨x, hx, hxC⟩ := h p' hp' hlen'
    have hx' : x ∈ (p.map (Embedding.induce (G := G) C.vertsᶜ).toHom).support := hx
    rw [Walk.support_map, List.mem_map] at hx'
    obtain ⟨y, _, rfl⟩ := hx'
    exact y.property hxC
  · intro h u v p hp hlen
    by_contra! hnot
    have hmem : ∀ x ∈ p.support, x ∈ C.vertsᶜ := hnot
    let p' : (G.induce C.vertsᶜ).Walk ⟨u, hmem _ p.start_mem_support⟩
        ⟨v, hmem _ p.end_mem_support⟩ := p.induce C.vertsᶜ hmem
    have hp' : p'.IsPath := by
      have hmap : (p'.map (Embedding.induce (G := G) C.vertsᶜ).toHom).IsPath := by
        simpa [p'] using hp
      exact Walk.IsPath.of_map hmap
    have hlen' : p'.support.length = p.support.length := by
      simp [p', Walk.support_induce]
    have hle := h p.support.length ⟨_, _, p', hp', hlen'⟩
    omega

/-- An extended cycle `C` is a *`CD_λ`-cycle* if every extended cycle of order at least `λ` in `G`
meets `C.verts`. -/
def ExtCycle.IsCDCycle (C : G.ExtCycle) (lam : ℕ) : Prop :=
  ∀ D : G.ExtCycle, lam ≤ D.order → (D.verts ∩ C.verts).Nonempty

/-- Definitional expansion of `SimpleGraph.ExtCycle.IsCDCycle`. -/
theorem ExtCycle.isCDCycle_def (C : G.ExtCycle) (lam : ℕ) :
    C.IsCDCycle lam = ∀ D : G.ExtCycle, lam ≤ D.order → (D.verts ∩ C.verts).Nonempty := by rfl

/-- Logical characterization of `SimpleGraph.ExtCycle.IsCDCycle`. -/
@[simp, grind =]
theorem ExtCycle.isCDCycle_iff (C : G.ExtCycle) (lam : ℕ) :
    C.IsCDCycle lam ↔ ∀ D : G.ExtCycle, lam ≤ D.order → (D.verts ∩ C.verts).Nonempty := by rfl

/-- For `1 ≤ lam`, an extended cycle `C` is a `CD_λ`-cycle iff the extended circumference of
`G - C` is at most `lam - 1`. -/
theorem ExtCycle.isCDCycle_iff_extCircumference_delete_le [Finite V]
    (C : G.ExtCycle) {lam : ℕ} (hlam : 1 ≤ lam) :
    C.IsCDCycle lam ↔ (G.induce C.vertsᶜ).extCircumference ≤ lam - 1 := by
  rw [ExtCycle.isCDCycle_iff, extCircumference_le_iff]
  constructor
  · intro h m ⟨D, hm⟩
    by_contra! hlt
    let f : G.induce C.vertsᶜ →g G := (Embedding.induce (G := G) C.vertsᶜ).toHom
    have hf : Function.Injective f := (Embedding.induce (G := G) C.vertsᶜ).injective
    let D' : G.ExtCycle := D.map f hf
    have hord : lam ≤ D'.order := by
      change lam ≤ (D.map f hf).order
      rw [D.order_map]
      omega
    obtain ⟨x, hxD', hxC⟩ := h D' hord
    have hx' : x ∈ (D.map f hf).verts := hxD'
    rw [D.verts_map] at hx'
    obtain ⟨y, _, rfl⟩ := hx'
    exact y.property hxC
  · intro h D hD
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsub : D.verts ⊆ C.vertsᶜ := fun x hxD hxC ↦ by
      have : x ∈ D.verts ∩ C.verts := ⟨hxD, hxC⟩
      rw [hdisj] at this
      exact this
    have hle := h D.order ⟨D.induce C.vertsᶜ hsub, D.order_induce C.vertsᶜ hsub⟩
    omega

/-- An extended cycle `C` is a `PD_1`-cycle if and only if it is Hamiltonian. -/
theorem ExtCycle.isPDCycle_one_iff [Finite V] (C : G.ExtCycle) :
    C.IsPDCycle 1 ↔ C.IsHamiltonian := by
  rw [C.isPDCycle_iff_longestPathOrder_delete_le le_rfl, Nat.sub_self, Nat.le_zero,
    C.isHamiltonian_iff_longestPathOrder_delete_eq_zero]

/-- An extended cycle `C` is a `PD_2`-cycle if and only if it is a dominating cycle. -/
theorem ExtCycle.isPDCycle_two_iff [Finite V] (C : G.ExtCycle) :
    C.IsPDCycle 2 ↔ C.IsDominating := by
  rw [C.isPDCycle_iff_longestPathOrder_delete_le (by omega),
    C.isDominating_iff_longestPathOrder_delete_le_one]

/-- An extended cycle `C` is a `CD_1`-cycle if and only if it is Hamiltonian. -/
theorem ExtCycle.isCDCycle_one_iff [Finite V] (C : G.ExtCycle) :
    C.IsCDCycle 1 ↔ C.IsHamiltonian := by
  rw [C.isCDCycle_iff_extCircumference_delete_le le_rfl, Nat.sub_self, Nat.le_zero,
    C.isHamiltonian_iff_extCircumference_delete_eq_zero]

/-- An extended cycle `C` is a `CD_2`-cycle if and only if it is a dominating cycle. -/
theorem ExtCycle.isCDCycle_two_iff [Finite V] (C : G.ExtCycle) :
    C.IsCDCycle 2 ↔ C.IsDominating := by
  rw [C.isCDCycle_iff_extCircumference_delete_le (by omega),
    C.isDominating_iff_extCircumference_delete_le_one]

end CycleDominationClasses

/-! ### 4. Independent degree-sum invariant `σ_k` -/

section IndepDegreeSum

universe u v

/-- The minimum degree sum of any `k` pairwise non-adjacent vertices in a finite simple graph `G`,
returning `⊤ : ℕ∞` when `G.indepNum < k`. -/
noncomputable def indepDegreeSum {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : ℕ∞ :=
  ⨅ (I : Finset V) (_ : G.IsNIndepSet k I), ((∑ v ∈ I, G.degree v : ℕ) : ℕ∞)

/-- Definitional expansion of `SimpleGraph.indepDegreeSum`. -/
theorem indepDegreeSum_def {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    G.indepDegreeSum k =
      ⨅ (I : Finset V) (_ : G.IsNIndepSet k I), ((∑ v ∈ I, G.degree v : ℕ) : ℕ∞) := by rfl

private lemma exists_isNIndepSet_of_le_indepNum {V : Type u} {G : SimpleGraph V}
    {k : ℕ} (hk : k ≤ G.indepNum) : ∃ I : Finset V, G.IsNIndepSet k I := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨I, hIS, hIk⟩ := Finset.exists_subset_card_eq (hS.card_eq.symm ▸ hk)
  refine ⟨I, ⟨fun x hx y hy hxy ↦ hS.isIndepSet (hIS hx) (hIS hy) hxy, hIk⟩⟩

/-- When `G.indepNum < k`, `G.indepDegreeSum k = ⊤`. -/
theorem indepDegreeSum_eq_top_of_indepNum_lt {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : G.indepNum < k) :
    G.indepDegreeSum k = ⊤ := by
  rw [indepDegreeSum_def]
  refine iInf_eq_top.mpr fun I ↦ iInf_eq_top.mpr fun hI ↦ ?_
  have hle : I.card ≤ G.indepNum := hI.isIndepSet.card_le_indepNum
  have hcard : I.card = k := hI.card_eq
  omega

/-- When `k ≤ G.indepNum`, `G.indepDegreeSum k` is finite (not `⊤`). -/
theorem indepDegreeSum_ne_top_of_le_indepNum {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ G.indepNum) :
    G.indepDegreeSum k ≠ ⊤ := by
  obtain ⟨I, hI⟩ := exists_isNIndepSet_of_le_indepNum hk
  have hle : G.indepDegreeSum k ≤ ((∑ v ∈ I, G.degree v : ℕ) : ℕ∞) :=
    iInf₂_le I hI
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- `G.indepDegreeSum k = ⊤` if and only if `G.indepNum < k`. -/
theorem indepDegreeSum_eq_top_iff {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    G.indepDegreeSum k = ⊤ ↔ G.indepNum < k :=
  ⟨fun h ↦ by
    by_contra! hle
    exact (G.indepDegreeSum_ne_top_of_le_indepNum hle) h,
   fun hk ↦ G.indepDegreeSum_eq_top_of_indepNum_lt hk⟩

/-- Lower-bound characterization of `G.indepDegreeSum k`. -/
theorem le_indepDegreeSum_iff {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {m : ℕ∞} :
    m ≤ G.indepDegreeSum k ↔ ∀ I : Finset V, G.IsNIndepSet k I →
      m ≤ ((∑ v ∈ I, G.degree v : ℕ) : ℕ∞) := by
  rw [indepDegreeSum_def, le_iInf₂_iff]

/-- Every `k`-element independent set `I` witnesses an upper bound on `G.indepDegreeSum k`. -/
theorem indepDegreeSum_le_of_isNIndepSet {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {I : Finset V} (hI : G.IsNIndepSet k I) :
    G.indepDegreeSum k ≤ ((∑ v ∈ I, G.degree v : ℕ) : ℕ∞) :=
  iInf₂_le I hI

/-- The `0`-independent degree sum is `0`. -/
@[simp]
theorem indepDegreeSum_zero {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.indepDegreeSum 0 = 0 := by
  refine le_antisymm ?_ bot_le
  have h0 : G.IsNIndepSet 0 (∅ : Finset V) := ⟨by simp [IsIndepSet], rfl⟩
  simpa using indepDegreeSum_le_of_isNIndepSet h0

/-- On a nonempty finite graph, `G.indepDegreeSum 1 = G.minDegree`. -/
theorem indepDegreeSum_one_eq_minDegree {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.indepDegreeSum 1 = (G.minDegree : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have hv_indep : G.IsNIndepSet 1 ({v} : Finset V) := ⟨by simp [IsIndepSet], by simp⟩
    have hle := indepDegreeSum_le_of_isNIndepSet hv_indep
    simpa [hv] using hle
  · rw [le_indepDegreeSum_iff]
    intro I hI
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hI.card_eq
    subst hv
    simpa using G.minDegree_le_degree v

/-- Every `k`-independent degree sum is at least `k * G.minDegree`. -/
theorem mul_minDegree_le_indepDegreeSum {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    ((k * G.minDegree : ℕ) : ℕ∞) ≤ G.indepDegreeSum k := by
  rw [le_indepDegreeSum_iff]
  intro I hI
  have hsum : k * G.minDegree ≤ ∑ v ∈ I, G.degree v := by
    calc k * G.minDegree
        = I.card * G.minDegree := by rw [hI.card_eq]
      _ = ∑ _v ∈ I, G.minDegree := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ I, G.degree v := Finset.sum_le_sum fun v _ ↦ G.minDegree_le_degree v
  exact_mod_cast hsum

/-- Graph isomorphisms preserve `SimpleGraph.indepDegreeSum`. -/
theorem Iso.indepDegreeSum_eq {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (k : ℕ) :
    G.indepDegreeSum k = H.indepDegreeSum k := by
  classical
  refine le_antisymm ?_ ?_
  · rw [le_indepDegreeSum_iff]
    intro J hJ
    let I : Finset V := J.image e.symm
    have hI_card : I.card = k := by
      rw [Finset.card_image_of_injective _ e.symm.injective, hJ.card_eq]
    have hI_indep : G.IsIndepSet (I : Set V) := by
      intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hab : a ≠ b := fun h ↦ hxy (congrArg e.symm h)
      exact hJ.isIndepSet ha hb hab (e.symm.map_adj_iff.mp hadj)
    have hsum : ∑ v ∈ I, G.degree v = ∑ w ∈ J, H.degree w := by
      rw [Finset.sum_image (fun a _ b _ h ↦ e.symm.injective h)]
      refine Finset.sum_congr rfl fun w _ ↦ e.symm.degree_eq w
    rw [← hsum]
    exact indepDegreeSum_le_of_isNIndepSet ⟨hI_indep, hI_card⟩
  · rw [le_indepDegreeSum_iff]
    intro I hI
    let J : Finset W := I.image e
    have hJ_card : J.card = k := by
      rw [Finset.card_image_of_injective _ e.injective, hI.card_eq]
    have hJ_indep : H.IsIndepSet (J : Set W) := by
      intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hab : a ≠ b := fun h ↦ hxy (congrArg e h)
      exact hI.isIndepSet ha hb hab (e.map_adj_iff.mp hadj)
    have hsum : ∑ w ∈ J, H.degree w = ∑ v ∈ I, G.degree v := by
      rw [Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
      refine Finset.sum_congr rfl fun v _ ↦ e.degree_eq v
    rw [← hsum]
    exact indepDegreeSum_le_of_isNIndepSet ⟨hJ_indep, hJ_card⟩

end IndepDegreeSum

/-! ### 5. Dirac's `δ + 1` cycle bound -/

section DiracCycleBound

universe u

/-- A finite simple graph with `1 ≤ G.minDegree` has at least two vertices (`Nontrivial V`). -/
theorem nontrivial_of_one_le_minDegree {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) : Nontrivial V := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  simp at hδ

/-- **Dirac's cycle bound**: every finite simple graph `G` with `2 ≤ G.minDegree` contains a
simple cycle of length at least `G.minDegree + 1`, so `G.minDegree + 1 ≤ G.circumference`. -/
theorem minDegree_add_one_le_circumference {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) :
    G.minDegree + 1 ≤ G.circumference := by
  classical
  have hnt : Nontrivial V := nontrivial_of_one_le_minDegree (G := G) (by omega)
  have : Nonempty V := hnt.to_nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hmem_supp : ∀ w, G.Adj u w → w ∈ p.support := by
    intro w huw
    by_contra hw
    have hcons : (Walk.cons huw.symm p).IsPath := hp.cons hw
    have hle := hmax w v (Walk.cons huw.symm p) hcons
    rw [Walk.length_cons] at hle
    omega
  let S : Finset ℕ := (Finset.Icc 1 p.length).filter fun i ↦ G.Adj u (p.getVert i)
  have hsub_deg : G.neighborFinset u ⊆ S.image p.getVert := by
    intro w hw
    rw [mem_neighborFinset] at hw
    obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hmem_supp w hw)
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [Walk.getVert_zero] at hget
      exact G.irrefl (hget ▸ hw)
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hi0, hi⟩,
      hget.symm ▸ hw⟩, hget⟩
  have hS_card : G.minDegree ≤ S.card := by
    calc G.minDegree ≤ G.degree u := G.minDegree_le_degree u
      _ = (G.neighborFinset u).card := (G.card_neighborFinset_eq_degree u).symm
      _ ≤ (S.image p.getVert).card := Finset.card_le_card hsub_deg
      _ ≤ S.card := Finset.card_image_le
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hm_Icc : m ∈ Finset.Icc 1 p.length := (Finset.mem_filter.mp hm_mem).1
  have hm_adj : G.Adj u (p.getVert m) := (Finset.mem_filter.mp hm_mem).2
  have hm_le_len : m ≤ p.length := (Finset.mem_Icc.mp hm_Icc).2
  have hS_sub_m : S ⊆ Finset.Icc 1 m := fun i hi ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1, Finset.le_max' S i hi⟩
  have hδ_le_m : G.minDegree ≤ m := by
    calc G.minDegree ≤ S.card := hS_card
      _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card hS_sub_m
      _ = m := by simp
  have hm2 : 2 ≤ m := by omega
  let q : G.Walk u (p.getVert m) := p.take m
  have hq_path : q.IsPath := hp.take m
  have hq_len : q.length = m := by
    rw [Walk.take_length, Nat.min_eq_left hm_le_len]
  have hq_not_nil : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hedge_not : s(p.getVert m, u) ∉ q.edges := by
    intro hmem
    rw [Sym2.eq_swap] at hmem
    obtain ⟨heq, _⟩ := hq_path.mk_start_mem_edges_iff.mp hmem
    have h01 : q.getVert 1 = q.snd := rfl
    have hqm : q.getVert m = p.getVert m := by
      have := Walk.getVert_length q
      rwa [hq_len] at this
    have h1_mem : (1 : ℕ) ∈ {k | k ≤ q.length} := by
      rw [Set.mem_ofPred_eq, hq_len]
      omega
    have hm_mem_q : m ∈ {k | k ≤ q.length} := by
      rw [Set.mem_ofPred_eq, hq_len]
    have hinj := hq_path.getVert_injOn h1_mem hm_mem_q (h01.trans (heq.symm.trans hqm.symm))
    omega
  let cyc : G.Walk (p.getVert m) (p.getVert m) := Walk.cons hm_adj.symm q
  have hcyc : cyc.IsCycle := (Walk.cons_isCycle_iff q hm_adj.symm).mpr ⟨hq_path, hedge_not⟩
  have hcyc_len : G.minDegree + 1 ≤ cyc.length := by
    rw [Walk.length_cons, hq_len]
    omega
  exact hcyc_len.trans (HasCycleOfLength.le_circumference ⟨_, cyc, hcyc, rfl⟩)

/-- **Dirac's extended-cycle bound**: every nonempty finite simple graph `G` satisfies
`G.minDegree + 1 ≤ G.extCircumference` (and in particular every finite graph with
`1 ≤ G.minDegree` satisfies `G.minDegree + 1 ≤ G.extCircumference`). -/
theorem minDegree_add_one_le_extCircumference {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree + 1 ≤ G.extCircumference := by
  by_cases h0 : G.minDegree = 0
  · rw [h0, zero_add]
    exact (hasExtCycleOfLength_one_iff.mpr inferInstance).le_extCircumference
  · by_cases h1 : G.minDegree = 1
    · rw [h1]
      obtain ⟨v⟩ := ‹Nonempty V›
      have hdeg : 1 ≤ G.degree v := h1 ▸ G.minDegree_le_degree v
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rwa [G.card_neighborFinset_eq_degree])
      rw [mem_neighborFinset] at hw
      exact (hasExtCycleOfLength_two_iff.mpr ⟨v, w, hw⟩).le_extCircumference
    · have h2 : 2 ≤ G.minDegree := by omega
      exact (G.minDegree_add_one_le_circumference h2).trans (G.circumference_le_extCircumference)

/-- Every finite simple graph with `1 ≤ G.minDegree` is nontrivial and satisfies
`G.minDegree + 1 ≤ G.extCircumference`. -/
theorem minDegree_add_one_le_extCircumference_of_one_le {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    G.minDegree + 1 ≤ G.extCircumference :=
  let : Nonempty V := (nontrivial_of_one_le_minDegree hδ).to_nonempty
  G.minDegree_add_one_le_extCircumference

end DiracCycleBound

end SimpleGraph
