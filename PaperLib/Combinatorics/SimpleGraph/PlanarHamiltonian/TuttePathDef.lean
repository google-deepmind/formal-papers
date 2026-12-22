/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarReduce
public import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

import PaperLib.Combinatorics.StructuralDecomposition.PlanarSplice
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# Tutte Paths, Component Attachments, and Deduction of Tutte's Theorem

This module introduces the component-attachment and Tutte-path API needed to prove Thomassen's
circuit-graph Tutte-path theorem and deduce Tutte's 1956 planar Hamiltonian theorem:

* `PaperLib.PlanarHamiltonian.compOf` and `PaperLib.PlanarHamiltonian.attachOf`: connected
  components of `G - S` via walks avoiding `S` and their attachment sets in `S`, together with
  induced-subgraph and `addEdge` invariance lemmas.
* `PaperLib.PlanarHamiltonian.IsTuttePath`: a simple path `p` relative to an outer cycle `C` whose
  complement components each have at most `3` attachments in `p`, and at most `2` whenever they
  intersect `C`.
* Base cases and symmetries (`IsTuttePath.reverse`, `IsTuttePath.of_edge`,
  `IsTuttePath.of_cycle_subset`, `exists_tuttePath_of_card_three`).
* Top-level deduction `isHamiltonian_of_isVertexConnected_four_of_circuitTuttePath`: any finite
  `4`-vertex-connected topologically planar graph is Hamiltonian once every circuit graph admits
  Tutte paths through any prescribed outer edge between any two distinct outer vertices.

## References

* W. T. Tutte, *A theorem on planar graphs*, Trans. Amer. Math. Soc. 82 (1956), 99--116.
* C. Thomassen, *A theorem on paths in planar graphs*, J. Graph Theory 7 (1983), 169--176.
* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007.
-/

public section

namespace PaperLib.PlanarHamiltonian

open ChenYuPlanar SimpleGraph Set

/-! ### 1. Components Outside a Vertex Set and Attachment Sets -/

section CompAndAttach

variable {V : Type*}

/-- The set of vertices reachable from `w` in `G` by a walk avoiding every vertex of `S`.
When `w ∉ S`, this is the vertex set of the connected component of `G - S` containing `w`;
when `w ∈ S`, it is empty. -/
def compOf (G : SimpleGraph V) (S : Set V) (w : V) : Set V :=
  {y : V | ∃ q : G.Walk w y, ∀ z ∈ q.support, z ∉ S}

/-- The set of vertices in `S` adjacent in `G` to at least one vertex in `compOf G S w`. -/
def attachOf (G : SimpleGraph V) (S : Set V) (w : V) : Set V :=
  {z ∈ S | ∃ y ∈ compOf G S w, G.Adj z y}

/-- Membership in `compOf G S w` is equivalent to reachability from `w` via a walk avoiding `S`. -/
lemma mem_compOf_iff {G : SimpleGraph V} {S : Set V} {w y : V} :
    y ∈ compOf G S w ↔ ∃ q : G.Walk w y, ∀ z ∈ q.support, z ∉ S := Iff.rfl

/-- Membership in `attachOf G S w` is equivalent to lying in `S` with a neighbor in
`compOf G S w`. -/
lemma mem_attachOf_iff {G : SimpleGraph V} {S : Set V} {w z : V} :
    z ∈ attachOf G S w ↔ z ∈ S ∧ ∃ y ∈ compOf G S w, G.Adj z y := Iff.rfl

/-- Both endpoints of a membership `y ∈ compOf G S w` lie outside `S`. -/
lemma notMem_of_mem_compOf {G : SimpleGraph V} {S : Set V} {w y : V}
    (hy : y ∈ compOf G S w) : w ∉ S ∧ y ∉ S := by
  obtain ⟨q, hq⟩ := mem_compOf_iff.mp hy
  exact ⟨hq w q.start_mem_support, hq y q.end_mem_support⟩

/-- Every vertex outside `S` belongs to its own component `compOf G S w`. -/
@[grind ←]
lemma self_mem_compOf {G : SimpleGraph V} {S : Set V} {w : V} (hw : w ∉ S) :
    w ∈ compOf G S w :=
  mem_compOf_iff.mpr ⟨Walk.nil, fun z hz ↦ by
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hw⟩

/-- Reachability outside `S` is symmetric. -/
lemma mem_compOf_symm {G : SimpleGraph V} {S : Set V} {w y : V}
    (hy : y ∈ compOf G S w) : w ∈ compOf G S y := by
  obtain ⟨q, hq⟩ := mem_compOf_iff.mp hy
  exact mem_compOf_iff.mpr ⟨q.reverse, fun z hz ↦
    hq z (by simpa only [Walk.support_reverse, List.mem_reverse] using hz)⟩

/-- Reachability outside `S` is transitive. -/
lemma mem_compOf_trans {G : SimpleGraph V} {S : Set V} {w y u : V}
    (hy : y ∈ compOf G S w) (hu : u ∈ compOf G S y) : u ∈ compOf G S w := by
  obtain ⟨q1, hq1⟩ := mem_compOf_iff.mp hy
  obtain ⟨q2, hq2⟩ := mem_compOf_iff.mp hu
  refine mem_compOf_iff.mpr ⟨q1.append q2, fun z hz ↦ ?_⟩
  rcases (Walk.mem_support_append_iff q1 q2).mp hz with h1 | h2
  · exact hq1 z h1
  · exact hq2 z h2

/-- Any two vertices in the same component of `G - S` define the same `compOf` set. -/
lemma compOf_eq_of_mem {G : SimpleGraph V} {S : Set V} {w y : V}
    (hy : y ∈ compOf G S w) : compOf G S y = compOf G S w :=
  Set.ext fun _ ↦
    ⟨fun hu ↦ mem_compOf_trans hy hu, fun hu ↦ mem_compOf_trans (mem_compOf_symm hy) hu⟩

/-- Any two vertices in the same component of `G - S` have the same attachment set in `S`. -/
lemma attachOf_eq_of_mem_compOf {G : SimpleGraph V} {S : Set V} {w y : V}
    (hy : y ∈ compOf G S w) : attachOf G S y = attachOf G S w := by
  ext z
  simp only [mem_attachOf_iff, compOf_eq_of_mem hy]

/-- Extending a vertex in `compOf G S w` along an edge to a vertex outside `S` stays in
`compOf G S w`. -/
lemma mem_compOf_of_adj {G : SimpleGraph V} {S : Set V} {w y u : V}
    (hy : y ∈ compOf G S w) (hAdj : G.Adj y u) (hu : u ∉ S) : u ∈ compOf G S w := by
  obtain ⟨q, hq⟩ := mem_compOf_iff.mp hy
  refine mem_compOf_iff.mpr ⟨q.concat hAdj, fun z hz ↦ ?_⟩
  simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with h1 | rfl
  · exact hq z h1
  · exact hu

/-- The attachment set `attachOf G S w` is contained in `S`. -/
lemma attachOf_subset {G : SimpleGraph V} {S : Set V} {w : V} :
    attachOf G S w ⊆ S := fun _ hz ↦ (mem_attachOf_iff.mp hz).left

/-- For `w ∈ S`, the complement component `compOf G S w` is empty. -/
@[simp, grind =]
lemma compOf_eq_empty_of_mem {G : SimpleGraph V} {S : Set V} {w : V} (hw : w ∈ S) :
    compOf G S w = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hy ↦ (notMem_of_mem_compOf hy).left hw

/-- For `w ∈ S`, the attachment set `attachOf G S w` is empty. -/
@[simp, grind =]
lemma attachOf_eq_empty_of_mem {G : SimpleGraph V} {S : Set V} {w : V} (hw : w ∈ S) :
    attachOf G S w = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hz ↦ by
    obtain ⟨_, _, hy, _⟩ := mem_attachOf_iff.mp hz
    exact (notMem_of_mem_compOf hy).left hw

/-- Any walk starting outside `S` and ending inside `S` must pass through `attachOf G S w`. -/
lemma exists_mem_attachOf_of_walk {G : SimpleGraph V} {S : Set V} {w z : V}
    (hw : w ∉ S) (hz : z ∈ S) (q : G.Walk w z) :
    ∃ a ∈ attachOf G S w, a ∈ q.support := by
  classical
  induction q with
  | nil => exact (hw hz).elim
  | @cons u v t huv q' ih =>
    by_cases hv : v ∈ S
    · exact ⟨v, mem_attachOf_iff.mpr ⟨hv, u, self_mem_compOf hw, huv.symm⟩,
        List.mem_cons_of_mem u q'.start_mem_support⟩
    · obtain ⟨a, ha_att, haq'⟩ := ih hv hz
      obtain ⟨haS, y, hy, hay⟩ := mem_attachOf_iff.mp ha_att
      refine ⟨a, mem_attachOf_iff.mpr ⟨haS, y, ?_, hay⟩, List.mem_cons_of_mem u haq'⟩
      exact mem_compOf_trans (mem_compOf_of_adj (self_mem_compOf hw) huv hv) hy

/-- A walk in `addEdge G x y` avoiding `S` (with `x, y ∈ S`) is already a walk in `G`. -/
private lemma exists_walk_of_addEdge_avoiding {G : SimpleGraph V} {S : Set V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) {a b : V} (r : (addEdge G x y).Walk a b)
    (hr : ∀ z ∈ r.support, z ∉ S) : ∃ r' : G.Walk a b, ∀ z ∈ r'.support, z ∉ S := by
  induction r with
  | nil => exact ⟨Walk.nil, hr⟩
  | @cons a1 a2 _ h12 r' ih =>
    have ha1 : a1 ∉ S := hr a1 List.mem_cons_self
    have hG12 : G.Adj a1 a2 := by
      rcases addEdge_adj.mp h12 with h | ⟨heq, _⟩
      · exact h
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (ha1 hx).elim
        · exact (ha1 hy).elim
    obtain ⟨r0, hr0⟩ := ih (fun z hz ↦ hr z (List.mem_cons_of_mem a1 hz))
    exact ⟨Walk.cons hG12 r0, fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ha1
      · exact hr0 z hz'⟩

/-- Adding an edge between two vertices of `S` does not change `compOf G S w`. -/
lemma compOf_addEdge_eq {G : SimpleGraph V} {S : Set V} {x y w : V}
    (hx : x ∈ S) (hy : y ∈ S) :
    compOf (addEdge G x y) S w = compOf G S w := by
  ext u
  constructor
  · intro hu
    obtain ⟨q, hq⟩ := mem_compOf_iff.mp hu
    exact mem_compOf_iff.mpr (exists_walk_of_addEdge_avoiding hx hy q hq)
  · intro hu
    obtain ⟨q, hq⟩ := mem_compOf_iff.mp hu
    refine mem_compOf_iff.mpr ⟨q.map (SimpleGraph.Hom.ofLE (le_addEdge G x y)), fun z hz ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact hq t ht

/-- Adding an edge between two vertices of `S` does not change `attachOf G S w`. -/
lemma attachOf_addEdge_eq {G : SimpleGraph V} {S : Set V} {x y w : V}
    (hx : x ∈ S) (hy : y ∈ S) :
    attachOf (addEdge G x y) S w = attachOf G S w := by
  ext z
  simp only [mem_attachOf_iff, compOf_addEdge_eq hx hy]
  constructor
  · rintro ⟨hzS, u, hu, hzu⟩
    refine ⟨hzS, u, hu, ?_⟩
    rcases addEdge_adj.mp hzu with h | ⟨heq, _⟩
    · exact h
    · have hu_not : u ∉ S := (notMem_of_mem_compOf hu).right
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hu_not hy).elim
      · exact (hu_not hx).elim
  · rintro ⟨hzS, u, hu, hzu⟩
    exact ⟨hzS, u, hu, le_addEdge G x y hzu⟩

/-- Components in an induced subgraph `G.induce D` map into the ambient component in `G`. -/
lemma compOf_induce_image_subset {G : SimpleGraph V} {D S : Set V} {w : D} :
    Subtype.val '' compOf (G.induce D) (Subtype.val ⁻¹' S) w ⊆ compOf G S w.val := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨q, hq⟩ := mem_compOf_iff.mp hu
  refine mem_compOf_iff.mpr ⟨q.map (Embedding.induce D).toHom, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (Walk.support_map (Embedding.induce D).toHom q ▸ hz)
  exact hq t ht

/-- If `D` is closed under edges outside `S`, then `compOf G S w ⊆ D` for every `w ∈ D`. -/
lemma compOf_subset_of_closed {G : SimpleGraph V} {D S : Set V} {w : V} (hwD : w ∈ D)
    (hclosed : ∀ u ∈ D, u ∉ S → ∀ v : V, v ∉ S → G.Adj u v → v ∈ D) :
    compOf G S w ⊆ D := by
  intro y hy
  obtain ⟨q, hq⟩ := mem_compOf_iff.mp hy
  clear hy
  induction q with
  | nil => exact hwD
  | @cons a b _ hab q' ih =>
    have ha : a ∉ S := hq a List.mem_cons_self
    have hb : b ∉ S := hq b (List.mem_cons_of_mem a q'.start_mem_support)
    have hbD : b ∈ D := hclosed a hwD ha b hb hab
    exact ih hbD (fun z hz ↦ hq z (List.mem_cons_of_mem a hz))

/-- Under closure of `D` under edges outside `S`, components in `G.induce D` match ambient
components in `G`. -/
lemma compOf_induce_image_eq {G : SimpleGraph V} {D S : Set V} {w : D}
    (hclosed : ∀ u ∈ D, u ∉ S → ∀ v : V, v ∉ S → G.Adj u v → v ∈ D) :
    Subtype.val '' compOf (G.induce D) (Subtype.val ⁻¹' S) w = compOf G S w.val := by
  refine Set.Subset.antisymm compOf_induce_image_subset fun y hy ↦ ?_
  have hyD : y ∈ D := compOf_subset_of_closed w.property hclosed hy
  obtain ⟨q, hq⟩ := mem_compOf_iff.mp hy
  have hqD : ∀ z ∈ q.support, z ∈ D := by
    intro z hz
    have hreach : z ∈ compOf G S w.val := by
      classical
      exact mem_compOf_iff.mpr
        ⟨q.takeUntil z hz, fun t ht ↦ hq t (q.support_takeUntil_subset_support hz ht)⟩
    exact compOf_subset_of_closed w.property hclosed hreach
  refine ⟨⟨y, hyD⟩, mem_compOf_iff.mpr ⟨q.induce D hqD, fun t ht ↦ ?_⟩, rfl⟩
  have hsup : (q.induce D hqD).support.map Subtype.val = q.support :=
    (Walk.support_map (Embedding.induce D).toHom (q.induce D hqD)).symm.trans
      (congrArg Walk.support (Walk.map_induce q hqD))
  exact hq t.val (hsup ▸ List.mem_map_of_mem ht)

/-- Under closure of `D` under edges incident to vertices outside `S`, attachments in `G.induce D`
match ambient attachments in `G`. -/
lemma attachOf_induce_image_eq {G : SimpleGraph V} {D S : Set V} {w : D}
    (hclosed : ∀ u ∈ D, u ∉ S → ∀ v : V, G.Adj u v → v ∈ D) :
    Subtype.val '' attachOf (G.induce D) (Subtype.val ⁻¹' S) w = attachOf G S w.val := by
  have hclosed' : ∀ u ∈ D, u ∉ S → ∀ v : V, v ∉ S → G.Adj u v → v ∈ D :=
    fun u hu huS v _ huv ↦ hclosed u hu huS v huv
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨haS, u, hu, hau⟩ := mem_attachOf_iff.mp ha
    exact mem_attachOf_iff.mpr ⟨haS, u.val, compOf_induce_image_subset ⟨u, hu, rfl⟩, hau⟩
  · intro hz
    obtain ⟨hzS, y, hy, hzy⟩ := mem_attachOf_iff.mp hz
    have hy_not : y ∉ S := (notMem_of_mem_compOf hy).right
    have hyD : y ∈ D := compOf_subset_of_closed w.property hclosed' hy
    have hzD : z ∈ D := hclosed y hyD hy_not z hzy.symm
    have hy' : (⟨y, hyD⟩ : D) ∈ compOf (G.induce D) (Subtype.val ⁻¹' S) w := by
      have hmem : y ∈ Subtype.val '' compOf (G.induce D) (Subtype.val ⁻¹' S) w := by
        rw [compOf_induce_image_eq hclosed']; exact hy
      obtain ⟨u, hu, huy⟩ := hmem
      obtain rfl : u = ⟨y, hyD⟩ := Subtype.ext huy
      exact hu
    exact ⟨⟨z, hzD⟩, mem_attachOf_iff.mpr ⟨hzS, ⟨y, hyD⟩, hy', hzy⟩, rfl⟩

/-- Under closure of `D` under edges incident to vertices outside `S`, attachment cardinalities
agree between `G` and `G.induce D`. -/
lemma ncard_attachOf_eq_induce {G : SimpleGraph V} {D S : Set V} {w : D}
    (hclosed : ∀ u ∈ D, u ∉ S → ∀ v : V, G.Adj u v → v ∈ D) :
    (attachOf G S w.val).ncard =
      (attachOf (G.induce D) (Subtype.val ⁻¹' S) w).ncard := by
  rw [← attachOf_induce_image_eq hclosed,
    Set.ncard_image_of_injective _ Subtype.val_injective]

end CompAndAttach

/-! ### 2. Tutte Paths, Symmetries, and Base Cases -/

section TuttePath

variable {V : Type*}

/-- A `C`-Tutte path in `G` is a simple path `p` such that every connected component of
`G - V(p)` has at most `3` attachments in `V(p)`, and at most `2` attachments if it contains a
vertex of the outer cycle `C`. -/
structure IsTuttePath (G : SimpleGraph V) (C : List V) {u v : V} (p : G.Walk u v) : Prop where
  isPath : p.IsPath
  attach_le_three : ∀ w : V, w ∉ p.support → (attachOf G {z | z ∈ p.support} w).ncard ≤ 3
  attach_le_two_of_mem_cycle : ∀ x ∈ C, x ∉ p.support →
    (attachOf G {z | z ∈ p.support} x).ncard ≤ 2

/-- Any complement component of a `C`-Tutte path containing a vertex of `C` has at most `2`
attachments on the path. -/
lemma IsTuttePath.attach_le_two_of_hit_cycle {G : SimpleGraph V} {C : List V} {u v : V}
    {p : G.Walk u v} (hp : IsTuttePath G C p) {w x : V}
    (hx : x ∈ compOf G {z | z ∈ p.support} w) (hxC : x ∈ C) :
    (attachOf G {z | z ∈ p.support} w).ncard ≤ 2 := by
  rw [← attachOf_eq_of_mem_compOf hx]
  exact hp.attach_le_two_of_mem_cycle x hxC (notMem_of_mem_compOf hx).right

/-- Transport `IsTuttePath` across endpoint equalities via `Walk.copy`. -/
lemma IsTuttePath.copy {G : SimpleGraph V} {C : List V} {u v u' v' : V}
    {p : G.Walk u v} (hp : IsTuttePath G C p) (hu : u = u') (hv : v = v') :
    IsTuttePath G C (p.copy hu hv) where
  isPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hp.isPath.support_nodup
  attach_le_three w hw := by
    simp only [Walk.support_copy] at hw ⊢
    exact hp.attach_le_three w hw
  attach_le_two_of_mem_cycle x hxC hx := by
    simp only [Walk.support_copy] at hx ⊢
    exact hp.attach_le_two_of_mem_cycle x hxC hx

/-- Reversing a `C`-Tutte path yields a `C`-Tutte path. -/
lemma IsTuttePath.reverse {G : SimpleGraph V} {C : List V} {u v : V}
    {p : G.Walk u v} (hp : IsTuttePath G C p) : IsTuttePath G C p.reverse := by
  have hset : {z : V | z ∈ p.reverse.support} = {z : V | z ∈ p.support} := by
    ext z; simp only [Set.mem_ofPred_eq, Walk.support_reverse, List.mem_reverse]
  refine ⟨hp.isPath.reverse, fun w hw ↦ ?_, fun x hxC hx ↦ ?_⟩
  · rw [hset]
    exact hp.attach_le_three w (by simpa only [Walk.support_reverse, List.mem_reverse] using hw)
  · rw [hset]
    exact hp.attach_le_two_of_mem_cycle x hxC
      (by simpa only [Walk.support_reverse, List.mem_reverse] using hx)

/-- Antitonicity of `IsTuttePath` in the outer cycle: if every vertex of `C'` belongs to `C`,
then every `C`-Tutte path is also a `C'`-Tutte path. -/
lemma IsTuttePath.of_cycle_subset {G : SimpleGraph V} {C C' : List V} {u v : V}
    {p : G.Walk u v} (hp : IsTuttePath G C p) (hsub : ∀ x, x ∈ C' → x ∈ C) :
    IsTuttePath G C' p where
  isPath := hp.isPath
  attach_le_three := hp.attach_le_three
  attach_le_two_of_mem_cycle x hxC' hx := hp.attach_le_two_of_mem_cycle x (hsub x hxC') hx

/-- Any single edge `u -- v` is a `C`-Tutte path relative to every cycle `C`. -/
lemma IsTuttePath.of_edge {G : SimpleGraph V} (C : List V) {u v : V} (huv : G.Adj u v) :
    IsTuttePath G C (Walk.cons huv Walk.nil) := by
  have hsub : {z : V | z ∈ (Walk.cons huv Walk.nil).support} = ({u, v} : Set V) := by
    ext z
    simp only [Set.mem_ofPred_eq, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hle2 : ∀ w : V, (attachOf G {z | z ∈ (Walk.cons huv Walk.nil).support} w).ncard ≤ 2 := by
    intro w
    calc (attachOf G {z | z ∈ (Walk.cons huv Walk.nil).support} w).ncard
        ≤ ({u, v} : Set V).ncard := by
          rw [← hsub]; exact Set.ncard_le_ncard attachOf_subset (hsub ▸ Set.toFinite _)
      _ ≤ 2 := (Set.ncard_insert_le u ({v} : Set V)).trans (by rw [Set.ncard_singleton])
  refine ⟨Walk.IsPath.cons Walk.IsPath.nil
    (by simp only [Walk.support_nil, List.mem_singleton]; exact huv.ne),
    fun w _ ↦ (hle2 w).trans (by omega), fun x _ _ ↦ hle2 x⟩

/-- Decidable adjacency relation for `tutteWitnessGraph`: outer `4`-cycle `[0, 1, 2, 3]` plus
interior apex `4` adjacent to `0, 1, 2`. -/
private def tutteWitnessAdj (a b : Fin 5) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
  (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) ∨
  (a = 4 ∧ b = 0) ∨ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ (a = 1 ∧ b = 4) ∨
  (a = 4 ∧ b = 2) ∨ (a = 2 ∧ b = 4)

private instance : DecidableRel tutteWitnessAdj := fun a b ↦ by
  unfold tutteWitnessAdj; infer_instance

/-- Concrete non-degenerate planar graph on `Fin 5` (outer `4`-cycle `[0, 1, 2, 3]` with an
interior apex `4` adjacent to `0, 1, 2`) used to witness `IsTuttePath`. -/
private def tutteWitnessGraph : SimpleGraph (Fin 5) where
  Adj := tutteWitnessAdj
  symm := ⟨by intro a b; revert a b; decide⟩
  loopless := ⟨by intro a; revert a; decide⟩

private instance : DecidableRel tutteWitnessGraph.Adj :=
  inferInstanceAs (DecidableRel tutteWitnessAdj)

/-- Any walk in `tutteWitnessGraph` starting at `3` or `4` and avoiding `{0, 1, 2}` stays at its
starting vertex. -/
private lemma tutteWitnessGraph_compOf_eq_singleton {w : Fin 5} (hw : w = 3 ∨ w = 4) :
    compOf tutteWitnessGraph {z : Fin 5 | z ∈ ([0, 1, 2] : List (Fin 5))} w = {w} := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.mpr <|
    self_mem_compOf (by rcases hw with rfl | rfl <;> decide))
  obtain ⟨q, hq⟩ := mem_compOf_iff.mp hy
  cases q with
  | nil => exact Set.mem_singleton _
  | @cons _ b _ hwb q' =>
    have hb : b ∉ ([0, 1, 2] : List (Fin 5)) := hq b (List.mem_cons_of_mem _ q'.start_mem_support)
    clear q' hq; exfalso; rcases hw with rfl | rfl <;> revert b hwb hb <;> decide

/-- Concrete intended-domain witness for `IsTuttePath`: on `tutteWitnessGraph`, the non-spanning
path `0 -- 1 -- 2` is a `[0, 1, 2, 3]`-Tutte path whose cycle-intersecting complement component
`{3}` has `2` attachments and whose interior complement component `{4}` has `3` attachments. -/
private theorem isTuttePath_witness :
    let C : List (Fin 5) := [0, 1, 2, 3]
    ∃ p : tutteWitnessGraph.Walk 0 2,
      IsTuttePath tutteWitnessGraph C p ∧
        (3 : Fin 5) ∉ p.support ∧ (4 : Fin 5) ∉ p.support ∧
        (attachOf tutteWitnessGraph {z | z ∈ p.support} 3).ncard = 2 ∧
        (attachOf tutteWitnessGraph {z | z ∈ p.support} 4).ncard = 3 := by
  let p : tutteWitnessGraph.Walk 0 2 :=
    Walk.cons (by decide : tutteWitnessGraph.Adj 0 1)
      (Walk.cons (by decide : tutteWitnessGraph.Adj 1 2) Walk.nil)
  have hsupp : p.support = [0, 1, 2] := rfl
  have hcomp3 : compOf tutteWitnessGraph {z | z ∈ p.support} 3 = {3} :=
    hsupp ▸ tutteWitnessGraph_compOf_eq_singleton (Or.inl rfl)
  have hcomp4 : compOf tutteWitnessGraph {z | z ∈ p.support} 4 = {4} :=
    hsupp ▸ tutteWitnessGraph_compOf_eq_singleton (Or.inr rfl)
  have hatt3 : attachOf tutteWitnessGraph {z | z ∈ p.support} 3 = {0, 2} := by
    ext z
    rw [mem_attachOf_iff, hcomp3]
    simp only [Set.mem_singleton_iff, exists_eq_left, hsupp, Set.mem_ofPred_eq,
      Set.mem_insert_iff]
    revert z; decide
  have hatt4 : attachOf tutteWitnessGraph {z | z ∈ p.support} 4 = {0, 1, 2} := by
    ext z
    rw [mem_attachOf_iff, hcomp4]
    simp only [Set.mem_singleton_iff, exists_eq_left, hsupp, Set.mem_ofPred_eq,
      Set.mem_insert_iff]
    revert z; decide
  have hcard3 : (attachOf tutteWitnessGraph {z | z ∈ p.support} 3).ncard = 2 := by
    rw [hatt3, Set.ncard_pair (by decide : (0 : Fin 5) ≠ 2)]
  have hcard4 : (attachOf tutteWitnessGraph {z | z ∈ p.support} 4).ncard = 3 := by
    rw [hatt4, Set.ncard_insert_of_notMem (by decide : (0 : Fin 5) ∉ ({1, 2} : Set (Fin 5))),
      Set.ncard_pair (by decide : (1 : Fin 5) ≠ 2)]
  refine ⟨p, ⟨by rw [Walk.isPath_def, hsupp]; decide, fun w hw ↦ ?_, fun x hxC hx ↦ ?_⟩,
    by rw [hsupp]; decide, by rw [hsupp]; decide, hcard3, hcard4⟩
  · have h34 : w = 3 ∨ w = 4 := by
      rw [hsupp] at hw; revert w hw; decide
    rcases h34 with rfl | rfl
    · exact le_trans (le_of_eq hcard3) (by decide)
    · exact le_of_eq hcard4
  · have hx3 : x = 3 := by
      rw [hsupp] at hx; revert x hxC hx; decide
    subst hx3
    exact le_of_eq hcard3

/-- On a `3`-vertex graph, a simple cycle `C` has length `3`, covers every vertex, and induces
adjacency between every pair of distinct vertices. -/
private lemma isComplete_of_isSimpleCycle_of_natCard_three [Finite V] {G : SimpleGraph V}
    {C : List V} (hC : IsSimpleCycle G C) (hcard : Nat.card V = 3) :
    C.length = 3 ∧ (∀ x : V, x ∈ C) ∧ ∀ a b : V, a ≠ b → G.Adj a b := by
  classical
  obtain ⟨hnd, hlen3, hcadj⟩ := hC
  have hClen : C.length = 3 := by
    have h1 : C.toFinset.card ≤ (Set.univ : Set V).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [List.toFinset_card_of_nodup hnd, Set.ncard_univ] at h1
    omega
  have hall : ∀ x : V, x ∈ C := fun x ↦ by
    have hsub : (C.toFinset : Set V) = Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, Set.ncard_univ, hClen, hcard]
    have hx : x ∈ (C.toFinset : Set V) := hsub ▸ Set.mem_univ x
    exact List.mem_toFinset.mp hx
  refine ⟨hClen, hall, fun a b hab ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall a)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall b)
  have hij : i ≠ j := fun hEq ↦ hab (by subst hEq; rfl)
  have h01 : G.Adj (C[0]'(by omega)) (C[1]'(by omega)) := by
    simpa only [hClen] using hcadj 0 (by omega)
  have h12 : G.Adj (C[1]'(by omega)) (C[2]'(by omega)) := by
    simpa only [hClen] using hcadj 1 (by omega)
  have h20 : G.Adj (C[2]'(by omega)) (C[0]'(by omega)) := by
    simpa only [hClen] using hcadj 2 (by omega)
  have hi3 : i < 3 := by omega
  have hj3 : j < 3 := by omega
  interval_cases i <;> interval_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h20.symm
  · exact h01.symm
  · exact (hij rfl).elim
  · exact h12
  · exact h20
  · exact h12.symm
  · exact (hij rfl).elim

/-- In a `3`-element type, any two distinct elements `v ≠ u` leave a unique third element `w`. -/
private lemma exists_third_vertex_of_natCard_three [Finite V] (hcard : Nat.card V = 3)
    {v u : V} (hvu : v ≠ u) :
    ∃ w : V, w ≠ v ∧ w ≠ u ∧ ∀ x : V, x = v ∨ x = w ∨ x = u := by
  classical
  have hex : ∃ w : V, w ≠ v ∧ w ≠ u := by
    by_contra hnone
    push Not at hnone
    have hsub : (Set.univ : Set V) ⊆ ({v, u} : Set V) := fun x _ ↦ by
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr (hnone x hxv)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hpair : ({v, u} : Set V).ncard ≤ 2 :=
      (Set.ncard_insert_le v {u}).trans (by rw [Set.ncard_singleton])
    rw [Set.ncard_univ] at hle
    omega
  obtain ⟨w, hwv, hwu⟩ := hex
  refine ⟨w, hwv, hwu, fun x ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hxv, hxw, hxu⟩ := hnot
  have h1 : ({x, v, w, u} : Finset V).card ≤ (Set.univ : Set V).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [Set.ncard_univ] at h1
  have hcard4 : ({x, v, w, u} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton, hxv, hxw, hxu, or_self,
          not_false_eq_true]),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton, hwv.symm, hvu, or_self,
          not_false_eq_true]),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_singleton, hwu, not_false_eq_true]),
      Finset.card_singleton]
  omega

/-- Base case `Nat.card V = 3`: in a `3`-vertex graph with outer `3`-cycle `C`, between any two
distinct vertices `v, u ∈ C` and any outer edge `e ∈ cycleEdgeSet C`, there is a `C`-Tutte path
containing `e`. -/
theorem exists_tuttePath_of_card_three [Finite V] {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) (hcard : Nat.card V = 3)
    {v u : V} (_hv : v ∈ C) (_hu : u ∈ C) (hvu : v ≠ u)
    {e : Sym2 V} (he : e ∈ cycleEdgeSet C) :
    ∃ p : G.Walk v u, IsTuttePath G C p ∧ e ∈ p.edges := by
  by_cases he_vu : e = s(v, u)
  · have hadj : G.Adj v u := hC.adj_of_mem_cycleEdgeSet (he_vu ▸ he)
    exact ⟨Walk.cons hadj Walk.nil, IsTuttePath.of_edge C hadj,
      by rw [he_vu, Walk.edges_cons]; exact List.mem_cons_self⟩
  · obtain ⟨hClen, _, hadj_all⟩ := isComplete_of_isSimpleCycle_of_natCard_three hC hcard
    obtain ⟨w, hwv, hwu, hall3⟩ := exists_third_vertex_of_natCard_three hcard hvu
    let p : G.Walk v u := Walk.cons (hadj_all v w hwv.symm) (Walk.cons (hadj_all w u hwu) Walk.nil)
    have hp_supp : ∀ x : V, x ∈ p.support := fun x ↦ by
      rcases hall3 x with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hp_tutte : IsTuttePath G C p :=
      ⟨Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil
          (by simp only [Walk.support_nil, List.mem_singleton]; exact hwu))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            hwv.symm, hvu, or_self, not_false_eq_true]),
       fun x hx ↦ (hx (hp_supp x)).elim,
       fun x _ hx ↦ (hx (hp_supp x)).elim⟩
    have he_mem : e ∈ p.edges := by
      obtain ⟨i, hi, rfl⟩ := he
      set a := C[i]'hi
      set b := C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))
      obtain ⟨_, _, hcadj⟩ := hC
      have hab : a ≠ b := (hcadj i hi).ne
      rcases hall3 a with ha | ha | ha <;> rcases hall3 b with hb | hb | hb
      · exact (hab (ha.trans hb.symm)).elim
      · rw [ha, hb]; exact List.mem_cons_self
      · exact (he_vu (by rw [ha, hb])).elim
      · rw [ha, hb, Sym2.eq_swap]; exact List.mem_cons_self
      · exact (hab (ha.trans hb.symm)).elim
      · rw [ha, hb]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact (he_vu (by rw [ha, hb, Sym2.eq_swap])).elim
      · rw [ha, hb, Sym2.eq_swap]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact (hab (ha.trans hb.symm)).elim
    exact ⟨p, hp_tutte, he_mem⟩

end TuttePath

/-! ### 3. From Circuit-Graph Tutte Paths to Tutte's Planar Hamiltonian Theorem -/

section TutteToHamiltonian

universe u

/-- Every vertex in a `k`-vertex-connected finite graph has at least `k` neighbors. -/
lemma le_ncard_neighborSet_of_isVertexConnected {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected k) (x : V) : k ≤ (G.neighborSet x).ncard := by
  by_contra hlt
  push Not at hlt
  have hcard : k + 1 ≤ Nat.card V := hk.add_one_le_natCard
  have hnot_univ : insert x (G.neighborSet x) ≠ (Set.univ : Set V) := by
    intro hEq
    have hle : (Set.univ : Set V).ncard ≤ (G.neighborSet x).ncard + 1 := by
      rw [← hEq]; exact Set.ncard_insert_le x (G.neighborSet x)
    rw [Set.ncard_univ] at hle
    omega
  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ insert x (G.neighborSet x) := by
    by_contra hall
    push Not at hall
    exact hnot_univ (Set.eq_univ_iff_forall.mpr hall)
  have hzx : z ≠ x := fun h ↦ hz (Or.inl h)
  have hzn : z ∉ G.neighborSet x := fun h ↦ hz (Or.inr h)
  have hS_lt : (G.neighborSet x).encard < k := by
    rw [← (Set.toFinite _).cast_ncard_eq]
    exact_mod_cast hlt
  obtain ⟨_, hconn⟩ := isVertexConnected_iff.mp hk
  obtain ⟨q⟩ := hconn hS_lt ⟨x, fun h ↦ h.ne rfl⟩ ⟨z, hzn⟩
  cases q with
  | nil => exact hzx rfl
  | @cons _ y _ hxy _ => exact y.property hxy

/-- Four pairwise-adjacent neighbors of `x` together with `x` form a copy of `K_5` in `G`. -/
private noncomputable def copyK5OfCliqueNeighbors {V : Type*} {G : SimpleGraph V} {x : V}
    {T : Finset V} (hT_sub : ∀ y ∈ T, G.Adj x y) (hT_card : T.card = 4)
    (hclique : ∀ v u : V, G.Adj x v → G.Adj x u → v ≠ u → G.Adj v u) :
    Copy (completeGraph (Fin 5)) G := by
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
  let fFun : Fin 5 → V := fun i ↦ if h : i.val < 4 then (e ⟨i.val, h⟩).val else x
  have hf_mem : ∀ (i : Fin 5) (hi : i.val < 4), G.Adj x (fFun i) := fun i hi ↦ by
    simp only [fFun, hi, ↓reduceDIte]
    exact hT_sub _ (e ⟨i.val, hi⟩).property
  have hf_inj : Function.Injective fFun := by
    intro i j hEq
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · simp only [fFun, hi, hj, ↓reduceDIte] at hEq
      have h1 : (⟨i.val, hi⟩ : Fin 4) = ⟨j.val, hj⟩ := e.injective (Subtype.ext hEq)
      exact Fin.ext (congrArg (fun k : Fin 4 ↦ k.val) h1)
    · simp only [fFun, hi, hj, ↓reduceDIte] at hEq
      exact ((hf_mem i hi).ne (by simpa only [fFun, hi, ↓reduceDIte] using hEq.symm)).elim
    · simp only [fFun, hi, hj, ↓reduceDIte] at hEq
      exact ((hf_mem j hj).ne (by simpa only [fFun, hj, ↓reduceDIte] using hEq)).elim
    · exact Fin.ext (by omega)
  exact
    { toHom :=
        { toFun := fFun
          map_rel' := fun {i j} hij ↦ by
            by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
            · exact hclique (fFun i) (fFun j) (hf_mem i hi) (hf_mem j hj) (hf_inj.ne hij)
            · simp only [fFun, hj, ↓reduceDIte]; exact (hf_mem i hi).symm
            · simp only [fFun, hi, ↓reduceDIte]; exact hf_mem j hj
            · exact (hij (Fin.ext (by omega))).elim }
      injective' := hf_inj }

/-- In a `4`-vertex-connected topologically planar graph, every vertex has two distinct
non-adjacent neighbors (since `K_5` is not topologically planar). -/
lemma exists_nonadj_neighbors_of_isVertexConnected_four {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) (hpl : G.IsTopologicallyPlanar) (x : V) :
    ∃ v u : V, G.Adj x v ∧ G.Adj x u ∧ v ≠ u ∧ ¬ G.Adj v u := by
  classical
  have hdeg : 4 ≤ (G.neighborSet x).ncard := le_ncard_neighborSet_of_isVertexConnected h4 x
  by_contra hnone
  push Not at hnone
  let S : Finset V := (Set.toFinite (G.neighborSet x)).toFinset
  have hScard : 4 ≤ S.card := by
    simpa only [S, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset] using hdeg
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
  have hT_sub : ∀ y ∈ T, G.Adj x y := fun y hy ↦ by
    have hmem : y ∈ S := hTS hy
    have hmem' : y ∈ G.neighborSet x := by simpa only [S, Set.Finite.mem_toFinset] using hmem
    exact hmem'
  let f : Copy (completeGraph (Fin 5)) G := copyK5OfCliqueNeighbors hT_sub hTcard hnone
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hpl
  exact not_isTopologicallyPlanar_completeGraph_fin5 (hD.comap_copy f).isTopologicallyPlanar

/-- Closing a simple `v`--`u` path `qG` avoiding `x` via edges `x -- v` and `u -- x` produces a
simple cycle `c` with `c.support.tail = qG.support ++ [x]`. -/
private lemma isCycle_cons_concat_of_isPath {V : Type*} {G : SimpleGraph V} {x v u : V}
    (hxv : G.Adj x v) (hxu : G.Adj x u) (hvu : v ≠ u) {qG : G.Walk v u}
    (hqG_path : qG.IsPath) (hx_not : x ∉ qG.support) :
    let c : G.Walk x x := Walk.cons hxv (qG.concat hxu.symm)
    c.IsCycle ∧ c.support.tail = qG.support ++ [x] ∧
      ∀ z : V, z ∈ c.support ↔ z = x ∨ z ∈ qG.support := by
  intro c
  have hc_tail_supp : c.support.tail = qG.support ++ [x] := by
    simp only [c, Walk.support_cons, Walk.support_concat, List.tail_cons]
  have hc_supp : ∀ z : V, z ∈ c.support ↔ z = x ∨ z ∈ qG.support := fun z ↦ by
    simp only [c, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append]
    tauto
  refine ⟨?_, hc_tail_supp, hc_supp⟩
  rw [Walk.isCycle_def]
  refine ⟨?_, (fun h ↦ by
    have := congrArg Walk.length h
    simp only [c, Walk.length_cons, Walk.length_nil] at this; omega), ?_⟩
  · rw [Walk.isTrail_def]
    simp only [c, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.nodup_cons,
      List.mem_append, List.mem_singleton, List.nodup_append]
    refine ⟨?_, hqG_path.edges_nodup, ⟨List.not_mem_nil, List.nodup_nil⟩, fun e he1 e' he2 hEq ↦ ?_⟩
    · rintro (heq | hEq)
      · exact hx_not (qG.fst_mem_support_of_mem_edges heq)
      · rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hxu.ne h1
        · exact hvu h2
    · subst hEq; subst he2
      exact hx_not (qG.snd_mem_support_of_mem_edges he1)
  · rw [hc_tail_supp, List.nodup_append]
    refine ⟨hqG_path.support_nodup, List.nodup_singleton x, fun a ha b hb hEq ↦ ?_⟩
    rw [List.mem_singleton] at hb
    exact hx_not (hb ▸ hEq ▸ ha)

/-- Pulling back the support of `c` into `G - {x}` recovers `q.support`, and every component and
attachment set of `G - c` outside `c` transfers cleanly to `(G - {x}) - q`. -/
private lemma compOf_and_attachOf_cycle_transfer {V : Type*} {G : SimpleGraph V}
    {x : V} {v' u' : ({x}ᶜ : Set V)} {q : (G.induce ({x}ᶜ : Set V)).Walk v' u'}
    {c : G.Walk x x}
    (hc_supp : ∀ z : V, z ∈ c.support ↔
      z = x ∨ z ∈ (q.map (Embedding.induce ({x}ᶜ : Set V)).toHom).support)
    {w : V} (hw : w ∉ c.support) :
    let w' : ({x}ᶜ : Set V) :=
      ⟨w, fun h ↦ hw ((hc_supp w).mpr (Or.inl (Set.mem_singleton_iff.mp h)))⟩
    w' ∉ q.support ∧
      Subtype.val '' compOf (G.induce ({x}ᶜ : Set V)) {z | z ∈ q.support} w' =
        compOf G {z | z ∈ c.support} w ∧
      attachOf G {z | z ∈ c.support} w ⊆
        insert x (Subtype.val '' attachOf (G.induce ({x}ᶜ : Set V)) {z | z ∈ q.support} w') := by
  intro w'
  have hqG_supp :
      (q.map (Embedding.induce ({x}ᶜ : Set V)).toHom).support = q.support.map Subtype.val :=
    Walk.support_map _ q
  have hw'_not : w' ∉ q.support := fun hm ↦
    hw ((hc_supp w).mpr (Or.inr (by rw [hqG_supp, List.mem_map]; exact ⟨w', hm, rfl⟩)))
  have hpreD : Subtype.val ⁻¹' ({z : V | z ∈ c.support} : Set V) =
      {z : ({x}ᶜ : Set V) | z ∈ q.support} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hc_supp, hqG_supp, List.mem_map]
    refine ⟨?_, fun ht ↦ Or.inr ⟨t, ht, rfl⟩⟩
    rintro (hEq | ⟨a, ha, hEq⟩)
    · exact (t.property (Set.mem_singleton_iff.mpr hEq)).elim
    · obtain rfl : t = a := Subtype.ext hEq.symm; exact ha
  have hcomp_eq : Subtype.val '' compOf (G.induce ({x}ᶜ : Set V)) {z | z ∈ q.support} w' =
      compOf G {z | z ∈ c.support} w := by
    rw [← hpreD]
    exact compOf_induce_image_eq (D := ({x}ᶜ : Set V)) (w := w') fun _ _ _ b hb _ ↦
      fun hbx ↦ hb ((hc_supp b).mpr (Or.inl (Set.mem_singleton_iff.mp hbx)))
  refine ⟨hw'_not, hcomp_eq, fun z hz ↦ ?_⟩
  obtain ⟨hzc, y, hy, hzy⟩ := mem_attachOf_iff.mp hz
  by_cases hzx : z = x
  · exact Or.inl hzx
  · have hzD : z ∈ ({x}ᶜ : Set V) := fun h ↦ hzx (Set.mem_singleton_iff.mp h)
    have hz_q : (⟨z, hzD⟩ : ({x}ᶜ : Set V)) ∈ q.support := by
      have h1 : (⟨z, hzD⟩ : ({x}ᶜ : Set V)) ∈ Subtype.val ⁻¹' ({t : V | t ∈ c.support} : Set V) :=
        hzc
      rwa [hpreD] at h1
    obtain ⟨y', hy', rfl⟩ :
        y ∈ Subtype.val '' compOf (G.induce ({x}ᶜ : Set V)) {z | z ∈ q.support} w' := by
      rw [hcomp_eq]; exact hy
    exact Or.inr ⟨⟨z, hzD⟩, mem_attachOf_iff.mpr ⟨hz_q, y', hy', hzy⟩, rfl⟩

/-- For a `C_D`-Tutte path `q` in `G - {x}` closed through `x` into a cycle `c`, every vertex
`w ∉ c.support` has at most `3` attachments on `c`. -/
private lemma attachOf_cycle_ncard_le_three {V : Type*} [Finite V] {G : SimpleGraph V}
    {x : V} {C_D : List ({x}ᶜ : Set V)}
    (hCD_adj : ∀ y : ({x}ᶜ : Set V), G.Adj y.val x → y ∈ C_D)
    {v' u' : ({x}ᶜ : Set V)} {q : (G.induce ({x}ᶜ : Set V)).Walk v' u'}
    (hq_tutte : IsTuttePath (G.induce ({x}ᶜ : Set V)) C_D q) {c : G.Walk x x}
    (hc_supp : ∀ z : V, z ∈ c.support ↔
      z = x ∨ z ∈ (q.map (Embedding.induce ({x}ᶜ : Set V)).toHom).support)
    {w : V} (hw : w ∉ c.support) :
    (attachOf G {z | z ∈ c.support} w).ncard ≤ 3 := by
  let w' : ({x}ᶜ : Set V) :=
    ⟨w, fun h ↦ hw ((hc_supp w).mpr (Or.inl (Set.mem_singleton_iff.mp h)))⟩
  obtain ⟨hw'_not, hcomp_eq, hA_sub⟩ := compOf_and_attachOf_cycle_transfer hc_supp hw
  let A : Set V := attachOf G {z | z ∈ c.support} w
  by_cases hxA : x ∈ A
  · obtain ⟨_, y, hy, hxy⟩ := mem_attachOf_iff.mp hxA
    obtain ⟨y', hy', rfl⟩ :
        y ∈ Subtype.val '' compOf (G.induce ({x}ᶜ : Set V)) {z | z ∈ q.support} w' := by
      rw [hcomp_eq]; exact hy
    have hle2 := hq_tutte.attach_le_two_of_hit_cycle hy' (hCD_adj y' hxy.symm)
    calc A.ncard
        ≤ (insert x (Subtype.val '' attachOf (G.induce ({x}ᶜ : Set V))
            {z | z ∈ q.support} w')).ncard := Set.ncard_le_ncard hA_sub (Set.toFinite _)
      _ ≤ (Subtype.val '' attachOf (G.induce ({x}ᶜ : Set V)) {z | z ∈ q.support} w').ncard + 1 :=
          Set.ncard_insert_le _ _
      _ = (attachOf (G.induce ({x}ᶜ : Set V)) {z | z ∈ q.support} w').ncard + 1 := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      _ ≤ 3 := by omega
  · have hA_sub' :
        A ⊆ Subtype.val '' attachOf (G.induce ({x}ᶜ : Set V)) {z | z ∈ q.support} w' :=
      fun z hz ↦ (hA_sub hz).resolve_left (fun hEq ↦ hxA (hEq ▸ hz))
    calc A.ncard
        ≤ (Subtype.val '' attachOf (G.induce ({x}ᶜ : Set V)) {z | z ∈ q.support} w').ncard :=
          Set.ncard_le_ncard hA_sub' (Set.toFinite _)
      _ = (attachOf (G.induce ({x}ᶜ : Set V)) {z | z ∈ q.support} w').ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
      _ ≤ 3 := hq_tutte.attach_le_three w' hw'_not

/-- In a `4`-vertex-connected finite graph, any cycle of length at least `4` whose complement
components each have at most `3` attachments must span the whole vertex set. -/
private lemma mem_support_of_attachOf_ncard_le_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) {x : V} {c : G.Walk x x} (hc_cycle : c.IsCycle)
    (hlen : 4 ≤ c.support.tail.length)
    (hbound : ∀ w : V, w ∉ c.support → (attachOf G {z | z ∈ c.support} w).ncard ≤ 3) :
    ∀ w : V, w ∈ c.support := by
  classical
  have hc_ge4 : 4 ≤ ({z : V | z ∈ c.support} : Set V).ncard := by
    have hsub : (c.support.tail.toFinset : Set V) ⊆ {z : V | z ∈ c.support} := fun z hz ↦
      List.mem_of_mem_tail (List.mem_toFinset.mp (Finset.mem_coe.mp hz))
    have hcard_tail := List.toFinset_card_of_nodup hc_cycle.support_nodup
    calc 4 ≤ c.support.tail.toFinset.card := by omega
      _ = (c.support.tail.toFinset : Set V).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ ({z : V | z ∈ c.support} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  intro w
  by_contra hw
  let A : Set V := attachOf G {z | z ∈ c.support} w
  have hA_le3 : A.ncard ≤ 3 := hbound w hw
  obtain ⟨z₀, hz₀c, hz₀A⟩ : ∃ z₀ : V, z₀ ∈ c.support ∧ z₀ ∉ A := by
    by_contra hnone
    push Not at hnone
    have hle : ({z : V | z ∈ c.support} : Set V).ncard ≤ A.ncard :=
      Set.ncard_le_ncard hnone (Set.toFinite _)
    omega
  have hwA : w ∉ A := fun hm ↦ hw (attachOf_subset hm)
  have hA_lt4 : A.encard < 4 := by
    rw [← (Set.toFinite A).cast_ncard_eq]
    exact_mod_cast Nat.lt_succ_of_le hA_le3
  obtain ⟨_, hconn⟩ := isVertexConnected_iff.mp h4
  obtain ⟨r⟩ := hconn hA_lt4 ⟨w, hwA⟩ ⟨z₀, hz₀A⟩
  let rG : G.Walk w z₀ := r.map (Embedding.induce Aᶜ).toHom
  obtain ⟨a, haA, har⟩ := exists_mem_attachOf_of_walk (S := {z : V | z ∈ c.support}) hw hz₀c rG
  have hrG_supp : rG.support = r.support.map Subtype.val := Walk.support_map _ r
  rw [hrG_supp, List.mem_map] at har
  obtain ⟨t, _, rfl⟩ := har
  exact t.property haA

/-- Closing a `C_D`-Tutte path `q` between two non-adjacent neighbors `v, u` of `x` in `G - {x}`
yields a Hamiltonian cycle in any `4`-vertex-connected finite graph `G`. -/
private lemma isHamiltonian_of_deleted_tuttePath {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h4 : G.IsVertexConnected 4) {x v u : V}
    (hxv : G.Adj x v) (hxu : G.Adj x u) (hvu : v ≠ u) (hnadj : ¬ G.Adj v u)
    {C_D : List ({x}ᶜ : Set V)} (hCD_adj : ∀ y : ({x}ᶜ : Set V), G.Adj y.val x → y ∈ C_D)
    {q : (G.induce ({x}ᶜ : Set V)).Walk
      ⟨v, fun h ↦ hxv.ne (Set.mem_singleton_iff.mp h).symm⟩
      ⟨u, fun h ↦ hxu.ne (Set.mem_singleton_iff.mp h).symm⟩}
    (hq_tutte : IsTuttePath (G.induce ({x}ᶜ : Set V)) C_D q) : G.IsHamiltonian := by
  let qG : G.Walk v u := q.map (Embedding.induce ({x}ᶜ : Set V)).toHom
  have hqG_supp : qG.support = q.support.map Subtype.val := Walk.support_map _ q
  have hqG_path : qG.IsPath := by
    rw [Walk.isPath_def, hqG_supp]
    exact hq_tutte.isPath.support_nodup.map Subtype.val_injective
  have hx_not_qG : x ∉ qG.support := fun hm ↦ by
    rw [hqG_supp, List.mem_map] at hm
    obtain ⟨w, -, hwx⟩ := hm
    exact w.property (Set.mem_singleton_iff.mpr hwx)
  have hqG_len : 2 ≤ qG.length := by
    cases hq0 : qG with
    | nil => exact (hvu rfl).elim
    | cons h1 q' => cases q' with
      | nil => exact (hnadj h1).elim
      | cons _ _ => simp only [Walk.length_cons]; omega
  obtain ⟨hc_cycle, hc_tail_supp, hc_supp⟩ :=
    isCycle_cons_concat_of_isPath hxv hxu hvu hqG_path hx_not_qG
  let c : G.Walk x x := Walk.cons hxv (qG.concat hxu.symm)
  have hlen4 : 4 ≤ c.support.tail.length := by
    rw [hc_tail_supp, List.length_append, List.length_singleton, Walk.length_support]; omega
  have hcover := mem_support_of_attachOf_ncard_le_three h4 hc_cycle hlen4 fun w hw ↦
    attachOf_cycle_ncard_le_three hCD_adj hq_tutte hc_supp hw
  intro _
  refine ⟨x, c, hc_cycle, fun w ↦ ?_⟩
  have hctail : c.tail.support = c.support.tail := by
    simp only [c, Walk.tail_cons, Walk.support_cons, List.tail_cons]
    exact Walk.support_copy _ _ _
  rw [hctail]
  refine List.count_eq_one_of_mem hc_cycle.support_nodup ?_
  rw [hc_tail_supp, List.mem_append, List.mem_singleton]
  exact (hc_supp w).mp (hcover w) |>.symm

/-- **Tutte's Hamiltonian Theorem from Circuit-Graph Tutte Paths**: assuming every finite circuit
graph admits a Tutte path through any prescribed outer edge between any two distinct outer
vertices, every finite `4`-vertex-connected topologically planar graph is Hamiltonian. -/
theorem isHamiltonian_of_isVertexConnected_four_of_circuitTuttePath
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (h4 : G.IsVertexConnected 4)
    (htutte : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν : W → ℂ}
      {γ : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν a) (ν b)} {C : List W},
      IsCircuitGraph H ν γ C → ∀ {v u : W}, v ∈ C → u ∈ C → v ≠ u →
      ∀ {e : Sym2 W}, e ∈ cycleEdgeSet C →
        ∃ p : H.Walk v u, IsTuttePath H C p ∧ e ∈ p.edges) :
    G.IsHamiltonian := by
  obtain ⟨ν, γ, C, hCG⟩ := IsCircuitGraph.of_isVertexConnected_three (h4.anti (by norm_num)) hpl
  let x : V := C[0]'hCG.outer.cycle.length_pos
  obtain ⟨v, u, hxv, hxu, hvu, hnadj⟩ :=
    exists_nonadj_neighbors_of_isVertexConnected_four h4 hpl x
  have hxD : x ∉ ({x}ᶜ : Set V) := fun h ↦ h rfl
  have hD2 : (G.induce ({x}ᶜ : Set V)).IsVertexConnected 2 :=
    (h4.anti (by rw [Set.encard_singleton]; norm_num)).induce_compl (Set.finite_singleton x)
  have hreach : ∀ y : V, y ∉ ({x}ᶜ : Set V) →
      ∃ q : G.Walk x y, ∀ z ∈ q.support, z ∉ ({x}ᶜ : Set V) := fun y hyD ↦ by
      obtain rfl : y = x := by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using hyD
      refine ⟨Walk.nil, fun z hz ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ hxD
  obtain ⟨C_D, hCD, -, -, -, hCD_adj⟩ :=
    hCG.of_outerDeleted_block (List.getElem_mem hCG.outer.cycle.length_pos) hxD hD2 hreach
  let v' : ({x}ᶜ : Set V) := ⟨v, fun h ↦ hxv.ne (Set.mem_singleton_iff.mp h).symm⟩
  let u' : ({x}ᶜ : Set V) := ⟨u, fun h ↦ hxu.ne (Set.mem_singleton_iff.mp h).symm⟩
  obtain ⟨_, hCD_len, _⟩ := hCD.outer.cycle
  have he_mem : s(C_D[0]'(by omega), C_D[(0 + 1) % C_D.length]'(Nat.mod_lt _ (by omega))) ∈
      cycleEdgeSet C_D := ⟨0, by omega, rfl⟩
  obtain ⟨q, hq_tutte, -⟩ := htutte hCD (hCD_adj v' x hxv.symm hxD) (hCD_adj u' x hxu.symm hxD)
    (fun hEq ↦ hvu (congrArg Subtype.val hEq)) he_mem
  exact isHamiltonian_of_deleted_tuttePath h4 hxv hxu hvu hnadj
    (fun y hyx ↦ hCD_adj y x hyx hxD) hq_tutte

end TutteToHamiltonian

end PaperLib.PlanarHamiltonian
