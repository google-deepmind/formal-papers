module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Equipartite Subgraphs, Vertex-Induced Potentials, and $t$-Matchings

This module develops reusable graph-theoretic infrastructure for complete equipartite
subgraphs $K_{p \times q}$ inside simple graphs, vertex-induced edge weights and potential
functions, $t$-matchings and co-$t$-matchings under edge-set complementation, and
$K_{p \times q}$-free, $K_{t+1}$-free, and restricted ($K_{t+1}$-free and $K_{t,t}$-free)
$t$-matchings with their covering co-$t$-matching duals.

## Main definitions

- `PaperLib.SimpleGraph.EquipartiteSubgraph`: a complete equipartite subgraph $K_{p \times q}$
  inside `G : SimpleGraph V` with $p \ge 2$ pairwise disjoint classes of size $q \ge 1$.
- `PaperLib.SimpleGraph.EquipartiteSubgraph.verts`,
  `PaperLib.SimpleGraph.EquipartiteSubgraph.edges`,
  `PaperLib.SimpleGraph.EquipartiteSubgraph.toSubgraph`,
  `PaperLib.SimpleGraph.EquipartiteSubgraph.weight`: vertex finset, cross-class edge finset,
  subgraph realization, and total edge weight.
- `PaperLib.SimpleGraph.EquipartiteSubgraph.toSubgraphCoeIso`,
  `PaperLib.SimpleGraph.EquipartiteSubgraph.cliqueEquiv`,
  `PaperLib.SimpleGraph.joinEmptyGraphIsoCompleteEquipartite`,
  `PaperLib.SimpleGraph.joinCompleteEquipartiteEmptyGraphIso`: canonical isomorphisms with
  `completeEquipartiteGraph` and `(t + 1)`-cliques.
- `PaperLib.SimpleGraph.IsPotentialOn`, `PaperLib.SimpleGraph.IsVertexInducedOn`,
  `PaperLib.SimpleGraph.bipartiteShift`: vertex potentials $w(\{u, v\}) = r(u) + r(v)$ on
  induced subgraphs and bipartite $\pm \delta$ shifts.
- `PaperLib.SimpleGraph.edgeDegree`, `PaperLib.SimpleGraph.IsTMatching`,
  `PaperLib.SimpleGraph.IsCoTMatching`, `PaperLib.SimpleGraph.IsPartiteFreeTMatching`,
  `PaperLib.SimpleGraph.IsPartiteCoveringCoTMatching`,
  `PaperLib.SimpleGraph.IsCliqueFreeTMatching`,
  `PaperLib.SimpleGraph.IsCliqueCoveringCoTMatching`,
  `PaperLib.SimpleGraph.IsRestrictedTMatching`, `PaperLib.SimpleGraph.IsCoveringCoTMatching`,
  `PaperLib.SimpleGraph.edgeSetWeight`: $t$-matchings, co-$t$-matchings, forbidden-subgraph
  variants, and edge-set weights.

## Main results

- `PaperLib.SimpleGraph.EquipartiteSubgraph.exists_unique_class_of_mem_verts`,
  `PaperLib.SimpleGraph.EquipartiteSubgraph.card_verts`,
  `PaperLib.SimpleGraph.EquipartiteSubgraph.degree_in_edges`,
  `PaperLib.SimpleGraph.EquipartiteSubgraph.two_mul_card_edges`,
  `PaperLib.SimpleGraph.EquipartiteSubgraph.ext_edges`: combinatorial invariants and edge-set
  extensionality of $K_{p \times q}$ subgraphs.
- `PaperLib.SimpleGraph.IsPotentialOn.eq_of_triangle`,
  `PaperLib.SimpleGraph.IsPotentialOn.eq_of_equipartiteSubgraph`,
  `PaperLib.SimpleGraph.isPotentialOn_bipartite_shift_iff`,
  `PaperLib.SimpleGraph.EquipartiteSubgraph.weight_eq_sum_potential`: potential uniqueness on
  triangles and $p \ge 3$ multipartite subgraphs, bipartite shift classification, and edge-weight
  summation.
- `PaperLib.SimpleGraph.isCoTMatching_iff_degree_le`,
  `PaperLib.SimpleGraph.isCoTMatching_iff_of_degree_le`,
  `PaperLib.SimpleGraph.isPartiteFreeTMatching_iff_compl`,
  `PaperLib.SimpleGraph.isCliqueFreeTMatching_iff_compl`,
  `PaperLib.SimpleGraph.isRestrictedTMatching_iff_compl`,
  `PaperLib.SimpleGraph.isRestrictedTMatching_iff_isPartiteFreeTMatching_and`,
  `PaperLib.SimpleGraph.edgeSetWeight_sdiff`: bounded-degree characterization, complement duality,
  and weight complementation.

## References

- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, vol. 244,
  Springer, 2007, doi:10.1007/978-1-84628-970-5.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, vol. 184, Springer, 1998,
  doi:10.1007/978-1-4612-0619-4.
- J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*, Journal of Research of the
  National Bureau of Standards, Section B 69B (1965), 125–130, doi:10.6028/jres.069b.013.
- W. T. Tutte, *The factors of graphs*, Canadian Journal of Mathematics 4 (1952), 314–328,
  doi:10.4153/cjm-1952-028-2.
* Katarzyna Paluch, Mateusz Wasylkiewicz, *Clique-free t-matchings in degree-bounded graphs*,
  arXiv:2405.00429 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Complete Equipartite Subgraphs -/

section EquipartiteSubgraph

/-- A complete equipartite subgraph $K_{p \times q}$ inside `G : SimpleGraph V` with `p ≥ 2`
pairwise disjoint vertex classes each of cardinality `q ≥ 1` and all cross-class edges in `G`. -/
@[ext]
structure EquipartiteSubgraph {V : Type*} (G : SimpleGraph V) (p q : ℕ) where
  /-- The `p` disjoint vertex classes of size `q`. -/
  classes : Finset (Finset V)
  /-- At least two vertex classes. -/
  two_le : 2 ≤ p
  /-- At least one vertex per class. -/
  one_le : 1 ≤ q
  /-- Number of classes equals `p`. -/
  card_classes : classes.card = p
  /-- Every class has cardinality `q`. -/
  card_mem : ∀ c ∈ classes, c.card = q
  /-- Classes are pairwise disjoint. -/
  pairwiseDisjoint : (classes : Set (Finset V)).PairwiseDisjoint id
  /-- Distinct classes are completely joined by edges of `G`. -/
  adj_of_ne : ∀ c₁ ∈ classes, ∀ c₂ ∈ classes, c₁ ≠ c₂ → ∀ u ∈ c₁, ∀ v ∈ c₂, G.Adj u v

namespace EquipartiteSubgraph

variable {V : Type*} {G : SimpleGraph V} {p q : ℕ}

private lemma exists_ne_of_one_lt_card {α : Type*} {s : Finset α}
    (hs : 1 < s.card) (a : α) : ∃ b ∈ s, b ≠ a := by
  classical
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hs
  by_cases hba : b = a
  · exact ⟨c, hc, fun hca ↦ hbc (hba.trans hca.symm)⟩
  · exact ⟨b, hb, hba⟩

/-- Smart constructor for `EquipartiteSubgraph` deducing `pairwiseDisjoint` from cross-class
adjacency and irreflexivity of `G`. -/
def ofAdj (classes : Finset (Finset V)) (two_le : 2 ≤ p) (one_le : 1 ≤ q)
    (card_classes : classes.card = p) (card_mem : ∀ c ∈ classes, c.card = q)
    (adj_of_ne : ∀ c₁ ∈ classes, ∀ c₂ ∈ classes, c₁ ≠ c₂ → ∀ u ∈ c₁, ∀ v ∈ c₂, G.Adj u v) :
    EquipartiteSubgraph G p q where
  classes := classes
  two_le := two_le
  one_le := one_le
  card_classes := card_classes
  card_mem := card_mem
  pairwiseDisjoint := fun c₁ hc₁ c₂ hc₂ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    G.loopless.irrefl v (adj_of_ne c₁ hc₁ c₂ hc₂ hne v hv₁ v hv₂)
  adj_of_ne := adj_of_ne

/-- Decidable equality for `EquipartiteSubgraph G p q` via `classes`. -/
instance instDecidableEqEquipartiteSubgraph (G : SimpleGraph V) (p q : ℕ) [DecidableEq V] :
    DecidableEq (EquipartiteSubgraph G p q) :=
  fun H₁ H₂ ↦ decidable_of_iff (H₁.classes = H₂.classes) EquipartiteSubgraph.ext_iff.symm

/-- Finiteness of `EquipartiteSubgraph G p q` when `V` is finite. -/
noncomputable instance instFintypeEquipartiteSubgraph (G : SimpleGraph V) (p q : ℕ)
    [Fintype V] : Fintype (EquipartiteSubgraph G p q) := by
  have : Finite (EquipartiteSubgraph G p q) :=
    Finite.of_injective EquipartiteSubgraph.classes fun _ _ ↦ EquipartiteSubgraph.ext
  exact Fintype.ofFinite _

/-- The vertex finset of an equipartite subgraph `H`, formed as the disjoint union of
`H.classes`. -/
def verts (H : EquipartiteSubgraph G p q) : Finset V :=
  H.classes.disjiUnion id H.pairwiseDisjoint

/-- Definitional unfolding of `EquipartiteSubgraph.verts`. -/
theorem verts_def (H : EquipartiteSubgraph G p q) :
    H.verts = H.classes.disjiUnion id H.pairwiseDisjoint := by rfl

/-- When `[DecidableEq V]` is available, `H.verts` equals `H.classes.biUnion id`. -/
theorem verts_eq_biUnion (H : EquipartiteSubgraph G p q) [DecidableEq V] :
    H.verts = H.classes.biUnion id :=
  Finset.disjiUnion_eq_biUnion _ _ _

/-- A vertex belongs to `H.verts` if and only if it belongs to some class in `H.classes`. -/
@[simp, grind =]
theorem mem_verts {H : EquipartiteSubgraph G p q} {v : V} :
    v ∈ H.verts ↔ ∃ c ∈ H.classes, v ∈ c :=
  Finset.mem_disjiUnion

/-- Every member of a class in `H.classes` belongs to `H.verts`. -/
theorem mem_verts_of_mem {H : EquipartiteSubgraph G p q} {c : Finset V} (hc : c ∈ H.classes)
    {v : V} (hv : v ∈ c) : v ∈ H.verts :=
  mem_verts.mpr ⟨c, hc, hv⟩

/-- Two classes of `H` sharing a vertex must be equal. -/
theorem eq_of_mem_classes {H : EquipartiteSubgraph G p q} {c₁ c₂ : Finset V}
    (hc₁ : c₁ ∈ H.classes) (hc₂ : c₂ ∈ H.classes) {v : V} (hv₁ : v ∈ c₁) (hv₂ : v ∈ c₂) :
    c₁ = c₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (H.pairwiseDisjoint hc₁ hc₂ hne) hv₁ hv₂

/-- Every vertex in `H.verts` belongs to a unique class in `H.classes`. -/
theorem exists_unique_class_of_mem_verts (H : EquipartiteSubgraph G p q) :
    ∀ {v : V}, v ∈ H.verts → ∃! c ∈ H.classes, v ∈ c := by
  intro v hv
  obtain ⟨c, hc, hvc⟩ := mem_verts.mp hv
  exact ⟨c, ⟨hc, hvc⟩, fun c' ⟨hc', hvc'⟩ ↦ H.eq_of_mem_classes hc' hc hvc' hvc⟩

/-- The number of vertices in `H : EquipartiteSubgraph G p q` equals `p * q`. -/
theorem card_verts (H : EquipartiteSubgraph G p q) : H.verts.card = p * q := by
  rw [verts, Finset.card_disjiUnion]
  dsimp only [id_eq]
  rw [Finset.sum_congr rfl fun c hc ↦ H.card_mem c hc, Finset.sum_const,
    smul_eq_mul, H.card_classes]

/-- Every equipartite subgraph `H` has at least one vertex. -/
theorem verts_nonempty (H : EquipartiteSubgraph G p q) : H.verts.Nonempty := by
  rw [← Finset.card_pos, H.card_verts]
  have hp : 0 < p := lt_of_lt_of_le (by decide) H.two_le
  have hq : 0 < q := lt_of_lt_of_le (by decide) H.one_le
  exact Nat.mul_pos hp hq

/-- The edge finset of an equipartite subgraph `H`, consisting of all `s(u, v)` with `u` and `v`
in distinct classes of `H`. -/
def edges (H : EquipartiteSubgraph G p q) [DecidableEq V] : Finset (Sym2 V) :=
  H.classes.offDiag.biUnion fun c ↦ (c.1 ×ˢ c.2).image fun x ↦ s(x.1, x.2)

/-- Definitional unfolding of `EquipartiteSubgraph.edges`. -/
theorem edges_def (H : EquipartiteSubgraph G p q) [DecidableEq V] :
    H.edges = H.classes.offDiag.biUnion fun c ↦ (c.1 ×ˢ c.2).image fun x ↦ s(x.1, x.2) := by rfl

/-- Membership characterization for `EquipartiteSubgraph.edges`. -/
@[grind =]
theorem mem_edges {H : EquipartiteSubgraph G p q} [DecidableEq V] {e : Sym2 V} :
    e ∈ H.edges ↔ ∃ c₁ ∈ H.classes, ∃ c₂ ∈ H.classes, c₁ ≠ c₂ ∧ ∃ u ∈ c₁, ∃ v ∈ c₂,
      e = s(u, v) := by
  simp only [edges, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_image,
    Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨c₁, c₂, ⟨hc₁, hc₂, hne⟩, u, v, ⟨hu, hv⟩, rfl⟩
    exact ⟨c₁, hc₁, c₂, hc₂, hne, u, hu, v, hv, rfl⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, u, hu, v, hv, rfl⟩
    exact ⟨c₁, c₂, ⟨hc₁, hc₂, hne⟩, u, v, ⟨hu, hv⟩, rfl⟩

/-- Pair membership characterization for `EquipartiteSubgraph.edges`. -/
theorem mk_mem_edges {H : EquipartiteSubgraph G p q} [DecidableEq V] {u v : V} :
    s(u, v) ∈ H.edges ↔ ∃ c₁ ∈ H.classes, ∃ c₂ ∈ H.classes, c₁ ≠ c₂ ∧ u ∈ c₁ ∧ v ∈ c₂ := by
  rw [mem_edges]
  constructor
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, u', hu', v', hv', huv⟩
    rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨c₁, hc₁, c₂, hc₂, hne, hu', hv'⟩
    · exact ⟨c₂, hc₂, c₁, hc₁, hne.symm, hv', hu'⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, hu, hv⟩
    exact ⟨c₁, hc₁, c₂, hc₂, hne, u, hu, v, hv, rfl⟩

/-- Every edge `s(u, v) ∈ H.edges` is an edge of the ambient graph `G`. -/
theorem adj_of_mk_mem_edges {H : EquipartiteSubgraph G p q} [DecidableEq V] {u v : V}
    (h : s(u, v) ∈ H.edges) : G.Adj u v := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hne, hu, hv⟩ := mk_mem_edges.mp h
  exact H.adj_of_ne c₁ hc₁ c₂ hc₂ hne u hu v hv

/-- No edge in `H.edges` is a diagonal pair. -/
theorem not_isDiag_of_mem_edges {H : EquipartiteSubgraph G p q} [DecidableEq V] {e : Sym2 V}
    (he : e ∈ H.edges) : ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff]
    exact (H.adj_of_mk_mem_edges he).ne

/-- Every endpoint of an edge in `H.edges` lies in `H.verts`. -/
theorem mem_verts_of_mem_edges {H : EquipartiteSubgraph G p q} [DecidableEq V] {e : Sym2 V}
    (he : e ∈ H.edges) {v : V} (hv : v ∈ e) : v ∈ H.verts := by
  obtain ⟨c₁, hc₁, c₂, hc₂, _, u, hu, w, hw, rfl⟩ := mem_edges.mp he
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact mem_verts_of_mem hc₁ hu
  · exact mem_verts_of_mem hc₂ hw

/-- A vertex lies in `H.verts` if and only if it is incident to some edge in `H.edges`. -/
theorem mem_verts_iff_exists_mem_edges {H : EquipartiteSubgraph G p q} [DecidableEq V] {v : V} :
    v ∈ H.verts ↔ ∃ e ∈ H.edges, v ∈ e := by
  refine ⟨fun hv ↦ ?_, fun ⟨e, he, hv⟩ ↦ mem_verts_of_mem_edges he hv⟩
  obtain ⟨c₁, hc₁, hv₁⟩ := mem_verts.mp hv
  have h1lt : 1 < H.classes.card := by rw [H.card_classes]; exact H.two_le
  obtain ⟨c₂, hc₂, hne⟩ := exists_ne_of_one_lt_card h1lt c₁
  have hpos : 0 < c₂.card := by rw [H.card_mem c₂ hc₂]; exact H.one_le
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨s(v, w), mk_mem_edges.mpr ⟨c₁, hc₁, c₂, hc₂, hne.symm, hv₁, hw⟩, Sym2.mem_mk_left v w⟩

/-- The edges of `H` form a subset of `G.edgeFinset`. -/
theorem edges_subset_edgeFinset (H : EquipartiteSubgraph G p q) [DecidableEq V]
    [Fintype G.edgeSet] : H.edges ⊆ G.edgeFinset := by
  intro e he
  induction e using Sym2.ind with
  | _ u v => exact G.mem_edgeFinset.mpr (H.adj_of_mk_mem_edges he)

private lemma filter_edges_eq_image {H : EquipartiteSubgraph G p q} [DecidableEq V]
    {c₀ : Finset V} (hc₀ : c₀ ∈ H.classes) {v : V} (hv : v ∈ c₀) :
    (H.edges.filter fun e ↦ v ∈ e) = (H.verts \ c₀).image fun u ↦ s(v, u) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨hmem, hvin⟩
      obtain ⟨c₁, hc₁, c₂, hc₂, hne, u, hu, w, hw, heq⟩ := mem_edges.mp hmem
      have hv_eq : v ∈ s(u, w) := heq ▸ hvin
      rcases Sym2.mem_iff.mp hv_eq with rfl | rfl
      · have hc : c₁ = c₀ := H.eq_of_mem_classes hc₁ hc₀ hu hv
        subst hc
        refine ⟨w, ⟨mem_verts_of_mem hc₂ hw, fun hw0 ↦ hne ?_⟩, heq.symm⟩
        exact (H.eq_of_mem_classes hc₂ hc₀ hw hw0).symm
      · have hc : c₂ = c₀ := H.eq_of_mem_classes hc₂ hc₀ hw hv
        subst hc
        refine ⟨u, ⟨mem_verts_of_mem hc₁ hu, fun hu0 ↦ hne ?_⟩, ?_⟩
        · exact H.eq_of_mem_classes hc₁ hc₀ hu hu0
        · rw [Sym2.eq_swap]; exact heq.symm
    · rintro ⟨u, ⟨hu_verts, hu_not⟩, heq⟩
      obtain ⟨c₁, hc₁, hu₁⟩ := mem_verts.mp hu_verts
      have hne : c₀ ≠ c₁ := fun h ↦ hu_not (h ▸ hu₁)
      have hmem : s(v, u) ∈ H.edges := mk_mem_edges.mpr ⟨c₀, hc₀, c₁, hc₁, hne, hv, hu₁⟩
      refine ⟨heq ▸ hmem, ?_⟩
      rw [← heq]
      exact Sym2.mem_mk_left v u

/-- Every vertex `v ∈ H.verts` is incident to `(p - 1) * q` edges in `H.edges`. -/
theorem degree_in_edges (H : EquipartiteSubgraph G p q) [DecidableEq V] {v : V}
    (hv : v ∈ H.verts) : (H.edges.filter fun e ↦ v ∈ e).card = (p - 1) * q := by
  obtain ⟨c₀, hc₀, hv₀⟩ := mem_verts.mp hv
  rw [filter_edges_eq_image hc₀ hv₀, Finset.card_image_of_injOn]
  · have hsub : c₀ ⊆ H.verts := fun x hx ↦ mem_verts_of_mem hc₀ hx
    rw [Finset.card_sdiff_of_subset hsub, H.card_verts, H.card_mem c₀ hc₀,
      Nat.mul_sub_right_distrib, Nat.one_mul]
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hu₁ hu₂
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact False.elim (hu₂.2 (h ▸ hv₀))

private lemma sum_ite_mem_sym2 {M : Type*} [AddCommMonoid M] [DecidableEq V]
    {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (f : V → M) :
    (∑ x ∈ S, if x ∈ s(u, v) then f x else 0) = f u + f v := by
  have hsplit : (∑ x ∈ S, if x ∈ s(u, v) then f x else 0) =
      (∑ x ∈ S, if x = u then f x else 0) + ∑ x ∈ S, if x = v then f x else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_ne x u with rfl | hxu <;> rcases eq_or_ne x v with rfl | hxv
    · exact False.elim (huv rfl)
    · simp [huv]
    · simp [huv.symm]
    · simp [hxu, hxv]
  rw [hsplit, Finset.sum_ite_eq' S u f, Finset.sum_ite_eq' S v f]
  simp [hu, hv]

/-- Twice the number of edges in `H : EquipartiteSubgraph G p q` equals
`p * q * ((p - 1) * q)`. -/
theorem two_mul_card_edges (H : EquipartiteSubgraph G p q) [DecidableEq V] :
    2 * H.edges.card = p * q * ((p - 1) * q) := by
  have h1 : (∑ v ∈ H.verts, (H.edges.filter fun e ↦ v ∈ e).card) =
      p * q * ((p - 1) * q) := by
    rw [Finset.sum_congr rfl fun v hv ↦ H.degree_in_edges hv, Finset.sum_const,
      smul_eq_mul, H.card_verts]
  have h2 : (∑ v ∈ H.verts, (H.edges.filter fun e ↦ v ∈ e).card) = 2 * H.edges.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hedge : ∀ e ∈ H.edges, (∑ v ∈ H.verts, if v ∈ e then 1 else 0) = 2 := by
      intro e he
      obtain ⟨c₁, hc₁, c₂, hc₂, hne, u, hu, v, hv, rfl⟩ := mem_edges.mp he
      have huV : u ∈ H.verts := mem_verts_of_mem hc₁ hu
      have hvV : v ∈ H.verts := mem_verts_of_mem hc₂ hv
      have huv : u ≠ v := fun h ↦ hne (H.eq_of_mem_classes hc₁ hc₂ hu (h ▸ hv))
      exact sum_ite_mem_sym2 huV hvV huv (fun _ ↦ 1)
    rw [Finset.sum_congr rfl hedge, Finset.sum_const, smul_eq_mul, mul_comm]
  exact h2.symm.trans h1

private lemma mem_class_iff_not_mem_edges {H : EquipartiteSubgraph G p q} [DecidableEq V]
    {c : Finset V} (hc : c ∈ H.classes) {v : V} (hv : v ∈ c) (u : V) :
    u ∈ c ↔ u ∈ H.verts ∧ s(u, v) ∉ H.edges := by
  refine ⟨fun hu ↦ ⟨mem_verts_of_mem hc hu, fun hmem ↦ ?_⟩, fun ⟨hu_verts, hnot⟩ ↦ ?_⟩
  · obtain ⟨c₁, hc₁, c₂, hc₂, hne, hu₁, hv₂⟩ := mk_mem_edges.mp hmem
    have h1 : c = c₁ := H.eq_of_mem_classes hc hc₁ hu hu₁
    have h2 : c = c₂ := H.eq_of_mem_classes hc hc₂ hv hv₂
    exact hne (h1.symm.trans h2)
  · obtain ⟨c', hc', hu'⟩ := mem_verts.mp hu_verts
    by_cases hcc : c' = c
    · exact hcc ▸ hu'
    · exact False.elim (hnot (mk_mem_edges.mpr ⟨c', hc', c, hc, hcc, hu', hv⟩))

/-- Two equipartite subgraphs `H₁, H₂ : EquipartiteSubgraph G p q` are equal if and only if
their edge finsets `H₁.edges` and `H₂.edges` are equal. -/
theorem ext_edges {H₁ H₂ : EquipartiteSubgraph G p q} [DecidableEq V] :
    H₁ = H₂ ↔ H₁.edges = H₂.edges := by
  refine ⟨fun h ↦ by subst h; rfl, fun hedges ↦ ?_⟩
  have hverts : H₁.verts = H₂.verts := by
    ext v
    simp only [mem_verts_iff_exists_mem_edges, hedges]
  have hsub : ∀ {A B : EquipartiteSubgraph G p q}, A.edges = B.edges → A.verts = B.verts →
      A.classes ⊆ B.classes := by
    intro A B hAB hV c hc
    have hpos : 0 < c.card := by rw [A.card_mem c hc]; exact A.one_le
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hvB : v ∈ B.verts := hV ▸ mem_verts_of_mem hc hv
    obtain ⟨c', hc', hv'⟩ := mem_verts.mp hvB
    have hceq : c = c' := by
      ext u
      rw [mem_class_iff_not_mem_edges hc hv u, mem_class_iff_not_mem_edges hc' hv' u, hAB, hV]
    exact hceq ▸ hc'
  exact EquipartiteSubgraph.ext
    (Finset.Subset.antisymm (hsub hedges hverts) (hsub hedges.symm hverts.symm))

end EquipartiteSubgraph

end EquipartiteSubgraph

/-! ### 2. Subgraph Realization, Graph Joins, Complete Equipartite Isomorphism, and Cliques -/

section SubgraphAndJoin

variable {V : Type*} {G : SimpleGraph V} {p q : ℕ}

namespace EquipartiteSubgraph

/-- Realize `H : EquipartiteSubgraph G p q` as a `G.Subgraph` on `H.verts` whose edges are
precisely the cross-class edges of `H`. -/
def toSubgraph (H : EquipartiteSubgraph G p q) : G.Subgraph where
  verts := (H.verts : Set V)
  Adj u v := ∃ c₁ ∈ H.classes, ∃ c₂ ∈ H.classes, c₁ ≠ c₂ ∧ u ∈ c₁ ∧ v ∈ c₂
  adj_sub {u v} := fun ⟨c₁, hc₁, c₂, hc₂, hne, hu, hv⟩ ↦
    H.adj_of_ne c₁ hc₁ c₂ hc₂ hne u hu v hv
  edge_vert {_ _} := fun ⟨_, hc₁, _, _, _, hu, _⟩ ↦ mem_verts_of_mem hc₁ hu
  symm := ⟨fun {_ _} ⟨c₁, hc₁, c₂, hc₂, hne, hu, hv⟩ ↦
    ⟨c₂, hc₂, c₁, hc₁, hne.symm, hv, hu⟩⟩

/-- The vertex set of `H.toSubgraph` is `(H.verts : Set V)`. -/
@[simp]
theorem toSubgraph_verts (H : EquipartiteSubgraph G p q) :
    H.toSubgraph.verts = (H.verts : Set V) := by rfl

/-- Adjacency in `H.toSubgraph` holds if and only if the two vertices lie in distinct classes
of `H`. -/
theorem toSubgraph_adj (H : EquipartiteSubgraph G p q) (u v : V) :
    H.toSubgraph.Adj u v ↔ ∃ c₁ ∈ H.classes, ∃ c₂ ∈ H.classes, c₁ ≠ c₂ ∧ u ∈ c₁ ∧ v ∈ c₂ :=
  Iff.rfl

/-- Membership of `s(u, v)` in `H.edges` is equivalent to `H.toSubgraph.Adj u v`. -/
theorem mem_edges_iff_toSubgraph_adj (H : EquipartiteSubgraph G p q) [DecidableEq V] (u v : V) :
    s(u, v) ∈ H.edges ↔ H.toSubgraph.Adj u v :=
  mk_mem_edges

/-- Canonical graph isomorphism between the coerced subgraph `H.toSubgraph.coe` and the complete
equipartite graph `completeEquipartiteGraph p q`. -/
noncomputable def toSubgraphCoeIso (H : EquipartiteSubgraph G p q) :
    H.toSubgraph.coe ≃g completeEquipartiteGraph p q := by
  classical
  have eClasses : H.classes ≃ Fin p :=
    (Finset.equivFinOfCardEq H.card_classes)
  have eVert : ∀ c : H.classes, c.val ≃ Fin q := fun c ↦
    Finset.equivFinOfCardEq (H.card_mem c.val c.property)
  let invFun : Fin p × Fin q → H.toSubgraph.verts := fun ⟨i, j⟩ ↦
    let c := eClasses.symm i
    let u := (eVert c).symm j
    ⟨u.val, mem_verts_of_mem c.property u.property⟩
  have hbij : Function.Bijective invFun := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      have hval : ((eVert (eClasses.symm i₁)).symm j₁ : V) =
          ((eVert (eClasses.symm i₂)).symm j₂ : V) := congrArg Subtype.val heq
      have hc : eClasses.symm i₁ = eClasses.symm i₂ := Subtype.ext <|
        H.eq_of_mem_classes (eClasses.symm i₁).property (eClasses.symm i₂).property
          ((eVert (eClasses.symm i₁)).symm j₁).property
          (hval ▸ ((eVert (eClasses.symm i₂)).symm j₂).property)
      have hi : i₁ = i₂ := eClasses.symm.injective hc
      subst hi
      have hu : (eVert (eClasses.symm i₁)).symm j₁ = (eVert (eClasses.symm i₁)).symm j₂ :=
        Subtype.ext hval
      exact Prod.ext rfl ((eVert (eClasses.symm i₁)).symm.injective hu)
    · rintro ⟨v, hv⟩
      obtain ⟨c, hc, hvc⟩ := mem_verts.mp hv
      refine ⟨(eClasses ⟨c, hc⟩, eVert ⟨c, hc⟩ ⟨v, hvc⟩), Subtype.ext ?_⟩
      dsimp only [invFun]
      rw [eClasses.symm_apply_apply]
      simp
  let eqv : H.toSubgraph.verts ≃ Fin p × Fin q := (Equiv.ofBijective invFun hbij).symm
  refine ⟨eqv, fun {x y} ↦ ?_⟩
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := hbij.surjective x
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := hbij.surjective y
  have h1 : eqv (invFun (i₁, j₁)) = (i₁, j₁) :=
    (Equiv.ofBijective invFun hbij).symm_apply_apply (i₁, j₁)
  have h2 : eqv (invFun (i₂, j₂)) = (i₂, j₂) :=
    (Equiv.ofBijective invFun hbij).symm_apply_apply (i₂, j₂)
  rw [h1, h2, completeEquipartiteGraph_adj]
  change i₁ ≠ i₂ ↔ H.toSubgraph.Adj (invFun (i₁, j₁)).val (invFun (i₂, j₂)).val
  rw [toSubgraph_adj]
  let c₁ := eClasses.symm i₁
  let c₂ := eClasses.symm i₂
  let u₁ := (eVert c₁).symm j₁
  let u₂ := (eVert c₂).symm j₂
  constructor
  · intro hi
    have hne : c₁.val ≠ c₂.val := fun h ↦ hi (eClasses.symm.injective (Subtype.ext h))
    exact ⟨c₁.val, c₁.property, c₂.val, c₂.property, hne, u₁.property, u₂.property⟩
  · rintro ⟨d₁, hd₁, d₂, hd₂, hne, hu₁, hu₂⟩ hi
    have h1 : c₁.val = d₁ := H.eq_of_mem_classes c₁.property hd₁ u₁.property hu₁
    have h2 : c₂.val = d₂ := H.eq_of_mem_classes c₂.property hd₂ u₂.property hu₂
    have hc12 : c₁ = c₂ := congrArg eClasses.symm hi
    exact hne (h1.symm.trans ((congrArg Subtype.val hc12).trans h2))

/-- For `1 ≤ t`, `EquipartiteSubgraph G (t + 1) 1` is canonically equivalent to `(t + 1)`-cliques
of `G`. -/
def cliqueEquiv {t : ℕ} (ht : 1 ≤ t) :
    EquipartiteSubgraph G (t + 1) 1 ≃ {S : Finset V // G.IsNClique (t + 1) S} where
  toFun H := ⟨H.verts, by
    refine ⟨fun u hu v hv huv ↦ ?_, H.card_verts.trans (Nat.mul_one (t + 1))⟩
    obtain ⟨c₁, hc₁, hu₁⟩ := mem_verts.mp hu
    obtain ⟨c₂, hc₂, hv₂⟩ := mem_verts.mp hv
    have hne : c₁ ≠ c₂ := by
      rintro rfl
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (H.card_mem c₁ hc₁)
      rw [hw, Finset.mem_singleton] at hu₁ hv₂
      exact huv (hu₁.trans hv₂.symm)
    exact H.adj_of_ne c₁ hc₁ c₂ hc₂ hne u hu₁ v hv₂⟩
  invFun S :=
    { classes := S.val.map ⟨singleton, Finset.singleton_injective⟩
      two_le := Nat.succ_le_succ ht
      one_le := le_rfl
      card_classes := (Finset.card_map _).trans S.property.card_eq
      card_mem := by
        intro c hc
        rw [Finset.mem_map] at hc
        obtain ⟨v, _, rfl⟩ := hc
        exact Finset.card_singleton v
      pairwiseDisjoint := by
        intro c₁ hc₁ c₂ hc₂ hne
        rw [Finset.mem_coe, Finset.mem_map] at hc₁ hc₂
        obtain ⟨u, _, rfl⟩ := hc₁
        obtain ⟨v, _, rfl⟩ := hc₂
        exact Finset.disjoint_singleton.mpr fun huv ↦ hne (congrArg singleton huv)
      adj_of_ne := by
        intro c₁ hc₁ c₂ hc₂ hne u hu v hv
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hc₁ hc₂
        obtain ⟨u', hu', rfl⟩ := hc₁
        obtain ⟨v', hv', rfl⟩ := hc₂
        rw [Finset.mem_singleton] at hu hv
        subst hu; subst hv
        exact S.property.isClique hu' hv' fun huv ↦ hne (congrArg singleton huv) }
  left_inv H := by
    ext c
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_verts]
    constructor
    · rintro ⟨v, ⟨d, hd, hvd⟩, rfl⟩
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (H.card_mem d hd)
      rw [Finset.mem_singleton] at hvd
      rwa [hvd]
    · intro hc
      obtain ⟨v, hcv⟩ := Finset.card_eq_one.mp (H.card_mem c hc)
      subst hcv
      exact ⟨v, ⟨{v}, hc, Finset.mem_singleton_self v⟩, rfl⟩
  right_inv S := by
    ext v
    simp only [mem_verts, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hvu⟩
      rw [Finset.mem_singleton] at hvu
      rwa [hvu]
    · intro hv
      exact ⟨{v}, ⟨v, hv, rfl⟩, Finset.mem_singleton_self v⟩

/-- The underlying vertex finset of `H.cliqueEquiv ht` is `H.verts`. -/
@[simp]
theorem cliqueEquiv_apply_coe {t : ℕ} (ht : 1 ≤ t) (H : EquipartiteSubgraph G (t + 1) 1) :
    ((H.cliqueEquiv ht).val : Finset V) = H.verts := by rfl

/-- The vertex finset of `(cliqueEquiv ht).symm S` is `S.1`. -/
@[simp]
theorem cliqueEquiv_symm_verts {t : ℕ} (ht : 1 ≤ t)
    (S : {S : Finset V // G.IsNClique (t + 1) S}) :
    ((cliqueEquiv ht (G := G)).symm S).verts = S.val :=
  Subtype.ext_iff.mp ((cliqueEquiv ht (G := G)).right_inv S)

/-- An edge `s(u, v)` belongs to `H.edges` for `H : EquipartiteSubgraph G (t + 1) 1` if and only
if `u` and `v` are distinct vertices in `(H.cliqueEquiv ht).1`. -/
theorem mem_edges_cliqueEquiv_iff {t : ℕ} (ht : 1 ≤ t) [DecidableEq V]
    (H : EquipartiteSubgraph G (t + 1) 1) (u v : V) :
    s(u, v) ∈ H.edges ↔ u ∈ (H.cliqueEquiv ht).val ∧ v ∈ (H.cliqueEquiv ht).val ∧ u ≠ v := by
  rw [cliqueEquiv_apply_coe, mk_mem_edges]
  constructor
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, hu, hv⟩
    exact ⟨mem_verts_of_mem hc₁ hu, mem_verts_of_mem hc₂ hv,
      fun huv ↦ hne (H.eq_of_mem_classes hc₁ hc₂ hu (huv ▸ hv))⟩
  · rintro ⟨hu, hv, huv⟩
    obtain ⟨c₁, hc₁, hu₁⟩ := mem_verts.mp hu
    obtain ⟨c₂, hc₂, hv₂⟩ := mem_verts.mp hv
    refine ⟨c₁, hc₁, c₂, hc₂, fun hcc ↦ ?_, hu₁, hv₂⟩
    subst hcc
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (H.card_mem c₁ hc₁)
    rw [hw, Finset.mem_singleton] at hu₁ hv₂
    exact huv (hu₁.trans hv₂.symm)

/-- Total edge weight of an equipartite subgraph `H` under `w : Sym2 V → ℝ`. -/
def weight (H : EquipartiteSubgraph G p q) [DecidableEq V] (w : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ H.edges, w e

/-- Definitional unfolding of `EquipartiteSubgraph.weight`. -/
theorem weight_def (H : EquipartiteSubgraph G p q) [DecidableEq V] (w : Sym2 V → ℝ) :
    H.weight w = ∑ e ∈ H.edges, w e := by rfl

end EquipartiteSubgraph

/-- Canonical graph isomorphism between the join of two edgeless graphs on `Fin q` and
`completeEquipartiteGraph 2 q`. -/
def joinEmptyGraphIsoCompleteEquipartite (q : ℕ) :
    (emptyGraph (Fin q)).join (emptyGraph (Fin q)) ≃g completeEquipartiteGraph 2 q where
  toFun
    | .inl j => (0, j)
    | .inr j => (1, j)
  invFun
    | (⟨0, _⟩, j) => .inl j
    | (⟨1, _⟩, j) => .inr j
  left_inv
    | .inl _ => rfl
    | .inr _ => rfl
  right_inv
    | (⟨0, _⟩, _) => rfl
    | (⟨1, _⟩, _) => rfl
  map_rel_iff' {x y} := by
    rcases x with j | j <;> rcases y with k | k <;> simp

/-- Canonical graph isomorphism `(completeEquipartiteGraph p q).join (emptyGraph (Fin q)) ≃g
completeEquipartiteGraph (p + 1) q`. -/
def joinCompleteEquipartiteEmptyGraphIso (p q : ℕ) :
    (completeEquipartiteGraph p q).join (emptyGraph (Fin q)) ≃g
      completeEquipartiteGraph (p + 1) q where
  toFun
    | .inl (i, j) => (i.castSucc, j)
    | .inr j => (Fin.last p, j)
  invFun x :=
    if h : x.1.val < p then .inl (⟨x.1.val, h⟩, x.2) else .inr x.2
  left_inv
    | .inl (i, j) => by simp [i.isLt]
    | .inr j => by simp
  right_inv
    | (i, j) => by
      by_cases h : i.val < p
      · simp [h]
      · have hlast : i = Fin.last p := Fin.ext (by change i.val = p; omega)
        subst hlast
        simp
  map_rel_iff' {x y} := by
    rcases x with ⟨i₁, j₁⟩ | j₁ <;> rcases y with ⟨i₂, j₂⟩ | j₂
    · simp [Fin.castSucc_inj]
    · simp only [Equiv.coe_fn_mk, comap_adj, top_adj, ne_eq, join_adj_inl_inr, iff_true]
      exact (Fin.castSucc_lt_last i₁).ne
    · simp only [Equiv.coe_fn_mk, comap_adj, top_adj, ne_eq, join_adj_inr_inl, iff_true]
      exact (Fin.castSucc_lt_last i₂).ne.symm
    · simp

end SubgraphAndJoin

/-! ### 3. Vertex-Induced Edge Weights and Potentials -/

section Potential

variable {V : Type*}

/-- A vertex potential `r : V → ℝ` induces the edge weight `w : Sym2 V → ℝ` on a vertex subset
`S : Finset V` in `G` if `w s(u, v) = r u + r v` for every adjacent pair `u, v ∈ S`. -/
def IsPotentialOn (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) (r : V → ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → w s(u, v) = r u + r v

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsPotentialOn`. -/
theorem isPotentialOn_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) (r : V → ℝ) :
    IsPotentialOn G w S r = (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → w s(u, v) = r u + r v) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsPotentialOn`. -/
@[grind =]
theorem isPotentialOn_iff (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) (r : V → ℝ) :
    IsPotentialOn G w S r ↔ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → w s(u, v) = r u + r v := Iff.rfl

/-- Restricting `IsPotentialOn` to a subset of vertices preserves the potential property. -/
theorem IsPotentialOn.subset {G : SimpleGraph V} {w : Sym2 V → ℝ} {S₁ S₂ : Finset V}
    {r : V → ℝ} (hr : IsPotentialOn G w S₂ r) (hsub : S₁ ⊆ S₂) : IsPotentialOn G w S₁ r :=
  fun u hu v hv hadj ↦ hr u (hsub hu) v (hsub hv) hadj

/-- An edge weight `w : Sym2 V → ℝ` is vertex-induced on `S : Finset V` in `G` if some potential
`r : V → ℝ` satisfies `IsPotentialOn G w S r`. -/
def IsVertexInducedOn (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) : Prop :=
  ∃ r : V → ℝ, IsPotentialOn G w S r

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsVertexInducedOn`. -/
theorem isVertexInducedOn_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) :
    IsVertexInducedOn G w S = (∃ r : V → ℝ, IsPotentialOn G w S r) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsVertexInducedOn`. -/
@[grind =]
theorem isVertexInducedOn_iff (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) :
    IsVertexInducedOn G w S ↔ ∃ r : V → ℝ, IsPotentialOn G w S r := Iff.rfl

/-- Restricting `IsVertexInducedOn` to a subset of vertices preserves vertex-inducibility. -/
theorem IsVertexInducedOn.subset {G : SimpleGraph V} {w : Sym2 V → ℝ} {S₁ S₂ : Finset V}
    (hw : IsVertexInducedOn G w S₂) (hsub : S₁ ⊆ S₂) : IsVertexInducedOn G w S₁ :=
  let ⟨r, hr⟩ := hw; ⟨r, hr.subset hsub⟩

/-- Any two potentials `r₁, r₂` inducing `w` on a triangle `{a, b, c} ⊆ S` agree at `a`. -/
theorem IsPotentialOn.eq_of_triangle {G : SimpleGraph V} {w : Sym2 V → ℝ} {S : Finset V}
    {r₁ r₂ : V → ℝ} (hr₁ : IsPotentialOn G w S r₁) (hr₂ : IsPotentialOn G w S r₂)
    {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    r₁ a = r₂ a := by
  have h12 : r₁ a + r₁ b = r₂ a + r₂ b := (hr₁ a ha b hb hab).symm.trans (hr₂ a ha b hb hab)
  have h23 : r₁ b + r₁ c = r₂ b + r₂ c := (hr₁ b hb c hc hbc).symm.trans (hr₂ b hb c hc hbc)
  have h13 : r₁ a + r₁ c = r₂ a + r₂ c := (hr₁ a ha c hc hac).symm.trans (hr₂ a ha c hc hac)
  linarith

/-- For `3 ≤ p`, any two potentials inducing `w` on `H.verts` agree everywhere on `H.verts`. -/
theorem IsPotentialOn.eq_of_equipartiteSubgraph {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {p q : ℕ} (hp : 3 ≤ p) (H : EquipartiteSubgraph G p q) {r₁ r₂ : V → ℝ}
    (hr₁ : IsPotentialOn G w H.verts r₁) (hr₂ : IsPotentialOn G w H.verts r₂)
    {v : V} (hv : v ∈ H.verts) : r₁ v = r₂ v := by
  classical
  obtain ⟨c₁, hc₁, hv₁⟩ := EquipartiteSubgraph.mem_verts.mp hv
  have hcard : 1 < (H.classes.erase c₁).card := by
    rw [Finset.card_erase_of_mem hc₁, H.card_classes]
    omega
  obtain ⟨c₂, hc₂', c₃, hc₃', h23⟩ := Finset.one_lt_card.mp hcard
  have hc₂ : c₂ ∈ H.classes := Finset.mem_of_mem_erase hc₂'
  have hc₃ : c₃ ∈ H.classes := Finset.mem_of_mem_erase hc₃'
  have h12 : c₁ ≠ c₂ := (Finset.ne_of_mem_erase hc₂').symm
  have h13 : c₁ ≠ c₃ := (Finset.ne_of_mem_erase hc₃').symm
  have hpos₂ : 0 < c₂.card := by rw [H.card_mem c₂ hc₂]; exact H.one_le
  have hpos₃ : 0 < c₃.card := by rw [H.card_mem c₃ hc₃]; exact H.one_le
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hpos₂
  obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp hpos₃
  exact hr₁.eq_of_triangle hr₂ hv
    (EquipartiteSubgraph.mem_verts_of_mem hc₂ hu₂)
    (EquipartiteSubgraph.mem_verts_of_mem hc₃ hu₃)
    (H.adj_of_ne c₁ hc₁ c₂ hc₂ h12 v hv₁ u₂ hu₂)
    (H.adj_of_ne c₂ hc₂ c₃ hc₃ h23 u₂ hu₂ u₃ hu₃)
    (H.adj_of_ne c₁ hc₁ c₃ hc₃ h13 v hv₁ u₃ hu₃)

/-- Shift a potential `r : V → ℝ` by `+δ` on `A` and `-δ` on `B`. -/
def bipartiteShift [DecidableEq V] (A B : Finset V) (r : V → ℝ) (δ : ℝ) (v : V) : ℝ :=
  if v ∈ A then r v + δ else if v ∈ B then r v - δ else r v

/-- Value of `bipartiteShift` on `A`. -/
@[simp]
theorem bipartiteShift_of_mem_left [DecidableEq V] {A B : Finset V} (r : V → ℝ) (δ : ℝ)
    {v : V} (hv : v ∈ A) : bipartiteShift A B r δ v = r v + δ := by
  simp [bipartiteShift, hv]

/-- Value of `bipartiteShift` on `B \ A`. -/
@[simp]
theorem bipartiteShift_of_mem_right [DecidableEq V] {A B : Finset V} (r : V → ℝ) (δ : ℝ)
    {v : V} (hvA : v ∉ A) (hvB : v ∈ B) : bipartiteShift A B r δ v = r v - δ := by
  simp [bipartiteShift, hvA, hvB]

/-- Shifting a potential `r` by `+δ` on `A` and `-δ` on `B` preserves `IsPotentialOn G w H.verts`
when `A` and `B` are the two independent color classes of `H : EquipartiteSubgraph G 2 t`. -/
theorem IsPotentialOn.bipartiteShift [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {t : ℕ} {H : EquipartiteSubgraph G 2 t} {A B : Finset V} (hAB : A ≠ B)
    (hclasses : H.classes = {A, B}) (hA : G.IsIndepSet (A : Set V))
    (hB : G.IsIndepSet (B : Set V)) {r : V → ℝ} (hr : IsPotentialOn G w H.verts r) (δ : ℝ) :
    IsPotentialOn G w H.verts (PaperLib.SimpleGraph.bipartiteShift A B r δ) := by
  intro u hu v hv hadj
  have hmem : ∀ x ∈ H.verts, x ∈ A ∨ x ∈ B := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := EquipartiteSubgraph.mem_verts.mp hx
    rw [hclasses, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact Or.inl hxc
    · exact Or.inr hxc
  have hdisj : Disjoint A B := by
    have hA_mem : A ∈ H.classes := by rw [hclasses]; exact Finset.mem_insert_self A {B}
    have hB_mem : B ∈ H.classes := by
      rw [hclasses]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
    exact H.pairwiseDisjoint hA_mem hB_mem hAB
  rw [hr u hu v hv hadj]
  rcases hmem u hu with huA | huB <;> rcases hmem v hv with hvA | hvB
  · exact False.elim (hA huA hvA (G.ne_of_adj hadj) hadj)
  · have hv_notA : v ∉ A := Finset.disjoint_right.mp hdisj hvB
    rw [bipartiteShift_of_mem_left r δ huA, bipartiteShift_of_mem_right r δ hv_notA hvB]
    ring
  · have hu_notA : u ∉ A := Finset.disjoint_right.mp hdisj huB
    rw [bipartiteShift_of_mem_right r δ hu_notA huB, bipartiteShift_of_mem_left r δ hvA]
    ring
  · exact False.elim (hB huB hvB (G.ne_of_adj hadj) hadj)

/-- Characterization of all potentials on `H.verts` for a bipartite equipartite subgraph
`H : EquipartiteSubgraph G 2 t` (`1 ≤ t` via `H.one_le`) with independent color classes `A, B`:
`r₂` induces `w` on `H.verts` if and only if `r₂` agrees on `H.verts` with `bipartiteShift A B r₁ δ`
for some `δ : ℝ`. -/
theorem isPotentialOn_bipartite_shift_iff [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {t : ℕ} {H : EquipartiteSubgraph G 2 t} {A B : Finset V} (hAB : A ≠ B)
    (hclasses : H.classes = {A, B}) (hA : G.IsIndepSet (A : Set V))
    (hB : G.IsIndepSet (B : Set V)) {r₁ : V → ℝ} (hr₁ : IsPotentialOn G w H.verts r₁)
    (r₂ : V → ℝ) :
    IsPotentialOn G w H.verts r₂ ↔
      ∃ δ : ℝ, ∀ v ∈ H.verts, r₂ v = bipartiteShift A B r₁ δ v := by
  have hA_mem : A ∈ H.classes := by rw [hclasses]; exact Finset.mem_insert_self A {B}
  have hB_mem : B ∈ H.classes := by
    rw [hclasses]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
  constructor
  · intro hr₂
    have hposA : 0 < A.card := by rw [H.card_mem A hA_mem]; exact H.one_le
    have hposB : 0 < B.card := by rw [H.card_mem B hB_mem]; exact H.one_le
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hposA
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hposB
    have ha₀V : a₀ ∈ H.verts := EquipartiteSubgraph.mem_verts_of_mem hA_mem ha₀
    have hb₀V : b₀ ∈ H.verts := EquipartiteSubgraph.mem_verts_of_mem hB_mem hb₀
    refine ⟨r₁ b₀ - r₂ b₀, fun v hv ↦ ?_⟩
    obtain ⟨c, hc, hvc⟩ := EquipartiteSubgraph.mem_verts.mp hv
    rw [hclasses, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hAc | hBc
    · rw [hAc] at hvc
      rw [bipartiteShift_of_mem_left r₁ _ hvc]
      have hadj : G.Adj v b₀ := H.adj_of_ne A hA_mem B hB_mem hAB v hvc b₀ hb₀
      have h1 : w s(v, b₀) = r₁ v + r₁ b₀ := hr₁ v hv b₀ hb₀V hadj
      have h2 : w s(v, b₀) = r₂ v + r₂ b₀ := hr₂ v hv b₀ hb₀V hadj
      linarith
    · rw [hBc] at hvc
      have hv_notA : v ∉ A :=
        Finset.disjoint_right.mp (H.pairwiseDisjoint hA_mem hB_mem hAB) hvc
      rw [bipartiteShift_of_mem_right r₁ _ hv_notA hvc]
      have hadj1 : G.Adj a₀ v := H.adj_of_ne A hA_mem B hB_mem hAB a₀ ha₀ v hvc
      have hadj2 : G.Adj a₀ b₀ := H.adj_of_ne A hA_mem B hB_mem hAB a₀ ha₀ b₀ hb₀
      have h1 : w s(a₀, v) = r₁ a₀ + r₁ v := hr₁ a₀ ha₀V v hv hadj1
      have h2 : w s(a₀, v) = r₂ a₀ + r₂ v := hr₂ a₀ ha₀V v hv hadj1
      have h3 : w s(a₀, b₀) = r₁ a₀ + r₁ b₀ := hr₁ a₀ ha₀V b₀ hb₀V hadj2
      have h4 : w s(a₀, b₀) = r₂ a₀ + r₂ b₀ := hr₂ a₀ ha₀V b₀ hb₀V hadj2
      linarith
  · rintro ⟨δ, hδ⟩ u hu v hv hadj
    rw [hδ u hu, hδ v hv]
    exact (hr₁.bipartiteShift hAB hclasses hA hB δ) u hu v hv hadj

/-- If `r : V → ℝ` induces `w` on `H.verts`, then the total edge weight `H.weight w` equals
`((p - 1) * q : ℕ) * ∑ v ∈ H.verts, r v`. -/
theorem EquipartiteSubgraph.weight_eq_sum_potential {G : SimpleGraph V} {p q : ℕ}
    (H : EquipartiteSubgraph G p q) [DecidableEq V] {w : Sym2 V → ℝ} {r : V → ℝ}
    (hr : IsPotentialOn G w H.verts r) :
    H.weight w = ((p - 1) * q : ℕ) * ∑ v ∈ H.verts, r v := by
  rw [EquipartiteSubgraph.weight_def]
  have hedge : ∀ e ∈ H.edges, w e = ∑ v ∈ H.verts, if v ∈ e then r v else 0 := by
    intro e he
    obtain ⟨c₁, hc₁, c₂, hc₂, hne, u, hu, v, hv, rfl⟩ := EquipartiteSubgraph.mem_edges.mp he
    have huV : u ∈ H.verts := EquipartiteSubgraph.mem_verts_of_mem hc₁ hu
    have hvV : v ∈ H.verts := EquipartiteSubgraph.mem_verts_of_mem hc₂ hv
    have huv : u ≠ v := fun h ↦ hne (H.eq_of_mem_classes hc₁ hc₂ hu (h ▸ hv))
    have hadj : G.Adj u v := H.adj_of_ne c₁ hc₁ c₂ hc₂ hne u hu v hv
    rw [hr u huV v hvV hadj]
    exact (EquipartiteSubgraph.sum_ite_mem_sym2 huV hvV huv r).symm
  rw [Finset.sum_congr rfl hedge, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, H.degree_in_edges hv, nsmul_eq_mul]

end Potential

/-! ### 4. $t$-Matchings, Co-$t$-Matchings, Partite-Free & Restricted Variants, and Weights -/

section Matchings

variable {V : Type*}

/-- The number of edges in `M : Finset (Sym2 V)` incident to vertex `v : V`. -/
def edgeDegree [DecidableEq V] (M : Finset (Sym2 V)) (v : V) : ℕ :=
  (M.filter fun e ↦ v ∈ e).card

/-- Definitional unfolding of `PaperLib.SimpleGraph.edgeDegree`. -/
theorem edgeDegree_def [DecidableEq V] (M : Finset (Sym2 V)) (v : V) :
    edgeDegree M v = (M.filter fun e ↦ v ∈ e).card := by rfl

/-- The edge degree in the empty edge set is `0`. -/
@[simp]
theorem edgeDegree_empty [DecidableEq V] (v : V) : edgeDegree (∅ : Finset (Sym2 V)) v = 0 := by
  simp [edgeDegree]

/-- The edge degree in `G.edgeFinset` equals `G.degree v`. -/
@[simp]
theorem edgeDegree_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    {v : V} [Fintype (G.neighborSet v)] :
    edgeDegree G.edgeFinset v = G.degree v := by
  rw [edgeDegree, ← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]

/-- For `M₁ ⊆ M₂`, the edge degree in `M₂ \ M₁` equals `edgeDegree M₂ v - edgeDegree M₁ v`. -/
theorem edgeDegree_sdiff_of_subset [DecidableEq V] {M₁ M₂ : Finset (Sym2 V)} (hsub : M₁ ⊆ M₂)
    (v : V) : edgeDegree (M₂ \ M₁) v = edgeDegree M₂ v - edgeDegree M₁ v := by
  have hfilter : ((M₂ \ M₁).filter fun e ↦ v ∈ e) =
      (M₂.filter fun e ↦ v ∈ e) \ (M₁.filter fun e ↦ v ∈ e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [edgeDegree, edgeDegree, edgeDegree, hfilter,
    Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hsub)]

/-- A finset of edges `M : Finset (Sym2 V)` is a **$t$-matching** in `G` if every edge of `M`
belongs to `G.edgeSet` and every vertex `v : V` is incident to at most `t` edges of `M`. -/
def IsTMatching (G : SimpleGraph V) [DecidableEq V] (t : ℕ) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ v : V, edgeDegree M v ≤ t

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTMatching`. -/
theorem isTMatching_def (G : SimpleGraph V) [DecidableEq V] (t : ℕ) (M : Finset (Sym2 V)) :
    IsTMatching G t M = ((∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ v : V, edgeDegree M v ≤ t) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsTMatching`. -/
@[grind =]
theorem isTMatching_iff (G : SimpleGraph V) [DecidableEq V] (t : ℕ) (M : Finset (Sym2 V)) :
    IsTMatching G t M ↔ (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ v : V, edgeDegree M v ≤ t := Iff.rfl

/-- On a graph with finite `edgeSet`, `IsTMatching G t M` holds if and only if `M ⊆ G.edgeFinset`
and every vertex has `edgeDegree M v ≤ t`. -/
theorem isTMatching_iff_subset_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (t : ℕ) (M : Finset (Sym2 V)) :
    IsTMatching G t M ↔ M ⊆ G.edgeFinset ∧ ∀ v : V, edgeDegree M v ≤ t := by
  simp only [IsTMatching, Finset.subset_iff, mem_edgeFinset]

/-- Any subset of a $t$-matching in `G` is again a $t$-matching in `G`. -/
theorem IsTMatching.subset {G : SimpleGraph V} [DecidableEq V] {t : ℕ} {M₁ M₂ : Finset (Sym2 V)}
    (hM₂ : IsTMatching G t M₂) (hsub : M₁ ⊆ M₂) : IsTMatching G t M₁ :=
  ⟨fun e he ↦ hM₂.1 e (hsub he), fun v ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hM₂.2 v)⟩

/-- A finset of edges `M : Finset (Sym2 V)` is a **co-$t$-matching** in `G` if `M ⊆ G.edgeFinset`
and its complement `G.edgeFinset \ M` is a $t$-matching in `G`. -/
def IsCoTMatching (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ IsTMatching G t (G.edgeFinset \ M)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsCoTMatching`. -/
theorem isCoTMatching_def (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsCoTMatching G t M = (M ⊆ G.edgeFinset ∧ IsTMatching G t (G.edgeFinset \ M)) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsCoTMatching`. -/
@[simp, grind =]
theorem isCoTMatching_iff (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsCoTMatching G t M ↔ M ⊆ G.edgeFinset ∧ IsTMatching G t (G.edgeFinset \ M) := Iff.rfl

/-- For `M ⊆ G.edgeFinset`, `M` is a co-$t$-matching if and only if `G.edgeFinset \ M` is a
$t$-matching. -/
theorem isCoTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsCoTMatching G t M ↔ IsTMatching G t (G.edgeFinset \ M) :=
  and_iff_right hM

/-- For `M ⊆ G.edgeFinset`, `M` is a $t$-matching if and only if `G.edgeFinset \ M` is a
co-$t$-matching. -/
theorem isTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsTMatching G t M ↔ IsCoTMatching G t (G.edgeFinset \ M) := by
  rw [isCoTMatching_iff, Finset.sdiff_sdiff_eq_self hM]
  exact (and_iff_right Finset.sdiff_subset).symm

/-- A finset of edges `M` is a co-$t$-matching in a finite graph `G` if and only if
`M ⊆ G.edgeFinset` and every vertex satisfies `G.degree v ≤ edgeDegree M v + t`. -/
theorem isCoTMatching_iff_degree_le [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (t : ℕ) (M : Finset (Sym2 V)) :
    IsCoTMatching G t M ↔ M ⊆ G.edgeFinset ∧ ∀ v : V, G.degree v ≤ edgeDegree M v + t := by
  rw [isCoTMatching_iff, isTMatching_iff_subset_edgeFinset]
  refine and_congr_right fun hM ↦ ?_
  rw [and_iff_right Finset.sdiff_subset]
  refine forall_congr' fun v ↦ ?_
  rw [edgeDegree_sdiff_of_subset hM v, edgeDegree_edgeFinset]
  omega

/-- When every vertex of `G` has degree at most `t + 1`, `M` is a co-$t$-matching in `G` if and
only if `M ⊆ G.edgeFinset` and every vertex of degree `t + 1` is incident to at least one edge in
`M`. -/
theorem isCoTMatching_iff_of_degree_le [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (hdeg : ∀ v : V, G.degree v ≤ t + 1) (M : Finset (Sym2 V)) :
    IsCoTMatching G t M ↔ M ⊆ G.edgeFinset ∧ ∀ v : V, G.degree v = t + 1 → 1 ≤ edgeDegree M v := by
  rw [isCoTMatching_iff_degree_le]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have hv := hdeg v
  omega

/-- A finset of edges `M : Finset (Sym2 V)` is a **$K_{p \times q}$-free $t$-matching**
(`IsPartiteFreeTMatching`) in `G` if `M` is a $t$-matching and contains no `H.edges` for any
`H : EquipartiteSubgraph G p q`. -/
def IsPartiteFreeTMatching (G : SimpleGraph V) [DecidableEq V] (p q t : ℕ)
    (M : Finset (Sym2 V)) : Prop :=
  IsTMatching G t M ∧ ∀ H : EquipartiteSubgraph G p q, ¬ H.edges ⊆ M

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsPartiteFreeTMatching`. -/
theorem isPartiteFreeTMatching_def (G : SimpleGraph V) [DecidableEq V] (p q t : ℕ)
    (M : Finset (Sym2 V)) :
    IsPartiteFreeTMatching G p q t M =
      (IsTMatching G t M ∧ ∀ H : EquipartiteSubgraph G p q, ¬ H.edges ⊆ M) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsPartiteFreeTMatching`. -/
@[grind =]
theorem isPartiteFreeTMatching_iff (G : SimpleGraph V) [DecidableEq V] (p q t : ℕ)
    (M : Finset (Sym2 V)) :
    IsPartiteFreeTMatching G p q t M ↔
      IsTMatching G t M ∧ ∀ H : EquipartiteSubgraph G p q, ¬ H.edges ⊆ M := Iff.rfl

/-- A finset of edges `M : Finset (Sym2 V)` is a **$K_{p \times q}$-covering co-$t$-matching**
(`IsPartiteCoveringCoTMatching`) in `G` if `M` is a co-$t$-matching and intersects `H.edges` for
every `H : EquipartiteSubgraph G p q`. -/
def IsPartiteCoveringCoTMatching (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (p q t : ℕ) (M : Finset (Sym2 V)) : Prop :=
  IsCoTMatching G t M ∧ ∀ H : EquipartiteSubgraph G p q, ∃ e ∈ H.edges, e ∈ M

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsPartiteCoveringCoTMatching`. -/
theorem isPartiteCoveringCoTMatching_def (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (p q t : ℕ) (M : Finset (Sym2 V)) :
    IsPartiteCoveringCoTMatching G p q t M =
      (IsCoTMatching G t M ∧ ∀ H : EquipartiteSubgraph G p q, ∃ e ∈ H.edges, e ∈ M) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsPartiteCoveringCoTMatching`. -/
@[grind =]
theorem isPartiteCoveringCoTMatching_iff (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (p q t : ℕ) (M : Finset (Sym2 V)) :
    IsPartiteCoveringCoTMatching G p q t M ↔
      IsCoTMatching G t M ∧ ∀ H : EquipartiteSubgraph G p q, ∃ e ∈ H.edges, e ∈ M := Iff.rfl

/-- Complement duality: for `M ⊆ G.edgeFinset`, `M` is a $K_{p \times q}$-free $t$-matching if and
only if `G.edgeFinset \ M` is a $K_{p \times q}$-covering co-$t$-matching. -/
theorem isPartiteFreeTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V]
    (p q t : ℕ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsPartiteFreeTMatching G p q t M ↔
      IsPartiteCoveringCoTMatching G p q t (G.edgeFinset \ M) := by
  rw [isPartiteFreeTMatching_iff, isPartiteCoveringCoTMatching_iff, isTMatching_iff_compl t hM]
  refine and_congr_right fun _ ↦ forall_congr' fun H ↦ ?_
  rw [Finset.not_subset]
  refine exists_congr fun e ↦ ?_
  constructor
  · rintro ⟨heH, heM⟩
    exact ⟨heH, Finset.mem_sdiff.mpr ⟨H.edges_subset_edgeFinset heH, heM⟩⟩
  · rintro ⟨heH, heDiff⟩
    exact ⟨heH, (Finset.mem_sdiff.mp heDiff).2⟩

/-- Dual complement equivalence: for `M ⊆ G.edgeFinset`, `M` is a $K_{p \times q}$-covering
co-$t$-matching if and only if `G.edgeFinset \ M` is a $K_{p \times q}$-free $t$-matching. -/
theorem isPartiteCoveringCoTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableEq V] (p q t : ℕ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsPartiteCoveringCoTMatching G p q t M ↔
      IsPartiteFreeTMatching G p q t (G.edgeFinset \ M) := by
  have h := isPartiteFreeTMatching_iff_compl (G := G) p q t (Finset.sdiff_subset (t := M))
  rw [Finset.sdiff_sdiff_eq_self hM] at h
  exact h.symm

/-- A finset of edges `M : Finset (Sym2 V)` is a **$K_{t+1}$-free $t$-matching**
(`IsCliqueFreeTMatching`) in `G` if `M` is a $t$-matching and contains all edges of no
`(t + 1)`-clique of `G`. -/
def IsCliqueFreeTMatching (G : SimpleGraph V) [DecidableEq V] (t : ℕ) (M : Finset (Sym2 V)) :
    Prop :=
  IsTMatching G t M ∧ ∀ S : Finset V, G.IsNClique (t + 1) S →
    ¬ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ M)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsCliqueFreeTMatching`. -/
theorem isCliqueFreeTMatching_def (G : SimpleGraph V) [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsCliqueFreeTMatching G t M =
      (IsTMatching G t M ∧ ∀ S : Finset V, G.IsNClique (t + 1) S →
        ¬ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ M)) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsCliqueFreeTMatching`. -/
@[grind =]
theorem isCliqueFreeTMatching_iff (G : SimpleGraph V) [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsCliqueFreeTMatching G t M ↔
      IsTMatching G t M ∧ ∀ S : Finset V, G.IsNClique (t + 1) S →
        ¬ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ M) := Iff.rfl

/-- A finset of edges `M : Finset (Sym2 V)` is a **$K_{t+1}$-covering co-$t$-matching**
(`IsCliqueCoveringCoTMatching`) in `G` if `M` is a co-$t$-matching and every `(t + 1)`-clique
of `G` contains at least one edge of `M`. -/
def IsCliqueCoveringCoTMatching (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) : Prop :=
  IsCoTMatching G t M ∧ ∀ S : Finset V, G.IsNClique (t + 1) S →
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ s(u, v) ∈ M

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsCliqueCoveringCoTMatching`. -/
theorem isCliqueCoveringCoTMatching_def (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (t : ℕ) (M : Finset (Sym2 V)) :
    IsCliqueCoveringCoTMatching G t M =
      (IsCoTMatching G t M ∧ ∀ S : Finset V, G.IsNClique (t + 1) S →
        ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ s(u, v) ∈ M) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsCliqueCoveringCoTMatching`. -/
@[grind =]
theorem isCliqueCoveringCoTMatching_iff (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (t : ℕ) (M : Finset (Sym2 V)) :
    IsCliqueCoveringCoTMatching G t M ↔
      IsCoTMatching G t M ∧ ∀ S : Finset V, G.IsNClique (t + 1) S →
        ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ s(u, v) ∈ M := Iff.rfl

/-- Complement duality: for `M ⊆ G.edgeFinset`, `M` is a $K_{t+1}$-free $t$-matching if and
only if `G.edgeFinset \ M` is a $K_{t+1}$-covering co-$t$-matching. -/
theorem isCliqueFreeTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V]
    (t : ℕ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsCliqueFreeTMatching G t M ↔ IsCliqueCoveringCoTMatching G t (G.edgeFinset \ M) := by
  rw [isCliqueFreeTMatching_iff, isCliqueCoveringCoTMatching_iff, isTMatching_iff_compl t hM]
  refine and_congr_right fun _ ↦ forall₂_congr fun S hS ↦ ?_
  push Not
  refine exists_congr fun u ↦ and_congr_right fun hu ↦
    exists_congr fun v ↦ and_congr_right fun hv ↦ and_congr_right fun huv ↦ ?_
  have hadj : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (hS.isClique hu hv huv)
  simp [Finset.mem_sdiff, hadj]

/-- Dual complement equivalence: for `M ⊆ G.edgeFinset`, `M` is a $K_{t+1}$-covering
co-$t$-matching if and only if `G.edgeFinset \ M` is a $K_{t+1}$-free $t$-matching. -/
theorem isCliqueCoveringCoTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableEq V] (t : ℕ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsCliqueCoveringCoTMatching G t M ↔ IsCliqueFreeTMatching G t (G.edgeFinset \ M) := by
  have h := isCliqueFreeTMatching_iff_compl (G := G) t (Finset.sdiff_subset (t := M))
  rw [Finset.sdiff_sdiff_eq_self hM] at h
  exact h.symm

/-- For `1 ≤ t`, `IsCliqueFreeTMatching G t M` is equivalent to
`IsPartiteFreeTMatching G (t + 1) 1 t M`. -/
theorem isCliqueFreeTMatching_iff_isPartiteFreeTMatching {G : SimpleGraph V} [DecidableEq V]
    {t : ℕ} (ht : 1 ≤ t) (M : Finset (Sym2 V)) :
    IsCliqueFreeTMatching G t M ↔ IsPartiteFreeTMatching G (t + 1) 1 t M := by
  rw [isCliqueFreeTMatching_iff, isPartiteFreeTMatching_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h H
    rw [Finset.subset_iff]
    intro hsub
    apply h (H.cliqueEquiv ht).val (H.cliqueEquiv ht).property
    intro u hu v hv huv
    exact hsub ((H.mem_edges_cliqueEquiv_iff ht u v).mpr ⟨hu, hv, huv⟩)
  · intro h S hS hall
    let H := (EquipartiteSubgraph.cliqueEquiv ht (G := G)).symm ⟨S, hS⟩
    apply h H
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [EquipartiteSubgraph.mem_edges_cliqueEquiv_iff ht H u v] at he
      have heq : (H.cliqueEquiv ht : {T : Finset V // G.IsNClique (t + 1) T}) = ⟨S, hS⟩ :=
        (EquipartiteSubgraph.cliqueEquiv ht (G := G)).right_inv ⟨S, hS⟩
      rw [heq] at he
      exact hall u he.1 v he.2.1 he.2.2

/-- For `1 ≤ t`, `IsCliqueCoveringCoTMatching G t M` is equivalent to
`IsPartiteCoveringCoTMatching G (t + 1) 1 t M`. -/
theorem isCliqueCoveringCoTMatching_iff_isPartiteCoveringCoTMatching {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq V] {t : ℕ} (ht : 1 ≤ t) (M : Finset (Sym2 V)) :
    IsCliqueCoveringCoTMatching G t M ↔ IsPartiteCoveringCoTMatching G (t + 1) 1 t M := by
  rw [isCliqueCoveringCoTMatching_iff, isPartiteCoveringCoTMatching_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h H
    obtain ⟨u, hu, v, hv, huv, hmem⟩ := h (H.cliqueEquiv ht).val (H.cliqueEquiv ht).property
    exact ⟨s(u, v), (H.mem_edges_cliqueEquiv_iff ht u v).mpr ⟨hu, hv, huv⟩, hmem⟩
  · intro h S hS
    let H := (EquipartiteSubgraph.cliqueEquiv ht (G := G)).symm ⟨S, hS⟩
    obtain ⟨e, heH, heM⟩ := h H
    induction e using Sym2.ind with
    | _ u v =>
      rw [EquipartiteSubgraph.mem_edges_cliqueEquiv_iff ht H u v] at heH
      have heq : (H.cliqueEquiv ht : {T : Finset V // G.IsNClique (t + 1) T}) = ⟨S, hS⟩ :=
        (EquipartiteSubgraph.cliqueEquiv ht (G := G)).right_inv ⟨S, hS⟩
      rw [heq] at heH
      exact ⟨u, heH.1, v, heH.2.1, heH.2.2, heM⟩

/-- A finset of edges `M : Finset (Sym2 V)` is a **restricted $t$-matching** ($K_{t+1}$-free
and $K_{t,t}$-free $t$-matching) in `G` if `M` is a $t$-matching that contains all edges of no
`(t + 1)`-clique `S : Finset V` and contains `H.edges` for no `H : EquipartiteSubgraph G 2 t`. -/
def IsRestrictedTMatching (G : SimpleGraph V) [DecidableEq V] (t : ℕ) (M : Finset (Sym2 V)) :
    Prop :=
  IsTMatching G t M ∧
    (∀ S : Finset V, G.IsNClique (t + 1) S → ¬ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ M)) ∧
    ∀ H : EquipartiteSubgraph G 2 t, ¬ H.edges ⊆ M

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsRestrictedTMatching`. -/
theorem isRestrictedTMatching_def (G : SimpleGraph V) [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsRestrictedTMatching G t M =
      (IsTMatching G t M ∧
        (∀ S : Finset V, G.IsNClique (t + 1) S → ¬ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ M)) ∧
        ∀ H : EquipartiteSubgraph G 2 t, ¬ H.edges ⊆ M) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsRestrictedTMatching`. -/
@[grind =]
theorem isRestrictedTMatching_iff (G : SimpleGraph V) [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsRestrictedTMatching G t M ↔
      IsTMatching G t M ∧
        (∀ S : Finset V, G.IsNClique (t + 1) S → ¬ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ M)) ∧
        ∀ H : EquipartiteSubgraph G 2 t, ¬ H.edges ⊆ M := Iff.rfl

/-- A finset of edges `M : Finset (Sym2 V)` is a **covering co-$t$-matching** in `G` if `M` is a
co-$t$-matching such that every `(t + 1)`-clique `S : Finset V` contains at least one edge of
`M` and every `H : EquipartiteSubgraph G 2 t` shares at least one edge with `M`. -/
def IsCoveringCoTMatching (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) : Prop :=
  IsCoTMatching G t M ∧
    (∀ S : Finset V, G.IsNClique (t + 1) S → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ s(u, v) ∈ M) ∧
    ∀ H : EquipartiteSubgraph G 2 t, ∃ e ∈ H.edges, e ∈ M

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsCoveringCoTMatching`. -/
theorem isCoveringCoTMatching_def (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsCoveringCoTMatching G t M =
      (IsCoTMatching G t M ∧
        (∀ S : Finset V, G.IsNClique (t + 1) S → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ s(u, v) ∈ M) ∧
        ∀ H : EquipartiteSubgraph G 2 t, ∃ e ∈ H.edges, e ∈ M) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsCoveringCoTMatching`. -/
@[grind =]
theorem isCoveringCoTMatching_iff (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsCoveringCoTMatching G t M ↔
      IsCoTMatching G t M ∧
        (∀ S : Finset V, G.IsNClique (t + 1) S → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ s(u, v) ∈ M) ∧
        ∀ H : EquipartiteSubgraph G 2 t, ∃ e ∈ H.edges, e ∈ M := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsRestrictedTMatching` as the conjunction of
`IsCliqueFreeTMatching` and `IsPartiteFreeTMatching`. -/
theorem isRestrictedTMatching_iff_clique_and_partite (G : SimpleGraph V) [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsRestrictedTMatching G t M ↔
      IsCliqueFreeTMatching G t M ∧ IsPartiteFreeTMatching G 2 t t M := by
  simp only [isRestrictedTMatching_iff, isCliqueFreeTMatching_iff, isPartiteFreeTMatching_iff]
  tauto

/-- Characterization of `PaperLib.SimpleGraph.IsCoveringCoTMatching` as the conjunction of
`IsCliqueCoveringCoTMatching` and `IsPartiteCoveringCoTMatching`. -/
theorem isCoveringCoTMatching_iff_clique_and_partite (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq V] (t : ℕ) (M : Finset (Sym2 V)) :
    IsCoveringCoTMatching G t M ↔
      IsCliqueCoveringCoTMatching G t M ∧ IsPartiteCoveringCoTMatching G 2 t t M := by
  simp only [isCoveringCoTMatching_iff, isCliqueCoveringCoTMatching_iff,
    isPartiteCoveringCoTMatching_iff]
  tauto

/-- Complement duality: for `M ⊆ G.edgeFinset`, `M` is a restricted $t$-matching if and only if
`G.edgeFinset \ M` is a covering co-$t$-matching. -/
theorem isRestrictedTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V]
    (t : ℕ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsRestrictedTMatching G t M ↔ IsCoveringCoTMatching G t (G.edgeFinset \ M) := by
  rw [isRestrictedTMatching_iff_clique_and_partite,
    isCoveringCoTMatching_iff_clique_and_partite,
    isCliqueFreeTMatching_iff_compl t hM,
    isPartiteFreeTMatching_iff_compl 2 t t hM]

/-- Dual complement equivalence: for `M ⊆ G.edgeFinset`, `M` is a covering co-$t$-matching if and
only if `G.edgeFinset \ M` is a restricted $t$-matching. -/
theorem isCoveringCoTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V]
    (t : ℕ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsCoveringCoTMatching G t M ↔ IsRestrictedTMatching G t (G.edgeFinset \ M) := by
  have h := isRestrictedTMatching_iff_compl (G := G) t (Finset.sdiff_subset (t := M))
  rw [Finset.sdiff_sdiff_eq_self hM] at h
  exact h.symm

/-- For `1 ≤ t`, `IsRestrictedTMatching G t M` is equivalent to
`IsPartiteFreeTMatching G (t + 1) 1 t M ∧ IsPartiteFreeTMatching G 2 t t M`. -/
theorem isRestrictedTMatching_iff_isPartiteFreeTMatching_and {G : SimpleGraph V} [DecidableEq V]
    {t : ℕ} (ht : 1 ≤ t) (M : Finset (Sym2 V)) :
    IsRestrictedTMatching G t M ↔
      IsPartiteFreeTMatching G (t + 1) 1 t M ∧ IsPartiteFreeTMatching G 2 t t M := by
  rw [isRestrictedTMatching_iff_clique_and_partite,
    isCliqueFreeTMatching_iff_isPartiteFreeTMatching ht]

/-- For `1 ≤ t`, `IsCoveringCoTMatching G t M` is equivalent to
`IsPartiteCoveringCoTMatching G (t + 1) 1 t M ∧ IsPartiteCoveringCoTMatching G 2 t t M`. -/
theorem isCoveringCoTMatching_iff_isPartiteCoveringCoTMatching_and {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq V] {t : ℕ} (ht : 1 ≤ t) (M : Finset (Sym2 V)) :
    IsCoveringCoTMatching G t M ↔
      IsPartiteCoveringCoTMatching G (t + 1) 1 t M ∧
        IsPartiteCoveringCoTMatching G 2 t t M := by
  rw [isCoveringCoTMatching_iff_clique_and_partite,
    isCliqueCoveringCoTMatching_iff_isPartiteCoveringCoTMatching ht]

/-- Total weight of an edge finset `E : Finset (Sym2 V)` under `w : Sym2 V → ℝ`. -/
def edgeSetWeight (w : Sym2 V → ℝ) (E : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ E, w e

/-- Definitional unfolding of `PaperLib.SimpleGraph.edgeSetWeight`. -/
theorem edgeSetWeight_def (w : Sym2 V → ℝ) (E : Finset (Sym2 V)) :
    edgeSetWeight w E = ∑ e ∈ E, w e := by rfl

/-- The weight of the empty edge set is `0`. -/
@[simp]
theorem edgeSetWeight_empty (w : Sym2 V → ℝ) : edgeSetWeight w ∅ = 0 :=
  Finset.sum_empty

/-- The weight of a singleton edge set `{e}` is `w e`. -/
@[simp]
theorem edgeSetWeight_singleton (w : Sym2 V → ℝ) (e : Sym2 V) : edgeSetWeight w {e} = w e :=
  Finset.sum_singleton w e

/-- Complement weight identity: for `M ⊆ G.edgeFinset`, the weight of `G.edgeFinset \ M` equals
`edgeSetWeight w G.edgeFinset - edgeSetWeight w M`. -/
theorem edgeSetWeight_sdiff (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (w : Sym2 V → ℝ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    edgeSetWeight w (G.edgeFinset \ M) = edgeSetWeight w G.edgeFinset - edgeSetWeight w M := by
  rw [edgeSetWeight, edgeSetWeight, edgeSetWeight, Finset.sum_sdiff_eq_sub hM]

end Matchings

/-! ### 5. Non-Degenerate Concrete Witnesses on `Fin 6` ($K_{3,3}$ and $K_4$) -/

section Witnesses

private def equipartiteK33Graph : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3) != (v.val < 3)
  symm := ⟨fun {_ _} h ↦ by simp only [bne_iff_ne] at h ⊢; exact h.symm⟩
  loopless := ⟨fun u h ↦ by simp only [bne_self_eq_false, Bool.false_eq_true] at h⟩

private instance instDecidableRelEquipartiteK33GraphAdj : DecidableRel equipartiteK33Graph.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable (((u.val < 3) != (v.val < 3)) = true)

private theorem equipartiteK33Graph_adj (u v : Fin 6) :
    equipartiteK33Graph.Adj u v ↔ (u.val < 3) ≠ (v.val < 3) := by
  simp [equipartiteK33Graph]

private def equipartiteK33GraphIsoJoin :
    equipartiteK33Graph ≃g (emptyGraph (Fin 3)).join (emptyGraph (Fin 3)) where
  toFun v :=
    if h : v.val < 3 then .inl ⟨v.val, h⟩ else .inr ⟨v.val - 3, by omega⟩
  invFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr i => ⟨i.val + 3, by omega⟩
  left_inv v := by fin_cases v <;> decide
  right_inv
    | .inl i => by fin_cases i <;> decide
    | .inr i => by fin_cases i <;> decide
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

private def equipartiteK33GraphIsoCompleteEquipartite :
    equipartiteK33Graph ≃g completeEquipartiteGraph 2 3 :=
  equipartiteK33GraphIsoJoin.trans (joinEmptyGraphIsoCompleteEquipartite 3)

private def k33Equipartite : EquipartiteSubgraph equipartiteK33Graph 2 3 :=
  EquipartiteSubgraph.ofAdj {{0, 1, 2}, {3, 4, 5}} le_rfl (by decide)
    (by decide) (by decide) (by decide)

private def witnessPotential (v : Fin 6) : ℝ := (v.val : ℝ) + 1

private def witnessEdgeWeight : Sym2 (Fin 6) → ℝ :=
  Sym2.lift ⟨fun u v ↦ witnessPotential u + witnessPotential v, fun _ _ ↦ add_comm _ _⟩

private theorem witness_k33_potential :
    IsVertexInducedOn equipartiteK33Graph witnessEdgeWeight k33Equipartite.verts ∧
      IsPotentialOn equipartiteK33Graph witnessEdgeWeight k33Equipartite.verts
        (bipartiteShift {0, 1, 2} {3, 4, 5} witnessPotential 2) := by
  have hpot :
      IsPotentialOn equipartiteK33Graph witnessEdgeWeight k33Equipartite.verts witnessPotential :=
    by
    intro u _ v _ _
    induction u using Fin.inductionOn <;> induction v using Fin.inductionOn <;>
      rfl
  refine ⟨⟨witnessPotential, hpot⟩, ?_⟩
  exact hpot.bipartiteShift (by decide) rfl (by decide) (by decide) 2

private theorem witness_k33_partite_matching :
    let cycle6 : Finset (Sym2 (Fin 6)) :=
      {s(0, 3), s(3, 1), s(1, 4), s(4, 2), s(2, 5), s(5, 0)}
    IsPartiteFreeTMatching equipartiteK33Graph 2 2 2 cycle6 ∧
      IsPartiteCoveringCoTMatching equipartiteK33Graph 2 2 2
        (equipartiteK33Graph.edgeFinset \ cycle6) := by
  intro cycle6
  have hsub : cycle6 ⊆ equipartiteK33Graph.edgeFinset := by decide
  have htm : IsTMatching equipartiteK33Graph 2 cycle6 := by
    rw [isTMatching_iff_subset_edgeFinset]
    refine ⟨hsub, fun v ↦ ?_⟩
    fin_cases v <;> decide
  have hfree : IsPartiteFreeTMatching equipartiteK33Graph 2 2 2 cycle6 := by
    refine ⟨htm, fun H hHsub ↦ ?_⟩
    have hedge : ∀ e ∈ H.edges, e ∈ cycle6 := fun e he ↦ hHsub he
    have hc_mem : ∃ c₁ ∈ H.classes, ∃ c₂ ∈ H.classes, c₁ ≠ c₂ ∧
        c₁.card = 2 ∧ c₂.card = 2 := by
      obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by rw [H.card_classes]; decide : 0 < H.classes.card)
      obtain ⟨c₂, hc₂, hne⟩ := EquipartiteSubgraph.exists_ne_of_one_lt_card
        (by rw [H.card_classes]; decide : 1 < H.classes.card) c₁
      exact ⟨c₁, hc₁, c₂, hc₂, hne.symm, H.card_mem c₁ hc₁, H.card_mem c₂ hc₂⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, hne, hc₁2, hc₂2⟩ := hc_mem
    obtain ⟨u₁, u₂, hu12, rfl⟩ := Finset.card_eq_two.mp hc₁2
    obtain ⟨v₁, v₂, hv12, rfl⟩ := Finset.card_eq_two.mp hc₂2
    have h1 : s(u₁, v₁) ∈ cycle6 := hedge _ (EquipartiteSubgraph.mk_mem_edges.mpr
      ⟨{u₁, u₂}, hc₁, {v₁, v₂}, hc₂, hne, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩)
    have h2 : s(u₁, v₂) ∈ cycle6 := hedge _ (EquipartiteSubgraph.mk_mem_edges.mpr
      ⟨{u₁, u₂}, hc₁, {v₁, v₂}, hc₂, hne, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    have h3 : s(u₂, v₁) ∈ cycle6 := hedge _ (EquipartiteSubgraph.mk_mem_edges.mpr
      ⟨{u₁, u₂}, hc₁, {v₁, v₂}, hc₂, hne,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩)
    have h4 : s(u₂, v₂) ∈ cycle6 := hedge _ (EquipartiteSubgraph.mk_mem_edges.mpr
      ⟨{u₁, u₂}, hc₁, {v₁, v₂}, hc₂, hne,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;>
      revert hu12 hv12 h1 h2 h3 h4 <;> decide
  exact ⟨hfree, (isPartiteFreeTMatching_iff_compl 2 2 2 hsub).mp hfree⟩

private def equipartiteK4Graph : SimpleGraph (Fin 6) where
  Adj u v := u.val < 4 ∧ v.val < 4 ∧ u ≠ v
  symm := ⟨fun {_ _} h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2 rfl⟩

private instance instDecidableRelEquipartiteK4GraphAdj : DecidableRel equipartiteK4Graph.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable (u.val < 4 ∧ v.val < 4 ∧ u ≠ v)

private theorem equipartiteK4Graph_adj (u v : Fin 6) :
    equipartiteK4Graph.Adj u v ↔ u.val < 4 ∧ v.val < 4 ∧ u ≠ v := Iff.rfl

private def k4Equipartite : EquipartiteSubgraph equipartiteK4Graph 4 1 :=
  EquipartiteSubgraph.ofAdj {{0}, {1}, {2}, {3}} (by decide) le_rfl
    (by decide) (by decide) (by decide)

private def nonInducedWeight (e : Sym2 (Fin 6)) : ℝ :=
  if e = s(0, 1) then 1 else 0

private lemma equipartiteK4Graph_nClique_subset {S : Finset (Fin 6)}
    (hS : equipartiteK4Graph.IsNClique 3 S) : S ⊆ {0, 1, 2, 3} := by
  intro v hv
  obtain ⟨w, hw, hvw⟩ := EquipartiteSubgraph.exists_ne_of_one_lt_card
    (by rw [hS.card_eq]; decide : 1 < S.card) v
  have hadj : equipartiteK4Graph.Adj v w := hS.isClique hv hw hvw.symm
  fin_cases v <;> fin_cases w <;> revert hadj <;> decide

private theorem witness_k4_potential_and_matching :
    (∀ r : Fin 6 → ℝ, IsPotentialOn equipartiteK4Graph witnessEdgeWeight k4Equipartite.verts r →
      ∀ v ∈ k4Equipartite.verts, r v = witnessPotential v) ∧
    ¬ IsVertexInducedOn equipartiteK4Graph nonInducedWeight k4Equipartite.verts ∧
    IsCliqueFreeTMatching equipartiteK4Graph 2 {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} ∧
    IsPartiteFreeTMatching equipartiteK4Graph 3 1 2 {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} ∧
    ¬ IsRestrictedTMatching equipartiteK4Graph 2 {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} ∧
    IsRestrictedTMatching equipartiteK4Graph 2 {s(0, 1), s(2, 3)} ∧
    IsCoveringCoTMatching equipartiteK4Graph 2
      (equipartiteK4Graph.edgeFinset \ {s(0, 1), s(2, 3)}) := by
  have hpot :
      IsPotentialOn equipartiteK4Graph witnessEdgeWeight k4Equipartite.verts witnessPotential := by
    intro u _ v _ _
    induction u using Fin.inductionOn <;> induction v using Fin.inductionOn <;> rfl
  have huniq : ∀ r : Fin 6 → ℝ,
      IsPotentialOn equipartiteK4Graph witnessEdgeWeight k4Equipartite.verts r →
      ∀ v ∈ k4Equipartite.verts, r v = witnessPotential v :=
    fun r hr v hv ↦ hr.eq_of_equipartiteSubgraph (by decide) k4Equipartite hpot hv
  have h0 : (0 : Fin 6) ∈ k4Equipartite.verts := EquipartiteSubgraph.mem_verts.mpr (by decide)
  have h1 : (1 : Fin 6) ∈ k4Equipartite.verts := EquipartiteSubgraph.mem_verts.mpr (by decide)
  have h2 : (2 : Fin 6) ∈ k4Equipartite.verts := EquipartiteSubgraph.mem_verts.mpr (by decide)
  have h3 : (3 : Fin 6) ∈ k4Equipartite.verts := EquipartiteSubgraph.mem_verts.mpr (by decide)
  have hnot_ind : ¬ IsVertexInducedOn equipartiteK4Graph nonInducedWeight k4Equipartite.verts := by
    rintro ⟨r, hr⟩
    have h01 : nonInducedWeight s(0, 1) = r 0 + r 1 := hr 0 h0 1 h1 (by decide)
    have h23 : nonInducedWeight s(2, 3) = r 2 + r 3 := hr 2 h2 3 h3 (by decide)
    have h02 : nonInducedWeight s(0, 2) = r 0 + r 2 := hr 0 h0 2 h2 (by decide)
    have h13 : nonInducedWeight s(1, 3) = r 1 + r 3 := hr 1 h1 3 h3 (by decide)
    simp [nonInducedWeight] at h01 h23 h02 h13
    linarith
  let c4 : Finset (Sym2 (Fin 6)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
  have hc4_sub : c4 ⊆ equipartiteK4Graph.edgeFinset := by decide
  have hc4_clique : IsCliqueFreeTMatching equipartiteK4Graph 2 c4 := by
    refine ⟨(isTMatching_iff_subset_edgeFinset equipartiteK4Graph 2 c4).mpr
      ⟨hc4_sub, fun v ↦ by fin_cases v <;> decide⟩, fun S hS hall ↦ ?_⟩
    have hSsub : S ⊆ {0, 1, 2, 3} := equipartiteK4Graph_nClique_subset hS
    have hcard : S.card = 3 := hS.card_eq
    revert S hSsub hcard hall
    decide
  have hc4_partite : IsPartiteFreeTMatching equipartiteK4Graph 3 1 2 c4 :=
    (isCliqueFreeTMatching_iff_isPartiteFreeTMatching (by decide : 1 ≤ 2) c4).mp hc4_clique
  let k22 : EquipartiteSubgraph equipartiteK4Graph 2 2 :=
    EquipartiteSubgraph.ofAdj {{0, 2}, {1, 3}} le_rfl (by decide)
      (by decide) (by decide) (by decide)
  have hk22_sub : k22.edges ⊆ c4 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [EquipartiteSubgraph.mk_mem_edges] at he
      fin_cases u <;> fin_cases v <;> revert he <;> decide
  have hc4_not_res : ¬ IsRestrictedTMatching equipartiteK4Graph 2 c4 :=
    fun ⟨_, _, hk22⟩ ↦ hk22 k22 hk22_sub
  let m2 : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 3)}
  have hm2_sub : m2 ⊆ equipartiteK4Graph.edgeFinset := by decide
  have hm2_res : IsRestrictedTMatching equipartiteK4Graph 2 m2 := by
    refine ⟨(isTMatching_iff_subset_edgeFinset equipartiteK4Graph 2 m2).mpr
      ⟨hm2_sub, fun v ↦ by fin_cases v <;> decide⟩, ?_, ?_⟩
    · intro S hS hall
      have hSsub : S ⊆ {0, 1, 2, 3} := equipartiteK4Graph_nClique_subset hS
      have hcard : S.card = 3 := hS.card_eq
      revert S hSsub hcard hall
      decide
    · intro H hHsub
      have hcard4 : H.edges.card = 4 := by
        have h2 := H.two_mul_card_edges
        omega
      have hle : H.edges.card ≤ m2.card := Finset.card_le_card hHsub
      have hm2_card : m2.card = 2 := by decide
      omega
  have hm2_cov :
      IsCoveringCoTMatching equipartiteK4Graph 2 (equipartiteK4Graph.edgeFinset \ m2) :=
    (isRestrictedTMatching_iff_compl 2 hm2_sub).mp hm2_res
  exact ⟨huniq, hnot_ind, hc4_clique, hc4_partite, hc4_not_res, hm2_res, hm2_cov⟩

end Witnesses

end PaperLib.SimpleGraph
