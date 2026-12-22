module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chordal Graphs: Definitions, Vertex Separators, Elimination Orders, and Perfection

This module defines chordal simple graphs (`IsChordal`), vertex separators (`IsVertexSep`),
minimal vertex separators (`IsMinVertexSep`), simplicial vertices (`IsSimplicial`), perfect
elimination orderings (`IsPerfectElimination`), and Berge perfection (`IsPerfect`) on canonical
`SimpleGraph` carriers, with basic characterizations, hereditary closure, disjoint-sum closure,
induced-cycle exclusion, and isomorphism invariance.

## Main declarations

- `SimpleGraph.IsChordal`, `SimpleGraph.isChordal_iff_exists_isChord`,
  `SimpleGraph.isChordal_iff_forall_isChordless_length_eq_three`,
  `SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding`
- `SimpleGraph.IsVertexSep`, `SimpleGraph.isVertexSep_iff_not_reachable_induce_compl`,
  `SimpleGraph.IsMinVertexSep`, `SimpleGraph.exists_subset_isMinVertexSep`,
  `SimpleGraph.exists_isMinVertexSep_of_ne_of_not_adj`
- `SimpleGraph.IsSimplicial`, `SimpleGraph.IsPerfectElimination`, `SimpleGraph.IsPerfect`

## References

* Eugene F. Dumitrescu, Allison L. Fisher, Timothy D. Goodrich, Travis S. Humble, Blair D.
  Sullivan, et al., *Benchmarking treewidth as a practical component of tensor-network--based
  quantum simulation*, arXiv:1807.04599 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section DefinitionsAndHereditary

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Chordal graphs and hereditary constructions -/

/-- A simple graph `G` is chordal (or triangulated) if no simple cycle of length at least `4` in `G`
is chordless. -/
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 4 ≤ c.length → ¬ c.IsChordless

/-- Definitional expansion of `SimpleGraph.IsChordal`. -/
lemma isChordal_def (G : SimpleGraph V) :
    G.IsChordal = ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 4 ≤ c.length → ¬ c.IsChordless := rfl

-- `@[simp]` omitted on `isChordal_iff` so `isChordal_bot` and `isChordal_top` stay in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsChordal`. -/
@[grind =]
theorem isChordal_iff :
    G.IsChordal ↔ ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 4 ≤ c.length → ¬ c.IsChordless :=
  Iff.rfl

/-- A simple graph `G` is chordal if and only if every simple cycle of length at least `4` in `G`
possesses a chord. -/
theorem isChordal_iff_exists_isChord :
    G.IsChordal ↔ ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 4 ≤ c.length → ∃ e, c.IsChord e := by
  simp only [isChordal_iff, Walk.IsChordless, not_forall, Classical.not_not]

/-- A simple graph `G` is chordal if and only if every chordless simple cycle in `G` has length
`3`. -/
theorem isChordal_iff_forall_isChordless_length_eq_three :
    G.IsChordal ↔ ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → c.IsChordless → c.length = 3 := by
  refine ⟨fun hG u c hc hcl ↦ ?_, fun h u c hc hlen hcl ↦ ?_⟩
  · have h3 : 3 ≤ c.length := hc.three_le_length
    by_contra hne
    exact hG hc (by omega) hcl
  · have h3 := h hc hcl
    omega

/-- Every acyclic simple graph (forest) is chordal. -/
theorem IsAcyclic.isChordal (hG : G.IsAcyclic) : G.IsChordal :=
  fun _ _ hc _ _ ↦ hG _ hc

/-- The edgeless simple graph `⊥` on any vertex type is chordal. -/
@[simp]
theorem isChordal_bot : (⊥ : SimpleGraph V).IsChordal :=
  isAcyclic_bot.isChordal

/-- In a simple cycle `c` of length at least `4`, the edge between `c.getVert 0` and `c.getVert 2`
does not appear among the traversed edges of `c`, and its endpoints are distinct. -/
theorem isCycle_getVert_zero_two_notMem_edges {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hlen : 4 ≤ c.length) :
    u ≠ c.getVert 2 ∧ s(u, c.getVert 2) ∉ c.edges := by
  have hne : u ≠ c.getVert 2 := by
    intro heq
    have := (hc.getVert_endpoint_iff (i := 2) (by omega)).mp heq.symm
    omega
  refine ⟨hne, fun hmem ↦ ?_⟩
  rcases hc.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hmem with hsnd | hpen
  · have : (2 : ℕ) = 1 := hc.getVert_injOn' (by simp; omega) (by simp; omega) hsnd
    omega
  · have : (2 : ℕ) = c.length - 1 := hc.getVert_injOn' (by simp; omega) (by simp; omega) hpen
    omega

/-- The complete simple graph `⊤` on any vertex type is chordal. -/
@[simp]
theorem isChordal_top : (⊤ : SimpleGraph V).IsChordal := by
  intro u c hc hlen hcl
  obtain ⟨hne, hnotMem⟩ := isCycle_getVert_zero_two_notMem_edges hc hlen
  exact hnotMem (hcl.mem_edges c.start_mem_support (c.getVert_mem_support 2) ((top_adj _ _).2 hne))

/-- Induced graph embeddings preserve and reflect chordlessness of walks. -/
private lemma Embedding.isChordless_map_iff (f : G ↪g H) {u v : V} {p : G.Walk u v} :
    (p.map f.toHom).IsChordless ↔ p.IsChordless := by
  simp only [Walk.isChordless_iff_forall_mem_edges, Walk.support_map, Walk.edges_map,
    List.mem_map]
  constructor
  · intro h x y hx hy hadj
    have hmem := h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (f.map_adj_iff.2 hadj)
    rcases hmem with ⟨e, he, heq⟩
    induction e with | mk a b =>
    have hab : s(a, b) = s(x, y) := Sym2.map.injective f.injective heq
    exact hab ▸ he
  · rintro h _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hadj
    exact ⟨s(x, y), h hx hy (f.map_adj_iff.1 hadj), rfl⟩

/-- Pulling back along an induced graph embedding `G ↪g H` preserves chordality. -/
theorem Embedding.isChordal (f : G ↪g H) (hH : H.IsChordal) : G.IsChordal := by
  intro u c hc hlen hcl
  have hc' : (c.map f.toHom).IsCycle := hc.map f.injective
  have hlen' : 4 ≤ (c.map f.toHom).length := by simpa using hlen
  exact hH hc' hlen' ((f.isChordless_map_iff).2 hcl)

/-- Chordality is hereditary: every induced subgraph `G.induce S` of a chordal graph `G` is
chordal. -/
theorem IsChordal.induce (hG : G.IsChordal) (S : Set V) : (G.induce S).IsChordal :=
  (Embedding.induce S).isChordal hG

/-- Chordality is invariant under graph isomorphism. -/
theorem Iso.isChordal_iff (e : G ≃g H) : G.IsChordal ↔ H.IsChordal :=
  ⟨e.symm.toEmbedding.isChordal, e.toEmbedding.isChordal⟩

/-- Every walk in `G ⊕g H` starting on the left stays in `Set.range Embedding.sumInl`. -/
private lemma mem_range_sumInl_of_mem_support {u : V} :
    ∀ {x : V ⊕ W} (p : (G ⊕g H).Walk (.inl u) x) {z : V ⊕ W},
      z ∈ p.support → z ∈ Set.range (Embedding.sumInl : G ↪g G ⊕g H)
  | _, .nil, _, hz => by rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ⟨u, rfl⟩
  | _, .cons (v := .inl _) _ p, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨u, rfl⟩
    · exact mem_range_sumInl_of_mem_support p hz'
  | _, .cons (v := .inr _) hadj _, _, _ => (not_adj_sum_inl_inr _ _ hadj).elim

/-- In `G ⊕g H`, no chordless cycle of length at least `4` based at `Sum.inl u` exists when `G` is
chordal. -/
private lemma not_isChordless_sum_inl (hG : G.IsChordal) {u : V}
    {c : (G ⊕g H).Walk (.inl u) (.inl u)} (hc : c.IsCycle) (hlen : 4 ≤ c.length) :
    ¬ c.IsChordless := by
  intro hcl
  let S : Set (V ⊕ W) := Set.range (Embedding.sumInl : G ↪g G ⊕g H)
  have hsub : ∀ z ∈ c.support, z ∈ S := fun _ hz ↦ mem_range_sumInl_of_mem_support c hz
  let cS := c.induce S hsub
  have hmap : cS.map (Embedding.induce S).toHom = c := Walk.map_induce c hsub
  have hc' : (cS.map (Embedding.induce S).toHom).IsCycle := by rwa [hmap]
  have hcS : cS.IsCycle := Walk.IsCycle.of_map hc'
  have hlenS : 4 ≤ cS.length := by
    have h1 : (cS.map (Embedding.induce S).toHom).length = c.length := congrArg Walk.length hmap
    rw [Walk.length_map] at h1
    omega
  have hcl' : (cS.map (Embedding.induce S).toHom).IsChordless := by rwa [hmap]
  have hclS : cS.IsChordless := ((Embedding.induce S).isChordless_map_iff).1 hcl'
  have hS : ((G ⊕g H).induce S).IsChordal :=
    (Embedding.sumInl.isoInduceRange.isChordal_iff).1 hG
  exact hS hcS hlenS hclS

/-- The disjoint sum `G ⊕g H` of two chordal simple graphs is chordal. -/
theorem IsChordal.sum (hG : G.IsChordal) (hH : H.IsChordal) : (G ⊕g H).IsChordal := by
  rintro (u | u) c hc hlen hcl
  · exact not_isChordless_sum_inl hG hc hlen hcl
  · have hc' : (c.map Iso.sumComm.toHom).IsCycle := hc.map Iso.sumComm.injective
    have hlen' : 4 ≤ (c.map Iso.sumComm.toHom).length := by simpa using hlen
    have hcl' : (c.map Iso.sumComm.toHom).IsChordless :=
      (Iso.sumComm.toEmbedding.isChordless_map_iff).2 hcl
    exact not_isChordless_sum_inl hH hc' hlen' hcl'

private lemma cycleGraph_mem_edges_add_one (n : ℕ) (x : Fin (n + 3)) :
    s(x, x + 1) ∈ (cycleGraph.cycle n).edges := by
  rw [Walk.mk_mem_edges_iff_exists]
  have hget (k : ℕ) (hk : k ≤ n + 3) :
      ((cycleGraph.cycle n).getVert k).val = (n + 3 - k) % (n + 3) := by
    rw [cycleGraph.getVert_cycle hk]
  have h1 : (1 : Fin (n + 3)).val = 1 := by simp
  by_cases hxlast : x.val = n + 2
  · refine ⟨0, by simp, Sym2.eq_iff.2 (.inr ⟨?_, ?_⟩)⟩ <;> apply Fin.ext
    · rw [hget 0 (by omega), Fin.val_add, hxlast, h1, show n + 2 + 1 = n + 3 by omega]; rfl
    · rw [hget 1 (by omega), hxlast, show n + 3 - 1 = n + 2 by omega, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨n + 2 - x.val, by simp; omega, Sym2.eq_iff.2 (.inr ⟨?_, ?_⟩)⟩ <;> apply Fin.ext
    · rw [hget _ (by omega), Fin.val_add, h1, show n + 3 - (n + 2 - x.val) = x.val + 1 by omega]
    · rw [hget _ (by omega), show n + 3 - (n + 2 - x.val + 1) = x.val by omega,
        Nat.mod_eq_of_lt x.isLt]

/-- In `cycleGraph (n + 3)`, the canonical cycle `cycleGraph.cycle n` traverses every edge of the
graph and is therefore chordless. -/
private lemma cycleGraph_cycle_isChordless (n : ℕ) : (cycleGraph.cycle n).IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro u v _ _ hadj
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
  · exact cycleGraph_mem_edges_add_one n u
  · rw [Sym2.eq_swap]
    exact cycleGraph_mem_edges_add_one n v

private def embeddingCycleGraphOfIsChordless {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hcl : c.IsChordless) : cycleGraph c.length ↪g G where
  toFun i := c.getVert i.val
  inj' _ _ hij := Fin.ext <| hc.getVert_injOn' (by simp) (by simp) hij
  map_rel_iff' {i j} := by
    have h3 : 3 ≤ c.length := hc.three_le_length
    have key {a b : Fin c.length} (hab : (b - a).val = 1) : G.Adj (c.getVert a) (c.getVert b) := by
      rcases Nat.lt_or_ge b.val a.val with hlt | hge
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hab
        rw [show a.val = c.length - 1 by omega, show b.val = 0 by omega, Walk.getVert_zero]
        exact c.adj_penultimate hc.not_nil
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hab
        exact (show b.val = a.val + 1 by omega) ▸ c.adj_getVert_succ a.isLt
    refine ⟨fun hadj ↦ ?_, fun hcg ↦ (cycleGraph_adj'.mp hcg).elim (fun h ↦ (key h).symm) key⟩
    obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp
      (hcl.mem_edges (c.getVert_mem_support i.val) (c.getVert_mem_support j.val) hadj)
    have step {a b : Fin c.length} (ha : c.getVert k = c.getVert a.val)
        (hb : c.getVert (k + 1) = c.getVert b.val) : (b - a).val = 1 := by
      have hka : k = a.val := hc.getVert_injOn' (by simp; omega) (by simp) ha
      rw [hka] at hb
      by_cases hlast : a.val + 1 = c.length
      · rw [hlast, c.getVert_length] at hb
        have hb0 : 0 = b.val := hc.getVert_injOn' (by simp; omega) (by simp)
          (c.getVert_zero.trans hb)
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
      · have hb1 : a.val + 1 = b.val := hc.getVert_injOn' (by simp; omega) (by simp) hb
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    exact cycleGraph_adj'.mpr ((Sym2.eq_iff.mp heq).elim
      (fun ⟨hi, hj⟩ ↦ .inr (step hi hj)) (fun ⟨hj, hi⟩ ↦ .inl (step hj hi)))

/-- A simple graph `G` is chordal if and only if for every integer `m ≥ 4`, there is no induced
graph embedding of the `m`-vertex cycle graph `cycleGraph m` into `G`. -/
theorem isChordal_iff_forall_isEmpty_cycleGraph_embedding :
    G.IsChordal ↔ ∀ m : ℕ, 4 ≤ m → IsEmpty (cycleGraph m ↪g G) := by
  refine ⟨fun hG m hm ↦ ⟨fun f ↦ ?_⟩, fun h u c hc hlen hcl ↦ ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have hc : ((cycleGraph.cycle k).map f.toHom).IsCycle :=
      cycleGraph.isCycle_cycle.map f.injective
    have hlen : 4 ≤ ((cycleGraph.cycle k).map f.toHom).length := by simpa using hm
    exact hG hc hlen ((f.isChordless_map_iff).2 (cycleGraph_cycle_isChordless k))
  · exact (h c.length hlen).false (embeddingCycleGraphOfIsChordless hc hcl)

/-! ### Vertex separators, simplicial vertices, elimination orderings, and Berge perfection -/

/-- A subset `S ⊆ V` is a `u`–`v` vertex separator in `G` if `u ∉ S`, `v ∉ S`, and every walk from
`u` to `v` in `G` meets `S`. -/
def IsVertexSep (G : SimpleGraph V) (u v : V) (S : Set V) : Prop :=
  u ∉ S ∧ v ∉ S ∧ ∀ p : G.Walk u v, ∃ w ∈ p.support, w ∈ S

/-- Definitional expansion of `SimpleGraph.IsVertexSep`. -/
lemma isVertexSep_def (G : SimpleGraph V) (u v : V) (S : Set V) :
    G.IsVertexSep u v S = (u ∉ S ∧ v ∉ S ∧ ∀ p : G.Walk u v, ∃ w ∈ p.support, w ∈ S) := rfl

/-- Logical characterization of `SimpleGraph.IsVertexSep`. -/
@[simp, grind =]
theorem isVertexSep_iff {u v : V} {S : Set V} :
    G.IsVertexSep u v S ↔ u ∉ S ∧ v ∉ S ∧ ∀ p : G.Walk u v, ∃ w ∈ p.support, w ∈ S :=
  Iff.rfl

/-- A subset `S ⊆ V` is a `u`–`v` vertex separator in `G` if and only if `u ∉ S`, `v ∉ S`, and `u`
and `v` are not reachable in the induced subgraph `G.induce Sᶜ`. -/
theorem isVertexSep_iff_not_reachable_induce_compl {u v : V} {S : Set V} :
    G.IsVertexSep u v S ↔
      ∃ (hu : u ∉ S) (hv : v ∉ S), ¬ (G.induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  refine ⟨fun ⟨hu, hv, hsep⟩ ↦ ⟨hu, hv, fun hreach ↦ ?_⟩, fun ⟨hu, hv, hnreach⟩ ↦ ⟨hu, hv, ?_⟩⟩
  · obtain ⟨p, hp⟩ := reachable_induce_iff.mp hreach
    obtain ⟨w, hw, hwS⟩ := hsep p
    exact hp w hw hwS
  · intro p
    by_contra! hp
    exact hnreach (reachable_induce_iff.mpr ⟨p, hp⟩)

/-- Separated vertices are distinct. -/
theorem IsVertexSep.ne {u v : V} {S : Set V} (h : G.IsVertexSep u v S) : u ≠ v := by
  rintro rfl
  obtain ⟨w, hw, hwS⟩ := h.2.2 .nil
  rw [Walk.support_nil, List.mem_singleton] at hw
  exact h.1 (hw ▸ hwS)

/-- Separated vertices are non-adjacent in `G`. -/
theorem IsVertexSep.not_adj {u v : V} {S : Set V} (h : G.IsVertexSep u v S) : ¬ G.Adj u v := by
  intro hadj
  obtain ⟨w, hw, hwS⟩ := h.2.2 hadj.toWalk
  simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact h.1 hwS
  · exact h.2.1 hwS

/-- Vertex separation is symmetric in `u` and `v`. -/
@[symm]
theorem IsVertexSep.symm {u v : V} {S : Set V} (h : G.IsVertexSep u v S) : G.IsVertexSep v u S := by
  refine ⟨h.2.1, h.1, fun p ↦ ?_⟩
  obtain ⟨w, hw, hwS⟩ := h.2.2 p.reverse
  exact ⟨w, by simpa using hw, hwS⟩

/-- Any super-subset `T ⊇ S` avoiding `u` and `v` of a `u`–`v` vertex separator `S` is also a
`u`–`v` vertex separator. -/
theorem IsVertexSep.mono {u v : V} {S T : Set V} (h : G.IsVertexSep u v S) (hST : S ⊆ T)
    (hu : u ∉ T) (hv : v ∉ T) : G.IsVertexSep u v T :=
  ⟨hu, hv, fun p ↦ let ⟨w, hw, hwS⟩ := h.2.2 p; ⟨w, hw, hST hwS⟩⟩

/-- For any distinct non-adjacent vertices `u, v : V`, `V \ {u, v}` is a `u`–`v` vertex separator
in `G`. -/
theorem isVertexSep_compl_pair {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.IsVertexSep u v ({u, v}ᶜ : Set V) := by
  refine ⟨by simp, by simp, fun p ↦ ?_⟩
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ hadj q =>
    cases q with
    | nil => exact (hnadj hadj).elim
    | cons _ _ =>
      refine ⟨w, by simp, ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hadj.ne', fun hwv ↦ hnadj (hwv ▸ hadj)⟩

/-- A subset `S ⊆ V` is an inclusion-minimal `u`–`v` vertex separator in `G` if `S` is a `u`–`v`
vertex separator and no proper subset of `S` separates `u` and `v`. -/
def IsMinVertexSep (G : SimpleGraph V) (u v : V) (S : Set V) : Prop :=
  G.IsVertexSep u v S ∧ ∀ ⦃T : Set V⦄, T ⊆ S → G.IsVertexSep u v T → T = S

/-- Definitional expansion of `SimpleGraph.IsMinVertexSep`. -/
lemma isMinVertexSep_def (G : SimpleGraph V) (u v : V) (S : Set V) :
    G.IsMinVertexSep u v S =
      (G.IsVertexSep u v S ∧ ∀ ⦃T : Set V⦄, T ⊆ S → G.IsVertexSep u v T → T = S) := rfl

/-- Logical characterization of `SimpleGraph.IsMinVertexSep`. -/
@[simp, grind =]
theorem isMinVertexSep_iff {u v : V} {S : Set V} :
    G.IsMinVertexSep u v S ↔
      G.IsVertexSep u v S ∧ ∀ ⦃T : Set V⦄, T ⊆ S → G.IsVertexSep u v T → T = S :=
  Iff.rfl

/-- Inclusion-minimal vertex separation is symmetric in `u` and `v`. -/
@[symm]
theorem IsMinVertexSep.symm {u v : V} {S : Set V} (h : G.IsMinVertexSep u v S) :
    G.IsMinVertexSep v u S :=
  ⟨h.1.symm, fun _ hTS hT ↦ h.2 hTS hT.symm⟩

/-- Every finite `u`–`v` vertex separator `S₀` contains an inclusion-minimal `u`–`v` vertex
separator `S ⊆ S₀`. -/
theorem exists_subset_isMinVertexSep {u v : V} {S₀ : Set V} (hfin : S₀.Finite)
    (hsep : G.IsVertexSep u v S₀) :
    ∃ S ⊆ S₀, G.IsMinVertexSep u v S := by
  classical
  obtain ⟨F₀, rfl⟩ := hfin.exists_finset_coe
  clear hfin
  induction F₀ using Finset.strongInduction with
  | H F ih =>
    by_cases hmin : ∀ ⦃T : Set V⦄, T ⊆ (F : Set V) → G.IsVertexSep u v T → T = (F : Set V)
    · exact ⟨F, Set.Subset.rfl, hsep, hmin⟩
    · push Not at hmin
      obtain ⟨T, hTF, hTsep, hTne⟩ := hmin
      have hTfin : T.Finite := F.finite_toSet.subset hTF
      obtain ⟨F', rfl⟩ := hTfin.exists_finset_coe
      have hssub : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.coe_subset.mp hTF, fun heq ↦ hTne (heq ▸ rfl)⟩
      obtain ⟨S, hSF', hSmin⟩ := ih F' hssub hTsep
      exact ⟨S, hSF'.trans hTF, hSmin⟩

/-- On a finite vertex type, any pair of distinct non-adjacent vertices `u, v : V` possesses an
inclusion-minimal `u`–`v` vertex separator. -/
theorem exists_isMinVertexSep_of_ne_of_not_adj [Finite V] {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) : ∃ S : Set V, G.IsMinVertexSep u v S := by
  obtain ⟨S, -, hS⟩ := exists_subset_isMinVertexSep (Set.toFinite _)
    (G.isVertexSep_compl_pair hne hnadj)
  exact ⟨S, hS⟩

/-- A vertex `v : V` is simplicial in `G` if its open neighborhood `G.neighborSet v` is a clique in
`G`. -/
def IsSimplicial (G : SimpleGraph V) (v : V) : Prop :=
  G.IsClique (G.neighborSet v)

/-- Definitional expansion of `SimpleGraph.IsSimplicial`. -/
lemma isSimplicial_def (G : SimpleGraph V) (v : V) :
    G.IsSimplicial v = G.IsClique (G.neighborSet v) := rfl

-- `@[simp]` omitted on `isSimplicial_iff` so `isSimplicial_top` and `isSimplicial_bot` stay in
-- `simpNF`.
/-- Logical characterization of `SimpleGraph.IsSimplicial`. -/
@[grind =]
theorem isSimplicial_iff {v : V} :
    G.IsSimplicial v ↔ G.IsClique (G.neighborSet v) :=
  Iff.rfl

/-- Every vertex of the complete graph `⊤` is simplicial. -/
@[simp]
theorem isSimplicial_top (v : V) : (⊤ : SimpleGraph V).IsSimplicial v :=
  IsClique.top _

/-- Every vertex of the edgeless graph `⊥` is simplicial. -/
@[simp]
theorem isSimplicial_bot (v : V) : (⊥ : SimpleGraph V).IsSimplicial v := by
  simp [IsSimplicial]

/-- Simpliciality is invariant under graph isomorphism. -/
theorem Iso.isSimplicial_iff (e : G ≃g H) (v : V) :
    H.IsSimplicial (e v) ↔ G.IsSimplicial v := by
  simp only [SimpleGraph.isSimplicial_iff, isClique_iff, Set.Pairwise, mem_neighborSet]
  refine ⟨fun h x hx y hy hne ↦ ?_, fun h x hx y hy hne ↦ ?_⟩
  · exact e.map_adj_iff.1 (h (e.map_adj_iff.2 hx) (e.map_adj_iff.2 hy) (e.injective.ne hne))
  · have hx' : G.Adj v (e.symm x) := by simpa using (e.symm.map_adj_iff (v := e v) (w := x)).2 hx
    have hy' : G.Adj v (e.symm y) := by simpa using (e.symm.map_adj_iff (v := e v) (w := y)).2 hy
    have hadj := h hx' hy' (e.symm.injective.ne hne)
    simpa using (e.map_adj_iff (v := e.symm x) (w := e.symm y)).2 hadj

/-- A bijection `σ : Fin n ≃ V` is a perfect elimination ordering of `G` if for every index `i`
and distinct later indices `j ≠ k` (`i < j`, `i < k`), adjacency of `σ i` to both `σ j` and `σ k`
forces adjacency between `σ j` and `σ k`. -/
def IsPerfectElimination (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → i < k → j ≠ k →
    G.Adj (σ i) (σ j) → G.Adj (σ i) (σ k) → G.Adj (σ j) (σ k)

/-- Definitional expansion of `SimpleGraph.IsPerfectElimination`. -/
lemma isPerfectElimination_def (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) :
    G.IsPerfectElimination σ =
      ∀ ⦃i j k : Fin n⦄, i < j → i < k → j ≠ k →
        G.Adj (σ i) (σ j) → G.Adj (σ i) (σ k) → G.Adj (σ j) (σ k) := rfl

/-- Logical characterization of `SimpleGraph.IsPerfectElimination`. -/
@[simp, grind =]
theorem isPerfectElimination_iff {n : ℕ} {σ : Fin n ≃ V} :
    G.IsPerfectElimination σ ↔
      ∀ ⦃i j k : Fin n⦄, i < j → i < k → j ≠ k →
        G.Adj (σ i) (σ j) → G.Adj (σ i) (σ k) → G.Adj (σ j) (σ k) :=
  Iff.rfl

/-- Perfect elimination orderings transport along graph isomorphisms. -/
theorem Iso.isPerfectElimination_iff (e : G ≃g H) {n : ℕ} (σ : Fin n ≃ V) :
    H.IsPerfectElimination (σ.trans e.toEquiv) ↔ G.IsPerfectElimination σ := by
  simp only [SimpleGraph.isPerfectElimination_iff, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
    e.map_adj_iff]

/-- A simple graph `G` is perfect (in the sense of Berge) if for every finite subset `S ⊆ V`, the
chromatic number of the induced subgraph `G.induce S` equals its clique number (as elements of
`ℕ∞`). -/
def IsPerfect (G : SimpleGraph V) : Prop :=
  ∀ ⦃S : Set V⦄, S.Finite → (G.induce S).chromaticNumber = (G.induce S).cliqueNum

/-- Definitional expansion of `SimpleGraph.IsPerfect`. -/
lemma isPerfect_def (G : SimpleGraph V) :
    G.IsPerfect =
      ∀ ⦃S : Set V⦄, S.Finite → (G.induce S).chromaticNumber = (G.induce S).cliqueNum := rfl

/-- Logical characterization of `SimpleGraph.IsPerfect`. -/
@[simp, grind =]
theorem isPerfect_iff :
    G.IsPerfect ↔
      ∀ ⦃S : Set V⦄, S.Finite → (G.induce S).chromaticNumber = (G.induce S).cliqueNum :=
  Iff.rfl

/-- On a finite vertex type, a simple graph `G` is perfect if and only if every induced subgraph
`G.induce S` has chromatic number equal to its clique number. -/
theorem isPerfect_iff_forall_set [Finite V] :
    G.IsPerfect ↔ ∀ S : Set V, (G.induce S).chromaticNumber = (G.induce S).cliqueNum :=
  ⟨fun h S ↦ h (Set.toFinite S), fun h S _ ↦ h S⟩

/-- Pulling back along an induced graph embedding `G ↪g H` preserves Berge perfection. -/
theorem Embedding.isPerfect (f : G ↪g H) (hH : H.IsPerfect) : G.IsPerfect := by
  intro S hS
  let fS : G.induce S ↪g H := f.comp (Embedding.induce S)
  have hrange : Set.range fS = f '' S := by
    ext y
    simp [fS]
  let iso : G.induce S ≃g H.induce (Set.range fS) := fS.isoInduceRange
  rw [chromaticNumber_congr iso, cliqueNum_congr iso, hrange]
  exact hH (hS.image f)

/-- Berge perfection is hereditary: every induced subgraph of a perfect graph is perfect. -/
theorem IsPerfect.induce (hG : G.IsPerfect) (S : Set V) : (G.induce S).IsPerfect :=
  (Embedding.induce S).isPerfect hG

/-- Berge perfection is invariant under graph isomorphism. -/
theorem Iso.isPerfect_iff (e : G ≃g H) : G.IsPerfect ↔ H.IsPerfect :=
  ⟨e.symm.toEmbedding.isPerfect, e.toEmbedding.isPerfect⟩

end DefinitionsAndHereditary

end SimpleGraph
