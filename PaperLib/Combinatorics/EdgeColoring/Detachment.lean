module

public import PaperLib.Combinatorics.Network.MatrixRounding
public import Mathlib.Data.Finset.Sym

/-!
# Looped Multigraphs, Vertex Amalgamations, and Bahmanian's Fair Detachment Theorem

Finite edge-indexed multigraphs admitting both $1$-loops (contributing $1$ to degree) and $2$-loops
(contributing $2$ to degree), color-induced spanning subgraphs $G(\ell)$, complete looped graphs
$\mathbb{K}_S$ and looped clique-complements $\mathbb{K}_S \setminus \mathbb{K}_T$, vertex
amalgamations, $p$-detachments, and Bahmanian's fair colored multigraph detachment theorem.

## Main declarations

* Carrier & invariants: `LoopedMultigraph`, `LoopedMultigraph.oneLoops`,
  `LoopedMultigraph.twoEdges`, `LoopedMultigraph.degree`, `LoopedMultigraph.loopOneMult`,
  `LoopedMultigraph.loopTwoMult`, `LoopedMultigraph.edgeMult`, `LoopedMultigraph.setMult`,
  `LoopedMultigraph.degree_eq`,
  `LoopedMultigraph.sum_degree_eq_card_oneLoops_add_two_mul_card_twoEdges`,
  `LoopedMultigraph.card_oneLoops_eq_sum_loopOneMult`, `LoopedMultigraph.two_mul_card_twoEdges_eq`.
* Color subgraphs & complete looped graphs: `LoopedMultigraph.colorSubgraph`,
  `LoopedMultigraph.sum_colorSubgraph_degree`, `LoopedMultigraph.completeLooped`,
  `LoopedMultigraph.completeLoopedSdiff`.
* Amalgamations, detachments & detachment theorem: `LoopedMultigraph.mapVerts`,
  `LoopedMultigraph.IsDetachmentAt`,
  `LoopedMultigraph.IsDetachmentAt.degree_inl`, `LoopedMultigraph.IsDetachmentAt.edgeMult_inl_inl`,
  `LoopedMultigraph.exists_detachment_approxEq`, `LoopedMultigraph.exists_detachment_approxEq_real`,
  `LoopedMultigraph.exists_p_three_detachment_benchmark`.

## References

* Amin Bahmanian, Anna Johnsen-Yu, *The Andersen-Hoffman Theorem for Equitable Rectangles*,
  arXiv:2606.28634 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-- A finite edge-indexed multigraph on vertex type `V` and edge-index type `E` admitting both
$1$-loops (active edges whose endpoint multiset has cardinality $1$, contributing $1$ to vertex
degree) and $2$-loops (active edges whose endpoint multiset is `{u, u}` of cardinality $2$,
contributing $2$ to vertex degree), alongside ordinary links `{u, w}` (`u ≠ w`). -/
@[ext]
structure LoopedMultigraph (V E : Type*) where
  /-- The finite active vertex set $V(G)$. -/
  verts : Finset V
  /-- The finite active edge set $E(G)$. -/
  edges : Finset E
  /-- Endpoint multiset of each edge index ($0$ outside `edges`). -/
  endpts : E → Multiset V
  /-- Every active edge has endpoint multiset of cardinality $1$ or $2$. -/
  card_endpts : ∀ ⦃e⦄, e ∈ edges → (endpts e).card = 1 ∨ (endpts e).card = 2
  /-- Every endpoint of an active edge belongs to `verts`. -/
  endpts_subset_verts : ∀ ⦃e⦄, e ∈ edges → ∀ ⦃v⦄, v ∈ endpts e → v ∈ verts
  /-- Non-active edge indices carry the empty endpoint multiset. -/
  endpts_eq_zero_of_notMem : ∀ ⦃e⦄, e ∉ edges → endpts e = 0

namespace LoopedMultigraph
/-! ### 1. Core invariants, degree decomposition, and handshaking -/
section CoreInvariants
variable {V E : Type*}
/-- The set $E^1(G)$ of $1$-loops of `G` (active edges with $1$-element endpoint multiset). -/
def oneLoops (G : LoopedMultigraph V E) : Finset E := G.edges.filter fun e ↦ (G.endpts e).card = 1
lemma oneLoops_def (G : LoopedMultigraph V E) :
    G.oneLoops = G.edges.filter fun e ↦ (G.endpts e).card = 1 := rfl
@[simp, grind =] lemma mem_oneLoops {G : LoopedMultigraph V E} {e : E} :
    e ∈ G.oneLoops ↔ e ∈ G.edges ∧ (G.endpts e).card = 1 := mem_filter
/-- The set $E^2(G)$ of $2$-edges of `G` (links and $2$-loops). -/
def twoEdges (G : LoopedMultigraph V E) : Finset E := G.edges.filter fun e ↦ (G.endpts e).card = 2
lemma twoEdges_def (G : LoopedMultigraph V E) :
    G.twoEdges = G.edges.filter fun e ↦ (G.endpts e).card = 2 := rfl
@[simp, grind =] lemma mem_twoEdges {G : LoopedMultigraph V E} {e : E} :
    e ∈ G.twoEdges ↔ e ∈ G.edges ∧ (G.endpts e).card = 2 := mem_filter
/-- Every $1$-loop is an active edge of `G`. -/
theorem oneLoops_subset_edges (G : LoopedMultigraph V E) : G.oneLoops ⊆ G.edges := filter_subset _ _
/-- Every $2$-edge is an active edge of `G`. -/
theorem twoEdges_subset_edges (G : LoopedMultigraph V E) : G.twoEdges ⊆ G.edges := filter_subset _ _
/-- $E^1(G)$ and $E^2(G)$ are disjoint. -/
theorem disjoint_oneLoops_twoEdges (G : LoopedMultigraph V E) : Disjoint G.oneLoops G.twoEdges :=
  disjoint_left.mpr fun _ h1 h2 ↦ by
    have hc1 := (mem_oneLoops.mp h1).2; have hc2 := (mem_twoEdges.mp h2).2; omega
/-- $E^1(G)$ and $E^2(G)$ partition $E(G)$. -/
@[simp] theorem oneLoops_union_twoEdges [DecidableEq E] (G : LoopedMultigraph V E) :
    G.oneLoops ∪ G.twoEdges = G.edges := by
  ext e; simp only [mem_union, mem_oneLoops, mem_twoEdges]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun he ↦ (G.card_endpts he).imp (fun h1 ↦ ⟨he, h1⟩) (fun h2 ↦ ⟨he, h2⟩)⟩
/-- Total active edge count splits into `#G.oneLoops + #G.twoEdges`. -/
theorem card_edges_eq_add (G : LoopedMultigraph V E) :
    G.edges.card = G.oneLoops.card + G.twoEdges.card := by
  classical rw [← G.oneLoops_union_twoEdges, card_union_of_disjoint G.disjoint_oneLoops_twoEdges]
private lemma multiset_count_congr (d₁ d₂ : DecidableEq V) (v : V) (m : Multiset V) :
    @Multiset.count V d₁ v m = @Multiset.count V d₂ v m := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a m ih =>
    simp only [@Multiset.count_cons V d₁, @Multiset.count_cons V d₂, ih]
    by_cases h : v = a <;> simp [h]
/-- Vertex degree $\deg_G(v) = \sum_{e \in E(G)} \mathrm{count}_v(\mathrm{endpts}_G(e))$, counting
each incident $1$-loop once, each incident link once, and each incident $2$-loop twice. -/
noncomputable def degree (G : LoopedMultigraph V E) (v : V) : ℕ := by
  classical exact ∑ e ∈ G.edges, (G.endpts e).count v
/-- Explicit `Multiset.count` formula for `G.degree v` under any `DecidableEq V` instance. -/
theorem degree_eq_sum_count [DecidableEq V] (G : LoopedMultigraph V E) (v : V) :
    G.degree v = ∑ e ∈ G.edges, (G.endpts e).count v :=
  sum_congr rfl fun e _ ↦ multiset_count_congr _ _ v (G.endpts e)
/-- Multiplicity $\mathrm{mult}_G(u)$ of $1$-loops incident with `u`. -/
noncomputable def loopOneMult (G : LoopedMultigraph V E) (u : V) : ℕ := by
  classical exact (G.edges.filter fun e ↦ G.endpts e = {u}).card
/-- Explicit filter-cardinality formula for `G.loopOneMult u` under any `DecidableEq V` instance. -/
theorem loopOneMult_eq_card_filter [DecidableEq V] (G : LoopedMultigraph V E) (u : V) :
    G.loopOneMult u = (G.edges.filter fun e ↦ G.endpts e = {u}).card := by
  unfold loopOneMult; congr 1; ext e; simp

/-- Multiplicity $\mathrm{mult}_G(u^2)$ of $2$-loops incident with `u`. -/
noncomputable def loopTwoMult (G : LoopedMultigraph V E) (u : V) : ℕ := by
  classical exact (G.edges.filter fun e ↦ G.endpts e = {u, u}).card
/-- Explicit filter-cardinality formula for `G.loopTwoMult u` under any `DecidableEq V` instance. -/
theorem loopTwoMult_eq_card_filter [DecidableEq V] (G : LoopedMultigraph V E) (u : V) :
    G.loopTwoMult u = (G.edges.filter fun e ↦ G.endpts e = {u, u}).card := by
  unfold loopTwoMult; congr 1; ext e; simp
/-- Multiplicity $\mathrm{mult}_G(uw)$ of $2$-edges with endpoint multiset `{u, w}` (links when
`u ≠ w`, and $2$-loops when `u = w`). -/
noncomputable def edgeMult (G : LoopedMultigraph V E) (u w : V) : ℕ := by
  classical exact (G.edges.filter fun e ↦ G.endpts e = {u, w}).card
/-- Explicit filter-cardinality formula for `G.edgeMult u w` under any `DecidableEq V` instance. -/
theorem edgeMult_eq_card_filter [DecidableEq V] (G : LoopedMultigraph V E) (u w : V) :
    G.edgeMult u w = (G.edges.filter fun e ↦ G.endpts e = {u, w}).card := by
  unfold edgeMult; congr 1; ext e; simp
/-- Edge multiplicity is symmetric: $\mathrm{mult}_G(uw) = \mathrm{mult}_G(wu)$. -/
theorem edgeMult_comm (G : LoopedMultigraph V E) (u w : V) : G.edgeMult u w = G.edgeMult w u := by
  classical simp_rw [edgeMult_eq_card_filter, Multiset.pair_comm u w]
/-- At equal arguments, `edgeMult u u` coincides with the $2$-loop multiplicity `loopTwoMult u`. -/
@[simp, grind =] theorem edgeMult_self (G : LoopedMultigraph V E) (u : V) :
    G.edgeMult u u = G.loopTwoMult u := by
  classical rw [edgeMult_eq_card_filter, loopTwoMult_eq_card_filter]
/-- Set-to-vertex link multiplicity $\mathrm{mult}_G(vX) = \sum_{x \in X \setminus \{v\}}
\mathrm{mult}_G(vx)$. -/
noncomputable def setMult [DecidableEq V] (G : LoopedMultigraph V E) (v : V) (X : Finset V) : ℕ :=
  ∑ x ∈ X.erase v, G.edgeMult v x
lemma setMult_def [DecidableEq V] (G : LoopedMultigraph V E) (v : V) (X : Finset V) :
    G.setMult v X = ∑ x ∈ X.erase v, G.edgeMult v x := rfl
lemma setMult_eq_sum_of_notMem [DecidableEq V] (G : LoopedMultigraph V E) {v : V} {X : Finset V}
    (hv : v ∉ X) : G.setMult v X = ∑ x ∈ X, G.edgeMult v x := by
  rw [setMult_def, erase_eq_of_notMem hv]
@[simp] lemma setMult_empty [DecidableEq V] (G : LoopedMultigraph V E) (v : V) :
    G.setMult v ∅ = 0 := by simp [setMult_def]
@[simp] lemma setMult_singleton_self [DecidableEq V] (G : LoopedMultigraph V E) (v : V) :
    G.setMult v {v} = 0 := by simp [setMult_def]
@[simp] lemma setMult_singleton_of_ne [DecidableEq V] (G : LoopedMultigraph V E) {v x : V}
    (hne : v ≠ x) : G.setMult v {x} = G.edgeMult v x := by
  rw [setMult_def, erase_eq_of_notMem (by simp [hne]), sum_singleton]
/-- Outside `G.verts`, every vertex has degree $0$. -/
theorem degree_eq_zero_of_notMem {G : LoopedMultigraph V E} {v : V} (hv : v ∉ G.verts) :
    G.degree v = 0 := by
  classical
  rw [degree_eq_sum_count]
  exact sum_eq_zero fun e he ↦ Multiset.count_eq_zero.mpr fun h ↦ hv (G.endpts_subset_verts he h)
private lemma pair_eq_pair_left_iff (v b u : V) : (({v, b} : Multiset V) = {v, u}) ↔ b = u := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_inj_right,
    Multiset.singleton_inj]
private lemma count_decomp_pointwise [DecidableEq V] {S : Finset V} {m : Multiset V}
    (hcard : m.card = 1 ∨ m.card = 2) (hsub : ∀ ⦃x⦄, x ∈ m → x ∈ S) (v : V) :
    m.count v = (if m = {v} then 1 else 0) + 2 * (if m = {v, v} then 1 else 0) +
      ∑ u ∈ S.erase v, if m = {v, u} then 1 else 0 := by
  rcases hcard with hc1 | hc2
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc1
    have hneq_vv : ({a} : Multiset V) ≠ {v, v} := fun h ↦ by
      have := congr_arg Multiset.card h; simp at this
    have hneq_vu (u : V) : ({a} : Multiset V) ≠ {v, u} := fun h ↦ by
      have := congr_arg Multiset.card h; simp at this
    simp only [hneq_vv, hneq_vu, ↓reduceIte, mul_zero, add_zero, sum_const_zero]
    by_cases hav : a = v <;> [subst hav; skip] <;> simp [*, Ne.symm]
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc2
    have hneq_v : ({a, b} : Multiset V) ≠ {v} := fun h ↦ by
      have := congr_arg Multiset.card h; simp at this
    simp only [hneq_v, ↓reduceIte, zero_add]
    by_cases hav : a = v
    · subst hav; by_cases hbv : a = b
      · subst hbv
        have hsum0 : (∑ u ∈ S.erase a, if ({a, a} : Multiset V) = {a, u} then 1 else 0) = 0 :=
          sum_eq_zero fun u hu ↦ by simp [(mem_erase.mp hu).1.symm]
        rw [hsum0]; simp
      · have hb_mem : b ∈ S.erase a := mem_erase.mpr ⟨Ne.symm hbv, hsub (by simp)⟩
        simp_rw [pair_eq_pair_left_iff]; rw [sum_ite_eq (S.erase a) b]
        simp [hb_mem, hbv, Ne.symm hbv]
    · by_cases hbv : b = v
      · subst hbv; rw [Multiset.pair_comm a b]
        have ha_mem : a ∈ S.erase b := mem_erase.mpr ⟨hav, hsub (by simp)⟩
        simp_rw [pair_eq_pair_left_iff]; rw [sum_ite_eq (S.erase b) a]
        simp [ha_mem, hav, Ne.symm hav]
      · have hnot_vv : ¬ (a ::ₘ {b} : Multiset V) = v ::ₘ {v} := fun h ↦ by
          have hv : v ∈ (a ::ₘ {b} : Multiset V) := by simp [h]
          simp [Ne.symm hav, Ne.symm hbv] at hv
        have hnot_vu (u : V) : ¬ (a ::ₘ {b} : Multiset V) = v ::ₘ {u} := fun h ↦ by
          have hv : v ∈ (a ::ₘ {b} : Multiset V) := by simp [h]
          simp [Ne.symm hav, Ne.symm hbv] at hv
        have hcnt : ({a, b} : Multiset V).count v = 0 :=
          Multiset.count_eq_zero.mpr (by simp [Ne.symm hav, Ne.symm hbv])
        have hsum0 : (∑ u ∈ S.erase v, if ({a, b} : Multiset V) = {v, u} then 1 else 0) = 0 :=
          sum_eq_zero fun u _ ↦ by simp [hnot_vu u]
        rw [hcnt, hsum0]; simp [hnot_vv]
/-- **Degree decomposition.** For every vertex `v` (with `[DecidableEq V]`),
`G.degree v = G.loopOneMult v + 2 * G.loopTwoMult v + ∑ u ∈ G.verts.erase v, G.edgeMult v u`. -/
theorem degree_eq [DecidableEq V] (G : LoopedMultigraph V E) (v : V) :
    G.degree v = G.loopOneMult v + 2 * G.loopTwoMult v +
      ∑ u ∈ G.verts.erase v, G.edgeMult v u := by
  rw [degree_eq_sum_count, loopOneMult_eq_card_filter, loopTwoMult_eq_card_filter]
  simp_rw [edgeMult_eq_card_filter, card_filter]
  rw [mul_sum, ← sum_add_distrib, sum_comm (s := G.verts.erase v), ← sum_add_distrib]
  exact sum_congr rfl fun e he ↦ count_decomp_pointwise (G.card_endpts he)
    (G.endpts_subset_verts he) v
private lemma sum_count_eq_card [DecidableEq V] {S : Finset V} {m : Multiset V}
    (hsub : ∀ ⦃x⦄, x ∈ m → x ∈ S) : ∑ v ∈ S, m.count v = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha : a ∈ S := hsub (Multiset.mem_cons_self a m)
    simp_rw [Multiset.count_cons, sum_add_distrib,
      ih fun x hx ↦ hsub (Multiset.mem_cons_of_mem hx), sum_ite_eq' S a]
    simp [ha]
/-- **Handshaking theorem for looped multigraphs.**
$\sum_{v \in V(G)} \deg_G(v) = |E^1(G)| + 2|E^2(G)|$. -/
theorem sum_degree_eq_card_oneLoops_add_two_mul_card_twoEdges (G : LoopedMultigraph V E) :
    ∑ v ∈ G.verts, G.degree v = G.oneLoops.card + 2 * G.twoEdges.card := by
  classical
  simp_rw [degree_eq_sum_count]; rw [sum_comm]
  have hcard : ∑ e ∈ G.edges, ∑ v ∈ G.verts, (G.endpts e).count v =
      ∑ e ∈ G.edges, (G.endpts e).card :=
    sum_congr rfl fun e he ↦ sum_count_eq_card (G.endpts_subset_verts he)
  rw [hcard, ← G.oneLoops_union_twoEdges, sum_union G.disjoint_oneLoops_twoEdges]
  have h1 : ∑ e ∈ G.oneLoops, (G.endpts e).card = G.oneLoops.card :=
    (sum_congr rfl fun _ he ↦ (mem_oneLoops.mp he).2).trans (by simp)
  have h2 : ∑ e ∈ G.twoEdges, (G.endpts e).card = 2 * G.twoEdges.card :=
    (sum_congr rfl fun _ he ↦ (mem_twoEdges.mp he).2).trans (by simp [mul_comm])
  rw [h1, h2]
/-- Total count of $1$-loops decomposes over vertices: $|E^1(G)| = \sum_u \mathrm{mult}_G(u)$. -/
theorem card_oneLoops_eq_sum_loopOneMult (G : LoopedMultigraph V E) :
    G.oneLoops.card = ∑ u ∈ G.verts, G.loopOneMult u := by
  classical
  simp_rw [loopOneMult_eq_card_filter, card_filter]
  rw [sum_comm, oneLoops_def, card_filter]; refine sum_congr rfl fun e he ↦ ?_
  by_cases hc : (G.endpts e).card = 1
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc
    have ha_mem : a ∈ G.verts := G.endpts_subset_verts he (by simp [ha])
    simp only [ha, Multiset.card_singleton, ↓reduceIte, Multiset.singleton_inj]
    rw [sum_ite_eq G.verts a]; simp [ha_mem]
  · have hno (u : V) : G.endpts e ≠ {u} := fun h ↦ hc (by simp [h]); simp [hc, hno]
/-- Twice the number of $2$-edges equals twice the $2$-loop sum plus the ordered distinct-pair
link sum. -/
theorem two_mul_card_twoEdges_eq [DecidableEq V] (G : LoopedMultigraph V E) :
    2 * G.twoEdges.card = 2 * (∑ u ∈ G.verts, G.loopTwoMult u) +
        ∑ u ∈ G.verts, ∑ w ∈ G.verts.erase u, G.edgeMult u w := by
  have hhand := G.sum_degree_eq_card_oneLoops_add_two_mul_card_twoEdges
  simp_rw [G.degree_eq] at hhand
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← G.card_oneLoops_eq_sum_loopOneMult] at hhand
  omega
end CoreInvariants
/-! ### 2. Color-induced spanning subgraphs $G(\ell)$ -/
section ColorSubgraph
variable {V E κ : Type*}
/-- The color-induced spanning subgraph $G(\ell)$ retaining all active edges of color `ℓ` under
an edge-coloring `c : E → κ` on the same vertex set `G.verts`. -/
noncomputable def colorSubgraph (G : LoopedMultigraph V E) (c : E → κ) (ℓ : κ) :
    LoopedMultigraph V E := by
  classical exact
    { verts := G.verts, edges := G.edges.filter fun e ↦ c e = ℓ
      endpts := fun e ↦ if c e = ℓ then G.endpts e else 0
      card_endpts := fun e he ↦ by
        have hc := (mem_filter.mp he).2; simp only [hc, ↓reduceIte]
        exact G.card_endpts (mem_filter.mp he).1
      endpts_subset_verts := fun e he v hv ↦ by
        have hc := (mem_filter.mp he).2; simp only [hc, ↓reduceIte] at hv
        exact G.endpts_subset_verts (mem_filter.mp he).1 hv
      endpts_eq_zero_of_notMem := fun e he ↦ by
        by_cases hc : c e = ℓ
        · simp only [hc, ↓reduceIte]
          exact G.endpts_eq_zero_of_notMem fun hmem ↦ he (mem_filter.mpr ⟨hmem, hc⟩)
        · simp [hc] }
@[simp, grind =] lemma colorSubgraph_verts (G : LoopedMultigraph V E) (c : E → κ) (ℓ : κ) :
    (G.colorSubgraph c ℓ).verts = G.verts := rfl
@[simp, grind =] lemma mem_colorSubgraph_edges {G : LoopedMultigraph V E} {c : E → κ} {ℓ : κ}
    {e : E} : e ∈ (G.colorSubgraph c ℓ).edges ↔ e ∈ G.edges ∧ c e = ℓ := by
  classical unfold colorSubgraph; exact mem_filter
theorem colorSubgraph_edges [DecidableEq κ] (G : LoopedMultigraph V E) (c : E → κ) (ℓ : κ) :
    (G.colorSubgraph c ℓ).edges = G.edges.filter fun e ↦ c e = ℓ := by ext e; simp
@[simp] lemma colorSubgraph_endpts_of_eq {G : LoopedMultigraph V E} {c : E → κ} {ℓ : κ} {e : E}
    (hc : c e = ℓ) : (G.colorSubgraph c ℓ).endpts e = G.endpts e := by
  classical change (if c e = ℓ then G.endpts e else 0) = G.endpts e; simp [hc]
@[simp] lemma colorSubgraph_endpts_of_ne {G : LoopedMultigraph V E} {c : E → κ} {ℓ : κ} {e : E}
    (hc : c e ≠ ℓ) : (G.colorSubgraph c ℓ).endpts e = 0 := by
  classical change (if c e = ℓ then G.endpts e else 0) = 0; simp [hc]
theorem colorSubgraph_degree_eq [DecidableEq V] [DecidableEq κ] (G : LoopedMultigraph V E)
    (c : E → κ) (ℓ : κ) (v : V) :
    (G.colorSubgraph c ℓ).degree v =
      ∑ e ∈ G.edges.filter (fun e ↦ c e = ℓ), (G.endpts e).count v := by
  rw [degree_eq_sum_count, colorSubgraph_edges]
  exact sum_congr rfl fun e he ↦ by rw [colorSubgraph_endpts_of_eq (mem_filter.mp he).2]
private lemma sum_over_colors_filter [Fintype κ] [DecidableEq κ] (S : Finset E) (c : E → κ)
    (w : E → ℕ) : ∑ ℓ : κ, ∑ e ∈ S.filter (fun e ↦ c e = ℓ), w e = ∑ e ∈ S, w e := by
  simp_rw [sum_filter]; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ by simp
/-- Degrees in color-induced spanning subgraphs sum to the full degree:
$\sum_{\ell} \deg_{G(\ell)}(v) = \deg_G(v)$. -/
theorem sum_colorSubgraph_degree [Fintype κ] (G : LoopedMultigraph V E) (c : E → κ) (v : V) :
    ∑ ℓ : κ, (G.colorSubgraph c ℓ).degree v = G.degree v := by
  classical
  simp_rw [colorSubgraph_degree_eq (G := G) (c := c), degree_eq_sum_count]
  exact sum_over_colors_filter G.edges c fun e ↦ (G.endpts e).count v
/-- $1$-loop multiplicities in color subgraphs sum to `G.loopOneMult v`. -/
theorem sum_colorSubgraph_loopOneMult [Fintype κ] (G : LoopedMultigraph V E) (c : E → κ) (v : V) :
    ∑ ℓ : κ, (G.colorSubgraph c ℓ).loopOneMult v = G.loopOneMult v := by
  classical
  have hcard (ℓ : κ) : (G.colorSubgraph c ℓ).loopOneMult v =
      ∑ e ∈ G.edges.filter (fun e ↦ c e = ℓ), if G.endpts e = {v} then 1 else 0 := by
    rw [loopOneMult_eq_card_filter, colorSubgraph_edges, card_filter]
    exact sum_congr rfl fun e he ↦ by rw [colorSubgraph_endpts_of_eq (mem_filter.mp he).2]
  simp_rw [hcard, loopOneMult_eq_card_filter, card_filter]; exact sum_over_colors_filter G.edges c _
/-- $2$-edge multiplicities in color subgraphs sum to `G.edgeMult u w`. -/
theorem sum_colorSubgraph_edgeMult [Fintype κ] (G : LoopedMultigraph V E) (c : E → κ) (u w : V) :
    ∑ ℓ : κ, (G.colorSubgraph c ℓ).edgeMult u w = G.edgeMult u w := by
  classical
  have hcard (ℓ : κ) : (G.colorSubgraph c ℓ).edgeMult u w =
      ∑ e ∈ G.edges.filter (fun e ↦ c e = ℓ), if G.endpts e = {u, w} then 1 else 0 := by
    rw [edgeMult_eq_card_filter, colorSubgraph_edges, card_filter]
    exact sum_congr rfl fun e he ↦ by rw [colorSubgraph_endpts_of_eq (mem_filter.mp he).2]
  simp_rw [hcard, edgeMult_eq_card_filter, card_filter]; exact sum_over_colors_filter G.edges c _
/-- $2$-loop multiplicities in color subgraphs sum to `G.loopTwoMult v`. -/
theorem sum_colorSubgraph_loopTwoMult [Fintype κ] (G : LoopedMultigraph V E) (c : E → κ) (v : V) :
    ∑ ℓ : κ, (G.colorSubgraph c ℓ).loopTwoMult v = G.loopTwoMult v := by
  simp_rw [← edgeMult_self]; exact G.sum_colorSubgraph_edgeMult c v v
/-- Set-to-vertex multiplicities in color subgraphs sum to `G.setMult v X`. -/
theorem sum_colorSubgraph_setMult [DecidableEq V] [Fintype κ] (G : LoopedMultigraph V E)
    (c : E → κ) (v : V) (X : Finset V) :
    ∑ ℓ : κ, (G.colorSubgraph c ℓ).setMult v X = G.setMult v X := by
  simp_rw [setMult_def]; rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ G.sum_colorSubgraph_edgeMult c v x
end ColorSubgraph
/-! ### 3. Complete looped graphs and looped clique-complements -/
section CompleteLooped
private lemma sym2_toFinset_val_congr {V : Type*} (d₁ d₂ : DecidableEq V) (z : Sym2 V) :
    (@Sym2.toFinset V d₁ z).val = (@Sym2.toFinset V d₂ z).val :=
  congr_arg Finset.val (Finset.ext fun x ↦ by rw [@Sym2.mem_toFinset V d₁, @Sym2.mem_toFinset V d₂])
private lemma sym2_toFinset_val_eq_singleton_iff {V : Type*} [DecidableEq V]
    (z : Sym2 V) (u : V) : z.toFinset.val = {u} ↔ z = s(u, u) := by
  induction z with
  | mk x y =>
    rw [Sym2.toFinset_mk_eq]; refine ⟨fun hval ↦ ?_, fun h ↦ ?_⟩
    · have hfin : ({x, y} : Finset V) = {u} := Finset.val_inj.mp hval
      have hx : x = u := mem_singleton.mp (by rw [← hfin]; exact mem_insert_self x {y})
      have hy : y = u := mem_singleton.mp (by
        rw [← hfin]; exact mem_insert_of_mem (mem_singleton_self y))
      rw [hx, hy]
    · rcases (by simpa [Sym2.eq_iff] using h : x = u ∧ y = u) with ⟨rfl, rfl⟩; simp
private lemma sym2_toFinset_val_ne_pair_self {V : Type*} [DecidableEq V] (z : Sym2 V) (u : V) :
    z.toFinset.val ≠ {u, u} := fun h ↦ by
  have hnodup := z.toFinset.nodup; rw [h, Multiset.insert_eq_cons, Multiset.nodup_cons] at hnodup
  exact hnodup.1 (Multiset.mem_singleton_self u)
private lemma sym2_toFinset_val_eq_pair_iff {V : Type*} [DecidableEq V] (z : Sym2 V)
    {u w : V} (hne : u ≠ w) : z.toFinset.val = {u, w} ↔ z = s(u, w) := by
  have hpair_val : ({u, w} : Finset V).val = ({u, w} : Multiset V) := by
    rw [Finset.insert_val_of_notMem (by simpa using hne), singleton_val, Multiset.insert_eq_cons]
  induction z with
  | mk x y =>
    rw [Sym2.toFinset_mk_eq, ← hpair_val, Finset.val_inj, Finset.ext_iff]
    simp only [mem_insert, mem_singleton, Sym2.eq_iff]; refine ⟨fun h ↦ ?_, ?_⟩
    · have hx := (h x).mp (Or.inl rfl); have hy := (h y).mp (Or.inr rfl)
      have hu := (h u).mpr (Or.inl rfl); have hw := (h w).mpr (Or.inr rfl)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd (hw.resolve_left hne.symm) hne.symm
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd (hu.resolve_right hne) hne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) a <;> [rfl; exact or_comm]
/-- A looped graph on vertex finset `S` whose active edges are a subset `E₀ ⊆ S.sym2`:
diagonal pairs `s(u, u) ∈ E₀` are $1$-loops `{u}` and off-diagonal pairs `s(u, w) ∈ E₀` (`u ≠ w`)
are single links `{u, w}`, with zero $2$-loops. -/
noncomputable def sym2Subgraph {V : Type*} (S : Finset V) (E₀ : Finset (Sym2 V))
    (hE : E₀ ⊆ S.sym2) : LoopedMultigraph V (Sym2 V) := by
  classical exact
    { verts := S, edges := E₀, endpts := fun z ↦ if z ∈ E₀ then z.toFinset.val else 0
      card_endpts := fun z hz ↦ by
        simp only [hz, ↓reduceIte, ← Finset.card_def, Sym2.card_toFinset]; split_ifs <;> simp
      endpts_subset_verts := fun z hz v hv ↦ by
        simp only [hz, ↓reduceIte, ← Finset.mem_def, Sym2.mem_toFinset] at hv
        exact Finset.mem_sym2_iff.mp (hE hz) v hv
      endpts_eq_zero_of_notMem := fun _ hz ↦ by simp only [hz, ↓reduceIte] }
private lemma sym2Subgraph_endpts_of_mem {V : Type*} [DecidableEq V] {S : Finset V}
    {E₀ : Finset (Sym2 V)} {hE : E₀ ⊆ S.sym2} {z : Sym2 V} (hz : z ∈ E₀) :
    (sym2Subgraph S E₀ hE).endpts z = z.toFinset.val := by
  unfold sym2Subgraph; simp only [hz, ↓reduceIte]; exact sym2_toFinset_val_congr _ _ z
private lemma sym2Subgraph_loopTwoMult {V : Type*} (S : Finset V) (E₀ : Finset (Sym2 V))
    (hE : E₀ ⊆ S.sym2) (u : V) : (sym2Subgraph S E₀ hE).loopTwoMult u = 0 := by
  classical
  rw [loopTwoMult_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
  exact fun z hz hend ↦ sym2_toFinset_val_ne_pair_self z u
    ((sym2Subgraph_endpts_of_mem hz).symm.trans hend)
private lemma sym2Subgraph_loopOneMult {V : Type*} (S : Finset V) (E₀ : Finset (Sym2 V))
    (hE : E₀ ⊆ S.sym2) (u : V) :
    ((sym2Subgraph S E₀ hE).loopOneMult u = 1 ↔ s(u, u) ∈ E₀) ∧
      ((sym2Subgraph S E₀ hE).loopOneMult u = 0 ↔ s(u, u) ∉ E₀) := by
  classical
  rw [loopOneMult_eq_card_filter]
  have hedges : (sym2Subgraph S E₀ hE).edges = E₀ := rfl
  rw [hedges]; by_cases hmem : s(u, u) ∈ E₀
  · have hfilt : (E₀.filter fun z ↦ (sym2Subgraph S E₀ hE).endpts z = {u}) = {s(u, u)} := by
      ext z; simp only [mem_filter, mem_singleton]
      refine ⟨fun ⟨hz, hend⟩ ↦ (sym2_toFinset_val_eq_singleton_iff z u).mp
        ((sym2Subgraph_endpts_of_mem hz).symm.trans hend), ?_⟩
      rintro rfl; exact ⟨hmem, (sym2Subgraph_endpts_of_mem hmem).trans
        ((sym2_toFinset_val_eq_singleton_iff s(u, u) u).mpr rfl)⟩
    rw [hfilt, card_singleton]; simp [hmem]
  · have hempty : (E₀.filter fun z ↦ (sym2Subgraph S E₀ hE).endpts z = {u}) = ∅ := by
      rw [filter_eq_empty_iff]; intro z hz hend
      exact hmem ((sym2_toFinset_val_eq_singleton_iff z u).mp
        ((sym2Subgraph_endpts_of_mem hz).symm.trans hend) ▸ hz)
    rw [hempty, card_empty]; simp [hmem]
private lemma sym2Subgraph_edgeMult_of_ne {V : Type*} (S : Finset V) (E₀ : Finset (Sym2 V))
    (hE : E₀ ⊆ S.sym2) {u w : V} (hne : u ≠ w) :
    ((sym2Subgraph S E₀ hE).edgeMult u w = 1 ↔ s(u, w) ∈ E₀) ∧
      ((sym2Subgraph S E₀ hE).edgeMult u w = 0 ↔ s(u, w) ∉ E₀) := by
  classical
  rw [edgeMult_eq_card_filter]
  have hedges : (sym2Subgraph S E₀ hE).edges = E₀ := rfl
  rw [hedges]; by_cases hmem : s(u, w) ∈ E₀
  · have hfilt : (E₀.filter fun z ↦ (sym2Subgraph S E₀ hE).endpts z = {u, w}) = {s(u, w)} := by
      ext z; simp only [mem_filter, mem_singleton]
      refine ⟨fun ⟨hz, hend⟩ ↦ (sym2_toFinset_val_eq_pair_iff z hne).mp
        ((sym2Subgraph_endpts_of_mem hz).symm.trans hend), ?_⟩
      rintro rfl; exact ⟨hmem, (sym2Subgraph_endpts_of_mem hmem).trans
        ((sym2_toFinset_val_eq_pair_iff s(u, w) hne).mpr rfl)⟩
    rw [hfilt, card_singleton]; simp [hmem]
  · have hempty : (E₀.filter fun z ↦ (sym2Subgraph S E₀ hE).endpts z = {u, w}) = ∅ := by
      rw [filter_eq_empty_iff]; intro z hz hend
      exact hmem ((sym2_toFinset_val_eq_pair_iff z hne).mp
        ((sym2Subgraph_endpts_of_mem hz).symm.trans hend) ▸ hz)
    rw [hempty, card_empty]; simp [hmem]
/-- The complete looped graph on vertex finset `S`, with edges indexed by `S.sym2`. -/
noncomputable def completeLooped {V : Type*} (S : Finset V) : LoopedMultigraph V (Sym2 V) :=
  sym2Subgraph S S.sym2 Subset.rfl
@[simp, grind =] lemma completeLooped_verts {V : Type*} (S : Finset V) :
    (completeLooped S).verts = S := rfl
@[simp, grind =] lemma completeLooped_edges {V : Type*} (S : Finset V) :
    (completeLooped S).edges = S.sym2 := rfl
/-- Every vertex `u ∈ S` in `completeLooped S` has exactly one $1$-loop. -/
@[simp] theorem completeLooped_loopOneMult {V : Type*} {S : Finset V} {u : V} (hu : u ∈ S) :
    (completeLooped S).loopOneMult u = 1 :=
  (sym2Subgraph_loopOneMult S S.sym2 Subset.rfl u).1.mpr (Finset.mk_mem_sym2_iff.mpr ⟨hu, hu⟩)
/-- `completeLooped S` has zero $2$-loops at every vertex. -/
@[simp] theorem completeLooped_loopTwoMult {V : Type*} (S : Finset V) (u : V) :
    (completeLooped S).loopTwoMult u = 0 := sym2Subgraph_loopTwoMult S S.sym2 Subset.rfl u
/-- Distinct vertices `u, w ∈ S` have link multiplicity $1$ in `completeLooped S`. -/
theorem completeLooped_edgeMult_of_ne {V : Type*} {S : Finset V} {u w : V}
    (hu : u ∈ S) (hw : w ∈ S) (hne : u ≠ w) : (completeLooped S).edgeMult u w = 1 :=
  (sym2Subgraph_edgeMult_of_ne S S.sym2 Subset.rfl hne).1.mpr
    (Finset.mk_mem_sym2_iff.mpr ⟨hu, hw⟩)
/-- Every vertex `u ∈ S` in `completeLooped S` has degree `#S`. -/
@[simp] theorem completeLooped_degree {V : Type*} {S : Finset V} {u : V} (hu : u ∈ S) :
    (completeLooped S).degree u = S.card := by
  classical
  rw [(completeLooped S).degree_eq u, completeLooped_verts, completeLooped_loopOneMult hu,
    completeLooped_loopTwoMult, mul_zero, add_zero]
  have hsum : ∑ v ∈ S.erase u, (completeLooped S).edgeMult u v = (S.erase u).card :=
    (sum_congr rfl fun v hv ↦ completeLooped_edgeMult_of_ne hu (mem_erase.mp hv).2
      (mem_erase.mp hv).1.symm).trans (by simp)
  rw [hsum, card_erase_of_mem hu]; have hpos : 1 ≤ S.card := card_pos.mpr ⟨u, hu⟩; omega
/-- The looped clique-complement $\mathbb{K}_S \setminus \mathbb{K}_T$ on vertex finset `S`
obtained from `completeLooped S` by deleting all $1$-loops and links with both endpoints in `T`. -/
noncomputable def completeLoopedSdiff {V : Type*} [DecidableEq V] (S T : Finset V) :
    LoopedMultigraph V (Sym2 V) :=
  sym2Subgraph S (S.sym2 \ T.sym2) sdiff_subset
@[simp, grind =] lemma completeLoopedSdiff_verts {V : Type*} [DecidableEq V] (S T : Finset V) :
    (completeLoopedSdiff S T).verts = S := rfl
lemma completeLoopedSdiff_edges {V : Type*} [DecidableEq V] (S T : Finset V) :
    (completeLoopedSdiff S T).edges = S.sym2 \ T.sym2 := rfl
/-- Active edges `z` of `completeLoopedSdiff S T` have endpoint multiset `z.toFinset.val`. -/
theorem completeLoopedSdiff_endpts_of_mem {V : Type*} [DecidableEq V] {S T : Finset V} {z : Sym2 V}
    (hz : z ∈ (completeLoopedSdiff S T).edges) :
    (completeLoopedSdiff S T).endpts z = z.toFinset.val :=
  sym2Subgraph_endpts_of_mem hz
@[simp, grind =] lemma mk_mem_completeLoopedSdiff_edges {V : Type*} [DecidableEq V]
    {S T : Finset V} {u w : V} :
    s(u, w) ∈ (completeLoopedSdiff S T).edges ↔ u ∈ S ∧ w ∈ S ∧ (u ∉ T ∨ w ∉ T) := by
  rw [completeLoopedSdiff_edges, mem_sdiff, Finset.mk_mem_sym2_iff, Finset.mk_mem_sym2_iff,
    not_and_or, and_assoc]
/-- `completeLoopedSdiff S T` has zero $2$-loops at every vertex. -/
@[simp] theorem completeLoopedSdiff_loopTwoMult {V : Type*} [DecidableEq V] (S T : Finset V)
    (u : V) : (completeLoopedSdiff S T).loopTwoMult u = 0 := sym2Subgraph_loopTwoMult _ _ _ u
/-- In $\mathbb{K}_S \setminus \mathbb{K}_T$, `loopOneMult u = 0` for `u ∈ T`. -/
theorem completeLoopedSdiff_loopOneMult_of_mem_right {V : Type*} [DecidableEq V]
    {S T : Finset V} {u : V} (huT : u ∈ T) : (completeLoopedSdiff S T).loopOneMult u = 0 :=
  (sym2Subgraph_loopOneMult _ _ _ u).2.mpr fun h ↦ by
    rcases (mk_mem_completeLoopedSdiff_edges.mp h).2.2 with hn | hn <;> exact hn huT
/-- In $\mathbb{K}_S \setminus \mathbb{K}_T$, `loopOneMult u = 1` for `u ∈ S` and `u ∉ T`. -/
theorem completeLoopedSdiff_loopOneMult_of_notMem {V : Type*} [DecidableEq V]
    {S T : Finset V} {u : V} (huS : u ∈ S) (huT : u ∉ T) :
    (completeLoopedSdiff S T).loopOneMult u = 1 :=
  (sym2Subgraph_loopOneMult _ _ _ u).1.mpr
    (mk_mem_completeLoopedSdiff_edges.mpr ⟨huS, huS, Or.inl huT⟩)
/-- Distinct vertices `u, w ∈ S` in $\mathbb{K}_S \setminus \mathbb{K}_T$ have `edgeMult u w = 1`
if `u ∉ T ∨ w ∉ T`, and `0` otherwise. -/
theorem completeLoopedSdiff_edgeMult_of_ne {V : Type*} [DecidableEq V]
    {S T : Finset V} {u w : V} (huS : u ∈ S) (hwS : w ∈ S) (hne : u ≠ w) :
    (completeLoopedSdiff S T).edgeMult u w = if u ∉ T ∨ w ∉ T then 1 else 0 := by
  by_cases h : u ∉ T ∨ w ∉ T
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
    exact (sym2Subgraph_edgeMult_of_ne _ _ _ hne).1.mpr
      (mk_mem_completeLoopedSdiff_edges.mpr ⟨huS, hwS, h⟩)
  · rw [ite_eq_right_iff.mpr fun hm ↦ (h hm).elim]
    exact (sym2Subgraph_edgeMult_of_ne _ _ _ hne).2.mpr fun hm ↦
      h (mk_mem_completeLoopedSdiff_edges.mp hm).2.2
/-- Every vertex `u ∈ S` with `u ∉ T` in $\mathbb{K}_S \setminus \mathbb{K}_T$ has degree `#S`. -/
theorem completeLoopedSdiff_degree_of_notMem {V : Type*} [DecidableEq V]
    {S T : Finset V} {u : V} (huS : u ∈ S) (huT : u ∉ T) :
    (completeLoopedSdiff S T).degree u = S.card := by
  rw [(completeLoopedSdiff S T).degree_eq u, completeLoopedSdiff_verts,
    completeLoopedSdiff_loopOneMult_of_notMem huS huT, completeLoopedSdiff_loopTwoMult,
    mul_zero, add_zero]
  have hsum : ∑ v ∈ S.erase u, (completeLoopedSdiff S T).edgeMult u v = (S.erase u).card :=
    (sum_congr rfl (g := fun _ ↦ 1) fun v hv ↦ by
      rw [completeLoopedSdiff_edgeMult_of_ne huS (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm]
      exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inl huT)).elim).trans (by simp)
  rw [hsum, card_erase_of_mem huS]; have hpos : 1 ≤ S.card := card_pos.mpr ⟨u, huS⟩; omega
/-- Every vertex `u ∈ S ∩ T` in $\mathbb{K}_S \setminus \mathbb{K}_T$ has degree `#(S \ T)`. -/
theorem completeLoopedSdiff_degree_of_mem {V : Type*} [DecidableEq V]
    {S T : Finset V} {u : V} (huS : u ∈ S) (huT : u ∈ T) :
    (completeLoopedSdiff S T).degree u = (S \ T).card := by
  rw [(completeLoopedSdiff S T).degree_eq u, completeLoopedSdiff_verts,
    completeLoopedSdiff_loopOneMult_of_mem_right huT, completeLoopedSdiff_loopTwoMult,
    mul_zero, add_zero, zero_add]
  calc
    ∑ v ∈ S.erase u, (completeLoopedSdiff S T).edgeMult u v
      = ∑ v ∈ S.erase u, if v ∉ T then 1 else 0 := sum_congr rfl fun v hv ↦ by
          rw [completeLoopedSdiff_edgeMult_of_ne huS (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm]
          simp [huT]
    _ = ∑ v ∈ S, if v ∉ T then 1 else 0 := sum_subset (erase_subset u S) fun v hvS hv ↦ by
          have hvu : v = u := by by_contra hne; exact hv (mem_erase.mpr ⟨hne, hvS⟩)
          subst hvu; simp [huT]
    _ = (S.filter (· ∉ T)).card := (card_filter _ _).symm
    _ = (S \ T).card := by congr 1; ext v; simp [mem_sdiff]
end CompleteLooped
/-! ### 4. Vertex maps, amalgamations, and $p$-detachments -/
section Amalgamation
variable {V V' V'' E κ : Type*}
/-- Push a `LoopedMultigraph V E` forward along a vertex map `φ : V → V'` mapping `G.verts` into
`verts' : Finset V'`, retaining the exact same edge-index set `G.edges`. -/
def mapVerts (G : LoopedMultigraph V E) (φ : V → V') (verts' : Finset V')
    (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') : LoopedMultigraph V' E where
  verts := verts'; edges := G.edges; endpts e := (G.endpts e).map φ
  card_endpts e he := by rw [Multiset.card_map]; exact G.card_endpts he
  endpts_subset_verts e he v' hv' := by
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hv'; exact hφ (G.endpts_subset_verts he hv)
  endpts_eq_zero_of_notMem e he := by rw [G.endpts_eq_zero_of_notMem he, Multiset.map_zero]
@[simp, grind =] lemma mapVerts_verts (G : LoopedMultigraph V E) (φ : V → V') (verts' : Finset V')
    (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') : (G.mapVerts φ verts' hφ).verts = verts' := rfl
@[simp, grind =] lemma mapVerts_edges (G : LoopedMultigraph V E) (φ : V → V') (verts' : Finset V')
    (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') : (G.mapVerts φ verts' hφ).edges = G.edges := rfl
@[simp, grind =] lemma mapVerts_endpts (G : LoopedMultigraph V E) (φ : V → V')
    (verts' : Finset V') (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') (e : E) :
    (G.mapVerts φ verts' hφ).endpts e = (G.endpts e).map φ := rfl
/-- `mapVerts` preserves the set of $1$-loops identically. -/
@[simp, grind =] theorem mapVerts_oneLoops (G : LoopedMultigraph V E) (φ : V → V')
    (verts' : Finset V') (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') :
    (G.mapVerts φ verts' hφ).oneLoops = G.oneLoops := by ext e; simp
/-- `mapVerts` preserves the set of $2$-edges identically. -/
@[simp, grind =] theorem mapVerts_twoEdges (G : LoopedMultigraph V E) (φ : V → V')
    (verts' : Finset V') (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') :
    (G.mapVerts φ verts' hφ).twoEdges = G.twoEdges := by ext e; simp
@[simp] theorem mapVerts_id (G : LoopedMultigraph V E) :
    G.mapVerts id G.verts (fun _ hv ↦ hv) = G :=
  LoopedMultigraph.ext rfl rfl (funext fun e ↦ Multiset.map_id (G.endpts e))
theorem mapVerts_mapVerts (G : LoopedMultigraph V E) (φ : V → V') (verts' : Finset V')
    (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') (ψ : V' → V'') (verts'' : Finset V'')
    (hψ : ∀ ⦃v'⦄, v' ∈ verts' → ψ v' ∈ verts'') :
    (G.mapVerts φ verts' hφ).mapVerts ψ verts'' hψ =
      G.mapVerts (ψ ∘ φ) verts'' (fun _ hv ↦ hψ (hφ hv)) :=
  LoopedMultigraph.ext rfl rfl (funext fun e ↦ Multiset.map_map ψ φ (G.endpts e))
/-- Vertex mapping commutes with taking color-induced spanning subgraphs. -/
theorem mapVerts_colorSubgraph (G : LoopedMultigraph V E) (φ : V → V') (verts' : Finset V')
    (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') (c : E → κ) (ℓ : κ) :
    (G.mapVerts φ verts' hφ).colorSubgraph c ℓ =
      (G.colorSubgraph c ℓ).mapVerts φ verts' (fun _ hv ↦ hφ hv) := by
  classical refine LoopedMultigraph.ext rfl (by ext e; simp) (funext fun e ↦ ?_)
  by_cases hc : c e = ℓ <;> simp [hc]
private lemma count_map_eq_sum_fiber [DecidableEq V] [DecidableEq V'] {S : Finset V}
    {m : Multiset V} (hsub : ∀ ⦃x⦄, x ∈ m → x ∈ S) (φ : V → V') (w : V') :
    (m.map φ).count w = ∑ v ∈ S.filter (fun v ↦ φ v = w), m.count v := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha : a ∈ S := hsub (Multiset.mem_cons_self a m)
    simp_rw [Multiset.map_cons, Multiset.count_cons,
      ih fun x hx ↦ hsub (Multiset.mem_cons_of_mem hx), sum_add_distrib,
      sum_ite_eq' (S.filter fun v ↦ φ v = w) a, mem_filter]
    by_cases hφa : φ a = w <;> simp [ha, hφa, Ne.symm]
/-- **Amalgamation degree formula.** Under `G.mapVerts φ verts' hφ`, the degree of `w` equals the
sum of `G.degree v` over the fiber `{v ∈ G.verts | φ v = w}`. -/
theorem mapVerts_degree [DecidableEq V'] (G : LoopedMultigraph V E) (φ : V → V')
    (verts' : Finset V') (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') (w : V') :
    (G.mapVerts φ verts' hφ).degree w =
      ∑ v ∈ G.verts.filter (fun v ↦ φ v = w), G.degree v := by
  classical
  rw [degree_eq_sum_count]; simp_rw [mapVerts_edges, mapVerts_endpts, degree_eq_sum_count]
  rw [sum_comm]
  exact sum_congr rfl fun e he ↦ count_map_eq_sum_fiber (G.endpts_subset_verts he) φ w
/-- **Amalgamation $1$-loop formula.** Under `G.mapVerts φ verts' hφ`, the $1$-loop multiplicity at
`w` equals the sum of `G.loopOneMult v` over the fiber `{v ∈ G.verts | φ v = w}`. -/
theorem mapVerts_loopOneMult [DecidableEq V'] (G : LoopedMultigraph V E) (φ : V → V')
    (verts' : Finset V') (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') (w : V') :
    (G.mapVerts φ verts' hφ).loopOneMult w =
      ∑ v ∈ G.verts.filter (fun v ↦ φ v = w), G.loopOneMult v := by
  classical
  simp_rw [loopOneMult_eq_card_filter, card_filter]; dsimp only [mapVerts_edges, mapVerts_endpts]
  refine (Finset.sum_comm.trans (sum_congr rfl fun e he ↦ ?_)).symm
  by_cases hc : (G.endpts e).card = 1
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc
    have ha_mem : a ∈ G.verts := G.endpts_subset_verts he (by simp [ha])
    simp_rw [ha, Multiset.map_singleton, Multiset.singleton_inj]
    rw [sum_ite_eq (G.verts.filter fun v ↦ φ v = w) a]
    by_cases hφa : φ a = w <;> simp [ha_mem, hφa]
  · have hno_lhs : (G.endpts e).map φ ≠ {w} := fun h ↦ hc (by
      have := congr_arg Multiset.card h; simpa using this)
    have hno_rhs (v : V) : G.endpts e ≠ {v} := fun h ↦ hc (by simp [h])
    simp [hno_lhs, hno_rhs]
/-- **Amalgamation cross-edge formula.** If `u ∈ G.verts` is the unique vertex of `G.verts` mapped
to `u'` (`φ u = u'`) and `w' ≠ u'`, then `(G.mapVerts φ verts' hφ).edgeMult u' w'` sums
`G.edgeMult u x` over `x ∈ G.verts` with `φ x = w'`. -/
theorem mapVerts_edgeMult_singleton_left [DecidableEq V'] (G : LoopedMultigraph V E)
    (φ : V → V') (verts' : Finset V') (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts')
    {u : V} {u' w' : V'} (hu : u ∈ G.verts) (hφu : φ u = u')
    (huniq : ∀ ⦃v⦄, v ∈ G.verts → φ v = u' → v = u) (hne : u' ≠ w') :
    (G.mapVerts φ verts' hφ).edgeMult u' w' =
      ∑ x ∈ G.verts.filter (fun x ↦ φ x = w'), G.edgeMult u x := by
  classical
  simp_rw [edgeMult_eq_card_filter, card_filter]; dsimp only [mapVerts_edges, mapVerts_endpts]
  refine (Finset.sum_comm.trans (sum_congr rfl fun e he ↦ ?_)).symm
  by_cases hc : (G.endpts e).card = 2
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
    have ha_mem : a ∈ G.verts := G.endpts_subset_verts he (by simp [hab])
    have hb_mem : b ∈ G.verts := G.endpts_subset_verts he (by simp [hab])
    simp_rw [hab]
    have hlhs : ((({a, b} : Multiset V).map φ) = {u', w'}) ↔
        (a = u ∧ φ b = w') ∨ (b = u ∧ φ a = w') := by
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      refine ⟨fun h ↦ ?_, ?_⟩
      · have hmem_u' : u' ∈ (φ a ::ₘ {φ b} : Multiset V') := by simp [h]
        rcases Multiset.mem_cons.mp hmem_u' with h1 | h2
        · obtain rfl : a = u := huniq ha_mem h1.symm
          rw [hφu, Multiset.cons_inj_right, Multiset.singleton_inj] at h; exact Or.inl ⟨rfl, h⟩
        · obtain rfl : b = u := huniq hb_mem (Multiset.mem_singleton.mp h2).symm
          rw [hφu, ← Multiset.insert_eq_cons, Multiset.pair_comm, Multiset.insert_eq_cons,
            Multiset.cons_inj_right, Multiset.singleton_inj] at h; exact Or.inr ⟨rfl, h⟩
      · rintro (⟨rfl, hbw⟩ | ⟨rfl, haw⟩)
        · rw [hφu, hbw]
        · rw [hφu, haw, ← Multiset.insert_eq_cons, Multiset.pair_comm, Multiset.insert_eq_cons]
    by_cases hau : a = u
    · subst hau; have hbu_not : ¬ (b = a ∧ φ a = w') := fun ⟨_, haw⟩ ↦ hne (hφu.symm.trans haw)
      have hlhs' : ((({a, b} : Multiset V).map φ) = {u', w'}) ↔ φ b = w' := by
        rw [hlhs]; simp [hbu_not]
      simp_rw [hlhs', pair_eq_pair_left_iff]; rw [sum_ite_eq (G.verts.filter fun x ↦ φ x = w') b]
      by_cases hbw : φ b = w' <;> simp [hb_mem, hbw]
    · by_cases hbu : b = u
      · subst hbu; have hau_not : ¬ (a = b ∧ φ b = w') := fun ⟨hab', _⟩ ↦ hau hab'
        have hlhs' : ((({a, b} : Multiset V).map φ) = {u', w'}) ↔ φ a = w' := by
          rw [hlhs]; simp [hau_not]
        simp_rw [hlhs', Multiset.pair_comm a b, pair_eq_pair_left_iff]
        rw [sum_ite_eq (G.verts.filter fun x ↦ φ x = w') a]
        by_cases haw : φ a = w' <;> simp [ha_mem, haw]
      · have hlhs_false : ¬ (({a, b} : Multiset V).map φ = {u', w'}) := by
          rw [hlhs]; simp [hau, hbu]
        have hrhs_false (x : V) : ¬ (a ::ₘ {b} : Multiset V) = u ::ₘ {x} := fun h ↦ by
          have hu_in : u ∈ (a ::ₘ {b} : Multiset V) := by simp [h]
          simp [Ne.symm hau, Ne.symm hbu] at hu_in
        have hsum0 : (∑ x ∈ G.verts.filter (fun x ↦ φ x = w'),
            if ({a, b} : Multiset V) = {u, x} then 1 else 0) = 0 :=
          sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ (hrhs_false x h).elim
        rw [hsum0]; exact (ite_eq_right_iff.mpr fun h ↦ (hlhs_false (by simpa using h)).elim).symm
  · have hno_lhs : ¬ (G.endpts e).map φ = {u', w'} := fun h ↦
      hc (by simpa using congr_arg Multiset.card h)
    have hno_rhs (x : V) : ¬ G.endpts e = u ::ₘ {x} := fun h ↦
      hc (by simpa using congr_arg Multiset.card h)
    have hsum0 : (∑ x ∈ G.verts.filter (fun x ↦ φ x = w'),
        if G.endpts e = {u, x} then 1 else 0) = 0 :=
      sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ (hno_rhs x h).elim
    rw [hsum0]; exact (ite_eq_right_iff.mpr fun h ↦ (hno_lhs (by simpa using h)).elim).symm
/-- **Amalgamation $2$-loop formula.** Twice `(G.mapVerts φ verts' hφ).loopTwoMult w` equals twice
the sum of `G.loopTwoMult x` over the fiber `A = {x ∈ G.verts | φ x = w}` plus the ordered link
sum $\sum_{x \in A} \sum_{y \in A \setminus \{x\}} \mathrm{mult}_G(xy)$. -/
theorem two_mul_mapVerts_loopTwoMult [DecidableEq V] [DecidableEq V']
    (G : LoopedMultigraph V E) (φ : V → V') (verts' : Finset V')
    (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') (w : V') :
    2 * (G.mapVerts φ verts' hφ).loopTwoMult w =
      2 * (∑ x ∈ G.verts.filter (fun x ↦ φ x = w), G.loopTwoMult x) +
        ∑ x ∈ G.verts.filter (fun x ↦ φ x = w),
          ∑ y ∈ (G.verts.filter (fun x ↦ φ x = w)).erase x, G.edgeMult x y := by
  set A : Finset V := G.verts.filter fun x ↦ φ x = w
  have hlhs : (G.mapVerts φ verts' hφ).loopTwoMult w =
      ∑ e ∈ G.edges, if (G.endpts e).map φ = {w, w} then 1 else 0 := by
    rw [loopTwoMult_eq_card_filter, mapVerts_edges, card_filter]; rfl
  rw [hlhs, mul_sum]; simp_rw [loopTwoMult_eq_card_filter, edgeMult_eq_card_filter, card_filter,
    mul_sum]; rw [sum_comm (s := A)]
  have hrhs_swap : (∑ x ∈ A, ∑ y ∈ A.erase x, ∑ e ∈ G.edges,
      if G.endpts e = {x, y} then (1 : ℕ) else 0) =
      ∑ e ∈ G.edges, ∑ x ∈ A, ∑ y ∈ A.erase x, if G.endpts e = {x, y} then 1 else 0 :=
    (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
  rw [hrhs_swap, ← sum_add_distrib]; refine sum_congr rfl fun e he ↦ ?_
  by_cases hc : (G.endpts e).card = 2
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
    have ha_v : a ∈ G.verts := G.endpts_subset_verts he (by simp [hab])
    have hb_v : b ∈ G.verts := G.endpts_subset_verts he (by simp [hab])
    simp_rw [hab]
    have hlhs_iff : ((({a, b} : Multiset V).map φ) = {w, w}) ↔ a ∈ A ∧ b ∈ A := by
      simp only [A, mem_filter, ha_v, hb_v, true_and, Multiset.insert_eq_cons,
        Multiset.map_cons, Multiset.map_singleton]
      refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
      · have h1 : φ a ∈ ({w, w} : Multiset V') := by
          rw [Multiset.insert_eq_cons, ← h]; exact Multiset.mem_cons_self _ _
        simpa using h1
      · have h2 : φ b ∈ ({w, w} : Multiset V') := by rw [Multiset.insert_eq_cons, ← h]; simp
        simpa using h2
    by_cases hA : a ∈ A ∧ b ∈ A
    · have hsubA : ∀ ⦃z⦄, z ∈ ({a, b} : Multiset V) → z ∈ A := fun z hz ↦ by
        rcases (by simpa using hz : z = a ∨ z = b) with rfl | rfl <;> [exact hA.1; exact hA.2]
      have htot := sum_count_eq_card (S := A) hsubA
      have hpt (x : V) : ({a, b} : Multiset V).count x =
          2 * (if ({a, b} : Multiset V) = {x, x} then 1 else 0) +
            ∑ y ∈ A.erase x, if ({a, b} : Multiset V) = {x, y} then 1 else 0 := by
        have hd := count_decomp_pointwise (S := A) (Or.inr (by simp)) hsubA x
        have hne1 : ¬ (a ::ₘ {b} : Multiset V) = {x} := fun h ↦ by
          have := congr_arg Multiset.card h; simp at this
        simp only [Multiset.insert_eq_cons, hne1, ↓reduceIte, zero_add] at hd
        simpa only [Multiset.insert_eq_cons] using hd
      simp_rw [hpt, sum_add_distrib] at htot
      simp only [hlhs_iff.mpr hA, ↓reduceIte, mul_one]; simpa using htot.symm
    · simp only [hlhs_iff, hA, ↓reduceIte, mul_zero]
      have h1 : (∑ x ∈ A, 2 * if ({a, b} : Multiset V) = {x, x} then 1 else 0) = 0 :=
        sum_eq_zero fun x hx ↦ by
          have hne : ¬ (a ::ₘ {b} : Multiset V) = x ::ₘ {x} := fun h ↦ hA ⟨by
            have : a ∈ (x ::ₘ {x} : Multiset V) := by simp [← h]
            simpa [show a = x by simpa using this] using hx, by
            have : b ∈ (x ::ₘ {x} : Multiset V) := by simp [← h]
            simpa [show b = x by simpa using this] using hx⟩
          simp [hne]
      have h2 : (∑ x ∈ A, ∑ y ∈ A.erase x, if ({a, b} : Multiset V) = {x, y} then 1 else 0) = 0 :=
        sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦ by
          have hyA : y ∈ A := (mem_erase.mp hy).2
          have hne : ¬ (a ::ₘ {b} : Multiset V) = x ::ₘ {y} := fun h ↦ hA ⟨by
            have : a ∈ (x ::ₘ {y} : Multiset V) := by simp [← h]
            rcases (by simpa using this : a = x ∨ a = y) with rfl | rfl <;> assumption, by
            have : b ∈ (x ::ₘ {y} : Multiset V) := by simp [← h]
            rcases (by simpa using this : b = x ∨ b = y) with rfl | rfl <;> assumption⟩
          simp [hne]
      rw [h1, h2]; rfl
  · have hno_lhs : ¬ (G.endpts e).map φ = w ::ₘ {w} := fun h ↦
      hc (by simpa using congr_arg Multiset.card h)
    have hno_1 (x : V) : ¬ G.endpts e = x ::ₘ {x} := fun h ↦
      hc (by simpa using congr_arg Multiset.card h)
    have hno_2 (x y : V) : ¬ G.endpts e = x ::ₘ {y} := fun h ↦
      hc (by simpa using congr_arg Multiset.card h)
    have hs1 : (∑ x ∈ A, 2 * if G.endpts e = {x, x} then 1 else 0) = 0 :=
      sum_eq_zero fun x _ ↦ by simp [hno_1 x]
    have hs2 : (∑ x ∈ A, ∑ y ∈ A.erase x, if G.endpts e = {x, y} then 1 else 0) = 0 :=
      sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ by simp [hno_2 x y]
    rw [hs1, hs2]; simp [hno_lhs]

private lemma filter_verts_eq_singleton_of_injOn [DecidableEq V'] (G : LoopedMultigraph V E)
    {φ : V → V'} (hinj : Set.InjOn φ G.verts) {v : V} (hv : v ∈ G.verts) :
    G.verts.filter (fun x ↦ φ x = φ v) = {v} := by
  ext x; simp only [mem_filter, mem_singleton]
  exact ⟨fun ⟨hx, heq⟩ ↦ hinj hx hv heq, fun h ↦ by subst h; exact ⟨hv, rfl⟩⟩
/-- Injective `mapVerts` preserves `degree` at every active vertex. -/
theorem mapVerts_degree_of_injOn (G : LoopedMultigraph V E) {φ : V → V'} {verts' : Finset V'}
    (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') (hinj : Set.InjOn φ G.verts)
    {v : V} (hv : v ∈ G.verts) : (G.mapVerts φ verts' hφ).degree (φ v) = G.degree v := by
  classical rw [mapVerts_degree, G.filter_verts_eq_singleton_of_injOn hinj hv, sum_singleton]
/-- Injective `mapVerts` preserves `loopOneMult` at every active vertex. -/
theorem mapVerts_loopOneMult_of_injOn (G : LoopedMultigraph V E) {φ : V → V'} {verts' : Finset V'}
    (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') (hinj : Set.InjOn φ G.verts)
    {v : V} (hv : v ∈ G.verts) :
    (G.mapVerts φ verts' hφ).loopOneMult (φ v) = G.loopOneMult v := by
  classical rw [mapVerts_loopOneMult, G.filter_verts_eq_singleton_of_injOn hinj hv, sum_singleton]
/-- Injective `mapVerts` preserves `loopTwoMult` at every active vertex. -/
theorem mapVerts_loopTwoMult_of_injOn (G : LoopedMultigraph V E) {φ : V → V'} {verts' : Finset V'}
    (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') (hinj : Set.InjOn φ G.verts)
    {v : V} (hv : v ∈ G.verts) : (G.mapVerts φ verts' hφ).loopTwoMult (φ v) = G.loopTwoMult v := by
  classical
  have h2 := G.two_mul_mapVerts_loopTwoMult φ verts' hφ (φ v)
  rw [G.filter_verts_eq_singleton_of_injOn hinj hv, sum_singleton, sum_singleton,
    erase_singleton, sum_empty, add_zero] at h2; omega
/-- Injective `mapVerts` preserves `edgeMult` between distinct active vertices. -/
theorem mapVerts_edgeMult_of_injOn (G : LoopedMultigraph V E) {φ : V → V'} {verts' : Finset V'}
    (hφ : ∀ ⦃v⦄, v ∈ G.verts → φ v ∈ verts') (hinj : Set.InjOn φ G.verts)
    {u w : V} (hu : u ∈ G.verts) (hw : w ∈ G.verts) (hne : u ≠ w) :
    (G.mapVerts φ verts' hφ).edgeMult (φ u) (φ w) = G.edgeMult u w := by
  classical
  rw [G.mapVerts_edgeMult_singleton_left φ verts' hφ hu rfl
    (fun x hx heq ↦ hinj hx hu heq) (fun heq ↦ hne (hinj hu hw heq)),
    G.filter_verts_eq_singleton_of_injOn hinj hw, sum_singleton]
/-- `F` is a $p$-detachment of `G` at `α ∈ G.verts` (`p ≥ 1`, splitting `α` into `Fin p` while
retaining `{u : V // u ∈ G.verts ∧ u ≠ α}`) if every vertex of `{u // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p`
is active in `F`, `F.edges = G.edges`, collapsing `Sum.inr _ ↦ α` with `Sum.inl u ↦ u.1` on every
endpoint multiset recovers `G.endpts`, `α ∈ G.verts`, `1 ≤ p`, and when `2 ≤ p` every split vertex
has zero $2$-loops. -/
def IsDetachmentAt (G : LoopedMultigraph V E) (α : V) (p : ℕ)
    (F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E) : Prop :=
  (∀ w, w ∈ F.verts) ∧ F.edges = G.edges ∧
    (∀ e, (F.endpts e).map (Sum.elim Subtype.val (fun _ : Fin p ↦ α)) = G.endpts e) ∧
    α ∈ G.verts ∧ 1 ≤ p ∧ (2 ≤ p → ∀ i : Fin p, F.loopTwoMult (.inr i) = 0)
lemma isDetachmentAt_def (G : LoopedMultigraph V E) (α : V) (p : ℕ)
    (F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E) :
    G.IsDetachmentAt α p F ↔ (∀ w, w ∈ F.verts) ∧ F.edges = G.edges ∧
      (∀ e, (F.endpts e).map (Sum.elim Subtype.val (fun _ : Fin p ↦ α)) = G.endpts e) ∧
      α ∈ G.verts ∧ 1 ≤ p ∧ (2 ≤ p → ∀ i : Fin p, F.loopTwoMult (.inr i) = 0) := Iff.rfl
@[grind =] lemma isDetachmentAt_iff (G : LoopedMultigraph V E) (α : V) (p : ℕ)
    (F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E) :
    G.IsDetachmentAt α p F ↔ (∀ w, w ∈ F.verts) ∧ F.edges = G.edges ∧
      (∀ e, (F.endpts e).map (Sum.elim Subtype.val (fun _ : Fin p ↦ α)) = G.endpts e) ∧
      α ∈ G.verts ∧ 1 ≤ p ∧ (2 ≤ p → ∀ i : Fin p, F.loopTwoMult (.inr i) = 0) := Iff.rfl
theorem IsDetachmentAt.alpha_mem {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) : α ∈ G.verts := hF.2.2.2.1
theorem IsDetachmentAt.one_le {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) : 1 ≤ p := hF.2.2.2.2.1
theorem IsDetachmentAt.loopTwoMult_inr_eq_zero {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) (hp : 2 ≤ p) (i : Fin p) : F.loopTwoMult (.inr i) = 0 :=
  hF.2.2.2.2.2 hp i
/-- Amalgamating a detachment `F` of `G` at `α ∈ G.verts` via `mapVerts` recovers `G`. -/
theorem IsDetachmentAt.mapVerts_eq {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) (hα : α ∈ G.verts) :
    F.mapVerts (Sum.elim Subtype.val (fun _ : Fin p ↦ α)) G.verts
      (fun w _ ↦ match w with | .inl u => u.property.1 | .inr _ => hα) = G :=
  LoopedMultigraph.ext rfl hF.2.1 (funext hF.2.2.1)
theorem IsDetachmentAt.edges_eq {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) : F.edges = G.edges := hF.2.1
theorem IsDetachmentAt.oneLoops_eq {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) : F.oneLoops = G.oneLoops := by ext e; simp [hF.2.1, ← hF.2.2.1 e]
theorem IsDetachmentAt.twoEdges_eq {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) : F.twoEdges = G.twoEdges := by ext e; simp [hF.2.1, ← hF.2.2.1 e]
/-- Detachment commutes with restricting to a color-induced spanning subgraph. -/
theorem IsDetachmentAt.colorSubgraph {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) (c : E → κ) (ℓ : κ) :
    (G.colorSubgraph c ℓ).IsDetachmentAt α p (F.colorSubgraph c ℓ) := by
  refine ⟨hF.1, by ext e; simp [hF.2.1], fun e ↦ ?_, hF.alpha_mem, hF.one_le, fun hp i ↦ ?_⟩
  · by_cases hc : c e = ℓ <;> simp [hc, hF.2.2.1 e]
  · classical
    change (LoopedMultigraph.colorSubgraph F c ℓ).loopTwoMult (.inr i) = 0
    have h0 := hF.loopTwoMult_inr_eq_zero hp i
    rw [loopTwoMult_eq_card_filter, card_eq_zero, filter_eq_empty_iff] at h0 ⊢
    intro e he hend; rw [colorSubgraph_edges, mem_filter] at he
    rw [colorSubgraph_endpts_of_eq he.2] at hend; exact h0 he.1 hend
private lemma filter_amalg_inl [DecidableEq V] {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) (u : {u : V // u ∈ G.verts ∧ u ≠ α}) :
    F.verts.filter (fun w ↦ Sum.elim Subtype.val (fun _ : Fin p ↦ α) w = u.val) = {.inl u} := by
  ext w; simp only [mem_filter, hF.1 w, true_and, mem_singleton]
  rcases w with v | i <;> [simp [Subtype.ext_iff]; simp [u.property.2.symm]]
/-- Detachment preserves vertex degree at every untouched vertex `u ≠ α`. -/
theorem IsDetachmentAt.degree_inl {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) (hα : α ∈ G.verts)
    (u : {u : V // u ∈ G.verts ∧ u ≠ α}) : F.degree (.inl u) = G.degree u.val := by
  classical
  have hm := congr_arg (fun H ↦ H.degree u.val) (hF.mapVerts_eq hα)
  rw [mapVerts_degree, filter_amalg_inl hF u, sum_singleton] at hm; exact hm
/-- Detachment preserves $1$-loop multiplicity at every untouched vertex `u ≠ α`. -/
theorem IsDetachmentAt.loopOneMult_inl {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) (hα : α ∈ G.verts)
    (u : {u : V // u ∈ G.verts ∧ u ≠ α}) : F.loopOneMult (.inl u) = G.loopOneMult u.val := by
  classical
  have hm := congr_arg (fun H ↦ H.loopOneMult u.val) (hF.mapVerts_eq hα)
  rw [mapVerts_loopOneMult, filter_amalg_inl hF u, sum_singleton] at hm; exact hm
/-- Detachment preserves $2$-loop multiplicity at every untouched vertex `u ≠ α`. -/
theorem IsDetachmentAt.loopTwoMult_inl {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) (hα : α ∈ G.verts)
    (u : {u : V // u ∈ G.verts ∧ u ≠ α}) : F.loopTwoMult (.inl u) = G.loopTwoMult u.val := by
  classical
  have hm := congr_arg (fun H ↦ 2 * H.loopTwoMult u.val) (hF.mapVerts_eq hα)
  rw [two_mul_mapVerts_loopTwoMult, filter_amalg_inl hF u, sum_singleton, sum_singleton,
    erase_singleton, sum_empty, add_zero] at hm; omega
/-- Detachment preserves `edgeMult` between untouched vertices `u, v ≠ α`. -/
theorem IsDetachmentAt.edgeMult_inl_inl {G : LoopedMultigraph V E} {α : V} {p : ℕ}
    {F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E}
    (hF : G.IsDetachmentAt α p F) (hα : α ∈ G.verts)
    (u v : {u : V // u ∈ G.verts ∧
      u ≠ α}) : F.edgeMult (.inl u) (.inl v) = G.edgeMult u.val v.val := by
  classical
  by_cases huv : u = v
  · subst huv; simp [hF.loopTwoMult_inl hα u]
  · have hne : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
    have hm := congr_arg (fun H ↦ H.edgeMult u.val v.val) (hF.mapVerts_eq hα)
    rw [F.mapVerts_edgeMult_singleton_left _ _ _ (u := .inl u) (u' := u.val) (w' := v.val)
      (hF.1 (.inl u)) rfl (fun w _ hw ↦ by
        have hmem : w ∈ F.verts.filter (fun w ↦ Sum.elim Subtype.val (fun _ : Fin p ↦ α) w =
          u.val) :=
          mem_filter.mpr ⟨hF.1 w, hw⟩
        rwa [filter_amalg_inl hF u, mem_singleton] at hmem) hne,
      filter_amalg_inl hF v, sum_singleton] at hm; exact hm
end Amalgamation
/-! ### 5. Bahmanian's fair colored multigraph detachment theorem -/
section BahmanianDetachment
@[instance_reducible]
private noncomputable def instFintypeRest {V E : Type*} (G : LoopedMultigraph V E) (α : V) :
    Fintype {u : V // u ∈ G.verts ∧ u ≠ α} := by
  classical
  exact Fintype.ofEquiv {x : V // x ∈ G.verts.erase α}
    { toFun := fun x ↦ ⟨x.val, (mem_erase.mp x.property).2, (mem_erase.mp x.property).1⟩
      invFun := fun u ↦ ⟨u.val, mem_erase.mpr ⟨u.property.2, u.property.1⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
private lemma exists_two_detachment_peel {V E κ : Type*} [Finite κ]
    (G : LoopedMultigraph V E) {α : V} (hα : α ∈ G.verts) (c : E → κ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ H : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Bool) E,
      (∀ w, w ∈ H.verts) ∧ H.edges = G.edges ∧
      (∀ e, (H.endpts e).map (Sum.elim Subtype.val (fun _ : Bool ↦ α)) = G.endpts e) ∧
      H.loopTwoMult (.inr true) = 0 ∧
      (∀ ℓ : κ, FloorRing.ApproxEq (((H.colorSubgraph c ℓ).degree (.inr true) : ℤ) : ℚ)
        (((G.colorSubgraph c ℓ).degree α : ℚ) / (p + 1 : ℕ))) ∧
      FloorRing.ApproxEq ((H.loopOneMult (.inr true) : ℤ) : ℚ)
        ((G.loopOneMult α : ℚ) / (p + 1 : ℕ)) ∧
      (∀ u : {u : V // u ∈ G.verts ∧ u ≠ α},
        FloorRing.ApproxEq ((H.edgeMult (.inr true) (.inl u) : ℤ) : ℚ)
          ((G.edgeMult α u.val : ℚ) / (p + 1 : ℕ))) ∧
      FloorRing.ApproxEq ((H.edgeMult (.inr true) (.inr false) : ℤ) : ℚ)
        ((2 * (G.loopTwoMult α : ℚ)) / (p + 1 : ℕ)) ∧
      (∀ ℓ : κ, (H.colorSubgraph c ℓ).degree (.inr true) +
        (H.colorSubgraph c ℓ).degree (.inr false) = (G.colorSubgraph c ℓ).degree α) ∧
      H.loopOneMult (.inr true) + H.loopOneMult (.inr false) = G.loopOneMult α ∧
      (∀ u : {u : V // u ∈ G.verts ∧ u ≠ α},
        H.edgeMult (.inr true) (.inl u) + H.edgeMult (.inr false) (.inl u) = G.edgeMult α u.val) ∧
      H.edgeMult (.inr true) (.inr false) + H.loopTwoMult (.inr false) = G.loopTwoMult α := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let Rest := {u : V // u ∈ G.verts ∧ u ≠ α}; let _ : Fintype Rest := instFintypeRest G α
  let τ := Unit ⊕ Rest ⊕ Unit; let S₀ : Set (τ × κ) := ((univ : Finset (τ × κ)) : Set (τ × κ))
  let targetEndpts : τ → Multiset V
    | .inl () => {α} | .inr (.inl u) => {α, u.val} | .inr (.inr ()) => {α, α}
  have htarget_inj : Function.Injective targetEndpts := by
    intro t₁ t₂ h; have hc := congr_arg Multiset.card h
    rcases t₁ with ⟨⟩ | u₁ | ⟨⟩ <;> rcases t₂ with ⟨⟩ | u₂ | ⟨⟩ <;>
      try (simp [targetEndpts] at hc; done)
    · rfl
    · simp only [targetEndpts, pair_eq_pair_left_iff] at h
      exact congr_arg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
    · simp only [targetEndpts, pair_eq_pair_left_iff] at h; exact (u₁.property.2 h).elim
    · simp only [targetEndpts, pair_eq_pair_left_iff] at h; exact (u₂.property.2 h.symm).elim
    · rfl
  let fiber (t : τ) (ℓ : κ) : Finset E :=
    G.edges.filter fun e ↦ c e = ℓ ∧ G.endpts e = targetEndpts t
  have hfib_disj : S₀.PairwiseDisjoint fun q ↦ fiber q.1 q.2 := by
    intro ⟨t₁, ℓ₁⟩ _ ⟨t₂, ℓ₂⟩ _ hne; refine disjoint_left.mpr fun e h1 h2 ↦ hne ?_
    obtain ⟨_, hc1, he1⟩ := mem_filter.mp h1; obtain ⟨_, hc2, he2⟩ := mem_filter.mp h2
    exact Prod.ext (htarget_inj (he1.symm.trans he2)) (hc1.symm.trans hc2)
  let U : Matrix τ κ ℕ := Matrix.of fun t ℓ ↦ (fiber t ℓ).card
  let A : Matrix τ κ ℚ := Matrix.of fun t ℓ ↦ match t with
    | .inl () => (U (.inl ()) ℓ : ℚ) / (p + 1 : ℕ)
    | .inr (.inl u) => (U (.inr (.inl u)) ℓ : ℚ) / (p + 1 : ℕ)
    | .inr (.inr ()) => (2 * (U (.inr (.inr ())) ℓ : ℚ)) / (p + 1 : ℕ)
  have hA0 (t : τ) (ℓ : κ) : 0 ≤ A t ℓ := by rcases t with ⟨⟩ | u | ⟨⟩ <;> dsimp [A] <;> positivity
  have hAU (t : τ) (ℓ : κ) : A t ℓ ≤ U t ℓ := by
    have hp1_ge_two : (2 : ℚ) ≤ ((p + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_le_succ hp
    have hp1_pos : (0 : ℚ) < ((p + 1 : ℕ) : ℚ) := by positivity
    have : (0 : ℚ) ≤ (U t ℓ : ℚ) := Nat.cast_nonneg _
    rcases t with ⟨⟩ | u | ⟨⟩ <;> dsimp [A] <;> rw [div_le_iff₀ hp1_pos] <;> nlinarith
  obtain ⟨B, hBU, _, hB_row, hB_col, _⟩ := Matrix.exists_nat_le_approxEq_row_col_sum A U hA0 hAU
  choose sel hsel_sub hsel_card using fun t ℓ ↦ exists_subset_card_eq (hBU t ℓ)
  have hsel_disj : S₀.PairwiseDisjoint fun q ↦ sel q.1 q.2 :=
    fun q₁ h₁ q₂ h₂ hne ↦ (hfib_disj h₁ h₂ hne).mono (hsel_sub q₁.1 q₁.2) (hsel_sub q₂.1 q₂.2)
  let Speel : Finset E := (univ : Finset (τ × κ)).biUnion fun q ↦ sel q.1 q.2
  have hSpeel_sub : Speel ⊆ G.edges := biUnion_subset.mpr fun q _ ↦
    (hsel_sub q.1 q.2).trans (filter_subset _ _)
  have hSpeel_alpha : ∀ ⦃e⦄, e ∈ Speel → α ∈ G.endpts e := fun e he ↦ by
    obtain ⟨⟨t, ℓ⟩, _, hmem⟩ := mem_biUnion.mp he
    rw [(mem_filter.mp (hsel_sub t ℓ hmem)).2.2]; rcases t with ⟨⟩ | u | ⟨⟩ <;> simp [targetEndpts]
  let liftDefault : V → Rest ⊕ Bool := fun v ↦
    if hv : v ∈ G.verts ∧ v ≠ α then .inl ⟨v, hv⟩ else .inr false
  let amalg₂ : Rest ⊕ Bool → V := Sum.elim Subtype.val (fun _ : Bool ↦ α)
  have hamalg_lift : ∀ ⦃v⦄, v ∈ G.verts → amalg₂ (liftDefault v) = v := fun v hv ↦ by
    by_cases hne : v ≠ α
    · simp [liftDefault, hv, hne, amalg₂]
    · have hva : v = α := not_ne_iff.mp hne; subst hva; simp [liftDefault, amalg₂]
  have hlift_ne_true (v : V) : liftDefault v ≠ .inr true := by
    dsimp [liftDefault]; split_ifs <;> simp
  have hcount_map_true (m : Multiset V) : (m.map liftDefault).count (.inr true) = 0 :=
    Multiset.count_eq_zero.mpr fun hm ↦ by
      obtain ⟨v, _, hv⟩ := Multiset.mem_map.mp hm; exact hlift_ne_true v hv
  let H : LoopedMultigraph (Rest ⊕ Bool) E :=
    { verts := univ, edges := G.edges
      endpts := fun e ↦ if e ∈ Speel then .inr true ::ₘ ((G.endpts e).erase α).map liftDefault
        else (G.endpts e).map liftDefault
      card_endpts := fun e he ↦ by
        by_cases hs : e ∈ Speel
        · simp only [hs, ↓reduceIte, Multiset.card_cons, Multiset.card_map]
          have hcard : ((G.endpts e).erase α).card + 1 = (G.endpts e).card := by
            simpa using congr_arg Multiset.card (Multiset.cons_erase (hSpeel_alpha hs))
          rw [hcard]; exact G.card_endpts he
        · simp only [hs, ↓reduceIte, Multiset.card_map]; exact G.card_endpts he
      endpts_subset_verts := fun _ _ _ _ ↦ mem_univ _
      endpts_eq_zero_of_notMem := fun e he ↦ by
        have hns : e ∉ Speel := fun hs ↦ he (hSpeel_sub hs)
        simp [hns, G.endpts_eq_zero_of_notMem he] }
  have hH_end_map (e : E) : (H.endpts e).map amalg₂ = G.endpts e := by
    by_cases he : e ∈ G.edges
    · have hid : ∀ ⦃m : Multiset V⦄, (∀ ⦃v⦄, v ∈ m → v ∈ G.verts) →
          (m.map liftDefault).map amalg₂ = m := fun m hm ↦ by
        rw [Multiset.map_map]
        exact (Multiset.map_congr rfl fun v hv ↦ hamalg_lift (hm hv)).trans (Multiset.map_id m)
      by_cases hs : e ∈ Speel
      · have hsub_er : ∀ ⦃v⦄, v ∈ (G.endpts e).erase α → v ∈ G.verts :=
          fun v hv ↦ G.endpts_subset_verts he (Multiset.mem_of_mem_erase hv)
        have hdef : H.endpts e = .inr true ::ₘ ((G.endpts e).erase α).map liftDefault := by
          simp [H, hs]
        rw [hdef, Multiset.map_cons, Multiset.map_map]
        have hid_er : (((G.endpts e).erase α).map (amalg₂ ∘ liftDefault)) = (G.endpts e).erase α :=
          (Multiset.map_congr rfl fun v hv ↦ hamalg_lift (hsub_er hv)).trans (Multiset.map_id _)
        change amalg₂ (.inr true) ::ₘ (((G.endpts e).erase α).map (amalg₂ ∘ liftDefault)) = _
        rw [hid_er]; exact Multiset.cons_erase (hSpeel_alpha hs)
      · rw [show H.endpts e = (G.endpts e).map liftDefault by simp [H, hs]]
        exact hid (G.endpts_subset_verts he)
    · have hns : e ∉ Speel := fun hs ↦ he (hSpeel_sub hs)
      rw [show H.endpts e = (G.endpts e).map liftDefault by simp [H, hns],
        G.endpts_eq_zero_of_notMem he, Multiset.map_zero, Multiset.map_zero]
  have hH_map_eq : H.mapVerts amalg₂ G.verts
      (fun w _ ↦ match w with | .inl u => u.property.1 | .inr _ => hα) = G :=
    LoopedMultigraph.ext rfl rfl (funext hH_end_map)
  have hcount_true (e : E) : (H.endpts e).count (.inr true) = if e ∈ Speel then 1 else 0 := by
    change (if e ∈ Speel then .inr true ::ₘ ((G.endpts e).erase α).map liftDefault
      else (G.endpts e).map liftDefault).count (.inr true) = _
    by_cases hs : e ∈ Speel <;> simp [hs, hcount_map_true]
  have hH_loop2_true : H.loopTwoMult (.inr true) = 0 := by
    rw [loopTwoMult_eq_card_filter, card_eq_zero, filter_eq_empty_iff]; intro e _ hend
    have h2 : (H.endpts e).count (.inr true) = 2 := by rw [hend]; simp
    have hle : (H.endpts e).count (.inr true) ≤ 1 := by rw [hcount_true]; split_ifs <;> omega
    omega
  let peelPartner : τ → Multiset (Rest ⊕ Bool)
    | .inl () => {.inr true} | .inr (.inl u) => {.inr true, .inl u}
    | .inr (.inr ()) => {.inr true, .inr false}
  have hpartner_inj : Function.Injective peelPartner := by
    intro t₁ t₂ h; have hc := congr_arg Multiset.card h
    rcases t₁ with ⟨⟩ | u₁ | ⟨⟩ <;> rcases t₂ with ⟨⟩ | u₂ | ⟨⟩ <;>
      try (simp [peelPartner] at hc; done)
    · rfl
    · simp only [peelPartner, pair_eq_pair_left_iff, Sum.inl.injEq] at h
      exact congr_arg (Sum.inr ∘ Sum.inl) h
    · simp [peelPartner] at h
    · simp [peelPartner] at h
    · rfl
  have hend_of_mem_sel {t : τ} {ℓ : κ} {e : E} (hm : e ∈ sel t ℓ) : H.endpts e = peelPartner t := by
    have hs : e ∈ Speel := mem_biUnion.mpr ⟨(t, ℓ), mem_univ _, hm⟩
    have htar := (mem_filter.mp (hsel_sub t ℓ hm)).2.2
    change (if e ∈ Speel then .inr true ::ₘ ((G.endpts e).erase α).map liftDefault
      else _) = peelPartner t
    simp only [hs, ↓reduceIte, htar]; rcases t with ⟨⟩ | u | ⟨⟩
    · simp [targetEndpts, peelPartner]
    · simp [targetEndpts, peelPartner, liftDefault, u.property.1, u.property.2]
    · simp [targetEndpts, peelPartner, liftDefault]
  have hfilter_partner (t : τ) : (H.edges.filter fun e ↦ H.endpts e = peelPartner t) =
      (univ : Finset κ).biUnion (fun ℓ ↦ sel t ℓ) := by
    ext e; simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨_, hend⟩ ↦ ?_, fun ⟨ℓ, hm⟩ ↦ ⟨(mem_filter.mp (hsel_sub t ℓ hm)).1,
      hend_of_mem_sel hm⟩⟩
    have hpos : 0 < (H.endpts e).count (.inr true) := by
      rw [hend]; rcases t with ⟨⟩ | u | ⟨⟩ <;> simp [peelPartner]
    have hs : e ∈ Speel := by by_contra hns; rw [hcount_true] at hpos; simp [hns] at hpos
    obtain ⟨⟨t', ℓ⟩, _, hm⟩ := mem_biUnion.mp hs
    exact ⟨ℓ, hpartner_inj ((hend_of_mem_sel hm).symm.trans hend) ▸ hm⟩
  have hcard_partner (t : τ) :
      (H.edges.filter fun e ↦ H.endpts e = peelPartner t).card = ∑ ℓ : κ, B t ℓ := by
    rw [hfilter_partner t, card_biUnion (fun ℓ₁ _ ℓ₂ _ hne ↦
      hsel_disj (mem_univ (t, ℓ₁)) (mem_univ (t, ℓ₂)) (fun h ↦ hne (Prod.ext_iff.mp h).2))]
    exact sum_congr rfl fun ℓ _ ↦ hsel_card t ℓ
  have hU_row_eq (t : τ) : ∑ ℓ : κ, U t ℓ =
      (G.edges.filter fun e ↦ G.endpts e = targetEndpts t).card := by
    simp only [U, Matrix.of_apply, fiber, card_filter]
    have hsplit (ℓ : κ) : (∑ e ∈ G.edges, if c e = ℓ ∧ G.endpts e = targetEndpts t then 1 else 0) =
        ∑ e ∈ G.edges.filter (fun e ↦ c e = ℓ), if G.endpts e = targetEndpts t then 1 else 0 := by
      rw [sum_filter]; refine sum_congr rfl fun e _ ↦ ?_
      by_cases hc : c e = ℓ <;> by_cases he : G.endpts e = targetEndpts t <;> simp [hc, he]
    simp_rw [hsplit]
    exact sum_over_colors_filter G.edges c fun e ↦ if G.endpts e = targetEndpts t then 1 else 0
  have hU_row_1 : ∑ ℓ : κ, U (.inl ()) ℓ = G.loopOneMult α :=
    (hU_row_eq (.inl ())).trans (loopOneMult_eq_card_filter _ _).symm
  have hU_row_u (u : Rest) : ∑ ℓ : κ, U (.inr (.inl u)) ℓ = G.edgeMult α u.val :=
    (hU_row_eq (.inr (.inl u))).trans (edgeMult_eq_card_filter _ _ _).symm
  have hU_row_2 : ∑ ℓ : κ, U (.inr (.inr ())) ℓ = G.loopTwoMult α :=
    (hU_row_eq (.inr (.inr ()))).trans (loopTwoMult_eq_card_filter _ _).symm
  have hdeg_true (ℓ : κ) : (H.colorSubgraph c ℓ).degree (.inr true) = ∑ t : τ, B t ℓ := by
    rw [colorSubgraph_degree_eq]
    have h1 : (∑ e ∈ H.edges.filter (fun e ↦ c e = ℓ), (H.endpts e).count (.inr true)) =
        ((Speel.filter fun e ↦ c e = ℓ)).card := by
      simp_rw [hcount_true, card_filter]
      change (∑ e ∈ G.edges.filter (fun e ↦ c e = ℓ), if e ∈ Speel then 1 else 0) =
        ∑ e ∈ Speel, if c e = ℓ then 1 else 0
      rw [sum_filter]
      have hite (e : E) : (if c e = ℓ then if e ∈ Speel then 1 else 0 else 0) =
          if e ∈ Speel then if c e = ℓ then 1 else 0 else 0 := by
        by_cases h1 : c e = ℓ <;> by_cases h2 : e ∈ Speel <;> simp [h1, h2]
      simp_rw [hite]; refine (sum_subset (f := fun e ↦
        if e ∈ Speel then if c e = ℓ then 1 else 0 else 0)
        hSpeel_sub fun e _ hns ↦ by simp [hns]).symm.trans (sum_congr rfl fun e he ↦ by simp [he])
    have h2 : (Speel.filter fun e ↦ c e = ℓ) = (univ : Finset τ).biUnion (fun t ↦ sel t ℓ) := by
      ext e; simp only [Speel, mem_filter, mem_biUnion, mem_univ, true_and]
      refine ⟨fun ⟨⟨⟨t, ℓ'⟩, hm⟩, hc⟩ ↦ ?_, fun ⟨t, hm⟩ ↦
        ⟨⟨(t, ℓ), hm⟩, (mem_filter.mp (hsel_sub t ℓ hm)).2.1⟩⟩
      have hℓ : ℓ' = ℓ := (mem_filter.mp (hsel_sub t ℓ' hm)).2.1.symm.trans hc
      subst hℓ; exact ⟨t, hm⟩
    rw [h1, h2, card_biUnion (fun t₁ _ t₂ _ hne ↦
      hsel_disj (mem_univ (t₁, ℓ)) (mem_univ (t₂, ℓ)) (fun h ↦ hne (Prod.ext_iff.mp h).1))]
    exact sum_congr rfl fun t _ ↦ hsel_card t ℓ
  have hU_col (ℓ : κ) : U (.inl ()) ℓ + (∑ u : Rest, U (.inr (.inl u)) ℓ) +
      2 * U (.inr (.inr ())) ℓ = (G.colorSubgraph c ℓ).degree α := by
    rw [(G.colorSubgraph c ℓ).degree_eq α, colorSubgraph_verts]
    have hcard_t {m : Multiset V} (ht : τ) (hm : targetEndpts ht = m) : U ht ℓ =
        ((G.colorSubgraph c ℓ).edges.filter fun e ↦
          (G.colorSubgraph c ℓ).endpts e = m).card := by
      rw [colorSubgraph_edges]; dsimp [U, fiber]; congr 1; ext e; simp only [mem_filter]
      refine ⟨fun ⟨he, hc, h⟩ ↦ ⟨⟨he, hc⟩, ?_⟩, fun ⟨⟨he, hc⟩, h⟩ ↦ ⟨he, hc, ?_⟩⟩
      · rw [colorSubgraph_endpts_of_eq hc]; exact h.trans hm
      · rw [colorSubgraph_endpts_of_eq hc] at h; exact h.trans hm.symm
    have hc1 : U (.inl ()) ℓ = (G.colorSubgraph c ℓ).loopOneMult α :=
      (hcard_t (.inl ()) rfl).trans (loopOneMult_eq_card_filter _ _).symm
    have hc2 : U (.inr (.inr ())) ℓ = (G.colorSubgraph c ℓ).loopTwoMult α :=
      (hcard_t (.inr (.inr ())) rfl).trans (loopTwoMult_eq_card_filter _ _).symm
    have hcu (u : Rest) : U (.inr (.inl u)) ℓ = (G.colorSubgraph c ℓ).edgeMult α u.val :=
      (hcard_t (.inr (.inl u)) rfl).trans (edgeMult_eq_card_filter _ _ _).symm
    have hrest_sum : (∑ u : Rest, (G.colorSubgraph c ℓ).edgeMult α u.val) =
        ∑ x ∈ G.verts.erase α, (G.colorSubgraph c ℓ).edgeMult α x := by
      let eR : Rest ≃ {x // x ∈ G.verts.erase α} :=
        { toFun := fun u ↦ ⟨u.val, mem_erase.mpr ⟨u.property.2, u.property.1⟩⟩
          invFun := fun x ↦ ⟨x.val, ⟨(mem_erase.mp x.property).2, (mem_erase.mp x.property).1⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Fintype.sum_equiv eR (fun u : Rest ↦ (G.colorSubgraph c ℓ).edgeMult α u.val)
        (fun x : {x // x ∈ G.verts.erase α} ↦ (G.colorSubgraph c ℓ).edgeMult α x.val)
        (fun _ ↦ rfl)).trans (Finset.sum_coe_sort (G.verts.erase α) _)
    rw [hc1, hc2, ← hrest_sum]; simp_rw [hcu]
    rw [add_assoc, add_comm (∑ x : Rest, (G.colorSubgraph c ℓ).edgeMult α x.val) _, ← add_assoc]
  have hfib_alpha : H.verts.filter (fun w ↦ amalg₂ w = α) = {.inr true, .inr false} := by
    ext w; simp only [H, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rcases w with u | b <;> [simp [amalg₂, u.property.2]; cases b <;> simp [amalg₂]]
  have hpair_sum (f : Rest ⊕ Bool → ℕ) :
      ∑ w ∈ ({.inr true, .inr false} : Finset (Rest ⊕ Bool)), f w =
        f (.inr true) + f (.inr false) := sum_pair (by simp)
  refine ⟨H, fun _ ↦ mem_univ _, rfl, hH_end_map, hH_loop2_true, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ; have hcol := hB_col ℓ
    have hsumA : ∑ t : τ, A t ℓ = ((G.colorSubgraph c ℓ).degree α : ℚ) / (p + 1 : ℕ) := by
      simp only [τ, Fintype.sum_sum_type, Fintype.sum_unique, A, Matrix.of_apply, div_eq_mul_inv,
        ← sum_mul]
      have hU_eq : (U (.inl ()) ℓ : ℚ) + ((U (.inr (.inr ())) ℓ : ℚ) * 2 +
          ∑ x : Rest, (U (.inr (.inl x)) ℓ : ℚ)) = ((G.colorSubgraph c ℓ).degree α : ℚ) := by
        exact_mod_cast (by have := hU_col ℓ; omega :
          U (.inl ()) ℓ + (U (.inr (.inr ())) ℓ * 2 + ∑ x : Rest, U (.inr (.inl x)) ℓ) =
            (G.colorSubgraph c ℓ).degree α)
      have hl : (U (.inl ()) ℓ : ℚ) * ((p + 1 : ℕ) : ℚ)⁻¹ +
          ((∑ x : Rest, (U (.inr (.inl x)) ℓ : ℚ)) * ((p + 1 : ℕ) : ℚ)⁻¹ +
            2 * (U (.inr (.inr ())) ℓ : ℚ) * ((p + 1 : ℕ) : ℚ)⁻¹) =
          ((U (.inl ()) ℓ : ℚ) + ((U (.inr (.inr ())) ℓ : ℚ) * 2 +
            ∑ x : Rest, (U (.inr (.inl x)) ℓ : ℚ))) * ((p + 1 : ℕ) : ℚ)⁻¹ := by ring
      rw [hl, hU_eq]
    rw [hsumA, ← Nat.cast_sum, ← hdeg_true ℓ, ← Int.cast_natCast] at hcol; exact hcol
  · have hrow := hB_row (.inl ())
    have hsumA : ∑ ℓ : κ, A (.inl ()) ℓ = (G.loopOneMult α : ℚ) / (p + 1 : ℕ) := by
      simp only [A, Matrix.of_apply, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, hU_row_1]
    have hloop1 : H.loopOneMult (.inr true) = ∑ ℓ : κ, B (.inl ()) ℓ := by
      rw [loopOneMult_eq_card_filter]; exact hcard_partner (.inl ())
    rw [hsumA, ← Nat.cast_sum, ← hloop1, ← Int.cast_natCast] at hrow; exact hrow
  · intro u; have hrow := hB_row (.inr (.inl u))
    have hsumA : ∑ ℓ : κ, A (.inr (.inl u)) ℓ = (G.edgeMult α u.val : ℚ) / (p + 1 : ℕ) := by
      simp only [A, Matrix.of_apply, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, hU_row_u u]
    have hedge : H.edgeMult (.inr true) (.inl u) = ∑ ℓ : κ, B (.inr (.inl u)) ℓ := by
      rw [edgeMult_eq_card_filter]; exact hcard_partner (.inr (.inl u))
    rw [hsumA, ← Nat.cast_sum, ← hedge, ← Int.cast_natCast] at hrow; exact hrow
  · have hrow := hB_row (.inr (.inr ()))
    have hsumA : ∑ ℓ : κ, A (.inr (.inr ())) ℓ = (2 * (G.loopTwoMult α : ℚ)) / (p + 1 : ℕ) := by
      simp only [A, Matrix.of_apply, div_eq_mul_inv, ← sum_mul, ← mul_sum, ← Nat.cast_sum, hU_row_2]
    have hedge2 : H.edgeMult (.inr true) (.inr false) = ∑ ℓ : κ, B (.inr (.inr ())) ℓ := by
      rw [edgeMult_eq_card_filter]; exact hcard_partner (.inr (.inr ()))
    rw [hsumA, ← Nat.cast_sum, ← hedge2, ← Int.cast_natCast] at hrow; exact hrow
  · intro ℓ; have hm := congr_arg (fun K ↦ (K.colorSubgraph c ℓ).degree α) hH_map_eq
    rw [mapVerts_colorSubgraph, mapVerts_degree, colorSubgraph_verts] at hm
    change ∑ w ∈ H.verts.filter (fun w ↦ amalg₂ w = α), (H.colorSubgraph c ℓ).degree w =
      (G.colorSubgraph c ℓ).degree α at hm
    rwa [hfib_alpha, hpair_sum] at hm
  · have hm := congr_arg (fun K ↦ K.loopOneMult α) hH_map_eq
    rw [mapVerts_loopOneMult] at hm
    change ∑ w ∈ H.verts.filter (fun w ↦ amalg₂ w = α), H.loopOneMult w = G.loopOneMult α at hm
    rwa [hfib_alpha, hpair_sum] at hm
  · intro u; have hm := congr_arg (fun K ↦ K.edgeMult u.val α) hH_map_eq
    let amalgProof : ∀ ⦃w : Rest ⊕ Bool⦄, w ∈ H.verts → amalg₂ w ∈ G.verts :=
      fun w _ ↦ match w with | .inl v => v.property.1 | .inr _ => hα
    have hmap_e : (H.mapVerts amalg₂ G.verts amalgProof).edgeMult u.val α =
        ∑ w ∈ H.verts.filter (fun w ↦ amalg₂ w = α), H.edgeMult (.inl u) w :=
      H.mapVerts_edgeMult_singleton_left amalg₂ G.verts amalgProof
        (u := (.inl u : Rest ⊕ Bool)) (u' := u.val) (w' := α) (mem_univ (Sum.inl u)) rfl
        (fun w _ hw ↦ by
          rcases w with v | b; · exact congr_arg Sum.inl (Subtype.ext hw)
          · exact (u.property.2 hw.symm).elim) u.property.2
    change (H.mapVerts amalg₂ G.verts amalgProof).edgeMult u.val α = G.edgeMult u.val α at hm
    rw [hmap_e] at hm; rwa [hfib_alpha, hpair_sum, H.edgeMult_comm (.inl u) (.inr true),
      H.edgeMult_comm (.inl u) (.inr false), G.edgeMult_comm u.val α] at hm
  · have hm := congr_arg (fun K ↦ 2 * K.loopTwoMult α) hH_map_eq
    rw [two_mul_mapVerts_loopTwoMult] at hm
    change 2 * (∑ w ∈ H.verts.filter (fun w ↦ amalg₂ w = α), H.loopTwoMult w) +
      ∑ x ∈ H.verts.filter (fun w ↦ amalg₂ w = α),
        ∑ y ∈ (H.verts.filter (fun w ↦ amalg₂ w = α)).erase x, H.edgeMult x y =
      2 * G.loopTwoMult α at hm
    rw [hfib_alpha, hpair_sum, hpair_sum] at hm
    have her_t : ({.inr true, .inr false} : Finset (Rest ⊕ Bool)).erase (.inr true) =
        {.inr false} := by ext x; rcases x with u | b <;> simp
    have her_f : ({.inr true, .inr false} : Finset (Rest ⊕ Bool)).erase (.inr false) =
        {.inr true} := by ext x; rcases x with u | b <;> simp
    rw [her_t, her_f, sum_singleton, sum_singleton, hH_loop2_true, zero_add,
      H.edgeMult_comm (.inr false) (.inr true)] at hm; omega

private lemma peel_step_of_sum_eq {p : ℕ} (hp : 0 < p) {D d₀ d₁ x : ℕ}
    (hd₀ : FloorRing.ApproxEq ((d₀ : ℤ) : ℚ) ((D : ℚ) / (p + 1 : ℕ)))
    (hx : FloorRing.ApproxEq ((x : ℤ) : ℚ) ((d₁ : ℚ) / (p : ℕ))) (hsum : d₀ + d₁ = D) :
    FloorRing.ApproxEq ((x : ℤ) : ℚ) ((D : ℚ) / (p + 1 : ℕ)) := by
  have hsub : (d₁ : ℤ) = (D : ℤ) - (d₀ : ℤ) := eq_sub_of_add_eq' (by exact_mod_cast hsum)
  have hx' : FloorRing.ApproxEq ((x : ℤ) : ℚ) ((((D : ℤ) - (d₀ : ℤ) : ℤ) : ℚ) / (p : ℕ)) := by
    simpa [← hsub] using hx
  exact FloorRing.approxEq_peel_step hp hd₀ hx'
/-- **Bahmanian's fair colored multigraph detachment theorem** (over `ℚ`).
For any finite looped multigraph `G`, vertex `α ∈ G.verts`, finite color type `[Finite κ]`,
edge-coloring `c : E → κ`, and `p ≥ 1`, there exists a $p$-detachment `F` of `G` at `α` (with zero
$2$-loops on the split vertices when `2 ≤ p`) such that color degrees, $1$-loop multiplicities,
external link multiplicities, and internal split-pair link multiplicities are all nearly equal to
their exact fair averages. -/
theorem exists_detachment_approxEq {V E κ : Type*} [Finite κ]
    (G : LoopedMultigraph V E) {α : V} (hα : α ∈ G.verts) (c : E → κ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E,
      G.IsDetachmentAt α p F ∧ (2 ≤ p → ∀ i : Fin p, F.loopTwoMult (.inr i) = 0) ∧
      (∀ (i : Fin p) (ℓ : κ), FloorRing.ApproxEq (((F.colorSubgraph c ℓ).degree (.inr i) : ℤ) : ℚ)
        (((G.colorSubgraph c ℓ).degree α : ℚ) / (p : ℕ))) ∧
      (∀ i : Fin p,
        FloorRing.ApproxEq ((F.loopOneMult (.inr i) : ℤ) : ℚ) ((G.loopOneMult α : ℚ) / (p : ℕ))) ∧
      (∀ (i : Fin p) (u : {u : V // u ∈ G.verts ∧ u ≠ α}),
        FloorRing.ApproxEq ((F.edgeMult (.inr i) (.inl u) : ℤ) : ℚ)
          ((G.edgeMult α u.val : ℚ) / (p : ℕ))) ∧
      (∀ i j : Fin p, i ≠ j → FloorRing.ApproxEq ((F.edgeMult (.inr i) (.inr j) : ℤ) : ℚ)
        ((G.loopTwoMult α : ℚ) / (Nat.choose p 2 : ℕ))) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  clear hp; induction k generalizing V G α with
  | zero =>
    classical
    let Rest := {u : V // u ∈ G.verts ∧ u ≠ α}; let _ : Fintype Rest := instFintypeRest G α
    let liftOne : V → Rest ⊕ Fin 1 := fun v ↦
      if hv : v ∈ G.verts ∧ v ≠ α then .inl ⟨v, hv⟩ else .inr 0
    have hlift_inl {v : V} (hv : v ∈ G.verts) (hne : v ≠ α) : liftOne v = .inl ⟨v, ⟨hv, hne⟩⟩ := by
      dsimp [liftOne]; split_ifs with h
      · rfl
      · exact (h ⟨hv, hne⟩).elim
    have hinj : Set.InjOn liftOne G.verts := by
      intro x hx y hy hxy; by_cases hxa : x = α <;> by_cases hya : y = α
      · exact hxa.trans hya.symm
      · have h1 : liftOne x = .inr 0 := dite_eq_right_iff.mpr fun h ↦ (h.2 hxa).elim
        rw [h1, hlift_inl hy hya] at hxy; cases hxy
      · have h2 : liftOne y = .inr 0 := dite_eq_right_iff.mpr fun h ↦ (h.2 hya).elim
        rw [hlift_inl hx hxa, h2] at hxy; cases hxy
      · rw [hlift_inl hx hxa, hlift_inl hy hya] at hxy
        exact congr_arg Subtype.val (Sum.inl.inj hxy)
    let F := G.mapVerts liftOne univ (fun _ _ ↦ mem_univ _)
    have hα_lift : liftOne α = .inr 0 := by simp [liftOne]
    have hdet : G.IsDetachmentAt α 1 F := by
      refine ⟨fun _ ↦ mem_univ _, rfl, fun e ↦ ?_, hα, le_rfl, fun h ↦ by omega⟩
      by_cases he : e ∈ G.edges
      · dsimp [F]; rw [Multiset.map_map]
        refine (Multiset.map_congr rfl fun v hv ↦ ?_).trans (Multiset.map_id _)
        have hvv : v ∈ G.verts := G.endpts_subset_verts he hv; by_cases hne : v ≠ α
        · simp [liftOne, hvv, hne]
        · have hva : v = α := not_ne_iff.mp hne; subst hva; simp [liftOne]
      · dsimp [F]; simp [G.endpts_eq_zero_of_notMem he]
    refine ⟨F, hdet, hdet.loopTwoMult_inr_eq_zero, fun i ℓ ↦ ?_, fun i ↦ ?_, fun i u ↦ ?_,
      fun i j hij ↦ (hij (Fin.eq_zero i ▸ (Fin.eq_zero j).symm)).elim⟩
    · rw [Fin.eq_zero i, ← hα_lift]
      have hd : (F.colorSubgraph c ℓ).degree (liftOne α) = (G.colorSubgraph c ℓ).degree α := by
        dsimp [F]; rw [mapVerts_colorSubgraph]
        exact (G.colorSubgraph c ℓ).mapVerts_degree_of_injOn _ hinj hα
      rw [hd]; simp
    · rw [Fin.eq_zero i, ← hα_lift, G.mapVerts_loopOneMult_of_injOn _ hinj hα]; simp
    · have hu_lift : liftOne u.val = .inl u := by simp [liftOne, u.property.1, u.property.2]
      rw [Fin.eq_zero i, ← hα_lift, ← hu_lift,
        G.mapVerts_edgeMult_of_injOn _ hinj hα u.property.1 u.property.2.symm]; simp
  | succ m ih =>
    classical
    set p' : ℕ := m + 1; have hp'_pos : 0 < p' := Nat.succ_pos m
    let Rest := {u : V // u ∈ G.verts ∧ u ≠ α}; let _ : Fintype Rest := instFintypeRest G α
    obtain ⟨H, hH_verts, hH_edges, hH_endpts, hH_loop2_t, hH_deg_t, hH_l1_t, hH_eu_t, hH_etf,
      hH_deg_sum, hH_l1_sum, hH_eu_sum, hH_l2_sum⟩ :=
      exists_two_detachment_peel G hα c (Nat.succ_le_succ (Nat.zero_le m))
    obtain ⟨F₀, hF₀_det, hF₀_l2, hF₀_deg, hF₀_l1, hF₀_eu, hF₀_pair⟩ := ih H (hH_verts (.inr false))
    let WSub := {w : Rest ⊕ Bool // w ∈ H.verts ∧ w ≠ .inr false}
    let W₀ := WSub ⊕ Fin p'
    let trueSub : WSub := ⟨.inr true, hH_verts _, by simp⟩
    let inlSub (u : Rest) : WSub := ⟨.inl u, hH_verts _, by simp⟩
    let eSplit : W₀ ≃ Rest ⊕ Fin (p' + 1) :=
      { toFun := fun
          | .inl ⟨.inl u, _⟩ => .inl u | .inl ⟨.inr true, _⟩ => .inr (Fin.last p')
          | .inl ⟨.inr false, h⟩ => (h.2 rfl).elim | .inr i => .inr i.castSucc
        invFun := fun
          | .inl u => .inl (inlSub u)
          | .inr k => Fin.lastCases (.inl trueSub) (fun i ↦ .inr i) k
        left_inv := fun w ↦ by rcases w with ⟨u | b, hw⟩ | i <;>
          [rfl; (cases b <;> [exact (hw.2 rfl).elim; simp [trueSub]]); simp]
        right_inv := fun z ↦ by rcases z with u | k <;>
          [rfl; (refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [trueSub])] }
    let F := F₀.mapVerts eSplit univ (fun _ _ ↦ mem_univ _)
    have heSplit_inj : Set.InjOn eSplit F₀.verts := fun _ _ _ _ h ↦ eSplit.injective h
    have hl2F : 2 ≤ p' + 1 → ∀ k : Fin (p' + 1), F.loopTwoMult (.inr k) = 0 := fun _ k ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [show .inr (Fin.last p') = eSplit (.inl trueSub) from rfl,
          F₀.mapVerts_loopTwoMult_of_injOn _ heSplit_inj (hF₀_det.1 _),
          hF₀_det.loopTwoMult_inl (hH_verts _) trueSub]; exact hH_loop2_t
      · rw [show .inr i.castSucc = eSplit (.inr i) from rfl,
          F₀.mapVerts_loopTwoMult_of_injOn _ heSplit_inj (hF₀_det.1 _)]
        by_cases hp2 : 2 ≤ p'
        · exact hF₀_l2 hp2 i
        · have hp1 : p' = 1 := by omega
          have he_eq_M : (H.edgeMult (.inr true) (.inr false) : ℤ) = (G.loopTwoMult α : ℤ) := by
            have hm0 : m = 0 := by omega
            exact FloorRing.eq_of_approxEq_pair_peel_one (by subst hm0; simpa using hH_etf)
          have hl2_false : H.loopTwoMult (.inr false) = 0 := by omega
          have hm := congr_arg (fun K ↦ 2 * K.loopTwoMult (.inr false))
            (hF₀_det.mapVerts_eq (hH_verts (.inr false)))
          rw [hl2_false, mul_zero, two_mul_mapVerts_loopTwoMult] at hm
          have hmem_i : (Sum.inr i : W₀) ∈ F₀.verts.filter
              (fun w ↦ Sum.elim Subtype.val (fun _ : Fin p' ↦ .inr false) w = .inr false) :=
            mem_filter.mpr ⟨hF₀_det.1 _, rfl⟩
          have hsum0 : ∑ x ∈ F₀.verts.filter
              (fun w ↦ Sum.elim Subtype.val (fun _ : Fin p' ↦ .inr false) w = .inr false),
              F₀.loopTwoMult x = 0 := by omega
          exact (sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hsum0 _ hmem_i
    have hdetF : G.IsDetachmentAt α (p' + 1) F := by
      refine ⟨fun _ ↦ mem_univ _, hF₀_det.2.1.trans hH_edges, fun e ↦ ?_, hα, by omega, hl2F⟩
      dsimp [F]; rw [Multiset.map_map]
      have hcomp : (Sum.elim Subtype.val (fun _ : Fin (p' + 1) ↦ α)) ∘ eSplit =
          (Sum.elim Subtype.val (fun _ : Bool ↦ α)) ∘
            (Sum.elim Subtype.val (fun _ : Fin p' ↦ .inr false)) := by
        funext w; rcases w with ⟨u | b, hw⟩ | i <;>
          [rfl; (cases b <;> [exact (hw.2 rfl).elim; rfl]); rfl]
      rw [hcomp, ← Multiset.map_map, hF₀_det.2.2.1 e, hH_endpts e]
    refine ⟨F, hdetF, hl2F, fun k ℓ ↦ ?_, fun k ↦ ?_, fun k u ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · have hd : (F.colorSubgraph c ℓ).degree (eSplit (.inl trueSub)) =
            (H.colorSubgraph c ℓ).degree (.inr true) := by
          dsimp [F]; rw [mapVerts_colorSubgraph,
            (F₀.colorSubgraph c ℓ).mapVerts_degree_of_injOn _ heSplit_inj (hF₀_det.1 _)]
          exact (hF₀_det.colorSubgraph c ℓ).degree_inl (hH_verts _) trueSub
        rw [show (.inr (Fin.last p') : Rest ⊕ Fin (p' + 1)) = eSplit (.inl trueSub) from rfl, hd]
        exact hH_deg_t ℓ
      · have hd : (F.colorSubgraph c ℓ).degree (eSplit (.inr i)) =
            (F₀.colorSubgraph c ℓ).degree (.inr i) := by
          dsimp [F]; rw [mapVerts_colorSubgraph]
          exact (F₀.colorSubgraph c ℓ).mapVerts_degree_of_injOn _ heSplit_inj (hF₀_det.1 _)
        rw [show (.inr i.castSucc : Rest ⊕ Fin (p' + 1)) = eSplit (.inr i) from rfl, hd]
        exact peel_step_of_sum_eq hp'_pos (hH_deg_t ℓ) (hF₀_deg i ℓ) (hH_deg_sum ℓ)
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [show .inr (Fin.last p') = eSplit (.inl trueSub) from rfl,
          F₀.mapVerts_loopOneMult_of_injOn _ heSplit_inj (hF₀_det.1 _),
          hF₀_det.loopOneMult_inl (hH_verts _) trueSub]; exact hH_l1_t
      · rw [show .inr i.castSucc = eSplit (.inr i) from rfl,
          F₀.mapVerts_loopOneMult_of_injOn _ heSplit_inj (hF₀_det.1 _)]
        exact peel_step_of_sum_eq hp'_pos hH_l1_t (hF₀_l1 i) hH_l1_sum
    · have hu_eq : eSplit (.inl (inlSub u)) = .inl u := rfl
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [show .inr (Fin.last p') = eSplit (.inl trueSub) from rfl, ← hu_eq,
          F₀.mapVerts_edgeMult_of_injOn _ heSplit_inj (hF₀_det.1 _) (hF₀_det.1 _)
            (by simp [WSub, trueSub, inlSub]),
          hF₀_det.edgeMult_inl_inl (hH_verts _) trueSub (inlSub u)]; exact hH_eu_t u
      · rw [show .inr i.castSucc = eSplit (.inr i) from rfl, ← hu_eq,
          F₀.mapVerts_edgeMult_of_injOn _ heSplit_inj (hF₀_det.1 _) (hF₀_det.1 _) (by simp)]
        exact peel_step_of_sum_eq hp'_pos (hH_eu_t u)
          (by simpa [inlSub] using hF₀_eu i (inlSub u)) (hH_eu_sum u)
    · have hM : (0 : ℤ) ≤ (G.loopTwoMult α : ℤ) := Int.natCast_nonneg _
      have he_peel : FloorRing.ApproxEq ((H.edgeMult (.inr true) (.inr false) : ℤ) : ℚ)
          ((2 * ((G.loopTwoMult α : ℤ) : ℚ)) / (p' + 1 : ℕ)) := by simpa [p'] using hH_etf
      have hcross (i : Fin p') : FloorRing.ApproxEq ((F.edgeMult (.inr i.castSucc)
          (.inr (Fin.last p')) : ℤ) : ℚ) ((G.loopTwoMult α : ℚ) / ((p' + 1).choose 2 : ℕ)) := by
        rw [show .inr i.castSucc = eSplit (.inr i) from rfl,
          show .inr (Fin.last p') = eSplit (.inl trueSub) from rfl,
          F₀.mapVerts_edgeMult_of_injOn _ heSplit_inj (hF₀_det.1 _) (hF₀_det.1 _) (by simp)]
        have hstep := hF₀_eu i trueSub
        rw [show trueSub.val =
          .inr true from rfl, H.edgeMult_comm (.inr false) (.inr true)] at hstep
        exact FloorRing.approxEq_pair_peel_cross hp'_pos hM he_peel (by simpa using hstep)
      revert hne; refine Fin.lastCases ?_ (fun i₁ ↦ ?_) k₁
      · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun i₂ _ ↦ ?_) k₂
        rw [F.edgeMult_comm]; exact hcross i₂
      · refine Fin.lastCases (fun _ ↦ hcross i₁) (fun i₂ hne' ↦ ?_) k₂
        have hi_ne : i₁ ≠ i₂ := fun h ↦ hne' (congr_arg Fin.castSucc h)
        have hp2 : 2 ≤ p' := by by_contra hlt; exact hi_ne (Fin.ext (by omega))
        rw [show .inr i₁.castSucc = eSplit (.inr i₁) from rfl,
          show .inr i₂.castSucc = eSplit (.inr i₂) from rfl,
          F₀.mapVerts_edgeMult_of_injOn _ heSplit_inj (hF₀_det.1 _) (hF₀_det.1 _)
            (by simpa using hi_ne)]
        have hsub : (H.loopTwoMult (.inr false) : ℤ) =
            (G.loopTwoMult α : ℤ) - (H.edgeMult (.inr true) (.inr false) : ℤ) :=
          eq_sub_of_add_eq' (by exact_mod_cast hH_l2_sum)
        have hstep' : FloorRing.ApproxEq (((F₀.edgeMult (.inr i₁) (.inr i₂) : ℕ) : ℤ) : ℚ)
            ((((G.loopTwoMult α : ℤ) - (H.edgeMult (.inr true) (.inr false) : ℤ) : ℤ) : ℚ) /
              (Nat.choose p' 2 : ℕ)) := by simpa [← hsub] using hF₀_pair i₁ i₂ hi_ne
        exact FloorRing.approxEq_pair_peel_rem hp2 hM he_peel hstep'
/-- **Bahmanian's fair colored multigraph detachment theorem** (real-cast specialization). -/
theorem exists_detachment_approxEq_real {V E κ : Type*} [Finite κ]
    (G : LoopedMultigraph V E) {α : V} (hα : α ∈ G.verts) (c : E → κ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ F : LoopedMultigraph ({u : V // u ∈ G.verts ∧ u ≠ α} ⊕ Fin p) E,
      G.IsDetachmentAt α p F ∧ (2 ≤ p → ∀ i : Fin p, F.loopTwoMult (.inr i) = 0) ∧
      (∀ (i : Fin p) (ℓ : κ), FloorRing.ApproxEq ((F.colorSubgraph c ℓ).degree (.inr i) : ℝ)
        (((G.colorSubgraph c ℓ).degree α : ℝ) / (p : ℝ))) ∧
      (∀ i : Fin p,
        FloorRing.ApproxEq (F.loopOneMult (.inr i) : ℝ) ((G.loopOneMult α : ℝ) / (p : ℝ))) ∧
      (∀ (i : Fin p) (u : {u : V // u ∈ G.verts ∧ u ≠ α}),
        FloorRing.ApproxEq (F.edgeMult (.inr i) (.inl u) : ℝ)
          ((G.edgeMult α u.val : ℝ) / (p : ℝ))) ∧
      (∀ i j : Fin p, i ≠ j → FloorRing.ApproxEq (F.edgeMult (.inr i) (.inr j) : ℝ)
        ((G.loopTwoMult α : ℝ) / (Nat.choose p 2 : ℝ))) := by
  obtain ⟨F, hdet, hl2, hdeg, hl1, heu, hpair⟩ := exists_detachment_approxEq G hα c hp
  exact ⟨F, hdet, hl2,
    fun i ℓ ↦ by simpa using (FloorRing.approxEq_ratCast_iff (K := ℝ) _ _).mpr (hdeg i ℓ),
    fun i ↦ by simpa using (FloorRing.approxEq_ratCast_iff (K := ℝ) _ _).mpr (hl1 i),
    fun i u ↦ by simpa using (FloorRing.approxEq_ratCast_iff (K := ℝ) _ _).mpr (heu i u),
    fun i j hij ↦ by simpa using (FloorRing.approxEq_ratCast_iff (K := ℝ) _ _).mpr (hpair i j hij)⟩
end BahmanianDetachment
/-! ### 6. Concrete `p = 3` colored looped detachment benchmark -/
section Benchmark
private def benchmarkLoopedGraph : LoopedMultigraph (Fin 2) (Fin 7) where
  verts := univ; edges := univ
  endpts e := match e.val with | 0 | 1 => {0} | 2 | 3 => {0, 1} | _ => {0, 0}
  card_endpts e _ := by fin_cases e <;> simp
  endpts_subset_verts _ _ _ _ := mem_univ _; endpts_eq_zero_of_notMem _ h := (h (mem_univ _)).elim
private def benchmarkColoring : Fin 7 → Fin 2 | 0 | 2 | 3 | 4 => 0 | _ => 1
/-- Concrete `p = 3` non-vacuity benchmark: there exist a `2`-colored looped multigraph `G` on
`Fin 2` with `7` edges (`loopTwoMult 0 = 3`, `loopOneMult 0 = 2`, color degree `5` for each color
at `0`) and a `3`-detachment `F` at `0` that eliminates all $2$-loops, realizes a triangle on the
`3` split vertices, keeps $1$-loops in `{0, 1}`, and balances color degrees in `{1, 2}`. -/
theorem exists_p_three_detachment_benchmark :
    ∃ (G : LoopedMultigraph (Fin 2) (Fin 7)) (c : Fin 7 → Fin 2)
      (F : LoopedMultigraph ({u : Fin 2 // u ∈ G.verts ∧ u ≠ 0} ⊕ Fin 3) (Fin 7)),
      G.loopTwoMult 0 = 3 ∧ G.loopOneMult 0 = 2 ∧
      (∀ ℓ : Fin 2, (G.colorSubgraph c ℓ).degree 0 = 5) ∧
      G.IsDetachmentAt 0 3 F ∧ (∀ i : Fin 3, F.loopTwoMult (.inr i) = 0) ∧
      (∀ (i : Fin 3) (ℓ : Fin 2), 1 ≤ (F.colorSubgraph c ℓ).degree (.inr i) ∧
        (F.colorSubgraph c ℓ).degree (.inr i) ≤ 2) ∧
      (∀ i : Fin 3, F.loopOneMult (.inr i) ≤ 1) ∧
      (∀ i j : Fin 3, i ≠ j → F.edgeMult (.inr i) (.inr j) = 1) := by
  obtain ⟨F, hdet, hl2, hdeg, hl1, _, hpair⟩ := exists_detachment_approxEq benchmarkLoopedGraph
    (mem_univ (0 : Fin 2)) benchmarkColoring (p := 3) (by omega)
  have hl2_G : benchmarkLoopedGraph.loopTwoMult 0 = 3 := by rw [loopTwoMult_eq_card_filter]; decide
  have hl1_G : benchmarkLoopedGraph.loopOneMult 0 = 2 := by rw [loopOneMult_eq_card_filter]; decide
  have hdeg_G (ℓ : Fin 2) :
      (benchmarkLoopedGraph.colorSubgraph benchmarkColoring ℓ).degree 0 = 5 := by
    rw [colorSubgraph_degree_eq]; fin_cases ℓ <;> decide
  refine ⟨benchmarkLoopedGraph, benchmarkColoring, F, hl2_G, hl1_G, hdeg_G, hdet, hl2 (by omega),
    fun i ℓ ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hd := hdeg i ℓ; rw [hdeg_G ℓ, FloorRing.intCast_approxEq_iff] at hd
    have hfl : ⌊((5 : ℕ) : ℚ) / (3 : ℕ)⌋ = 1 := by norm_num
    have hcl : ⌈((5 : ℕ) : ℚ) / (3 : ℕ)⌉ = 2 := by norm_num
    rw [hfl, hcl] at hd; omega
  · have h1 := hl1 i; rw [hl1_G, FloorRing.intCast_approxEq_iff] at h1
    have hcl : ⌈((2 : ℕ) : ℚ) / (3 : ℕ)⌉ = 1 := by norm_num
    rw [hcl] at h1; omega
  · have hp := hpair i j hij; rw [hl2_G] at hp
    have hdiv : ((3 : ℕ) : ℚ) / (Nat.choose 3 2 : ℕ) = ((1 : ℤ) : ℚ) := by norm_num
    rw [hdiv, FloorRing.intCast_approxEq_intCast_iff] at hp; omega
end Benchmark
end LoopedMultigraph
