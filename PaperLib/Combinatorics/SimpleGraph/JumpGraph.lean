module

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jump Graphs and Aigner's Fixed-Point Theorem

This module develops the theory of **jump graphs** (`SimpleGraph.jumpGraph`, the complement of the
line graph `SimpleGraph.lineGraph` on `G.edgeSet`) and proves **Aigner's Fixed-Point Theorem**
characterizing all finite nonempty simple graphs satisfying `G.jumpGraph ≃g G` (equivalently
`G.lineGraph ≃g Gᶜ`) under standard Lean axioms:

1. **Jump graphs, disjoint-edge adjacency, and edge degrees**: `SimpleGraph.jumpGraph` as
   `G.lineGraphᶜ`, its involutive complement `jumpGraph_compl_eq_lineGraph`, disjoint-endpoint
   adjacency `jumpGraph_adj` and `jumpGraph_adj_iff_not_mem`, decidable adjacency
   `instDecidableRelJumpGraphAdj`, empty-graph evaluation `jumpGraph_bot`, and the exact finite
   degree identity `jumpGraph_degree_add_degrees`.
2. **Functoriality and support invariance**: induced jump-graph embeddings
   `Copy.toJumpGraphEmbedding`, copies `Copy.jumpGraph`, containment transport
   `IsIndContained.jumpGraph`, `IsContained.isIndContained_jumpGraph`, and
   `IsContained.jumpGraph`, graph isomorphisms `Iso.jumpGraph`, and canonical invariance under
   restricting to non-isolated vertices `jumpGraphSupportIso`.
3. **Explicit fixed points and Aigner's theorem**: computable fixed-point isomorphisms
   `jumpGraphCycleFiveIso` (`(cycleGraph 5).jumpGraph ≃g cycleGraph 5`) and
   `jumpGraphNetGraphIso` (`netGraph.jumpGraph ≃g netGraph`), empty-type boundary witness
   `nonempty_jumpGraph_iso_self_of_isEmpty`, and the complete classification
   `nonempty_jumpGraph_iso_self_iff` (together with `nonempty_compl_lineGraph_iso_self_iff` and
   `nonempty_lineGraph_iso_compl_iff`).

## Main declarations

- **Core API**: `SimpleGraph.jumpGraph`, `SimpleGraph.jumpGraph_def`,
  `SimpleGraph.jumpGraph_compl_eq_lineGraph`, `SimpleGraph.jumpGraph_adj`,
  `SimpleGraph.jumpGraph_adj_iff_not_mem`, `SimpleGraph.instDecidableRelJumpGraphAdj`,
  `SimpleGraph.jumpGraph_bot`, `SimpleGraph.jumpGraph_degree_add_degrees`.
- **Functoriality & support**: `SimpleGraph.Copy.toJumpGraphEmbedding`,
  `SimpleGraph.Copy.jumpGraph`, `SimpleGraph.IsIndContained.jumpGraph`,
  `SimpleGraph.IsContained.isIndContained_jumpGraph`, `SimpleGraph.IsContained.jumpGraph`,
  `SimpleGraph.Iso.jumpGraph`, `SimpleGraph.jumpGraphSupportIso`.
- **Fixed points & Aigner's theorem**: `SimpleGraph.jumpGraphCycleFiveIso`,
  `SimpleGraph.jumpGraphNetGraphIso`, `SimpleGraph.nonempty_jumpGraph_iso_self_of_isEmpty`,
  `SimpleGraph.nonempty_jumpGraph_iso_self_iff`,
  `SimpleGraph.nonempty_compl_lineGraph_iso_self_iff`,
  `SimpleGraph.nonempty_lineGraph_iso_compl_iff`.

## References

* Fran Herr, Legrand Jones, *Iterated Jump Graphs*, arXiv:2205.01796 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

open PaperLib.Combinatorics.IntervalGraph (netGraph)

/-! ### 1. Jump Graph Definition, Disjoint-Edge Adjacency, and Degree Formula -/

section Core

variable {V : Type*}

/-- The jump graph of a simple graph `G` is the complement of its line graph `G.lineGraph` on
vertex set `G.edgeSet`: two edges of `G` are adjacent in `G.jumpGraph` precisely when they are
vertex-disjoint. -/
def jumpGraph (G : SimpleGraph V) : SimpleGraph G.edgeSet :=
  G.lineGraphᶜ

lemma jumpGraph_def (G : SimpleGraph V) : G.jumpGraph = G.lineGraphᶜ := by rfl

/-- The complement of `G.jumpGraph` recovers the line graph `G.lineGraph`. -/
@[simp]
theorem jumpGraph_compl_eq_lineGraph (G : SimpleGraph V) : G.jumpGraphᶜ = G.lineGraph := by
  exact compl_compl G.lineGraph

/-- Two edges in `G.edgeSet` are adjacent in `G.jumpGraph` if and only if they are disjoint as
subsets of `V` (disjointness automatically implies distinctness since edges are nonempty). -/
@[simp, grind =]
theorem jumpGraph_adj {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    G.jumpGraph.Adj e₁ e₂ ↔ Disjoint (e₁.val : Set V) (e₂.val : Set V) := by
  rw [jumpGraph, compl_adj, lineGraph, Set.disjoint_iff_inter_eq_empty,
    ← Set.not_nonempty_iff_eq_empty]
  refine ⟨fun h ↦ fun hne ↦ h.2 ⟨h.1, hne⟩, fun h ↦ ⟨?_, fun h' ↦ h h'.2⟩⟩
  rintro rfl
  rcases e₁ with ⟨z, _⟩
  induction z using Sym2.ind with | _ u v =>
  exact h ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u v⟩

/-- Pointwise vertex-membership form of adjacency in `G.jumpGraph`. -/
theorem jumpGraph_adj_iff_not_mem {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    G.jumpGraph.Adj e₁ e₂ ↔ ∀ v : V, ¬ (v ∈ e₁.val ∧ v ∈ e₂.val) := by
  rw [jumpGraph_adj, Set.disjoint_left]
  exact ⟨fun h v ⟨h1, h2⟩ ↦ h h1 h2, fun h v h1 h2 ↦ h v ⟨h1, h2⟩⟩

/-- Decidable adjacency on `G.jumpGraph` from decidable equality on `V`. -/
instance instDecidableRelJumpGraphAdj [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel G.jumpGraph.Adj := fun e₁ e₂ ↦
  decidable_of_iff (Disjoint e₁.val.toFinset e₂.val.toFinset) <| by
    have hcoe (z : Sym2 V) : (z.toFinset : Set V) = (z : Set V) := by ext x; simp
    rw [jumpGraph_adj, ← hcoe e₁.val, ← hcoe e₂.val, Finset.disjoint_coe]

/-- The jump graph of the empty graph `⊥` is `⊥`. -/
@[simp]
theorem jumpGraph_bot : (⊥ : SimpleGraph V).jumpGraph = ⊥ := by
  ext ⟨z, hz⟩
  simp at hz

/-- Exact degree identity in `G.jumpGraph` for a finite simple graph `G`: for every edge
`s(u, v)` (`G.Adj u v`), `G.jumpGraph.degree ⟨s(u, v), huv⟩ + G.degree u + G.degree v` equals
`#G.edgeFinset + 1`. -/
theorem jumpGraph_degree_add_degrees [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    G.jumpGraph.degree ⟨s(u, v), huv⟩ + G.degree u + G.degree v = #G.edgeFinset + 1 := by
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  have hne : u ≠ v := G.ne_of_adj huv
  have hmap :
      (G.jumpGraph.neighborFinset e).map ⟨Subtype.val, Subtype.val_injective⟩ =
        G.edgeFinset \ (G.incidenceFinset u ∪ G.incidenceFinset v) := by
    ext z
    simp only [mem_map, mem_neighborFinset, jumpGraph_adj_iff_not_mem, Function.Embedding.coeFn_mk,
      Subtype.exists, mem_sdiff, mem_edgeFinset, mem_union, G.incidenceFinset_eq_filter, mem_filter]
    constructor
    · rintro ⟨a, ha, hdisj, rfl⟩
      refine ⟨ha, ?_⟩
      rintro (⟨_, hu⟩ | ⟨_, hv⟩)
      · exact hdisj u ⟨Sym2.mem_mk_left u v, hu⟩
      · exact hdisj v ⟨Sym2.mem_mk_right u v, hv⟩
    · rintro ⟨hz, hnot⟩
      refine ⟨z, hz, fun w ⟨hw1, hw2⟩ ↦ ?_, rfl⟩
      rcases Sym2.mem_iff.mp hw1 with rfl | rfl
      · exact hnot (Or.inl ⟨hz, hw2⟩)
      · exact hnot (Or.inr ⟨hz, hw2⟩)
  have hinter : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
    ext z
    simp only [mem_inter, G.incidenceFinset_eq_filter, mem_filter, mem_edgeFinset, mem_singleton]
    constructor
    · rintro ⟨⟨_, hu⟩, ⟨_, hv⟩⟩
      induction z using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact (hne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hne rfl).elim
    · rintro rfl
      exact ⟨⟨huv, Sym2.mem_mk_left u v⟩, ⟨huv, Sym2.mem_mk_right u v⟩⟩
  have hsub : G.incidenceFinset u ∪ G.incidenceFinset v ⊆ G.edgeFinset :=
    Finset.union_subset (G.incidenceFinset_subset u) (G.incidenceFinset_subset v)
  have hcard_u : #(G.incidenceFinset u) = G.degree u := by
    rw [← G.card_incidenceSet_eq_degree u, SimpleGraph.incidenceFinset, Set.toFinset_card]
  have hcard_v : #(G.incidenceFinset v) = G.degree v := by
    rw [← G.card_incidenceSet_eq_degree v, SimpleGraph.incidenceFinset, Set.toFinset_card]
  have hunion : #(G.incidenceFinset u ∪ G.incidenceFinset v) + 1 = G.degree u + G.degree v := by
    have h := Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
    rw [hinter, card_singleton, hcard_u, hcard_v] at h
    exact h
  have hsdiff :
      #(G.edgeFinset \ (G.incidenceFinset u ∪ G.incidenceFinset v)) +
        #(G.incidenceFinset u ∪ G.incidenceFinset v) = #G.edgeFinset :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hdeg : G.jumpGraph.degree e =
      #(G.edgeFinset \ (G.incidenceFinset u ∪ G.incidenceFinset v)) := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
      hmap]
  change G.jumpGraph.degree e + G.degree u + G.degree v = #G.edgeFinset + 1
  omega

end Core

/-! ### 2. Functoriality and Isolated-Vertex Support Invariance -/

section Functoriality

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Lift a copy `f : Copy G H` to an induced graph embedding `G.jumpGraph ↪g H.jumpGraph`. -/
def Copy.toJumpGraphEmbedding (f : Copy G H) : G.jumpGraph ↪g H.jumpGraph where
  toFun := f.toLineGraphEmbedding
  inj' := f.toLineGraphEmbedding.injective
  map_rel_iff' := by
    intro e₁ e₂
    exact (Embedding.complEquiv f.toLineGraphEmbedding).map_rel_iff

lemma Copy.toJumpGraphEmbedding_def (f : Copy G H) :
    (f.toJumpGraphEmbedding : G.edgeSet → H.edgeSet) = f.toLineGraphEmbedding := by rfl

@[simp]
theorem Copy.toJumpGraphEmbedding_apply (f : Copy G H) (e : G.edgeSet) :
    (f.toJumpGraphEmbedding e : Sym2 W) = e.val.map f := by rfl

/-- Lift a copy `f : Copy G H` to a copy `Copy G.jumpGraph H.jumpGraph`. -/
def Copy.jumpGraph (f : Copy G H) : Copy G.jumpGraph H.jumpGraph :=
  f.toJumpGraphEmbedding.toCopy

lemma Copy.jumpGraph_def (f : Copy G H) : f.jumpGraph = f.toJumpGraphEmbedding.toCopy := by rfl

@[simp]
theorem Copy.jumpGraph_apply (f : Copy G H) (e : G.edgeSet) :
    (f.jumpGraph e : Sym2 W) = e.val.map f := by rfl

/-- Induced containment `G ⊴ H` lifts to induced containment `G.jumpGraph ⊴ H.jumpGraph`. -/
theorem IsIndContained.jumpGraph (h : G ⊴ H) : G.jumpGraph ⊴ H.jumpGraph :=
  ⟨h.some.toCopy.toJumpGraphEmbedding⟩

/-- Subgraph containment `G ⊑ H` upgrades to induced containment `G.jumpGraph ⊴ H.jumpGraph`. -/
theorem IsContained.isIndContained_jumpGraph (h : G ⊑ H) : G.jumpGraph ⊴ H.jumpGraph :=
  ⟨h.some.toJumpGraphEmbedding⟩

/-- Subgraph containment `G ⊑ H` lifts to subgraph containment `G.jumpGraph ⊑ H.jumpGraph`. -/
theorem IsContained.jumpGraph (h : G ⊑ H) : G.jumpGraph ⊑ H.jumpGraph :=
  ⟨h.some.jumpGraph⟩

/-- Lift a graph isomorphism `f : G ≃g H` to an isomorphism `G.jumpGraph ≃g H.jumpGraph`. -/
def Iso.jumpGraph (f : G ≃g H) : G.jumpGraph ≃g H.jumpGraph where
  toFun := f.toCopy.toJumpGraphEmbedding
  invFun := f.symm.toCopy.toJumpGraphEmbedding
  left_inv e := by
    ext1
    simp [Copy.toJumpGraphEmbedding_apply, Sym2.map_map]
  right_inv e := by
    ext1
    simp [Copy.toJumpGraphEmbedding_apply, Sym2.map_map]
  map_rel_iff' := f.toCopy.toJumpGraphEmbedding.map_rel_iff

@[simp]
theorem Iso.jumpGraph_apply (f : G ≃g H) (e : G.edgeSet) :
    (f.jumpGraph e : Sym2 W) = e.val.map f := by rfl

@[simp]
theorem Iso.jumpGraph_symm (f : G ≃g H) : f.jumpGraph.symm = f.symm.jumpGraph := by rfl

/-- Restricting a simple graph `G` to its non-isolated vertex support `G.support` induces a
canonical isomorphism `(G.induce G.support).jumpGraph ≃g G.jumpGraph`. -/
def jumpGraphSupportIso (G : SimpleGraph V) :
    (G.induce G.support).jumpGraph ≃g G.jumpGraph where
  toFun := (Embedding.induce G.support).toCopy.toJumpGraphEmbedding
  invFun e := ⟨e.val.pmap Subtype.mk (fun v hv ↦ by
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet] at hz
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact G.mem_support.mpr ⟨b, hz⟩
    · exact G.mem_support.mpr ⟨a, hz.symm⟩), by
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with | _ a b =>
    simpa [Sym2.pmap_pair] using hz⟩
  left_inv e := by
    rcases e with ⟨z, hz⟩
    ext1
    induction z using Sym2.ind with | _ a b =>
    simp [Copy.toJumpGraphEmbedding_apply, Sym2.pmap_pair]
  right_inv e := by
    ext1
    exact Sym2.pmap_subtype_map_subtypeVal e.val _
  map_rel_iff' := (Embedding.induce G.support).toCopy.toJumpGraphEmbedding.map_rel_iff

@[simp]
theorem jumpGraphSupportIso_apply (G : SimpleGraph V) (e : (G.induce G.support).edgeSet) :
    (jumpGraphSupportIso G e : Sym2 V) = e.val.map Subtype.val := by rfl

end Functoriality

/-! ### 3. Explicit Fixed Points ($C_5$, `netGraph`) and Empty-Type Sharpness -/

section FixedPoints

private def cycleFiveToJumpGraphIso : cycleGraph 5 ≃g (cycleGraph 5).jumpGraph where
  toFun i :=
    match i with
    | 0 => ⟨s(0, 1), by decide⟩
    | 1 => ⟨s(2, 3), by decide⟩
    | 2 => ⟨s(4, 0), by decide⟩
    | 3 => ⟨s(1, 2), by decide⟩
    | 4 => ⟨s(3, 4), by decide⟩
  invFun e :=
    if e.val = s(0, 1) then 0
    else if e.val = s(2, 3) then 1
    else if e.val = s(4, 0) then 2
    else if e.val = s(1, 2) then 3
    else 4
  left_inv i := by fin_cases i <;> decide
  right_inv := by
    rintro ⟨z, hz⟩
    induction z using Sym2.ind with | _ u v =>
    fin_cases u <;> fin_cases v <;> revert hz <;> decide
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- Explicit isomorphism `(cycleGraph 5).jumpGraph ≃g cycleGraph 5` sending `s(2i, 2i + 1)` to
`i : Fin 5`. -/
def jumpGraphCycleFiveIso : (cycleGraph 5).jumpGraph ≃g cycleGraph 5 :=
  cycleFiveToJumpGraphIso.symm

private def netGraphToJumpGraphIso : netGraph ≃g netGraph.jumpGraph where
  toFun i :=
    match i with
    | 0 => ⟨s(0, 3), by decide⟩
    | 1 => ⟨s(1, 4), by decide⟩
    | 2 => ⟨s(2, 5), by decide⟩
    | 3 => ⟨s(1, 2), by decide⟩
    | 4 => ⟨s(0, 2), by decide⟩
    | 5 => ⟨s(0, 1), by decide⟩
  invFun e :=
    if e.val = s(0, 3) then 0
    else if e.val = s(1, 4) then 1
    else if e.val = s(2, 5) then 2
    else if e.val = s(1, 2) then 3
    else if e.val = s(0, 2) then 4
    else 5
  left_inv i := by fin_cases i <;> decide
  right_inv := by
    rintro ⟨z, hz⟩
    induction z using Sym2.ind with | _ u v =>
    fin_cases u <;> fin_cases v <;> revert hz <;> decide
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- Explicit isomorphism `netGraph.jumpGraph ≃g netGraph` exchanging the three pendant edges of
`netGraph` with its central triangle and the three triangle edges with its pendant leaves. -/
def jumpGraphNetGraphIso : netGraph.jumpGraph ≃g netGraph :=
  netGraphToJumpGraphIso.symm

/-- On an empty vertex type `V`, `G.jumpGraph ≃g G` always holds even though `G` is isomorphic
neither to `cycleGraph 5` nor to `netGraph`, certifying sharpness of `[Nonempty V]` in Aigner's
fixed-point theorem. -/
theorem nonempty_jumpGraph_iso_self_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    Nonempty (G.jumpGraph ≃g G) := by
  have : IsEmpty G.edgeSet := ⟨by
    rintro ⟨z, _⟩
    induction z using Sym2.ind with | _ u _ =>
    exact isEmptyElim u⟩
  exact ⟨{
    toEquiv := Equiv.equivOfIsEmpty G.edgeSet V
    map_rel_iff' := fun {e} ↦ isEmptyElim e
  }⟩

end FixedPoints

/-! ### 4. Aigner's Fixed-Point Theorem (1969) -/

section Aigner

private lemma card_filter_degree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (d : ℕ) :
    #(univ.filter fun v : V ↦ G.degree v = d) = #(univ.filter fun w : W ↦ H.degree w = d) := by
  refine Finset.card_bij (fun v _ ↦ φ v)
    (fun v hv ↦ by
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      rw [φ.degree_eq v, hv])
    (fun _ _ _ _ h ↦ φ.injective h)
    (fun w hw ↦ ⟨φ.symm w, by
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      rw [← φ.degree_eq (φ.symm w), φ.apply_symm_apply, hw], φ.apply_symm_apply w⟩)

private lemma sq_sum_eq_four_cases {a b : ℕ}
    (h : 2 * (5 + (a + b)) + ((3 + a) ^ 2 + (3 + b) ^ 2 + (8 + (a + b))) =
      (5 + (a + b)) * (5 + (a + b) + 1)) :
    a = 1 ∧ b = 1 ∨ a = 3 ∧ b = 0 ∨ a = 0 ∧ b = 3 := by
  have hmul : (a + 1) * (b + 1) = 4 := by nlinarith
  have ha : a ≤ 3 := by nlinarith
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;> omega

private lemma dev_eq_q_four_cases {a b : ℕ}
    (h : ((a + b : ℕ) : ℤ) + ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) =
      ((a + b + 4 : ℕ) : ℤ) * (((a + b + 4 : ℕ) : ℤ) - 5)) :
    a = 2 ∧ b = 0 ∨ a = 0 ∧ b = 2 := by
  push_cast at h
  have hmul : (a + 1) * (b + 1) = 3 := by
    have hZ : ((a : ℤ) + 1) * ((b : ℤ) + 1) = 3 := by linarith
    exact_mod_cast hZ
  have ha : a ≤ 2 := by nlinarith
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> omega

private lemma sum_deg_sq_and_lower_bound {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (φ : G.jumpGraph ≃g G) :
    #G.edgeFinset = n ∧
      ∑ v : Fin n, G.degree v = 2 * n ∧
      2 * n + ∑ v : Fin n, G.degree v ^ 2 = n * (n + 1) ∧
      ∑ v : Fin n, ((G.degree v : ℤ) - 2) ^ 2 = (n : ℤ) * ((n : ℤ) - 5) ∧
      5 ≤ n := by
  have hcard_e : #G.edgeFinset = n := by rw [← G.card_edgeSet, φ.card_eq, Fintype.card_fin]
  have hcard_je : #G.jumpGraph.edgeFinset = n := by rw [φ.card_edgeFinset_eq, hcard_e]
  have hsum_deg : ∑ v : Fin n, G.degree v = 2 * n := by
    rw [G.sum_degrees_eq_twice_card_edges, hcard_e]
  have hsum_jdeg : ∑ e : G.edgeSet, G.jumpGraph.degree e = 2 * n := by
    rw [G.jumpGraph.sum_degrees_eq_twice_card_edges, hcard_je]
  let D : Finset (Fin n × Fin n) := univ.filter fun p ↦ G.Adj p.1 p.2
  have hD_card : #D = 2 * n := by rw [← G.two_mul_card_edgeFinset, hcard_e]
  let toEdge : (p : Fin n × Fin n) → p ∈ D → G.edgeSet :=
    fun p hp ↦ ⟨s(p.1, p.2), (mem_filter.mp hp).2⟩
  have hsum_darts_eq :
      ∑ p ∈ D.attach,
        (G.jumpGraph.degree (toEdge p.val p.property) + (G.degree p.val.1 + G.degree p.val.2)) =
        2 * n * (n + 1) := by
    have hcongr : ∀ p : {x // x ∈ D},
        G.jumpGraph.degree (toEdge p.val p.property) + (G.degree p.val.1 + G.degree p.val.2) =
            n + 1 := by
      rintro ⟨⟨u, v⟩, hp⟩
      have hadj : G.Adj u v := (mem_filter.mp hp).2
      have h := G.jumpGraph_degree_add_degrees hadj
      rw [hcard_e] at h
      change G.jumpGraph.degree ⟨s(u, v), _⟩ + (G.degree u + G.degree v) = n + 1
      omega
    rw [Finset.sum_congr rfl (fun p _ ↦ hcongr p), Finset.sum_const, Finset.card_attach, hD_card]
    ring
  have hsum_j_darts :
      ∑ p ∈ D.attach, G.jumpGraph.degree (toEdge p.val p.property) = 2 * (2 * n) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : {x // x ∈ D} ↦ toEdge p.val p.property)
      (fun _ _ ↦ mem_univ _), ← hsum_jdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨z, hz⟩ _ ↦ ?_
    induction z using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := hz
    have hne : u ≠ v := G.ne_of_adj huv
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(mem_filter.mp hp).2]), Finset.sum_const,
      smul_eq_mul]
    suffices #(D.attach.filter fun p ↦ toEdge p.val p.property = ⟨s(u, v), hz⟩) = 2 by rw [this]
    have hfib : (D.attach.filter fun p ↦ toEdge p.val p.property = ⟨s(u, v), hz⟩) =
        {⟨(u, v), mem_filter.mpr ⟨mem_univ _, huv⟩⟩,
         ⟨(v, u), mem_filter.mpr ⟨mem_univ _, huv.symm⟩⟩} := by
      ext ⟨⟨a, b⟩, hab⟩
      simp [toEdge, Subtype.ext_iff]
    rw [hfib, Finset.card_pair]
    simp [hne]
  have hsum_d1 : ∑ p ∈ D, G.degree p.1 = ∑ u : Fin n, G.degree u ^ 2 := by
    have hD_prod : D = (univ ×ˢ univ).filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2 := by
      ext ⟨u, v⟩; simp [D]
    rw [hD_prod, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    have hnb : (univ.filter fun v : Fin n ↦ G.Adj u v) = G.neighborFinset u := by ext v; simp
    rw [hnb, Finset.sum_congr rfl (fun _ _ ↦ (rfl : G.degree _ = G.degree u)), Finset.sum_const,
      card_neighborFinset_eq_degree, smul_eq_mul, ← sq]
  have hsum_d2 : ∑ p ∈ D, G.degree p.2 = ∑ v : Fin n, G.degree v ^ 2 := by
    have hswap : ∑ p ∈ D, G.degree p.2 = ∑ p ∈ D, G.degree p.1 :=
      Finset.sum_bij (fun p _ ↦ p.swap)
        (fun ⟨u, v⟩ hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.symm⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.swap_inj.mp h)
        (fun ⟨u, v⟩ hp ↦ ⟨(v, u), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.symm⟩, rfl⟩)
        (fun ⟨_, _⟩ _ ↦ rfl)
    rw [hswap, hsum_d1]
  have hsum_d_attach :
      ∑ p ∈ D.attach, (G.degree p.val.1 + G.degree p.val.2) = 2 * ∑ v : Fin n, G.degree v ^ 2 := by
    rw [Finset.sum_attach D (fun p ↦ G.degree p.1 + G.degree p.2), Finset.sum_add_distrib,
      hsum_d1, hsum_d2, two_mul]
  rw [Finset.sum_add_distrib, hsum_j_darts, hsum_d_attach] at hsum_darts_eq
  have hsq : 2 * n + ∑ v : Fin n, G.degree v ^ 2 = n * (n + 1) := by linarith
  have hdev : ∑ v : Fin n, ((G.degree v : ℤ) - 2) ^ 2 = (n : ℤ) * ((n : ℤ) - 5) := by
    have hexp : ∀ v : Fin n,
        ((G.degree v : ℤ) - 2) ^ 2 = (G.degree v : ℤ) ^ 2 - 4 * (G.degree v : ℤ) + 4 :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ v : Fin n, (G.degree v : ℤ) ^ 2) = (n : ℤ) * ((n : ℤ) + 1) - 2 * (n : ℤ) := by
      have hsqZ : (2 * (n : ℤ)) + ∑ v : Fin n, (G.degree v : ℤ) ^ 2 =
          (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast hsq
      linarith
    have h2 : (∑ v : Fin n, (G.degree v : ℤ)) = 2 * (n : ℤ) := by exact_mod_cast hsum_deg
    rw [h1, h2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hn5 : 5 ≤ n := by
    have hnonneg : (0 : ℤ) ≤ ∑ v : Fin n, ((G.degree v : ℤ) - 2) ^ 2 :=
      Finset.sum_nonneg fun v _ ↦ sq_nonneg _
    rw [hdev] at hnonneg
    have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    nlinarith
  exact ⟨hcard_e, hsum_deg, hsq, hdev, hn5⟩

private lemma no_isolated_of_jumpGraph_iso_self {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (φ : G.jumpGraph ≃g G) :
    ∀ v : Fin n, 1 ≤ G.degree v := by
  obtain ⟨hcard_e, hsum_deg, hsq, _, _⟩ := sum_deg_sq_and_lower_bound hn G φ
  by_contra! hiso
  obtain ⟨v₀, hv₀⟩ := hiso
  have hv₀0 : G.degree v₀ = 0 := Nat.lt_one_iff.mp hv₀
  let K := univ.filter fun v : Fin n ↦ G.degree v = 0
  let KJ := univ.filter fun e : G.edgeSet ↦ G.jumpGraph.degree e = 0
  have hk_eq : #KJ = #K := card_filter_degree_eq_of_iso φ 0
  have hK_pos : 1 ≤ #K := Finset.card_pos.mpr ⟨v₀, mem_filter.mpr ⟨mem_univ _, hv₀0⟩⟩
  obtain ⟨⟨z₀, hz₀⟩, he₀⟩ := Finset.card_pos.mp (show 0 < #KJ by omega)
  have he₀_deg : G.jumpGraph.degree ⟨z₀, hz₀⟩ = 0 := (mem_filter.mp he₀).2
  induction z₀ using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := hz₀
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hdeg_uv : G.degree u + G.degree v = n + 1 := by
    have := G.jumpGraph_degree_add_degrees huv
    rw [hcard_e] at this
    change G.jumpGraph.degree ⟨s(u, v), hz₀⟩ + G.degree u + G.degree v = n + 1 at this
    omega
  have hit_all : ∀ {x y : Fin n}, G.Adj x y → x = u ∨ x = v ∨ y = u ∨ y = v := by
    intro x y hxy
    by_contra! hmiss
    have hadj_j : G.jumpGraph.Adj ⟨s(u, v), hz₀⟩ ⟨s(x, y), hxy⟩ := by
      rw [jumpGraph_adj_iff_not_mem]
      intro w ⟨hw1, hw2⟩
      rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with rfl | rfl
      · exact hmiss.1 rfl
      · exact hmiss.2.2.1 rfl
      · exact hmiss.2.1 rfl
      · exact hmiss.2.2.2 rfl
    have := hadj_j.degree_pos_left
    omega
  let R := (univ.erase u).erase v
  have hR_sub : ∀ w ∈ R, G.neighborFinset w ⊆ {u, v} := by
    intro w hw x hx
    simp only [R, mem_erase, mem_univ, and_true] at hw
    rcases hit_all ((mem_neighborFinset G w x).mp hx) with rfl | rfl | rfl | rfl
    · exact (hw.2 rfl).elim
    · exact (hw.1 rfl).elim
    · simp
    · simp
  have hR_le2 : ∀ w ∈ R, G.degree w ≤ 2 := fun w hw ↦
    (card_neighborFinset_eq_degree G w).symm.trans_le
      ((Finset.card_le_card (hR_sub w hw)).trans Finset.card_le_two)
  let T := R.filter fun w ↦ G.degree w = 2
  let S := R.filter fun w ↦ G.degree w = 1
  let K' := R.filter fun w ↦ G.degree w = 0
  have hK'_eq : K' = K := by
    ext w
    simp only [K', K, R, mem_filter, mem_erase, mem_univ, and_true, true_and]
    refine ⟨fun h ↦ h.2, fun hw ↦ ⟨⟨?_, ?_⟩, hw⟩⟩
    · rintro rfl; exact absurd huv.degree_pos_right (by omega)
    · rintro rfl; exact absurd huv.degree_pos_left (by omega)
  have hR_card : #R + 2 = n := by
    have hv_mem : v ∈ (univ : Finset (Fin n)).erase u := mem_erase.mpr ⟨hne_uv.symm, mem_univ v⟩
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (mem_univ u), Finset.card_univ,
      Fintype.card_fin]
    have : 2 ≤ n := by
      simpa using Fintype.card_le_of_injective (fun b : Bool ↦ if b then u else v)
        (by intro b1 b2; cases b1 <;> cases b2 <;> simp [hne_uv, hne_uv.symm])
    omega
  have hTS : Disjoint T S := Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega
  have hpart_card : #T + #S + #K = #R := by
    rw [← hK'_eq]
    have hTSK : Disjoint (T ∪ S) K' := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
       Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩
    have hunion : T ∪ S ∪ K' = R := by
      ext w
      simp only [T, S, K', mem_union, mem_filter]
      refine ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun hw ↦ ?_⟩
      simp only [hw, true_and]
      have := hR_le2 w hw; omega
    rw [← hunion, Finset.card_union_of_disjoint hTSK, Finset.card_union_of_disjoint hTS]
  have hsubR : T ∪ S ⊆ R := Finset.union_subset (filter_subset _ _) (filter_subset _ _)
  have hzero_off_TS : ∀ w ∈ R, w ∉ T ∪ S → G.degree w = 0 := by
    intro w hw hnot
    simp only [T, S, mem_union, mem_filter, hw, true_and] at hnot
    have := hR_le2 w hw; omega
  have hsum_R : ∑ w ∈ R, G.degree w = 2 * #T + #S := by
    rw [← Finset.sum_subset hsubR hzero_off_TS, Finset.sum_union hTS]
    have hTsum : ∑ w ∈ T, G.degree w = 2 * #T := by
      rw [Finset.sum_congr rfl (fun w hw ↦ (mem_filter.mp hw).2), Finset.sum_const, smul_eq_mul,
        mul_comm]
    have hSsum : ∑ w ∈ S, G.degree w = #S := by
      rw [Finset.sum_congr rfl (fun w hw ↦ (mem_filter.mp hw).2), Finset.sum_const, smul_eq_mul,
        mul_one]
    omega
  have hsum_total : G.degree u + G.degree v + ∑ w ∈ R, G.degree w = 2 * n := by
    rw [← hsum_deg]
    have hv_mem : v ∈ (univ : Finset (Fin n)).erase u := mem_erase.mpr ⟨hne_uv.symm, mem_univ v⟩
    have h1 := Finset.add_sum_erase (univ : Finset (Fin n)) (fun x ↦ G.degree x) (mem_univ u)
    have h2 := Finset.add_sum_erase ((univ : Finset (Fin n)).erase u) (fun x ↦ G.degree x) hv_mem
    change G.degree v + ∑ x ∈ R, G.degree x = _ at h2
    omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ := Finset.one_lt_card.mp (show 1 < #T by omega)
  have hT_adj : ∀ w ∈ T, w ≠ u ∧ w ≠ v ∧ G.Adj u w ∧ G.Adj v w := by
    intro w hw
    obtain ⟨hwR, hwdeg⟩ := mem_filter.mp hw
    have hw_ne : w ≠ v ∧ w ≠ u := by simpa [R] using hwR
    have heq : G.neighborFinset w = {u, v} := Finset.eq_of_subset_of_card_le (hR_sub w hwR)
      (by rw [card_neighborFinset_eq_degree, hwdeg, Finset.card_pair hne_uv])
    exact ⟨hw_ne.2, hw_ne.1, ((G.mem_neighborFinset w u).mp (by rw [heq]; simp)).symm,
      ((G.mem_neighborFinset w v).mp (by rw [heq]; simp)).symm⟩
  obtain ⟨hw₁u, hw₁v, huw₁, hvw₁⟩ := hT_adj w₁ hw₁
  obtain ⟨hw₂u, hw₂v, huw₂, hvw₂⟩ := hT_adj w₂ hw₂
  have hKJ_sub : KJ ⊆ {⟨s(u, v), hz₀⟩} := by
    intro e he
    have he0 : G.jumpGraph.degree e = 0 := (mem_filter.mp he).2
    have hnot_disj : ∀ {x y : Fin n}, G.Adj x y → x ∈ e.val ∨ y ∈ e.val := by
      intro x y hxy
      by_contra! hm
      have hadj : G.jumpGraph.Adj e ⟨s(x, y), hxy⟩ := jumpGraph_adj.mpr <|
        Set.disjoint_left.mpr fun a ha1 ha2 ↦ by
          rcases Sym2.mem_iff.mp ha2 with rfl | rfl
          · exact hm.1 ha1
          · exact hm.2 ha1
      have := hadj.degree_pos_left; omega
    have hmem_e : ∀ {z : Fin n}, G.Adj z w₁ → G.Adj z w₂ → z ∈ e.val := by
      intro z hz₁ hz₂
      by_contra hz_not
      have hw₁_in : w₁ ∈ e.val := (hnot_disj hz₁).resolve_left hz_not
      have hw₂_in : w₂ ∈ e.val := (hnot_disj hz₂).resolve_left hz_not
      rcases e with ⟨ze, hze⟩
      induction ze using Sym2.ind with | _ a b =>
      change w₁ ∈ s(a, b) at hw₁_in
      change w₂ ∈ s(a, b) at hw₂_in
      have heq_w : s(a, b) = s(w₁, w₂) := by
        rcases Sym2.mem_iff.mp hw₁_in with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hw₂_in with rfl | rfl
        · exact (hw₁₂ rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hw₁₂ rfl).elim
      have hmeet_uv : u ∈ s(a, b) ∨ v ∈ s(a, b) := hnot_disj huv
      rw [heq_w, Sym2.mem_iff, Sym2.mem_iff] at hmeet_uv
      rcases hmeet_uv with (rfl | rfl) | (rfl | rfl)
      · exact hw₁u rfl
      · exact hw₂u rfl
      · exact hw₁v rfl
      · exact hw₂v rfl
    have hu_in : u ∈ e.val := hmem_e huw₁ huw₂
    have hv_in : v ∈ e.val := hmem_e hvw₁ hvw₂
    rw [mem_singleton]
    rcases e with ⟨ze, hze⟩
    ext1
    induction ze using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hu_in with rfl | rfl <;> rcases Sym2.mem_iff.mp hv_in with rfl | rfl
    · exact (hne_uv rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hne_uv rfl).elim
  have hk1 : #K = 1 := by
    have := Finset.card_le_card hKJ_sub
    rw [card_singleton] at this; omega
  have ht2 : #T = 2 := by omega
  have hn_eq : n = 5 + #S := by omega
  have hsub_nb : ∀ {x y : Fin n}, G.Adj x y → G.Adj x w₁ → G.Adj x w₂ →
      ({y, w₁, w₂} : Finset (Fin n)) ⊆ G.neighborFinset x := by
    intro x y hxy h1 h2 z hz
    rcases by simpa using hz with rfl | rfl | rfl <;> exact (G.mem_neighborFinset x _).mpr ‹_›
  have hcard_vw : #({v, w₁, w₂} : Finset (Fin n)) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hw₁₂]; simp [hw₁v.symm, hw₂v.symm]
  have hcard_uw : #({u, w₁, w₂} : Finset (Fin n)) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hw₁₂]; simp [hw₁u.symm, hw₂u.symm]
  have hdu_ge3 : 3 ≤ G.degree u := hcard_vw ▸ Finset.card_le_card (hsub_nb huv huw₁ huw₂)
  have hdv_ge3 : 3 ≤ G.degree v := hcard_uw ▸ Finset.card_le_card (hsub_nb huv.symm hvw₁ hvw₂)
  have hsum_R_sq : ∑ w ∈ R, G.degree w ^ 2 = 8 + #S := by
    rw [← Finset.sum_subset hsubR (fun w hw hnot ↦ by simp [hzero_off_TS w hw hnot]),
      Finset.sum_union hTS]
    have hTsq : ∑ w ∈ T, G.degree w ^ 2 = 4 * #T := by
      rw [Finset.sum_congr rfl (fun w hw ↦ by rw [(mem_filter.mp hw).2]), Finset.sum_const,
        smul_eq_mul]; ring
    have hSsq : ∑ w ∈ S, G.degree w ^ 2 = #S := by
      rw [Finset.sum_congr rfl (fun w hw ↦ by rw [(mem_filter.mp hw).2]), Finset.sum_const,
        smul_eq_mul]; ring
    omega
  have hsum_sq_split : G.degree u ^ 2 + G.degree v ^ 2 + ∑ w ∈ R, G.degree w ^ 2 =
      ∑ x : Fin n, G.degree x ^ 2 := by
    have hv_mem : v ∈ (univ : Finset (Fin n)).erase u := mem_erase.mpr ⟨hne_uv.symm, mem_univ v⟩
    have h1 := Finset.add_sum_erase (univ : Finset (Fin n)) (fun x ↦ G.degree x ^ 2) (mem_univ u)
    have h2 := Finset.add_sum_erase ((univ : Finset (Fin n)).erase u)
      (fun x ↦ G.degree x ^ 2) hv_mem
    change G.degree v ^ 2 + ∑ x ∈ R, G.degree x ^ 2 = _ at h2
    omega
  let a := G.degree u - 3
  let b := G.degree v - 3
  have ha_eq : G.degree u = 3 + a := by omega
  have hb_eq : G.degree v = 3 + b := by omega
  have hab_s : a + b = #S := by omega
  have hsq' : 2 * (5 + (a + b)) + ((3 + a) ^ 2 + (3 + b) ^ 2 + (8 + (a + b))) =
      (5 + (a + b)) * (5 + (a + b) + 1) := by
    calc 2 * (5 + (a + b)) + ((3 + a) ^ 2 + (3 + b) ^ 2 + (8 + (a + b)))
        = 2 * n + ∑ x : Fin n, G.degree x ^ 2 := by
          rw [← ha_eq, ← hb_eq, hab_s, ← hn_eq, ← hsum_R_sq, hsum_sq_split]
      _ = n * (n + 1) := hsq
      _ = (5 + (a + b)) * (5 + (a + b) + 1) := by rw [hn_eq, hab_s]
  have hedge_pos : ∀ {x y : Fin n}, G.Adj x y → 1 ≤ G.degree x ∧ 1 ≤ G.degree y :=
    fun hxy ↦ ⟨hxy.degree_pos_left, hxy.degree_pos_right⟩
  have hnot_6_3 : ∀ (x y : Fin n),
      (∀ {p q : Fin n}, G.Adj p q → p = x ∨ p = y ∨ q = x ∨ q = y) →
      G.degree x = 6 → G.degree y = 3 → G.neighborFinset y = {x, w₁, w₂} → n = 8 → False := by
    intro x y hhit hx6 hy3 hNy hn8
    have hy_nb : ∀ {z : Fin n}, G.Adj y z → 2 ≤ G.degree z := by
      intro z hyz
      have hz : z ∈ ({x, w₁, w₂} : Finset (Fin n)) := hNy ▸ (G.mem_neighborFinset y z).mpr hyz
      rcases by simpa using hz with rfl | rfl | rfl
      · omega
      · have := (mem_filter.mp hw₁).2; omega
      · have := (mem_filter.mp hw₂).2; omega
    let ex := φ.symm x
    have hex_deg : G.jumpGraph.degree ex = 6 := by simp [ex, hx6]
    rcases ex with ⟨zex, hzex⟩
    induction zex using Sym2.ind with | _ p q =>
    have hpq : G.Adj p q := hzex
    have ⟨hp1, hq1⟩ := hedge_pos hpq
    have hsum_pq : G.jumpGraph.degree ⟨s(p, q), hzex⟩ + G.degree p + G.degree q = 9 := by
      simpa [hcard_e, hn8] using G.jumpGraph_degree_add_degrees hpq
    rcases hhit hpq with rfl | rfl | rfl | rfl
    · omega
    · have := hy_nb hpq; omega
    · omega
    · have := hy_nb hpq.symm; omega
  rcases sq_sum_eq_four_cases hsq' with ⟨ha1, hb1⟩ | ⟨ha3, hb0⟩ | ⟨ha0, hb3⟩
  · have hdu4 : G.degree u = 4 := by omega
    have hdv4 : G.degree v = 4 := by omega
    have hn7 : n = 7 := by omega
    let eu := φ.symm u
    have heu_deg : G.jumpGraph.degree eu = 4 := by simp [eu, hdu4]
    rcases eu with ⟨zeu, hzeu⟩
    induction zeu using Sym2.ind with | _ x y =>
    have hxy : G.Adj x y := hzeu
    have ⟨hx1, hy1⟩ := hedge_pos hxy
    have hsum_xy : G.jumpGraph.degree ⟨s(x, y), hzeu⟩ + G.degree x + G.degree y = 8 := by
      simpa [hcard_e, hn7] using G.jumpGraph_degree_add_degrees hxy
    rcases hit_all hxy with rfl | rfl | rfl | rfl <;> omega
  · have hdv3 : G.degree v = 3 := by omega
    refine hnot_6_3 u v hit_all (by omega) hdv3 ?_ (by omega)
    exact (Finset.eq_of_subset_of_card_le (hsub_nb huv.symm hvw₁ hvw₂)
      (by rw [card_neighborFinset_eq_degree, hdv3, hcard_uw])).symm
  · have hdu3 : G.degree u = 3 := by omega
    refine hnot_6_3 v u (fun hpq ↦ by rcases hit_all hpq with h | h | h | h <;> tauto)
      (by omega) hdu3 ?_ (by omega)
    exact (Finset.eq_of_subset_of_card_le (hsub_nb huv huw₁ huw₂)
      (by rw [card_neighborFinset_eq_degree, hdu3, hcard_vw])).symm

private lemma iso_cycleFive_of_two_regular (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin 5, G.degree v = 2) :
    Nonempty (G ≃g cycleGraph 5) := by
  let v₀ : Fin 5 := 0
  obtain ⟨v₁, v₄, hv₁₄, hN₀⟩ := Finset.card_eq_two.mp
    ((card_neighborFinset_eq_degree G v₀).trans (hreg v₀))
  have hadj₀₁ : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp (by rw [hN₀]; simp)
  have hadj₀₄ : G.Adj v₀ v₄ := (G.mem_neighborFinset v₀ v₄).mp (by rw [hN₀]; simp)
  have hv₀₁ : v₀ ≠ v₁ := G.ne_of_adj hadj₀₁
  have hv₀₄ : v₀ ≠ v₄ := G.ne_of_adj hadj₀₄
  have hv₀_in_N₁ : v₀ ∈ G.neighborFinset v₁ := (G.mem_neighborFinset v₁ v₀).mpr hadj₀₁.symm
  have hcard_er₁ : #((G.neighborFinset v₁).erase v₀) = 1 := by
    rw [Finset.card_erase_of_mem hv₀_in_N₁, card_neighborFinset_eq_degree, hreg v₁]
  obtain ⟨v₂, hv₂_eq⟩ := Finset.card_eq_one.mp hcard_er₁
  have hv₂_mem : v₂ ∈ (G.neighborFinset v₁).erase v₀ := by rw [hv₂_eq]; simp
  have hv₂₀ : v₂ ≠ v₀ := (mem_erase.mp hv₂_mem).1
  have hadj₁₂ : G.Adj v₁ v₂ := (G.mem_neighborFinset v₁ v₂).mp (mem_erase.mp hv₂_mem).2
  have hv₁₂ : v₁ ≠ v₂ := G.ne_of_adj hadj₁₂
  have hN₁ : G.neighborFinset v₁ = {v₀, v₂} := by
    rw [← Finset.insert_erase hv₀_in_N₁, hv₂_eq]
  have hv₂₄ : v₂ ≠ v₄ := by
    rintro rfl
    have hN₄ : G.neighborFinset v₂ = {v₀, v₁} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact hadj₀₄.symm
        · exact hadj₁₂.symm
      · rw [card_neighborFinset_eq_degree, hreg v₂, Finset.card_pair hv₀₁]
    let T : Finset (Fin 5) := {v₀, v₁, v₂}
    have hT_card : #T = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hv₁₂]
      simp [hv₀₁, hv₂₀.symm]
    have hrem : 0 < #(univ \ T) := by
      rw [Finset.card_sdiff_of_subset (subset_univ T), Finset.card_univ, Fintype.card_fin, hT_card]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hrem
    have hu_not : u ∉ T := (mem_sdiff.mp hu).2
    have hdisj : Disjoint T (insert u (G.neighborFinset u)) := by
      rw [Finset.disjoint_left]
      intro x hxT hxu
      simp only [T, mem_insert, mem_singleton] at hxT
      simp only [mem_insert, mem_neighborFinset] at hxu
      rcases hxu with rfl | hux
      · exact hu_not (by simp [T, hxT])
      · have hu_in_Nx : u ∈ G.neighborFinset x := (G.mem_neighborFinset x u).mpr hux.symm
        rcases hxT with rfl | rfl | rfl
        · rw [hN₀] at hu_in_Nx; exact hu_not (by simp [T] at hu_in_Nx ⊢; tauto)
        · rw [hN₁] at hu_in_Nx; exact hu_not (by simp [T] at hu_in_Nx ⊢; tauto)
        · rw [hN₄] at hu_in_Nx; exact hu_not (by simp [T] at hu_in_Nx ⊢; tauto)
    have hcard_u : #(insert u (G.neighborFinset u)) = 3 := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
        card_neighborFinset_eq_degree, hreg u]
    have hle5 : #(T ∪ insert u (G.neighborFinset u)) ≤ 5 :=
      (Finset.card_le_univ _).trans (by simp)
    rw [Finset.card_union_of_disjoint hdisj, hT_card, hcard_u] at hle5
    omega
  let S₄ : Finset (Fin 5) := {v₀, v₁, v₂, v₄}
  have hS₄_card : #S₄ = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hv₂₄]
    · simp [hv₁₂, hv₁₄]
    · simp [hv₀₁, hv₂₀.symm, hv₀₄]
  have hrem₁ : #(univ \ S₄) = 1 := by
    rw [Finset.card_sdiff_of_subset (subset_univ S₄), Finset.card_univ, Fintype.card_fin, hS₄_card]
  obtain ⟨v₃, hv₃_eq⟩ := Finset.card_eq_one.mp hrem₁
  have hv₃_not : v₃ ∉ S₄ := (mem_sdiff.mp (by rw [hv₃_eq]; simp)).2
  have hv₃_ne : v₃ ≠ v₀ ∧ v₃ ≠ v₁ ∧ v₃ ≠ v₂ ∧ v₃ ≠ v₄ := by
    simpa [S₄] using hv₃_not
  have hN₃_sub : G.neighborFinset v₃ ⊆ {v₂, v₄} := by
    intro x hx
    have hadj₃ : G.Adj v₃ x := (G.mem_neighborFinset v₃ x).mp hx
    have hx_ne₃ : x ≠ v₃ := (G.ne_of_adj hadj₃).symm
    have hx_univ : x ∈ (univ \ S₄) ∪ S₄ := by simp
    rcases mem_union.mp hx_univ with hx_rem | hx_S
    · rw [hv₃_eq, mem_singleton] at hx_rem
      exact (hx_ne₃ hx_rem).elim
    · simp only [S₄, mem_insert, mem_singleton] at hx_S
      rcases hx_S with hx0 | hx1 | rfl | rfl
      · have h0 : v₃ ∈ G.neighborFinset v₀ :=
          (G.mem_neighborFinset v₀ v₃).mpr (hx0 ▸ hadj₃).symm
        rw [hN₀] at h0; simp [hv₃_ne.2.1, hv₃_ne.2.2.2] at h0
      · have h1 : v₃ ∈ G.neighborFinset v₁ :=
          (G.mem_neighborFinset v₁ v₃).mpr (hx1 ▸ hadj₃).symm
        rw [hN₁] at h1; simp [hv₃_ne.1, hv₃_ne.2.2.1] at h1
      · simp
      · simp
  have hN₃ : G.neighborFinset v₃ = {v₂, v₄} :=
    Finset.eq_of_subset_of_card_le hN₃_sub
      (by rw [card_neighborFinset_eq_degree, hreg v₃, Finset.card_pair hv₂₄])
  have hadj₂₃ : G.Adj v₂ v₃ := ((G.mem_neighborFinset v₃ v₂).mp (by rw [hN₃]; simp)).symm
  have hadj₃₄ : G.Adj v₃ v₄ := (G.mem_neighborFinset v₃ v₄).mp (by rw [hN₃]; simp)
  have hN₂ : G.neighborFinset v₂ = {v₁, v₃} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rcases by simpa using hx with hx1 | hx2
      · exact hx1 ▸ (G.mem_neighborFinset v₂ v₁).mpr hadj₁₂.symm
      · exact hx2 ▸ (G.mem_neighborFinset v₂ v₃).mpr hadj₂₃
    · rw [card_neighborFinset_eq_degree, hreg v₂, Finset.card_pair hv₃_ne.2.1.symm]
  have hN₄ : G.neighborFinset v₄ = {v₀, v₃} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rcases by simpa using hx with hx1 | hx2
      · exact hx1 ▸ (G.mem_neighborFinset v₄ v₀).mpr hadj₀₄.symm
      · exact hx2 ▸ (G.mem_neighborFinset v₄ v₃).mpr hadj₃₄.symm
    · rw [card_neighborFinset_eq_degree, hreg v₄, Finset.card_pair hv₃_ne.1.symm]
  let f : Fin 5 → Fin 5 := ![v₀, v₁, v₂, v₃, v₄]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; dsimp [f] at hij
         first | exact hv₀₁ hij | exact hv₀₁.symm hij | exact hv₂₀.symm hij |
           exact hv₂₀ hij | exact hv₃_ne.1.symm hij | exact hv₃_ne.1 hij | exact hv₀₄ hij |
           exact hv₀₄.symm hij | exact hv₁₂ hij | exact hv₁₂.symm hij |
           exact hv₃_ne.2.1.symm hij | exact hv₃_ne.2.1 hij | exact hv₁₄ hij |
           exact hv₁₄.symm hij | exact hv₃_ne.2.2.1.symm hij | exact hv₃_ne.2.2.1 hij |
           exact hv₂₄ hij | exact hv₂₄.symm hij | exact hv₃_ne.2.2.2 hij |
           exact hv₃_ne.2.2.2.symm hij)
  have hfN : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j := by
    have hpair : ∀ {u : Fin 5} (j a b : Fin 5), G.neighborFinset u = {f a, f b} →
        (G.Adj u (f j) ↔ j = a ∨ j = b) := by
      intro u j a b hNu
      rw [← G.mem_neighborFinset, hNu, mem_insert, mem_singleton, hf_inj.eq_iff, hf_inj.eq_iff]
    intro i j
    fin_cases i
    · exact (hpair j 1 4 hN₀).trans (by fin_cases j <;> decide)
    · exact (hpair j 0 2 hN₁).trans (by fin_cases j <;> decide)
    · exact (hpair j 1 3 hN₂).trans (by fin_cases j <;> decide)
    · exact (hpair j 2 4 hN₃).trans (by fin_cases j <;> decide)
    · exact (hpair j 0 3 hN₄).trans (by fin_cases j <;> decide)
  let eqv : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  exact ⟨Iso.symm { toEquiv := eqv, map_rel_iff' := fun {i j} ↦ hfN i j }⟩

private lemma iso_netGraph_of_q_eq_three (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hdeg_ge1 : ∀ v : Fin 6, 1 ≤ G.degree v)
    (Q : Finset (Fin 6)) (hQ_def : Q = univ.filter fun v : Fin 6 ↦ 2 ≤ G.degree v)
    (hQ_card : #Q = 3)
    (hQ_clique :
      ∀ ⦃x y : Fin 6⦄, x ∈ Q → y ∈ Q → x ≠ y → G.Adj x y ∧ G.degree x + G.degree y = 6) :
    Nonempty (G ≃g netGraph) := by
  obtain ⟨u₀, u₁, u₂, hu₀₁, hu₀₂, hu₁₂, hQ_eq⟩ := Finset.card_eq_three.mp hQ_card
  have hu₀_in : u₀ ∈ Q := by rw [hQ_eq]; simp
  have hu₁_in : u₁ ∈ Q := by rw [hQ_eq]; simp
  have hu₂_in : u₂ ∈ Q := by rw [hQ_eq]; simp
  obtain ⟨hadj₀₁, hsum₀₁⟩ := hQ_clique hu₀_in hu₁_in hu₀₁
  obtain ⟨hadj₀₂, hsum₀₂⟩ := hQ_clique hu₀_in hu₂_in hu₀₂
  obtain ⟨hadj₁₂, hsum₁₂⟩ := hQ_clique hu₁_in hu₂_in hu₁₂
  have hdu₀ : G.degree u₀ = 3 := by omega
  have hdu₁ : G.degree u₁ = 3 := by omega
  have hdu₂ : G.degree u₂ = 3 := by omega
  have hex_leaf : ∀ (u a b : Fin 6), G.degree u = 3 → a ≠ b → G.Adj u a → G.Adj u b →
      ({u, a, b} : Finset (Fin 6)) = Q →
      ∃ w : Fin 6, w ∉ Q ∧ G.degree w = 1 ∧ G.neighborFinset u = {a, b, w} ∧
        G.neighborFinset w = {u} := by
    intro u a b hdu hab hua hub hQ'
    have hsub : ({a, b} : Finset (Fin 6)) ⊆ G.neighborFinset u := by
      intro x hx
      rcases by simpa using hx with rfl | rfl <;> exact (G.mem_neighborFinset u _).mpr ‹_›
    have hcard_sd : #(G.neighborFinset u \ {a, b}) = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hdu,
        Finset.card_pair hab]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_sd
    have hw_mem : w ∈ G.neighborFinset u \ {a, b} := by rw [hw_eq]; simp
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_sdiff.mp hw_mem).1
    have hw_not_ab : w ∉ ({a, b} : Finset (Fin 6)) := (mem_sdiff.mp hw_mem).2
    have hw_ne_u : w ≠ u := (G.ne_of_adj huw).symm
    have hw_not_Q : w ∉ Q := by
      rw [← hQ']
      simp only [mem_insert, mem_singleton] at hw_not_ab ⊢
      tauto
    have hw_deg1 : G.degree w = 1 := by
      have : ¬ 2 ≤ G.degree w := fun h2 ↦ hw_not_Q (by rw [hQ_def]; simp [h2])
      have := hdeg_ge1 w
      omega
    have hNu : G.neighborFinset u = {a, b, w} := by
      ext x
      have : x ∈ G.neighborFinset u ↔ x ∈ (G.neighborFinset u \ {a, b}) ∪ {a, b} := by
        rw [Finset.sdiff_union_of_subset hsub]
      rw [this, hw_eq]
      simp [or_comm]
    have hNw : G.neighborFinset w = {u} :=
      (Finset.eq_of_subset_of_card_le (by simp [huw.symm])
        (by rw [card_neighborFinset_eq_degree, hw_deg1, card_singleton])).symm
    exact ⟨w, hw_not_Q, hw_deg1, hNu, hNw⟩
  obtain ⟨w₀, hw₀Q, _, hNu₀, hNw₀⟩ := hex_leaf u₀ u₁ u₂ hdu₀ hu₁₂ hadj₀₁ hadj₀₂ hQ_eq.symm
  obtain ⟨w₁, hw₁Q, _, hNu₁, hNw₁⟩ := hex_leaf u₁ u₀ u₂ hdu₁ hu₀₂ hadj₀₁.symm hadj₁₂
    (by rw [hQ_eq]; ext x; simp [or_left_comm])
  obtain ⟨w₂, hw₂Q, _, hNu₂, hNw₂⟩ := hex_leaf u₂ u₀ u₁ hdu₂ hu₀₁ hadj₀₂.symm hadj₁₂.symm
    (by rw [hQ_eq]; ext x; simp [or_comm, or_left_comm])
  have hw₀₁ : w₀ ≠ w₁ := fun h ↦ hu₀₁ <| by
    have : u₁ ∈ G.neighborFinset w₀ := by rw [h, hNw₁]; simp
    exact (mem_singleton.mp (hNw₀ ▸ this)).symm
  have hw₀₂ : w₀ ≠ w₂ := fun h ↦ hu₀₂ <| by
    have : u₂ ∈ G.neighborFinset w₀ := by rw [h, hNw₂]; simp
    exact (mem_singleton.mp (hNw₀ ▸ this)).symm
  have hw₁₂ : w₁ ≠ w₂ := fun h ↦ hu₁₂ <| by
    have : u₂ ∈ G.neighborFinset w₁ := by rw [h, hNw₂]; simp
    exact (mem_singleton.mp (hNw₁ ▸ this)).symm
  have hw₀_ne : w₀ ≠ u₀ ∧ w₀ ≠ u₁ ∧ w₀ ≠ u₂ := by simpa [hQ_eq] using hw₀Q
  have hw₁_ne : w₁ ≠ u₀ ∧ w₁ ≠ u₁ ∧ w₁ ≠ u₂ := by simpa [hQ_eq] using hw₁Q
  have hw₂_ne : w₂ ≠ u₀ ∧ w₂ ≠ u₁ ∧ w₂ ≠ u₂ := by simpa [hQ_eq] using hw₂Q
  let f : Fin 6 → Fin 6 := ![u₀, u₁, u₂, w₀, w₁, w₂]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; dsimp [f] at hij
         first | exact hu₀₁ hij | exact hu₀₁.symm hij | exact hu₀₂ hij | exact hu₀₂.symm hij |
           exact hu₁₂ hij | exact hu₁₂.symm hij | exact hw₀_ne.1.symm hij | exact hw₀_ne.1 hij |
           exact hw₀_ne.2.1.symm hij | exact hw₀_ne.2.1 hij | exact hw₀_ne.2.2.symm hij |
           exact hw₀_ne.2.2 hij | exact hw₁_ne.1.symm hij | exact hw₁_ne.1 hij |
           exact hw₁_ne.2.1.symm hij | exact hw₁_ne.2.1 hij | exact hw₁_ne.2.2.symm hij |
           exact hw₁_ne.2.2 hij | exact hw₂_ne.1.symm hij | exact hw₂_ne.1 hij |
           exact hw₂_ne.2.1.symm hij | exact hw₂_ne.2.1 hij | exact hw₂_ne.2.2.symm hij |
           exact hw₂_ne.2.2 hij | exact hw₀₁ hij | exact hw₀₁.symm hij | exact hw₀₂ hij |
           exact hw₀₂.symm hij | exact hw₁₂ hij | exact hw₁₂.symm hij)
  have hfN : ∀ i j : Fin 6, G.Adj (f i) (f j) ↔ netGraph.Adj i j := by
    have htri : ∀ {u : Fin 6} (j a b c : Fin 6), G.neighborFinset u = {f a, f b, f c} →
        (G.Adj u (f j) ↔ j = a ∨ j = b ∨ j = c) := by
      intro u j a b c hNu
      rw [← G.mem_neighborFinset, hNu, mem_insert, mem_insert, mem_singleton,
        hf_inj.eq_iff, hf_inj.eq_iff, hf_inj.eq_iff]
    have hleaf : ∀ {u : Fin 6} (j a : Fin 6), G.neighborFinset u = {f a} →
        (G.Adj u (f j) ↔ j = a) := by
      intro u j a hNu
      rw [← G.mem_neighborFinset, hNu, mem_singleton, hf_inj.eq_iff]
    intro i j
    fin_cases i
    · exact (htri j 1 2 3 hNu₀).trans (by fin_cases j <;> decide)
    · exact (htri j 0 2 4 hNu₁).trans (by fin_cases j <;> decide)
    · exact (htri j 0 1 5 hNu₂).trans (by fin_cases j <;> decide)
    · exact (hleaf j 0 hNw₀).trans (by fin_cases j <;> decide)
    · exact (hleaf j 1 hNw₁).trans (by fin_cases j <;> decide)
    · exact (hleaf j 2 hNw₂).trans (by fin_cases j <;> decide)
  let eqv : Fin 6 ≃ Fin 6 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  exact ⟨Iso.symm { toEquiv := eqv, map_rel_iff' := fun {i j} ↦ hfN i j }⟩

private lemma classify_over_fin {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (φ : G.jumpGraph ≃g G) :
    Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g netGraph) := by
  classical
  obtain ⟨hcard_e, hsum_deg, _, hdev, hn5⟩ := sum_deg_sq_and_lower_bound hn G φ
  have hdeg_ge1 : ∀ v : Fin n, 1 ≤ G.degree v := no_isolated_of_jumpGraph_iso_self hn G φ
  have hedge_le_n : ∀ {x y : Fin n}, G.Adj x y → G.degree x + G.degree y ≤ n := by
    intro x y hxy
    have h1 : 1 ≤ G.jumpGraph.degree ⟨s(x, y), hxy⟩ := by
      have := hdeg_ge1 (φ ⟨s(x, y), hxy⟩)
      rwa [φ.degree_eq] at this
    have h2 := G.jumpGraph_degree_add_degrees hxy
    rw [hcard_e] at h2
    omega
  have hdeg_le : ∀ u : Fin n, G.degree u ≤ n - 2 := by
    intro u
    have hlt := G.degree_lt_card_verts u
    rw [Fintype.card_fin] at hlt
    by_contra! hu_big
    have hu_eq : G.degree u = n - 1 := by omega
    have huniv : G.IsUniversal u := (G.degree_eq_card_sub_one u).mp (by simpa using hu_eq)
    have hsum_er : ∑ w ∈ univ.erase u, G.degree w = n + 1 := by
      have := Finset.add_sum_erase (univ : Finset (Fin n)) (fun x ↦ G.degree x) (mem_univ u)
      omega
    have hex_ge2 : ∃ w ∈ univ.erase u, 2 ≤ G.degree w := by
      by_contra! hall1
      have h1 : ∑ w ∈ univ.erase u, G.degree w = n - 1 := by
        rw [Finset.sum_congr rfl fun w hw ↦ ?_, Finset.sum_const,
          Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one]
        have := hdeg_ge1 w
        have := hall1 w hw
        omega
      omega
    obtain ⟨w, hw_er, hw2⟩ := hex_ge2
    have huw : G.Adj u w := huniv (mem_erase.mp hw_er).1.symm
    have := hedge_le_n huw
    omega
  let L := univ.filter fun v : Fin n ↦ G.degree v = 1
  let Q := univ.filter fun v : Fin n ↦ 2 ≤ G.degree v
  let LJ := univ.filter fun e : G.edgeSet ↦ G.jumpGraph.degree e = 1
  have hp_eq : #LJ = #L := card_filter_degree_eq_of_iso φ 1
  have hLQ_disj : Disjoint L Q := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hLQ_union : L ∪ Q = univ := by
    ext v
    simp only [L, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := hdeg_ge1 v
    omega
  have hpq_n : #L + #Q = n := by
    have := Finset.card_union_of_disjoint hLQ_disj
    rw [hLQ_union, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  let Dn := Q.offDiag.filter fun p ↦ G.Adj p.1 p.2 ∧ G.degree p.1 + G.degree p.2 = n
  have hDn_card : #Dn = 2 * #L := by
    rw [← hp_eq]
    let toE : (p : Fin n × Fin n) → p ∈ Dn → G.edgeSet :=
      fun p hp ↦ ⟨s(p.1, p.2), (mem_filter.mp hp).2.1⟩
    have hmaps : ∀ p ∈ Dn.attach, toE p.val p.property ∈ LJ := by
      rintro ⟨⟨x, y⟩, hp⟩ _
      obtain ⟨_, hadj, hsum⟩ := mem_filter.mp hp
      dsimp only at hadj hsum
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have := G.jumpGraph_degree_add_degrees hadj
      rw [hcard_e] at this
      dsimp only [toE]
      omega
    have hfib_sum : #Dn = ∑ e ∈ LJ, 2 := by
      rw [← Finset.card_attach, Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun ⟨z, hz⟩ he ↦ ?_
      have he1 : G.jumpGraph.degree ⟨z, hz⟩ = 1 := (mem_filter.mp he).2
      induction z using Sym2.ind with | _ x y =>
      have hxy : G.Adj x y := hz
      have hne : x ≠ y := G.ne_of_adj hxy
      have hsum_xy : G.degree x + G.degree y = n := by
        have := G.jumpGraph_degree_add_degrees hxy
        rw [hcard_e] at this
        change G.jumpGraph.degree ⟨s(x, y), hz⟩ + G.degree x + G.degree y = n + 1 at this
        omega
      have hxQ : x ∈ Q := mem_filter.mpr ⟨mem_univ _, by have := hdeg_le y; omega⟩
      have hyQ : y ∈ Q := mem_filter.mpr ⟨mem_univ _, by have := hdeg_le x; omega⟩
      have hxy_Dn : (x, y) ∈ Dn :=
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨hxQ, hyQ, hne⟩, hxy, hsum_xy⟩
      have hyx_Dn : (y, x) ∈ Dn :=
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨hyQ, hxQ, hne.symm⟩, hxy.symm, by dsimp only; omega⟩
      have hfib : (Dn.attach.filter fun p ↦ toE p.val p.property = ⟨s(x, y), hz⟩) =
          {⟨(x, y), hxy_Dn⟩, ⟨(y, x), hyx_Dn⟩} := by
        ext ⟨⟨a, b⟩, hab⟩
        simp [toE, Subtype.ext_iff]
      rw [hfib, Finset.sum_pair]
      simp [hne]
    rw [hfib_sum, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2p_le : 2 * #L ≤ #Q * #Q - #Q := by
    rw [← hDn_card, ← Finset.offDiag_card]
    exact Finset.card_le_card (filter_subset _ _)
  rcases Nat.eq_zero_or_pos #L with hp0 | hp_pos
  · have hL_empty : L = ∅ := Finset.card_eq_zero.mp hp0
    have hQ_univ : Q = univ := by rwa [hL_empty, empty_union] at hLQ_union
    have hge2 : ∀ v : Fin n, 2 ≤ G.degree v := fun v ↦ by
      have hvQ : v ∈ Q := by rw [hQ_univ]; exact mem_univ v
      exact (mem_filter.mp hvQ).2
    have hreg2 : ∀ v : Fin n, G.degree v = 2 := by
      have hsum2 : ∑ _v : Fin n, 2 = 2 * n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      have hall := (Finset.sum_eq_sum_iff_of_le (fun v _ ↦ hge2 v)).mp (hsum2.trans hsum_deg.symm)
      exact fun v ↦ (hall v (mem_univ v)).symm
    have hn_eq5 : n = 5 := by
      have h0 : ∑ v : Fin n, ((G.degree v : ℤ) - 2) ^ 2 = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by rw [hreg2 v]; norm_num
      rw [h0] at hdev
      have hnZ : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn5
      have : (n : ℤ) = 5 := by nlinarith
      exact_mod_cast this
    subst hn_eq5
    exact Or.inl (iso_cycleFive_of_two_regular G hreg2)
  · have hn_ne5 : n ≠ 5 := by
      rintro rfl
      have h0 : ∑ v : Fin 5, ((G.degree v : ℤ) - 2) ^ 2 = 0 := by simpa using hdev
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ sq_nonneg _)).mp h0
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hp_pos
      have := hall0 v (mem_univ v)
      rw [(mem_filter.mp hv).2] at this
      norm_num at this
    obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := Finset.card_pos.mp (show 0 < #Dn by omega)
    obtain ⟨hxy₀_off, _, hsum_xy₀⟩ := mem_filter.mp hp₀
    obtain ⟨hx₀Q, hy₀Q, hx₀y₀_ne⟩ := mem_offDiag.mp hxy₀_off
    dsimp only at hx₀Q hy₀Q hx₀y₀_ne hsum_xy₀
    let Q' := (Q.erase x₀).erase y₀
    have hy₀_er : y₀ ∈ Q.erase x₀ := mem_erase.mpr ⟨hx₀y₀_ne.symm, hy₀Q⟩
    have hq_ge2 : 2 ≤ #Q := by
      have hsub2 : ({x₀, y₀} : Finset (Fin n)) ⊆ Q := by
        intro z hz
        rcases by simpa using hz with rfl | rfl <;> assumption
      exact (Finset.card_pair hx₀y₀_ne) ▸ Finset.card_le_card hsub2
    have hQ'_card : #Q' + 2 = #Q := by
      rw [Finset.card_erase_of_mem hy₀_er, Finset.card_erase_of_mem hx₀Q]
      omega
    have hsum_L : ∑ w ∈ L, G.degree w = #L := by
      rw [Finset.sum_congr rfl fun w hw ↦ (mem_filter.mp hw).2, Finset.sum_const, smul_eq_mul,
        mul_one]
    have hsum_Q : ∑ z ∈ Q, G.degree z = n + ∑ z ∈ Q', G.degree z := by
      have h1 := Finset.add_sum_erase Q (fun z ↦ G.degree z) hx₀Q
      have h2 := Finset.add_sum_erase (Q.erase x₀) (fun z ↦ G.degree z) hy₀_er
      change G.degree y₀ + ∑ z ∈ Q', G.degree z = _ at h2
      omega
    have hsum_Q'_ge : 2 * #Q' ≤ ∑ z ∈ Q', G.degree z := by
      have : ∑ _z ∈ Q', 2 = 2 * #Q' := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [← this]
      exact Finset.sum_le_sum fun z hz ↦ (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hz))).2
    have hsum_LQ : #L + (n + ∑ z ∈ Q', G.degree z) = 2 * n := by
      rw [← hsum_L, ← hsum_Q, ← Finset.sum_union hLQ_disj, hLQ_union, hsum_deg]
    rcases (show #Q = 2 ∨ #Q = 3 ∨ #Q = 4 by omega) with hq2 | hq3 | hq4
    · rw [hq2] at h2p_le; omega
    · rw [hq3] at h2p_le
      have hn6 : n = 6 := by omega
      subst hn6
      have hp3 : #L = 3 := by omega
      have hDn_eq : Dn = Q.offDiag :=
        Finset.eq_of_subset_of_card_le (filter_subset _ _)
          (by rw [hDn_card, hp3, Finset.offDiag_card, hq3])
      refine Or.inr (iso_netGraph_of_q_eq_three G hdeg_ge1 Q rfl hq3 fun x y hx hy hne ↦ ?_)
      have hmem : (x, y) ∈ Dn := by rw [hDn_eq]; exact mem_offDiag.mpr ⟨hx, hy, hne⟩
      exact (mem_filter.mp hmem).2
    · have hQ'_card2 : #Q' = 2 := by omega
      have hsum_Q'_eq4 : ∑ z ∈ Q', G.degree z = 4 := by omega
      have hQ'_deg2 : ∀ z ∈ Q', G.degree z = 2 := by
        have hsum2 : ∑ _z ∈ Q', 2 = 4 := by rw [Finset.sum_const, hQ'_card2]; rfl
        have hall := (Finset.sum_eq_sum_iff_of_le (fun z hz ↦
          (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hz))).2)).mp
          (hsum2.trans hsum_Q'_eq4.symm)
        exact fun z hz ↦ (hall z hz).symm
      have hx₀_ge2 : 2 ≤ G.degree x₀ := (mem_filter.mp hx₀Q).2
      have hy₀_ge2 : 2 ≤ G.degree y₀ := (mem_filter.mp hy₀Q).2
      let a := G.degree x₀ - 2
      let b := G.degree y₀ - 2
      have hx₀_a : G.degree x₀ = 2 + a := by omega
      have hy₀_b : G.degree y₀ = 2 + b := by omega
      have hab_p : a + b = #L := by omega
      have hn_ab : n = a + b + 4 := by omega
      have hdev_L : ∑ w ∈ L, ((G.degree w : ℤ) - 2) ^ 2 = (#L : ℤ) := by
        have h1 : ∀ w ∈ L, ((G.degree w : ℤ) - 2) ^ 2 = 1 := fun w hw ↦ by
          rw [(mem_filter.mp hw).2]; norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hdev_Q' : ∑ z ∈ Q', ((G.degree z : ℤ) - 2) ^ 2 = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by rw [hQ'_deg2 z hz]; norm_num
      have hdev_Q : ∑ z ∈ Q, ((G.degree z : ℤ) - 2) ^ 2 = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
        have h1 := Finset.add_sum_erase Q (fun z ↦ ((G.degree z : ℤ) - 2) ^ 2) hx₀Q
        have h2 := Finset.add_sum_erase (Q.erase x₀)
          (fun z ↦ ((G.degree z : ℤ) - 2) ^ 2) hy₀_er
        change ((G.degree y₀ : ℤ) - 2) ^ 2 + ∑ z ∈ Q', ((G.degree z : ℤ) - 2) ^ 2 = _ at h2
        rw [hdev_Q', add_zero] at h2
        rw [← h1, ← h2, hx₀_a, hy₀_b]
        push_cast; ring
      have hsplit : ∑ v : Fin n, ((G.degree v : ℤ) - 2) ^ 2 =
          ∑ w ∈ L, ((G.degree w : ℤ) - 2) ^ 2 + ∑ z ∈ Q, ((G.degree z : ℤ) - 2) ^ 2 := by
        rw [← Finset.sum_union hLQ_disj, hLQ_union]
      rw [hsplit, hdev_L, hdev_Q, ← hab_p, hn_ab] at hdev
      have hab_cases : a = 2 ∧ b = 0 ∨ a = 0 ∧ b = 2 := dev_eq_q_four_cases hdev
      have hab2 : a + b = 2 := by rcases hab_cases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
      have hn6 : n = 6 := by rw [hn_ab, hab2]
      subst hn6
      have hp2 : #L = 2 := hab_p.symm.trans hab2
      obtain ⟨u, v, hu_deg4, hv_deg2, hQ_eq', hu_not_vQ', hv_not_Q'⟩ :
          ∃ u v : Fin 6, G.degree u = 4 ∧ G.degree v = 2 ∧
            Q = insert u (insert v Q') ∧ u ∉ insert v Q' ∧ v ∉ Q' := by
        have hQ_ins : Q = insert x₀ (insert y₀ Q') := by
          rw [Finset.insert_erase hy₀_er, Finset.insert_erase hx₀Q]
        rcases hab_cases with ⟨ha2, hb0⟩ | ⟨ha0, hb2⟩
        · refine ⟨x₀, y₀, by omega, by omega, hQ_ins, ?_, fun h ↦ (mem_erase.mp h).1 rfl⟩
          rintro h; rcases mem_insert.mp h with rfl | h'
          · exact hx₀y₀_ne rfl
          · exact (mem_erase.mp (mem_of_mem_erase h')).1 rfl
        · refine ⟨y₀, x₀, by omega, by omega, by rw [hQ_ins]; ext z; simp [or_left_comm], ?_,
            fun h ↦ (mem_erase.mp (mem_of_mem_erase h)).1 rfl⟩
          rintro h; rcases mem_insert.mp h with rfl | h'
          · exact hx₀y₀_ne.symm rfl
          · exact (mem_erase.mp h').1 rfl
      have hdeg_vals : ∀ w : Fin 6, G.degree w = 1 ∨ G.degree w = 2 ∨ G.degree w = 4 := by
        intro w
        rcases mem_union.mp (hLQ_union ▸ mem_univ w) with hwL | hwQ
        · exact Or.inl (mem_filter.mp hwL).2
        · rw [hQ_eq'] at hwQ
          rcases by simpa using hwQ with rfl | rfl | hwQ'
          · exact Or.inr (Or.inr hu_deg4)
          · exact Or.inr (Or.inl hv_deg2)
          · exact Or.inr (Or.inl (hQ'_deg2 w hwQ'))
      let eu := φ.symm u
      have heu_deg : G.jumpGraph.degree eu = 4 := by simp [eu, hu_deg4]
      obtain ⟨r₁, hr₁_deg1, hu_not_r₁⟩ : ∃ r₁ : Fin 6, G.degree r₁ = 1 ∧ ¬ G.Adj u r₁ := by
        rcases eu with ⟨zeu, hzeu⟩
        induction zeu using Sym2.ind with | _ a' b' =>
        have hab' : G.Adj a' b' := hzeu
        have hsum3 : G.degree a' + G.degree b' = 3 := by
          have := G.jumpGraph_degree_add_degrees hab'
          rw [hcard_e] at this
          change G.jumpGraph.degree ⟨s(a', b'), hzeu⟩ + G.degree a' + G.degree b' = 7 at this
          omega
        have hleaf_avoid : ∀ (r₁ r₂ : Fin 6), G.Adj r₁ r₂ → G.degree r₁ = 1 → G.degree r₂ = 2 →
            ¬ G.Adj u r₁ := by
          intro r₁ r₂ hr₁₂ hr₁ hr₂ hur₁
          have hNr₁ : G.neighborFinset r₁ = {r₂} :=
            (Finset.eq_of_subset_of_card_le (by simp [hr₁₂])
              (by rw [card_neighborFinset_eq_degree, hr₁, card_singleton])).symm
          have hu_in : u ∈ G.neighborFinset r₁ := (G.mem_neighborFinset r₁ u).mpr hur₁.symm
          rw [hNr₁, mem_singleton] at hu_in; subst hu_in; omega
        rcases (show G.degree a' = 1 ∧ G.degree b' = 2 ∨ G.degree b' = 1 ∧ G.degree a' = 2 by
          rcases hdeg_vals a' with h1 | h1 | h1 <;> rcases hdeg_vals b' with h2 | h2 | h2 <;>
            omega) with ⟨ha1, hb2⟩ | ⟨hb1, ha2⟩
        · exact ⟨a', ha1, hleaf_avoid a' b' hab' ha1 hb2⟩
        · exact ⟨b', hb1, hleaf_avoid b' a' hab'.symm hb1 ha2⟩
      have hur₁_ne : u ≠ r₁ := fun h ↦ by subst h; omega
      have hNu_eq : G.neighborFinset u = (univ.erase u).erase r₁ := by
        refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
        · have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
          exact mem_erase.mpr ⟨fun h ↦ hu_not_r₁ (h ▸ huw),
            mem_erase.mpr ⟨(G.ne_of_adj huw).symm, mem_univ w⟩⟩
        · have hr₁_mem : r₁ ∈ (univ : Finset (Fin 6)).erase u :=
            mem_erase.mpr ⟨hur₁_ne.symm, mem_univ r₁⟩
          rw [Finset.card_erase_of_mem hr₁_mem, Finset.card_erase_of_mem (mem_univ u),
            Finset.card_univ, Fintype.card_fin, card_neighborFinset_eq_degree, hu_deg4]
      let embL : Fin 6 ↪ Fin 6 × Fin 6 := ⟨fun w ↦ (u, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      let embR : Fin 6 ↪ Fin 6 × Fin 6 := ⟨fun w ↦ (w, u), fun _ _ h ↦ (Prod.mk.inj h).1⟩
      have hsub_Dn : (insert v Q').map embL ⊆ Dn := by
        intro p hp
        obtain ⟨w, hw, rfl⟩ := mem_map.mp hp
        change (u, w) ∈ Dn
        have hw_deg2 : G.degree w = 2 := by
          rcases mem_insert.mp hw with rfl | hw'; exacts [hv_deg2, hQ'_deg2 w hw']
        have hw_ne_u : w ≠ u := fun h ↦ by subst h; omega
        have hw_ne_r₁ : w ≠ r₁ := fun h ↦ by subst h; omega
        have huw : G.Adj u w := by
          rw [← G.mem_neighborFinset, hNu_eq]
          exact mem_erase.mpr ⟨hw_ne_r₁, mem_erase.mpr ⟨hw_ne_u, mem_univ w⟩⟩
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨by rw [hQ_eq']; simp,
          by rw [hQ_eq']; exact mem_insert_of_mem hw, hw_ne_u.symm⟩, huw, by dsimp only; omega⟩
      have hsub_Dn' : (insert v Q').map embR ⊆ Dn := by
        intro p hp
        obtain ⟨w, hw, rfl⟩ := mem_map.mp hp
        obtain ⟨hoff, huw, hsum_uw⟩ := mem_filter.mp (hsub_Dn (mem_map.mpr ⟨w, hw, rfl⟩))
        obtain ⟨huQ, hwQ, hne⟩ := mem_offDiag.mp hoff
        change u ∈ Q at huQ; change w ∈ Q at hwQ; change u ≠ w at hne
        change G.Adj u w at huw; change G.degree u + G.degree w = 6 at hsum_uw
        refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨hwQ, huQ, hne.symm⟩, huw.symm, ?_⟩
        change G.degree w + G.degree u = 6
        omega
      have hdisj_maps : Disjoint ((insert v Q').map embL) ((insert v Q').map embR) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨w, hw, rfl⟩ := mem_map.mp hp1
        obtain ⟨w', _, heq⟩ := mem_map.mp hp2
        have hw_eq : u = w := (Prod.mk.inj heq).2
        exact hu_not_vQ' (hw_eq.symm ▸ hw)
      have hcard_deg2 : #(insert v Q') = 3 := by
        rw [Finset.card_insert_of_notMem hv_not_Q', hQ'_card2]
      have h6_le : 6 ≤ #Dn := by
        calc 6 = #((insert v Q').map embL ∪ (insert v Q').map embR) := by
              rw [Finset.card_union_of_disjoint hdisj_maps, Finset.card_map, Finset.card_map,
                hcard_deg2]
          _ ≤ #Dn := Finset.card_le_card (Finset.union_subset hsub_Dn hsub_Dn')
      omega

/-- **Aigner's Fixed-Point Theorem (1969)**: for a finite simple graph `G` on a nonempty vertex
type `V`, `G.jumpGraph` is isomorphic to `G` if and only if `G` is isomorphic to `cycleGraph 5` or
to the `6`-vertex net graph `netGraph`. -/
theorem nonempty_jumpGraph_iso_self_iff {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    Nonempty (G.jumpGraph ≃g G) ↔
      Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g netGraph) := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · rintro ⟨φ⟩
    let ψ : G ≃g G.overFin rfl := G.overFinIso rfl
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    let φ' : (G.overFin rfl).jumpGraph ≃g G.overFin rfl :=
      ψ.symm.jumpGraph.trans (φ.trans ψ)
    rcases classify_over_fin hcard_pos (G.overFin rfl) φ' with hα | hβ
    · obtain ⟨α⟩ := hα
      exact Or.inl ⟨ψ.trans α⟩
    · obtain ⟨β⟩ := hβ
      exact Or.inr ⟨ψ.trans β⟩
  · rintro (hα | hβ)
    · obtain ⟨α⟩ := hα
      exact ⟨α.jumpGraph.trans (jumpGraphCycleFiveIso.trans α.symm)⟩
    · obtain ⟨β⟩ := hβ
      exact ⟨β.jumpGraph.trans (jumpGraphNetGraphIso.trans β.symm)⟩

/-- Line-graph complement formulation of Aigner's theorem: for a finite simple graph `G` on a
nonempty vertex type `V`, `G.lineGraphᶜ ≃g G` holds if and only if `G ≃g cycleGraph 5` or
`G ≃g netGraph`. -/
theorem nonempty_compl_lineGraph_iso_self_iff {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    Nonempty (G.lineGraphᶜ ≃g G) ↔
      Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g netGraph) := by
  rw [← G.jumpGraph_def]
  exact G.nonempty_jumpGraph_iso_self_iff

private def isoCompl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro a b
    simp [compl_adj, f.map_adj_iff]

private def complComplIso {V : Type*} (G : SimpleGraph V) : Gᶜᶜ ≃g G where
  toEquiv := Equiv.refl V
  map_rel_iff' := by simp

/-- Original line-graph formulation of Aigner's theorem: for a finite simple graph `G` on a
nonempty vertex type `V`, the line graph `G.lineGraph` is isomorphic to the complement `Gᶜ` if and
only if `G` is isomorphic to `cycleGraph 5` or `netGraph`. -/
theorem nonempty_lineGraph_iso_compl_iff {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    Nonempty (G.lineGraph ≃g Gᶜ) ↔
      Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g netGraph) := by
  rw [← G.nonempty_compl_lineGraph_iso_self_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨(isoCompl f).trans (complComplIso G)⟩,
    fun ⟨g⟩ ↦ ⟨(complComplIso G.lineGraph).symm.trans (isoCompl g)⟩⟩

end Aigner

end SimpleGraph
