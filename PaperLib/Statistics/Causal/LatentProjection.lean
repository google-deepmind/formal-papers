/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Causal.MSeparation

/-!
# Latent Projection of Directed Mixed Graphs

This module develops the Verma–Pearl–Evans **latent projection** (marginalization) operator
`Statistics.DirectedMixedGraph.latentProjection` on directed mixed graphs over arbitrary
universe-polymorphic vertex types `V : Type*` without finiteness or decidability hypotheses, all
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Collider-free walk monotonicity and polarity**: subwalk inheritance for `Walk.IsPath` and
   `Walk.IsColliderFree`, forward-directedness of any collider-free walk lacking an initial
   arrowhead (`Walk.IsColliderFree.isDirected_of_hasInitHead_eq_false`), and
   reverse-directedness of any collider-free walk lacking a terminal arrowhead
   (`Walk.IsColliderFree.isReverseDirected_of_hasTermHead_eq_false`).
2. **Latent projection, monotonicity, induced subgraphs, and ancestral sets**:
   `G.latentProjection S` encoding marginalized directed arcs via interior-latent directed paths
   and marginalized bidirected confounding edges via interior-latent collider-free paths with
   arrowheads at both endpoints; monotonicity in `G`; comparison
   `G.induce S ≤ G.latentProjection S` on ADMGs; and the identity
   `G.latentProjection A = G.induce A` whenever `G` is an ADMG and `A` is ancestral in `G`
   (including `Set.univ` and `G.ancestorSet S`).
3. **Directed reachability, ADMG closure, and familial ancestry preservation**: equivalence of
   positive-length and reflexive-transitive directed reachability in `G.latentProjection S` and
   `G` on ADMGs (`IsADMG.transGen_latentProjection_directed_iff`,
   `IsADMG.reflTransGen_latentProjection_directed_iff`), closure of `IsADMG` under arbitrary
   latent projection (`IsADMG.latentProjection`), and exact preservation of vertex-level and
   set-level strict and reflexive ancestors and descendants.
4. **Functoriality of iterated latent projections**: edge-level directed and bidirected
   equivalences identifying `(G.latentProjection S₁).latentProjection T` with
   `G.latentProjection (Subtype.val '' T)` (and preimage form for `S₂ ⊆ S₁`) on any ADMG `G`.
5. **Finite separating witnesses on `Fin 3`**: the latent-confounder fork DAG `forkDAGFinThree`
   ($0 \leftarrow 2 \rightarrow 1$), whose latent projection onto `{0, 1}` is the purely
   bidirected ADMG $0 \leftrightarrow 1$ (showing that `IsDAG` is not closed under latent
   projection while `IsADMG` is), and the mediating chain DAG `chainDAGFinThree`
   ($0 \to 2 \to 1$), whose latent projection onto `{0, 1}` synthesizes the direct arc $0 \to 1$
   with empty bidirected component.

## Main definitions

- `Statistics.DirectedMixedGraph.latentProjection`: latent projection `G(S)` of a directed mixed
  graph onto `S : Set V`.
- `Statistics.DirectedMixedGraph.forkDAGFinThree`: canonical three-vertex common-cause fork DAG
  $0 \leftarrow 2 \rightarrow 1$ on `Fin 3`.
- `Statistics.DirectedMixedGraph.chainDAGFinThree`: canonical three-vertex mediating chain DAG
  $0 \to 2 \to 1$ on `Fin 3`.

## Main results

- In `Statistics.DirectedMixedGraph.Walk`: `IsSubwalk.isPath`, `IsSubwalk.isColliderFree`,
  `IsColliderFree.isDirected_of_hasInitHead_eq_false`,
  `IsColliderFree.isReverseDirected_of_hasTermHead_eq_false`.
- `Statistics.DirectedMixedGraph.latentProjection_directed_adj`,
  `Statistics.DirectedMixedGraph.latentProjection_bidirected_adj`,
  `Statistics.DirectedMixedGraph.latentProjection_directed_adj_iff_exists_reflTransGen`,
  `Statistics.DirectedMixedGraph.latentProjection_bidirected_adj_iff_exists_reflTransGen`,
  `Statistics.DirectedMixedGraph.latentProjection_mono`,
  `Statistics.DirectedMixedGraph.IsADMG.induce_le_latentProjection`,
  `Statistics.DirectedMixedGraph.IsADMG.latentProjection_eq_induce_of_isAncestralSet`,
  `Statistics.DirectedMixedGraph.IsADMG.latentProjection_univ`.
- `Statistics.DirectedMixedGraph.transGen_latentProjection_directed_le`,
  `Statistics.DirectedMixedGraph.IsADMG.transGen_latentProjection_directed_iff`,
  `Statistics.DirectedMixedGraph.IsADMG.reflTransGen_latentProjection_directed_iff`,
  `Statistics.DirectedMixedGraph.IsADMG.latentProjection`,
  `Statistics.DirectedMixedGraph.IsADMG.mem_strictAncestors_latentProjection_iff`,
  `Statistics.DirectedMixedGraph.IsADMG.mem_strictDescendants_latentProjection_iff`,
  `Statistics.DirectedMixedGraph.IsADMG.mem_ancestors_latentProjection_iff`,
  `Statistics.DirectedMixedGraph.IsADMG.mem_descendants_latentProjection_iff`.
- In `Statistics.DirectedMixedGraph.IsADMG`:
  `latentProjection_latentProjection_directed_adj_iff`,
  `latentProjection_latentProjection_bidirected_adj_iff`,
  `latentProjection_preimage_directed_adj_iff`,
  `latentProjection_preimage_bidirected_adj_iff`.
- `Statistics.DirectedMixedGraph.not_isDAG_forkDAGFinThree_latentProjection`,
  `Statistics.DirectedMixedGraph.isDAG_chainDAGFinThree_latentProjection`.

## References

* T. S. Verma and J. Pearl, "Equivalence and Synthesis of Causal Models", *Proceedings of the
  6th Conference on Uncertainty in Artificial Intelligence* (UAI 1990), pp. 255–270,
  arXiv:1304.1108.
* T. S. Richardson, "Markov Properties for Acyclic Directed Mixed Graphs", *Scandinavian Journal
  of Statistics*, vol. 30, no. 1, pp. 145–157, 2003, doi:10.1111/1467-9469.00323.
* R. J. Evans, "Graphs for Margins of Bayesian Networks", *Scandinavian Journal of Statistics*,
  vol. 43, no. 3, pp. 625–648, 2016, doi:10.1111/sjos.12194.
* F. Richard Guo, Qingyuan Zhao, *Confounder selection via iterative graph expansion*,
  arXiv:2309.06053 (2023) (source licensed under CC BY 4.0).

## Tags

directed mixed graph, latent projection, ADMG, collider-free walk, causal graph
-/

public section

open Function Relation

namespace Statistics
namespace DirectedMixedGraph

section ColliderFreeWalks
variable {V : Type*}

namespace Walk
variable {G : DirectedMixedGraph V}

/-- Every prefix of a mixed path is a mixed path. -/
theorem IsPath.of_append_left {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hpq : (p.append q).IsPath) : p.IsPath := by
  induction p with
  | nil => exact isPath_nil
  | cons s r ih =>
    rw [isPath_iff, cons_append, support_cons, List.nodup_cons] at hpq
    rw [isPath_iff, support_cons, List.nodup_cons]
    exact ⟨fun ha ↦ hpq.1 ((mem_support_append_iff r q).mpr (.inl ha)),
      isPath_iff.mp (ih (isPath_iff.mpr hpq.2))⟩

/-- Every suffix of a mixed path is a mixed path. -/
theorem IsPath.of_append_right {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hpq : (p.append q).IsPath) : q.IsPath := by
  induction p with
  | nil => rwa [nil_append] at hpq
  | cons s r ih =>
    rw [isPath_iff, cons_append, support_cons, List.nodup_cons] at hpq
    exact ih (isPath_iff.mpr hpq.2)

/-- Every contiguous subwalk of a mixed path is a mixed path. -/
theorem IsSubwalk.isPath {x y u v : V} {q : G.Walk x y} {p : G.Walk u v}
    (hsub : q.IsSubwalk p) (hp : p.IsPath) : q.IsPath := by
  obtain ⟨p₁, p₂, rfl⟩ := isSubwalk_iff.mp hsub
  exact (hp.of_append_right).of_append_left

/-- Every contiguous subwalk of a collider-free walk is collider-free. -/
theorem IsSubwalk.isColliderFree {x y u v : V} {q : G.Walk x y} {p : G.Walk u v}
    (hsub : q.IsSubwalk p) (hp : p.IsColliderFree) : q.IsColliderFree := by
  rw [isColliderFree_iff, List.eq_nil_iff_forall_not_mem] at hp ⊢
  exact fun z hz ↦ hp z (hsub.colliders_subset hz)

/-- Every directed walk lacks an initial arrowhead (`hasInitHead = false`). -/
theorem IsDirected.hasInitHead_eq_false {u v : V} {p : G.Walk u v} (hp : p.IsDirected) :
    p.hasInitHead = false := by
  cases p with
  | nil => exact hasInitHead_nil
  | cons s _ =>
    rw [hasInitHead_cons]
    exact (isDirected_cons.mp hp).1.hasInitHead

/-- Every positive-length directed walk carries a terminal arrowhead (`hasTermHead = true`). -/
theorem IsDirected.hasTermHead_of_length_pos {u v : V} {p : G.Walk u v} (hp : p.IsDirected)
    (hl : 0 < p.length) : p.hasTermHead = true := by
  induction p with
  | nil => simp at hl
  | cons s q ih =>
    obtain ⟨hs, hq⟩ := isDirected_cons.mp hp
    cases q with
    | nil =>
      rw [hasTermHead_cons_nil]
      exact hs.hasTermHead
    | cons s₂ r =>
      rw [hasTermHead_cons_cons]
      exact ih hq (by simp)

/-- A collider-free walk with no initial arrowhead (`hasInitHead = false`) has every step oriented
forward (`IsDirected`). -/
theorem IsColliderFree.isDirected_of_hasInitHead_eq_false {u v : V} {p : G.Walk u v}
    (hcf : p.IsColliderFree) (hinit : p.hasInitHead = false) : p.IsDirected := by
  induction p with
  | nil => exact isDirected_nil
  | cons s₁ q ih =>
    rw [hasInitHead_cons] at hinit
    have hs₁ : s₁.IsFwd := Step.hasInitHead_eq_false_iff.mp hinit
    rw [isDirected_cons]
    refine ⟨hs₁, ?_⟩
    cases q with
    | nil => exact isDirected_nil
    | cons s₂ r =>
      rw [isColliderFree_iff, colliders_cons_cons, hs₁.hasTermHead, Bool.true_and] at hcf
      split_ifs at hcf with hs₂
      exact ih (isColliderFree_iff.mpr hcf) (by simpa using Bool.eq_false_iff.mpr hs₂)

/-- A collider-free walk with no terminal arrowhead (`hasTermHead = false`) has every step
oriented backward (`IsReverseDirected`). -/
theorem IsColliderFree.isReverseDirected_of_hasTermHead_eq_false {u v : V} {p : G.Walk u v}
    (hcf : p.IsColliderFree) (hterm : p.hasTermHead = false) : p.IsReverseDirected := by
  rw [← isDirected_reverse_iff]
  exact (isColliderFree_reverse_iff.mpr hcf).isDirected_of_hasInitHead_eq_false
    (by simpa using hterm)

end Walk

end ColliderFreeWalks

section DefinitionAndSubgraphs
variable {V : Type*}

private lemma hasTermHead_mono_walk {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V}
    (p : G₁.Walk u v) : (p.mono hle).hasTermHead = p.hasTermHead := by
  induction p with
  | nil => simp
  | cons s q ih =>
    cases q with
    | nil => simp
    | cons s₂ r =>
      rw [Walk.mono_cons, Walk.mono_cons, Walk.hasTermHead_cons_cons, Walk.hasTermHead_cons_cons,
        ← Walk.mono_cons, ih]

private lemma isDirected_mono_walk {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V}
    {p : G₁.Walk u v} (hp : p.IsDirected) : (p.mono hle).IsDirected :=
  (Walk.isColliderFree_iff.mpr
      (by rw [Walk.colliders_mono]; exact Walk.isColliderFree_iff.mp hp.isColliderFree))
    |>.isDirected_of_hasInitHead_eq_false
      (by rw [Walk.hasInitHead_mono]; exact hp.hasInitHead_eq_false)

/-- The **latent projection** (or **marginal graph**) `G.latentProjection S` of a directed mixed
graph `G` onto a vertex subset `S : Set V` (Verma & Pearl 1990; Evans 2016):
- `(G.latentProjection S).directed.Adj a b` holds iff there is a positive-length directed path in
  `G` from `a.1` to `b.1` whose strict interior vertices all lie outside `S`;
- `(G.latentProjection S).bidirected.Adj a b` holds iff there is a positive-length collider-free
  path in `G` between `a.1` and `b.1` carrying arrowheads into both endpoints
  (`hasInitHead = true` and `hasTermHead = true`) whose strict interior vertices all lie outside
  `S`. -/
def latentProjection (G : DirectedMixedGraph V) (S : Set V) : DirectedMixedGraph S where
  directed :=
    { Adj := fun a b ↦ ∃ p : G.Walk a.val b.val,
        0 < p.length ∧ p.IsPath ∧ p.IsDirected ∧ ∀ x ∈ p.interiorSupport, x ∉ S }
  bidirected :=
    { Adj := fun a b ↦ ∃ p : G.Walk a.val b.val,
        0 < p.length ∧ p.IsPath ∧ p.IsColliderFree ∧
          p.hasInitHead = true ∧ p.hasTermHead = true ∧ ∀ x ∈ p.interiorSupport, x ∉ S
      symm := ⟨fun _ _ ⟨p, hl, hp, hcf, hi, ht, hs⟩ ↦
        ⟨p.reverse, by simpa using hl, hp.reverse, Walk.isColliderFree_reverse_iff.mpr hcf,
          by simpa using ht, by simpa using hi, fun x hx ↦ hs x (by simpa using hx)⟩⟩
      loopless := ⟨fun _ ⟨_, hl, hp, _⟩ ↦ hp.ne_of_length_pos hl rfl⟩ }

/-- Characterization of directed adjacency in `G.latentProjection S` via interior-latent
directed paths in `G`. -/
@[simp, grind =] theorem latentProjection_directed_adj (G : DirectedMixedGraph V) (S : Set V)
    (a b : S) :
    (G.latentProjection S).directed.Adj a b ↔
      ∃ p : G.Walk a.val b.val,
        0 < p.length ∧ p.IsPath ∧ p.IsDirected ∧ ∀ x ∈ p.interiorSupport, x ∉ S := by rfl

/-- Characterization of bidirected adjacency in `G.latentProjection S` via interior-latent
collider-free paths in `G` with arrowheads at both endpoints. -/
@[simp, grind =] theorem latentProjection_bidirected_adj (G : DirectedMixedGraph V) (S : Set V)
    (a b : S) :
    (G.latentProjection S).bidirected.Adj a b ↔
      ∃ p : G.Walk a.val b.val,
        0 < p.length ∧ p.IsPath ∧ p.IsColliderFree ∧
          p.hasInitHead = true ∧ p.hasTermHead = true ∧ ∀ x ∈ p.interiorSupport, x ∉ S := by rfl

/-- The directed component of any latent projection is loopless. -/
theorem isLoopless_latentProjection_directed (G : DirectedMixedGraph V) (S : Set V) :
    (G.latentProjection S).directed.IsLoopless :=
  Digraph.isLoopless_iff.mpr fun _ ⟨_, hl, hp, _⟩ ↦ hp.ne_of_length_pos hl rfl

/-- The latent projection of the empty mixed graph `⊥` onto any subset `S` is `⊥`. -/
@[simp] theorem bot_latentProjection (S : Set V) :
    (⊥ : DirectedMixedGraph V).latentProjection S = ⊥ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  · simp only [latentProjection_directed_adj, bot_directed, Digraph.bot_adj, iff_false]
    rintro ⟨p, hl, _⟩
    cases p with
    | nil => simp at hl
    | cons s _ => cases s with | fwd h | bwd h | bidir h => simp at h
  · simp only [latentProjection_bidirected_adj, bot_bidirected, SimpleGraph.bot_adj, iff_false]
    rintro ⟨p, hl, _⟩
    cases p with
    | nil => simp at hl
    | cons s _ => cases s with | fwd h | bwd h | bidir h => simp at h

/-- Latent projection is monotone with respect to spanning mixed subgraph inclusion `G₁ ≤ G₂`. -/
@[gcongr] theorem latentProjection_mono {G₁ G₂ : DirectedMixedGraph V} (h : G₁ ≤ G₂)
    (S : Set V) : G₁.latentProjection S ≤ G₂.latentProjection S := by
  rw [le_iff]
  refine ⟨fun a b ⟨p, hl, hp, hdir, hs⟩ ↦ ⟨p.mono h, by simpa using hl, hp.mono h,
      isDirected_mono_walk h hdir, fun x hx ↦ hs x (by simpa using hx)⟩,
    fun a b ⟨p, hl, hp, hcf, hi, ht, hs⟩ ↦ ⟨p.mono h, by simpa using hl, hp.mono h,
      Walk.isColliderFree_iff.mpr
        (by rw [Walk.colliders_mono]; exact Walk.isColliderFree_iff.mp hcf),
      by simpa using hi, by rw [hasTermHead_mono_walk]; exact ht,
      fun x hx ↦ hs x (by simpa using hx)⟩⟩

/-- Any direct arc `G.directed.Adj a.1 b.1` between distinct vertices `a ≠ b` in `S` persists in
`G.latentProjection S`. -/
theorem directed_adj_latentProjection_of_adj {G : DirectedMixedGraph V} {S : Set V} {a b : S}
    (hne : a ≠ b) (h : G.directed.Adj a.val b.val) :
    (G.latentProjection S).directed.Adj a b :=
  ⟨.single (.fwd h), by simp, Walk.isPath_cons_nil_iff.mpr (Subtype.coe_ne_coe.mpr hne),
    by simp, by simp⟩

/-- Any bidirected edge `G.bidirected.Adj a.1 b.1` between vertices in `S` persists in
`G.latentProjection S`. -/
theorem bidirected_adj_latentProjection_of_adj {G : DirectedMixedGraph V} {S : Set V} {a b : S}
    (h : G.bidirected.Adj a.val b.val) :
    (G.latentProjection S).bidirected.Adj a b :=
  ⟨.single (.bidir h), by simp, Walk.isPath_cons_nil_iff.mpr h.ne,
    Walk.isColliderFree_cons_nil _, by simp, by simp, by simp⟩

/-- The induced bidirected subgraph `(G.induce S).bidirected` is always a spanning subgraph of
`(G.latentProjection S).bidirected`. -/
theorem bidirected_induce_le_latentProjection (G : DirectedMixedGraph V) (S : Set V) :
    (G.induce S).bidirected ≤ (G.latentProjection S).bidirected :=
  fun _ _ hadj ↦ bidirected_adj_latentProjection_of_adj
    (SimpleGraph.induce_adj.mp (G.induce_bidirected S ▸ hadj))

/-- On any ADMG `G`, the induced mixed subgraph `G.induce S` is a spanning mixed subgraph of
`G.latentProjection S`. -/
theorem IsADMG.induce_le_latentProjection {G : DirectedMixedGraph V} (hG : G.IsADMG)
    (S : Set V) : G.induce S ≤ G.latentProjection S := by
  rw [le_iff]
  refine ⟨fun a b hadj ↦ ?_, bidirected_induce_le_latentProjection G S⟩
  have hadj' : G.directed.Adj a.val b.val := Digraph.induce_adj.mp (G.induce_directed S ▸ hadj)
  have hne : a ≠ b := fun heq ↦ hG.step_ne (.fwd hadj') (congrArg Subtype.val heq)
  exact directed_adj_latentProjection_of_adj hne hadj'

private lemma mem_of_isAncestralSet_of_transGen {G : DirectedMixedGraph V} {A : Set V}
    (hA : G.IsAncestralSet A) {u v : V} (huv : TransGen G.directed.Adj u v) (hv : v ∈ A) :
    u ∈ A := by
  rw [← isAncestralSet_iff_ancestorSet_eq.mp hA]
  exact mem_ancestorSet_iff.mpr (.inl (mem_strictAncestorSet_iff.mpr ⟨v, hv, huv⟩))

/-- Whenever `A` is an ancestral vertex set in `G`, `G.latentProjection A` is a spanning mixed
subgraph of `G.induce A`. -/
theorem IsAncestralSet.latentProjection_le_induce {G : DirectedMixedGraph V} {A : Set V}
    (hA : G.IsAncestralSet A) : G.latentProjection A ≤ G.induce A := by
  rw [le_iff]
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ⟨p, hl, _, hdir, hint⟩ ↦ ?_,
    fun ⟨a, ha⟩ ⟨b, hb⟩ ⟨p, hl, _, hcf, hinit, hterm, hint⟩ ↦ ?_⟩
  · cases p with
    | nil => simp at hl
    | @cons _ m _ s₁ q =>
      obtain ⟨hs₁, hq⟩ := Walk.isDirected_cons.mp hdir
      cases q with
      | nil =>
        rw [induce_directed, Digraph.induce_adj]
        exact hs₁.adj
      | cons s₂ r =>
        have hmA : m ∈ A := mem_of_isAncestralSet_of_transGen hA
          (hq.transGen (by simp)) hb
        exact (hint m (by simp) hmA).elim
  · cases p with
    | nil => simp at hl
    | @cons _ m _ s₁ q =>
      rw [Walk.hasInitHead_cons] at hinit
      cases q with
      | nil =>
        rw [Walk.hasTermHead_cons_nil] at hterm
        rw [induce_bidirected, SimpleGraph.induce_adj]
        exact (Step.isBidir_iff_hasInitHead_and_hasTermHead.mpr ⟨hinit, hterm⟩).adj
      | cons s₂ r =>
        have hm_not : m ∉ A := hint m (by simp)
        cases s₁ with
        | fwd _ => simp at hinit
        | bwd hadj => exact (hm_not (isAncestralSet_iff.mp hA hadj ha)).elim
        | bidir _ =>
          rw [Walk.isColliderFree_iff, Walk.colliders_cons_cons, Step.hasTermHead_bidir,
            Bool.true_and] at hcf
          split_ifs at hcf with hs₂
          have hq_dir : (Walk.cons s₂ r).IsDirected :=
            (Walk.isColliderFree_iff.mpr hcf).isDirected_of_hasInitHead_eq_false
              (by simpa using Bool.eq_false_iff.mpr hs₂)
          exact (hm_not (mem_of_isAncestralSet_of_transGen hA
            (hq_dir.transGen (by simp)) hb)).elim

/-- **Ancestral Marginalization Identity**: for any ADMG `G` and any ancestral set `A` in `G`, the
latent projection onto `A` coincides with the induced mixed subgraph `G.induce A`. -/
theorem IsADMG.latentProjection_eq_induce_of_isAncestralSet {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {A : Set V} (hA : G.IsAncestralSet A) :
    G.latentProjection A = G.induce A :=
  le_antisymm hA.latentProjection_le_induce (hG.induce_le_latentProjection A)

/-- Marginalizing an ADMG onto `Set.univ` coincides with `G.induce Set.univ`. -/
theorem IsADMG.latentProjection_univ {G : DirectedMixedGraph V} (hG : G.IsADMG) :
    G.latentProjection Set.univ = G.induce Set.univ :=
  hG.latentProjection_eq_induce_of_isAncestralSet G.isAncestralSet_univ

/-- Marginalizing an ADMG onto any reflexive ancestral hull `G.ancestorSet S` coincides with the
induced subgraph `G.induce (G.ancestorSet S)`. -/
theorem IsADMG.latentProjection_ancestorSet {G : DirectedMixedGraph V} (hG : G.IsADMG)
    (S : Set V) : G.latentProjection (G.ancestorSet S) = G.induce (G.ancestorSet S) :=
  hG.latentProjection_eq_induce_of_isAncestralSet (G.isAncestralSet_ancestorSet S)

end DefinitionAndSubgraphs

section TrekCharacterization
variable {V : Type*}

private lemma walk_isDirected_to_reflTransGen_avoiding {G : DirectedMixedGraph V}
    {S : Set V} {z b : V} (q : G.Walk z b) (hq : q.IsDirected)
    (hsupp : ∀ x ∈ q.interiorSupport, x ∉ S) (hz : 0 < q.length → z ∉ S) :
    ReflTransGen (fun x y ↦ x ∉ S ∧ G.directed.Adj x y) z b := by
  induction q with
  | nil => exact .refl
  | @cons a m v s r ih =>
    obtain ⟨hs, hr⟩ := Walk.isDirected_cons.mp hq
    refine .head ⟨hz (by simp), hs.adj⟩ (ih hr ?_ ?_)
    · cases r with
      | nil => intro _ hx; simp at hx
      | cons _ _ =>
        intro x hx
        exact hsupp x (by rw [Walk.interiorSupport_cons_cons]; exact List.mem_cons_of_mem _ hx)
    · cases r with
      | nil => intro hr_pos; simp at hr_pos
      | cons _ _ =>
        intro _
        exact hsupp m (by rw [Walk.interiorSupport_cons_cons]; exact List.mem_cons_self)

private lemma exists_isDirected_tail_of_mem_support {G : DirectedMixedGraph V}
    {a u v : V} (w : G.Walk u v) (hw_path : w.IsPath) (hw_dir : w.IsDirected)
    (ha : a ∈ w.support) :
    ∃ q : G.Walk a v, q.IsPath ∧ q.IsDirected ∧ q.interiorSupport ⊆ w.interiorSupport ∧
      q.length ≤ w.length := by
  induction w with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at ha; subst ha
    exact ⟨.nil, Walk.isPath_nil, Walk.isDirected_nil, List.Subset.refl _, le_rfl⟩
  | @cons x y v s r ih =>
    rw [Walk.support_cons, List.mem_cons] at ha
    rcases ha with rfl | har
    · exact ⟨.cons s r, hw_path, hw_dir, List.Subset.refl _, le_rfl⟩
    · have hr_path : r.IsPath := by
        rw [Walk.isPath_iff]
        rw [Walk.isPath_iff, Walk.support_cons] at hw_path
        exact hw_path.of_cons
      obtain ⟨q, hq_path, hq_dir, hq_sub, _⟩ := ih hr_path (Walk.isDirected_cons.mp hw_dir).2 har
      refine ⟨q, hq_path, hq_dir, fun z hz ↦ ?_, by simp; omega⟩
      cases r with
      | nil => exact absurd (hq_sub hz) (by simp)
      | cons _ _ =>
        rw [Walk.interiorSupport_cons_cons]
        exact List.mem_cons_of_mem _ (hq_sub hz)

private lemma exists_isPath_isDirected_of_reflTransGen_avoiding {G : DirectedMixedGraph V}
    {S : Set V} {x y : V} (h : ReflTransGen (fun u v ↦ u ∉ S ∧ G.directed.Adj u v) x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.IsDirected ∧ (∀ z ∈ p.interiorSupport, z ∉ S) ∧
      (0 < p.length → x ∉ S) := by
  refine ReflTransGen.head_induction_on h
    ⟨.nil, Walk.isPath_nil, Walk.isDirected_nil, fun _ hz ↦ by simp at hz,
      fun hl ↦ by simp at hl⟩ ?_
  intro a b hab _ ih
  obtain ⟨q, hq_path, hq_dir, hq_int, hq_start⟩ := ih
  classical
  by_cases haq : a ∈ q.support
  · obtain ⟨q', hq'_path, hq'_dir, hq'_sub, _⟩ :=
      exists_isDirected_tail_of_mem_support q hq_path hq_dir haq
    exact ⟨q', hq'_path, hq'_dir, fun z hz ↦ hq_int z (hq'_sub hz), fun _ ↦ hab.1⟩
  · refine ⟨.cons (.fwd hab.2) q, ?_, Walk.isDirected_cons.mpr ⟨by simp, hq_dir⟩, ?_, fun _ ↦ hab.1⟩
    · rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons]
      exact ⟨haq, Walk.isPath_iff.mp hq_path⟩
    · cases q with
      | nil => intro _ hz; simp at hz
      | cons sq rq =>
        intro z hz
        rw [Walk.interiorSupport_cons_cons, List.mem_cons] at hz
        rcases hz with rfl | hzr
        · exact hq_start (by simp)
        · exact hq_int z hzr

private lemma directed_path_split_first {G : DirectedMixedGraph V} {S : Set V} {u v : V}
    (p : G.Walk u v) (hp_pos : 0 < p.length) (hp_dir : p.IsDirected)
    (hp_int : ∀ x ∈ p.interiorSupport, x ∉ S) :
    ∃ z : V, G.directed.Adj u z ∧ ReflTransGen (fun x y ↦ x ∉ S ∧ G.directed.Adj x y) z v := by
  cases p with
  | nil => simp at hp_pos
  | @cons _ z _ s q =>
    obtain ⟨hs, hq⟩ := Walk.isDirected_cons.mp hp_dir
    refine ⟨z, hs.adj, walk_isDirected_to_reflTransGen_avoiding q hq ?_ ?_⟩
    · cases q with
      | nil => intro _ hx; simp at hx
      | cons _ _ =>
        intro x hx
        exact hp_int x (by rw [Walk.interiorSupport_cons_cons]; exact List.mem_cons_of_mem _ hx)
    · cases q with
      | nil => intro h; simp at h
      | cons _ _ =>
        intro _
        exact hp_int z (by rw [Walk.interiorSupport_cons_cons]; exact List.mem_cons_self)

/-- **Trek-chain characterization of directed latent-projection arcs**: for arbitrary (not
necessarily acyclic) `G`, `(G.latentProjection S).directed.Adj a b` holds if and only if `a ≠ b`
and there is a direct arc `G.directed.Adj a.1 z` followed by a directed chain from `z` to `b.1`
whose non-terminal vertices all lie outside `S`. -/
theorem latentProjection_directed_adj_iff_exists_reflTransGen (G : DirectedMixedGraph V)
    (S : Set V) (a b : S) :
    (G.latentProjection S).directed.Adj a b ↔
      a ≠ b ∧ ∃ z : V, G.directed.Adj a.val z ∧
        ReflTransGen (fun x y ↦ x ∉ S ∧ G.directed.Adj x y) z b.val := by
  rw [latentProjection_directed_adj]
  constructor
  · rintro ⟨p, hp_pos, hp_path, hp_dir, hp_int⟩
    exact ⟨fun heq ↦ hp_path.ne_of_length_pos hp_pos (congrArg Subtype.val heq),
      directed_path_split_first p hp_pos hp_dir hp_int⟩
  · rintro ⟨hne, z, haz, hzb⟩
    obtain ⟨q, hq_path, hq_dir, hq_int, hq_start⟩ :=
      exists_isPath_isDirected_of_reflTransGen_avoiding hzb
    by_cases haq : a.val ∈ q.support
    · obtain ⟨q', hq'_path, hq'_dir, hq'_sub, _⟩ :=
        exists_isDirected_tail_of_mem_support q hq_path hq_dir haq
      exact ⟨q', Walk.length_pos_of_ne (Subtype.coe_ne_coe.mpr hne) q',
        hq'_path, hq'_dir, fun x hx ↦ hq_int x (hq'_sub hx)⟩
    · refine ⟨.cons (.fwd haz) q, by simp, ?_, Walk.isDirected_cons.mpr ⟨by simp, hq_dir⟩, ?_⟩
      · rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons]
        exact ⟨haq, Walk.isPath_iff.mp hq_path⟩
      · cases q with
        | nil => intro _ hx; simp at hx
        | cons _ _ =>
          intro x hx
          rw [Walk.interiorSupport_cons_cons, List.mem_cons] at hx
          rcases hx with rfl | hxq
          · exact hq_start (by simp)
          · exact hq_int x hxq

private lemma isPath_append_of_disjoint {G : DirectedMixedGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z ∈ p.support, z ∈ q.support → z = v) : (p.append q).IsPath := by
  induction p with
  | nil => simpa using hq
  | @cons a m v s r ih =>
    rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp
    rw [Walk.cons_append, Walk.isPath_iff, Walk.support_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · rw [Walk.mem_support_append_iff]
      rintro (har | haq)
      · exact hp.1 har
      · have hav : a = v := hdisj a (by simp) haq
        exact hp.1 (hav ▸ r.end_mem_support)
    · exact Walk.isPath_iff.mp (ih (Walk.isPath_iff.mpr hp.2) hq fun z hzr hzq ↦
        hdisj z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hzr) hzq)

private lemma notMem_of_mem_support {G : DirectedMixedGraph V} {S : Set V}
    {u v : V} {p : G.Walk u v} (hu : 0 < p.length → u ∉ S)
    (hint : ∀ x ∈ p.interiorSupport, x ∉ S) {z : V} (hz : z ∈ p.support) (hzv : z ≠ v) :
    z ∉ S := by
  cases p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact (hzv hz).elim
  | cons _ _ =>
    rw [Walk.mem_support_iff_of_length_pos (by simp)] at hz
    rcases hz with rfl | hz' | rfl
    · exact hu (by simp)
    · exact hint z hz'
    · exact (hzv rfl).elim

private lemma colliderFree_bidir_or_peak {G : DirectedMixedGraph V} {S : Set V} :
    ∀ {a b : V} (p : G.Walk a b), 0 < p.length → p.IsColliderFree →
      p.hasInitHead = true → p.hasTermHead = true → (∀ x ∈ p.interiorSupport, x ∉ S) →
      (∃ l ∉ S,
          ReflTransGen (fun x y ↦ x ∉ S ∧ G.directed.Adj x y) l a ∧
          ReflTransGen (fun x y ↦ x ∉ S ∧ G.directed.Adj x y) l b) ∨
        (∃ x y : V, G.bidirected.Adj x y ∧
          ReflTransGen (fun u v ↦ u ∉ S ∧ G.directed.Adj u v) x a ∧
          ReflTransGen (fun u v ↦ u ∉ S ∧ G.directed.Adj u v) y b)
  | _, _, .nil, hpos, _, _, _, _ => by simp at hpos
  | a, b, .cons s .nil, _, _, hinit, hterm, _ => by
    rw [Walk.hasInitHead_cons] at hinit
    rw [Walk.hasTermHead_cons_nil] at hterm
    exact .inr ⟨a, b, (Step.isBidir_iff_hasInitHead_and_hasTermHead.mpr ⟨hinit, hterm⟩).adj,
      .refl, .refl⟩
  | a, b, .cons s (.cons s₂ r), _, hcf, hinit, hterm, hint => by
    have hmS : _ ∉ S := hint _ (by rw [Walk.interiorSupport_cons_cons]; exact List.mem_cons_self)
    have hq_int : ∀ x ∈ (Walk.cons s₂ r).interiorSupport, x ∉ S := fun x hx ↦
      hint x (by rw [Walk.interiorSupport_cons_cons]; exact List.mem_cons_of_mem _ hx)
    rw [Walk.hasInitHead_cons] at hinit
    rw [Walk.isColliderFree_iff, Walk.colliders_cons_cons] at hcf
    cases s with
    | fwd _ => simp at hinit
    | bidir hadj =>
      rw [Step.hasTermHead_bidir, Bool.true_and] at hcf
      split_ifs at hcf with hs₂
      have hq_dir : (Walk.cons s₂ r).IsDirected :=
        (Walk.isColliderFree_iff.mpr hcf).isDirected_of_hasInitHead_eq_false
          (by simpa using Bool.eq_false_iff.mpr hs₂)
      exact .inr ⟨a, _, hadj, .refl,
        walk_isDirected_to_reflTransGen_avoiding _ hq_dir hq_int fun _ ↦ hmS⟩
    | bwd hadj =>
      cases hq_init : (Walk.cons s₂ r).hasInitHead
      · have hcf' : (Walk.cons s₂ r).IsColliderFree := by
          rw [Walk.hasInitHead_cons] at hq_init
          rw [Step.hasTermHead_bwd, Bool.false_and] at hcf
          simpa [Walk.isColliderFree_iff] using hcf
        have hq_dir : (Walk.cons s₂ r).IsDirected :=
          hcf'.isDirected_of_hasInitHead_eq_false hq_init
        exact .inl ⟨_, hmS, ReflTransGen.single ⟨hmS, hadj⟩,
          walk_isDirected_to_reflTransGen_avoiding _ hq_dir hq_int fun _ ↦ hmS⟩
      · have hcf' : (Walk.cons s₂ r).IsColliderFree := by
          rw [Step.hasTermHead_bwd, Bool.false_and] at hcf
          simpa [Walk.isColliderFree_iff] using hcf
        rw [Walk.hasTermHead_cons_cons] at hterm
        rcases colliderFree_bidir_or_peak _ (by simp) hcf' hq_init hterm hq_int with
          ⟨l, hlS, hla, hlb⟩ | ⟨x, y, hxy, hxa, hyb⟩
        · exact .inl ⟨l, hlS, hla.tail ⟨hmS, hadj⟩, hlb⟩
        · exact .inr ⟨x, y, hxy, hxa.tail ⟨hmS, hadj⟩, hyb⟩

private lemma isColliderFree_reverse_append_directed {G : DirectedMixedGraph V}
    {l a b : V} {p₁ : G.Walk l a} {p₂ : G.Walk l b} (hp₁ : p₁.IsDirected) (hp₂ : p₂.IsDirected)
    (hl₁ : 0 < p₁.length) (hl₂ : 0 < p₂.length) :
    (p₁.reverse.append p₂).IsColliderFree ∧ (p₁.reverse.append p₂).hasInitHead = true ∧
      (p₁.reverse.append p₂).hasTermHead = true := by
  have hlen₁ : 0 < p₁.reverse.length := by simpa using hl₁
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isColliderFree_iff, Walk.colliders_append hlen₁ hl₂,
      Walk.isColliderFree_iff.mp (Walk.isColliderFree_reverse_iff.mpr hp₁.isColliderFree),
      Walk.isColliderFree_iff.mp hp₂.isColliderFree,
      Walk.hasTermHead_reverse, hp₁.hasInitHead_eq_false, Bool.false_and]
    rfl
  · rw [Walk.hasInitHead_append_of_length_pos p₂ hlen₁]
    simpa using hp₁.hasTermHead_of_length_pos hl₁
  · rw [Walk.hasTermHead_append_of_length_pos p₁.reverse hl₂]
    exact hp₂.hasTermHead_of_length_pos hl₂

private lemma exists_bidir_path_from_peak {G : DirectedMixedGraph V} {S : Set V}
    {a b : V} (haS : a ∈ S) (hbS : b ∈ S) (hne : a ≠ b) :
    ∀ (n : ℕ) {l : V}, l ∉ S →
      ∀ (p₁ : G.Walk l a) (p₂ : G.Walk l b),
        p₁.length ≤ n → p₁.IsPath → p₁.IsDirected → (∀ z ∈ p₁.interiorSupport, z ∉ S) →
        p₂.IsPath → p₂.IsDirected → (∀ z ∈ p₂.interiorSupport, z ∉ S) →
        ∃ p : G.Walk a b, 0 < p.length ∧ p.IsPath ∧ p.IsColliderFree ∧
          p.hasInitHead = true ∧ p.hasTermHead = true ∧ ∀ x ∈ p.interiorSupport, x ∉ S := by
  intro n
  induction n with
  | zero =>
    intro l hlS p₁ _ hlen _ _ _ _ _ _
    cases p₁ with
    | nil => exact (hlS haS).elim
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro l hlS p₁ p₂ hlen hp₁_path hp₁_dir hp₁_int hp₂_path hp₂_dir hp₂_int
    cases p₁ with
    | nil => exact (hlS haS).elim
    | @cons _ m _ s₁ q₁ =>
      have hl₁ : 0 < (Walk.cons s₁ q₁).length := by simp
      have hl₂ : 0 < p₂.length := Walk.length_pos_of_ne (fun (h : l = b) ↦ hlS (h ▸ hbS)) p₂
      classical
      by_cases hinter : ∃ z ∈ q₁.support, z ∈ p₂.support
      · obtain ⟨z, hzq₁, hzp₂⟩ := hinter
        have hq₁_path : q₁.IsPath := by
          rw [Walk.isPath_iff]
          rw [Walk.isPath_iff, Walk.support_cons] at hp₁_path
          exact hp₁_path.of_cons
        have hq₁_dir : q₁.IsDirected := (Walk.isDirected_cons.mp hp₁_dir).2
        have hq₁_int : ∀ t ∈ q₁.interiorSupport, t ∉ S := by
          cases q₁ with
          | nil => intro _ ht; simp at ht
          | cons _ _ =>
            intro t ht
            exact hp₁_int t (by
              rw [Walk.interiorSupport_cons_cons]
              exact List.mem_cons_of_mem _ ht)
        have hzb : z ≠ b := by
          intro hzb; subst hzb
          have hz_not : z ∉ q₁.support := fun hmem ↦
            notMem_of_mem_support (fun _ ↦ hp₁_int m (by
              cases q₁ with
              | nil => simp at hzq₁; exact (hne hzq₁.symm).elim
              | cons _ _ => rw [Walk.interiorSupport_cons_cons]; exact List.mem_cons_self))
              hq₁_int hmem hne.symm hbS
          exact hz_not hzq₁
        have hzS : z ∉ S := notMem_of_mem_support (fun _ ↦ hlS) hp₂_int hzp₂ hzb
        obtain ⟨q₁', hq₁'_path, hq₁'_dir, hq₁'_sub, _⟩ :=
          exists_isDirected_tail_of_mem_support q₁ hq₁_path hq₁_dir hzq₁
        obtain ⟨p₂', hp₂'_path, hp₂'_dir, hp₂'_sub, _⟩ :=
          exists_isDirected_tail_of_mem_support p₂ hp₂_path hp₂_dir hzp₂
        have hlen' : q₁'.length ≤ n := by simp only [Walk.length_cons] at hlen; omega
        exact ih hzS q₁' p₂' hlen' hq₁'_path hq₁'_dir (fun t ht ↦ hq₁_int t (hq₁'_sub ht))
          hp₂'_path hp₂'_dir (fun t ht ↦ hp₂_int t (hp₂'_sub ht))
      · refine ⟨(Walk.cons s₁ q₁).reverse.append p₂, by simp, ?_, ?_⟩
        · refine isPath_append_of_disjoint hp₁_path.reverse hp₂_path fun z hz₁ hz₂ ↦ ?_
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hz₁
          rcases hz₁ with rfl | hzq₁
          · rfl
          · exact (hinter ⟨z, hzq₁, hz₂⟩).elim
        · obtain ⟨hcf, hi, ht⟩ := isColliderFree_reverse_append_directed hp₁_dir hp₂_dir hl₁ hl₂
          refine ⟨hcf, hi, ht, fun x hx ↦ ?_⟩
          rw [Walk.interiorSupport_append (by simp) hl₂, List.mem_append,
            List.mem_cons, Walk.interiorSupport_reverse, List.mem_reverse] at hx
          rcases hx with hx | rfl | hx
          · exact hp₁_int x hx
          · exact hlS
          · exact hp₂_int x hx

/-- **Trek characterization of bidirected latent-projection edges**: for arbitrary (not necessarily
acyclic) `G`, `(G.latentProjection S).bidirected.Adj a b` holds if and only if `a ≠ b` and either
`a.1, b.1` share a latent ancestor `l ∉ S` via directed chains avoiding `S`, or there is a
bidirected edge `x ↔ y` with directed chains `x →* a.1` and `y →* b.1` avoiding `S` at all
non-terminal vertices. -/
theorem latentProjection_bidirected_adj_iff_exists_reflTransGen (G : DirectedMixedGraph V)
    (S : Set V) (a b : S) :
    (G.latentProjection S).bidirected.Adj a b ↔
      a ≠ b ∧
        ((∃ l ∉ S,
            ReflTransGen (fun x y ↦ x ∉ S ∧ G.directed.Adj x y) l a.val ∧
            ReflTransGen (fun x y ↦ x ∉ S ∧ G.directed.Adj x y) l b.val) ∨
          ∃ x y : V, G.bidirected.Adj x y ∧
            ReflTransGen (fun u v ↦ u ∉ S ∧ G.directed.Adj u v) x a.val ∧
            ReflTransGen (fun u v ↦ u ∉ S ∧ G.directed.Adj u v) y b.val) := by
  rw [latentProjection_bidirected_adj]
  constructor
  · rintro ⟨p, hp_pos, hp_path, hp_cf, hp_init, hp_term, hp_int⟩
    exact ⟨fun heq ↦ hp_path.ne_of_length_pos hp_pos (congrArg Subtype.val heq),
      colliderFree_bidir_or_peak p hp_pos hp_cf hp_init hp_term hp_int⟩
  · rintro ⟨hne, ⟨l, hlS, hla, hlb⟩ | ⟨x, y, hxy, hxa, hyb⟩⟩
    · obtain ⟨p₁, hp₁_path, hp₁_dir, hp₁_int, _⟩ :=
        exists_isPath_isDirected_of_reflTransGen_avoiding hla
      obtain ⟨p₂, hp₂_path, hp₂_dir, hp₂_int, _⟩ :=
        exists_isPath_isDirected_of_reflTransGen_avoiding hlb
      exact exists_bidir_path_from_peak a.property b.property
          (Subtype.coe_ne_coe.mpr hne) p₁.length hlS
        p₁ p₂ le_rfl hp₁_path hp₁_dir hp₁_int hp₂_path hp₂_dir hp₂_int
    · obtain ⟨p₁, hp₁_path, hp₁_dir, hp₁_int, hp₁_start⟩ :=
        exists_isPath_isDirected_of_reflTransGen_avoiding hxa
      obtain ⟨p₂, hp₂_path, hp₂_dir, hp₂_int, hp₂_start⟩ :=
        exists_isPath_isDirected_of_reflTransGen_avoiding hyb
      classical
      by_cases hinter : ∃ z ∈ p₁.support, z ∈ p₂.support
      · obtain ⟨z, hzp₁, hzp₂⟩ := hinter
        have hza : z ≠ a.val := by
          intro hza; subst hza
          exact notMem_of_mem_support hp₂_start hp₂_int hzp₂ (Subtype.coe_ne_coe.mpr hne) a.property
        have hzS : z ∉ S := notMem_of_mem_support hp₁_start hp₁_int hzp₁ hza
        obtain ⟨p₁', hp₁'_path, hp₁'_dir, hp₁'_sub, _⟩ :=
          exists_isDirected_tail_of_mem_support p₁ hp₁_path hp₁_dir hzp₁
        obtain ⟨p₂', hp₂'_path, hp₂'_dir, hp₂'_sub, _⟩ :=
          exists_isDirected_tail_of_mem_support p₂ hp₂_path hp₂_dir hzp₂
        exact exists_bidir_path_from_peak a.property b.property
            (Subtype.coe_ne_coe.mpr hne) p₁'.length hzS
          p₁' p₂' le_rfl hp₁'_path hp₁'_dir (fun t ht ↦ hp₁_int t (hp₁'_sub ht))
          hp₂'_path hp₂'_dir (fun t ht ↦ hp₂_int t (hp₂'_sub ht))
      · let q : G.Walk x b.val := .cons (.bidir hxy) p₂
        have hq_path : q.IsPath := by
          rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons]
          exact ⟨fun hx_mem ↦ hinter ⟨x, p₁.start_mem_support, hx_mem⟩, Walk.isPath_iff.mp hp₂_path⟩
        have hq_cf : q.IsColliderFree := by
          cases p₂ with
          | nil => exact Walk.isColliderFree_cons_nil _
          | cons s₂ r₂ =>
            rw [Walk.isColliderFree_iff, Walk.colliders_cons_cons, Step.hasTermHead_bidir,
              Bool.true_and]
            have hs₂ : s₂.hasInitHead = false :=
              Step.hasInitHead_eq_false_iff.mpr (Walk.isDirected_cons.mp hp₂_dir).1
            simpa [hs₂] using Walk.isColliderFree_iff.mp hp₂_dir.isColliderFree
        have hq_term : q.hasTermHead = true := by
          cases p₂ with
          | nil => simp [q]
          | cons _ _ =>
            rw [Walk.hasTermHead_cons_cons]
            exact hp₂_dir.hasTermHead_of_length_pos (by simp)
        let p : G.Walk a.val b.val := p₁.reverse.append q
        refine ⟨p, by simp [p, q], ?_, ?_, ?_, ?_, ?_⟩
        · refine isPath_append_of_disjoint hp₁_path.reverse hq_path fun z hz₁ hz₂ ↦ ?_
          rw [Walk.support_reverse, List.mem_reverse] at hz₁
          rw [Walk.support_cons, List.mem_cons] at hz₂
          rcases hz₂ with rfl | hz₂
          · rfl
          · exact (hinter ⟨z, hz₁, hz₂⟩).elim
        · cases hlen₁ : p₁.length with
          | zero =>
            have hx : x = a.val := Walk.eq_of_length_eq_zero hlen₁
            subst hx
            have hp₁_nil : p₁ = .nil := by
              cases p₁ with | nil => rfl | cons _ _ => simp at hlen₁
            simpa [p, hp₁_nil] using hq_cf
          | succ k =>
            have hl₁ : 0 < p₁.reverse.length := by simp [hlen₁]
            rw [Walk.isColliderFree_iff, Walk.colliders_append hl₁ (by simp [q]),
              Walk.isColliderFree_iff.mp
                (Walk.isColliderFree_reverse_iff.mpr hp₁_dir.isColliderFree),
              Walk.isColliderFree_iff.mp hq_cf, Walk.hasTermHead_reverse,
              hp₁_dir.hasInitHead_eq_false, Bool.false_and]
            rfl
        · cases hlen₁ : p₁.length with
          | zero =>
            have hx : x = a.val := Walk.eq_of_length_eq_zero hlen₁
            subst hx
            have hp₁_nil : p₁ = .nil := by
              cases p₁ with | nil => rfl | cons _ _ => simp at hlen₁
            simp [p, hp₁_nil, q]
          | succ k =>
            have hl₁ : 0 < p₁.length := by omega
            rw [Walk.hasInitHead_append_of_length_pos q (by simpa using hl₁)]
            simpa using hp₁_dir.hasTermHead_of_length_pos hl₁
        · cases hlen₁ : p₁.length with
          | zero =>
            have hx : x = a.val := Walk.eq_of_length_eq_zero hlen₁
            subst hx
            have hp₁_nil : p₁ = .nil := by
              cases p₁ with | nil => rfl | cons _ _ => simp at hlen₁
            simpa [p, hp₁_nil] using hq_term
          | succ k =>
            rw [Walk.hasTermHead_append_of_length_pos p₁.reverse (by simp [q])]
            exact hq_term
        · intro t ht
          cases hlen₁ : p₁.length with
          | zero =>
            have hx_eq : x = a.val := Walk.eq_of_length_eq_zero hlen₁
            subst hx_eq
            have hp₁_nil : p₁ = .nil := by
              cases p₁ with | nil => rfl | cons _ _ => simp at hlen₁
            simp only [p, hp₁_nil, Walk.reverse_nil, Walk.nil_append] at ht
            cases p₂ with
            | nil => simp [q] at ht
            | cons _ _ =>
              rw [Walk.interiorSupport_cons_cons, List.mem_cons] at ht
              rcases ht with rfl | htr₂
              · exact hp₂_start (by simp)
              · exact hp₂_int t htr₂
          | succ k =>
            rw [Walk.interiorSupport_append (by simp [hlen₁]) (by simp [q]), List.mem_append,
              List.mem_cons, Walk.interiorSupport_reverse, List.mem_reverse] at ht
            rcases ht with ht | rfl | ht
            · exact hp₁_int t ht
            · exact hp₁_start (by omega)
            · cases p₂ with
              | nil => simp [q] at ht
              | cons _ _ =>
                rw [Walk.interiorSupport_cons_cons, List.mem_cons] at ht
                rcases ht with rfl | htr₂
                · exact hp₂_start (by simp)
                · exact hp₂_int t htr₂

end TrekCharacterization

section ReachabilityAndFamilial
variable {V : Type*}

/-- Positive-length directed reachability in `G.latentProjection S` implies positive-length
directed reachability in `G`. -/
theorem transGen_latentProjection_directed_le (G : DirectedMixedGraph V) (S : Set V) {a b : S}
    (h : TransGen (G.latentProjection S).directed.Adj a b) :
    TransGen G.directed.Adj a.val b.val := by
  induction h with
  | single hadj =>
    obtain ⟨p, hl, _, hdir, _⟩ := hadj
    exact hdir.transGen hl
  | tail _ hadj ih =>
    obtain ⟨p, hl, _, hdir, _⟩ := hadj
    exact ih.trans (hdir.transGen hl)

/-- On an ADMG `G`, positive-length directed reachability in `G.latentProjection S` between
vertices in `S` is equivalent to positive-length directed reachability in `G`. -/
theorem IsADMG.transGen_latentProjection_directed_iff {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {S : Set V} {a b : S} :
    TransGen (G.latentProjection S).directed.Adj a b ↔ TransGen G.directed.Adj a.val b.val := by
  refine ⟨transGen_latentProjection_directed_le G S, fun hab ↦ ?_⟩
  obtain ⟨p₀, hp₀_pos, hp₀_dir⟩ := Walk.exists_isDirected_of_transGen hab
  suffices ∀ (n : ℕ) {u v : S} (p : G.Walk u.val v.val),
      p.length ≤ n → 0 < p.length → p.IsDirected →
      TransGen (G.latentProjection S).directed.Adj u v from
    this p₀.length p₀ le_rfl hp₀_pos hp₀_dir
  intro n; induction n with
  | zero => intro _ _ _ hle hpos _; omega
  | succ n ih =>
    intro u v p hle hpos hdir
    classical
    by_cases hmem : ∃ m ∈ p.interiorSupport, m ∈ S
    · obtain ⟨m, hm_int, hmS⟩ := hmem
      obtain ⟨p₁, p₂, hp₁, hp₂, rfl, _⟩ := Walk.exists_first_interior_split hm_int
      obtain ⟨hd₁, hd₂⟩ := Walk.isDirected_append_iff.mp hdir
      rw [Walk.length_append] at hle
      let m' : S := ⟨m, hmS⟩
      exact (ih (u := u) (v := m') p₁ (by omega) hp₁ hd₁).trans
        (ih (u := m') (v := v) p₂ (by omega) hp₂ hd₂)
    · push Not at hmem
      exact .single ⟨p, hpos, hG.isPath_of_isDirected hdir, hdir, hmem⟩

/-- On an ADMG `G`, reflexive-transitive directed reachability in `G.latentProjection S` between
vertices in `S` is equivalent to reflexive-transitive directed reachability in `G`. -/
theorem IsADMG.reflTransGen_latentProjection_directed_iff {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {S : Set V} {a b : S} :
    ReflTransGen (G.latentProjection S).directed.Adj a b ↔
      ReflTransGen G.directed.Adj a.val b.val := by
  rw [reflTransGen_iff_eq_or_transGen, reflTransGen_iff_eq_or_transGen, Subtype.ext_iff,
    hG.transGen_latentProjection_directed_iff]

/-- **Closure of ADMGs under Latent Projection**: the latent projection of any ADMG `G` onto any
subset `S : Set V` is an ADMG. -/
theorem IsADMG.latentProjection {G : DirectedMixedGraph V} (hG : G.IsADMG) (S : Set V) :
    (G.latentProjection S).IsADMG :=
  isADMG_iff_forall_not_transGen.mpr fun a ha ↦
    isADMG_iff_forall_not_transGen.mp hG a.val (transGen_latentProjection_directed_le G S ha)

/-- Preservation of strict ancestors under latent projection on an ADMG. -/
theorem IsADMG.mem_strictAncestors_latentProjection_iff {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {S : Set V} {a b : S} :
    a ∈ (G.latentProjection S).strictAncestors b ↔ a.val ∈ G.strictAncestors b.val := by
  simp only [mem_strictAncestors_iff, hG.transGen_latentProjection_directed_iff]

/-- Preservation of strict descendants under latent projection on an ADMG. -/
theorem IsADMG.mem_strictDescendants_latentProjection_iff {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {S : Set V} {a b : S} :
    b ∈ (G.latentProjection S).strictDescendants a ↔ b.val ∈ G.strictDescendants a.val := by
  simp only [mem_strictDescendants_iff, hG.transGen_latentProjection_directed_iff]

/-- Preservation of reflexive ancestors under latent projection on an ADMG. -/
theorem IsADMG.mem_ancestors_latentProjection_iff {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {S : Set V} {a b : S} :
    a ∈ (G.latentProjection S).ancestors b ↔ a.val ∈ G.ancestors b.val := by
  rw [mem_ancestors_iff_reflTransGen, mem_ancestors_iff_reflTransGen,
    hG.reflTransGen_latentProjection_directed_iff]

/-- Preservation of reflexive descendants under latent projection on an ADMG. -/
theorem IsADMG.mem_descendants_latentProjection_iff {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {S : Set V} {a b : S} :
    b ∈ (G.latentProjection S).descendants a ↔ b.val ∈ G.descendants a.val := by
  rw [mem_descendants_iff_reflTransGen, mem_descendants_iff_reflTransGen,
    hG.reflTransGen_latentProjection_directed_iff]

/-- Strict ancestor set of `b : S` in `G.latentProjection S` as a subtype preimage. -/
@[simp] theorem IsADMG.strictAncestors_latentProjection {G : DirectedMixedGraph V} (hG : G.IsADMG)
    (S : Set V) (b : S) :
    (G.latentProjection S).strictAncestors b = Subtype.val ⁻¹' G.strictAncestors b.val :=
  Set.ext fun _ ↦ hG.mem_strictAncestors_latentProjection_iff

/-- Strict descendant set of `a : S` in `G.latentProjection S` as a subtype preimage. -/
@[simp] theorem IsADMG.strictDescendants_latentProjection {G : DirectedMixedGraph V}
    (hG : G.IsADMG) (S : Set V) (a : S) :
    (G.latentProjection S).strictDescendants a = Subtype.val ⁻¹' G.strictDescendants a.val :=
  Set.ext fun _ ↦ hG.mem_strictDescendants_latentProjection_iff

/-- Reflexive ancestor set of `b : S` in `G.latentProjection S` as a subtype preimage. -/
@[simp] theorem IsADMG.ancestors_latentProjection {G : DirectedMixedGraph V} (hG : G.IsADMG)
    (S : Set V) (b : S) :
    (G.latentProjection S).ancestors b = Subtype.val ⁻¹' G.ancestors b.val :=
  Set.ext fun _ ↦ hG.mem_ancestors_latentProjection_iff

/-- Reflexive descendant set of `a : S` in `G.latentProjection S` as a subtype preimage. -/
@[simp] theorem IsADMG.descendants_latentProjection {G : DirectedMixedGraph V} (hG : G.IsADMG)
    (S : Set V) (a : S) :
    (G.latentProjection S).descendants a = Subtype.val ⁻¹' G.descendants a.val :=
  Set.ext fun _ ↦ hG.mem_descendants_latentProjection_iff

/-- Preservation of setwise strict ancestors under latent projection on an ADMG. -/
theorem IsADMG.mem_strictAncestorSet_latentProjection_iff {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {S : Set V} {A : Set S} {a : S} :
    a ∈ (G.latentProjection S).strictAncestorSet A ↔
      a.val ∈ G.strictAncestorSet (Subtype.val '' A) := by
  simp only [mem_strictAncestorSet_iff, Set.mem_image, exists_exists_and_eq_and,
    hG.transGen_latentProjection_directed_iff]

/-- Preservation of setwise strict descendants under latent projection on an ADMG. -/
theorem IsADMG.mem_strictDescendantSet_latentProjection_iff {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {S : Set V} {A : Set S} {b : S} :
    b ∈ (G.latentProjection S).strictDescendantSet A ↔
      b.val ∈ G.strictDescendantSet (Subtype.val '' A) := by
  simp only [mem_strictDescendantSet_iff, Set.mem_image, exists_exists_and_eq_and,
    hG.transGen_latentProjection_directed_iff]

/-- Preservation of setwise reflexive ancestral hulls under latent projection on an ADMG. -/
theorem IsADMG.mem_ancestorSet_latentProjection_iff {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {S : Set V} {A : Set S} {a : S} :
    a ∈ (G.latentProjection S).ancestorSet A ↔ a.val ∈ G.ancestorSet (Subtype.val '' A) := by
  simp only [mem_ancestorSet_iff_reflTransGen, Set.mem_image, exists_exists_and_eq_and,
    hG.reflTransGen_latentProjection_directed_iff]

/-- Preservation of setwise reflexive descendant hulls under latent projection on an ADMG. -/
theorem IsADMG.mem_descendantSet_latentProjection_iff {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {S : Set V} {A : Set S} {b : S} :
    b ∈ (G.latentProjection S).descendantSet A ↔ b.val ∈ G.descendantSet (Subtype.val '' A) := by
  simp only [mem_descendantSet_iff_reflTransGen, Set.mem_image, exists_exists_and_eq_and,
    hG.reflTransGen_latentProjection_directed_iff]

/-- Restricting an ancestral set `U` of `G` to `S` yields an ancestral set in
`G.latentProjection S`. -/
theorem IsAncestralSet.preimage_latentProjection {G : DirectedMixedGraph V} {U : Set V}
    (hU : G.IsAncestralSet U) (S : Set V) :
    (G.latentProjection S).IsAncestralSet (Subtype.val ⁻¹' U) :=
  isAncestralSet_iff.mpr fun _ _ hadj hbU ↦ mem_of_isAncestralSet_of_transGen hU
    (transGen_latentProjection_directed_le G S (.single hadj)) hbU

end ReachabilityAndFamilial

section IteratedProjection
variable {V : Type*}

private lemma split_support_walk {G : DirectedMixedGraph V} {u v x : V} (p : G.Walk u v)
    (hx : x ∈ p.support) : ∃ (p₁ : G.Walk u x) (p₂ : G.Walk x v), p = p₁.append p₂ := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx; exact ⟨.nil, .nil, by simp⟩
  | cons s q ih =>
    rw [Walk.support_cons] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨.nil, .cons s q, by simp⟩
    · obtain ⟨q₁, q₂, rfl⟩ := ih hx'; exact ⟨.cons s q₁, q₂, by simp⟩

private lemma exists_loop_of_not_isPath_walk {G : DirectedMixedGraph V} {u v : V} {p : G.Walk u v}
    (hp : ¬ p.IsPath) :
    ∃ (x : V) (p₁ : G.Walk u x) (l : G.Walk x x) (p₂ : G.Walk x v),
      0 < l.length ∧ p = p₁.append (l.append p₂) := by
  classical
  induction p with
  | nil => exact (hp Walk.isPath_nil).elim
  | @cons a _ _ s q ih =>
    rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp
    by_cases ha : a ∈ q.support
    · obtain ⟨q₁, q₂, rfl⟩ := split_support_walk q ha
      exact ⟨a, .nil, .cons s q₁, q₂, by simp, by simp⟩
    · obtain ⟨x, q₁, l, q₂, hl, rfl⟩ := ih (fun hq ↦ hp ⟨ha, Walk.isPath_iff.mp hq⟩)
      exact ⟨x, .cons s q₁, l, q₂, hl, by simp⟩

private lemma isColliderFree_erase_interior_loop {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {u x v : V} {w₁ : G.Walk u x} {l : G.Walk x x} {w₂ : G.Walk x v}
    (hw₁ : 0 < w₁.length) (hl : 0 < l.length) (hw₂ : 0 < w₂.length)
    (hcf : (w₁.append (l.append w₂)).IsColliderFree) :
    (w₁.append w₂).IsColliderFree := by
  have hc₁ : w₁.colliders = [] :=
    Walk.isColliderFree_iff.mp ((Walk.isSubwalk_append_left w₁ _).isColliderFree hcf)
  have hc₂ : w₂.colliders = [] := Walk.isColliderFree_iff.mp
    (Walk.IsSubwalk.isColliderFree
      (Walk.isSubwalk_iff.mpr ⟨w₁.append l, .nil, by simp [Walk.append_assoc]⟩) hcf)
  have hcl : l.IsColliderFree :=
    Walk.IsSubwalk.isColliderFree (Walk.isSubwalk_iff.mpr ⟨w₁, w₂, rfl⟩) hcf
  have ht₁ : w₁.hasTermHead = false := by
    cases hterm : w₁.hasTermHead
    · rfl
    · have hcol := Walk.isColliderFree_iff.mp hcf
      rw [Walk.colliders_append hw₁ (by simp; omega), Walk.hasInitHead_append_of_length_pos w₂ hl,
        hterm, Bool.true_and] at hcol
      have hl_init : l.hasInitHead = false := by
        cases hi : l.hasInitHead <;> [rfl; (rw [hi] at hcol; simp at hcol)]
      exact (isADMG_iff_forall_not_transGen.mp hG x
        ((hcl.isDirected_of_hasInitHead_eq_false hl_init).transGen hl)).elim
  rw [Walk.isColliderFree_iff, Walk.colliders_append hw₁ hw₂, hc₁, hc₂, ht₁, Bool.false_and]
  rfl

private lemma exists_isPath_of_isColliderFree_avoiding {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {S : Set V} {u v : V} (hne : u ≠ v) (huS : u ∈ S) (hvS : v ∈ S) {w : G.Walk u v}
    (hw_pos : 0 < w.length) (hw_cf : w.IsColliderFree) (hw_init : w.hasInitHead = true)
    (hw_term : w.hasTermHead = true) (hw_int : ∀ z ∈ w.interiorSupport, z ∉ S) :
    ∃ p : G.Walk u v, 0 < p.length ∧ p.IsPath ∧ p.IsColliderFree ∧
      p.hasInitHead = true ∧ p.hasTermHead = true ∧ ∀ z ∈ p.interiorSupport, z ∉ S := by
  suffices ∀ (n : ℕ) (r : G.Walk u v), r.length ≤ n → 0 < r.length → r.IsColliderFree →
      r.hasInitHead = true → r.hasTermHead = true → (∀ z ∈ r.interiorSupport, z ∉ S) →
      ∃ p : G.Walk u v, 0 < p.length ∧ p.IsPath ∧ p.IsColliderFree ∧
        p.hasInitHead = true ∧ p.hasTermHead = true ∧ ∀ z ∈ p.interiorSupport, z ∉ S from
    this w.length w le_rfl hw_pos hw_cf hw_init hw_term hw_int
  intro n; induction n with
  | zero => intro _ hle hpos; omega
  | succ n ih =>
    intro r hle hpos hcf hinit hterm hint
    classical
    by_cases hpath : r.IsPath
    · exact ⟨r, hpos, hpath, hcf, hinit, hterm, hint⟩
    · obtain ⟨x, w₁, l, w₂, hl, rfl⟩ := exists_loop_of_not_isPath_walk hpath
      have hw₁_pos : 0 < w₁.length := by
        cases w₁ with
        | nil =>
          cases w₂ with
          | nil => exact (hne rfl).elim
          | cons sb rb =>
            have hu_mem :
                u ∈ ((.nil : G.Walk u u).append (l.append (.cons sb rb))).interiorSupport := by
              rw [Walk.nil_append, Walk.interiorSupport_append hl (by simp)]; simp
            exact (hint u hu_mem huS).elim
        | cons _ _ => simp
      have hw₂_pos : 0 < w₂.length := by
        cases w₂ with
        | nil =>
          have hv_mem : v ∈ (w₁.append (l.append .nil)).interiorSupport := by
            rw [Walk.append_nil, Walk.interiorSupport_append hw₁_pos hl]; simp
          exact (hint v hv_mem hvS).elim
        | cons _ _ => simp
      have hinit' : (w₁.append w₂).hasInitHead = true := by
        rw [Walk.hasInitHead_append_of_length_pos w₂ hw₁_pos]
        rwa [Walk.hasInitHead_append_of_length_pos (l.append w₂) hw₁_pos] at hinit
      have hterm' : (w₁.append w₂).hasTermHead = true := by
        rw [Walk.hasTermHead_append_of_length_pos w₁ hw₂_pos]
        have hterm_assoc : ((w₁.append l).append w₂).hasTermHead = true := by
          rwa [Walk.append_assoc]
        rwa [Walk.hasTermHead_append_of_length_pos (w₁.append l) hw₂_pos] at hterm_assoc
      have hint' : ∀ z ∈ (w₁.append w₂).interiorSupport, z ∉ S := by
        intro z hz
        rw [Walk.interiorSupport_append hw₁_pos hw₂_pos, List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | hz
        · exact hint z (w₁.interiorSupport_subset_append_left (l.append w₂) hz)
        · exact hint z (by rw [Walk.interiorSupport_append hw₁_pos (by simp; omega)]; simp)
        · exact hint z (Walk.interiorSupport_subset_append_right w₁ _
            (Walk.interiorSupport_subset_append_right l w₂ hz))
      exact ih (w₁.append w₂) (by simp only [Walk.length_append] at hle ⊢; omega)
        (by simp; omega) (isColliderFree_erase_interior_loop hG hw₁_pos hl hw₂_pos hcf)
        hinit' hterm' hint'

private noncomputable def expandProjectedStep {G : DirectedMixedGraph V} {S₁ : Set V} {x y : S₁} :
    (G.latentProjection S₁).Step x y → G.Walk x.val y.val
  | .fwd h => Classical.choose h
  | .bwd h => (Classical.choose h).reverse
  | .bidir h => Classical.choose h

private lemma expandProjectedStep_spec {G : DirectedMixedGraph V} {S₁ : Set V} {x y : S₁}
    (s : (G.latentProjection S₁).Step x y) :
    0 < (expandProjectedStep s).length ∧
      (expandProjectedStep s).IsColliderFree ∧
      (expandProjectedStep s).hasInitHead = s.hasInitHead ∧
      (expandProjectedStep s).hasTermHead = s.hasTermHead ∧
      (∀ z ∈ (expandProjectedStep s).interiorSupport, z ∉ S₁) ∧
      (s.IsFwd → (expandProjectedStep s).IsDirected) := by
  cases s with
  | fwd h =>
    obtain ⟨hl, _, hdir, hint⟩ := Classical.choose_spec h
    exact ⟨hl, hdir.isColliderFree,
      by simpa [expandProjectedStep] using hdir.hasInitHead_eq_false,
      by simpa [expandProjectedStep] using hdir.hasTermHead_of_length_pos hl, hint, fun _ ↦ hdir⟩
  | bwd h =>
    obtain ⟨hl, _, hdir, hint⟩ := Classical.choose_spec h
    exact ⟨by simpa [expandProjectedStep] using hl,
      Walk.isColliderFree_reverse_iff.mpr hdir.isColliderFree,
      by simp [expandProjectedStep, hdir.hasTermHead_of_length_pos hl],
      by simp [expandProjectedStep, hdir.hasInitHead_eq_false],
      fun z hz ↦ hint z (by simpa [expandProjectedStep] using hz),
      fun hf ↦ (Step.not_isFwd_bwd h hf).elim⟩
  | bidir h =>
    obtain ⟨hl, _, hcf, hi, ht, hint⟩ := Classical.choose_spec h
    exact ⟨hl, hcf, by simpa [expandProjectedStep] using hi,
      by simpa [expandProjectedStep] using ht, hint, fun hf ↦ (Step.not_isFwd_bidir h hf).elim⟩

private noncomputable def expandProjectedWalk {G : DirectedMixedGraph V} {S₁ : Set V} :
    ∀ {u v : S₁}, (G.latentProjection S₁).Walk u v → G.Walk u.val v.val
  | _, _, .nil => .nil
  | _, _, .cons s q => (expandProjectedStep s).append (expandProjectedWalk q)

private lemma expandProjectedWalk_cons {G : DirectedMixedGraph V} {S₁ : Set V} {u m v : S₁}
    (s : (G.latentProjection S₁).Step u m) (q : (G.latentProjection S₁).Walk m v) :
    expandProjectedWalk (.cons s q) = (expandProjectedStep s).append (expandProjectedWalk q) :=
  rfl

private lemma expandProjectedWalk_spec {G : DirectedMixedGraph V} {S₁ : Set V} {u v : S₁}
    {q : (G.latentProjection S₁).Walk u v} (hq : 0 < q.length) :
    0 < (expandProjectedWalk q).length ∧
      (expandProjectedWalk q).hasInitHead = q.hasInitHead ∧
      (expandProjectedWalk q).hasTermHead = q.hasTermHead ∧
      (q.IsColliderFree → (expandProjectedWalk q).IsColliderFree) ∧
      (q.IsDirected → (expandProjectedWalk q).IsDirected) ∧
      (∀ z ∈ (expandProjectedWalk q).interiorSupport,
        z ∉ S₁ ∨ ∃ m ∈ q.interiorSupport, m.val = z) := by
  induction q with
  | nil => simp at hq
  | @cons a m c s r ih =>
    obtain ⟨hsl, hscf, hsi, hst, hsint, hsdir⟩ := expandProjectedStep_spec s
    cases r with
    | nil =>
      simp only [expandProjectedWalk, Walk.append_nil, Walk.hasInitHead_cons,
        Walk.hasTermHead_cons_nil, Walk.isDirected_cons, Walk.isDirected_nil, and_true,
        Walk.interiorSupport_cons_nil, List.not_mem_nil, false_and, exists_false, or_false]
      exact ⟨hsl, hsi, hst, fun _ ↦ hscf, hsdir, hsint⟩
    | cons s₂ r' =>
      obtain ⟨htl, hti, htt, htcf, htdir, htint⟩ := ih (by simp)
      rw [expandProjectedWalk_cons]
      refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Walk.hasInitHead_append_of_length_pos _ hsl, hsi, Walk.hasInitHead_cons]
      · rw [Walk.hasTermHead_append_of_length_pos _ htl, htt, Walk.hasTermHead_cons_cons]
      · intro hcf
        rw [Walk.isColliderFree_iff, Walk.colliders_cons_cons] at hcf
        have hno_col : (s.hasTermHead && s₂.hasInitHead) = false := by
          cases hc : s.hasTermHead && s₂.hasInitHead <;> [rfl; (rw [hc] at hcf; simp at hcf)]
        have hcf_tail : (Walk.cons s₂ r').IsColliderFree := by
          rw [hno_col] at hcf; exact Walk.isColliderFree_iff.mpr hcf
        rw [Walk.isColliderFree_iff, Walk.colliders_append hsl htl,
          Walk.isColliderFree_iff.mp hscf, Walk.isColliderFree_iff.mp (htcf hcf_tail), hst, hti,
          Walk.hasInitHead_cons, hno_col]
        rfl
      · intro hdir
        obtain ⟨hs_fwd, hr_dir⟩ := Walk.isDirected_cons.mp hdir
        exact Walk.isDirected_append_iff.mpr ⟨hsdir hs_fwd, htdir hr_dir⟩
      · intro z hz
        rw [Walk.interiorSupport_append hsl htl, List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | hz
        · exact .inl (hsint z hz)
        · exact .inr ⟨m, by simp, rfl⟩
        · rcases htint z hz with hz' | ⟨k, hk, rfl⟩
          · exact .inl hz'
          · refine .inr ⟨k, ?_, rfl⟩
            rw [Walk.interiorSupport_cons_cons]; exact List.mem_cons_of_mem _ hk

private lemma contractColliderFreePath {G : DirectedMixedGraph V} (S₁ : Set V) {u v : S₁}
    {p : G.Walk u.val v.val} (hp_pos : 0 < p.length) (hp_path : p.IsPath)
    (hp_cf : p.IsColliderFree) :
    ∃ q : (G.latentProjection S₁).Walk u v,
      0 < q.length ∧ q.IsPath ∧ q.IsColliderFree ∧
        q.hasInitHead = p.hasInitHead ∧ q.hasTermHead = p.hasTermHead ∧
        (q.interiorSupport.map Subtype.val).Sublist p.interiorSupport := by
  suffices ∀ (n : ℕ) {x y : S₁} (w : G.Walk x.val y.val),
      w.length ≤ n → 0 < w.length → w.IsPath → w.IsColliderFree →
      ∃ q : (G.latentProjection S₁).Walk x y,
        0 < q.length ∧ q.IsColliderFree ∧
          q.hasInitHead = w.hasInitHead ∧ q.hasTermHead = w.hasTermHead ∧
          (q.interiorSupport.map Subtype.val).Sublist w.interiorSupport by
    obtain ⟨q, hq_pos, hq_cf, hq_init, hq_term, hsub⟩ :=
      this p.length p le_rfl hp_pos hp_path hp_cf
    have hsupp_sub : (q.support.map Subtype.val).Sublist p.support := by
      rw [Walk.support_eq_cons_interiorSupport_concat hq_pos,
        Walk.support_eq_cons_interiorSupport_concat hp_pos, List.map_cons, List.map_append,
        List.map_singleton]
      exact (hsub.append (List.Sublist.refl [v.val])).cons_cons _
    have hq_path : q.IsPath := Walk.isPath_iff.mpr
      (List.Nodup.of_map Subtype.val ((Walk.isPath_iff.mp hp_path).sublist hsupp_sub))
    exact ⟨q, hq_pos, hq_path, hq_cf, hq_init, hq_term, hsub⟩
  intro n; induction n with
  | zero => intro _ _ _ hle hpos; omega
  | succ n ih =>
    intro x y w hle hpos hpath hcf
    classical
    by_cases hmem : ∃ m ∈ w.interiorSupport, m ∈ S₁
    · obtain ⟨m, hm_int, hmS₁⟩ := hmem
      obtain ⟨w₁, w₂, hw₁, hw₂, rfl, _⟩ := Walk.exists_first_interior_split hm_int
      let m' : S₁ := ⟨m, hmS₁⟩
      have hcf₁ : w₁.IsColliderFree := (Walk.isSubwalk_append_left w₁ w₂).isColliderFree hcf
      have hcf₂ : w₂.IsColliderFree := (Walk.isSubwalk_append_right w₁ w₂).isColliderFree hcf
      have hno_col : (w₁.hasTermHead && w₂.hasInitHead) = false := by
        have hcol := Walk.isColliderFree_iff.mp hcf
        rw [Walk.colliders_append hw₁ hw₂] at hcol
        cases hc : w₁.hasTermHead && w₂.hasInitHead <;> [rfl; (rw [hc] at hcol; simp at hcol)]
      rw [Walk.length_append] at hle
      obtain ⟨q₁, hq₁_pos, hq₁_cf, hq₁_init, hq₁_term, hsub₁⟩ :=
        ih (x := x) (y := m') w₁ (by omega) hw₁ hpath.of_append_left hcf₁
      obtain ⟨q₂, hq₂_pos, hq₂_cf, hq₂_init, hq₂_term, hsub₂⟩ :=
        ih (x := m') (y := y) w₂ (by omega) hw₂ hpath.of_append_right hcf₂
      refine ⟨q₁.append q₂, by simp; omega, ?_, ?_, ?_, ?_⟩
      · rw [Walk.isColliderFree_iff, Walk.colliders_append hq₁_pos hq₂_pos,
          Walk.isColliderFree_iff.mp hq₁_cf, Walk.isColliderFree_iff.mp hq₂_cf,
          hq₁_term, hq₂_init, hno_col]
        rfl
      · rw [Walk.hasInitHead_append_of_length_pos q₂ hq₁_pos, hq₁_init,
          Walk.hasInitHead_append_of_length_pos w₂ hw₁]
      · rw [Walk.hasTermHead_append_of_length_pos q₁ hq₂_pos, hq₂_term,
          Walk.hasTermHead_append_of_length_pos w₁ hw₂]
      · rw [Walk.interiorSupport_append hq₁_pos hq₂_pos, Walk.interiorSupport_append hw₁ hw₂,
          List.map_append, List.map_cons]
        exact hsub₁.append (hsub₂.cons_cons _)
    · push Not at hmem
      cases hi : w.hasInitHead
      · have hdir : w.IsDirected := hcf.isDirected_of_hasInitHead_eq_false hi
        have ht : w.hasTermHead = true := hdir.hasTermHead_of_length_pos hpos
        have hadj : (G.latentProjection S₁).directed.Adj x y := ⟨w, hpos, hpath, hdir, hmem⟩
        exact ⟨.single (.fwd hadj), by simp, Walk.isColliderFree_cons_nil _, by simp,
          by simp [ht], by simp⟩
      · cases ht : w.hasTermHead
        · have hrdir : w.IsReverseDirected := hcf.isReverseDirected_of_hasTermHead_eq_false ht
          have hadj : (G.latentProjection S₁).directed.Adj y x :=
            ⟨w.reverse, by simpa using hpos, hpath.reverse,
              Walk.isDirected_reverse_iff.mpr hrdir, fun z hz ↦ hmem z (by simpa using hz)⟩
          exact ⟨.single (.bwd hadj), by simp, Walk.isColliderFree_cons_nil _, by simp, by simp,
            by simp⟩
        · have hadj : (G.latentProjection S₁).bidirected.Adj x y :=
            ⟨w, hpos, hpath, hcf, hi, ht, hmem⟩
          exact ⟨.single (.bidir hadj), by simp, Walk.isColliderFree_cons_nil _, by simp, by simp,
            by simp⟩

/-- **Functoriality of Iterated Latent Projection (Directed Arcs)**: on any ADMG `G`,
marginalizing first onto `S₁ : Set V` and then onto `T : Set S₁` yields the exact same directed
arcs as marginalizing `G` directly onto `Subtype.val '' T`. -/
theorem IsADMG.latentProjection_latentProjection_directed_adj_iff {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {S₁ : Set V} {T : Set S₁} (a b : T) :
    ((G.latentProjection S₁).latentProjection T).directed.Adj a b ↔
      (G.latentProjection (Subtype.val '' T)).directed.Adj
        ⟨a.val.val, a.val, a.property, rfl⟩ ⟨b.val.val, b.val, b.property, rfl⟩ := by
  refine ⟨fun ⟨q, hq_pos, _, hq_dir, hq_int⟩ ↦ ?_, fun ⟨p, hp_pos, hp_path, hp_dir, hp_int⟩ ↦ ?_⟩
  · obtain ⟨hw_pos, _, _, _, hw_dir, hw_int⟩ := expandProjectedWalk_spec hq_pos
    have hw_dir' := hw_dir hq_dir
    refine ⟨expandProjectedWalk (G := G) (S₁ := S₁) q, hw_pos,
      hG.isPath_of_isDirected hw_dir', hw_dir', ?_⟩
    rintro z hz ⟨t, htT, rfl⟩
    rcases hw_int t.val hz with hnotS₁ | ⟨m, hm, hm_eq⟩
    · exact hnotS₁ t.property
    · exact hq_int m hm (Subtype.ext hm_eq ▸ htT)
  · obtain ⟨q, hq_pos, hq_path, hq_cf, hq_init, _, hsub⟩ :=
      contractColliderFreePath S₁ hp_pos hp_path hp_dir.isColliderFree
    have hq_dir : q.IsDirected :=
      hq_cf.isDirected_of_hasInitHead_eq_false (hq_init.trans hp_dir.hasInitHead_eq_false)
    refine ⟨q, hq_pos, hq_path, hq_dir, fun y hy hyT ↦ ?_⟩
    exact hp_int y.val (hsub.subset (List.mem_map.mpr ⟨y, hy, rfl⟩)) ⟨y, hyT, rfl⟩

/-- **Functoriality of Iterated Latent Projection (Bidirected Edges)**: on any ADMG `G`,
marginalizing first onto `S₁ : Set V` and then onto `T : Set S₁` yields the exact same bidirected
confounding edges as marginalizing `G` directly onto `Subtype.val '' T`. -/
theorem IsADMG.latentProjection_latentProjection_bidirected_adj_iff {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {S₁ : Set V} {T : Set S₁} (a b : T) :
    ((G.latentProjection S₁).latentProjection T).bidirected.Adj a b ↔
      (G.latentProjection (Subtype.val '' T)).bidirected.Adj
        ⟨a.val.val, a.val, a.property, rfl⟩ ⟨b.val.val, b.val, b.property, rfl⟩ := by
  refine ⟨fun hadj ↦ ?_, fun ⟨p, hp_pos, hp_path, hp_cf, hp_init, hp_term, hp_int⟩ ↦ ?_⟩
  · have hne : a.val.val ≠ b.val.val := fun heq ↦ hadj.ne (Subtype.ext (Subtype.ext heq))
    obtain ⟨q, hq_pos, _, hq_cf, hq_init, hq_term, hq_int⟩ := hadj
    obtain ⟨hw_pos, hw_init, hw_term, hw_cf, _, hw_int⟩ := expandProjectedWalk_spec hq_pos
    have hw_avoid :
        ∀ z ∈ (expandProjectedWalk (G := G) (S₁ := S₁) q).interiorSupport,
          z ∉ Subtype.val '' T := by
      rintro z hz ⟨t, htT, rfl⟩
      rcases hw_int t.val hz with hnotS₁ | ⟨m, hm, hm_eq⟩
      · exact hnotS₁ t.property
      · exact hq_int m hm (Subtype.ext hm_eq ▸ htT)
    exact exists_isPath_of_isColliderFree_avoiding hG hne ⟨a.val, a.property, rfl⟩ ⟨b.val,
        b.property, rfl⟩
      hw_pos (hw_cf hq_cf) (hw_init.trans hq_init) (hw_term.trans hq_term) hw_avoid
  · obtain ⟨q, hq_pos, hq_path, hq_cf, hq_init, hq_term, hsub⟩ :=
      contractColliderFreePath S₁ hp_pos hp_path hp_cf
    refine ⟨q, hq_pos, hq_path, hq_cf, hq_init.trans hp_init, hq_term.trans hp_term,
      fun y hy hyT ↦ ?_⟩
    exact hp_int y.val (hsub.subset (List.mem_map.mpr ⟨y, hy, rfl⟩)) ⟨y, hyT, rfl⟩

private lemma image_val_preimage_eq {S₁ S₂ : Set V} (hsub : S₂ ⊆ S₁) :
    Subtype.val '' (Subtype.val ⁻¹' S₂ : Set S₁) = S₂ := by
  ext x; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_left,
    exists_prop, exists_eq_right_right]
  exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, hsub hx⟩⟩

/-- Preimage form of directed iterated latent projection for nested subsets `S₂ ⊆ S₁`. -/
theorem IsADMG.latentProjection_preimage_directed_adj_iff {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {S₁ S₂ : Set V} (hsub : S₂ ⊆ S₁) (a b : S₂) :
    ((G.latentProjection S₁).latentProjection (Subtype.val ⁻¹' S₂)).directed.Adj
        ⟨⟨a.val, hsub a.property⟩, a.property⟩ ⟨⟨b.val, hsub b.property⟩, b.property⟩ ↔
      (G.latentProjection S₂).directed.Adj a b := by
  rw [hG.latentProjection_latentProjection_directed_adj_iff]
  simp only [latentProjection_directed_adj, image_val_preimage_eq hsub]

/-- Preimage form of bidirected iterated latent projection for nested subsets `S₂ ⊆ S₁`. -/
theorem IsADMG.latentProjection_preimage_bidirected_adj_iff {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {S₁ S₂ : Set V} (hsub : S₂ ⊆ S₁) (a b : S₂) :
    ((G.latentProjection S₁).latentProjection (Subtype.val ⁻¹' S₂)).bidirected.Adj
        ⟨⟨a.val, hsub a.property⟩, a.property⟩ ⟨⟨b.val, hsub b.property⟩, b.property⟩ ↔
      (G.latentProjection S₂).bidirected.Adj a b := by
  rw [hG.latentProjection_latentProjection_bidirected_adj_iff]
  simp only [latentProjection_bidirected_adj, image_val_preimage_eq hsub]

end IteratedProjection

section Witnesses

private lemma isAcyclic_of_rank_lt {n : ℕ} {D : Digraph (Fin n)} (f : Fin n → ℕ)
    (hstep : ∀ u v : Fin n, D.Adj u v → f u < f v) : D.IsAcyclic := by
  have hlt : ∀ {u v : Fin n}, TransGen D.Adj u v → f u < f v := fun h ↦ by
    induction h with
    | single hadj => exact hstep _ _ hadj
    | tail _ hadj ih => exact ih.trans (hstep _ _ hadj)
  exact fun v hv ↦ lt_irrefl (f v) (hlt hv)

/-- The canonical three-vertex common-cause fork DAG $0 \leftarrow 2 \rightarrow 1$ on `Fin 3`,
whose latent projection onto `{0, 1}` is the purely bidirected ADMG $0 \leftrightarrow 1$. -/
def forkDAGFinThree : DirectedMixedGraph (Fin 3) :=
  pureDirected ⟨fun u v ↦ u = 2 ∧ (v = 0 ∨ v = 1)⟩

/-- Directed adjacency characterization for `forkDAGFinThree`. -/
@[simp, grind =] theorem forkDAGFinThree_directed_adj (u v : Fin 3) :
    forkDAGFinThree.directed.Adj u v ↔ u = 2 ∧ (v = 0 ∨ v = 1) := by simp [forkDAGFinThree]

/-- `forkDAGFinThree` has empty bidirected component. -/
@[simp, grind =] theorem forkDAGFinThree_bidirected :
    forkDAGFinThree.bidirected = ⊥ := by simp [forkDAGFinThree]

/-- `forkDAGFinThree` is a DAG. -/
theorem isDAG_forkDAGFinThree : forkDAGFinThree.IsDAG := by
  rw [forkDAGFinThree, isDAG_pureDirected_iff]
  exact isAcyclic_of_rank_lt (![1, 1, 0]) (by rintro u v ⟨rfl, rfl | rfl⟩ <;> decide)

/-- Marginalizing the latent confounder `2` out of `forkDAGFinThree`
($0 \leftarrow 2 \rightarrow 1$) synthesizes the bidirected confounding edge `0 ↔ 1` on
`({0, 1} : Set (Fin 3))`. -/
theorem forkDAGFinThree_latentProjection_bidirected_adj :
    (forkDAGFinThree.latentProjection ({0, 1} : Set (Fin 3))).bidirected.Adj
      ⟨0, by simp⟩ ⟨1, by simp⟩ := by
  let s₁ : forkDAGFinThree.Step 0 2 :=
    .bwd ((forkDAGFinThree_directed_adj 2 0).mpr ⟨rfl, .inl rfl⟩)
  let s₂ : forkDAGFinThree.Step 2 1 :=
    .fwd ((forkDAGFinThree_directed_adj 2 1).mpr ⟨rfl, .inr rfl⟩)
  let p : forkDAGFinThree.Walk 0 1 := .cons s₁ (.cons s₂ .nil)
  refine ⟨p, by simp [p], Walk.isPath_iff.mpr (by simp [p]),
    Walk.isColliderFree_iff.mpr (by simp [p, s₁, s₂]), by simp [p, s₁], by simp [p, s₂], ?_⟩
  intro x hx
  simp only [p, Walk.interiorSupport_cons_cons, Walk.interiorSupport_cons_nil,
    List.mem_singleton] at hx
  subst hx; decide

/-- The latent projection of `forkDAGFinThree` onto `{0, 1}` has no directed arcs. -/
theorem forkDAGFinThree_latentProjection_directed_eq_bot :
    (forkDAGFinThree.latentProjection ({0, 1} : Set (Fin 3))).directed = ⊥ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [latentProjection_directed_adj, Digraph.bot_adj, iff_false]
  rintro ⟨p, hl, _, hdir, _⟩
  cases p with
  | nil => simp at hl
  | cons s _ =>
    obtain ⟨hs, _⟩ := Walk.isDirected_cons.mp hdir
    have hadj := (forkDAGFinThree_directed_adj a _).mp hs.adj
    rcases ha with rfl | rfl <;> exact absurd hadj.1 (by decide)

/-- The latent projection of `forkDAGFinThree` onto `{0, 1}` is an ADMG that is not a DAG,
witnessing that `IsDAG` is not closed under latent projection. -/
theorem not_isDAG_forkDAGFinThree_latentProjection :
    (forkDAGFinThree.latentProjection ({0, 1} : Set (Fin 3))).IsADMG ∧
      ¬ (forkDAGFinThree.latentProjection ({0, 1} : Set (Fin 3))).IsDAG := by
  refine ⟨isDAG_forkDAGFinThree.isADMG.latentProjection _, fun h ↦ ?_⟩
  have hadj := forkDAGFinThree_latentProjection_bidirected_adj
  rw [h.bidirected_eq_bot] at hadj; exact hadj

/-- The canonical three-vertex mediating chain DAG $0 \to 2 \to 1$ on `Fin 3`, whose latent
projection onto `{0, 1}` synthesizes the direct arc $0 \to 1$ with empty bidirected component. -/
def chainDAGFinThree : DirectedMixedGraph (Fin 3) :=
  pureDirected ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩

/-- Directed adjacency characterization for `chainDAGFinThree`. -/
@[simp, grind =] theorem chainDAGFinThree_directed_adj (u v : Fin 3) :
    chainDAGFinThree.directed.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  simp [chainDAGFinThree]

/-- `chainDAGFinThree` has empty bidirected component. -/
@[simp, grind =] theorem chainDAGFinThree_bidirected :
    chainDAGFinThree.bidirected = ⊥ := by simp [chainDAGFinThree]

/-- `chainDAGFinThree` is a DAG. -/
theorem isDAG_chainDAGFinThree : chainDAGFinThree.IsDAG := by
  rw [chainDAGFinThree, isDAG_pureDirected_iff]
  exact isAcyclic_of_rank_lt (![0, 2, 1]) (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- Marginalizing the mediator `2` out of `chainDAGFinThree` ($0 \to 2 \to 1$) synthesizes the
direct arc `0 → 1` on `({0, 1} : Set (Fin 3))`. -/
theorem chainDAGFinThree_latentProjection_directed_adj :
    (chainDAGFinThree.latentProjection ({0, 1} : Set (Fin 3))).directed.Adj
      ⟨0, by simp⟩ ⟨1, by simp⟩ := by
  let s₁ : chainDAGFinThree.Step 0 2 :=
    .fwd ((chainDAGFinThree_directed_adj 0 2).mpr (.inl ⟨rfl, rfl⟩))
  let s₂ : chainDAGFinThree.Step 2 1 :=
    .fwd ((chainDAGFinThree_directed_adj 2 1).mpr (.inr ⟨rfl, rfl⟩))
  let p : chainDAGFinThree.Walk 0 1 := .cons s₁ (.cons s₂ .nil)
  refine ⟨p, by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p, s₁, s₂], ?_⟩
  intro x hx
  simp only [p, Walk.interiorSupport_cons_cons, Walk.interiorSupport_cons_nil,
    List.mem_singleton] at hx
  subst hx; decide

/-- The latent projection of `chainDAGFinThree` onto `{0, 1}` has empty bidirected component. -/
theorem chainDAGFinThree_latentProjection_bidirected_eq_bot :
    (chainDAGFinThree.latentProjection ({0, 1} : Set (Fin 3))).bidirected = ⊥ := by
  have no_init_zero : ∀ {v : Fin 3} {p : chainDAGFinThree.Walk 0 v},
      0 < p.length → p.hasInitHead = true → False := by
    intro v p hl hinit
    cases p with
    | nil => simp at hl
    | cons s _ =>
      cases s with
      | fwd _ => simp at hinit
      | bwd h =>
        rcases (chainDAGFinThree_directed_adj _ 0).mp h with ⟨_, h0⟩ | ⟨_, h0⟩ <;>
          exact absurd h0 (by decide)
      | bidir h => rw [chainDAGFinThree_bidirected] at h; exact h
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  have ha1 : a = 1 := by
    rcases ha with rfl | rfl <;>
      [exact (let ⟨_, hl, _, _, hi, _⟩ := hadj; (no_init_zero hl hi).elim); rfl]
  have hb1 : b = 1 := by
    rcases hb with rfl | rfl <;>
      [exact (let ⟨_, hl, _, _, hi, _⟩ := hadj.symm; (no_init_zero hl hi).elim); rfl]
  exact hadj.ne (Subtype.ext (ha1.trans hb1.symm))

/-- The latent projection of `chainDAGFinThree` onto `{0, 1}` is a DAG strictly larger than the
edgeless induced subgraph `chainDAGFinThree.induce {0, 1}`. -/
theorem isDAG_chainDAGFinThree_latentProjection :
    (chainDAGFinThree.latentProjection ({0, 1} : Set (Fin 3))).IsDAG ∧
      chainDAGFinThree.induce ({0, 1} : Set (Fin 3)) <
        chainDAGFinThree.latentProjection ({0, 1} : Set (Fin 3)) := by
  refine ⟨isDAG_iff.mpr ⟨isDAG_chainDAGFinThree.isADMG.latentProjection _,
      chainDAGFinThree_latentProjection_bidirected_eq_bot⟩,
    lt_of_le_of_ne (isDAG_chainDAGFinThree.isADMG.induce_le_latentProjection _) fun hEq ↦ ?_⟩
  have hadj := chainDAGFinThree_latentProjection_directed_adj
  rw [← hEq, induce_directed, Digraph.induce_adj, chainDAGFinThree_directed_adj] at hadj
  exact absurd hadj (by decide)

end Witnesses

end DirectedMixedGraph
end Statistics
