module

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Cyclomatic Graph Classes, Pendant Pruning, Attachment Reconstruction, and 2-Walk-Linear Pruning

This module develops structural simple-graph machinery for cyclomatic classes (unicyclic, bicyclic,
and tricyclic graphs), pendant-vertex deletion (`deletePendants`) and pendant attachment
(`attachPendants`), reconstruction of non-acyclic connected graphs from their pendant-pruned
subgraphs, and sharp degree and cycle-non-constancy theorems for 2-walk `(a, b)`-linear graphs.

## Main declarations

* `SimpleGraph.IsUnicyclic`, `SimpleGraph.IsBicyclic`, `SimpleGraph.IsTricyclic`,
  `SimpleGraph.Iso.isUnicyclic_iff`, `SimpleGraph.Iso.isBicyclic_iff`,
  `SimpleGraph.Iso.isTricyclic_iff`, `SimpleGraph.not_isAcyclic_of_card_le_card_edgeFinset`,
  `SimpleGraph.three_le_card_of_not_isAcyclic`,
  `SimpleGraph.three_le_card_edgeFinset_of_not_isAcyclic`
* `SimpleGraph.IsPendant`, `SimpleGraph.IsPendant.existsUnique_adj`,
  `SimpleGraph.IsPendant.neighborDegreeSum_eq_degree`, `SimpleGraph.nonPendantSet`,
  `SimpleGraph.deletePendants`, `SimpleGraph.not_adj_of_isPendant_of_not_isAcyclic`,
  `SimpleGraph.two_le_degree_of_mem_nonPendantSet`, `SimpleGraph.connected_deletePendants`,
  `SimpleGraph.card_edgeFinset_deletePendants_add_card`,
  `SimpleGraph.IsUnicyclic.deletePendants`, `SimpleGraph.IsBicyclic.deletePendants`,
  `SimpleGraph.IsTricyclic.deletePendants`, `SimpleGraph.degree_eq_degree_deletePendants_add`,
  `SimpleGraph.neighborDegreeSum_eq_deletePendants`
* `SimpleGraph.attachPendants`, `SimpleGraph.degree_attachPendants_inl`,
  `SimpleGraph.degree_attachPendants_inr`, `SimpleGraph.neighborDegreeSum_attachPendants_inr`,
  `SimpleGraph.neighborDegreeSum_attachPendants_inl`, `SimpleGraph.card_edgeFinset_attachPendants`,
  `SimpleGraph.connected_attachPendants_iff`, `SimpleGraph.isUnicyclic_attachPendants_iff`,
  `SimpleGraph.isBicyclic_attachPendants_iff`, `SimpleGraph.isTricyclic_attachPendants_iff`,
  `SimpleGraph.attachPendantsCongr`, `SimpleGraph.attachPendantsZeroIso`,
  `SimpleGraph.exists_iso_attachPendants_deletePendants`
* `SimpleGraph.degree_eq_deletePendants_or_eq_add_of_twoWalkLinear`,
  `SimpleGraph.two_le_a_and_two_le_add_of_twoWalkLinear_of_exists_isPendant`,
  `SimpleGraph.three_le_add_of_twoWalkLinear_of_minDegree_deletePendants`,
  `SimpleGraph.exists_mem_support_degree_ne_add_of_isCycle_of_twoWalkLinear`
* `SimpleGraph.cycleGraph_three_isUnicyclic`, `SimpleGraph.cycleGraph_three_not_isPendant`,
  `SimpleGraph.attachPendants_cycleGraph_three_witness`,
  `SimpleGraph.completeGraph_four_isTricyclic`, `SimpleGraph.not_isUnicyclic_pathGraph_three`

## References

* Xiaoxia Fan, Yanfeng Luo, *Tricyclic graphs with exactly two main eigenvalues*,
  arXiv:1012.0963 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Cyclomatic Graph Classes -/

section CyclomaticClasses

variable {V W : Type*} [Fintype V] [Fintype W]

/-- A finite simple graph `G` is *unicyclic* if it is connected and has `|E(G)| = |V|`. -/
def IsUnicyclic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ G.edgeFinset.card = Fintype.card V

/-- A finite simple graph `G` is *bicyclic* if it is connected and has `|E(G)| = |V| + 1`. -/
def IsBicyclic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ G.edgeFinset.card = Fintype.card V + 1

/-- A finite simple graph `G` is *tricyclic* if it is connected and has `|E(G)| = |V| + 2`. -/
def IsTricyclic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ G.edgeFinset.card = Fintype.card V + 2

theorem isUnicyclic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsUnicyclic ↔ G.Connected ∧ G.edgeFinset.card = Fintype.card V := Iff.rfl

theorem isBicyclic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBicyclic ↔ G.Connected ∧ G.edgeFinset.card = Fintype.card V + 1 := Iff.rfl

theorem isTricyclic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsTricyclic ↔ G.Connected ∧ G.edgeFinset.card = Fintype.card V + 2 := Iff.rfl

@[simp, grind =]
theorem isUnicyclic_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsUnicyclic ↔ G.Connected ∧ G.edgeFinset.card = Fintype.card V := Iff.rfl

@[simp, grind =]
theorem isBicyclic_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsBicyclic ↔ G.Connected ∧ G.edgeFinset.card = Fintype.card V + 1 := Iff.rfl

@[simp, grind =]
theorem isTricyclic_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsTricyclic ↔ G.Connected ∧ G.edgeFinset.card = Fintype.card V + 2 := Iff.rfl

/-- Graph isomorphisms preserve unicyclicity. -/
theorem Iso.isUnicyclic_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.IsUnicyclic ↔ H.IsUnicyclic := by
  simp only [SimpleGraph.isUnicyclic_iff, e.connected_iff, e.card_edgeFinset_eq,
    Fintype.card_congr e.toEquiv]

/-- Graph isomorphisms preserve bicyclicity. -/
theorem Iso.isBicyclic_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.IsBicyclic ↔ H.IsBicyclic := by
  simp only [SimpleGraph.isBicyclic_iff, e.connected_iff, e.card_edgeFinset_eq,
    Fintype.card_congr e.toEquiv]

/-- Graph isomorphisms preserve tricyclicity. -/
theorem Iso.isTricyclic_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.IsTricyclic ↔ H.IsTricyclic := by
  simp only [SimpleGraph.isTricyclic_iff, e.connected_iff, e.card_edgeFinset_eq,
    Fintype.card_congr e.toEquiv]

/-- Any connected finite simple graph with `|V| ≤ |E(G)|` is not acyclic. -/
theorem not_isAcyclic_of_card_le_card_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hle : Fintype.card V ≤ G.edgeFinset.card) : ¬G.IsAcyclic := by
  intro hAcyc
  have := (⟨hConn, hAcyc⟩ : G.IsTree).card_edgeFinset
  omega

/-- Any finite simple graph that is not acyclic has at least `3` vertices. -/
theorem three_le_card_of_not_isAcyclic {G : SimpleGraph V} (hCyc : ¬G.IsAcyclic) :
    3 ≤ Fintype.card V := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle] at hCyc; push Not at hCyc
  obtain ⟨v, c, hc⟩ := hCyc
  have h3 := hc.three_le_length
  have hsub : c.support.tail.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hc.support_nodup] at hsub
  simp only [List.length_tail, Walk.length_support, add_tsub_cancel_right] at hsub
  omega

/-- Any finite simple graph that is not acyclic has at least `3` edges. -/
theorem three_le_card_edgeFinset_of_not_isAcyclic {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCyc : ¬G.IsAcyclic) : 3 ≤ G.edgeFinset.card := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle] at hCyc; push Not at hCyc
  obtain ⟨v, c, hc⟩ := hCyc
  have h3 := hc.three_le_length
  have hsub : c.edges.toFinset ⊆ G.edgeFinset := fun e he ↦
    G.mem_edgeFinset.mpr (Walk.edges_subset_edgeSet c (List.mem_toFinset.mp he))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges] at hcard
  omega

/-- Every unicyclic graph is not acyclic. -/
theorem IsUnicyclic.not_isAcyclic {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsUnicyclic) :
    ¬G.IsAcyclic :=
  not_isAcyclic_of_card_le_card_edgeFinset h.1 (le_of_eq h.2.symm)

/-- Every bicyclic graph is not acyclic. -/
theorem IsBicyclic.not_isAcyclic {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBicyclic) :
    ¬G.IsAcyclic :=
  not_isAcyclic_of_card_le_card_edgeFinset h.1 (by have := h.2; omega)

/-- Every tricyclic graph is not acyclic. -/
theorem IsTricyclic.not_isAcyclic {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsTricyclic) :
    ¬G.IsAcyclic :=
  not_isAcyclic_of_card_le_card_edgeFinset h.1 (by have := h.2; omega)

end CyclomaticClasses

/-! ### 2. Pendant Vertices and Pendant Deletion -/

section PendantDeletion

variable {V W : Type*} [Fintype V] [Fintype W]

/-- A vertex `v` in a finite simple graph `G` is *pendant* if it has degree `1`. -/
def IsPendant (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = 1

theorem isPendant_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.IsPendant v ↔ G.degree v = 1 := Iff.rfl

@[simp, grind =]
theorem isPendant_iff {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    G.IsPendant v ↔ G.degree v = 1 := Iff.rfl

/-- Decidability of the pendant-vertex predicate. -/
instance instDecidablePredIsPendant (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidablePred G.IsPendant :=
  fun v ↦ inferInstanceAs (Decidable (G.degree v = 1))

/-- Graph isomorphisms preserve pendant vertices. -/
theorem Iso.isPendant_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    H.IsPendant (e v) ↔ G.IsPendant v := by
  simp [SimpleGraph.isPendant_iff, e.degree_eq]

/-- A pendant vertex `x` has a unique neighbor in `G`. -/
theorem IsPendant.existsUnique_adj {G : SimpleGraph V} [DecidableRel G.Adj] {x : V}
    (hx : G.IsPendant x) : ∃! u : V, G.Adj x u := by
  rw [isPendant_iff, ← card_neighborFinset_eq_degree, Finset.card_eq_one] at hx
  obtain ⟨u, hu⟩ := hx
  refine ⟨u, (mem_neighborFinset G x u).mp (by simp [hu]), fun w hw ↦ ?_⟩
  have : w ∈ G.neighborFinset x := (mem_neighborFinset G x w).mpr hw
  simpa [hu] using this

/-- The neighbor finset of a pendant vertex `x` adjacent to `u` is the singleton `{u}`. -/
theorem IsPendant.neighborFinset_eq_singleton {G : SimpleGraph V} [DecidableRel G.Adj] {x u : V}
    (hx : G.IsPendant x) (hxu : G.Adj x u) : G.neighborFinset x = {u} := by
  obtain ⟨w, hw, huniq⟩ := hx.existsUnique_adj
  obtain rfl : u = w := huniq u hxu
  ext y
  exact (mem_neighborFinset G x y).trans
    ⟨fun h ↦ Finset.mem_singleton.mpr (huniq y h), fun h ↦ Finset.mem_singleton.mp h ▸ hw⟩

/-- The neighbor-degree sum of a pendant vertex equals the degree of its unique neighbor. -/
theorem IsPendant.neighborDegreeSum_eq_degree {G : SimpleGraph V} [DecidableRel G.Adj] {x u : V}
    (hx : G.IsPendant x) (hxu : G.Adj x u) : G.neighborDegreeSum x = G.degree u := by
  rw [neighborDegreeSum_def, hx.neighborFinset_eq_singleton hxu, Finset.sum_singleton]

/-- The set of non-pendant vertices `{v : V | ¬G.IsPendant v}` of a finite simple graph `G`. -/
def nonPendantSet (G : SimpleGraph V) [DecidableRel G.Adj] : Set V :=
  {v : V | ¬G.IsPendant v}

theorem nonPendantSet_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.nonPendantSet = {v : V | ¬G.IsPendant v} := rfl

@[simp, grind =]
theorem mem_nonPendantSet_iff {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ G.nonPendantSet ↔ ¬G.IsPendant v := Iff.rfl

/-- Decidability of membership in `G.nonPendantSet`. -/
instance instDecidablePredMemNonPendantSet (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidablePred (· ∈ G.nonPendantSet) :=
  fun v ↦ inferInstanceAs (Decidable (¬G.IsPendant v))

/-- The graph `G_0` obtained from `G` by deleting all pendant vertices simultaneously. -/
abbrev deletePendants (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph G.nonPendantSet :=
  G.induce G.nonPendantSet

/-- Decidable adjacency on `G.deletePendants`. -/
instance instDecidableRelDeletePendants (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (G.deletePendants).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u.val v.val))

theorem deletePendants_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : G.nonPendantSet} : (G.deletePendants).Adj u v ↔ G.Adj u.val v.val := Iff.rfl

private theorem eq_of_degree_eq_zero_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) {u : V} (hu : G.degree u = 0) (w : V) : w = u := by
  obtain ⟨p⟩ := hConn u w
  cases p with
  | nil => rfl
  | @cons _ v _ hadj _ =>
    have : 0 < G.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr hadj⟩
    omega

private theorem eq_or_eq_of_adj_isPendant_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) {x u : V} (hx : G.IsPendant x) (hu : G.IsPendant u)
    (hxu : G.Adj x u) (w : V) : w = x ∨ w = u := by
  obtain ⟨p⟩ := hConn x w
  suffices ∀ {y z : V} (q : G.Walk y z), (y = x ∨ y = u) → (z = x ∨ z = u) from
    this p (Or.inl rfl)
  intro y z q
  induction q with
  | nil => exact id
  | @cons a b c hab _ ih =>
    intro ha; apply ih
    rcases ha with rfl | rfl
    · right
      have hb : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
      simpa [hx.neighborFinset_eq_singleton hxu] using hb
    · left
      have hb : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
      simpa [hu.neighborFinset_eq_singleton hxu.symm] using hb

/-- In a connected non-acyclic graph, no two pendant vertices are adjacent, so the neighbor of any
pendant vertex lies in `G.nonPendantSet`. -/
theorem not_adj_of_isPendant_of_not_isAcyclic {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hCyc : ¬G.IsAcyclic) {x u : V}
    (hx : G.IsPendant x) (hxu : G.Adj x u) : u ∈ G.nonPendantSet := by
  intro hu
  classical
  have hsub : (Finset.univ : Finset V) ⊆ {x, u} := fun w _ ↦ by
    simp [eq_or_eq_of_adj_isPendant_of_connected hConn hx hu hxu w]
  have hcard : Fintype.card V ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  have h3 := three_le_card_of_not_isAcyclic hCyc
  omega

/-- Every vertex on a cycle of `G` has degree at least `2`. -/
theorem two_le_degree_of_mem_cycle_support {G : SimpleGraph V} [DecidableRel G.Adj]
    {u z : V} {c : G.Walk u u} (hc : c.IsCycle) (hz : z ∈ c.support) : 2 ≤ G.degree z := by
  classical
  let c' := c.rotate z hz
  have hc' : c'.IsCycle := hc.rotate hz
  have hsub : ({c'.snd, c'.penultimate} : Finset V) ⊆ G.neighborFinset z := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact c'.adj_snd hc'.not_nil
    · exact (c'.adj_penultimate hc'.not_nil).symm
  rw [← card_neighborFinset_eq_degree]
  calc 2 = ({c'.snd, c'.penultimate} : Finset V).card :=
        (Finset.card_pair hc'.snd_ne_penultimate).symm
    _ ≤ (G.neighborFinset z).card := Finset.card_le_card hsub

/-- Every vertex on a cycle lies in `G.nonPendantSet`. -/
theorem mem_nonPendantSet_of_mem_cycle_support {G : SimpleGraph V} [DecidableRel G.Adj]
    {u z : V} {c : G.Walk u u} (hc : c.IsCycle) (hz : z ∈ c.support) :
    z ∈ G.nonPendantSet := by
  have := two_le_degree_of_mem_cycle_support hc hz
  rw [mem_nonPendantSet_iff, isPendant_iff]; omega

/-- Every non-pendant vertex of a connected non-acyclic graph has degree at least `2`. -/
theorem two_le_degree_of_mem_nonPendantSet {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hCyc : ¬G.IsAcyclic) {v : V} (hv : v ∈ G.nonPendantSet) :
    2 ≤ G.degree v := by
  rw [mem_nonPendantSet_iff, isPendant_iff] at hv
  have hne0 : G.degree v ≠ 0 := by
    intro h0
    classical
    have hsub : (Finset.univ : Finset V) ⊆ {v} := fun w _ ↦ by
      simp [eq_of_degree_eq_zero_of_connected hConn h0 w]
    have hcard : Fintype.card V ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    have h3 := three_le_card_of_not_isAcyclic hCyc
    omega
  omega

private theorem mem_nonPendantSet_of_mem_isPath_support {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hu : u ∈ G.nonPendantSet) (hv : v ∈ G.nonPendantSet)
    {z : V} (hz : z ∈ p.support) : z ∈ G.nonPendantSet := by
  classical
  induction p with
  | nil => exact (List.mem_singleton.mp hz) ▸ hu
  | @cons a b c hab q ih =>
    rcases List.mem_cons.mp hz with rfl | hzq
    · exact hu
    · cases q with
      | nil => exact (List.mem_singleton.mp hzq) ▸ hv
      | @cons _ d _ hbd r =>
        have had : a ≠ d := fun h ↦
          ((Walk.cons_isPath_iff hab _).mp hp).2 (by subst h; simp [Walk.support_cons])
        have hsub : ({a, d} : Finset V) ⊆ G.neighborFinset b := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [mem_neighborFinset]
          rcases hw with rfl | rfl
          · exact hab.symm
          · exact hbd
        have hb : b ∈ G.nonPendantSet := by
          have h2 : 2 ≤ G.degree b := by
            rw [← card_neighborFinset_eq_degree]
            exact (Finset.card_pair had).symm.trans_le (Finset.card_le_card hsub)
          rw [mem_nonPendantSet_iff, isPendant_iff]; omega
        exact ih hp.of_cons hb hv hzq

private def walkInduce {G : SimpleGraph V} {s : Set V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ s),
      (G.induce s).Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | u, _, .cons (v := w) hadj q, hp =>
    have hq : ∀ z ∈ q.support, z ∈ s := fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)
    Walk.cons (show (G.induce s).Adj ⟨u, hp u (List.mem_cons_self ..)⟩
      ⟨w, hq w q.start_mem_support⟩ from hadj) (walkInduce q hq)

/-- Deleting all pendant vertices from a connected non-acyclic graph preserves connectedness. -/
theorem connected_deletePendants {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hCyc : ¬G.IsAcyclic) : (G.deletePendants).Connected := by
  have hne : Nonempty G.nonPendantSet := by
    rw [isAcyclic_iff_forall_not_isCycle] at hCyc; push Not at hCyc
    obtain ⟨v, c, hc⟩ := hCyc
    exact ⟨⟨v, mem_nonPendantSet_of_mem_cycle_support hc c.start_mem_support⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p, hp⟩ := (hConn u.val v.val).exists_isPath
  exact ⟨walkInduce p (fun z hz ↦ mem_nonPendantSet_of_mem_isPath_support hp u.property v.property
      hz)⟩

/-- Exact degree decomposition of a non-pendant vertex into its degree in `G.deletePendants` plus
the number of its pendant neighbors in `G`. -/
theorem degree_eq_degree_deletePendants_add {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : G.nonPendantSet) :
    G.degree v.val = (G.deletePendants).degree v +
      (Finset.univ.filter fun x : V ↦ G.IsPendant x ∧ G.Adj v.val x).card := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset v.val) (p := G.IsPendant),
    add_comm]
  congr 1
  · refine Finset.card_bij (fun (x : V) hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro x hx
      exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset G v.val x).mp
        (Finset.mem_filter.mp hx).1)
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro w hw
      exact ⟨w.val, Finset.mem_filter.mpr ⟨(mem_neighborFinset G v.val w.val).mpr
        ((mem_neighborFinset G.deletePendants v w).mp hw), w.property⟩, rfl⟩
  · congr 1; ext x; simp [mem_neighborFinset, and_comm]

/-- A non-pendant vertex's degree in `G.deletePendants` never exceeds its degree in `G`. -/
theorem degree_deletePendants_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : G.nonPendantSet) : (G.deletePendants).degree v ≤ G.degree v.val := by
  rw [degree_eq_degree_deletePendants_add]; exact Nat.le_add_right _ _

/-- A non-pendant vertex has the same degree in `G` and `G.deletePendants` iff it has no pendant
neighbors. -/
theorem degree_eq_degree_deletePendants_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : G.nonPendantSet) :
    G.degree v.val = (G.deletePendants).degree v ↔ ∀ x : V, G.Adj v.val x → ¬G.IsPendant x := by
  rw [degree_eq_degree_deletePendants_add, Nat.add_eq_left, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, not_and]
  exact ⟨fun h x hadj hp ↦ h hp hadj, fun h x hp hadj ↦ h x hadj hp⟩

/-- Exact `neighborDegreeSum` decomposition at any non-pendant vertex `v` in terms of
`G.deletePendants`. -/
theorem neighborDegreeSum_eq_deletePendants {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : G.nonPendantSet) :
    G.neighborDegreeSum v.val =
      (G.degree v.val - (G.deletePendants).degree v) +
        ∑ w ∈ (G.deletePendants).neighborFinset v, G.degree w.val := by
  classical
  rw [neighborDegreeSum_def, ← Finset.sum_filter_add_sum_filter_not (G.neighborFinset v.val)
    G.IsPendant (fun x ↦ G.degree x)]
  congr 1
  · have hsum1 : ∑ x ∈ (G.neighborFinset v.val).filter G.IsPendant, G.degree x =
        ((G.neighborFinset v.val).filter G.IsPendant).card := by
      calc ∑ x ∈ (G.neighborFinset v.val).filter G.IsPendant, G.degree x
          = ∑ _x ∈ (G.neighborFinset v.val).filter G.IsPendant, 1 :=
            Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ = ((G.neighborFinset v.val).filter G.IsPendant).card := by simp
    have hdeg := degree_eq_degree_deletePendants_add v
    have hfilt : (G.neighborFinset v.val).filter G.IsPendant =
        Finset.univ.filter fun x : V ↦ G.IsPendant x ∧ G.Adj v.val x := by
      ext x; simp [mem_neighborFinset, and_comm]
    rw [hsum1, hfilt]; omega
  · refine Finset.sum_bij (fun (x : V) hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      (fun _ _ ↦ rfl)
    · intro x hx
      exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset G v.val x).mp
        (Finset.mem_filter.mp hx).1)
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro w hw
      exact ⟨w.val, Finset.mem_filter.mpr ⟨(mem_neighborFinset G v.val w.val).mpr
        ((mem_neighborFinset G.deletePendants v w).mp hw), w.property⟩, rfl⟩

/-- Cyclomatic preservation identity under pendant deletion:
`|E(G_0)| + |V(G)| = |E(G)| + |V(G_0)|` for every connected non-acyclic graph `G`. -/
theorem card_edgeFinset_deletePendants_add_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hCyc : ¬G.IsAcyclic) :
    (G.deletePendants).edgeFinset.card + Fintype.card V =
      G.edgeFinset.card + Fintype.card G.nonPendantSet := by
  classical
  have hhandG := G.sum_degrees_eq_twice_card_edges
  have hhand0 := (G.deletePendants).sum_degrees_eq_twice_card_edges
  have hdegSplit : ∑ v : V, G.degree v =
      (∑ v : G.nonPendantSet, G.degree v.val) + (Finset.univ.filter G.IsPendant).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ G.IsPendant (fun x ↦ G.degree x),
      add_comm]
    congr 1
    · refine Finset.sum_bij (fun (x : V) hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w _ ↦ ⟨w.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.property⟩, rfl⟩)
            (fun _ _ ↦ rfl)
    · calc ∑ x ∈ Finset.univ.filter G.IsPendant, G.degree x
          = ∑ _x ∈ Finset.univ.filter G.IsPendant, 1 :=
            Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ = (Finset.univ.filter G.IsPendant).card := by simp
  have hpendCount :
      ∑ v : G.nonPendantSet, (Finset.univ.filter fun x : V ↦ G.IsPendant x ∧ G.Adj v.val x).card =
        (Finset.univ.filter G.IsPendant).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    have hsplit : ∑ x : V, ∑ v : G.nonPendantSet,
        (if G.IsPendant x ∧ G.Adj v.val x then 1 else 0) =
        ∑ x ∈ Finset.univ.filter G.IsPendant, 1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : G.IsPendant x
      · simp only [hx, true_and, ite_true]
        obtain ⟨u, hxu, huniq⟩ := hx.existsUnique_adj
        have hu := not_adj_of_isPendant_of_not_isAcyclic hConn hCyc hx hxu
        rw [Finset.sum_eq_single ⟨u, hu⟩]
        · simp [hxu.symm]
        · intro w _ hwu
          have hna : ¬G.Adj w.val x := fun hadj ↦ hwu (Subtype.ext (huniq w.val hadj.symm))
          simp [hna]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hne : G.degree x ≠ 1 := hx
        simp [hne]
    simpa using hsplit
  have hsumNonP : ∑ v : G.nonPendantSet, G.degree v.val =
      (∑ v : G.nonPendantSet, (G.deletePendants).degree v) +
        (Finset.univ.filter G.IsPendant).card := by
    rw [Finset.sum_congr rfl fun v _ ↦ degree_eq_degree_deletePendants_add v,
      Finset.sum_add_distrib, hpendCount]
  have hcardV : Fintype.card V =
      Fintype.card G.nonPendantSet + (Finset.univ.filter G.IsPendant).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := G.IsPendant)
    have h2 : (Finset.univ.filter fun x : V ↦ ¬G.IsPendant x).card =
        Fintype.card G.nonPendantSet := by rw [Fintype.card_subtype]; rfl
    rw [Finset.card_univ] at h1; omega
  omega

/-- Deleting all pendant vertices from a unicyclic graph yields a unicyclic graph. -/
theorem IsUnicyclic.deletePendants {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : (G.deletePendants).IsUnicyclic := by
  have hCyc := hG.not_isAcyclic
  have h := card_edgeFinset_deletePendants_add_card hG.1 hCyc
  have hE := hG.2
  exact ⟨connected_deletePendants hG.1 hCyc, by omega⟩

/-- Deleting all pendant vertices from a bicyclic graph yields a bicyclic graph. -/
theorem IsBicyclic.deletePendants {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) : (G.deletePendants).IsBicyclic := by
  have hCyc := hG.not_isAcyclic
  have h := card_edgeFinset_deletePendants_add_card hG.1 hCyc
  have hE := hG.2
  exact ⟨connected_deletePendants hG.1 hCyc, by omega⟩

/-- Deleting all pendant vertices from a tricyclic graph yields a tricyclic graph. -/
theorem IsTricyclic.deletePendants {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTricyclic) : (G.deletePendants).IsTricyclic := by
  have hCyc := hG.not_isAcyclic
  have h := card_edgeFinset_deletePendants_add_card hG.1 hCyc
  have hE := hG.2
  exact ⟨connected_deletePendants hG.1 hCyc, by omega⟩

end PendantDeletion

/-! ### 3. Canonical Pendant Attachment and Reconstruction Isomorphism -/

section PendantAttachment

variable {V W W₁ W₂ : Type*}

/-- The simple graph obtained from a base graph `B` on `W` by attaching `count w` pendant vertices
to each base vertex `w : W`. -/
def attachPendants (B : SimpleGraph W) (count : W → ℕ) :
    SimpleGraph (W ⊕ Σ w : W, Fin (count w)) where
  Adj
    | Sum.inl u, Sum.inl v => B.Adj u v
    | Sum.inl u, Sum.inr ⟨w, _⟩ => u = w
    | Sum.inr ⟨w, _⟩, Sum.inl u => u = w
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (u | ⟨w₁, i₁⟩) (v | ⟨w₂, i₂⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | ⟨w, i⟩) h
    · exact B.loopless.irrefl u h
    · exact h⟩

theorem attachPendants_def (B : SimpleGraph W) (count : W → ℕ) :
    (B.attachPendants count).Adj = fun x y ↦ match x, y with
      | Sum.inl u, Sum.inl v => B.Adj u v
      | Sum.inl u, Sum.inr ⟨w, _⟩ => u = w
      | Sum.inr ⟨w, _⟩, Sum.inl u => u = w
      | Sum.inr _, Sum.inr _ => False := rfl

@[simp, grind =]
theorem attachPendants_adj_inl_inl (B : SimpleGraph W) (count : W → ℕ) (u v : W) :
    (B.attachPendants count).Adj (Sum.inl u) (Sum.inl v) ↔ B.Adj u v := Iff.rfl

@[simp, grind =]
theorem attachPendants_adj_inl_inr (B : SimpleGraph W) (count : W → ℕ)
    (u : W) (p : Σ w : W, Fin (count w)) :
    (B.attachPendants count).Adj (Sum.inl u) (Sum.inr p) ↔ u = p.1 := Iff.rfl

@[simp, grind =]
theorem attachPendants_adj_inr_inl (B : SimpleGraph W) (count : W → ℕ)
    (p : Σ w : W, Fin (count w)) (u : W) :
    (B.attachPendants count).Adj (Sum.inr p) (Sum.inl u) ↔ u = p.1 := Iff.rfl

@[simp, grind =]
theorem attachPendants_adj_inr_inr (B : SimpleGraph W) (count : W → ℕ)
    (p q : Σ w : W, Fin (count w)) :
    (B.attachPendants count).Adj (Sum.inr p) (Sum.inr q) ↔ False := Iff.rfl

/-- Decidable adjacency on `B.attachPendants count`. -/
instance instDecidableRelAttachPendants [DecidableEq W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (count : W → ℕ) :
    DecidableRel (B.attachPendants count).Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (B.Adj u v))
  | Sum.inl u, Sum.inr ⟨w, _⟩ => inferInstanceAs (Decidable (u = w))
  | Sum.inr ⟨w, _⟩, Sum.inl u => inferInstanceAs (Decidable (u = w))
  | Sum.inr _, Sum.inr _ => isFalse not_false

/-- The degree of an attached pendant vertex in `B.attachPendants count` is `1`. -/
theorem degree_attachPendants_inr [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (count : W → ℕ) (p : Σ w : W, Fin (count w)) :
    (B.attachPendants count).degree (Sum.inr p) = 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hset : (B.attachPendants count).neighborFinset (Sum.inr p) = {Sum.inl p.1} := by
    ext (u | q) <;> simp [mem_neighborFinset]
  rw [hset, Finset.card_singleton]

/-- Every attached vertex `Sum.inr p` is pendant in `B.attachPendants count`. -/
theorem isPendant_attachPendants_inr [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (count : W → ℕ) (p : Σ w : W, Fin (count w)) :
    (B.attachPendants count).IsPendant (Sum.inr p) :=
  degree_attachPendants_inr B count p

private theorem neighborFinset_attachPendants_inl [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (count : W → ℕ) (w : W) :
    (B.attachPendants count).neighborFinset (Sum.inl w) =
      (B.neighborFinset w).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ : Finset (Fin (count w))).map
        ⟨fun i ↦ Sum.inr ⟨w, i⟩, fun i j h ↦ by cases h; rfl⟩ := by
  ext (u | ⟨u, i⟩)
  · simp [mem_neighborFinset]
  · simp only [mem_neighborFinset, attachPendants_adj_inl_inr, Finset.mem_union,
      Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, reduceCtorEq,
      and_false, exists_false, false_or]
    exact ⟨by rintro rfl; exact ⟨i, rfl⟩, by rintro ⟨j, h⟩; cases h; rfl⟩

private theorem disjoint_attachPendants_inl_parts [Fintype W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (count : W → ℕ) (w : W) :
    Disjoint ((B.neighborFinset w).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset (Fin (count w))).map
        ⟨fun i ↦ (Sum.inr ⟨w, i⟩ : W ⊕ Σ u : W, Fin (count u)),
          fun i j h ↦ by cases h; rfl⟩) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
  obtain ⟨u, _, rfl⟩ := hx₁
  obtain ⟨i, _, h⟩ := hx₂
  cases h

/-- The degree of a base vertex `Sum.inl w` in `B.attachPendants count` equals
`B.degree w + count w`. -/
theorem degree_attachPendants_inl [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (count : W → ℕ) (w : W) :
    (B.attachPendants count).degree (Sum.inl w) = B.degree w + count w := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_attachPendants_inl,
    Finset.card_union_of_disjoint (disjoint_attachPendants_inl_parts B count w),
    Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The neighbor-degree sum of an attached pendant vertex `Sum.inr ⟨w, i⟩` is
`B.degree w + count w`. -/
theorem neighborDegreeSum_attachPendants_inr [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (count : W → ℕ) (w : W) (i : Fin (count w)) :
    (B.attachPendants count).neighborDegreeSum (Sum.inr ⟨w, i⟩) = B.degree w + count w := by
  rw [(isPendant_attachPendants_inr B count ⟨w, i⟩).neighborDegreeSum_eq_degree
    (show (B.attachPendants count).Adj (Sum.inr ⟨w, i⟩) (Sum.inl w) from rfl),
    degree_attachPendants_inl]

/-- The neighbor-degree sum of a base vertex `Sum.inl w` in `B.attachPendants count`. -/
theorem neighborDegreeSum_attachPendants_inl [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (count : W → ℕ) (w : W) :
    (B.attachPendants count).neighborDegreeSum (Sum.inl w) =
      count w + ∑ u ∈ B.neighborFinset w, (B.degree u + count u) := by
  classical
  rw [neighborDegreeSum_def, neighborFinset_attachPendants_inl,
    Finset.sum_union (disjoint_attachPendants_inl_parts B count w), add_comm]
  congr 1
  · rw [Finset.sum_map]
    calc ∑ i : Fin (count w), (B.attachPendants count).degree (Sum.inr ⟨w, i⟩)
        = ∑ _i : Fin (count w), 1 :=
          Finset.sum_congr rfl fun i _ ↦ degree_attachPendants_inr B count ⟨w, i⟩
      _ = count w := by simp
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun u _ ↦ degree_attachPendants_inl B count u

/-- Edge count of `B.attachPendants count`. -/
theorem card_edgeFinset_attachPendants [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (count : W → ℕ) :
    (B.attachPendants count).edgeFinset.card = B.edgeFinset.card + ∑ w : W, count w := by
  have hhand := (B.attachPendants count).sum_degrees_eq_twice_card_edges
  have hhandB := B.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hhand
  simp_rw [degree_attachPendants_inl, degree_attachPendants_inr] at hhand
  rw [Finset.sum_add_distrib] at hhand
  have hright : ∑ _p : Σ w : W, Fin (count w), (1 : ℕ) = ∑ w : W, count w := by simp
  rw [hright] at hhand
  omega

private theorem reachable_of_path_attachPendants {B : SimpleGraph W} {count : W → ℕ}
    {a b : W ⊕ Σ w : W, Fin (count w)} (q : (B.attachPendants count).Walk a b)
    (hq : q.IsPath) : ∀ {x y : W}, a = Sum.inl x → b = Sum.inl y → B.Reachable x y := by
  induction q with
  | nil =>
    intro x y hx hy
    exact (Sum.inl.inj (hx.symm.trans hy)) ▸ Reachable.refl x
  | @cons a mid c hadj r ih =>
    intro x y hx hy; subst hx
    cases mid with
    | inl w => exact Reachable.trans (Adj.reachable hadj) (ih hq.of_cons rfl hy)
    | inr p =>
      cases r with
      | nil => cases hy
      | @cons _ next _ hadj2 r' =>
        cases next with
        | inl w' =>
          have h1 : x = p.1 := hadj
          have h2 : w' = p.1 := hadj2
          have hmem : Sum.inl x ∈ (Walk.cons hadj2 r').support := by
            rw [Walk.support_cons, h1, ← h2]
            exact List.mem_cons_of_mem _ r'.start_mem_support
          exact absurd hmem ((Walk.cons_isPath_iff hadj _).mp hq).2
        | inr p' => exact absurd hadj2 not_false

/-- `B.attachPendants count` is connected if and only if `B` is connected. -/
theorem connected_attachPendants_iff (B : SimpleGraph W) (count : W → ℕ) :
    (B.attachPendants count).Connected ↔ B.Connected := by
  constructor
  · intro hConn
    have hneW : Nonempty W := by
      rcases hConn.nonempty with ⟨w | ⟨w, _⟩⟩ <;> exact ⟨w⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p, hp⟩ := (hConn (Sum.inl u) (Sum.inl v)).exists_isPath
    exact reachable_of_path_attachPendants p hp rfl rfl
  · intro hConn
    have : Nonempty (W ⊕ Σ w : W, Fin (count w)) := ⟨Sum.inl hConn.nonempty.some⟩
    have hlift : ∀ {u v : W}, B.Reachable u v →
        (B.attachPendants count).Reachable (Sum.inl u) (Sum.inl v) :=
      fun h ↦ h.map ⟨Sum.inl, fun hadj ↦ hadj⟩
    refine ⟨fun x y ↦ ?_⟩
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
    · exact hlift (hConn u v)
    · exact (hlift (hConn u v)).trans (Adj.reachable (show (B.attachPendants count).Adj
        (Sum.inl v) (Sum.inr ⟨v, j⟩) from rfl))
    · exact (Adj.reachable (show (B.attachPendants count).Adj
        (Sum.inr ⟨u, i⟩) (Sum.inl u) from rfl)).trans (hlift (hConn u v))
    · exact ((Adj.reachable (show (B.attachPendants count).Adj
        (Sum.inr ⟨u, i⟩) (Sum.inl u) from rfl)).trans (hlift (hConn u v))).trans
        (Adj.reachable (show (B.attachPendants count).Adj (Sum.inl v) (Sum.inr ⟨v, j⟩) from rfl))

/-- `B.attachPendants count` is unicyclic iff `B` is unicyclic. -/
theorem isUnicyclic_attachPendants_iff [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (count : W → ℕ) :
    (B.attachPendants count).IsUnicyclic ↔ B.IsUnicyclic := by
  simp only [isUnicyclic_iff, connected_attachPendants_iff, card_edgeFinset_attachPendants,
    Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩

/-- `B.attachPendants count` is bicyclic iff `B` is bicyclic. -/
theorem isBicyclic_attachPendants_iff [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (count : W → ℕ) :
    (B.attachPendants count).IsBicyclic ↔ B.IsBicyclic := by
  simp only [isBicyclic_iff, connected_attachPendants_iff, card_edgeFinset_attachPendants,
    Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩

/-- `B.attachPendants count` is tricyclic iff `B` is tricyclic. -/
theorem isTricyclic_attachPendants_iff [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (count : W → ℕ) :
    (B.attachPendants count).IsTricyclic ↔ B.IsTricyclic := by
  simp only [isTricyclic_iff, connected_attachPendants_iff, card_edgeFinset_attachPendants,
    Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩

/-- Isomorphic base graphs with matching pendant counts yield isomorphic `attachPendants` graphs. -/
def attachPendantsCongr {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂}
    {count₁ : W₁ → ℕ} {count₂ : W₂ → ℕ} (e : B₁ ≃g B₂)
    (hc : ∀ w : W₁, count₁ w = count₂ (e w)) :
    B₁.attachPendants count₁ ≃g B₂.attachPendants count₂ where
  toFun
    | Sum.inl w => Sum.inl (e w)
    | Sum.inr ⟨w, i⟩ => Sum.inr ⟨e w, Fin.cast (hc w) i⟩
  invFun
    | Sum.inl w => Sum.inl (e.symm w)
    | Sum.inr ⟨w, i⟩ => Sum.inr ⟨e.symm w, Fin.cast (by rw [hc, e.apply_symm_apply]) i⟩
  left_inv := by
    rintro (w | ⟨w, i⟩)
    · simp
    · simp only [Sum.inr.injEq]
      refine Sigma.ext (e.symm_apply_apply w) ?_
      have hheq : ∀ (w' : W₁) (hw : w' = w) (j : Fin (count₁ w')), j.val = i.val → HEq j i := by
        intro w' hw j hj; subst hw; exact heq_of_eq (Fin.ext hj)
      exact hheq _ (e.symm_apply_apply w) _ rfl
  right_inv := by
    rintro (w | ⟨w, i⟩)
    · simp
    · simp only [Sum.inr.injEq]
      refine Sigma.ext (e.apply_symm_apply w) ?_
      have hheq : ∀ (w' : W₂) (hw : w' = w) (j : Fin (count₂ w')), j.val = i.val → HEq j i := by
        intro w' hw j hj; subst hw; exact heq_of_eq (Fin.ext hj)
      exact hheq _ (e.apply_symm_apply w) _ rfl
  map_rel_iff' := by
    rintro (u | ⟨u, i⟩) (v | ⟨v, j⟩)
    · exact e.map_rel_iff
    · simp [e.injective.eq_iff]
    · simp [e.injective.eq_iff]
    · simp

/-- Attaching zero pendants to `B` is isomorphic to `B`. -/
def attachPendantsZeroIso (B : SimpleGraph W) :
    B.attachPendants (fun _ ↦ 0) ≃g B where
  toFun
    | Sum.inl w => w
    | Sum.inr ⟨_, i⟩ => Fin.elim0 i
  invFun w := Sum.inl w
  left_inv := by
    rintro (w | ⟨_, i⟩)
    · rfl
    · exact Fin.elim0 i
  right_inv _ := rfl
  map_rel_iff' := by
    rintro (u | ⟨_, i⟩) (v | ⟨_, j⟩)
    · rfl
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

/-- **Pendant-Attachment Reconstruction Theorem**: every connected non-acyclic finite simple graph
`G` is isomorphic to attaching `G.degree v - (G.deletePendants).degree v` pendant vertices to each
vertex `v` of `G.deletePendants`. -/
theorem exists_iso_attachPendants_deletePendants [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬G.IsAcyclic) :
    Nonempty (G ≃g (G.deletePendants).attachPendants
      (fun v ↦ G.degree v.val - (G.deletePendants).degree v)) := by
  classical
  let count : G.nonPendantSet → ℕ := fun v ↦ G.degree v.val - (G.deletePendants).degree v
  have hcard : ∀ v : G.nonPendantSet,
      Fintype.card {x : V // G.IsPendant x ∧ G.Adj v.val x} = count v := fun v ↦ by
    rw [Fintype.card_subtype]; have := degree_eq_degree_deletePendants_add v; dsimp [count]; omega
  let eFib : ∀ v : G.nonPendantSet, {x : V // G.IsPendant x ∧ G.Adj v.val x} ≃ Fin (count v) :=
    fun v ↦ Fintype.equivFinOfCardEq (hcard v)
  let parent : ∀ x : V, G.IsPendant x → G.nonPendantSet := fun x hx ↦
    ⟨(hx.existsUnique_adj).choose,
      not_adj_of_isPendant_of_not_isAcyclic hConn hCyc hx (hx.existsUnique_adj).choose_spec.1⟩
  have hparent_adj : ∀ (x : V) (hx : G.IsPendant x), G.Adj (parent x hx).val x :=
    fun x hx ↦ ((hx.existsUnique_adj).choose_spec.1).symm
  have hparent_eq : ∀ (x : V) (hx : G.IsPendant x) (v : G.nonPendantSet),
      G.Adj v.val x → parent x hx = v := fun x hx v hvx ↦
    Subtype.ext ((hx.existsUnique_adj).choose_spec.2 v.val hvx.symm).symm
  let toF : V → G.nonPendantSet ⊕ Σ v : G.nonPendantSet, Fin (count v) := fun x ↦
    if hx : G.IsPendant x then
      Sum.inr ⟨parent x hx, eFib (parent x hx) ⟨x, hx, hparent_adj x hx⟩⟩
    else Sum.inl ⟨x, hx⟩
  let invF : (G.nonPendantSet ⊕ Σ v : G.nonPendantSet, Fin (count v)) → V := fun
    | Sum.inl v => v.val
    | Sum.inr ⟨v, i⟩ => ((eFib v).symm i).val
  have htoF_pos : ∀ (x : V) (hx : G.IsPendant x),
      toF x = Sum.inr ⟨parent x hx, eFib (parent x hx) ⟨x, hx, hparent_adj x hx⟩⟩ :=
    fun x hx ↦ by dsimp only [toF]; rw [dite_eq_left hx]
  have htoF_neg : ∀ (x : V) (hx : ¬G.IsPendant x), toF x = Sum.inl ⟨x, hx⟩ :=
    fun x hx ↦ by dsimp only [toF]; rw [dite_eq_right hx]
  refine ⟨{
    toFun := toF, invFun := invF
    left_inv := fun x ↦ by
      by_cases hx : G.IsPendant x
      · rw [htoF_pos x hx]; simp [invF]
      · rw [htoF_neg x hx]
    right_inv := by
      rintro (v | ⟨v, i⟩)
      · exact htoF_neg v.val v.property
      · dsimp only [invF]
        set y := (eFib v).symm i with hy_def
        have hpar : parent y.val y.property.1 = v := hparent_eq y.val y.property.1 v y.property.2
        rw [htoF_pos y.val y.property.1]; congr 1
        refine Sigma.ext hpar ?_
        have hheq : ∀ (w : G.nonPendantSet) (hw : w = v) (hadj : G.Adj w.val y.val),
            HEq (eFib w ⟨y.val, y.property.1, hadj⟩) i := by
          intro w hw hadj; subst hw
          have heq : (⟨y.val, y.property.1, hadj⟩ : {x : V // G.IsPendant x ∧
              G.Adj w.val x}) = y := rfl
          rw [heq, hy_def, Equiv.apply_symm_apply]
        exact hheq (parent y.val y.property.1) hpar (hparent_adj y.val y.property.1)
    map_rel_iff' := by
      intro x y
      change ((G.deletePendants).attachPendants count).Adj (toF x) (toF y) ↔ G.Adj x y
      by_cases hx : G.IsPendant x <;> by_cases hy : G.IsPendant y
      · rw [htoF_pos x hx, htoF_pos y hy, attachPendants_adj_inr_inr, false_iff]
        exact fun hxy ↦ not_adj_of_isPendant_of_not_isAcyclic hConn hCyc hx hxy hy
      · rw [htoF_pos x hx, htoF_neg y hy, attachPendants_adj_inr_inl]
        exact ⟨fun h ↦ by have hy' : y = (parent x hx).val := congrArg Subtype.val h
                          rw [hy']; exact (hparent_adj x hx).symm,
          fun hxy ↦ (hparent_eq x hx ⟨y, hy⟩ hxy.symm).symm⟩
      · rw [htoF_neg x hx, htoF_pos y hy, attachPendants_adj_inl_inr]
        exact ⟨fun h ↦ by have hx' : x = (parent y hy).val := congrArg Subtype.val h
                          rw [hx']; exact hparent_adj y hy,
          fun hxy ↦ (hparent_eq y hy ⟨x, hx⟩ hxy).symm⟩
      · rw [htoF_neg x hx, htoF_neg y hy, attachPendants_adj_inl_inl, deletePendants_adj]
  }⟩

end PendantAttachment

/-! ### 4. Sharp Pendant-Pruning Theorems for 2-Walk `(a, b)`-Linear Graphs -/

section TwoWalkLinearPruning

variable {V : Type*} [Fintype V]

/-- **Degree Dichotomy for 2-Walk-Linear Graphs**: in a 2-walk `(a, b)`-linear graph, every
non-pendant vertex `v` either retains its full degree in `G.deletePendants` or satisfies
`d_G(v) = a + b`. -/
theorem degree_eq_deletePendants_or_eq_add_of_twoWalkLinear {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℤ}
    (hLin : ∀ v : V, (G.neighborDegreeSum v : ℤ) = a * (G.degree v : ℤ) + b)
    (v : G.nonPendantSet) :
    G.degree v.val = (G.deletePendants).degree v ∨ (G.degree v.val : ℤ) = a + b := by
  by_cases h : G.degree v.val = (G.deletePendants).degree v
  · exact Or.inl h
  · right
    rw [degree_eq_degree_deletePendants_iff] at h; push Not at h
    obtain ⟨x, hvx, hx⟩ := h
    have h1 := hLin x
    rw [hx.neighborDegreeSum_eq_degree hvx.symm, isPendant_iff.mp hx] at h1
    push_cast at h1; linarith

private theorem false_of_card_nonPendantSet_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hCyc : ¬G.IsAcyclic) (hcard : Fintype.card G.nonPendantSet ≤ 2) :
    False := by
  have hConn0 := connected_deletePendants hConn hCyc
  have hAcyc0 : (G.deletePendants).IsAcyclic := by
    by_contra hCyc0; have := three_le_card_of_not_isAcyclic hCyc0; omega
  have hE0 := (⟨hConn0, hAcyc0⟩ : (G.deletePendants).IsTree).card_edgeFinset
  have hId := card_edgeFinset_deletePendants_add_card hConn hCyc
  have hTree : G.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hConn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]; omega
  exact hCyc hTree.isAcyclic

/-- **Unconditional Slope and Sum Bounds for 2-Walk-Linear Graphs with Pendants**: if a connected
non-acyclic 2-walk `(a, b)`-linear graph has at least one pendant vertex, then `2 ≤ a` and
`2 ≤ a + b`. -/
theorem two_le_a_and_two_le_add_of_twoWalkLinear_of_exists_isPendant {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℤ}
    (hConn : G.Connected) (hCyc : ¬G.IsAcyclic)
    (hLin : ∀ v : V, (G.neighborDegreeSum v : ℤ) = a * (G.degree v : ℤ) + b)
    (hPend : ∃ x : V, G.IsPendant x) :
    2 ≤ a ∧ 2 ≤ a + b := by
  classical
  obtain ⟨x, hx⟩ := hPend
  obtain ⟨u, hxu, _⟩ := hx.existsUnique_adj
  have hu_mem := not_adj_of_isPendant_of_not_isAcyclic hConn hCyc hx hxu
  have hu_deg2 := two_le_degree_of_mem_nonPendantSet hConn hCyc hu_mem
  have hu_ab : (G.degree u : ℤ) = a + b := by
    have h1 := hLin x
    rw [hx.neighborDegreeSum_eq_degree hxu, isPendant_iff.mp hx] at h1
    push_cast at h1; linarith
  have h2ab : 2 ≤ a + b := by omega
  refine ⟨?_, h2ab⟩
  by_contra ha; push Not at ha
  have hmax_le : ∀ v : V, (G.degree v : ℤ) ≤ a + b := by
    by_contra hgt; push Not at hgt
    obtain ⟨v₀, _, hv₀⟩ :=
      Finset.univ.exists_max_image (fun v ↦ G.degree v) ⟨u, Finset.mem_univ u⟩
    obtain ⟨v₁, hv₁⟩ := hgt
    have hv₀_gt : a + b < (G.degree v₀ : ℤ) :=
      lt_of_lt_of_le hv₁ (Int.ofNat_le.mpr (hv₀ v₁ (Finset.mem_univ v₁)))
    have hv₀_np : v₀ ∈ G.nonPendantSet := by
      rw [mem_nonPendantSet_iff, isPendant_iff]; omega
    have hv₀_noPend : ∀ w : V, G.Adj v₀ w → ¬G.IsPendant w := by
      rw [← degree_eq_degree_deletePendants_iff ⟨v₀, hv₀_np⟩]
      rcases degree_eq_deletePendants_or_eq_add_of_twoWalkLinear hLin ⟨v₀, hv₀_np⟩ with h | h
      · exact h
      · dsimp only at h; omega
    have hS_ge : 2 * G.degree v₀ ≤ G.neighborDegreeSum v₀ := by
      rw [neighborDegreeSum_def, ← card_neighborFinset_eq_degree]
      calc 2 * (G.neighborFinset v₀).card
          = ∑ _w ∈ G.neighborFinset v₀, 2 := by simp [mul_comm]
        _ ≤ ∑ w ∈ G.neighborFinset v₀, G.degree w := Finset.sum_le_sum fun w hw ↦
            two_le_degree_of_mem_nonPendantSet hConn hCyc
              (hv₀_noPend w ((mem_neighborFinset G v₀ w).mp hw))
    have hlin0 := hLin v₀; nlinarith
  by_cases ha0 : a ≤ 0
  · have hSu : (G.neighborDegreeSum u : ℤ) ≤ (G.degree u : ℤ) := by have := hLin u; nlinarith
    have hall1 : ∀ w ∈ G.neighborFinset u, G.degree w = 1 := by
      have hge1 : ∀ w ∈ G.neighborFinset u, 1 ≤ G.degree w := fun w hw ↦ by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G w u).mpr
          ((mem_neighborFinset G u w).mp hw).symm⟩
      have hsum_le : ∑ w ∈ G.neighborFinset u, G.degree w ≤ ∑ _w ∈ G.neighborFinset u, 1 := by
        rw [← neighborDegreeSum_def, Finset.sum_const, smul_eq_mul, mul_one,
          card_neighborFinset_eq_degree]; omega
      intro w hw; have := hge1 w hw; by_contra hne1
      have := Finset.sum_lt_sum hge1 ⟨w, hw, by omega⟩; omega
    have hdeg0 : (G.deletePendants).degree ⟨u, hu_mem⟩ = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [mem_neighborFinset, deletePendants_adj] at hw
      exact w.property (hall1 w.val ((mem_neighborFinset G u w.val).mpr hw))
    have hall_u := eq_of_degree_eq_zero_of_connected (connected_deletePendants hConn hCyc) hdeg0
    have hsub : (Finset.univ : Finset G.nonPendantSet) ⊆ {⟨u, hu_mem⟩} :=
      fun w _ ↦ by simp [hall_u w]
    exact false_of_card_nonPendantSet_le_two hConn hCyc
      ((Finset.card_le_card hsub).trans (by simp))
  · have ha1 : a = 1 := by omega
    have hb1 : 1 ≤ b := by omega
    have hnbr_dich : ∀ z w : V, (G.degree z : ℤ) = b + 1 → G.Adj z w →
        G.IsPendant w ∨ (G.degree w : ℤ) = b + 1 := by
      intro z w hz hzw; by_contra hnot; push Not at hnot
      have hw_np : w ∈ G.nonPendantSet := hnot.1
      have hw_ge2 := two_le_degree_of_mem_nonPendantSet hConn hCyc hw_np
      have hw_noPend : ∀ y : V, G.Adj w y → ¬G.IsPendant y := by
        rw [← degree_eq_degree_deletePendants_iff ⟨w, hw_np⟩]
        rcases degree_eq_deletePendants_or_eq_add_of_twoWalkLinear hLin ⟨w, hw_np⟩ with h | h
        · exact h
        · dsimp only at h; omega
      have hz_mem : z ∈ G.neighborFinset w := (mem_neighborFinset G w z).mpr hzw.symm
      have hS_split : G.neighborDegreeSum w =
          G.degree z + ∑ y ∈ (G.neighborFinset w).erase z, G.degree y := by
        rw [neighborDegreeSum_def]
        exact (Finset.add_sum_erase (G.neighborFinset w) (fun y ↦ G.degree y) hz_mem).symm
      have herase_ge : 2 * (G.degree w - 1) ≤ ∑ y ∈ (G.neighborFinset w).erase z, G.degree y := by
        calc 2 * (G.degree w - 1)
            = 2 * ((G.neighborFinset w).erase z).card := by
                rw [Finset.card_erase_of_mem hz_mem, card_neighborFinset_eq_degree]
          _ = ∑ _y ∈ (G.neighborFinset w).erase z, 2 := by simp [mul_comm]
          _ ≤ ∑ y ∈ (G.neighborFinset w).erase z, G.degree y := Finset.sum_le_sum fun y hy ↦
              two_le_degree_of_mem_nonPendantSet hConn hCyc
                (hw_noPend y ((mem_neighborFinset G w y).mp (Finset.mem_of_mem_erase hy)))
      have hlw := hLin w; rw [ha1, one_mul] at hlw; omega
    have hdeg0_eq_one : ∀ z : G.nonPendantSet, (G.degree z.val : ℤ) = b + 1 →
        (G.deletePendants).degree z = 1 := by
      intro z hz
      have hS := neighborDegreeSum_eq_deletePendants z
      have hsum_all : ∑ w ∈ (G.deletePendants).neighborFinset z, (G.degree w.val : ℤ) =
          ((G.deletePendants).degree z : ℤ) * (b + 1) := by
        calc ∑ w ∈ (G.deletePendants).neighborFinset z, (G.degree w.val : ℤ)
            = ∑ _w ∈ (G.deletePendants).neighborFinset z, (b + 1) :=
              Finset.sum_congr rfl fun w hw ↦
                (hnbr_dich z.val w.val hz
                    ((mem_neighborFinset _ z w).mp hw)).resolve_left w.property
          _ = ((G.deletePendants).degree z : ℤ) * (b + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
      have hSz := hLin z.val; rw [ha1, one_mul] at hSz
      have hle := degree_deletePendants_le z
      have hS_int : (G.neighborDegreeSum z.val : ℤ) =
          ((G.degree z.val : ℤ) - ((G.deletePendants).degree z : ℤ)) +
            ∑ w ∈ (G.deletePendants).neighborFinset z, (G.degree w.val : ℤ) := by
        rw [hS]; push_cast [hle]; rfl
      rw [hsum_all] at hS_int
      have hmul : (((G.deletePendants).degree z : ℤ) - 1) * b = 0 := by nlinarith
      rcases mul_eq_zero.mp hmul with h | h <;> omega
    have hu_b1 : (G.degree u : ℤ) = b + 1 := by omega
    have hzu1 : (G.deletePendants).IsPendant ⟨u, hu_mem⟩ := hdeg0_eq_one ⟨u, hu_mem⟩ hu_b1
    obtain ⟨z', hzz', _⟩ := hzu1.existsUnique_adj
    have hz'1 : (G.deletePendants).IsPendant z' :=
      hdeg0_eq_one z' ((hnbr_dich u z'.val hu_b1 hzz').resolve_left z'.property)
    have hall := eq_or_eq_of_adj_isPendant_of_connected
      (connected_deletePendants hConn hCyc) hzu1 hz'1 hzz'
    have hsub : (Finset.univ : Finset G.nonPendantSet) ⊆ {⟨u, hu_mem⟩, z'} :=
      fun w _ ↦ by simp [hall w]
    exact false_of_card_nonPendantSet_le_two hConn hCyc
      ((Finset.card_le_card hsub).trans Finset.card_le_two)

/-- **Sharp `3 ≤ a + b` Bound under `δ(G_0) ≥ 2`**: if a connected non-acyclic 2-walk
`(a, b)`-linear graph has a pendant vertex `x` and `G.deletePendants` has minimum degree at least
`2`, then `S(x) = a + b` and `3 ≤ a + b`. -/
theorem three_le_add_of_twoWalkLinear_of_minDegree_deletePendants {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℤ}
    (hConn : G.Connected) (hCyc : ¬G.IsAcyclic)
    (hLin : ∀ v : V, (G.neighborDegreeSum v : ℤ) = a * (G.degree v : ℤ) + b)
    {x : V} (hx : G.IsPendant x)
    (hMin0 : ∀ v : G.nonPendantSet, 2 ≤ (G.deletePendants).degree v) :
    (G.neighborDegreeSum x : ℤ) = a + b ∧ 3 ≤ a + b := by
  obtain ⟨u, hxu, _⟩ := hx.existsUnique_adj
  have hu := not_adj_of_isPendant_of_not_isAcyclic hConn hCyc hx hxu
  have hSx : (G.neighborDegreeSum x : ℤ) = a + b := by
    have h1 := hLin x; rw [isPendant_iff.mp hx] at h1; push_cast at h1; linarith
  have hdeg_u := hx.neighborDegreeSum_eq_degree hxu
  have hdeg_split : G.degree u = (G.deletePendants).degree ⟨u, hu⟩ +
      (Finset.univ.filter fun y : V ↦ G.IsPendant y ∧ G.Adj u y).card :=
    degree_eq_degree_deletePendants_add ⟨u, hu⟩
  have hpos : 1 ≤ (Finset.univ.filter fun y : V ↦ G.IsPendant y ∧ G.Adj u y).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxu.symm⟩⟩
  have h2 := hMin0 ⟨u, hu⟩
  exact ⟨hSx, by omega⟩

/-- **Cycle Non-Constancy for 2-Walk-Linear Graphs**: on any cycle `p` starting at a vertex `u`
with `d_{G_0}(u) ≥ 3` whose next vertex `w = p.getVert 1` satisfies `d_{G_0}(w) = 2`, not every
vertex on `p` can have degree `a + b`. -/
theorem exists_mem_support_degree_ne_add_of_isCycle_of_twoWalkLinear {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℤ}
    (hConn : G.Connected) (hCyc : ¬G.IsAcyclic)
    (hLin : ∀ v : V, (G.neighborDegreeSum v : ℤ) = a * (G.degree v : ℤ) + b)
    {u : V} {p : G.Walk u u} (hp : p.IsCycle)
    (hu : u ∈ G.nonPendantSet) (hw : p.getVert 1 ∈ G.nonPendantSet)
    (hdu : 3 ≤ (G.deletePendants).degree ⟨u, hu⟩)
    (hdw : (G.deletePendants).degree ⟨p.getVert 1, hw⟩ = 2) :
    ∃ z ∈ p.support, (G.degree z : ℤ) ≠ a + b := by
  classical
  by_contra hall; push Not at hall
  have hlen3 := hp.three_le_length
  let w : V := p.getVert 1; let v₂ : V := p.getVert 2; let vLast : V := p.getVert (p.length - 1)
  have hu_supp := p.start_mem_support; have hw_supp := p.getVert_mem_support 1
  have hv₂_supp := p.getVert_mem_support 2; have hvLast_supp := p.getVert_mem_support (p.length - 1)
  have hv₂_np := mem_nonPendantSet_of_mem_cycle_support hp hv₂_supp
  have hvLast_np := mem_nonPendantSet_of_mem_cycle_support hp hvLast_supp
  have hadj_uw : G.Adj u w := by simpa [w] using p.adj_getVert_succ (show 0 < p.length by omega)
  have hadj_wv₂ : G.Adj w v₂ := by
    simpa [w, v₂] using p.adj_getVert_succ (show 1 < p.length by omega)
  have hadj_vLast_u : G.Adj vLast u := by
    have h := p.adj_getVert_succ (show p.length - 1 < p.length by omega)
    rwa [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at h
  have huv₂ : u ≠ v₂ := by
    intro h
    have hlen_tail : p.support.tail.length = p.length := by simp [Walk.length_support]
    have hget : ∀ (k : ℕ) (hk : k < p.length),
        p.support.tail[k]'(by omega) = p.getVert (k + 1) := fun k hk ↦ by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
    have hlast : p.support.tail[p.length - 1]'(by omega) = u := by
      rw [hget (p.length - 1) (by omega), show p.length - 1 + 1 = p.length by omega,
        Walk.getVert_length]
    have h1 : p.support.tail[1]'(by omega) = v₂ := hget 1 (by omega)
    have heq_idx : (⟨1, by omega⟩ : Fin p.support.tail.length) = ⟨p.length - 1, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hp.support_nodup) (by dsimp only; rw [h1, hlast, h])
    simp only [Fin.mk.injEq] at heq_idx; omega
  have hneW : (⟨u, hu⟩ : G.nonPendantSet) ≠ ⟨v₂, hv₂_np⟩ := fun h ↦ huv₂ (congrArg Subtype.val h)
  have hNw_eq : (G.deletePendants).neighborFinset ⟨w, hw⟩ = {⟨u, hu⟩, ⟨v₂, hv₂_np⟩} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [mem_neighborFinset, deletePendants_adj]
      rcases hy with rfl | rfl
      · exact hadj_uw.symm
      · exact hadj_wv₂
    · rw [card_neighborFinset_eq_degree, hdw, Finset.card_pair hneW]
  have hSw : (G.neighborDegreeSum w : ℤ) = 3 * (a + b) - 2 := by
    have hS : G.neighborDegreeSum w = (G.degree w - (G.deletePendants).degree ⟨w, hw⟩) +
        ∑ y ∈ (G.deletePendants).neighborFinset ⟨w, hw⟩, G.degree y.val :=
      neighborDegreeSum_eq_deletePendants ⟨w, hw⟩
    have hle : (G.deletePendants).degree ⟨w, hw⟩ ≤ G.degree w := degree_deletePendants_le ⟨w, hw⟩
    rw [hNw_eq, hdw, Finset.sum_pair hneW] at hS; rw [hdw] at hle; dsimp only at hS
    have := hall w hw_supp; have := hall u hu_supp; have := hall v₂ hv₂_supp; omega
  let pairU : Finset G.nonPendantSet := {⟨w, hw⟩, ⟨vLast, hvLast_np⟩}
  have hneU : (⟨w, hw⟩ : G.nonPendantSet) ≠ ⟨vLast, hvLast_np⟩ :=
    fun h ↦ hp.snd_ne_penultimate (congrArg Subtype.val h)
  have hpairU_sub : pairU ⊆ (G.deletePendants).neighborFinset ⟨u, hu⟩ := by
    intro y hy; simp only [pairU, Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_neighborFinset, deletePendants_adj]
    rcases hy with rfl | rfl
    · exact hadj_uw
    · exact hadj_vLast_u.symm
  have hrest_ge : 2 * ((G.deletePendants).degree ⟨u, hu⟩ - 2) ≤
      ∑ y ∈ (G.deletePendants).neighborFinset ⟨u, hu⟩ \ pairU, G.degree y.val := by
    calc 2 * ((G.deletePendants).degree ⟨u, hu⟩ - 2)
        = 2 * ((G.deletePendants).neighborFinset ⟨u, hu⟩ \ pairU).card := by
            rw [Finset.card_sdiff_of_subset hpairU_sub, card_neighborFinset_eq_degree,
              Finset.card_pair hneU]
      _ = ∑ _y ∈ (G.deletePendants).neighborFinset ⟨u, hu⟩ \ pairU, 2 := by simp [mul_comm]
      _ ≤ ∑ y ∈ (G.deletePendants).neighborFinset ⟨u, hu⟩ \ pairU, G.degree y.val :=
          Finset.sum_le_sum fun y _ ↦ two_le_degree_of_mem_nonPendantSet hConn hCyc y.property
  have hSu_ge : 3 * (a + b) - 1 ≤ (G.neighborDegreeSum u : ℤ) := by
    have hS : G.neighborDegreeSum u = (G.degree u - (G.deletePendants).degree ⟨u, hu⟩) +
        ∑ y ∈ (G.deletePendants).neighborFinset ⟨u, hu⟩, G.degree y.val :=
      neighborDegreeSum_eq_deletePendants ⟨u, hu⟩
    have hle : (G.deletePendants).degree ⟨u, hu⟩ ≤ G.degree u := degree_deletePendants_le ⟨u, hu⟩
    rw [← Finset.sum_sdiff hpairU_sub, add_comm (∑ y ∈ _, _), Finset.sum_pair hneU] at hS
    dsimp only at hS
    have := hall u hu_supp; have := hall w hw_supp; have := hall vLast hvLast_supp; omega
  have hEq : (G.neighborDegreeSum u : ℤ) = (G.neighborDegreeSum w : ℤ) := by
    rw [hLin u, hLin w, hall u hu_supp, hall w hw_supp]
  omega

end TwoWalkLinearPruning

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- The triangle `cycleGraph 3` is unicyclic. -/
theorem cycleGraph_three_isUnicyclic : (cycleGraph 3).IsUnicyclic := by
  refine ⟨⟨fun u v ↦ ?_⟩, by decide⟩
  fin_cases u <;> fin_cases v
  · exact Reachable.refl _
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Reachable.refl _
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Reachable.refl _

/-- Every vertex of `cycleGraph 3` is non-pendant. -/
theorem cycleGraph_three_not_isPendant (v : Fin 3) : ¬(cycleGraph 3).IsPendant v := by
  fin_cases v <;> decide

/-- Attaching `1` pendant vertex to each vertex of `cycleGraph 3` yields a unicyclic graph with
pendant vertices and base vertex degrees equal to `3`. -/
theorem attachPendants_cycleGraph_three_witness :
    ((cycleGraph 3).attachPendants (fun _ ↦ 1)).IsUnicyclic ∧
      (∃ x, ((cycleGraph 3).attachPendants (fun _ ↦ 1)).IsPendant x) ∧
      ∀ w : Fin 3, ((cycleGraph 3).attachPendants (fun _ ↦ 1)).degree (Sum.inl w) = 3 := by
  refine ⟨(isUnicyclic_attachPendants_iff _ _).mpr cycleGraph_three_isUnicyclic,
    ⟨Sum.inr ⟨0, 0⟩, isPendant_attachPendants_inr _ _ ⟨0, 0⟩⟩, fun w ↦ ?_⟩
  rw [degree_attachPendants_inl]; fin_cases w <;> decide

/-- The complete graph `K_4` on `Fin 4` is tricyclic (`6 = 4 + 2` edges). -/
theorem completeGraph_four_isTricyclic : (completeGraph (Fin 4)).IsTricyclic :=
  ⟨connected_top_iff.mpr ⟨0⟩, by decide⟩

/-- The path graph `pathGraph 3` on `Fin 3` is not unicyclic (`2 ≠ 3` edges). -/
theorem not_isUnicyclic_pathGraph_three : ¬(pathGraph 3).IsUnicyclic := by
  intro h
  have hcard : (pathGraph 3).edgeFinset.card = 2 := by decide
  have h3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have := h.2; omega

end Witnesses

end SimpleGraph
