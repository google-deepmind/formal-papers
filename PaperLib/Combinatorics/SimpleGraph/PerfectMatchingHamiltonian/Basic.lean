module

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import PaperLib.Combinatorics.SimpleGraph.OneFactorization.Perfect
import Mathlib.Tactic.FinCases

/-!
# Perfect-Matching-Hamiltonian Graphs

This module introduces the **Perfect-Matching-Hamiltonian property** (`PaperLib.SimpleGraph.IsPMH`)
for finite simple graphs: a finite simple graph $G$ is PMH if it admits at least one $1$-factor
(perfect matching) and every $1$-factor $\mu_1$ of $G$ pairs with a disjoint $1$-factor $\mu_2$
of $G$ whose union $\mu_1 \cup \mu_2$ is Hamiltonian.

## Main definitions

- `PaperLib.SimpleGraph.IsPMH`: the Perfect-Matching-Hamiltonian predicate on `SimpleGraph V`.

## Main results

- Elementary properties and equivalence lemmas:
  `PaperLib.SimpleGraph.isPMH_def`, `PaperLib.SimpleGraph.isPMH_iff`,
  `PaperLib.SimpleGraph.IsPMH.exists_isOneFactor`,
  `PaperLib.SimpleGraph.IsPMH.exists_isPerfectMatching`, `PaperLib.SimpleGraph.IsPMH.nonempty`,
  `PaperLib.SimpleGraph.IsPMH.even_card`, `PaperLib.SimpleGraph.IsPMH.four_le_card`,
  `PaperLib.SimpleGraph.IsPMH.three_le_card`, `PaperLib.SimpleGraph.IsPMH.connected`,
  `PaperLib.SimpleGraph.IsPMH.isHamiltonian`, `PaperLib.SimpleGraph.IsPMH.congr`, and
  `PaperLib.SimpleGraph.Iso.isPMH_iff`.
- Equivalent formulations:
  - `PaperLib.SimpleGraph.isPMH_iff_forall_connected`: characterization via connectedness of
    `hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph`.
  - `PaperLib.SimpleGraph.isPMH_iff_forall_nonempty_iso_cycleGraph`: characterization via
    cycle-graph isomorphism `(hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph) ≃g cycleGraph (Fintype.card V)`
    on nonempty graphs.
  - `PaperLib.SimpleGraph.isPMH_iff_forall_exists_isHamiltonianCycle`: characterization via
    extending every `1`-factor to a spanning cycle (`p.IsHamiltonianCycle` with
    `hμ.toSimpleGraph ≤ p.toSubgraph.spanningCoe`).
  - `PaperLib.SimpleGraph.isPMH_iff_subgraph`: equivalence with
    `SimpleGraph.Subgraph.IsPerfectMatching`.
- Cycle-rigidity helper:
  - `PaperLib.SimpleGraph.Walk.IsCycle.isHamiltonianCycle_of_isRegularOfDegree_two`: in a connected
    $2$-regular finite graph, every cycle is a Hamiltonian cycle (and hence has length `|V|`).
- Concrete witnesses:
  - `PaperLib.SimpleGraph.isPMH_cycleGraph_four` ($C_4$ is PMH),
  - `PaperLib.SimpleGraph.isPMH_top_fin_four` ($K_4$ is PMH),
  - `PaperLib.SimpleGraph.not_isPMH_top_fin_two` ($K_2$ is not PMH),
  - `PaperLib.SimpleGraph.not_isPMH_pathGraph_four` ($P_4$ has a perfect matching but is not PMH),
  - `PaperLib.SimpleGraph.not_isPMH_cycleGraph_odd` (odd cycles are not PMH).

## References

- F. J. F. Fink, *Perfect matchings extend to Hamilton cycles in hypercubes*, J. Combin. Theory
  Ser. B **97** (2007), 1074–1076, DOI `10.1016/j.jctb.2007.02.007`.
- Z. Yang, *On F-Hamiltonian graphs*, Discrete Math. **196** (1999), 281–286, DOI
  `10.1016/s0012-365x(98)00216-7`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Vol. 244, Springer,
  London, 2008, DOI `10.1007/978-1-84628-970-5`.
* Francesco Colangelo, Federico Romaniello, *The Perfect Matching Hamiltonian property in Prism
  and Crossed Prism graphs*, arXiv:2411.09724 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

variable {V W : Type*}

private lemma isHamiltonian_congr_pmh {G : SimpleGraph V} {G' : SimpleGraph W}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (hG : G.IsHamiltonian) (e : G ≃g G') : G'.IsHamiltonian := fun hW ↦ by
  obtain ⟨a, p, hp⟩ := hG (by rwa [Fintype.card_congr e.toEquiv])
  exact ⟨e a, p.map e.toHom, hp.map e.bijective⟩

private lemma map_adj_equiv_pmh (G : SimpleGraph V) (e : V ≃ W) (u v : V) :
    (G.map e.toEmbedding).Adj (e u) (e v) ↔ G.Adj u v :=
  map_adj_apply (f := e.toEmbedding) (G := G) (a := u) (b := v)

private lemma map_sup_equiv_pmh (G₁ G₂ : SimpleGraph V) (e : V ≃ W) :
    (G₁ ⊔ G₂).map e.toEmbedding = G₁.map e.toEmbedding ⊔ G₂.map e.toEmbedding := by
  ext w₁ w₂
  obtain ⟨v₁, rfl⟩ := e.surjective w₁
  obtain ⟨v₂, rfl⟩ := e.surjective w₂
  rw [SimpleGraph.sup_adj, map_adj_equiv_pmh, map_adj_equiv_pmh, map_adj_equiv_pmh,
    SimpleGraph.sup_adj]

private lemma connected_mono_pmh {G H : SimpleGraph V}
    (hG : G.Connected) (hle : G ≤ H) : H.Connected :=
  { preconnected := fun u v ↦ (hG.preconnected u v).mono hle, nonempty := hG.nonempty }

section IsPMH

/-- A finite simple graph `G` has the **Perfect-Matching-Hamiltonian property** (`IsPMH G`) if
`G` admits at least one `1`-factor and every `1`-factor `μ₁` of `G` pairs with a disjoint
`1`-factor `μ₂` of `G` whose union `hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph` is Hamiltonian. -/
@[expose] def IsPMH [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  (∃ μ : V → V, G.IsOneFactor μ) ∧
    ∀ ⦃μ₁ : V → V⦄ (hμ₁ : G.IsOneFactor μ₁),
      ∃ (μ₂ : V → V) (hμ₂ : G.IsOneFactor μ₂), (∀ v : V, μ₁ v ≠ μ₂ v) ∧
        (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).IsHamiltonian

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPMH`. -/
theorem isPMH_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsPMH G =
      ((∃ μ : V → V, G.IsOneFactor μ) ∧
        ∀ ⦃μ₁ : V → V⦄ (hμ₁ : G.IsOneFactor μ₁),
          ∃ (μ₂ : V → V) (hμ₂ : G.IsOneFactor μ₂), (∀ v : V, μ₁ v ≠ μ₂ v) ∧
            (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).IsHamiltonian) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsPMH`. -/
@[grind =]
theorem isPMH_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} :
    IsPMH G ↔
      (∃ μ : V → V, G.IsOneFactor μ) ∧
        ∀ ⦃μ₁ : V → V⦄ (hμ₁ : G.IsOneFactor μ₁),
          ∃ (μ₂ : V → V) (hμ₂ : G.IsOneFactor μ₂), (∀ v : V, μ₁ v ≠ μ₂ v) ∧
            (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).IsHamiltonian :=
  Iff.rfl

/-- Every PMH graph admits at least one `1`-factor. -/
theorem IsPMH.exists_isOneFactor [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : IsPMH G) :
    ∃ μ : V → V, G.IsOneFactor μ :=
  h.1

/-- Every PMH graph admits at least one subgraph perfect matching. -/
theorem IsPMH.exists_isPerfectMatching [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h : IsPMH G) :
    ∃ M : G.Subgraph, M.IsPerfectMatching :=
  exists_isOneFactor_iff_exists_isPerfectMatching.mp h.exists_isOneFactor

/-- Every PMH graph has a nonempty vertex set. -/
theorem IsPMH.nonempty [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : IsPMH G) :
    Nonempty V := by
  obtain ⟨μ₁, hμ₁⟩ := h.exists_isOneFactor
  obtain ⟨μ₂, hμ₂, -, hham⟩ := h.2 hμ₁
  exact hham.nonempty

/-- Every PMH graph has an even number of vertices. -/
theorem IsPMH.even_card [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : IsPMH G) :
    Even (Fintype.card V) := by
  obtain ⟨μ, hμ⟩ := h.exists_isOneFactor
  exact even_card_of_isOneFactor hμ

/-- Every PMH graph has at least `4` vertices. -/
theorem IsPMH.four_le_card [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : IsPMH G) :
    4 ≤ Fintype.card V := by
  obtain ⟨μ₁, hμ₁⟩ := h.exists_isOneFactor
  obtain ⟨μ₂, hμ₂, -, hham⟩ := h.2 hμ₁
  have hne0 : Fintype.card V ≠ 0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr hham.nonempty)
  have hne2 : Fintype.card V ≠ 2 := fun h2 ↦ not_isHamiltonian_of_card_eq_two h2 hham
  obtain ⟨m, hm⟩ := even_card_of_isOneFactor hμ₁
  omega

/-- Every PMH graph has at least `3` vertices. -/
theorem IsPMH.three_le_card [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : IsPMH G) :
    3 ≤ Fintype.card V :=
  le_trans (by decide : 3 ≤ 4) h.four_le_card

/-- Every PMH graph is connected. -/
theorem IsPMH.connected [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : IsPMH G) :
    G.Connected := by
  obtain ⟨μ₁, hμ₁⟩ := h.exists_isOneFactor
  obtain ⟨μ₂, hμ₂, -, hham⟩ := h.2 hμ₁
  exact connected_mono_pmh hham.connected
    (sup_le hμ₁.isKFactor_toSimpleGraph.le hμ₂.isKFactor_toSimpleGraph.le)

/-- Every PMH graph is Hamiltonian. -/
theorem IsPMH.isHamiltonian [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : IsPMH G) :
    G.IsHamiltonian := by
  obtain ⟨μ₁, hμ₁⟩ := h.exists_isOneFactor
  obtain ⟨μ₂, hμ₂, -, hham⟩ := h.2 hμ₁
  exact hham.mono (sup_le hμ₁.isKFactor_toSimpleGraph.le hμ₂.isKFactor_toSimpleGraph.le)

/-- Transporting `PaperLib.SimpleGraph.IsPMH` along a graph isomorphism `e : G ≃g G'`. -/
theorem IsPMH.congr [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (h : IsPMH G) (e : G ≃g G') : IsPMH G' := by
  refine ⟨e.exists_isOneFactor_iff.mp h.1, fun μ₁' hμ₁' ↦ ?_⟩
  obtain ⟨μ₂, hμ₂, hdisj, hham⟩ := h.2 (hμ₁'.congr e.symm)
  refine ⟨fun w ↦ e (μ₂ (e.symm w)), hμ₂.congr e, fun w heq ↦ ?_, ?_⟩
  · have h1 : e.symm (μ₁' (e.symm.symm (e.symm w))) = μ₂ (e.symm w) := by
      simpa using congrArg e.symm heq
    exact hdisj (e.symm w) h1
  · let emb : V ↪ W := e.toEquiv.toEmbedding
    have hmap : (hμ₁'.toSimpleGraph ⊔ (hμ₂.congr e).toSimpleGraph) =
        ((hμ₁'.congr e.symm).toSimpleGraph ⊔ hμ₂.toSimpleGraph).map emb := by
      rw [map_sup_equiv_pmh]
      ext w₁ w₂
      obtain ⟨v₁, rfl⟩ := e.surjective w₁
      obtain ⟨v₂, rfl⟩ := e.surjective w₂
      simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj, IsOneFactor.toSimpleGraph_adj]
      simp
    rw [hmap]
    exact isHamiltonian_congr_pmh hham
      ⟨e.toEquiv, fun {u v} ↦ map_adj_equiv_pmh _ e.toEquiv u v⟩

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsPMH`. -/
theorem Iso.isPMH_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') : IsPMH G ↔ IsPMH G' :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

end IsPMH

section Equivalences

private lemma three_le_card_of_disjoint_oneFactors_connected [Fintype V]
    {G : SimpleGraph V} {μ₁ μ₂ : V → V}
    (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂)
    (hdisj : ∀ v : V, μ₁ v ≠ μ₂ v)
    (hconn : (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).Connected) :
    3 ≤ Fintype.card V := by
  classical
  have hne0 : Fintype.card V ≠ 0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr hconn.nonempty)
  obtain ⟨m, hm⟩ := even_card_of_isOneFactor hμ₁
  have hne2 : Fintype.card V ≠ 2 := by
    intro h2
    obtain ⟨v₀⟩ := hconn.nonempty
    have huniv : (Finset.univ : Finset V) = {v₀, μ₁ v₀} := by
      symm
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair (hμ₁.ne v₀).symm, h2]
    have hmem : μ₂ v₀ ∈ ({v₀, μ₁ v₀} : Finset V) := huniv ▸ Finset.mem_univ (μ₂ v₀)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1
    · exact hμ₂.ne v₀ h0
    · exact hdisj v₀ h1.symm
  omega

/-- A finite simple graph is PMH if and only if it admits a `1`-factor and every `1`-factor
pairs with a disjoint `1`-factor whose union is connected. -/
theorem isPMH_iff_forall_connected [Fintype V] [DecidableEq V] {G : SimpleGraph V} :
    IsPMH G ↔
      (∃ μ : V → V, G.IsOneFactor μ) ∧
        ∀ ⦃μ₁ : V → V⦄ (hμ₁ : G.IsOneFactor μ₁),
          ∃ (μ₂ : V → V) (hμ₂ : G.IsOneFactor μ₂), (∀ v : V, μ₁ v ≠ μ₂ v) ∧
            (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).Connected := by
  refine ⟨fun ⟨hex, h⟩ ↦ ⟨hex, fun μ₁ hμ₁ ↦ ?_⟩, fun ⟨hex, h⟩ ↦ ⟨hex, fun μ₁ hμ₁ ↦ ?_⟩⟩
  · obtain ⟨μ₂, hμ₂, hdisj, hham⟩ := h hμ₁
    exact ⟨μ₂, hμ₂, hdisj, hham.connected⟩
  · obtain ⟨μ₂, hμ₂, hdisj, hconn⟩ := h hμ₁
    have hcard := three_le_card_of_disjoint_oneFactors_connected hμ₁ hμ₂ hdisj hconn
    exact ⟨μ₂, hμ₂, hdisj,
      (IsOneFactor.isHamiltonian_sup_iff_connected hμ₁ hμ₂ hcard).mpr hconn⟩

/-- On a nonempty finite vertex type, a simple graph is PMH if and only if it admits a `1`-factor
and every `1`-factor pairs with a disjoint `1`-factor whose union is isomorphic to
`cycleGraph (Fintype.card V)`. -/
theorem isPMH_iff_forall_nonempty_iso_cycleGraph [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} :
    IsPMH G ↔
      (∃ μ : V → V, G.IsOneFactor μ) ∧
        ∀ ⦃μ₁ : V → V⦄ (hμ₁ : G.IsOneFactor μ₁),
          ∃ (μ₂ : V → V) (hμ₂ : G.IsOneFactor μ₂), (∀ v : V, μ₁ v ≠ μ₂ v) ∧
            Nonempty ((hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph) ≃g cycleGraph (Fintype.card V)) := by
  rw [isPMH_iff_forall_connected]
  refine and_congr_right fun _ ↦ forall_congr' fun μ₁ ↦ forall_congr' fun hμ₁ ↦
    exists_congr fun μ₂ ↦ exists_congr fun hμ₂ ↦ and_congr_right fun hdisj ↦ ?_
  refine ⟨fun hconn ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hcard := three_le_card_of_disjoint_oneFactors_connected hμ₁ hμ₂ hdisj hconn
    exact (IsOneFactor.isHamiltonian_sup_iff_nonempty_iso_cycleGraph
      hμ₁ hμ₂ hcard).mp
      ((IsOneFactor.isHamiltonian_sup_iff_connected hμ₁ hμ₂ hcard).mpr hconn)
  · have hne0 : Fintype.card V ≠ 0 := Fintype.card_ne_zero
    have hne2 : Fintype.card V ≠ 2 := by
      intro h2
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have huniv : (Finset.univ : Finset V) = {v₀, μ₁ v₀} := by
        symm
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair (hμ₁.ne v₀).symm, h2]
      have hmem : μ₂ v₀ ∈ ({v₀, μ₁ v₀} : Finset V) := huniv ▸ Finset.mem_univ (μ₂ v₀)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | h1
      · exact hμ₂.ne v₀ h0
      · exact hdisj v₀ h1.symm
    obtain ⟨m, hm⟩ := even_card_of_isOneFactor hμ₁
    have hcard : 3 ≤ Fintype.card V := by omega
    exact ((IsOneFactor.isHamiltonian_sup_iff_nonempty_iso_cycleGraph
      hμ₁ hμ₂ hcard).mpr ⟨e⟩).connected

/-- In a connected $2$-regular finite simple graph, every cycle is a Hamiltonian cycle. -/
theorem Walk.IsCycle.isHamiltonianCycle_of_isRegularOfDegree_two
    [Finite V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2)
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    p.IsHamiltonianCycle := by
  refine _root_.SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    ⟨hp, fun w ↦ ?_⟩
  have hclosed : ∀ x y : V, G.Adj x y → x ∈ p.support → y ∈ p.support := by
    intro x y hxy hx
    have hsub : p.toSubgraph.spanningCoe.neighborSet x ⊆ G.neighborSet x :=
      fun z hz ↦ p.toSubgraph.adj_sub hz
    have hncard_p : (p.toSubgraph.spanningCoe.neighborSet x).ncard = 2 := by
      change (p.toSubgraph.neighborSet x).ncard = 2
      exact hp.ncard_neighborSet_toSubgraph_eq_two hx
    have hncard_G : (G.neighborSet x).ncard = 2 := by
      rw [G.ncard_neighborSet x]
      exact hreg x
    have heq : p.toSubgraph.spanningCoe.neighborSet x = G.neighborSet x :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hncard_p, hncard_G]) (Set.toFinite _)
    have hadj_p : p.toSubgraph.Adj x y := by
      have : y ∈ p.toSubgraph.spanningCoe.neighborSet x := heq ▸ hxy
      exact this
    exact p.mem_support_of_adj_toSubgraph hadj_p.symm
  have hreach : ∀ {x y : V}, G.Reachable x y → x ∈ p.support → y ∈ p.support := by
    intro x y ⟨q⟩
    induction q with
    | nil => exact id
    | @cons a b _ hab _ ih => exact fun ha ↦ ih (hclosed a b hab ha)
  exact hreach (hconn.preconnected v w) p.start_mem_support

/-- In a connected $2$-regular finite simple graph, every cycle has length equal to `|V|`. -/
theorem Walk.IsCycle.length_eq_card_of_isRegularOfDegree_two
    [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2)
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    p.length = Fintype.card V := by
  classical
  exact (Walk.IsCycle.isHamiltonianCycle_of_isRegularOfDegree_two hconn hreg hp).length_eq

private lemma oneFactor_le_toSubgraph_of_isHamiltonianCycle [DecidableEq V]
    {G : SimpleGraph V} {μ₁ μ₂ : V → V}
    (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂)
    (hdisj : ∀ v : V, μ₁ v ≠ μ₂ v)
    {a : V} {p : (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).Walk a a}
    (hp : p.IsHamiltonianCycle) :
    hμ₁.toSimpleGraph ≤
      (p.map (Hom.ofLE (sup_le hμ₁.isKFactor_toSimpleGraph.le
        hμ₂.isKFactor_toSimpleGraph.le))).toSubgraph.spanningCoe := by
  let H := hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph
  intro u v huv
  have hu_mem : u ∈ p.support := hp.mem_support u
  have hsub : p.toSubgraph.spanningCoe.neighborSet u ⊆ H.neighborSet u :=
    fun z hz ↦ p.toSubgraph.adj_sub hz
  have hncard_p : (p.toSubgraph.spanningCoe.neighborSet u).ncard = 2 := by
    change (p.toSubgraph.neighborSet u).ncard = 2
    exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two hu_mem
  have hns_H : H.neighborSet u = {μ₁ u, μ₂ u} := by
    ext w
    simp only [H, mem_neighborSet, SimpleGraph.sup_adj, IsOneFactor.toSimpleGraph_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hfin_H : (H.neighborSet u).Finite := by
    rw [hns_H]
    exact Set.toFinite _
  have hncard_H : (H.neighborSet u).ncard = 2 := by
    rw [hns_H]
    exact Set.ncard_pair (hdisj u)
  have heq : p.toSubgraph.spanningCoe.neighborSet u = H.neighborSet u :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hncard_p, hncard_H]) hfin_H
  have hadj_H : H.Adj u v := Or.inl huv
  have hadj_p : p.toSubgraph.Adj u v := by
    have : v ∈ p.toSubgraph.spanningCoe.neighborSet u := heq ▸ hadj_H
    exact this
  rw [Subgraph.spanningCoe_adj, _root_.SimpleGraph.Walk.toSubgraph_map]
  exact ⟨u, v, hadj_p, rfl, rfl⟩

/-- A finite simple graph is PMH if and only if it admits a `1`-factor and every `1`-factor
extends to a Hamiltonian cycle of `G`. -/
theorem isPMH_iff_forall_exists_isHamiltonianCycle [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} :
    IsPMH G ↔
      (∃ μ : V → V, G.IsOneFactor μ) ∧
        ∀ ⦃μ : V → V⦄ (hμ : G.IsOneFactor μ),
          ∃ (a : V) (p : G.Walk a a),
            p.IsHamiltonianCycle ∧ hμ.toSimpleGraph ≤ p.toSubgraph.spanningCoe := by
  refine ⟨fun ⟨hex, h⟩ ↦ ⟨hex, fun μ₁ hμ₁ ↦ ?_⟩, fun ⟨hex, h⟩ ↦ ⟨hex, fun μ₁ hμ₁ ↦ ?_⟩⟩
  · obtain ⟨μ₂, hμ₂, hdisj, hham⟩ := h hμ₁
    have hcard : 3 ≤ Fintype.card V :=
      three_le_card_of_disjoint_oneFactors_connected hμ₁ hμ₂ hdisj hham.connected
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    have : Nontrivial V := ⟨⟨x, y, hxy⟩⟩
    obtain ⟨q, hq⟩ := hham.exists_isHamiltonianCycle x
    let hle := sup_le hμ₁.isKFactor_toSimpleGraph.le hμ₂.isKFactor_toSimpleGraph.le
    refine ⟨x, q.map (Hom.ofLE hle), hq.map Function.bijective_id, ?_⟩
    exact oneFactor_le_toSubgraph_of_isHamiltonianCycle hμ₁ hμ₂ hdisj hq
  · obtain ⟨a, p, hp, hle⟩ := h hμ₁
    let C := p.toSubgraph.spanningCoe
    have hC_sub : C ≤ G := p.toSubgraph.spanningCoe_le
    have hC_fin : ∀ v : V, (C.neighborSet v).Finite := fun v ↦
      p.finite_neighborSet_toSubgraph
    have hC_deg : ∀ v : V, (C.neighborSet v).ncard = 2 := fun v ↦ by
      change (p.toSubgraph.neighborSet v).ncard = 2
      exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)
    have hμ₁_mem : ∀ v : V, μ₁ v ∈ C.neighborSet v := fun v ↦
      hle ((hμ₁.toSimpleGraph_adj v (μ₁ v)).mpr rfl)
    have herase_card : ∀ v : V, (C.neighborSet v \ {μ₁ v}).ncard = 1 := fun v ↦ by
      rw [Set.ncard_sdiff_singleton_of_mem (hμ₁_mem v), hC_deg v]
    have hex_partner : ∀ v : V, ∃ w : V, C.neighborSet v \ {μ₁ v} = {w} :=
      fun v ↦ Set.ncard_eq_one.mp (herase_card v)
    let μ₂ : V → V := fun v ↦ (hex_partner v).choose
    have hμ₂_eq : ∀ v : V, C.neighborSet v \ {μ₁ v} = {μ₂ v} :=
      fun v ↦ (hex_partner v).choose_spec
    have hμ₂_mem : ∀ v : V, μ₂ v ∈ C.neighborSet v \ {μ₁ v} := fun v ↦ by
      rw [hμ₂_eq v]; exact Set.mem_singleton (μ₂ v)
    have hμ₂_adj_C : ∀ v : V, C.Adj v (μ₂ v) := fun v ↦ (hμ₂_mem v).1
    have hdisj : ∀ v : V, μ₁ v ≠ μ₂ v := fun v h ↦
      (hμ₂_mem v).2 (Set.mem_singleton_iff.mpr h.symm)
    have hμ₂_inv : Function.Involutive μ₂ := by
      intro v
      let w := μ₂ v
      have hw_adj_v : C.Adj w v := (hμ₂_adj_C v).symm
      have hw_adj_μ₁ : C.Adj w (μ₁ w) := hle ((hμ₁.toSimpleGraph_adj w (μ₁ w)).mpr rfl)
      have hv_ne : v ≠ μ₁ w := by
        intro h
        have h1 : μ₁ v = μ₁ (μ₁ w) := congrArg μ₁ h
        rw [hμ₁.apply_apply] at h1
        exact hdisj v h1
      have hsub_w : ({v, μ₁ w} : Set V) ⊆ C.neighborSet w := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hw_adj_v
        · exact hw_adj_μ₁
      have hcard_pair : ({v, μ₁ w} : Set V).ncard = 2 := Set.ncard_pair hv_ne
      have hset_eq : C.neighborSet w = {v, μ₁ w} :=
        (Set.eq_of_subset_of_ncard_le hsub_w (by rw [hC_deg w, hcard_pair]) (hC_fin w)).symm
      have hv_mem_diff : v ∈ C.neighborSet w \ {μ₁ w} :=
        ⟨hset_eq ▸ Set.mem_insert v {μ₁ w}, Set.mem_singleton_iff.not.mpr hv_ne⟩
      rw [hμ₂_eq w, Set.mem_singleton_iff] at hv_mem_diff
      exact hv_mem_diff.symm
    have hμ₂ : G.IsOneFactor μ₂ := ⟨hμ₂_inv, fun v ↦ hC_sub (hμ₂_adj_C v)⟩
    have hsup_eq : hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph = C := by
      ext u v
      constructor
      · rintro (h1 | h2)
        · exact hle h1
        · rw [hμ₂.toSimpleGraph_adj] at h2
          exact h2 ▸ hμ₂_adj_C u
      · intro huv
        by_cases hv1 : v = μ₁ u
        · exact Or.inl ((hμ₁.toSimpleGraph_adj u v).mpr hv1.symm)
        · have hv_er : v ∈ C.neighborSet u \ {μ₁ u} := ⟨huv, Set.mem_singleton_iff.not.mpr hv1⟩
          rw [hμ₂_eq u, Set.mem_singleton_iff] at hv_er
          exact Or.inr ((hμ₂.toSimpleGraph_adj u v).mpr hv_er.symm)
    refine ⟨μ₂, hμ₂, hdisj, ?_⟩
    rw [hsup_eq]
    exact (hp.transfer (H := C) fun _ he ↦ p.mem_edges_toSubgraph.mpr he).isHamiltonian

private lemma isOneFactor_of_isPerfectMatching {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    ∃ (μ : V → V) (hμ : G.IsOneFactor μ), hμ.toSubgraph = M := by
  classical
  have hverts : M.verts = Set.univ := Set.eq_univ_iff_forall.mpr hM.2
  rw [Subgraph.isPerfectMatching_iff] at hM
  let μ : V → V := fun v ↦ (hM v).choose
  have hMadj : ∀ v : V, M.Adj v (μ v) := fun v ↦ (hM v).choose_spec.1
  have hMuniq : ∀ v w : V, M.Adj v w → w = μ v := fun v w hw ↦ (hM v).choose_spec.2 w hw
  have hinv : Function.Involutive μ := fun v ↦ (hMuniq (μ v) v (hMadj v).symm).symm
  have hμ : G.IsOneFactor μ := ⟨hinv, fun v ↦ M.adj_sub (hMadj v)⟩
  refine ⟨μ, hμ, ?_⟩
  ext u v
  · simp [hverts]
  · simp only [IsOneFactor.toSubgraph_adj]
    exact ⟨fun h ↦ h ▸ hMadj u, fun h ↦ (hMuniq u v h).symm⟩

/-- Equivalence between `PaperLib.SimpleGraph.IsPMH` and the subgraph perfect-matching
formulation. -/
theorem isPMH_iff_subgraph [Fintype V] [DecidableEq V] {G : SimpleGraph V} :
    IsPMH G ↔
      (∃ M : G.Subgraph, M.IsPerfectMatching) ∧
        ∀ ⦃M₁ : G.Subgraph⦄, M₁.IsPerfectMatching →
          ∃ M₂ : G.Subgraph, M₂.IsPerfectMatching ∧ Disjoint M₁.edgeSet M₂.edgeSet ∧
            (M₁ ⊔ M₂).spanningCoe.IsHamiltonian := by
  classical
  refine ⟨fun ⟨hex, h⟩ ↦ ⟨exists_isOneFactor_iff_exists_isPerfectMatching.mp hex,
      fun M₁ hM₁ ↦ ?_⟩, fun ⟨hex, h⟩ ↦ ⟨exists_isOneFactor_iff_exists_isPerfectMatching.mpr hex,
      fun μ₁ hμ₁ ↦ ?_⟩⟩
  · obtain ⟨μ₁, hμ₁, rfl⟩ := isOneFactor_of_isPerfectMatching hM₁
    obtain ⟨μ₂, hμ₂, hdisj, hham⟩ := h hμ₁
    refine ⟨hμ₂.toSubgraph, hμ₂.isPerfectMatching_toSubgraph, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro e he1 he2
      induction e with | mk u v
      simp only [Subgraph.mem_edgeSet, IsOneFactor.toSubgraph_adj] at he1 he2
      exact hdisj u (he1.trans he2.symm)
    · convert hham using 1
      ext u v
      simp [Subgraph.spanningCoe_adj, SimpleGraph.sup_adj]
  · obtain ⟨M₂, hM₂, hdisj, hham⟩ := h hμ₁.isPerfectMatching_toSubgraph
    obtain ⟨μ₂, hμ₂, rfl⟩ := isOneFactor_of_isPerfectMatching hM₂
    refine ⟨μ₂, hμ₂, fun v heq ↦ ?_, ?_⟩
    · have h1 : s(v, μ₁ v) ∈ hμ₁.toSubgraph.edgeSet :=
        (hμ₁.toSubgraph_adj v (μ₁ v)).mpr rfl
      have h2 : s(v, μ₁ v) ∈ hμ₂.toSubgraph.edgeSet :=
        (hμ₂.toSubgraph_adj v (μ₁ v)).mpr heq.symm
      exact Set.disjoint_left.mp hdisj h1 h2
    · convert hham using 1
      ext u v
      simp [Subgraph.spanningCoe_adj, SimpleGraph.sup_adj]

end Equivalences

section Witnesses

private def fin4SwapEven : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

private def fin4SwapDiag : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1

private def fin4SwapOdd : Fin 4 → Fin 4
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 0

private lemma isOneFactor_cycle4_even : (cycleGraph 4).IsOneFactor fin4SwapEven :=
  ⟨fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> decide⟩

private lemma isOneFactor_cycle4_odd : (cycleGraph 4).IsOneFactor fin4SwapOdd :=
  ⟨fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> decide⟩

private lemma reachable_zero_cycle4_sup (v : Fin 4) :
    (isOneFactor_cycle4_even.toSimpleGraph ⊔
      isOneFactor_cycle4_odd.toSimpleGraph).Reachable 0 v := by
  let H := isOneFactor_cycle4_even.toSimpleGraph ⊔ isOneFactor_cycle4_odd.toSimpleGraph
  change H.Reachable 0 v
  fin_cases v
  · exact Reachable.refl 0
  · exact Adj.reachable (Or.inl rfl)
  · exact (Adj.reachable (Or.inl rfl : H.Adj 0 1)).trans
      (Adj.reachable (Or.inr rfl : H.Adj 1 2))
  · exact Adj.reachable (Or.inr rfl)

private lemma connected_cycle4_sup :
    (isOneFactor_cycle4_even.toSimpleGraph ⊔ isOneFactor_cycle4_odd.toSimpleGraph).Connected :=
  ⟨fun u v ↦ (reachable_zero_cycle4_sup u).symm.trans (reachable_zero_cycle4_sup v)⟩

private lemma fin4_fun_eq (f g : Fin 4 → Fin 4)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The $4$-cycle `cycleGraph 4` is PMH. -/
theorem isPMH_cycleGraph_four : IsPMH (cycleGraph 4) := by
  rw [isPMH_iff_forall_connected]
  refine ⟨⟨fin4SwapEven, isOneFactor_cycle4_even⟩, fun μ hμ ↦ ?_⟩
  have hcases : μ = fin4SwapEven ∨ μ = fin4SwapOdd := by
    have hadj0 : (cycleGraph 4).Adj 0 (μ 0) := hμ.adj 0
    have hadj1 : (cycleGraph 4).Adj 1 (μ 1) := hμ.adj 1
    have hadj2 : (cycleGraph 4).Adj 2 (μ 2) := hμ.adj 2
    have h0_cases : μ 0 = 0 ∨ μ 0 = 1 ∨ μ 0 = 2 ∨ μ 0 = 3 := by omega
    rcases h0_cases with h0 | h0 | h0 | h0
    · rw [h0] at hadj0; exact absurd hadj0 (by decide)
    · have h1 : μ 1 = 0 := by simpa [h0] using hμ.apply_apply 0
      have h2_cases : μ 2 = 0 ∨ μ 2 = 1 ∨ μ 2 = 2 ∨ μ 2 = 3 := by omega
      rcases h2_cases with h2 | h2 | h2 | h2
      · exact absurd (h0.symm.trans (by simpa [h2] using hμ.apply_apply 2)) (by decide)
      · exact absurd (h1.symm.trans (by simpa [h2] using hμ.apply_apply 2)) (by decide)
      · rw [h2] at hadj2; exact absurd hadj2 (by decide)
      · have h3 : μ 3 = 2 := by simpa [h2] using hμ.apply_apply 2
        exact Or.inl (fin4_fun_eq μ fin4SwapEven h0 h1 h2 h3)
    · rw [h0] at hadj0; exact absurd hadj0 (by decide)
    · have h3 : μ 3 = 0 := by simpa [h0] using hμ.apply_apply 0
      have h1_cases : μ 1 = 0 ∨ μ 1 = 1 ∨ μ 1 = 2 ∨ μ 1 = 3 := by omega
      rcases h1_cases with h1 | h1 | h1 | h1
      · have h0' : μ 0 = 1 := by simpa [h1] using hμ.apply_apply 1
        exact absurd (h0.symm.trans h0') (by decide)
      · rw [h1] at hadj1; exact absurd hadj1 (by decide)
      · have h2 : μ 2 = 1 := by simpa [h1] using hμ.apply_apply 1
        exact Or.inr (fin4_fun_eq μ fin4SwapOdd h0 h1 h2 h3)
      · exact absurd (h3.symm.trans (by simpa [h1] using hμ.apply_apply 1)) (by decide)
  rcases hcases with rfl | rfl
  · exact ⟨fin4SwapOdd, isOneFactor_cycle4_odd, fun v ↦ by fin_cases v <;> decide,
      connected_cycle4_sup⟩
  · refine ⟨fin4SwapEven, isOneFactor_cycle4_even, fun v ↦ by fin_cases v <;> decide, ?_⟩
    rw [sup_comm]
    exact connected_cycle4_sup

private lemma isOneFactor_top4_even : (⊤ : SimpleGraph (Fin 4)).IsOneFactor fin4SwapEven :=
  ⟨fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> decide⟩

private lemma isOneFactor_top4_diag : (⊤ : SimpleGraph (Fin 4)).IsOneFactor fin4SwapDiag :=
  ⟨fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> decide⟩

private lemma isOneFactor_top4_odd : (⊤ : SimpleGraph (Fin 4)).IsOneFactor fin4SwapOdd :=
  ⟨fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> decide⟩

private lemma reachable_zero_top4_even_diag (v : Fin 4) :
    (isOneFactor_top4_even.toSimpleGraph ⊔
      isOneFactor_top4_diag.toSimpleGraph).Reachable 0 v := by
  let H := isOneFactor_top4_even.toSimpleGraph ⊔ isOneFactor_top4_diag.toSimpleGraph
  change H.Reachable 0 v
  fin_cases v
  · exact Reachable.refl 0
  · exact Adj.reachable (Or.inl rfl)
  · exact Adj.reachable (Or.inr rfl)
  · exact (Adj.reachable (Or.inl rfl : H.Adj 0 1)).trans
      (Adj.reachable (Or.inr rfl : H.Adj 1 3))

private lemma reachable_zero_top4_diag_odd (v : Fin 4) :
    (isOneFactor_top4_diag.toSimpleGraph ⊔
      isOneFactor_top4_odd.toSimpleGraph).Reachable 0 v := by
  let H := isOneFactor_top4_diag.toSimpleGraph ⊔ isOneFactor_top4_odd.toSimpleGraph
  change H.Reachable 0 v
  fin_cases v
  · exact Reachable.refl 0
  · exact (Adj.reachable (Or.inl rfl : H.Adj 0 2)).trans
      (Adj.reachable (Or.inr rfl : H.Adj 2 1))
  · exact Adj.reachable (Or.inl rfl)
  · exact Adj.reachable (Or.inr rfl)

/-- The complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) is PMH. -/
theorem isPMH_top_fin_four : IsPMH (⊤ : SimpleGraph (Fin 4)) := by
  rw [isPMH_iff_forall_connected]
  refine ⟨⟨fin4SwapEven, isOneFactor_top4_even⟩, fun μ hμ ↦ ?_⟩
  have hcases : μ = fin4SwapEven ∨ μ = fin4SwapDiag ∨ μ = fin4SwapOdd := by
    have h0 : μ 0 = 1 ∨ μ 0 = 2 ∨ μ 0 = 3 := by have := hμ.ne 0; omega
    rcases h0 with h0 | h0 | h0
    · have h1 : μ 1 = 0 := by simpa [h0] using hμ.apply_apply 0
      have h2ne0 : μ 2 ≠ 0 := fun h ↦ by
        have := hμ.apply_apply 2; rw [h, h0] at this; exact absurd this (by decide)
      have h2ne1 : μ 2 ≠ 1 := fun h ↦ by
        have := hμ.apply_apply 2; rw [h, h1] at this; exact absurd this (by decide)
      have h2ne2 : μ 2 ≠ 2 := hμ.ne 2
      have h2 : μ 2 = 3 := by omega
      have h3 : μ 3 = 2 := by simpa [h2] using hμ.apply_apply 2
      exact Or.inl (fin4_fun_eq μ fin4SwapEven h0 h1 h2 h3)
    · have h2 : μ 2 = 0 := by simpa [h0] using hμ.apply_apply 0
      have h1ne0 : μ 1 ≠ 0 := fun h ↦ by
        have := hμ.apply_apply 1; rw [h, h0] at this; exact absurd this (by decide)
      have h1ne2 : μ 1 ≠ 2 := fun h ↦ by
        have := hμ.apply_apply 1; rw [h, h2] at this; exact absurd this (by decide)
      have h1ne1 : μ 1 ≠ 1 := hμ.ne 1
      have h1 : μ 1 = 3 := by omega
      have h3 : μ 3 = 1 := by simpa [h1] using hμ.apply_apply 1
      exact Or.inr (Or.inl (fin4_fun_eq μ fin4SwapDiag h0 h1 h2 h3))
    · have h3 : μ 3 = 0 := by simpa [h0] using hμ.apply_apply 0
      have h1ne0 : μ 1 ≠ 0 := fun h ↦ by
        have := hμ.apply_apply 1; rw [h, h0] at this; exact absurd this (by decide)
      have h1ne3 : μ 1 ≠ 3 := fun h ↦ by
        have := hμ.apply_apply 1; rw [h, h3] at this; exact absurd this (by decide)
      have h1ne1 : μ 1 ≠ 1 := hμ.ne 1
      have h1 : μ 1 = 2 := by omega
      have h2 : μ 2 = 1 := by simpa [h1] using hμ.apply_apply 1
      exact Or.inr (Or.inr (fin4_fun_eq μ fin4SwapOdd h0 h1 h2 h3))
  rcases hcases with rfl | rfl | rfl
  · exact ⟨fin4SwapDiag, isOneFactor_top4_diag, fun v ↦ by fin_cases v <;> decide,
      ⟨fun u v ↦ (reachable_zero_top4_even_diag u).symm.trans (reachable_zero_top4_even_diag v)⟩⟩
  · exact ⟨fin4SwapOdd, isOneFactor_top4_odd, fun v ↦ by fin_cases v <;> decide,
      ⟨fun u v ↦ (reachable_zero_top4_diag_odd u).symm.trans (reachable_zero_top4_diag_odd v)⟩⟩
  · refine ⟨fin4SwapDiag, isOneFactor_top4_diag, fun v ↦ by fin_cases v <;> decide, ?_⟩
    rw [sup_comm]
    exact ⟨fun u v ↦ (reachable_zero_top4_diag_odd u).symm.trans (reachable_zero_top4_diag_odd v)⟩

/-- The complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`) is not PMH. -/
theorem not_isPMH_top_fin_two : ¬ IsPMH (⊤ : SimpleGraph (Fin 2)) := fun h ↦ by
  have h4 := h.four_le_card
  simp at h4

/-- The $4$-vertex path `pathGraph 4` admits a `1`-factor but is not PMH. -/
theorem not_isPMH_pathGraph_four : ¬ IsPMH (pathGraph 4) := by
  intro h
  have hμ₀ : (pathGraph 4).IsOneFactor fin4SwapEven :=
    ⟨fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> decide⟩
  obtain ⟨μ₂, hμ₂, hdisj, -⟩ := h.2 hμ₀
  have hadj : (pathGraph 4).Adj 0 (μ₂ 0) := hμ₂.adj 0
  have h0_cases : μ₂ 0 = 0 ∨ μ₂ 0 = 1 ∨ μ₂ 0 = 2 ∨ μ₂ 0 = 3 := by omega
  rcases h0_cases with h0 | h0 | h0 | h0
  · rw [h0] at hadj; exact absurd hadj (by decide)
  · exact hdisj 0 h0.symm
  · rw [h0] at hadj; exact absurd hadj (by decide)
  · rw [h0] at hadj; exact absurd hadj (by decide)

/-- Every odd cycle graph `cycleGraph (2 * k + 1)` is not PMH. -/
theorem not_isPMH_cycleGraph_odd (k : ℕ) : ¬ IsPMH (cycleGraph (2 * k + 1)) := by
  intro h
  obtain ⟨m, hm⟩ := h.even_card
  rw [Fintype.card_fin] at hm
  omega

end Witnesses

end PaperLib.SimpleGraph
