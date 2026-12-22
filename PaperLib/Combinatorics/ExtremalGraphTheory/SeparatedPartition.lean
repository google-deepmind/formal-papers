module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.GraphFactor.ParityFactor

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Separated Complement Partitions and Component-Count Extremal Edge Bounds

This module introduces separated complement partitions `SimpleGraph.IsSeparatedComplementPartition`
of a finite simple graph `G` relative to a vertex separator `S`, constructs antitone `r`-part
separated partitions whenever `G - S` has at least `r ≥ 1` connected components, and lifts the
clique-union join edge inequalities of `PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin`
from clique unions to arbitrary finite simple graphs.

Specifically, any graph `G` admitting a separated complement partition `(S, P)` embeds as a
spanning subgraph of `SimpleGraph.joinCliqueUnion S.card (fun i ↦ (P i).card)`, with edge-count
equality if and only if `G` is isomorphic to that join. Combining this dominating join with the
Zheng–Li–Luo–Wang convexity bound yields sharp upper bounds on `G.edgeFinset.card` in terms of
`SimpleGraph.extremalJoinClique`, together with exact graph-isomorphism rigidity characterizations,
both under a uniform minimum-degree lower bound outside `S` and in the degree-free `p = 1` case.
We also establish the exact degree-sum complement edge identity and its component-count edge bound.

## Main declarations

- `SimpleGraph.IsSeparatedComplementPartition`, `SimpleGraph.isSeparatedComplementPartition_def`,
  `SimpleGraph.isSeparatedComplementPartition_iff`: predicate asserting that `S` and
  `P : ι → Finset V` partition `V` with no edges of `G` between distinct parts `P i` and `P j`,
  together with projections (`disjoint_left`, `pairwise_disjoint`, `union_biUnion_eq_univ`,
  `not_adj_of_ne`), membership and cardinality identities (`disjoint_biUnion`, `biUnion_eq_compl`,
  `exists_mem_part`, `card_add_sum_eq`, `sum_card_eq_sub`), monotonicity, equivalence reindexing,
  and vertex-degree upper bounds (`neighborFinset_subset`, `degree_le_add_card_sub_one`,
  `le_card_of_le_degree`).
- `SimpleGraph.exists_antitone_isSeparatedComplementPartition`,
  `SimpleGraph.exists_antitone_isSeparatedComplementPartition_of_forall_le_degree`,
  `SimpleGraph.add_mul_le_card_of_le_componentsCard`: existence of antitone `r`-part separated
  complement partitions from `r ≤ G.componentsCard (S : Set V)` and the resulting order lower bound.
- `SimpleGraph.IsSeparatedComplementPartition.vertexEquiv`,
  `SimpleGraph.IsSeparatedComplementPartition.vertexEquiv_of_mem_left`,
  `SimpleGraph.IsSeparatedComplementPartition.vertexEquiv_of_mem_part`,
  `SimpleGraph.IsSeparatedComplementPartition.vertexEquiv_symm_inl`,
  `SimpleGraph.IsSeparatedComplementPartition.vertexEquiv_symm_inr`,
  `SimpleGraph.IsSeparatedComplementPartition.le_comap_joinCliqueUnion`,
  `SimpleGraph.IsSeparatedComplementPartition.card_edgeFinset_le_joinCliqueUnion`,
  `SimpleGraph.IsSeparatedComplementPartition.card_edgeFinset_eq_joinCliqueUnion_iff`,
  `SimpleGraph.IsSeparatedComplementPartition.card_edgeFinset_le_extremalJoinClique`,
  `SimpleGraph.IsSeparatedComplementPartition.card_edgeFinset_eq_extremalJoinClique_iff`:
  dominating clique-union join embedding, edge-count bounds, and isomorphism rigidity.
- `SimpleGraph.card_edgeFinset_le_extremalJoinClique_of_le_componentsCard`,
  `SimpleGraph.card_edgeFinset_eq_extremalJoinClique_iff_of_le_componentsCard`,
  `SimpleGraph.card_edgeFinset_le_extremalJoinClique_one_of_le_componentsCard`,
  `SimpleGraph.card_edgeFinset_eq_extremalJoinClique_one_iff_of_le_componentsCard`:
  component-count extremal edge bounds and isomorphism characterizations.
- `SimpleGraph.card_edgeFinset_add_induce_eq_sum_degree_add_induce_compl`,
  `SimpleGraph.card_edgeFinset_le_sum_degree_add_choose_of_le_componentsCard`,
  `SimpleGraph.card_edgeFinset_le_sum_degree_add_choose_of_componentsCard`:
  degree-sum complement edge identity and component-count edge bound.
- `SimpleGraph.isSeparatedComplementPartition_edge_fin_three`,
  `SimpleGraph.not_isSeparatedComplementPartition_top_fin_three`,
  `SimpleGraph.extremalJoinClique_componentsCard_witness`:
  concrete nontriviality and sharpness witnesses on `Fin 3`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Separated complement partitions -/

section SeparatedPartition

variable {V ι ι' : Type*}

/-- A pair `(S, P)` is a **separated complement partition** of a finite simple graph `G` if `S` is
disjoint from every part `P i`, the parts `P i` are pairwise disjoint, `S` together with the union
of the parts covers all of `V`, and no edge of `G` joins vertices in distinct parts `P i` and
`P j`. -/
def IsSeparatedComplementPartition [Fintype V] [Fintype ι] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (P : ι → Finset V) : Prop :=
  (∀ i, Disjoint S (P i)) ∧
  Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
  S ∪ Finset.univ.biUnion P = Finset.univ ∧
  ∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, ¬ G.Adj u v

/-- Definitional unfolding of `SimpleGraph.IsSeparatedComplementPartition`. -/
theorem isSeparatedComplementPartition_def [Fintype V] [Fintype ι] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (P : ι → Finset V) :
    G.IsSeparatedComplementPartition S P =
      ((∀ i, Disjoint S (P i)) ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
      S ∪ Finset.univ.biUnion P = Finset.univ ∧
      ∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, ¬ G.Adj u v) := rfl

@[simp, grind =]
theorem isSeparatedComplementPartition_iff [Fintype V] [Fintype ι] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {P : ι → Finset V} :
    G.IsSeparatedComplementPartition S P ↔
      (∀ i, Disjoint S (P i)) ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
      S ∪ Finset.univ.biUnion P = Finset.univ ∧
      ∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, ¬ G.Adj u v := Iff.rfl

section API

variable [Fintype V] [Fintype ι] [DecidableEq V] {G G' : SimpleGraph V} {S : Finset V}
  {P : ι → Finset V}

theorem IsSeparatedComplementPartition.disjoint_left
    (h : G.IsSeparatedComplementPartition S P) (i : ι) : Disjoint S (P i) :=
  h.1 i

theorem IsSeparatedComplementPartition.pairwise_disjoint
    (h : G.IsSeparatedComplementPartition S P) : Pairwise (fun i j ↦ Disjoint (P i) (P j)) :=
  h.2.1

theorem IsSeparatedComplementPartition.union_biUnion_eq_univ
    (h : G.IsSeparatedComplementPartition S P) : S ∪ Finset.univ.biUnion P = Finset.univ :=
  h.2.2.1

theorem IsSeparatedComplementPartition.not_adj_of_ne
    (h : G.IsSeparatedComplementPartition S P) {i j : ι} (hij : i ≠ j)
    {u v : V} (hu : u ∈ P i) (hv : v ∈ P j) : ¬ G.Adj u v :=
  h.2.2.2 i j hij u hu v hv

/-- In a separated complement partition `(S, P)`, `S` is disjoint from `Finset.univ.biUnion P`. -/
theorem IsSeparatedComplementPartition.disjoint_biUnion
    (h : G.IsSeparatedComplementPartition S P) : Disjoint S (Finset.univ.biUnion P) := by
  rw [Finset.disjoint_biUnion_right]
  exact fun i _ ↦ h.disjoint_left i

/-- In a separated complement partition `(S, P)`, the union of the parts equals `Sᶜ`. -/
theorem IsSeparatedComplementPartition.biUnion_eq_compl
    (h : G.IsSeparatedComplementPartition S P) : Finset.univ.biUnion P = Sᶜ := by
  ext v
  simp only [Finset.mem_compl]
  constructor
  · intro hv hvS
    exact Finset.disjoint_left.mp h.disjoint_biUnion hvS hv
  · intro hvS
    have hmem : v ∈ S ∪ Finset.univ.biUnion P := by
      rw [h.union_biUnion_eq_univ]
      exact Finset.mem_univ v
    exact (Finset.mem_union.mp hmem).resolve_left hvS

/-- In a separated complement partition `(S, P)`, `S.card + ∑ i, (P i).card = Fintype.card V`. -/
theorem IsSeparatedComplementPartition.card_add_sum_eq
    (h : G.IsSeparatedComplementPartition S P) :
    S.card + ∑ i : ι, (P i).card = Fintype.card V := by
  have hcard : (S ∪ Finset.univ.biUnion P).card = Fintype.card V := by
    rw [h.union_biUnion_eq_univ, Finset.card_univ]
  rw [Finset.card_union_of_disjoint h.disjoint_biUnion,
    Finset.card_biUnion fun i _ j _ hij ↦ h.pairwise_disjoint hij] at hcard
  exact hcard

/-- In a separated complement partition `(S, P)`, `∑ i, (P i).card = Fintype.card V - S.card`. -/
theorem IsSeparatedComplementPartition.sum_card_eq_sub
    (h : G.IsSeparatedComplementPartition S P) :
    ∑ i : ι, (P i).card = Fintype.card V - S.card := by
  have htot := h.card_add_sum_eq
  omega

/-- Every spanning subgraph inherits any separated complement partition of the ambient graph. -/
theorem IsSeparatedComplementPartition.mono
    (h : G.IsSeparatedComplementPartition S P) (hle : G' ≤ G) :
    G'.IsSeparatedComplementPartition S P :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ _ hij _ hu _ hv hadj ↦ h.not_adj_of_ne hij hu hv (hle hadj)⟩

/-- Reindexing the parts of a separated complement partition along an equivalence `e : ι' ≃ ι`
preserves `SimpleGraph.IsSeparatedComplementPartition`. -/
theorem IsSeparatedComplementPartition.comp_equiv [Fintype ι']
    (h : G.IsSeparatedComplementPartition S P) (e : ι' ≃ ι) :
    G.IsSeparatedComplementPartition S (P ∘ e) := by
  refine ⟨fun i ↦ h.disjoint_left (e i), fun i j hij ↦ h.pairwise_disjoint (e.injective.ne hij),
    ?_, fun i j hij u hu v hv ↦ h.not_adj_of_ne (e.injective.ne hij) hu hv⟩
  have hbi : Finset.univ.biUnion (P ∘ e) = Finset.univ.biUnion P := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩
  rw [hbi, h.union_biUnion_eq_univ]

/-- Every neighbor of a vertex `v ∈ P i` in a separated complement partition `(S, P)` lies in
`S ∪ (P i).erase v`. -/
theorem IsSeparatedComplementPartition.neighborFinset_subset [DecidableRel G.Adj]
    (h : G.IsSeparatedComplementPartition S P) {i : ι} {v : V} (hv : v ∈ P i) :
    G.neighborFinset v ⊆ S ∪ (P i).erase v := by
  intro w hw
  have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hw
  have hne : w ≠ v := hadj.ne.symm
  by_cases hwS : w ∈ S
  · exact Finset.mem_union_left _ hwS
  · have hwbi : w ∈ Finset.univ.biUnion P := by
      rw [h.biUnion_eq_compl]
      exact Finset.mem_compl.mpr hwS
    obtain ⟨j, -, hwj⟩ := Finset.mem_biUnion.mp hwbi
    have hij : i = j := by
      by_contra hneij
      exact h.not_adj_of_ne hneij hv hwj hadj
    subst hij
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hwj⟩)

/-- Every vertex `v ∈ P i` in a separated complement partition `(S, P)` has degree at most
`S.card + (P i).card - 1`. -/
theorem IsSeparatedComplementPartition.degree_le_add_card_sub_one [DecidableRel G.Adj]
    (h : G.IsSeparatedComplementPartition S P) {i : ι} {v : V} (hv : v ∈ P i) :
    G.degree v ≤ S.card + (P i).card - 1 := by
  have hcard : 1 ≤ (P i).card := Finset.one_le_card.mpr ⟨v, hv⟩
  have hle : G.degree v ≤ (S ∪ (P i).erase v).card := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_card (h.neighborFinset_subset hv)
  have hunion : (S ∪ (P i).erase v).card ≤ S.card + ((P i).erase v).card :=
    Finset.card_union_le S ((P i).erase v)
  rw [Finset.card_erase_of_mem hv] at hunion
  omega

/-- If a vertex `v ∈ P i` in a separated complement partition `(S, P)` has degree at least `d`, then
`d + 1 - S.card ≤ (P i).card`. -/
theorem IsSeparatedComplementPartition.le_card_of_le_degree [DecidableRel G.Adj]
    (h : G.IsSeparatedComplementPartition S P) {i : ι} {v : V} (hv : v ∈ P i) {d : ℕ}
    (hd : d ≤ G.degree v) :
    d + 1 - S.card ≤ (P i).card := by
  have hcard : 1 ≤ (P i).card := Finset.one_le_card.mpr ⟨v, hv⟩
  have hdeg := h.degree_le_add_card_sub_one hv
  omega

end API

end SeparatedPartition

/-! ### Existence of antitone separated complement partitions -/

section Existence

variable {V : Type*}

/-- If deleting `S` from a finite graph `G` leaves at least `r ≥ 1` connected components, then `G`
admits a separated complement partition `(S, P)` into `r` nonempty parts `P : Fin r → Finset V`
ordered by decreasing cardinality (`Antitone (fun i ↦ (P i).card)`). -/
theorem exists_antitone_isSeparatedComplementPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {r : ℕ} [NeZero r]
    (hr : r ≤ G.componentsCard (S : Set V)) :
    ∃ P : Fin r → Finset V,
      G.IsSeparatedComplementPartition S P ∧
      Antitone (fun i ↦ (P i).card) ∧
      ∀ i, 1 ≤ (P i).card := by
  classical
  let H : SimpleGraph ((S : Set V)ᶜ : Set V) := G.induce (S : Set V)ᶜ
  have : Finite H.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  let : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let k : ℕ := Fintype.card H.ConnectedComponent
  have hk_eq : k = G.componentsCard (S : Set V) :=
    (G.componentsCard_eq_fintypeCard (S : Set V)).symm
  have hrk : r ≤ k := hk_eq ▸ hr
  let eC : Fin k ≃ H.ConnectedComponent := (Fintype.equivFin H.ConnectedComponent).symm
  let Q : Fin k → Finset V := fun j ↦
    Finset.univ.filter fun v ↦ ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = eC j
  have hQ_disjS : ∀ j, Disjoint S (Q j) := by
    intro j
    rw [Finset.disjoint_left]
    intro v hvS hvQ
    rcases (Finset.mem_filter.mp hvQ).2 with ⟨hvnotS, _⟩
    exact hvnotS hvS
  have hQ_pair : Pairwise (fun j₁ j₂ ↦ Disjoint (Q j₁) (Q j₂)) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases (Finset.mem_filter.mp hv₁).2 with ⟨_, h1⟩
    rcases (Finset.mem_filter.mp hv₂).2 with ⟨_, h2⟩
    exact hne (eC.injective (h1.symm.trans h2))
  have hQ_nonempty : ∀ j, (Q j).Nonempty := by
    intro j
    obtain ⟨⟨v, hv⟩, hmk⟩ := (eC j).exists_rep
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hmk⟩⟩
  have hQ_noadj : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ u ∈ Q j₁, ∀ v ∈ Q j₂, ¬ G.Adj u v := by
    intro j₁ j₂ hne u hu v hv hadj
    rcases (Finset.mem_filter.mp hu).2 with ⟨huS, h1⟩
    rcases (Finset.mem_filter.mp hv).2 with ⟨hvS, h2⟩
    have hreach : H.Reachable ⟨u, huS⟩ ⟨v, hvS⟩ := Adj.reachable hadj
    have hEq : eC j₁ = eC j₂ := h1.symm.trans ((ConnectedComponent.sound hreach).trans h2)
    exact hne (eC.injective hEq)
  let collapse : Fin k → Fin r := fun j ↦ if h : j.val < r then ⟨j.val, h⟩ else 0
  have hcollapse_surj : Function.Surjective collapse := by
    intro i
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hrk⟩, ?_⟩
    simp [collapse, i.isLt]
  let P₀ : Fin r → Finset V := fun i ↦
    (Finset.univ.filter fun j : Fin k ↦ collapse j = i).biUnion Q
  have hP₀ : G.IsSeparatedComplementPartition S P₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      rw [Finset.disjoint_biUnion_right]
      exact fun j _ ↦ hQ_disjS j
    · intro i₁ i₂ hne
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨j₁, hj₁, hvQ₁⟩ := Finset.mem_biUnion.mp hv₁
      obtain ⟨j₂, hj₂, hvQ₂⟩ := Finset.mem_biUnion.mp hv₂
      have hj_eq : j₁ = j₂ := by
        by_contra hjne
        exact Finset.disjoint_left.mp (hQ_pair hjne) hvQ₁ hvQ₂
      have hc₁ : collapse j₁ = i₁ := (Finset.mem_filter.mp hj₁).2
      have hc₂ : collapse j₂ = i₂ := (Finset.mem_filter.mp hj₂).2
      exact hne (hc₁.symm.trans (hj_eq ▸ hc₂))
    · ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      by_cases hvS : v ∈ S
      · exact Or.inl hvS
      · right
        let j : Fin k := eC.symm (H.connectedComponentMk ⟨v, hvS⟩)
        refine ⟨collapse j, Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS, ?_⟩⟩⟩
        simp [j]
    · intro i₁ i₂ hne u hu v hv
      obtain ⟨j₁, hj₁, huQ₁⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨j₂, hj₂, hvQ₂⟩ := Finset.mem_biUnion.mp hv
      have hjne : j₁ ≠ j₂ := by
        intro hEq
        have hc₁ : collapse j₁ = i₁ := (Finset.mem_filter.mp hj₁).2
        have hc₂ : collapse j₂ = i₂ := (Finset.mem_filter.mp hj₂).2
        exact hne (hc₁.symm.trans (hEq ▸ hc₂))
      exact hQ_noadj j₁ j₂ hjne u huQ₁ v hvQ₂
  have hP₀_pos : ∀ i, 1 ≤ (P₀ i).card := by
    intro i
    obtain ⟨j, rfl⟩ := hcollapse_surj i
    have hsub : Q j ⊆ P₀ (collapse j) :=
      Finset.subset_biUnion_of_mem Q (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
    exact (Finset.one_le_card.mpr (hQ_nonempty j)).trans (Finset.card_le_card hsub)
  let σ : Equiv.Perm (Fin r) := Tuple.sort (fun i : Fin r ↦ (P₀ i).card)
  let τ : Equiv.Perm (Fin r) := Fin.revPerm.trans σ
  refine ⟨P₀ ∘ τ, hP₀.comp_equiv τ, ?_, fun i ↦ hP₀_pos (τ i)⟩
  intro i j hij
  exact Tuple.monotone_sort (fun t : Fin r ↦ (P₀ t).card) (Fin.rev_le_rev.mpr hij)

/-- Under a uniform degree lower bound `∀ v ∉ S, d ≤ G.degree v` and
`r ≤ G.componentsCard (S : Set V)` (`r ≥ 1`), `G` admits an antitone `r`-part separated complement
partition `(S, P)` whose parts each have size at least `max(1, d + 1 - S.card)`. -/
theorem exists_antitone_isSeparatedComplementPartition_of_forall_le_degree [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {r d : ℕ} [NeZero r]
    (hr : r ≤ G.componentsCard (S : Set V)) (hd : ∀ v : V, v ∉ S → d ≤ G.degree v) :
    ∃ P : Fin r → Finset V,
      G.IsSeparatedComplementPartition S P ∧
      Antitone (fun i ↦ (P i).card) ∧
      (∀ i, 1 ≤ (P i).card) ∧
      ∀ i, d + 1 - S.card ≤ (P i).card := by
  obtain ⟨P, hP, hanti, hpos⟩ := exists_antitone_isSeparatedComplementPartition hr
  refine ⟨P, hP, hanti, hpos, fun i ↦ ?_⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (hpos i)
  have hvnotS : v ∉ S := Finset.disjoint_right.mp (hP.disjoint_left i) hv
  exact hP.le_card_of_le_degree hv (hd v hvnotS)

/-- Order lower bound from deleted-vertex components and degrees outside `S`: if `G - S` has at
least `r` connected components and every vertex outside `S` has degree at least `d`, then
`S.card + (d + 1 - S.card) * r ≤ Fintype.card V`. -/
theorem add_mul_le_card_of_le_componentsCard [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {r d : ℕ} (hr : r ≤ G.componentsCard (S : Set V))
    (hd : ∀ v : V, v ∉ S → d ≤ G.degree v) :
    S.card + (d + 1 - S.card) * r ≤ Fintype.card V := by
  classical
  by_cases hr0 : r = 0
  · subst hr0
    simpa using Finset.card_le_univ S
  · have : NeZero r := ⟨hr0⟩
    obtain ⟨P, hP, -, -, hcard⟩ :=
      exists_antitone_isSeparatedComplementPartition_of_forall_le_degree hr hd
    calc
      S.card + (d + 1 - S.card) * r
          = S.card + ∑ _ : Fin r, (d + 1 - S.card) := by simp [mul_comm]
      _ ≤ S.card + ∑ i : Fin r, (P i).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ hcard i) S.card
      _ = Fintype.card V := hP.card_add_sum_eq

end Existence

/-! ### Dominating clique-union join and isomorphism rigidity -/

section DominatingJoin

variable {V ι : Type*}

private lemma card_edgeFinset_le_of_le_comap {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : V ≃ W) (hle : G ≤ H.comap e) :
    G.edgeFinset.card ≤ H.edgeFinset.card := by
  let eIso : H.comap e ≃g H :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  calc
    G.edgeFinset.card ≤ (H.comap e).edgeFinset.card :=
      Finset.card_le_card (edgeFinset_mono hle)
    _ = H.edgeFinset.card := eIso.card_edgeFinset_eq

private lemma nonempty_iso_of_le_comap_of_card_edgeFinset_eq {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : V ≃ W) (hle : G ≤ H.comap e) (hcard : G.edgeFinset.card = H.edgeFinset.card) :
    Nonempty (G ≃g H) := by
  let eIso : H.comap e ≃g H :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  have hsub : G.edgeFinset ⊆ (H.comap e).edgeFinset := edgeFinset_mono hle
  have hcard' : (H.comap e).edgeFinset.card ≤ G.edgeFinset.card := by
    rw [eIso.card_edgeFinset_eq, hcard]
  have hEqFin : G.edgeFinset = (H.comap e).edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard'
  have hEq : G = H.comap e := edgeFinset_inj.mp hEqFin
  exact ⟨{ toEquiv := e, map_rel_iff' := by rw [hEq]; exact fun {_ _} ↦ Iff.rfl }⟩

/-- Every vertex outside `S` belongs to some part `P i` in a separated complement partition
`(S, P)`. -/
theorem IsSeparatedComplementPartition.exists_mem_part [Fintype V] [Fintype ι] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {P : ι → Finset V}
    (h : G.IsSeparatedComplementPartition S P) {v : V} (hv : v ∉ S) :
    ∃ i : ι, v ∈ P i := by
  have hvbi : v ∈ Finset.univ.biUnion P := by
    rw [h.biUnion_eq_compl]
    exact Finset.mem_compl.mpr hv
  obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hvbi
  exact ⟨i, hvi⟩

/-- Explicit vertex equivalence `V ≃ Fin S.card ⊕ Σ i : ι, Fin (P i).card` induced by a separated
complement partition `(S, P)` of `G`. -/
noncomputable def IsSeparatedComplementPartition.vertexEquiv [Fintype V] [Fintype ι] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {P : ι → Finset V}
    (h : G.IsSeparatedComplementPartition S P) :
    V ≃ Fin S.card ⊕ Σ i : ι, Fin (P i).card :=
  let eParts : V ≃ {v // v ∈ S} ⊕ Σ i : ι, {v // v ∈ P i} :=
    { toFun := fun v ↦
        if hv : v ∈ S then
          .inl ⟨v, hv⟩
        else
          .inr ⟨Classical.choose (h.exists_mem_part hv),
            ⟨v, Classical.choose_spec (h.exists_mem_part hv)⟩⟩
      invFun := fun y ↦
        match y with
        | .inl ⟨v, _⟩ => v
        | .inr ⟨_, ⟨v, _⟩⟩ => v
      left_inv := fun v ↦ by
        by_cases hv : v ∈ S <;> simp [hv]
      right_inv := fun y ↦ by
        rcases y with ⟨v, hv⟩ | ⟨i, ⟨v, hv⟩⟩
        · simp [hv]
        · have hvS : v ∉ S := Finset.disjoint_right.mp (h.disjoint_left i) hv
          simp only [hvS, ↓reduceDIte, Sum.inr.injEq]
          have hmem : v ∈ P (Classical.choose (h.exists_mem_part hvS)) :=
            Classical.choose_spec (h.exists_mem_part hvS)
          have hi : Classical.choose (h.exists_mem_part hvS) = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (h.pairwise_disjoint hne) hmem hv
          exact Sigma.ext hi (by subst hi; rfl) }
  eParts.trans (Equiv.sumCongr S.equivFin (Equiv.sigmaCongrRight fun i ↦ (P i).equivFin))

@[simp]
theorem IsSeparatedComplementPartition.vertexEquiv_symm_inl [Fintype V] [Fintype ι]
    [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {P : ι → Finset V}
    (h : G.IsSeparatedComplementPartition S P) (u : Fin S.card) :
    h.vertexEquiv.symm (.inl u) = (S.equivFin.symm u).val := rfl

@[simp]
theorem IsSeparatedComplementPartition.vertexEquiv_symm_inr [Fintype V] [Fintype ι]
    [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {P : ι → Finset V}
    (h : G.IsSeparatedComplementPartition S P) (i : ι) (x : Fin (P i).card) :
    h.vertexEquiv.symm (.inr ⟨i, x⟩) = ((P i).equivFin.symm x).val := rfl

/-- Evaluation of `h.vertexEquiv` on a vertex `v ∈ S`. -/
theorem IsSeparatedComplementPartition.vertexEquiv_of_mem_left [Fintype V] [Fintype ι]
    [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {P : ι → Finset V}
    (h : G.IsSeparatedComplementPartition S P) {v : V} (hv : v ∈ S) :
    h.vertexEquiv v = .inl (S.equivFin ⟨v, hv⟩) :=
  h.vertexEquiv.eq_symm_apply.mp (by simp)

/-- Evaluation of `h.vertexEquiv` on a vertex `v ∈ P i`. -/
theorem IsSeparatedComplementPartition.vertexEquiv_of_mem_part [Fintype V] [Fintype ι]
    [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {P : ι → Finset V}
    (h : G.IsSeparatedComplementPartition S P) {i : ι} {v : V} (hv : v ∈ P i) :
    h.vertexEquiv v = .inr ⟨i, (P i).equivFin ⟨v, hv⟩⟩ :=
  h.vertexEquiv.eq_symm_apply.mp (by simp)

/-- Under `h.vertexEquiv.symm`, every left vertex `Sum.inl u` maps into `S`. -/
theorem IsSeparatedComplementPartition.vertexEquiv_symm_inl_mem [Fintype V] [Fintype ι]
    [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {P : ι → Finset V}
    (h : G.IsSeparatedComplementPartition S P) (u : Fin S.card) :
    h.vertexEquiv.symm (.inl u) ∈ S :=
  (S.equivFin.symm u).property

/-- Under `h.vertexEquiv.symm`, every right vertex `Sum.inr ⟨i, x⟩` maps into `P i`. -/
theorem IsSeparatedComplementPartition.vertexEquiv_symm_inr_mem [Fintype V] [Fintype ι]
    [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {P : ι → Finset V}
    (h : G.IsSeparatedComplementPartition S P) (i : ι) (x : Fin (P i).card) :
    h.vertexEquiv.symm (.inr ⟨i, x⟩) ∈ P i :=
  ((P i).equivFin.symm x).property

/-- Any graph `G` with separated complement partition `(S, P)` is a spanning subgraph of the
pulled-back clique-union join `(joinCliqueUnion S.card (fun i ↦ (P i).card)).comap h.vertexEquiv`.
-/
theorem IsSeparatedComplementPartition.le_comap_joinCliqueUnion [Fintype V] [Fintype ι]
    [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {P : ι → Finset V}
    (h : G.IsSeparatedComplementPartition S P) :
    G ≤ (joinCliqueUnion S.card (fun i ↦ (P i).card)).comap h.vertexEquiv := by
  intro u v huv
  change (joinCliqueUnion S.card (fun i ↦ (P i).card)).Adj (h.vertexEquiv u) (h.vertexEquiv v)
  have hne : h.vertexEquiv u ≠ h.vertexEquiv v := h.vertexEquiv.injective.ne huv.ne
  generalize hx : h.vertexEquiv u = x
  generalize hy : h.vertexEquiv v = y
  rw [hx, hy] at hne
  have hu : u = h.vertexEquiv.symm x := by rw [← hx, Equiv.symm_apply_apply]
  have hv : v = h.vertexEquiv.symm y := by rw [← hy, Equiv.symm_apply_apply]
  rcases x with a | ⟨i, a⟩ <;> rcases y with b | ⟨j, b⟩
  · exact joinCliqueUnion_adj_inl.mpr fun hab ↦ hne (congrArg Sum.inl hab)
  · exact joinCliqueUnion_adj_inl_inr (ns := fun t ↦ (P t).card) a ⟨j, b⟩
  · exact joinCliqueUnion_adj_inr_inl (ns := fun t ↦ (P t).card) ⟨i, a⟩ b
  · refine joinCliqueUnion_adj_inr.mpr ⟨fun hab ↦ hne (congrArg Sum.inr hab), ?_⟩
    by_contra hij
    have huP : u ∈ P i := hu ▸ h.vertexEquiv_symm_inr_mem i a
    have hvP : v ∈ P j := hv ▸ h.vertexEquiv_symm_inr_mem j b
    exact h.not_adj_of_ne hij huP hvP huv

/-- Dominating clique-union join edge bound: if `(S, P)` is a separated complement partition of `G`,
then `G.edgeFinset.card ≤ (joinCliqueUnion S.card (fun i ↦ (P i).card)).edgeFinset.card`. -/
theorem IsSeparatedComplementPartition.card_edgeFinset_le_joinCliqueUnion [Fintype V] [Fintype ι]
    [DecidableEq V] [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {P : ι → Finset V} (h : G.IsSeparatedComplementPartition S P) :
    G.edgeFinset.card ≤ (joinCliqueUnion S.card (fun i ↦ (P i).card)).edgeFinset.card :=
  card_edgeFinset_le_of_le_comap h.vertexEquiv h.le_comap_joinCliqueUnion

/-- Rigidity of the dominating clique-union join bound: for a separated complement partition
`(S, P)` of `G`, `G` has the same number of edges as `joinCliqueUnion S.card (fun i ↦ (P i).card)`
if and only if `G` is isomorphic to `joinCliqueUnion S.card (fun i ↦ (P i).card)`. -/
theorem IsSeparatedComplementPartition.card_edgeFinset_eq_joinCliqueUnion_iff [Fintype V]
    [Fintype ι] [DecidableEq V] [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {P : ι → Finset V} (h : G.IsSeparatedComplementPartition S P) :
    G.edgeFinset.card = (joinCliqueUnion S.card (fun i ↦ (P i).card)).edgeFinset.card ↔
      Nonempty (G ≃g joinCliqueUnion S.card (fun i ↦ (P i).card)) :=
  ⟨fun hcard ↦ nonempty_iso_of_le_comap_of_card_edgeFinset_eq h.vertexEquiv
      h.le_comap_joinCliqueUnion hcard,
   fun ⟨iso⟩ ↦ iso.card_edgeFinset_eq⟩

/-- Extremal edge bound from a separated complement partition `(S, P)` into `r ≥ 1` parts of size
at least `p`: `G` has at most as many edges as
`extremalJoinClique S.card (Fintype.card V - S.card - p * (r - 1)) (r - 1) p`. -/
theorem IsSeparatedComplementPartition.card_edgeFinset_le_extremalJoinClique [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {r p : ℕ} [NeZero r]
    {P : Fin r → Finset V} (h : G.IsSeparatedComplementPartition S P)
    (hp : ∀ i : Fin r, p ≤ (P i).card) :
    G.edgeFinset.card ≤
      (extremalJoinClique S.card (Fintype.card V - S.card - p * (r - 1)) (r - 1) p).edgeFinset.card
    :=
  h.card_edgeFinset_le_joinCliqueUnion.trans
    (card_edgeFinset_joinCliqueUnion_le_extremalJoinClique h.sum_card_eq_sub hp)

/-- Extremal edge rigidity from an antitone separated complement partition `(S, P)` into `r ≥ 1`
parts of size at least `p`: `G` achieves the edge count of
`extremalJoinClique S.card (Fintype.card V - S.card - p * (r - 1)) (r - 1) p` if and only if `G`
is isomorphic to it. -/
theorem IsSeparatedComplementPartition.card_edgeFinset_eq_extremalJoinClique_iff [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {r p : ℕ} [NeZero r]
    {P : Fin r → Finset V} (h : G.IsSeparatedComplementPartition S P)
    (hanti : Antitone (fun i ↦ (P i).card)) (hp : ∀ i : Fin r, p ≤ (P i).card) :
    G.edgeFinset.card =
      (extremalJoinClique S.card (Fintype.card V - S.card - p * (r - 1)) (r - 1) p).edgeFinset.card
      ↔ Nonempty (G ≃g
          extremalJoinClique S.card (Fintype.card V - S.card - p * (r - 1)) (r - 1) p) := by
  constructor
  · intro heq
    have hle1 : G.edgeFinset.card ≤
        (joinCliqueUnion S.card (fun i ↦ (P i).card)).edgeFinset.card :=
      h.card_edgeFinset_le_joinCliqueUnion
    have hle2 : (joinCliqueUnion S.card (fun i ↦ (P i).card)).edgeFinset.card ≤
        (extremalJoinClique S.card
          (Fintype.card V - S.card - p * (r - 1)) (r - 1) p).edgeFinset.card :=
      card_edgeFinset_joinCliqueUnion_le_extremalJoinClique h.sum_card_eq_sub hp
    have heq1 : G.edgeFinset.card =
        (joinCliqueUnion S.card (fun i ↦ (P i).card)).edgeFinset.card :=
      le_antisymm hle1 (heq ▸ hle2)
    have heq2 : (joinCliqueUnion S.card (fun i ↦ (P i).card)).edgeFinset.card =
        (extremalJoinClique S.card
          (Fintype.card V - S.card - p * (r - 1)) (r - 1) p).edgeFinset.card :=
      le_antisymm hle2 (heq ▸ hle1)
    obtain ⟨e₁⟩ := h.card_edgeFinset_eq_joinCliqueUnion_iff.mp heq1
    obtain ⟨h0, hrest⟩ :=
      (card_edgeFinset_joinCliqueUnion_eq_extremalJoinClique_iff h.sum_card_eq_sub hanti hp).mp heq2
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
    simp only [Nat.succ_sub_one] at h0 ⊢
    let e₂ := joinCliqueUnionIsoExtremalJoinClique (t := t) (s := S.card)
      (a := Fintype.card V - S.card - p * t) (p := p) (ns := fun i ↦ (P i).card)
      h0 (fun j ↦ hrest j.succ (Fin.succ_ne_zero j))
    exact ⟨e₁.trans e₂⟩
  · rintro ⟨iso⟩
    exact iso.card_edgeFinset_eq

end DominatingJoin

/-! ### Component-count extremal edge bounds and isomorphism characterizations -/

section ComponentExtremalBounds

variable {V : Type*}

/-- Component-count extremal edge bound with degree lower bound outside `S`: if `G - S` has at
least `r ≥ 1` connected components, `p ≥ 1`, and every vertex `v ∉ S` has degree at least
`S.card + p - 1`, then `G` has at most as many edges as
`extremalJoinClique S.card (Fintype.card V - S.card - p * (r - 1)) (r - 1) p`. -/
theorem card_edgeFinset_le_extremalJoinClique_of_le_componentsCard [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {r p : ℕ} [NeZero r]
    (hr : r ≤ G.componentsCard (S : Set V)) (hp1 : 1 ≤ p)
    (hp : ∀ v : V, v ∉ S → S.card + p - 1 ≤ G.degree v) :
    G.edgeFinset.card ≤
      (extremalJoinClique S.card (Fintype.card V - S.card - p * (r - 1)) (r - 1) p).edgeFinset.card
    := by
  classical
  obtain ⟨P, hP, -, -, hcard⟩ :=
    exists_antitone_isSeparatedComplementPartition_of_forall_le_degree hr hp
  have hpP : ∀ i : Fin r, p ≤ (P i).card := fun i ↦ by
    have hi := hcard i
    omega
  exact hP.card_edgeFinset_le_extremalJoinClique hpP

/-- Component-count extremal edge rigidity with degree lower bound outside `S`: under
`r ≤ G.componentsCard (S : Set V)` (`r ≥ 1`), `p ≥ 1`, and `∀ v ∉ S, S.card + p - 1 ≤ G.degree v`,
`G` achieves the extremal edge count if and only if
`G ≃g extremalJoinClique S.card (Fintype.card V - S.card - p * (r - 1)) (r - 1) p`. -/
theorem card_edgeFinset_eq_extremalJoinClique_iff_of_le_componentsCard [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {r p : ℕ} [NeZero r]
    (hr : r ≤ G.componentsCard (S : Set V)) (hp1 : 1 ≤ p)
    (hp : ∀ v : V, v ∉ S → S.card + p - 1 ≤ G.degree v) :
    G.edgeFinset.card =
      (extremalJoinClique S.card (Fintype.card V - S.card - p * (r - 1)) (r - 1) p).edgeFinset.card
      ↔ Nonempty (G ≃g
          extremalJoinClique S.card (Fintype.card V - S.card - p * (r - 1)) (r - 1) p) := by
  classical
  obtain ⟨P, hP, hanti, -, hcard⟩ :=
    exists_antitone_isSeparatedComplementPartition_of_forall_le_degree hr hp
  have hpP : ∀ i : Fin r, p ≤ (P i).card := fun i ↦ by
    have hi := hcard i
    omega
  exact hP.card_edgeFinset_eq_extremalJoinClique_iff hanti hpP

/-- Degree-free (`p = 1`) component-count extremal edge bound: if `G - S` has at least `r ≥ 1`
connected components, then `G` has at most as many edges as
`extremalJoinClique S.card (Fintype.card V - S.card - (r - 1)) (r - 1) 1`. -/
theorem card_edgeFinset_le_extremalJoinClique_one_of_le_componentsCard [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {r : ℕ} [NeZero r]
    (hr : r ≤ G.componentsCard (S : Set V)) :
    G.edgeFinset.card ≤
      (extremalJoinClique S.card (Fintype.card V - S.card - (r - 1)) (r - 1) 1).edgeFinset.card
    := by
  classical
  obtain ⟨P, hP, -, hpos⟩ := exists_antitone_isSeparatedComplementPartition hr
  have h := hP.card_edgeFinset_le_extremalJoinClique hpos
  rwa [one_mul] at h

/-- Degree-free (`p = 1`) component-count extremal edge rigidity: if `G - S` has at least `r ≥ 1`
connected components, then `G` achieves the edge count of
`extremalJoinClique S.card (Fintype.card V - S.card - (r - 1)) (r - 1) 1` if and only if `G` is
isomorphic to it. -/
theorem card_edgeFinset_eq_extremalJoinClique_one_iff_of_le_componentsCard [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {r : ℕ} [NeZero r]
    (hr : r ≤ G.componentsCard (S : Set V)) :
    G.edgeFinset.card =
      (extremalJoinClique S.card (Fintype.card V - S.card - (r - 1)) (r - 1) 1).edgeFinset.card
      ↔ Nonempty (G ≃g
          extremalJoinClique S.card (Fintype.card V - S.card - (r - 1)) (r - 1) 1) := by
  classical
  obtain ⟨P, hP, hanti, hpos⟩ := exists_antitone_isSeparatedComplementPartition hr
  have h := hP.card_edgeFinset_eq_extremalJoinClique_iff hanti hpos
  rwa [one_mul] at h

end ComponentExtremalBounds

/-! ### Degree-sum complement edge identity and bound -/

section DegreeSumEdgeBound

variable {V : Type*}

private lemma sum_degree_eq_twice_induce_add_cross [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ v ∈ A, G.degree v =
      2 * (G.induce (A : Set V)).edgeFinset.card +
        ∑ v ∈ A, ∑ w ∈ Aᶜ, if G.Adj v w then 1 else 0 := by
  have hsplit : ∀ v ∈ A,
      G.degree v =
        (∑ w ∈ A, if G.Adj v w then 1 else 0) +
        (∑ w ∈ Aᶜ, if G.Adj v w then 1 else 0) := by
    intro v _
    have hdeg : G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1
      ext w
      simp [mem_neighborFinset]
    rw [hdeg, Finset.sum_add_sum_compl A (fun w ↦ if G.Adj v w then 1 else 0)]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  rw [← sum_degrees_eq_twice_card_edges (G := G.induce (A : Set V)),
    ← Finset.sum_coe_sort A (fun v ↦ ∑ w ∈ A, if G.Adj v w then 1 else 0)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← card_neighborFinset_eq_degree,
    ← Finset.sum_coe_sort A (fun w ↦ if G.Adj v.val w then 1 else 0), ← Finset.card_filter]
  congr 1
  ext w
  simp [mem_neighborFinset]

/-- Exact edge-count identity splitting a finite graph `G` across a vertex subset `S` and its
complement:
`G.edgeFinset.card + (G.induce (S : Set V)).edgeFinset.card = (∑ v ∈ S, G.degree v) +`
`(G.induce (S : Set V)ᶜ).edgeFinset.card`. -/
theorem card_edgeFinset_add_induce_eq_sum_degree_add_induce_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.edgeFinset.card + (G.induce (S : Set V)).edgeFinset.card =
      (∑ v ∈ S, G.degree v) + (G.induce (S : Set V)ᶜ).edgeFinset.card := by
  have hS := sum_degree_eq_twice_induce_add_cross G S
  have hSc := sum_degree_eq_twice_induce_add_cross G Sᶜ
  let isoCompl : G.induce ((Sᶜ : Finset V) : Set V) ≃g G.induce (S : Set V)ᶜ :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_compl.mp hv⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_compl.mpr hv⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hSc_card : (G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.card =
      (G.induce (S : Set V)ᶜ).edgeFinset.card := isoCompl.card_edgeFinset_eq
  rw [hSc_card, compl_compl] at hSc
  have hcross :
      (∑ v ∈ S, ∑ w ∈ Sᶜ, if G.Adj v w then 1 else 0) =
        ∑ w ∈ Sᶜ, ∑ v ∈ S, if G.Adj w v then 1 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      simp [adj_comm]
  have hhand : 2 * G.edgeFinset.card = (∑ v ∈ S, G.degree v) + ∑ v ∈ Sᶜ, G.degree v := by
    rw [← sum_degrees_eq_twice_card_edges, ← Finset.sum_add_sum_compl S (fun v ↦ G.degree v)]
  omega

/-- Degree-sum edge bound for a separator `S` leaving at least `r ≥ 1` connected components:
`G.edgeFinset.card ≤ (∑ v ∈ S, G.degree v) + (Fintype.card V - S.card - r + 1).choose 2`. -/
theorem card_edgeFinset_le_sum_degree_add_choose_of_le_componentsCard [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {r : ℕ} [NeZero r]
    (hr : r ≤ G.componentsCard (S : Set V)) :
    G.edgeFinset.card ≤ (∑ v ∈ S, G.degree v) + (Fintype.card V - S.card - r + 1).choose 2 := by
  classical
  have hid := card_edgeFinset_add_induce_eq_sum_degree_add_induce_compl G S
  let H : SimpleGraph ((S : Set V)ᶜ : Set V) := G.induce (S : Set V)ᶜ
  have hH_comp : H.componentsCard ((∅ : Finset ((S : Set V)ᶜ : Set V)) : Set _) =
      G.componentsCard (S : Set V) := by
    rw [Finset.coe_empty, componentsCard_def, Set.compl_empty,
      Nat.card_congr H.induceUnivIso.connectedComponentEquiv, componentsCard_def]
  have hH_le := card_edgeFinset_le_extremalJoinClique_one_of_le_componentsCard
    (G := H) (S := (∅ : Finset ((S : Set V)ᶜ : Set V))) (r := r) (hH_comp.symm ▸ hr)
  rw [Finset.card_empty, card_edgeFinset_extremalJoinClique_one] at hH_le
  have hcardW : Fintype.card ((S : Set V)ᶜ : Set V) = Fintype.card V - S.card := by
    let eCompl : ((S : Set V)ᶜ : Set V) ≃ {v : V // v ∈ Sᶜ} :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_compl.mpr hv⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_compl.mp hv⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eCompl, Fintype.card_coe, Finset.card_compl]
  have hr_le : S.card + r ≤ Fintype.card V :=
    (Nat.add_le_add_left hr S.card).trans (G.card_add_componentsCard_le S)
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hsub : 0 + (Fintype.card ((S : Set V)ᶜ : Set V) - 0 - (r - 1)) =
      Fintype.card V - S.card - r + 1 := by
    omega
  rw [hsub, zero_mul, add_zero] at hH_le
  change (G.induce (S : Set V)ᶜ).edgeFinset.card ≤ _ at hH_le
  omega

/-- Degree-sum edge bound in terms of `G.componentsCard (S : Set V)`: if
`1 ≤ G.componentsCard (S : Set V)`, then `G.edgeFinset.card` is at most
`(∑ v ∈ S, G.degree v) + (Fintype.card V - S.card - G.componentsCard (S : Set V) + 1).choose 2`.
-/
theorem card_edgeFinset_le_sum_degree_add_choose_of_componentsCard [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hcomp : 1 ≤ G.componentsCard (S : Set V)) :
    G.edgeFinset.card ≤
      (∑ v ∈ S, G.degree v) +
        (Fintype.card V - S.card - G.componentsCard (S : Set V) + 1).choose 2 := by
  have : NeZero (G.componentsCard (S : Set V)) := ⟨by omega⟩
  exact card_edgeFinset_le_sum_degree_add_choose_of_le_componentsCard le_rfl

end DegreeSumEdgeBound

/-! ### Nontriviality and sharpness witnesses -/

section Witnesses

/-- Positive witness on `[Nontrivial (Fin 3)]`: the single-edge graph on `Fin 3` with edge
`{0, 1}` admits the separated complement partition `({0}, ({1}, {2}))`. -/
theorem isSeparatedComplementPartition_edge_fin_three :
    (SimpleGraph.fromEdgeSet {s((0 : Fin 3), (1 : Fin 3))}).IsSeparatedComplementPartition
      ({0} : Finset (Fin 3))
      (Fin.cases ({1} : Finset (Fin 3)) fun _ : Fin 1 ↦ ({2} : Finset (Fin 3))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i j hij
    revert hij
    fin_cases i <;> fin_cases j <;> decide
  · decide
  · intro i j hij u hu v hv hadj
    rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
    revert hij hu hv hadj
    fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;> decide

/-- Negative witness on `[Nontrivial (Fin 3)]`: the complete graph `K₃` does not admit
`({0}, ({1}, {2}))` as a separated complement partition. -/
theorem not_isSeparatedComplementPartition_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsSeparatedComplementPartition
      ({0} : Finset (Fin 3))
      (Fin.cases ({1} : Finset (Fin 3)) fun _ : Fin 1 ↦ ({2} : Finset (Fin 3))) := by
  intro h
  exact h.not_adj_of_ne (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    (u := (1 : Fin 3)) (by decide) (v := (2 : Fin 3)) (by decide) (by decide)

/-- Sharpness witness on `[Nontrivial (Fin 3)]`: the star `K_{1,2}` centered at `0` has at least
`2` components after deleting `{0}`, achieves the sharp extremal edge count `2`, and is isomorphic
to `SimpleGraph.extremalJoinClique 1 1 1 1`. -/
theorem extremalJoinClique_componentsCard_witness :
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun u v ↦ u = 0 ∨ v = 0
    2 ≤ G.componentsCard (({0} : Finset (Fin 3)) : Set (Fin 3)) ∧
    G.edgeFinset.card = (extremalJoinClique 1 1 1 1).edgeFinset.card ∧
    Nonempty (G ≃g extremalJoinClique 1 1 1 1) := by
  intro G
  let S0 : Finset (Fin 3) := {0}
  have hcomp : 2 ≤ G.componentsCard (S0 : Set (Fin 3)) := by
    classical
    let H := G.induce (S0 : Set (Fin 3))ᶜ
    let c1 : H.ConnectedComponent := H.connectedComponentMk ⟨1, by decide⟩
    let c2 : H.ConnectedComponent := H.connectedComponentMk ⟨2, by decide⟩
    have hno : ∀ u v : ((S0 : Set (Fin 3))ᶜ : Set (Fin 3)), ¬ H.Adj u v := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨-, (h1 | h2) | (h1 | h2)⟩
      · exact hu (by simpa [S0] using h1)
      · exact hv (by simpa [S0] using h2)
      · exact hv (by simpa [S0] using h1)
      · exact hu (by simpa [S0] using h2)
    have hne : c1 ≠ c2 := by
      intro hEq
      obtain ⟨p⟩ := ConnectedComponent.exact hEq
      have h12 : (⟨1, by decide⟩ : ((S0 : Set (Fin 3))ᶜ : Set (Fin 3))) = ⟨2, by decide⟩ :=
        p.rec rfl fun hadj _ _ ↦ (hno _ _ hadj).elim
      exact (by decide : (1 : Fin 3) ≠ 2) (congrArg Subtype.val h12)
    have : Finite H.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
    let : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
    rw [componentsCard_eq_fintypeCard]
    have hcard2 : ({c1, c2} : Finset H.ConnectedComponent).card = 2 := Finset.card_pair hne
    calc
      2 = ({c1, c2} : Finset H.ConnectedComponent).card := hcard2.symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card H.ConnectedComponent := Finset.card_univ
  have hedge : G.edgeFinset.card = (extremalJoinClique 1 1 1 1).edgeFinset.card := by
    have hGset : G.edgeFinset = {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_singleton,
          Sym2.eq_iff]
        fin_cases u <;> fin_cases v <;> decide
    rw [hGset, Finset.card_pair (by decide), card_edgeFinset_extremalJoinClique_one]
    decide
  have hiso : Nonempty (G ≃g extremalJoinClique 1 1 1 1) :=
    (card_edgeFinset_eq_extremalJoinClique_one_iff_of_le_componentsCard
      (G := G) (S := S0) (r := 2) hcomp).mp hedge
  exact ⟨hcomp, hedge, hiso⟩

end Witnesses

end SimpleGraph
