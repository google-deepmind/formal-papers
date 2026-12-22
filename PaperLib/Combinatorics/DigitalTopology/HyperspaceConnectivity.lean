module

public import PaperLib.Combinatorics.DigitalTopology.Hyperspace

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Connectedness in Digital Hyperspaces

Reusable Layer-3 connectedness theory for connected digital hyperspaces `K(X, \kappa')`
(`SimpleGraph.connectedHyperspace`) over arbitrary simple graphs `SimpleGraph V`:
1. Amalgamation connectedness and vertex-level reachability
   (`preconnected_biUnion_of_preconnected_connectedHyperspace`,
   `connected_biUnion_of_connected_connectedHyperspace`,
   `reachable_of_reachable_connectedHyperspace`) and separation of distinct components
   (`not_reachable_connectedHyperspace_of_ne_component`).
2. Walks from singletons inside induced connected subsets and to the full vertex set
   (`univ_mem_connectedSubset`, `exists_walk_to_univ_connectedHyperspace`,
   `exists_walk_singleton_within_connectedHyperspace`, `exists_walk_singleton_connectedHyperspace`),
   connectedness for finite and arbitrary graphs (`connected_connectedHyperspace_of_finite`,
   `preconnected_connectedHyperspace_of_preconnected`, `preconnected_connectedHyperspace_iff`,
   `connected_connectedHyperspace_iff`), and connected-component decomposition
   (`connected_connectedHyperspace_induce_supp`, `connectedComponent_supp_connectedHyperspace`).
3. Disconnecting sets (`not_preconnected_connectedHyperspace_sdiff_of_not_preconnected_sdiff`)
   and concrete positive and negative witnesses (`connectedHyperspace_pathGraph_three_witness`,
   `not_connected_connectedHyperspace_bot_two_witness`).

## Main declarations

- `preconnected_biUnion_of_preconnected_connectedHyperspace`,
  `connected_biUnion_of_connected_connectedHyperspace`,
  `reachable_of_reachable_connectedHyperspace`,
  `not_reachable_connectedHyperspace_of_ne_component`.
- `univ_mem_connectedSubset`, `exists_walk_to_univ_connectedHyperspace`,
  `exists_walk_singleton_within_connectedHyperspace`, `exists_walk_singleton_connectedHyperspace`.
- `connected_connectedHyperspace_of_finite`, `preconnected_connectedHyperspace_of_preconnected`,
  `connected_connectedHyperspace_induce_supp`, `connectedComponent_supp_connectedHyperspace`,
  `preconnected_connectedHyperspace_iff`, `connected_connectedHyperspace_iff`.
- `not_preconnected_connectedHyperspace_sdiff_of_not_preconnected_sdiff`.
- `connectedHyperspace_pathGraph_three_witness`,
  `not_connected_connectedHyperspace_bot_two_witness`.

## References

* Laurence Boxer, *Hyperspaces and Function Graphs in Digital Topology*, arXiv:2108.13310 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Amalgamation Connectedness and Component Separation -/

section Amalgamation

variable {V : Type*}

private lemma reachable_induce_biUnion_of_walk {G : SimpleGraph V} {W : Set G.connectedSubset}
    {A₀ A₁ : W} (w : (G.connectedHyperspace.induce W).Walk A₀ A₁) {x₀ x₁ : V}
    (hx₀ : x₀ ∈ A₀.val.val) (hx₁ : x₁ ∈ A₁.val.val) :
    (G.induce (⋃ A ∈ W, A.val.toSet)).Reachable
      ⟨x₀, Set.mem_biUnion A₀.property (NonemptyFinset.mem_toSet.mpr hx₀)⟩
      ⟨x₁, Set.mem_biUnion A₁.property (NonemptyFinset.mem_toSet.mpr hx₁)⟩ := by
  induction w generalizing x₀ with
  | nil =>
    rename_i A
    let ι : G.induce A.val.val.toSet →g G.induce (⋃ C ∈ W, C.val.toSet) :=
      ⟨fun z ↦ ⟨z.val, Set.mem_biUnion A.property z.property⟩, fun h ↦ h⟩
    have hconn : (G.induce A.val.val.toSet).Connected := mem_connectedSubset_iff.mp A.val.property
    exact (hconn ⟨x₀, NonemptyFinset.mem_toSet.mpr hx₀⟩
      ⟨x₁, NonemptyFinset.mem_toSet.mpr hx₁⟩).map ι
  | @cons A B _ hadj _ ih =>
    have hadj' : G.hyperspaceAdj A.val.val B.val.val :=
      hyperspaceGraph_adj.mp (connectedHyperspace_adj.mp hadj)
    obtain ⟨b₀, hb₀, hab⟩ := (hyperspaceAdj_iff.mp hadj').2.1 x₀ hx₀
    have hstep : (G.induce (⋃ C ∈ W, C.val.toSet)).Reachable
        ⟨x₀, Set.mem_biUnion A.property (NonemptyFinset.mem_toSet.mpr hx₀)⟩
        ⟨b₀, Set.mem_biUnion B.property (NonemptyFinset.mem_toSet.mpr hb₀)⟩ := by
      rcases adjOrEq_iff.mp hab with h | hEq
      · exact (show (G.induce (⋃ C ∈ W, C.val.toSet)).Adj
          ⟨x₀, Set.mem_biUnion A.property (NonemptyFinset.mem_toSet.mpr hx₀)⟩
          ⟨b₀, Set.mem_biUnion B.property (NonemptyFinset.mem_toSet.mpr hb₀)⟩ from h).reachable
      · exact (Subtype.ext hEq :
          (⟨x₀, Set.mem_biUnion A.property (NonemptyFinset.mem_toSet.mpr hx₀)⟩ :
            ⋃ C ∈ W, C.val.toSet) =
          ⟨b₀, Set.mem_biUnion B.property (NonemptyFinset.mem_toSet.mpr hb₀)⟩) ▸ Reachable.rfl
    exact hstep.trans (ih hb₀ hx₁)

/-- If a family `W : Set G.connectedSubset` induces a preconnected subgraph of
`G.connectedHyperspace`, then `⋃ A ∈ W, A.1.toSet` induces a preconnected subgraph of `G`. -/
theorem preconnected_biUnion_of_preconnected_connectedHyperspace {G : SimpleGraph V}
    {W : Set G.connectedSubset} (hW : (G.connectedHyperspace.induce W).Preconnected) :
    (G.induce (⋃ A ∈ W, A.val.toSet)).Preconnected := by
  rintro ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩
  simp only [Set.mem_iUnion, NonemptyFinset.mem_toSet, exists_prop] at hx₀ hx₁
  obtain ⟨A₀, hA₀, hx₀A⟩ := hx₀
  obtain ⟨A₁, hA₁, hx₁A⟩ := hx₁
  obtain ⟨w⟩ := hW ⟨A₀, hA₀⟩ ⟨A₁, hA₁⟩
  exact reachable_induce_biUnion_of_walk w hx₀A hx₁A

/-- If a family `W : Set G.connectedSubset` induces a connected subgraph of
`G.connectedHyperspace`, then `⋃ A ∈ W, A.1.toSet` induces a connected subgraph of `G`. -/
theorem connected_biUnion_of_connected_connectedHyperspace {G : SimpleGraph V}
    {W : Set G.connectedSubset} (hW : (G.connectedHyperspace.induce W).Connected) :
    (G.induce (⋃ A ∈ W, A.val.toSet)).Connected := by
  obtain ⟨⟨A₀, hA₀⟩⟩ := hW.nonempty
  obtain ⟨x₀, hx₀⟩ := A₀.val.exists_mem
  exact
    { preconnected := preconnected_biUnion_of_preconnected_connectedHyperspace hW.preconnected
      nonempty := ⟨⟨x₀, Set.mem_biUnion hA₀ (NonemptyFinset.mem_toSet.mpr hx₀)⟩⟩ }

/-- If `A₀` and `A₁` are reachable in `G.connectedHyperspace`, then every vertex of `A₀` is
reachable in `G` from every vertex of `A₁`. -/
theorem reachable_of_reachable_connectedHyperspace {G : SimpleGraph V}
    {A₀ A₁ : G.connectedSubset} (h : G.connectedHyperspace.Reachable A₀ A₁)
    {x₀ x₁ : V} (hx₀ : x₀ ∈ A₀.val) (hx₁ : x₁ ∈ A₁.val) : G.Reachable x₀ x₁ := by
  obtain ⟨w⟩ := h
  let φ : G.connectedHyperspace →g G.connectedHyperspace.induce Set.univ :=
    ⟨fun A ↦ ⟨A, trivial⟩, fun hadj ↦ hadj⟩
  exact (reachable_induce_biUnion_of_walk (w.map φ) hx₀ hx₁).map ⟨Subtype.val, fun hadj ↦ hadj⟩

/-- Connected subsets supported in distinct connected components of `G` are not reachable from
one another in `G.connectedHyperspace`. -/
theorem not_reachable_connectedHyperspace_of_ne_component {G : SimpleGraph V}
    {C₀ C₁ : G.ConnectedComponent} (hC : C₀ ≠ C₁) {A₀ A₁ : G.connectedSubset}
    (h₀ : A₀.val.toSet ⊆ C₀.supp) (h₁ : A₁.val.toSet ⊆ C₁.supp) :
    ¬ G.connectedHyperspace.Reachable A₀ A₁ := by
  intro hreach
  obtain ⟨x₀, hx₀⟩ := A₀.val.exists_mem
  obtain ⟨x₁, hx₁⟩ := A₁.val.exists_mem
  have hxreach : G.Reachable x₀ x₁ := reachable_of_reachable_connectedHyperspace hreach hx₀ hx₁
  have hc₀ : G.connectedComponentMk x₀ = C₀ :=
    (ConnectedComponent.mem_supp_iff C₀ x₀).mp (h₀ (NonemptyFinset.mem_toSet.mpr hx₀))
  have hc₁ : G.connectedComponentMk x₁ = C₁ :=
    (ConnectedComponent.mem_supp_iff C₁ x₁).mp (h₁ (NonemptyFinset.mem_toSet.mpr hx₁))
  exact hC (hc₀.symm.trans ((ConnectedComponent.sound hxreach).trans hc₁))

end Amalgamation

/-! ### 2. Walks from Singletons, Finite and General Connectedness, and Components -/

section Connectivity

variable {V : Type*}

private lemma insert_mem_connectedSubset_of_adj {G : SimpleGraph V} {Q : G.connectedSubset}
    {q z : V} (hq : q ∈ Q.val) (hqz : G.Adj q z) :
    Insert.insert z Q.val ∈ G.connectedSubset := by
  have hst : (Insert.insert z Q.val).toSet = Q.val.toSet ∪ {z} := by
    ext x
    simp only [NonemptyFinset.mem_toSet, NonemptyFinset.mem_insert, Set.mem_union,
      Set.mem_singleton_iff, or_comm]
  rw [mem_connectedSubset_iff, hst]
  exact connected_induce_union (mem_connectedSubset_iff.mp Q.property).preconnected
    Preconnected.of_subsingleton (NonemptyFinset.mem_toSet.mpr hq) rfl hqz

private lemma adj_insert_connectedSubset_of_adj {G : SimpleGraph V} {Q : G.connectedSubset}
    {q z : V} (hq : q ∈ Q.val) (hz : z ∉ Q.val) (hqz : G.Adj q z) :
    G.connectedHyperspace.Adj Q
      ⟨Insert.insert z Q.val, insert_mem_connectedSubset_of_adj hq hqz⟩ := by
  rw [connectedHyperspace_adj, hyperspaceGraph_adj, hyperspaceAdj_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    have hmem : z ∈ Q.val := by rw [hEq]; exact NonemptyFinset.mem_insert.mpr (Or.inl rfl)
    exact hz hmem
  · intro a ha
    exact ⟨a, NonemptyFinset.mem_insert.mpr (Or.inr ha), adjOrEq_refl G a⟩
  · intro b hb
    rcases NonemptyFinset.mem_insert.mp hb with rfl | hbQ
    · exact ⟨q, hq, adjOrEq_iff.mpr (Or.inl hqz.symm)⟩
    · exact ⟨b, hbQ, adjOrEq_refl G b⟩

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ q ∈ S, ∃ z ∉ S, G.Adj q z := by
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons a b _ hadj _ ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hadj⟩

/-- In a finite connected graph `G`, the full vertex set `Finset.univ` belongs to
`G.connectedSubset`. -/
theorem univ_mem_connectedSubset [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    (⟨Finset.univ, have := hG.nonempty; Finset.univ_nonempty⟩ : NonemptyFinset V) ∈
      G.connectedSubset := by
  have hset :
      (⟨Finset.univ, have := hG.nonempty; Finset.univ_nonempty⟩ : NonemptyFinset V).toSet =
        Set.univ := by
    ext x
    simp only [NonemptyFinset.mem_toSet, NonemptyFinset.mem_mk, Finset.mem_univ, Set.mem_univ]
  rw [mem_connectedSubset_iff, hset]
  exact (induceUnivIso G).connected_iff.mpr hG

/-- In a finite connected graph `G`, every connected subset `A` admits a walk in
`G.connectedHyperspace` to the full vertex set `Finset.univ` of length
`Fintype.card V - A.1.card`. -/
theorem exists_walk_to_univ_connectedHyperspace [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (A : G.connectedSubset) :
    ∃ w : G.connectedHyperspace.Walk A
        ⟨⟨Finset.univ, have := hG.nonempty; Finset.univ_nonempty⟩, univ_mem_connectedSubset hG⟩,
      w.length = Fintype.card V - A.val.card := by
  have : Nonempty V := hG.nonempty
  let U : G.connectedSubset :=
    ⟨⟨Finset.univ, Finset.univ_nonempty⟩, univ_mem_connectedSubset hG⟩
  suffices h : ∀ (k : ℕ) (Q : G.connectedSubset), Fintype.card V - Q.val.card = k →
      ∃ w : G.connectedHyperspace.Walk Q U, w.length = k from
    h (Fintype.card V - A.val.card) A rfl
  intro k
  induction k with
  | zero =>
    intro Q hk
    have hle : Q.val.val.card ≤ Fintype.card V := Finset.card_le_univ Q.val.val
    have hcard : Q.val.val.card = Fintype.card V := by
      rw [NonemptyFinset.card_def] at hk; omega
    have hQU : Q = U :=
      Subtype.ext (NonemptyFinset.val_injective (Finset.eq_univ_of_card Q.val.val hcard))
    subst hQU
    exact ⟨Walk.nil, rfl⟩
  | succ n ih =>
    intro Q hk
    have hlt : Q.val.val.card < Fintype.card V := by
      rw [NonemptyFinset.card_def] at hk; omega
    have hne : Q.val.val ≠ Finset.univ := fun hEq ↦ by
      rw [hEq, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
    have hex : ∃ v : V, v ∉ Q.val.val := by
      by_contra h
      push Not at h
      exact hne (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨v, hv⟩ := hex
    obtain ⟨q₀, hq₀⟩ := Q.val.exists_mem
    obtain ⟨p⟩ := hG.preconnected q₀ v
    obtain ⟨q, hq, z, hz, hqz⟩ :=
      exists_adj_mem_notMem_of_walk p (S := Q.val.toSet)
        (NonemptyFinset.mem_toSet.mpr hq₀) (fun h ↦ hv (NonemptyFinset.mem_toSet.mp h))
    have hq' : q ∈ Q.val := NonemptyFinset.mem_toSet.mp hq
    have hz' : z ∉ Q.val := fun h ↦ hz (NonemptyFinset.mem_toSet.mpr h)
    let Q' : G.connectedSubset :=
      ⟨Insert.insert z Q.val, insert_mem_connectedSubset_of_adj hq' hqz⟩
    have hcard' : Q'.val.card = Q.val.card + 1 := NonemptyFinset.card_insert_of_notMem hz'
    have hle' : Q'.val.card ≤ Fintype.card V := Finset.card_le_univ Q'.val.val
    obtain ⟨w', hw'⟩ := ih Q' (by rw [hcard']; omega)
    exact ⟨Walk.cons (adj_insert_connectedSubset_of_adj hq' hz' hqz) w',
      by simp only [Walk.length_cons, hw']⟩

/-- For any `A : G.connectedSubset` and `y ∈ A.1`, there exists a walk in
`(G.induce A.1.toSet).connectedHyperspace` from the singleton `{⟨y, hy⟩}` to the full subset
`A` of length `A.1.card - 1`. -/
theorem exists_walk_singleton_within_connectedHyperspace {G : SimpleGraph V}
    (A : G.connectedSubset) {y : V} (hy : y ∈ A.val) :
    ∃ w : (G.induce A.val.toSet).connectedHyperspace.Walk
        ⟨{⟨y, hy⟩}, singleton_mem_connectedSubset (G.induce A.val.toSet) ⟨y, hy⟩⟩
        ((G.connectedHyperspaceInduceIso A.val.toSet).symm ⟨A, Set.Subset.rfl⟩),
      w.length = A.val.card - 1 := by
  have hfin : Finite A.val.toSet := A.val.toSet_finite.to_subtype
  cases nonempty_fintype A.val.toSet
  have hAconn : (G.induce A.val.toSet).Connected := mem_connectedSubset_iff.mp A.property
  let y₀ : (G.induce A.val.toSet).connectedSubset :=
    ⟨{⟨y, hy⟩}, singleton_mem_connectedSubset (G.induce A.val.toSet) ⟨y, hy⟩⟩
  obtain ⟨w, hw⟩ := exists_walk_to_univ_connectedHyperspace hAconn y₀
  have hU :
      (⟨⟨Finset.univ, have := hAconn.nonempty; Finset.univ_nonempty⟩,
          univ_mem_connectedSubset hAconn⟩ : (G.induce A.val.toSet).connectedSubset) =
        (G.connectedHyperspaceInduceIso A.val.toSet).symm ⟨A, Set.Subset.rfl⟩ := by
    apply Subtype.ext
    rw [connectedHyperspaceInduceIso_symm_apply_val]
    ext x
    simp only [NonemptyFinset.mem_mk, Finset.mem_univ, NonemptyFinset.mem_subtype, true_iff]
    exact NonemptyFinset.mem_toSet.mp x.property
  have heqv : A.val.toSet ≃ A.val.val :=
    ⟨fun x ↦ ⟨x.val, NonemptyFinset.mem_toSet.mp x.property⟩,
      fun x ↦ ⟨x.val, NonemptyFinset.mem_toSet.mpr x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard : Fintype.card A.val.toSet = A.val.card :=
    (Fintype.card_congr heqv).trans (by rw [Fintype.card_coe, NonemptyFinset.card_def])
  have hy₀_card : y₀.val.card = 1 := NonemptyFinset.card_singleton ⟨y, hy⟩
  refine ⟨w.copy rfl hU, ?_⟩
  rw [Walk.length_copy, hw, hcard, hy₀_card]

/-- For any `A : G.connectedSubset` and `y ∈ A.1`, there exists a walk in `G.connectedHyperspace`
from `⟨{y}, singleton_mem_connectedSubset G y⟩` to `A` of length `A.1.card - 1`. -/
theorem exists_walk_singleton_connectedHyperspace {G : SimpleGraph V}
    (A : G.connectedSubset) {y : V} (hy : y ∈ A.val) :
    ∃ w : G.connectedHyperspace.Walk ⟨{y}, singleton_mem_connectedSubset G y⟩ A,
      w.length = A.val.card - 1 := by
  obtain ⟨w, hw⟩ := exists_walk_singleton_within_connectedHyperspace A hy
  let φ : (G.induce A.val.toSet).connectedHyperspace →g G.connectedHyperspace :=
    (Embedding.induce (G := G.connectedHyperspace) _).toHom.comp
      (G.connectedHyperspaceInduceIso A.val.toSet).toHom
  have hstart : φ ⟨{⟨y, hy⟩}, singleton_mem_connectedSubset (G.induce A.val.toSet) ⟨y, hy⟩⟩ =
      ⟨{y}, singleton_mem_connectedSubset G y⟩ := by
    apply Subtype.ext
    change ((G.connectedHyperspaceInduceIso A.val.toSet)
      ⟨{⟨y, hy⟩}, singleton_mem_connectedSubset (G.induce A.val.toSet) ⟨y, hy⟩⟩).val.val = {y}
    rw [connectedHyperspaceInduceIso_apply_val]
    ext x
    simp only [NonemptyFinset.mem_image, NonemptyFinset.mem_singleton, exists_eq_left, eq_comm]
  have hend : φ ((G.connectedHyperspaceInduceIso A.val.toSet).symm ⟨A, Set.Subset.rfl⟩) = A := by
    change ((G.connectedHyperspaceInduceIso A.val.toSet)
      ((G.connectedHyperspaceInduceIso A.val.toSet).symm ⟨A, Set.Subset.rfl⟩)).val = A
    rw [(G.connectedHyperspaceInduceIso A.val.toSet).apply_symm_apply]
  refine ⟨(w.map φ).copy hstart hend, ?_⟩
  rw [Walk.length_copy, Walk.length_map, hw]

/-- If `G` is a finite connected simple graph, then `G.connectedHyperspace` is connected. -/
theorem connected_connectedHyperspace_of_finite [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : G.connectedHyperspace.Connected := by
  cases nonempty_fintype V
  have hpre : G.connectedHyperspace.Preconnected := by
    intro A B
    obtain ⟨wA, _⟩ := exists_walk_to_univ_connectedHyperspace hG A
    obtain ⟨wB, _⟩ := exists_walk_to_univ_connectedHyperspace hG B
    exact ⟨wA.append wB.reverse⟩
  obtain ⟨v⟩ := hG.nonempty
  exact { preconnected := hpre, nonempty := ⟨⟨{v}, singleton_mem_connectedSubset G v⟩⟩ }

/-- If `G` is preconnected (on an arbitrary, possibly infinite, vertex type `V`), then
`G.connectedHyperspace` is preconnected. -/
theorem preconnected_connectedHyperspace_of_preconnected {G : SimpleGraph V}
    (hG : G.Preconnected) : G.connectedHyperspace.Preconnected := by
  classical
  intro A B
  obtain ⟨T, hAB, hT⟩ := extend_finset_to_connected hG
    (A.val.nonempty.mono Finset.subset_union_left : (A.val.val ∪ B.val.val).Nonempty)
  have hfin : Finite (T : Set V) := T.finite_toSet.to_subtype
  have hKT : (G.induce (T : Set V)).connectedHyperspace.Connected :=
    connected_connectedHyperspace_of_finite hT
  have hKsub : (G.connectedHyperspace.induce
      { C : G.connectedSubset | C.val.toSet ⊆ (T : Set V) }).Connected :=
    (G.connectedHyperspaceInduceIso (T : Set V)).connected_iff.mp hKT
  have hA : A.val.toSet ⊆ (T : Set V) := fun x hx ↦
    hAB (Finset.mem_union_left _ (NonemptyFinset.mem_toSet.mp hx))
  have hB : B.val.toSet ⊆ (T : Set V) := fun x hx ↦
    hAB (Finset.mem_union_right _ (NonemptyFinset.mem_toSet.mp hx))
  exact (hKsub ⟨A, hA⟩ ⟨B, hB⟩).map (Embedding.induce (G := G.connectedHyperspace) _).toHom

/-- For any connected component `C` of `G`, the induced subgraph of `G.connectedHyperspace` on
connected subsets contained in `C.supp` is connected. -/
theorem connected_connectedHyperspace_induce_supp {G : SimpleGraph V}
    (C : G.ConnectedComponent) :
    (G.connectedHyperspace.induce
      { B : G.connectedSubset | B.val.toSet ⊆ C.supp }).Connected := by
  have hpre : (G.induce C.supp).connectedHyperspace.Preconnected :=
    preconnected_connectedHyperspace_of_preconnected C.connected_toSimpleGraph.preconnected
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hne : Nonempty (G.induce C.supp).connectedSubset :=
    ⟨⟨{⟨x, hx⟩}, singleton_mem_connectedSubset (G.induce C.supp) ⟨x, hx⟩⟩⟩
  exact (G.connectedHyperspaceInduceIso C.supp).connected_iff.mp ⟨hpre⟩

/-- For any connected component `C` of `G` and any `A : G.connectedSubset` supported in `C.supp`,
the connected component of `A` in `G.connectedHyperspace` consists precisely of those connected
subsets contained in `C.supp`. -/
theorem connectedComponent_supp_connectedHyperspace {G : SimpleGraph V}
    {C : G.ConnectedComponent} {A : G.connectedSubset} (hA : A.val.toSet ⊆ C.supp) :
    (G.connectedHyperspace.connectedComponentMk A).supp =
      { B : G.connectedSubset | B.val.toSet ⊆ C.supp } := by
  ext B
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_ofPred_eq]
  constructor
  · intro hreach x hx
    obtain ⟨a, ha⟩ := A.val.exists_mem
    have hx' : x ∈ B.val := NonemptyFinset.mem_toSet.mp hx
    have hxa : G.Reachable x a := reachable_of_reachable_connectedHyperspace hreach hx' ha
    have haC : G.connectedComponentMk a = C :=
      (ConnectedComponent.mem_supp_iff C a).mp (hA (NonemptyFinset.mem_toSet.mpr ha))
    exact (ConnectedComponent.mem_supp_iff C x).mpr ((ConnectedComponent.sound hxa).trans haC)
  · intro hB
    exact ((connected_connectedHyperspace_induce_supp C) ⟨B, hB⟩ ⟨A, hA⟩).map
      (Embedding.induce (G := G.connectedHyperspace) _).toHom

/-- `G.connectedHyperspace` is preconnected if and only if `G` is preconnected. -/
theorem preconnected_connectedHyperspace_iff (G : SimpleGraph V) :
    G.connectedHyperspace.Preconnected ↔ G.Preconnected := by
  refine ⟨fun hK x y ↦ ?_, preconnected_connectedHyperspace_of_preconnected⟩
  exact reachable_of_reachable_connectedHyperspace
    (hK ⟨{x}, singleton_mem_connectedSubset G x⟩ ⟨{y}, singleton_mem_connectedSubset G y⟩)
    (NonemptyFinset.mem_singleton.mpr rfl) (NonemptyFinset.mem_singleton.mpr rfl)

/-- `G.connectedHyperspace` is connected if and only if `G` is connected. -/
theorem connected_connectedHyperspace_iff (G : SimpleGraph V) :
    G.connectedHyperspace.Connected ↔ G.Connected := by
  constructor
  · intro hK
    obtain ⟨A⟩ := hK.nonempty
    obtain ⟨x, _⟩ := A.val.exists_mem
    exact
      { preconnected := (preconnected_connectedHyperspace_iff G).mp hK.preconnected
        nonempty := ⟨x⟩ }
  · intro hG
    obtain ⟨v⟩ := hG.nonempty
    exact
      { preconnected := (preconnected_connectedHyperspace_iff G).mpr hG.preconnected
        nonempty := ⟨⟨{v}, singleton_mem_connectedSubset G v⟩⟩ }

end Connectivity

/-! ### 3. Disconnecting Sets and Witnesses -/

section DisconnectingAndWitnesses

variable {V : Type*}

/-- If removing `Y : Set V` disconnects `G` (in the sense that `(G.induce Yᶜ).Preconnected` fails),
then removing `{ B : G.connectedSubset | (B.1.toSet ∩ Y).Nonempty }` disconnects
`G.connectedHyperspace`. -/
theorem not_preconnected_connectedHyperspace_sdiff_of_not_preconnected_sdiff
    {G : SimpleGraph V} {Y : Set V} (hY : ¬ (G.induce Yᶜ).Preconnected) :
    ¬ (G.connectedHyperspace.induce
        { B : G.connectedSubset | (B.val.toSet ∩ Y).Nonempty }ᶜ).Preconnected := by
  let 𝒴 : Set G.connectedSubset := { B | (B.val.toSet ∩ Y).Nonempty }
  have hU : (⋃ A ∈ 𝒴ᶜ, A.val.toSet) = Yᶜ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, 𝒴]
    constructor
    · rintro ⟨A, hA, hxA⟩ hxY
      exact hA ⟨x, hxA, hxY⟩
    · intro hxY
      refine ⟨⟨{x}, singleton_mem_connectedSubset G x⟩, ?_,
        NonemptyFinset.mem_toSet.mpr (NonemptyFinset.mem_singleton.mpr rfl)⟩
      rintro ⟨y, hy1, hy2⟩
      simp only [NonemptyFinset.mem_toSet, NonemptyFinset.mem_singleton] at hy1
      exact hxY (hy1 ▸ hy2)
  intro hpre
  apply hY
  rw [← hU]
  exact preconnected_biUnion_of_preconnected_connectedHyperspace hpre

/-- Concrete witness on `pathGraph 3`: `(pathGraph 3).connectedHyperspace` is connected, while
removing `{1}` disconnects both `pathGraph 3` and `(pathGraph 3).connectedHyperspace`. -/
theorem connectedHyperspace_pathGraph_three_witness :
    (pathGraph 3).connectedHyperspace.Connected ∧
      ¬ ((pathGraph 3).induce ({1} : Set (Fin 3))ᶜ).Preconnected ∧
      ¬ ((pathGraph 3).connectedHyperspace.induce
          { B : (pathGraph 3).connectedSubset |
            (B.val.toSet ∩ ({1} : Set (Fin 3))).Nonempty }ᶜ).Preconnected := by
  have hconn : (pathGraph 3).connectedHyperspace.Connected :=
    (connected_connectedHyperspace_iff (pathGraph 3)).mpr (connected_pathGraph_add_one 2)
  have hdisc : ¬ ((pathGraph 3).induce ({1} : Set (Fin 3))ᶜ).Preconnected := by
    intro hpre
    let S : Set (Fin 3) := ({1} : Set (Fin 3))ᶜ
    have h0 : (0 : Fin 3) ∈ S := by decide
    have h2 : (2 : Fin 3) ∈ S := by decide
    have hne : (⟨0, h0⟩ : S) ≠ ⟨2, h2⟩ :=
      fun h ↦ (show (0 : Fin 3) ≠ 2 by decide) (congrArg Subtype.val h)
    obtain ⟨w⟩ := hpre ⟨0, h0⟩ ⟨2, h2⟩
    obtain ⟨⟨z, hz⟩, hadj, _⟩ := Walk.exists_eq_cons_of_ne hne w
    fin_cases z
    · exact absurd (show (pathGraph 3).Adj 0 0 from hadj) (by decide)
    · exact hz rfl
    · exact absurd (show (pathGraph 3).Adj 0 2 from hadj) (by decide)
  exact ⟨hconn, hdisc, not_preconnected_connectedHyperspace_sdiff_of_not_preconnected_sdiff hdisc⟩

/-- Concrete negative witness on `⊥ : SimpleGraph (Fin 2)`: `(⊥).connectedHyperspace` is not
connected, and `{0}` and `{1}` lie in distinct connected components. -/
theorem not_connected_connectedHyperspace_bot_two_witness :
    ¬ (⊥ : SimpleGraph (Fin 2)).connectedHyperspace.Connected ∧
      (⊥ : SimpleGraph (Fin 2)).connectedHyperspace.connectedComponentMk
          ⟨{0}, singleton_mem_connectedSubset _ 0⟩ ≠
        (⊥ : SimpleGraph (Fin 2)).connectedHyperspace.connectedComponentMk
          ⟨{1}, singleton_mem_connectedSubset _ 1⟩ := by
  refine ⟨fun h ↦ not_connected_bot ((connected_connectedHyperspace_iff _).mp h), ?_⟩
  rw [ne_eq, ConnectedComponent.eq]
  refine not_reachable_connectedHyperspace_of_ne_component
      (C₀ := (⊥ : SimpleGraph (Fin 2)).connectedComponentMk 0)
      (C₁ := (⊥ : SimpleGraph (Fin 2)).connectedComponentMk 1) ?_ ?_ ?_
  · rw [ne_eq, ConnectedComponent.eq, reachable_bot]; decide
  · intro x hx
    rw [NonemptyFinset.mem_toSet, NonemptyFinset.mem_singleton] at hx
    subst hx; rfl
  · intro x hx
    rw [NonemptyFinset.mem_toSet, NonemptyFinset.mem_singleton] at hx
    subst hx; rfl

end DisconnectingAndWitnesses

end SimpleGraph
