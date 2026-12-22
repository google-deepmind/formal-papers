module

public import PaperLib.Combinatorics.SimpleGraph.HammingIsoperimetry

/-!
# General Extra Edge Connectivity and Biconnected Edge-Boundary Profiles

This module develops general finite-graph theory extending `SimpleGraph.internalEdgeFinset`,
`SimpleGraph.cutEdgeFinset`, `SimpleGraph.minEdgeBoundaryCard`, `SimpleGraph.IsExtraEdgeCut`,
and `SimpleGraph.extraEdgeConnectivity` from
`PaperLib.Combinatorics.SimpleGraph.HammingIsoperimetry`:
(1) the maximum doubled internal edge count `SimpleGraph.maxTwoMulInternalEdges` on `m`-element
subsets and its exact identity `minEdgeBoundaryCard m = d * m - maxTwoMulInternalEdges m` on
`d`-regular graphs;
(2) biconnected vertex subsets `SimpleGraph.IsBiconnectedSubset`, their minimum edge-boundary
profile `SimpleGraph.biconnectedMinEdgeBoundaryCard`, and the optimality predicate
`SimpleGraph.IsExtraEdgeOptimal`;
(3) general structural theorems for extra edge cuts on finite graphs: monotonicity in `h`,
vanishing/impossibility when `Fintype.card V < 2 * h`, exact two-component characterization of
minimum `h`-extra edge cuts, and the exact minimization formula
`G.extraEdgeConnectivity h = ⨅ m ∈ Icc h (card V / 2), G.biconnectedMinEdgeBoundaryCard m`,
illustrated by concrete positive and negative witnesses on `⊤ : SimpleGraph (Fin 4)`.

## Main declarations

* `SimpleGraph.maxTwoMulInternalEdges`, `SimpleGraph.maxTwoMulInternalEdges_def`,
  `SimpleGraph.two_mul_card_internalEdgeFinset_le_maxTwoMulInternalEdges`,
  `SimpleGraph.exists_card_eq_and_two_mul_card_internalEdgeFinset_eq_max`,
  `SimpleGraph.maxTwoMulInternalEdges_zero`, `SimpleGraph.maxTwoMulInternalEdges_one`,
  `SimpleGraph.IsRegularOfDegree.maxTwoMulInternalEdges_le_mul`,
  `SimpleGraph.IsRegularOfDegree.minEdgeBoundaryCard_eq_mul_sub_maxTwoMulInternalEdges`.
* `SimpleGraph.IsBiconnectedSubset`, `SimpleGraph.isBiconnectedSubset_def`,
  `SimpleGraph.isBiconnectedSubset_iff`, `SimpleGraph.isBiconnectedSubset_compl`,
  `SimpleGraph.IsBiconnectedSubset.mono`.
* `SimpleGraph.biconnectedMinEdgeBoundaryCard`, `SimpleGraph.biconnectedMinEdgeBoundaryCard_def`,
  `SimpleGraph.biconnectedMinEdgeBoundaryCard_le_card_edgeBoundaryFinset`,
  `SimpleGraph.minEdgeBoundaryCard_le_biconnectedMinEdgeBoundaryCard`,
  `SimpleGraph.biconnectedMinEdgeBoundaryCard_sub_card`,
  `SimpleGraph.biconnectedMinEdgeBoundaryCard_eq_minEdgeBoundaryCard_of_exists`.
* `SimpleGraph.IsExtraEdgeOptimal`, `SimpleGraph.isExtraEdgeOptimal_def`,
  `SimpleGraph.isExtraEdgeOptimal_iff`.
* `SimpleGraph.extraEdgeConnectivity_mono`, `SimpleGraph.not_isExtraEdgeCut_of_two_mul_gt`,
  `SimpleGraph.extraEdgeConnectivity_eq_top_of_two_mul_gt`,
  `SimpleGraph.card_connectedComponent_deleteEdges_eq_two_of_min_isExtraEdgeCut`,
  `SimpleGraph.exists_biconnected_eq_of_min_isExtraEdgeCut`,
  `SimpleGraph.extraEdgeConnectivity_eq_iInf_biconnectedMinEdgeBoundaryCard`.

## References

* Yali Sun, Mingzu Zhang, Xing Feng, Xing Yang, *A concentration phenomenon for $h$-extra
  edge-connectivity reliability analysis of enhanced hypercubes $Q_{n,2}$ with exponentially
  many faulty links*, arXiv:2404.17150 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Finset

section MaxInternalEdges

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Maximum of `2 * #(G.internalEdgeFinset A)` over all `m`-element vertex subsets `A` of `G`
(and `0` when `m > Fintype.card V`). -/
def maxTwoMulInternalEdges (m : ℕ) : ℕ :=
  ((Finset.univ : Finset V).powersetCard m).sup fun A ↦ 2 * #(G.internalEdgeFinset A)

/-- Definitional expansion of `SimpleGraph.maxTwoMulInternalEdges`. -/
theorem maxTwoMulInternalEdges_def (m : ℕ) :
    G.maxTwoMulInternalEdges m =
      ((Finset.univ : Finset V).powersetCard m).sup fun A ↦ 2 * #(G.internalEdgeFinset A) := rfl

/-- Every `m`-element subset `A` satisfies
`2 * #(G.internalEdgeFinset A) ≤ G.maxTwoMulInternalEdges m`. -/
theorem two_mul_card_internalEdgeFinset_le_maxTwoMulInternalEdges {A : Finset V} {m : ℕ}
    (hA : A.card = m) :
    2 * #(G.internalEdgeFinset A) ≤ G.maxTwoMulInternalEdges m :=
  Finset.le_sup (f := fun S ↦ 2 * #(G.internalEdgeFinset S))
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩)

/-- Attainment of `SimpleGraph.maxTwoMulInternalEdges` when `m ≤ Fintype.card V`. -/
theorem exists_card_eq_and_two_mul_card_internalEdgeFinset_eq_max {m : ℕ}
    (hm : m ≤ Fintype.card V) :
    ∃ A : Finset V, A.card = m ∧ 2 * #(G.internalEdgeFinset A) = G.maxTwoMulInternalEdges m := by
  have hne : ((Finset.univ : Finset V).powersetCard m).Nonempty := by
    obtain ⟨A₀, -, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (by simpa using hm)
    exact ⟨A₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A₀, hA₀⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ :=
    Finset.exists_mem_eq_sup _ hne (fun S ↦ 2 * #(G.internalEdgeFinset S))
  exact ⟨A, (Finset.mem_powersetCard.mp hA_mem).2, hA_max.symm⟩

/-- On empty subsets, `SimpleGraph.maxTwoMulInternalEdges G 0 = 0`. -/
@[simp, grind =]
theorem maxTwoMulInternalEdges_zero : G.maxTwoMulInternalEdges 0 = 0 := by
  simp [maxTwoMulInternalEdges_def]

/-- On singleton subsets, `SimpleGraph.maxTwoMulInternalEdges G 1 = 0`. -/
@[simp, grind =]
theorem maxTwoMulInternalEdges_one : G.maxTwoMulInternalEdges 1 = 0 := by
  rw [maxTwoMulInternalEdges_def]
  refine le_antisymm (Finset.sup_le fun A hA ↦ ?_) (Nat.zero_le _)
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hA).2
  have hzero : G.internalEdgeFinset {x} = ∅ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mk_mem_internalEdgeFinset, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨hadj, rfl, rfl⟩
    exact hadj.ne rfl
  simp [hzero]

end MaxInternalEdges

section MaxInternalEdgesRegular

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- On a `d`-regular finite graph, `G.maxTwoMulInternalEdges m ≤ d * m` for `m ≤ Fintype.card V`. -/
theorem IsRegularOfDegree.maxTwoMulInternalEdges_le_mul {d m : ℕ}
    (hreg : G.IsRegularOfDegree d) (hm : m ≤ Fintype.card V) :
    G.maxTwoMulInternalEdges m ≤ d * m := by
  obtain ⟨A, hA_card, hA_eq⟩ := G.exists_card_eq_and_two_mul_card_internalEdgeFinset_eq_max hm
  have hsum := hreg.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset A
  rw [hA_card, hA_eq] at hsum
  omega

/-- On a `d`-regular finite graph, `G.minEdgeBoundaryCard m = d * m - G.maxTwoMulInternalEdges m`
for `m ≤ Fintype.card V`. -/
theorem IsRegularOfDegree.minEdgeBoundaryCard_eq_mul_sub_maxTwoMulInternalEdges {d m : ℕ}
    (hreg : G.IsRegularOfDegree d) (hm : m ≤ Fintype.card V) :
    G.minEdgeBoundaryCard m = d * m - G.maxTwoMulInternalEdges m := by
  obtain ⟨A, hA_card, hA_bd⟩ := G.exists_card_eq_and_card_edgeBoundaryFinset_eq hm
  obtain ⟨B, hB_card, hB_int⟩ := G.exists_card_eq_and_two_mul_card_internalEdgeFinset_eq_max hm
  have hA_sum := hreg.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset A
  have hB_sum := hreg.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset B
  have hA_le := G.two_mul_card_internalEdgeFinset_le_maxTwoMulInternalEdges hA_card
  have hB_ge := G.minEdgeBoundaryCard_le_card_edgeBoundaryFinset hB_card
  rw [hA_card, hA_bd] at hA_sum
  rw [hB_card, hB_int] at hB_sum
  omega

end MaxInternalEdgesRegular

section Biconnected

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]

/-- A finite vertex subset `A` is biconnected in `G` if both `G[A]` and `G[Aᶜ]` are connected. -/
def IsBiconnectedSubset (A : Finset V) : Prop :=
  (G.induce (A : Set V)).Connected ∧ (G.induce ((Aᶜ : Finset V) : Set V)).Connected

/-- Definitional expansion of `SimpleGraph.IsBiconnectedSubset`. -/
theorem isBiconnectedSubset_def (A : Finset V) :
    G.IsBiconnectedSubset A =
      ((G.induce (A : Set V)).Connected ∧ (G.induce ((Aᶜ : Finset V) : Set V)).Connected) := rfl

/-- Logical characterization of `SimpleGraph.IsBiconnectedSubset`. -/
@[simp, grind =]
theorem isBiconnectedSubset_iff {A : Finset V} :
    G.IsBiconnectedSubset A ↔
      (G.induce (A : Set V)).Connected ∧ (G.induce ((Aᶜ : Finset V) : Set V)).Connected := Iff.rfl

/-- Complement invariance of `SimpleGraph.IsBiconnectedSubset`. -/
@[grind =]
theorem isBiconnectedSubset_compl (A : Finset V) :
    G.IsBiconnectedSubset Aᶜ ↔ G.IsBiconnectedSubset A := by
  rw [isBiconnectedSubset_iff, isBiconnectedSubset_iff, compl_compl, and_comm]

/-- Adding edges to a graph preserves `SimpleGraph.IsBiconnectedSubset`. -/
theorem IsBiconnectedSubset.mono {G H : SimpleGraph V} {A : Finset V} (hGH : G ≤ H)
    (hA : G.IsBiconnectedSubset A) : H.IsBiconnectedSubset A := by
  have hmono : ∀ S : Set V, (G.induce S).Connected → (H.induce S).Connected := fun S hS ↦
    { preconnected := fun u v ↦ (hS.preconnected u v).mono (fun _ _ hadj ↦ hGH hadj)
      nonempty := hS.nonempty }
  exact ⟨hmono _ hA.1, hmono _ hA.2⟩

variable [DecidableRel G.Adj]

/-- Minimum edge-boundary cardinality over all biconnected `m`-element vertex subsets of `G` in
`ℕ∞` (`⊤` when no biconnected `m`-element subset exists). -/
noncomputable def biconnectedMinEdgeBoundaryCard (m : ℕ) : ℕ∞ :=
  ⨅ (A : Finset V) (_ : A.card = m ∧ G.IsBiconnectedSubset A), (#(G.cutEdgeFinset A) : ℕ∞)

/-- Definitional expansion of `SimpleGraph.biconnectedMinEdgeBoundaryCard`. -/
theorem biconnectedMinEdgeBoundaryCard_def (m : ℕ) :
    G.biconnectedMinEdgeBoundaryCard m =
      ⨅ (A : Finset V) (_ : A.card = m ∧ G.IsBiconnectedSubset A),
        (#(G.cutEdgeFinset A) : ℕ∞) := rfl

/-- Every biconnected `m`-element subset `A` upper-bounds `G.biconnectedMinEdgeBoundaryCard m`. -/
theorem biconnectedMinEdgeBoundaryCard_le_card_edgeBoundaryFinset {A : Finset V} {m : ℕ}
    (hA_card : A.card = m) (hA_bi : G.IsBiconnectedSubset A) :
    G.biconnectedMinEdgeBoundaryCard m ≤ (#(G.cutEdgeFinset A) : ℕ∞) :=
  iInf₂_le A ⟨hA_card, hA_bi⟩

/-- The unrestricted minimum edge boundary is at most `G.biconnectedMinEdgeBoundaryCard m`. -/
theorem minEdgeBoundaryCard_le_biconnectedMinEdgeBoundaryCard (m : ℕ) :
    (G.minEdgeBoundaryCard m : ℕ∞) ≤ G.biconnectedMinEdgeBoundaryCard m :=
  le_iInf₂ fun _ ⟨hA_card, _⟩ ↦
    Nat.cast_le.mpr (G.minEdgeBoundaryCard_le_card_edgeBoundaryFinset hA_card)

/-- Complement symmetry of `SimpleGraph.biconnectedMinEdgeBoundaryCard` for `m ≤ Fintype.card V`. -/
theorem biconnectedMinEdgeBoundaryCard_sub_card {m : ℕ} (hm : m ≤ Fintype.card V) :
    G.biconnectedMinEdgeBoundaryCard (Fintype.card V - m) =
      G.biconnectedMinEdgeBoundaryCard m := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun A ⟨hA_card, hA_bi⟩ ↦ ?_
    have hAc_card : Aᶜ.card = Fintype.card V - m := by rw [Finset.card_compl, hA_card]
    have hAc_bi : G.IsBiconnectedSubset Aᶜ := (G.isBiconnectedSubset_compl A).mpr hA_bi
    simpa [cutEdgeFinset_compl] using
      G.biconnectedMinEdgeBoundaryCard_le_card_edgeBoundaryFinset hAc_card hAc_bi
  · refine le_iInf₂ fun A ⟨hA_card, hA_bi⟩ ↦ ?_
    have hAc_card : Aᶜ.card = m := by rw [Finset.card_compl, hA_card, Nat.sub_sub_self hm]
    have hAc_bi : G.IsBiconnectedSubset Aᶜ := (G.isBiconnectedSubset_compl A).mpr hA_bi
    simpa [cutEdgeFinset_compl] using
      G.biconnectedMinEdgeBoundaryCard_le_card_edgeBoundaryFinset hAc_card hAc_bi

/-- If an `m`-element edge-boundary minimizer is biconnected, then
`G.biconnectedMinEdgeBoundaryCard m = (G.minEdgeBoundaryCard m : ℕ∞)`. -/
theorem biconnectedMinEdgeBoundaryCard_eq_minEdgeBoundaryCard_of_exists {m : ℕ}
    (hex : ∃ A : Finset V, A.card = m ∧ G.IsBiconnectedSubset A ∧
      #(G.cutEdgeFinset A) = G.minEdgeBoundaryCard m) :
    G.biconnectedMinEdgeBoundaryCard m = (G.minEdgeBoundaryCard m : ℕ∞) := by
  obtain ⟨A, hA_card, hA_bi, hA_eq⟩ := hex
  refine le_antisymm ?_ (G.minEdgeBoundaryCard_le_biconnectedMinEdgeBoundaryCard m)
  rw [← hA_eq]
  exact G.biconnectedMinEdgeBoundaryCard_le_card_edgeBoundaryFinset hA_card hA_bi

/-- A graph `G` is `h`-extra edge-optimal (`λ_h`-optimal) if its `h`-extra edge connectivity equals
`G.biconnectedMinEdgeBoundaryCard h`. -/
def IsExtraEdgeOptimal (h : ℕ) : Prop :=
  G.extraEdgeConnectivity h = G.biconnectedMinEdgeBoundaryCard h

/-- Definitional expansion of `SimpleGraph.IsExtraEdgeOptimal`. -/
theorem isExtraEdgeOptimal_def (h : ℕ) :
    G.IsExtraEdgeOptimal h =
      (G.extraEdgeConnectivity h = G.biconnectedMinEdgeBoundaryCard h) := rfl

/-- Logical characterization of `SimpleGraph.IsExtraEdgeOptimal`. -/
@[simp, grind =]
theorem isExtraEdgeOptimal_iff {h : ℕ} :
    G.IsExtraEdgeOptimal h ↔
      G.extraEdgeConnectivity h = G.biconnectedMinEdgeBoundaryCard h := Iff.rfl

end Biconnected

section ExtraConnectivityGeneral

variable {V : Type*} (G : SimpleGraph V)

/-- Monotonicity of `SimpleGraph.extraEdgeConnectivity` in the component-size threshold `h`. -/
theorem extraEdgeConnectivity_mono {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    G.extraEdgeConnectivity h₁ ≤ G.extraEdgeConnectivity h₂ :=
  le_iInf₂ fun _ hE ↦
    G.extraEdgeConnectivity_le_encard ⟨hE.1, hE.2.1, fun C ↦ hle.trans (hE.2.2 C)⟩

/-- On a finite nonempty graph with `Fintype.card V < 2 * h`, no `h`-extra edge cut exists. -/
theorem not_isExtraEdgeCut_of_two_mul_gt [Fintype V] [Nonempty V] {h : ℕ}
    (hV : Fintype.card V < 2 * h) (E : Set (Sym2 V)) : ¬G.IsExtraEdgeCut h E := by
  classical
  rintro ⟨_, hnot_conn, hcomp⟩
  let G' := G.deleteEdges E
  have hnot_pre : ¬G'.Preconnected := fun hpre ↦ hnot_conn ⟨hpre⟩
  simp only [Preconnected, not_forall] at hnot_pre
  obtain ⟨u, v, huv⟩ := hnot_pre
  let C₁ := G'.connectedComponentMk u
  let C₂ := G'.connectedComponentMk v
  have hC_ne : C₁ ≠ C₂ := fun heq ↦ huv (ConnectedComponent.exact heq)
  have hdisj : Disjoint C₁.supp.toFinset C₂.supp.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hC_ne (ConnectedComponent.eq_of_common_vertex
      (Set.mem_toFinset.mp hx₁) (Set.mem_toFinset.mp hx₂))
  have h1 : h ≤ C₁.supp.toFinset.card := (Set.ncard_eq_toFinset_card' C₁.supp).symm ▸ hcomp C₁
  have h2 : h ≤ C₂.supp.toFinset.card := (Set.ncard_eq_toFinset_card' C₂.supp).symm ▸ hcomp C₂
  have hsum : C₁.supp.toFinset.card + C₂.supp.toFinset.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  omega

/-- On a finite nonempty graph with `Fintype.card V < 2 * h`, `G.extraEdgeConnectivity h = ⊤`. -/
theorem extraEdgeConnectivity_eq_top_of_two_mul_gt [Fintype V] [Nonempty V] {h : ℕ}
    (hV : Fintype.card V < 2 * h) : G.extraEdgeConnectivity h = ⊤ := by
  rw [extraEdgeConnectivity_def]
  refine top_unique (le_iInf₂ fun E hE ↦ ?_)
  exact (G.not_isExtraEdgeCut_of_two_mul_gt hV E hE).elim

end ExtraConnectivityGeneral

section MinCutHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Auxiliary lemma: restoring a single edge `s(u, v) ∈ E` between vertices `u, v` preserves
connectedness of all components of `G.deleteEdges E` not containing `u` or `v`, and merges
only the components of `u` and `v`. -/
private lemma reachable_deleteEdges_sdiff_singleton_iff {E : Set (Sym2 V)} {u v : V}
    (hadj : G.Adj u v) (x y : V) :
    (G.deleteEdges (E \ {s(u, v)})).Reachable x y ↔
      (G.deleteEdges E).Reachable x y ∨
        ((G.deleteEdges E).Reachable x u ∧ (G.deleteEdges E).Reachable v y) ∨
        ((G.deleteEdges E).Reachable x v ∧ (G.deleteEdges E).Reachable u y) := by
  let G₀ := G.deleteEdges E
  let G₁ := G.deleteEdges (E \ {s(u, v)})
  have hmono : G₀ ≤ G₁ := deleteEdges_anti Set.sdiff_subset
  have huv₁ : G₁.Adj u v := deleteEdges_adj.mpr ⟨hadj, fun h ↦ h.2 rfl⟩
  have hfwd : ∀ {a b : V} (p : G₁.Walk a b),
      G₀.Reachable a b ∨ (G₀.Reachable a u ∧ G₀.Reachable v b) ∨
        (G₀.Reachable a v ∧ G₀.Reachable u b) := by
    intro a b p
    induction p with
    | nil => exact Or.inl Reachable.rfl
    | @cons a b c hab _ ih =>
      obtain ⟨habG, hab_not⟩ := deleteEdges_adj.mp hab
      have hcase : G₀.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        by_cases hE : s(a, b) ∈ E
        · have heq : s(a, b) = s(u, v) := by
            by_contra hne
            exact hab_not ⟨hE, hne⟩
          exact Or.inr (Sym2.eq_iff.mp heq)
        · exact Or.inl (deleteEdges_adj.mpr ⟨habG, hE⟩)
      rcases hcase with hab₀ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
        · exact Or.inl (hab₀.reachable.trans hbc)
        · exact Or.inr (Or.inl ⟨hab₀.reachable.trans hbu, hvc⟩)
        · exact Or.inr (Or.inr ⟨hab₀.reachable.trans hbv, huc⟩)
      · rcases ih with hvc | ⟨_, hvc⟩ | ⟨_, huc⟩
        · exact Or.inr (Or.inl ⟨Reachable.rfl, hvc⟩)
        · exact Or.inr (Or.inl ⟨Reachable.rfl, hvc⟩)
        · exact Or.inl huc
      · rcases ih with huc | ⟨_, hvc⟩ | ⟨_, huc⟩
        · exact Or.inr (Or.inr ⟨Reachable.rfl, huc⟩)
        · exact Or.inl hvc
        · exact Or.inr (Or.inr ⟨Reachable.rfl, huc⟩)
  refine ⟨fun ⟨w⟩ ↦ hfwd w, fun h ↦ ?_⟩
  rcases h with hxy | ⟨hxu, hvy⟩ | ⟨hxv, huy⟩
  · exact hxy.mono hmono
  · exact ((hxu.mono hmono).trans huv₁.reachable).trans (hvy.mono hmono)
  · exact ((hxv.mono hmono).trans huv₁.symm.reachable).trans (huy.mono hmono)

/-- Auxiliary lemma: if `G` is connected and `G.deleteEdges E` is disconnected, there is an edge
`s(u, v) ∈ E` whose endpoints lie in distinct connected components of `G.deleteEdges E`. -/
private lemma exists_edge_between_components (hG : G.Connected) {E : Set (Sym2 V)}
    (hdisc : ¬(G.deleteEdges E).Connected) :
    ∃ u v : V, G.Adj u v ∧ s(u, v) ∈ E ∧
      (G.deleteEdges E).connectedComponentMk u ≠ (G.deleteEdges E).connectedComponentMk v := by
  let G₀ := G.deleteEdges E
  have hne : Nonempty V := hG.nonempty
  have hnot_pre : ¬G₀.Preconnected := fun hpre ↦ hdisc ⟨hpre⟩
  simp only [Preconnected, not_forall] at hnot_pre
  obtain ⟨a, b, hab⟩ := hnot_pre
  obtain ⟨w⟩ := hG.preconnected a b
  have hstep : ∀ {x y : V} (p : G.Walk x y), ¬G₀.Reachable x y →
      ∃ u v : V, G.Adj u v ∧ s(u, v) ∈ E ∧
        G₀.connectedComponentMk u ≠ G₀.connectedComponentMk v := by
    intro x y p
    induction p with
    | nil => intro h; exact (h Reachable.rfl).elim
    | @cons x z y hxz _ ih =>
      intro hxy
      by_cases hxz₀ : G₀.Reachable x z
      · exact ih fun hzy ↦ hxy (hxz₀.trans hzy)
      · have hE : s(x, z) ∈ E := by
          by_contra hnotE
          exact hxz₀ (deleteEdges_adj.mpr ⟨hxz, hnotE⟩).reachable
        exact ⟨x, z, hxz, hE, fun heq ↦ hxz₀ (ConnectedComponent.exact heq)⟩
  exact hstep w hab

/-- Auxiliary lemma: a minimum `h`-extra edge cut of a finite connected graph disconnects `G` into
exactly two connected components. -/
private lemma card_connectedComponent_deleteEdges_eq_two_aux [Finite V] (hG : G.Connected) {h : ℕ}
    {E : Set (Sym2 V)} (hE : G.IsExtraEdgeCut h E) (hmin : E.encard = G.extraEdgeConnectivity h) :
    ∃ C₁ C₂ : (G.deleteEdges E).ConnectedComponent,
      C₁ ≠ C₂ ∧ ∀ C : (G.deleteEdges E).ConnectedComponent, C = C₁ ∨ C = C₂ := by
  classical
  let G₀ := G.deleteEdges E
  obtain ⟨hE_sub, hnot_conn, hcomp⟩ := hE
  obtain ⟨u, v, huvG, huvE, hCuv⟩ := exists_edge_between_components hG hnot_conn
  refine ⟨G₀.connectedComponentMk u, G₀.connectedComponentMk v, hCuv, fun C ↦ ?_⟩
  by_contra hthird
  push Not at hthird
  obtain ⟨hCu, hCv⟩ := hthird
  let E' : Set (Sym2 V) := E \ {s(u, v)}
  let G₁ := G.deleteEdges E'
  have hE'_sub : E' ⊆ G.edgeSet := Set.sdiff_subset.trans hE_sub
  have hmono : G₀ ≤ G₁ := deleteEdges_anti Set.sdiff_subset
  have hreach := reachable_deleteEdges_sdiff_singleton_iff (G := G) (E := E) huvG
  obtain ⟨z, hzC⟩ := C.nonempty_supp
  have hzu : ¬G₀.Reachable z u := fun hr ↦ hCu (by
    rw [← (ConnectedComponent.mem_supp_iff C z).mp hzC]; exact ConnectedComponent.sound hr)
  have hzv : ¬G₀.Reachable z v := fun hr ↦ hCv (by
    rw [← (ConnectedComponent.mem_supp_iff C z).mp hzC]; exact ConnectedComponent.sound hr)
  have hnot_conn₁ : ¬G₁.Connected := fun hconn₁ ↦ by
    have hr := (hreach z u).mp (hconn₁.preconnected z u)
    rcases hr with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hzu h1
    · exact hzu h1
    · exact hzv h1
  have hcomp₁ : ∀ D : G₁.ConnectedComponent, h ≤ D.supp.ncard :=
    ConnectedComponent.ind fun x ↦ by
      have hsub : (G₀.connectedComponentMk x).supp ⊆ (G₁.connectedComponentMk x).supp := by
        intro y hy
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hy ⊢
        exact hy.mono hmono
      exact (hcomp (G₀.connectedComponentMk x)).trans
        (Set.ncard_le_ncard hsub (Set.toFinite _))
  have hE'_cut : G.IsExtraEdgeCut h E' := ⟨hE'_sub, hnot_conn₁, hcomp₁⟩
  have hle : E.encard ≤ E'.encard := hmin.symm ▸ G.extraEdgeConnectivity_le_encard hE'_cut
  have hfin : E.Finite := Set.toFinite E
  have hlt : E'.encard < E.encard := by
    have hsplit : E = insert s(u, v) E' := by
      ext e
      simp only [E', Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro he
        by_cases heq : e = s(u, v)
        · exact Or.inl heq
        · exact Or.inr ⟨he, heq⟩
      · rintro (rfl | ⟨he, _⟩)
        · exact huvE
        · exact he
    have hnot : s(u, v) ∉ E' := fun h ↦ h.2 rfl
    have hfin' : E'.Finite := hfin.subset Set.sdiff_subset
    have hEq : E'.encard = (hfin'.toFinset.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hfin'.coe_toFinset]
    rw [hsplit, Set.encard_insert_of_notMem hnot, hEq]
    exact_mod_cast Nat.lt_succ_self hfin'.toFinset.card
  exact not_lt_of_ge hle hlt

/-- Every minimum `h`-extra edge cut `E` of a finite connected graph `G` leaves exactly two
connected components in `G.deleteEdges E`. -/
theorem card_connectedComponent_deleteEdges_eq_two_of_min_isExtraEdgeCut [Finite V]
    (hG : G.Connected) {h : ℕ} {E : Set (Sym2 V)} (hE : G.IsExtraEdgeCut h E)
    (hmin : E.encard = G.extraEdgeConnectivity h) :
    Nat.card ((G.deleteEdges E).ConnectedComponent) = 2 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨C₁, C₂, hne, hcov⟩ := card_connectedComponent_deleteEdges_eq_two_aux hG hE hmin
  have huniv : (Finset.univ : Finset (G.deleteEdges E).ConnectedComponent) = {C₁, C₂} := by
    ext C
    simp [hcov C]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_pair hne]

end MinCutHelpers

section MinCutStructure

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Every minimum `h`-extra edge cut `E` of a finite connected graph `G` (with `1 ≤ h`) is the
exact edge boundary `G.cutEdgeFinset A` of a biconnected vertex subset `A` satisfying
`h ≤ A.card ≤ Fintype.card V / 2`. -/
theorem exists_biconnected_eq_of_min_isExtraEdgeCut (hG : G.Connected) {h : ℕ} (hh : 1 ≤ h)
    {E : Set (Sym2 V)} (hE : G.IsExtraEdgeCut h E)
    (hmin : E.encard = G.extraEdgeConnectivity h) :
    ∃ A : Finset V, h ≤ A.card ∧ A.card ≤ Fintype.card V / 2 ∧
      G.IsBiconnectedSubset A ∧ E = (G.cutEdgeFinset A : Set (Sym2 V)) := by
  classical
  let G₀ := G.deleteEdges E
  obtain ⟨C₁, C₂, hne, hcov⟩ := card_connectedComponent_deleteEdges_eq_two_aux hG hE hmin
  obtain ⟨_, _, hcomp⟩ := hE
  let S₁ : Finset V := C₁.supp.toFinset
  have hS₁_compl : S₁ᶜ = C₂.supp.toFinset := by
    ext x
    simp only [S₁, Finset.mem_compl, Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
    constructor
    · intro hx
      rcases hcov (G₀.connectedComponentMk x) with h1 | h2
      · exact (hx h1).elim
      · exact h2
    · intro hx h1
      exact hne (h1.symm.trans hx)
  have hbd_sub : (G.cutEdgeFinset S₁ : Set (Sym2 V)) ⊆ E := by
    intro e he
    obtain ⟨x, hx, y, hy, hadj, rfl⟩ := (mem_edgeBoundaryFinset_iff_exists G).mp he
    by_contra hnotE
    exact hy (Set.mem_toFinset.mpr ((C₁.mem_supp_congr_adj
      (deleteEdges_adj.mpr ⟨hadj, hnotE⟩)).mp (Set.mem_toFinset.mp hx)))
  have hS₁_ge : h ≤ S₁.card := (Set.ncard_eq_toFinset_card' C₁.supp).symm ▸ hcomp C₁
  have hS₁c_ge : h ≤ S₁ᶜ.card := by
    rw [hS₁_compl]
    exact (Set.ncard_eq_toFinset_card' C₂.supp).symm ▸ hcomp C₂
  have hS₁_hi : S₁.card ≤ Fintype.card V - h := by
    have hc := Finset.card_compl S₁
    have hu := Finset.card_le_univ S₁
    omega
  have hind_conn : ∀ C : G₀.ConnectedComponent, (G.induce C.supp).Connected := fun C ↦ by
    have hneC : Nonempty C.supp := Set.nonempty_coe_sort.mpr C.nonempty_supp
    refine ⟨fun x y ↦ ?_⟩
    have hr : G₀.Reachable x.val y.val := ConnectedComponent.exact
      (((ConnectedComponent.mem_supp_iff C x.val).mp x.property).trans
        ((ConnectedComponent.mem_supp_iff C y.val).mp y.property).symm)
    obtain ⟨w⟩ := hr
    have hwalk : ∀ {a b : V} (p : G₀.Walk a b) (ha : a ∈ C.supp) (hb : b ∈ C.supp),
        (G.induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact Reachable.rfl
      | @cons a c b hac _ ih =>
        intro ha hb
        have hc : c ∈ C.supp := (C.mem_supp_congr_adj hac).mp ha
        have hadj_ind : (G.induce C.supp).Adj ⟨a, ha⟩ ⟨c, hc⟩ := (deleteEdges_adj.mp hac).1
        exact hadj_ind.reachable.trans (ih hc hb)
    exact hwalk w x.property y.property
  have hS₁_bi : G.IsBiconnectedSubset S₁ := by
    refine ⟨?_, ?_⟩
    · rw [show (S₁ : Set V) = C₁.supp from Set.coe_toFinset C₁.supp]
      exact hind_conn C₁
    · rw [hS₁_compl, show (C₂.supp.toFinset : Set V) = C₂.supp from Set.coe_toFinset C₂.supp]
      exact hind_conn C₂
  have hbd_cut := isExtraEdgeCut_edgeBoundaryFinset (G := G) hh hS₁_ge hS₁_hi hS₁_bi.1 hS₁_bi.2
  have hE_eq : E = (G.cutEdgeFinset S₁ : Set (Sym2 V)) := by
    have hcard_le : E.encard ≤ (G.cutEdgeFinset S₁ : Set (Sym2 V)).encard :=
      hmin.symm ▸ G.extraEdgeConnectivity_le_encard hbd_cut.1
    have hsub_fin : G.cutEdgeFinset S₁ ⊆ E.toFinset := by
      intro e he
      exact Set.mem_toFinset.mpr (hbd_sub he)
    have hcard_fin : E.toFinset.card ≤ (G.cutEdgeFinset S₁).card := by
      rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard,
        ← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
      exact hcard_le
    have hfin_eq : G.cutEdgeFinset S₁ = E.toFinset :=
      Finset.eq_of_subset_of_card_le hsub_fin hcard_fin
    rw [← Set.coe_toFinset E, ← hfin_eq]
  by_cases hhalf : S₁.card ≤ Fintype.card V / 2
  · exact ⟨S₁, hS₁_ge, hhalf, hS₁_bi, hE_eq⟩
  · refine ⟨S₁ᶜ, hS₁c_ge, ?_, (G.isBiconnectedSubset_compl S₁).mpr hS₁_bi, ?_⟩
    · have hc := Finset.card_compl S₁
      omega
    · simpa [cutEdgeFinset_compl] using hE_eq

/-- Exact minimization identity: on any finite connected graph `G` and `1 ≤ h`,
`G.extraEdgeConnectivity h` equals the infimum of `G.biconnectedMinEdgeBoundaryCard m` over
`m ∈ Finset.Icc h (Fintype.card V / 2)`. -/
theorem extraEdgeConnectivity_eq_iInf_biconnectedMinEdgeBoundaryCard (hG : G.Connected) {h : ℕ}
    (hh : 1 ≤ h) :
    G.extraEdgeConnectivity h =
      ⨅ m ∈ Finset.Icc h (Fintype.card V / 2), G.biconnectedMinEdgeBoundaryCard m := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun m hm ↦ le_iInf₂ fun A ⟨hA_card, hA_bi⟩ ↦ ?_
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
    have hA_lo : h ≤ A.card := hA_card.symm ▸ hm_lo
    have hA_hi : A.card ≤ Fintype.card V - h := by omega
    obtain ⟨hcut, henc⟩ :=
      isExtraEdgeCut_edgeBoundaryFinset (G := G) hh hA_lo hA_hi hA_bi.1 hA_bi.2
    exact (G.extraEdgeConnectivity_le_encard hcut).trans_eq henc
  · by_cases hex : ∃ E : Set (Sym2 V), G.IsExtraEdgeCut h E
    · let S : Finset (Finset (Sym2 V)) :=
        Finset.univ.filter fun F : Finset (Sym2 V) ↦ G.IsExtraEdgeCut h (F : Set (Sym2 V))
      have hS_ne : S.Nonempty := by
        obtain ⟨E, hE⟩ := hex
        refine ⟨E.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa [Set.coe_toFinset] using hE
      obtain ⟨F₀, hF₀_mem, hF₀_min⟩ := Finset.exists_min_image S Finset.card hS_ne
      have hF₀_cut : G.IsExtraEdgeCut h (F₀ : Set (Sym2 V)) := (Finset.mem_filter.mp hF₀_mem).2
      have hmin : (F₀ : Set (Sym2 V)).encard = G.extraEdgeConnectivity h := by
        refine le_antisymm ?_ (G.extraEdgeConnectivity_le_encard hF₀_cut)
        refine le_iInf₂ fun E hE ↦ ?_
        have hEmem : E.toFinset ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [Set.coe_toFinset] using hE⟩
        have hle := hF₀_min E.toFinset hEmem
        have hE_enc : E.encard = (E.toFinset.card : ℕ∞) := by
          rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
        rw [Set.encard_coe_eq_coe_finsetCard, hE_enc]
        exact Nat.cast_le.mpr hle
      obtain ⟨A, hA_lo, hA_hi, hA_bi, hE_eq⟩ :=
        exists_biconnected_eq_of_min_isExtraEdgeCut hG hh hF₀_cut hmin
      have hm_mem : A.card ∈ Finset.Icc h (Fintype.card V / 2) :=
        Finset.mem_Icc.mpr ⟨hA_lo, hA_hi⟩
      calc
        (⨅ m ∈ Finset.Icc h (Fintype.card V / 2), G.biconnectedMinEdgeBoundaryCard m)
            ≤ G.biconnectedMinEdgeBoundaryCard A.card := iInf₂_le A.card hm_mem
        _ ≤ (#(G.cutEdgeFinset A) : ℕ∞) :=
            G.biconnectedMinEdgeBoundaryCard_le_card_edgeBoundaryFinset rfl hA_bi
        _ = (F₀ : Set (Sym2 V)).encard := by
            rw [hE_eq, Set.encard_coe_eq_coe_finsetCard]
        _ = G.extraEdgeConnectivity h := hmin
    · have htop : G.extraEdgeConnectivity h = ⊤ := by
        rw [extraEdgeConnectivity_def]
        exact top_unique (le_iInf₂ fun E hE ↦ (hex ⟨E, hE⟩).elim)
      rw [htop]
      exact le_top

end MinCutStructure

section Witnesses

private lemma connected_top_induce_of_nonempty {V : Type*} {S : Set V} (hS : S.Nonempty) :
    ((⊤ : SimpleGraph V).induce S).Connected :=
  { preconnected := fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact Reachable.rfl
      · exact (show ((⊤ : SimpleGraph V).induce S).Adj u v from
          Subtype.coe_ne_coe.mpr huv).reachable
    nonempty := Set.nonempty_coe_sort.mpr hS }

private lemma card_edgeBoundaryFinset_top_fin4 {A : Finset (Fin 4)} (hA : A.card = 2) :
    #((⊤ : SimpleGraph (Fin 4)).cutEdgeFinset A) = 4 := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
    have hdeg : (⊤ : SimpleGraph (Fin 4)).degree v = Fintype.card (Fin 4) - 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hnb : (⊤ : SimpleGraph (Fin 4)).neighborFinset v = Finset.univ.erase v := by
        ext w
        simp [ne_comm]
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    rw [hdeg]
    decide
  have hsum := hreg.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset A
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hA
  have hint : (⊤ : SimpleGraph (Fin 4)).internalEdgeFinset {u, v} = {s(u, v)} := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [mk_mem_internalEdgeFinset, top_adj, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff]
    constructor
    · rintro ⟨hxy, rfl | rfl, rfl | rfl⟩
      · exact (hxy rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hxy rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨huv, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨huv.symm, Or.inr rfl, Or.inl rfl⟩
  rw [hint, Finset.card_singleton, Finset.card_pair huv] at hsum
  omega

/-- Concrete witness: in `K₄`, every `2`-element subset is biconnected with edge boundary `4`, so
`biconnectedMinEdgeBoundaryCard (⊤ : SimpleGraph (Fin 4)) 2 = 4`. -/
theorem biconnectedMinEdgeBoundaryCard_top_fin4_two :
    (⊤ : SimpleGraph (Fin 4)).biconnectedMinEdgeBoundaryCard 2 = 4 := by
  refine le_antisymm ?_ ?_
  · let A : Finset (Fin 4) := {0, 1}
    have hA_card : A.card = 2 := by decide
    have hA_bi : (⊤ : SimpleGraph (Fin 4)).IsBiconnectedSubset A :=
      ⟨connected_top_induce_of_nonempty ⟨0, by simp [A]⟩,
        connected_top_induce_of_nonempty ⟨2, by decide⟩⟩
    have hbd : #((⊤ : SimpleGraph (Fin 4)).cutEdgeFinset A) = 4 :=
      card_edgeBoundaryFinset_top_fin4 hA_card
    simpa [hbd] using
      (⊤ : SimpleGraph (Fin 4)).biconnectedMinEdgeBoundaryCard_le_card_edgeBoundaryFinset
        hA_card hA_bi
  · refine le_iInf₂ fun A ⟨hA_card, _⟩ ↦ ?_
    rw [card_edgeBoundaryFinset_top_fin4 hA_card]
    rfl

/-- Concrete witness: `extraEdgeConnectivity (⊤ : SimpleGraph (Fin 4)) 2 = 4`. -/
theorem extraEdgeConnectivity_top_fin4_two :
    (⊤ : SimpleGraph (Fin 4)).extraEdgeConnectivity 2 = 4 := by
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected := connected_top
  rw [extraEdgeConnectivity_eq_iInf_biconnectedMinEdgeBoundaryCard hconn (by decide)]
  have hIcc : Finset.Icc 2 (Fintype.card (Fin 4) / 2) = {2} := by decide
  rw [hIcc, Finset.iInf_singleton]
  exact biconnectedMinEdgeBoundaryCard_top_fin4_two

/-- Concrete positive witness: `K₄` is `2`-extra edge-optimal. -/
theorem isExtraEdgeOptimal_top_fin4_two :
    (⊤ : SimpleGraph (Fin 4)).IsExtraEdgeOptimal 2 := by
  rw [isExtraEdgeOptimal_iff, extraEdgeConnectivity_top_fin4_two,
    biconnectedMinEdgeBoundaryCard_top_fin4_two]

/-- Concrete negative witness: `K₄` has no `3`-extra edge cut, so its `3`-extra edge connectivity
is `⊤`. -/
theorem extraEdgeConnectivity_top_fin4_three :
    (⊤ : SimpleGraph (Fin 4)).extraEdgeConnectivity 3 = ⊤ :=
  (⊤ : SimpleGraph (Fin 4)).extraEdgeConnectivity_eq_top_of_two_mul_gt (by decide)

end Witnesses

end SimpleGraph
