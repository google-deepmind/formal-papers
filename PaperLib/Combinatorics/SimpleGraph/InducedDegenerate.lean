module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet

import Mathlib.Tactic.Ring

/-!
# Maximum Induced $d$-Degenerate Subgraphs, Chartrand--Kronk, and Clow--Kim--Stacho Bounds

This module develops the maximum order `SimpleGraph.inducedDegenerateNum` of an induced
$d$-subgraph-degenerate subgraph of a simple graph (`SimpleGraph V`), together with covering
bounds, the Chartrand--Kronk 3-forest partition theorem for $5$-degenerate graphs, a constructive
prefix-threshold blue/red greedy partition along any vertex ordering, the Clow--Kim--Stacho
degeneracy inequalities, and concrete `[Nontrivial]` witnesses on `Fin 4`.

## Main declarations

- **Invariant and basic calculus**: `SimpleGraph.inducedDegenerateNum`,
  `SimpleGraph.inducedDegenerateNum_def`, `SimpleGraph.inducedDegenerateNum_of_isEmpty`,
  `SimpleGraph.inducedDegenerateNum_bot`, `SimpleGraph.inducedDegenerateNum_top_of_finite`,
  `SimpleGraph.IsSubgraphDegenerate.card_le_inducedDegenerateNum`,
  `SimpleGraph.exists_finset_isSubgraphDegenerate_induce_card_eq`,
  `SimpleGraph.IsSubgraphDegenerate.inducedDegenerateNum_eq_card`,
  `SimpleGraph.inducedDegenerateNum_le_card`, `SimpleGraph.inducedDegenerateNum_mono_left`,
  `SimpleGraph.inducedDegenerateNum_mono_graph`,
  `SimpleGraph.inducedDegenerateNum_le_of_embedding`,
  `SimpleGraph.inducedDegenerateNum_induce_le`, `SimpleGraph.Iso.inducedDegenerateNum_eq`,
  `SimpleGraph.inducedDegenerateNum_zero_eq_indepNum`,
  `SimpleGraph.inducedDegenerateNum_one_add_feedbackVertexNum`,
  `SimpleGraph.inducedDegenerateNum_one_add_toNat_feedbackVertexNum`,
  `SimpleGraph.IsSubgraphDegenerate.sum`, `SimpleGraph.inducedDegenerateNum_sum`.
- **Covering bounds & Chartrand--Kronk**: `SimpleGraph.card_le_mul_inducedDegenerateNum_of_cover`,
  `SimpleGraph.Colorable.card_le_mul_indepNum`,
  `SimpleGraph.IsSubgraphDegenerate.card_le_add_one_mul_indepNum`,
  `SimpleGraph.IsSubgraphDegenerate.exists_three_acyclic_partition`,
  `SimpleGraph.IsSubgraphDegenerate.exists_three_acyclic_disjoint_partition`,
  `SimpleGraph.IsSubgraphDegenerate.card_le_three_mul_inducedDegenerateNum_one`.
- **Greedy partition & Clow--Kim--Stacho inequalities**:
  `SimpleGraph.exists_partition_bipartite_crossing_of_equiv`,
  `SimpleGraph.exists_partition_isSubgraphDegenerate_mul_le`,
  `SimpleGraph.exists_partition_isSubgraphDegenerate_sub`,
  `SimpleGraph.mul_inducedDegenerateNum_ge_of_isSubgraphDegenerate`,
  `SimpleGraph.card_le_inducedDegenerateNum_add_of_isSubgraphDegenerate`,
  `SimpleGraph.mul_inducedDegenerateNum_ge_of_indepNum_le`.
- **Witnesses**: `SimpleGraph.inducedDegenerateNum_witness_completeGraph_fin_four`,
  `SimpleGraph.completeGraph_fin_four_tightness`,
  `SimpleGraph.inducedDegenerateNum_witness_pathGraph_four`,
  `SimpleGraph.inducedDegenerateNum_witness_cycleGraph_four`,
  `SimpleGraph.inducedDegenerateNum_sum_witness_fin_four`.

## References

* Alexander Clow, Sean Kim, Ladislav Stacho, *A Note on Large Degenerate Induced Subgraphs in
  Sparse Graphs*, arXiv:2511.13693 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Maximum Induced $d$-Degenerate Subgraph Order -/

section InducedDegenerateNum

variable {V W : Type*}

/-- The maximum order `a_d(G)` of a `d`-subgraph-degenerate induced subgraph of `G` over finite
vertex subsets. Under `[Finite V]` the supremum is attained and bounded by `Fintype.card V`; on
infinite graphs with unbounded finite `d`-degenerate induced subgraphs it defaults to `0` via
`Nat.sSup`. -/
noncomputable def inducedDegenerateNum (G : SimpleGraph V) (d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).IsSubgraphDegenerate d}

/-- Definitional expansion of `SimpleGraph.inducedDegenerateNum`. -/
theorem inducedDegenerateNum_def (G : SimpleGraph V) (d : ℕ) :
    G.inducedDegenerateNum d =
      sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).IsSubgraphDegenerate d} :=
  rfl

private lemma zero_mem_inducedDegenerateNum_set (G : SimpleGraph V) (d : ℕ) :
    0 ∈ {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).IsSubgraphDegenerate d} := by
  refine ⟨∅, Finset.card_empty, ?_⟩
  rw [Finset.coe_empty]
  exact IsSubgraphDegenerate.of_subsingleton d

private lemma bddAbove_inducedDegenerateNum_set [Finite V] (G : SimpleGraph V) (d : ℕ) :
    BddAbove
      {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).IsSubgraphDegenerate d} := by
  have : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨S, hS, _⟩ ↦ hS ▸ S.card_le_univ⟩

private lemma exists_isIndepSet_card_ge_of_colorable [Fintype W] {G : SimpleGraph W}
    {k : ℕ} (hk : G.Colorable k) :
    ∃ I : Finset W, G.IsIndepSet (I : Set W) ∧ Fintype.card W ≤ k * I.card := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have : IsEmpty W := hk.isEmpty
    exact ⟨∅, by simp, by simp⟩
  · obtain ⟨c⟩ := hk
    let cls : Fin k → Finset W := fun i ↦ Finset.univ.filter fun w ↦ c w = i
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin k ↦ (cls i).card) hne
    have hsum : ∑ i : Fin k, (cls i).card = Fintype.card W := by
      simpa [cls] using (Finset.card_eq_sum_card_fiberwise (f := c)
        (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset (Fin k)))
        (fun w _ ↦ Finset.mem_univ (c w))).symm
    refine ⟨cls i₀, ?_, ?_⟩
    · simpa [cls, Coloring.colorClass] using c.isIndepSet_colorClass i₀
    · calc Fintype.card W = ∑ i : Fin k, (cls i).card := hsum.symm
        _ ≤ ∑ _i : Fin k, (cls i₀).card := Finset.sum_le_sum fun i hi ↦ hi₀ i hi
        _ = k * (cls i₀).card := by simp

private noncomputable def isoInduceMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (S : Finset V) :
    G.induce (S : Set V) ≃g H.induce ((S.map f.toEmbedding : Finset W) : Set W) where
  toEquiv :=
    { toFun := fun v ↦ ⟨f v.val, Finset.mem_coe.mpr
        (Finset.mem_map_of_mem f.toEmbedding v.property)⟩
      invFun := fun w ↦
        let hw := Finset.mem_map.mp (Finset.mem_coe.mp w.property)
        ⟨Classical.choose hw, (Classical.choose_spec hw).1⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        let hw := Finset.mem_map.mp (Finset.mem_coe.mpr
          (Finset.mem_map_of_mem f.toEmbedding hv))
        exact Subtype.ext (f.injective (Classical.choose_spec hw).2)
      right_inv := fun ⟨w, hw⟩ ↦ by
        let hw' := Finset.mem_map.mp (Finset.mem_coe.mp hw)
        exact Subtype.ext (Classical.choose_spec hw').2 }
  map_rel_iff' := by
    intro u v
    exact f.map_rel_iff'

/-- Every finite `d`-subgraph-degenerate induced subgraph of a finite graph `G` has order at
most `G.inducedDegenerateNum d`. -/
theorem IsSubgraphDegenerate.card_le_inducedDegenerateNum [Finite V] {G : SimpleGraph V}
    {d : ℕ} {S : Finset V} (hS : (G.induce (S : Set V)).IsSubgraphDegenerate d) :
    S.card ≤ G.inducedDegenerateNum d :=
  le_csSup (bddAbove_inducedDegenerateNum_set G d) ⟨S, rfl, hS⟩

/-- Every finite graph `G` admits a vertex subset `S` of cardinality `G.inducedDegenerateNum d`
inducing a `d`-subgraph-degenerate subgraph. -/
theorem exists_finset_isSubgraphDegenerate_induce_card_eq [Finite V] (G : SimpleGraph V)
    (d : ℕ) :
    ∃ S : Finset V, S.card = G.inducedDegenerateNum d ∧
      (G.induce (S : Set V)).IsSubgraphDegenerate d :=
  Nat.sSup_mem ⟨0, zero_mem_inducedDegenerateNum_set G d⟩ (bddAbove_inducedDegenerateNum_set G d)

/-- The maximum `d`-degenerate induced subgraph order of `G` is at most `Fintype.card V`. -/
theorem inducedDegenerateNum_le_card [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    G.inducedDegenerateNum d ≤ Fintype.card V :=
  csSup_le ⟨0, zero_mem_inducedDegenerateNum_set G d⟩ fun _ ⟨S, hS, _⟩ ↦ hS ▸ S.card_le_univ

/-- If `G` is `d`-subgraph-degenerate, then `G.inducedDegenerateNum d = Fintype.card V`. -/
theorem IsSubgraphDegenerate.inducedDegenerateNum_eq_card [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (h : G.IsSubgraphDegenerate d) : G.inducedDegenerateNum d = Fintype.card V :=
  le_antisymm (G.inducedDegenerateNum_le_card d)
    (by simpa using (h.induce ((Finset.univ : Finset V) : Set V)).card_le_inducedDegenerateNum)

/-- Every graph on an empty vertex type has `inducedDegenerateNum d = 0`. -/
@[simp]
theorem inducedDegenerateNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (d : ℕ) :
    G.inducedDegenerateNum d = 0 := by
  have : Fintype V := Fintype.ofIsEmpty
  exact Nat.eq_zero_of_le_zero (by simpa using G.inducedDegenerateNum_le_card d)

/-- The edgeless graph `⊥` has `inducedDegenerateNum d = Nat.card V` (matching `0` on infinite
types and `Fintype.card V` on finite types). -/
@[simp]
theorem inducedDegenerateNum_bot (V : Type*) (d : ℕ) :
    (⊥ : SimpleGraph V).inducedDegenerateNum d = Nat.card V := by
  cases finite_or_infinite V with
  | inl _ =>
    have : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card]
    exact (isSubgraphDegenerate_bot d).inducedDegenerateNum_eq_card
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite]
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨N, hN⟩
    obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq V (N + 1)
    have hdeg : ((⊥ : SimpleGraph V).induce (S : Set V)).IsSubgraphDegenerate d := by
      rw [induce_bot]; exact isSubgraphDegenerate_bot d
    have hle := hN ⟨S, hScard, hdeg⟩
    omega

/-- On a finite vertex type, `(⊤ : SimpleGraph V).inducedDegenerateNum d` equals
`min (Fintype.card V) (d + 1)`. -/
@[simp]
theorem inducedDegenerateNum_top_of_finite [Fintype V] (d : ℕ) :
    (⊤ : SimpleGraph V).inducedDegenerateNum d = min (Fintype.card V) (d + 1) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, zero_mem_inducedDegenerateNum_set (⊤ : SimpleGraph V) d⟩ ?_
    rintro m ⟨S, rfl, hS⟩
    refine le_min S.card_le_univ ?_
    have hdeg : ((⊤ : SimpleGraph V).induce (S : Set V)).degeneracy = S.card - 1 := by
      rw [induce_top, degeneracy_top_of_finite, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hle := hS.degeneracy_le
    omega
  · have hmin : min (Fintype.card V) (d + 1) ≤ (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]
      exact min_le_left _ _
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hmin
    have hS : ((⊤ : SimpleGraph V).induce (S : Set V)).IsSubgraphDegenerate d := by
      have hcard :=
        isSubgraphDegenerate_card_sub_one_of_finite ((⊤ : SimpleGraph V).induce (S : Set V))
      have hsub : Nat.card (S : Set V) - 1 ≤ d := by
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hScard]
        have hmin' := min_le_right (Fintype.card V) (d + 1)
        omega
      exact hcard.mono hsub
    rw [← hScard]
    exact hS.card_le_inducedDegenerateNum

/-- `SimpleGraph.inducedDegenerateNum` is monotone in the degeneracy threshold `d` (on arbitrary
vertex types). -/
theorem inducedDegenerateNum_mono_left (G : SimpleGraph V) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    G.inducedDegenerateNum d₁ ≤ G.inducedDegenerateNum d₂ := by
  let A : ℕ → Set ℕ := fun d ↦
    {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).IsSubgraphDegenerate d}
  have hsub : A d₁ ⊆ A d₂ := fun _ ⟨S, hScard, hS⟩ ↦ ⟨S, hScard, hS.mono h⟩
  by_cases hbdd : BddAbove (A d₂)
  · exact csSup_le_csSup hbdd ⟨0, zero_mem_inducedDegenerateNum_set G d₁⟩ hsub
  · have hunbdd : ¬ BddAbove (A d₁) := by
      intro ⟨N, hN⟩
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨m, ⟨S, rfl, hS⟩, hm⟩ := hbdd ((d₂ + 1) * N)
      have hcol : (G.induce (S : Set V)).Colorable (d₂ + 1) := hS.colorable_of_finite
      obtain ⟨I', hI'ind, hI'le⟩ := exists_isIndepSet_card_ge_of_colorable hcol
      have hI'lt : N < I'.card := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hI'le
        exact Nat.lt_of_mul_lt_mul_left (hm.trans_le hI'le)
      let I : Finset V := I'.map ⟨Subtype.val, Subtype.val_injective⟩
      have hbot : G.induce (I : Set V) = ⊥ := by
        ext ⟨u, hu⟩ ⟨v, hv⟩
        simp only [I, Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk]
          at hu hv
        obtain ⟨u', hu', rfl⟩ := hu
        obtain ⟨v', hv', rfl⟩ := hv
        refine ⟨fun hadj ↦ ?_, False.elim⟩
        have hne : u' ≠ v' := fun heq ↦ G.loopless.irrefl u'.val (heq ▸ hadj)
        exact hI'ind hu' hv' hne hadj
      have hIdeg : (G.induce (I : Set V)).IsSubgraphDegenerate d₁ := by
        rw [hbot]; exact isSubgraphDegenerate_bot d₁
      have hIle := hN ⟨I, rfl, hIdeg⟩
      have hIcard : I.card = I'.card := Finset.card_map _
      omega
    rw [inducedDegenerateNum_def, Nat.sSup_of_not_bddAbove hunbdd]
    exact Nat.zero_le _

/-- Passing to a spanning subgraph cannot decrease `inducedDegenerateNum` on a finite vertex
type. -/
theorem inducedDegenerateNum_mono_graph [Finite V] {G H : SimpleGraph V} {d : ℕ}
    (hHG : H ≤ G) : G.inducedDegenerateNum d ≤ H.inducedDegenerateNum d := by
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_isSubgraphDegenerate_induce_card_eq d
  have hHS : (H.induce (S : Set V)).IsSubgraphDegenerate d :=
    hS.mono_graph fun _ _ hadj ↦ hHG hadj
  exact hScard ▸ hHS.card_le_inducedDegenerateNum

/-- Induced subgraph embeddings cannot increase `inducedDegenerateNum` when the target vertex type
is finite. -/
theorem inducedDegenerateNum_le_of_embedding [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (d : ℕ) : G.inducedDegenerateNum d ≤ H.inducedDegenerateNum d := by
  have : Finite V := Finite.of_injective f f.injective
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_isSubgraphDegenerate_induce_card_eq d
  have hHT : (H.induce ((S.map f.toEmbedding : Finset W) : Set W)).IsSubgraphDegenerate d :=
    (isoInduceMap f S).isSubgraphDegenerate_iff.mp hS
  have hcard : (S.map f.toEmbedding).card = G.inducedDegenerateNum d := by
    rw [Finset.card_map, hScard]
  exact hcard ▸ hHT.card_le_inducedDegenerateNum

/-- An induced subgraph of a finite graph has `inducedDegenerateNum d` at most that of the
ambient graph. -/
theorem inducedDegenerateNum_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) (d : ℕ) :
    (G.induce S).inducedDegenerateNum d ≤ G.inducedDegenerateNum d :=
  inducedDegenerateNum_le_of_embedding (Embedding.induce S) d

/-- Graph isomorphisms preserve `SimpleGraph.inducedDegenerateNum`. -/
theorem Iso.inducedDegenerateNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (d : ℕ) : G.inducedDegenerateNum d = H.inducedDegenerateNum d := by
  simp only [inducedDegenerateNum]
  congr 1
  ext m
  constructor
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    exact (isoInduceMap e.toEmbedding S).isSubgraphDegenerate_iff.mp hS
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    exact (isoInduceMap e.symm.toEmbedding T).isSubgraphDegenerate_iff.mp hT

/-- The maximum order of a `0`-degenerate induced subgraph equals the independence number
`G.indepNum`. -/
theorem inducedDegenerateNum_zero_eq_indepNum (G : SimpleGraph V) :
    G.inducedDegenerateNum 0 = G.indepNum := by
  rw [inducedDegenerateNum_def, indepNum]
  congr 1
  ext m
  refine ⟨fun ⟨S, hScard, hS⟩ ↦ ⟨S, ?_, hScard⟩, fun ⟨S, hSind, hScard⟩ ↦ ⟨S, hScard, ?_⟩⟩
  · have hbot := isSubgraphDegenerate_zero_iff_eq_bot.mp hS
    intro u hu v hv _ hadj
    have hadj' : (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    rw [hbot] at hadj'
    exact hadj'
  · have hbot : G.induce (S : Set V) = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      exact ⟨fun hadj ↦ hSind hu hv (Subtype.coe_ne_coe.mpr hadj.ne) hadj, False.elim⟩
    rw [hbot]
    exact isSubgraphDegenerate_bot 0

/-- Complementarity between maximum induced forest order and feedback vertex number:
`(G.inducedDegenerateNum 1 : ℕ∞) + G.feedbackVertexNum = Fintype.card V`. -/
theorem inducedDegenerateNum_one_add_feedbackVertexNum [Fintype V] (G : SimpleGraph V) :
    (G.inducedDegenerateNum 1 : ℕ∞) + G.feedbackVertexNum = Fintype.card V := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ := G.exists_finset_isSubgraphDegenerate_induce_card_eq 1
    have hfvs : G.IsFeedbackVertexSet ((Sᶜ : Finset V) : Set V) := by
      rw [isFeedbackVertexSet_iff, Finset.coe_compl, compl_compl]
      exact isSubgraphDegenerate_one_iff_isAcyclic.mp hS
    have hfv_le : G.feedbackVertexNum ≤ (Sᶜ.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact hfvs.feedbackVertexNum_le
    calc (G.inducedDegenerateNum 1 : ℕ∞) + G.feedbackVertexNum
        ≤ (S.card : ℕ∞) + (Sᶜ.card : ℕ∞) := add_le_add (by rw [hScard]) hfv_le
      _ = ((S.card + Sᶜ.card : ℕ) : ℕ∞) := by push_cast; rfl
      _ = Fintype.card V := by rw [Finset.card_add_card_compl]
  · obtain ⟨T, hTcard, hT⟩ := G.feedbackVertexNum_exists
    let Tfin : Finset V := T.toFinite.toFinset
    let S : Finset V := Tfinᶜ
    have hSset : (S : Set V) = Tᶜ := by ext x; simp [S, Tfin]
    have hSacyc : (G.induce (S : Set V)).IsAcyclic := by
      rw [hSset]; exact isFeedbackVertexSet_iff.mp hT
    have hSdeg : (G.induce (S : Set V)).IsSubgraphDegenerate 1 :=
      isSubgraphDegenerate_one_iff_isAcyclic.mpr hSacyc
    have hSle : S.card ≤ G.inducedDegenerateNum 1 := hSdeg.card_le_inducedDegenerateNum
    have hTfin_card : (Tfin.card : ℕ∞) = G.feedbackVertexNum := by
      rw [← hTcard, ← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    calc (Fintype.card V : ℕ∞)
        = ((S.card + Tfin.card : ℕ) : ℕ∞) := by
          rw [show S.card + Tfin.card = Fintype.card V by simp [S, add_comm]]
      _ = (S.card : ℕ∞) + (Tfin.card : ℕ∞) := by push_cast; rfl
      _ ≤ (G.inducedDegenerateNum 1 : ℕ∞) + G.feedbackVertexNum :=
          add_le_add (Nat.cast_le.mpr hSle) hTfin_card.le

/-- Natural-number complementarity between maximum induced forest order and feedback vertex
number: `G.inducedDegenerateNum 1 + G.feedbackVertexNum.toNat = Fintype.card V`. -/
theorem inducedDegenerateNum_one_add_toNat_feedbackVertexNum [Fintype V] (G : SimpleGraph V) :
    G.inducedDegenerateNum 1 + G.feedbackVertexNum.toNat = Fintype.card V := by
  have h := G.inducedDegenerateNum_one_add_feedbackVertexNum
  rw [← ENat.natCast_toNat (feedbackVertexNum_ne_top_of_finite (G := G))] at h
  exact_mod_cast h

/-- The disjoint sum of two `d`-subgraph-degenerate graphs is `d`-subgraph-degenerate. -/
theorem IsSubgraphDegenerate.sum {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {d : ℕ}
    (h₁ : G₁.IsSubgraphDegenerate d) (h₂ : G₂.IsSubgraphDegenerate d) :
    (G₁ ⊕g G₂).IsSubgraphDegenerate d := by
  intro S hSfin hSne
  by_cases hL : (Sum.inl ⁻¹' S).Nonempty
  · have hLfin : (Sum.inl ⁻¹' S).Finite := hSfin.preimage Sum.inl_injective.injOn
    obtain ⟨v, hv, hcard⟩ := h₁ _ hLfin hL
    refine ⟨.inl v, hv, ?_⟩
    have himg : {w ∈ S | (G₁ ⊕g G₂).Adj (.inl v) w} =
        Sum.inl '' {u ∈ Sum.inl ⁻¹' S | G₁.Adj v u} := by
      ext (u | u)
      · simp
      · simp
    rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective]
    exact hcard
  · have hR : (Sum.inr ⁻¹' S).Nonempty := by
      obtain ⟨x, hx⟩ := hSne
      cases x with
      | inl v => exact (hL ⟨v, hx⟩).elim
      | inr w => exact ⟨w, hx⟩
    have hRfin : (Sum.inr ⁻¹' S).Finite := hSfin.preimage Sum.inr_injective.injOn
    obtain ⟨w, hw, hcard⟩ := h₂ _ hRfin hR
    refine ⟨.inr w, hw, ?_⟩
    have himg : {u ∈ S | (G₁ ⊕g G₂).Adj (.inr w) u} =
        Sum.inr '' {u ∈ Sum.inr ⁻¹' S | G₂.Adj w u} := by
      ext (u | u)
      · simp
      · simp
    rw [himg, Set.ncard_image_of_injective _ Sum.inr_injective]
    exact hcard

/-- The maximum `d`-degenerate induced subgraph order is additive over finite disjoint sums
`G₁ ⊕g G₂`. -/
theorem inducedDegenerateNum_sum [Finite V] [Finite W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (d : ℕ) : (G₁ ⊕g G₂).inducedDegenerateNum d =
      G₁.inducedDegenerateNum d + G₂.inducedDegenerateNum d := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ := (G₁ ⊕g G₂).exists_finset_isSubgraphDegenerate_induce_card_eq d
    let eL : G₁.induce (S.toLeft : Set V) ↪g (G₁ ⊕g G₂).induce (S : Set (V ⊕ W)) :=
      { toFun := fun v ↦ ⟨.inl v.val, Finset.mem_toLeft.mp v.property⟩
        inj' := fun _ _ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
        map_rel_iff' := by intro _ _; simp }
    let eR : G₂.induce (S.toRight : Set W) ↪g (G₁ ⊕g G₂).induce (S : Set (V ⊕ W)) :=
      { toFun := fun w ↦ ⟨.inr w.val, Finset.mem_toRight.mp w.property⟩
        inj' := fun _ _ h ↦ Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
        map_rel_iff' := by intro _ _; simp }
    have hLdeg := (hS.of_embedding eL).card_le_inducedDegenerateNum
    have hRdeg := (hS.of_embedding eR).card_le_inducedDegenerateNum
    rw [← hScard, ← Finset.card_toLeft_add_card_toRight]
    exact Nat.add_le_add hLdeg hRdeg
  · obtain ⟨S₁, hS₁card, hS₁⟩ := G₁.exists_finset_isSubgraphDegenerate_induce_card_eq d
    obtain ⟨S₂, hS₂card, hS₂⟩ := G₂.exists_finset_isSubgraphDegenerate_induce_card_eq d
    let S : Finset (V ⊕ W) := S₁.disjSum S₂
    have hiso : (G₁ ⊕g G₂).induce (S : Set (V ⊕ W)) ≃g
        (G₁.induce (S₁ : Set V)) ⊕g (G₂.induce (S₂ : Set W)) :=
      { toFun := fun
          | ⟨.inl v, hv⟩ => .inl ⟨v, Finset.inl_mem_disjSum.mp hv⟩
          | ⟨.inr w, hw⟩ => .inr ⟨w, Finset.inr_mem_disjSum.mp hw⟩
        invFun := fun
          | .inl ⟨v, hv⟩ => ⟨.inl v, Finset.inl_mem_disjSum.mpr hv⟩
          | .inr ⟨w, hw⟩ => ⟨.inr w, Finset.inr_mem_disjSum.mpr hw⟩
        left_inv := by rintro ⟨v | w, h⟩ <;> rfl
        right_inv := by rintro (⟨v, h⟩ | ⟨w, h⟩) <;> rfl
        map_rel_iff' := by
          rintro (⟨v₁ | w₁, h₁⟩) (⟨v₂ | w₂, h₂⟩) <;> simp }
    have hSdeg : ((G₁ ⊕g G₂).induce (S : Set (V ⊕ W))).IsSubgraphDegenerate d :=
      hiso.isSubgraphDegenerate_iff.mpr (hS₁.sum hS₂)
    calc G₁.inducedDegenerateNum d + G₂.inducedDegenerateNum d
        = S₁.card + S₂.card := by rw [hS₁card, hS₂card]
      _ = S.card := (Finset.card_disjSum S₁ S₂).symm
      _ ≤ (G₁ ⊕g G₂).inducedDegenerateNum d := hSdeg.card_le_inducedDegenerateNum

end InducedDegenerateNum

/-! ### 2. Colorings, Covering Bounds, and Chartrand--Kronk 3-Forest Theorem -/

section CoveringAndChartrandKronk

variable {V : Type*}

/-- Covering bound: if `T : Fin m → Finset V` covers `Finset.univ` and each `G.induce (T i)` is
`d`-subgraph-degenerate, then `Fintype.card V ≤ m * G.inducedDegenerateNum d`. -/
theorem card_le_mul_inducedDegenerateNum_of_cover [Fintype V] {G : SimpleGraph V} {d m : ℕ}
    (T : Fin m → Finset V) (hcov : ∀ v : V, ∃ i, v ∈ T i)
    (hdeg : ∀ i, (G.induce (T i : Set V)).IsSubgraphDegenerate d) :
    Fintype.card V ≤ m * G.inducedDegenerateNum d := by
  classical
  have huniv : Finset.univ ⊆ Finset.univ.biUnion T := fun v _ ↦
    let ⟨i, hi⟩ := hcov v; Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
  calc Fintype.card V
      = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ (Finset.univ.biUnion T).card := Finset.card_le_card huniv
    _ ≤ ∑ i : Fin m, (T i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, G.inducedDegenerateNum d :=
        Finset.sum_le_sum fun i _ ↦ (hdeg i).card_le_inducedDegenerateNum
    _ = m * G.inducedDegenerateNum d := by simp

/-- Every `k`-colorable finite graph satisfies `Fintype.card V ≤ k * G.indepNum`. -/
theorem Colorable.card_le_mul_indepNum [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.Colorable k) : Fintype.card V ≤ k * G.indepNum := by
  obtain ⟨I, hI, hle⟩ := exists_isIndepSet_card_ge_of_colorable hk
  exact hle.trans (Nat.mul_le_mul_left k hI.card_le_indepNum)

/-- Every `k`-subgraph-degenerate finite graph satisfies `Fintype.card V ≤ (k + 1) * G.indepNum`. -/
theorem IsSubgraphDegenerate.card_le_add_one_mul_indepNum [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsSubgraphDegenerate k) : Fintype.card V ≤ (k + 1) * G.indepNum :=
  hk.colorable_of_finite.card_le_mul_indepNum

private lemma isSubgraphDegenerate_induce_insert {G : SimpleGraph V} {d : ℕ} {A : Set V}
    {v : V} (hA : (G.induce A).IsSubgraphDegenerate d)
    (hfin : {w ∈ A | G.Adj v w}.Finite) (hcard : {w ∈ A | G.Adj v w}.ncard ≤ d) :
    (G.induce (insert v A)).IsSubgraphDegenerate d := by
  intro U hUfin hUne
  classical
  by_cases hv : ∃ hv_mem : v ∈ insert v A, (⟨v, hv_mem⟩ : ↥(insert v A)) ∈ U
  · obtain ⟨hv_mem, hvU⟩ := hv
    refine ⟨⟨v, hv_mem⟩, hvU, ?_⟩
    have hsub : Subtype.val '' {w ∈ U | (G.induce (insert v A)).Adj ⟨v, hv_mem⟩ w} ⊆
        {w ∈ A | G.Adj v w} := by
      rintro _ ⟨⟨w, hw_ins⟩, ⟨_, hadj⟩, rfl⟩
      have hadj' : G.Adj v w := hadj
      exact ⟨(Set.mem_insert_iff.mp hw_ins).resolve_left hadj'.ne', hadj'⟩
    calc {w ∈ U | (G.induce (insert v A)).Adj ⟨v, hv_mem⟩ w}.ncard
        = (Subtype.val '' {w ∈ U | (G.induce (insert v A)).Adj ⟨v, hv_mem⟩ w}).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ {w ∈ A | G.Adj v w}.ncard := Set.ncard_le_ncard hsub hfin
      _ ≤ d := hcard
  · push Not at hv
    let ι : ↥A → ↥(insert v A) := fun x ↦ ⟨x.val, Set.mem_insert_of_mem v x.property⟩
    have hinj : Function.Injective ι :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥(insert v A) ↦ z.val) h)
    let U' : Set ↥A := {x : ↥A | ι x ∈ U}
    have hU'fin : U'.Finite := hUfin.preimage hinj.injOn
    have hU'ne : U'.Nonempty := by
      obtain ⟨⟨x, hx_ins⟩, hxU⟩ := hUne
      rcases Set.mem_insert_iff.mp hx_ins with rfl | hxA
      · exact (hv (Set.mem_insert _ _) hxU).elim
      · exact ⟨⟨x, hxA⟩, hxU⟩
    obtain ⟨x, hxU', hdeg⟩ := hA U' hU'fin hU'ne
    refine ⟨ι x, hxU', ?_⟩
    have himg : Subtype.val '' {w ∈ U | (G.induce (insert v A)).Adj (ι x) w} =
        Subtype.val '' {w ∈ U' | (G.induce A).Adj x w} := by
      ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq, induce_adj, Subtype.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨w', hw'_ins, ⟨hw'U, hadj⟩, rfl⟩
        rcases Set.mem_insert_iff.mp hw'_ins with rfl | hw'A
        · exact (hv (Set.mem_insert _ _) hw'U).elim
        · exact ⟨w', hw'A, ⟨hw'U, hadj⟩, rfl⟩
      · rintro ⟨w', hw'A, ⟨hw'U, hadj⟩, rfl⟩
        exact ⟨w', Set.mem_insert_of_mem v hw'A, ⟨hw'U, hadj⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
      Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hdeg

private lemma exists_three_acyclic_partition_finset (G : SimpleGraph V)
    (h5 : G.IsSubgraphDegenerate 5) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ T : Fin 3 → Finset V,
        (∀ i, T i ⊆ S) ∧
        (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
        (∀ v ∈ S, ∃ i, v ∈ T i) ∧
        (∀ i, (G.induce (T i : Set V)).IsAcyclic) := by
  intro n
  induction n with
  | zero =>
    intro S hS
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
    exact ⟨fun _ ↦ ∅, fun _ ↦ Finset.Subset.rfl, fun _ _ _ ↦ Finset.disjoint_empty_left _,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun _ ↦ by
        rw [Finset.coe_empty]; exact IsAcyclic.of_subsingleton⟩
  | succ m ih =>
    intro S hS
    classical
    obtain ⟨v, hvS, hvdeg⟩ := h5 (S : Set V) S.finite_toSet (Finset.card_pos.mp (by omega))
    have hvFin : v ∈ S := hvS
    let S' : Finset V := S.erase v
    obtain ⟨T', hsub', hdisj', hcov', hacyc'⟩ :=
      ih S' (by rw [Finset.card_erase_of_mem hvFin, hS]; omega)
    let N : Finset V := S'.filter (G.Adj v)
    have hN_card : N.card ≤ 5 := by
      have hNsub : (N : Set V) ⊆ {w ∈ (S : Set V) | G.Adj v w} := by
        intro w hw
        have hwf := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
        exact ⟨Finset.mem_coe.mpr (Finset.mem_of_mem_erase hwf.1), hwf.2⟩
      calc N.card = (N : Set V).ncard := (Set.ncard_coe_finset N).symm
        _ ≤ {w ∈ (S : Set V) | G.Adj v w}.ncard :=
            Set.ncard_le_ncard hNsub (S.finite_toSet.subset fun _ hw ↦ hw.1)
        _ ≤ 5 := hvdeg
    have hN_eq : N = (Finset.univ : Finset (Fin 3)).biUnion (fun i ↦ N ∩ T' i) := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
      refine ⟨fun hw ↦ ?_, fun ⟨_, hw, _⟩ ↦ hw⟩
      obtain ⟨i, hi⟩ := hcov' w (Finset.mem_filter.mp hw).1
      exact ⟨i, hw, hi⟩
    have hN_sum : ∑ i : Fin 3, (N ∩ T' i).card = N.card := by
      conv_rhs => rw [hN_eq]
      symm
      exact Finset.card_biUnion fun i _ j _ hij ↦
        (hdisj' i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
    have hi₀ : ∃ i₀ : Fin 3, (N ∩ T' i₀).card ≤ 1 := by
      by_contra hge
      push Not at hge
      have h6 : 6 ≤ ∑ i : Fin 3, (N ∩ T' i).card := by
        calc 6 = ∑ _i : Fin 3, 2 := by decide
          _ ≤ ∑ i : Fin 3, (N ∩ T' i).card := Finset.sum_le_sum fun i _ ↦ hge i
      omega
    obtain ⟨i₀, hi₀⟩ := hi₀
    let T : Fin 3 → Finset V := fun i ↦ if i = i₀ then insert v (T' i₀) else T' i
    have hv_notMem : ∀ k, v ∉ T' k := fun k hvk ↦
      (Finset.mem_erase.mp (hsub' k hvk)).1 rfl
    refine ⟨T, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [T]
      split_ifs with heq
      · exact Finset.insert_subset_iff.mpr
          ⟨hvFin, (hsub' i₀).trans (Finset.erase_subset v S)⟩
      · exact (hsub' i).trans (Finset.erase_subset v S)
    · intro i j hij
      dsimp only [T]
      split_ifs with hi hj hj
      · exact (hij (hi.trans hj.symm)).elim
      · exact Finset.disjoint_insert_left.mpr ⟨hv_notMem j, hdisj' i₀ j (hi ▸ hij)⟩
      · exact Finset.disjoint_insert_right.mpr ⟨hv_notMem i, hdisj' i i₀ (hj ▸ hij)⟩
      · exact hdisj' i j hij
    · intro w hwS
      by_cases hwv : w = v
      · exact ⟨i₀, by simp [T, hwv]⟩
      · obtain ⟨i, hi⟩ := hcov' w (Finset.mem_erase.mpr ⟨hwv, hwS⟩)
        refine ⟨i, ?_⟩
        dsimp only [T]
        split_ifs with heq
        · exact Finset.mem_insert_of_mem (heq ▸ hi)
        · exact hi
    · intro i
      by_cases heq : i = i₀
      · have hTi : (T i : Set V) = insert v (T' i₀ : Set V) := by simp [T, heq]
        rw [hTi, ← isSubgraphDegenerate_one_iff_isAcyclic]
        have hsub_nbr :
            {w ∈ (T' i₀ : Set V) | G.Adj v w} ⊆ ((N ∩ T' i₀ : Finset V) : Set V) := by
          intro w ⟨hwT, hadj⟩
          exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨hsub' i₀ hwT, hadj⟩, hwT⟩)
        have hfin_nbr : {w ∈ (T' i₀ : Set V) | G.Adj v w}.Finite :=
          (T' i₀).finite_toSet.subset fun _ hw ↦ hw.1
        have hcard_nbr : {w ∈ (T' i₀ : Set V) | G.Adj v w}.ncard ≤ 1 := by
          calc {w ∈ (T' i₀ : Set V) | G.Adj v w}.ncard
              ≤ ((N ∩ T' i₀ : Finset V) : Set V).ncard :=
                Set.ncard_le_ncard hsub_nbr (Finset.finite_toSet _)
            _ = (N ∩ T' i₀).card := Set.ncard_coe_finset _
            _ ≤ 1 := hi₀
        exact isSubgraphDegenerate_induce_insert
          (isSubgraphDegenerate_one_iff_isAcyclic.mpr (hacyc' i₀)) hfin_nbr hcard_nbr
      · have hTi : (T i : Set V) = (T' i : Set V) := by simp [T, heq]
        rw [hTi]
        exact hacyc' i

/-- **Chartrand--Kronk 3-forest disjoint partition theorem**: every finite
$5$-subgraph-degenerate graph has its vertex set partitioned into $3$ pairwise disjoint subsets,
each inducing an acyclic subgraph (forest). -/
theorem IsSubgraphDegenerate.exists_three_acyclic_disjoint_partition [Finite V]
    {G : SimpleGraph V} (h5 : G.IsSubgraphDegenerate 5) :
    ∃ T : Fin 3 → Finset V,
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ v, ∃ i, v ∈ T i) ∧
      (∀ i, (G.induce (T i : Set V)).IsAcyclic) := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨T, _, hdisj, hcov, hacyc⟩ :=
    exists_three_acyclic_partition_finset G h5 (Fintype.card V) Finset.univ Finset.card_univ
  exact ⟨T, hdisj, fun v ↦ hcov v (Finset.mem_univ v), hacyc⟩

/-- **Chartrand--Kronk 3-forest partition theorem**: every finite $5$-subgraph-degenerate graph can
be covered by $3$ vertex subsets, each inducing an acyclic subgraph (forest). -/
theorem IsSubgraphDegenerate.exists_three_acyclic_partition [Finite V] {G : SimpleGraph V}
    (h5 : G.IsSubgraphDegenerate 5) :
    ∃ T : Fin 3 → Finset V, (∀ v, ∃ i, v ∈ T i) ∧ (∀ i, (G.induce (T i : Set V)).IsAcyclic) :=
  let ⟨T, _, hcov, hacyc⟩ := h5.exists_three_acyclic_disjoint_partition
  ⟨T, hcov, hacyc⟩

/-- Every finite $5$-subgraph-degenerate graph satisfies
`Fintype.card V ≤ 3 * G.inducedDegenerateNum 1`. -/
theorem IsSubgraphDegenerate.card_le_three_mul_inducedDegenerateNum_one [Fintype V]
    {G : SimpleGraph V} (h5 : G.IsSubgraphDegenerate 5) :
    Fintype.card V ≤ 3 * G.inducedDegenerateNum 1 := by
  obtain ⟨T, hcov, hacyc⟩ := h5.exists_three_acyclic_partition
  exact card_le_mul_inducedDegenerateNum_of_cover T hcov fun i ↦ (hacyc i).isSubgraphDegenerate_one

end CoveringAndChartrandKronk

/-! ### 3. Greedy Blue--Red Partition and Clow--Kim--Stacho Inequalities -/

section GreedyPartitionAndClowKimStacho

variable {V : Type*}

private def greedyBlueIdxAux {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (ord : Fin n ≃ V) : ℕ → Finset (Fin n)
  | 0 => ∅
  | t + 1 =>
    let B := greedyBlueIdxAux G d ord t
    if h : t < n then
      let i : Fin n := ⟨t, h⟩
      if (B.filter fun j ↦ G.Adj (ord j) (ord i)).card ≤ d then insert i B else B
    else B

private lemma greedyBlueIdxAux_lt {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (ord : Fin n ≃ V) :
    ∀ {t : ℕ} {j : Fin n}, j ∈ greedyBlueIdxAux G d ord t → j.val < t
  | 0, _, hj => (Finset.notMem_empty _ hj).elim
  | t + 1, j, hj => by
    dsimp only [greedyBlueIdxAux] at hj
    split_ifs at hj with ht hcard
    · rcases Finset.mem_insert.mp hj with rfl | hjB
      · exact Nat.lt_succ_self t
      · exact (greedyBlueIdxAux_lt G d ord hjB).trans (Nat.lt_succ_self t)
    · exact (greedyBlueIdxAux_lt G d ord hj).trans (Nat.lt_succ_self t)
    · exact (greedyBlueIdxAux_lt G d ord hj).trans (Nat.lt_succ_self t)

private lemma greedyBlueIdxAux_mono {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (ord : Fin n ≃ V) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    greedyBlueIdxAux G d ord t₁ ⊆ greedyBlueIdxAux G d ord t₂ := by
  induction hle with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
    intro j hj
    dsimp only [greedyBlueIdxAux]
    split_ifs with hm hcard
    · exact Finset.mem_insert_of_mem (ih hj)
    · exact ih hj
    · exact ih hj

private lemma greedyBlueIdxAux_prefix {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (ord : Fin n ≃ V) {t s : ℕ} (hle : t ≤ s) {j : Fin n}
    (hj : j ∈ greedyBlueIdxAux G d ord s) (hlt : j.val < t) :
    j ∈ greedyBlueIdxAux G d ord t := by
  induction hle with
  | refl => exact hj
  | @step m hm ih =>
    dsimp only [greedyBlueIdxAux] at hj
    split_ifs at hj with hmn hcard
    · rcases Finset.mem_insert.mp hj with rfl | hjB
      · exact absurd hlt (not_lt_of_ge hm)
      · exact ih hjB
    · exact ih hj
    · exact ih hj

private lemma greedyBlueIdxAux_filter_lt {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (ord : Fin n ≃ V) (i : Fin n) :
    (greedyBlueIdxAux G d ord n).filter (fun j ↦ j < i ∧ G.Adj (ord j) (ord i)) =
      (greedyBlueIdxAux G d ord i.val).filter (fun j ↦ G.Adj (ord j) (ord i)) := by
  ext j
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hjB, hjlt, hadj⟩ ↦ ⟨greedyBlueIdxAux_prefix G d ord i.isLt.le hjB hjlt, hadj⟩,
    fun ⟨hjBi, hadj⟩ ↦ ⟨greedyBlueIdxAux_mono G d ord i.isLt.le hjBi,
      greedyBlueIdxAux_lt G d ord hjBi, hadj⟩⟩

private lemma mem_greedyBlueIdxAux_iff {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (ord : Fin n ≃ V) (i : Fin n) :
    i ∈ greedyBlueIdxAux G d ord n ↔
      ((greedyBlueIdxAux G d ord n).filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i)).card ≤ d := by
  rw [greedyBlueIdxAux_filter_lt]
  have hiff : i ∈ greedyBlueIdxAux G d ord n ↔ i ∈ greedyBlueIdxAux G d ord (i.val + 1) :=
    ⟨fun hi ↦ greedyBlueIdxAux_prefix G d ord i.isLt hi (Nat.lt_succ_self _),
      fun hi ↦ greedyBlueIdxAux_mono G d ord i.isLt hi⟩
  rw [hiff]
  dsimp only [greedyBlueIdxAux]
  simp only [i.isLt, ↓reduceDIte]
  have hi_not : i ∉ greedyBlueIdxAux G d ord i.val :=
    fun hmem ↦ (lt_irrefl i.val) (greedyBlueIdxAux_lt G d ord hmem)
  have heq : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
  rw [heq]
  split_ifs with hcard
  · simp [hcard]
  · simp [hi_not, hcard]

private lemma isSubgraphDegenerate_induce_image_of_filter_card_le {n d : ℕ}
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (ord : Fin n ≃ V) (A : Finset (Fin n))
    (hA : ∀ i ∈ A, (A.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i)).card ≤ d) :
    (G.induce ((A.image ord : Finset V) : Set V)).IsSubgraphDegenerate d := by
  classical
  intro S hSfin hSne
  let T : Finset (Fin n) := (hSfin.toFinset.image Subtype.val).image ord.symm
  have hTne : T.Nonempty := by
    obtain ⟨v, hv⟩ := hSne
    exact ⟨ord.symm v.val, Finset.mem_image.mpr ⟨v.val, Finset.mem_image.mpr
      ⟨v, hSfin.mem_toFinset.mpr hv, rfl⟩, rfl⟩⟩
  have hTsub : T ⊆ A := by
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨⟨v', hv'A⟩, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j', hj'A, hj'eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv'A)
    simpa [← hj'eq] using hj'A
  let imax : Fin n := T.max' hTne
  have himax_T : imax ∈ T := Finset.max'_mem T hTne
  have himax_A : imax ∈ A := hTsub himax_T
  obtain ⟨v, hvS', hv_eq⟩ := Finset.mem_image.mp himax_T
  obtain ⟨u, huS, hu_eq⟩ := Finset.mem_image.mp hvS'
  have hord_imax : ord imax = u.val := by
    rw [← hv_eq, hu_eq, ord.apply_symm_apply]
  refine ⟨u, hSfin.mem_toFinset.mp huS, ?_⟩
  have hsub : (fun w : ((A.image ord : Finset V) : Set V) ↦ ord.symm w.val) ''
      {w ∈ S | (G.induce ((A.image ord : Finset V) : Set V)).Adj u w} ⊆
      ((A.filter fun j ↦ j < imax ∧ G.Adj (ord j) (ord imax) : Finset (Fin n)) :
        Set (Fin n)) := by
    rintro _ ⟨w, ⟨hwS, hadj⟩, rfl⟩
    have hwT : ord.symm w.val ∈ T := Finset.mem_image.mpr
      ⟨w.val, Finset.mem_image.mpr ⟨w, hSfin.mem_toFinset.mpr hwS, rfl⟩, rfl⟩
    have hle : ord.symm w.val ≤ imax := Finset.le_max' T _ hwT
    have hadj' : G.Adj u.val w.val := hadj
    have hne : ord.symm w.val ≠ imax := fun heq ↦
      hadj'.ne' (by simpa [hord_imax] using congrArg ord heq)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hTsub hwT, lt_of_le_of_ne hle hne, ?_⟩)
    simpa [hord_imax] using hadj'.symm
  have hinj :
      Function.Injective (fun w : ((A.image ord : Finset V) : Set V) ↦ ord.symm w.val) :=
    ord.symm.injective.comp Subtype.val_injective
  calc {w ∈ S | (G.induce ((A.image ord : Finset V) : Set V)).Adj u w}.ncard
      = ((fun w : ((A.image ord : Finset V) : Set V) ↦ ord.symm w.val) ''
          {w ∈ S | (G.induce ((A.image ord : Finset V) : Set V)).Adj u w}).ncard :=
        (Set.ncard_image_of_injective _ hinj).symm
    _ ≤ ((A.filter fun j ↦ j < imax ∧ G.Adj (ord j) (ord imax) : Finset (Fin n)) :
          Set (Fin n)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (A.filter fun j ↦ j < imax ∧ G.Adj (ord j) (ord imax)).card := Set.ncard_coe_finset _
    _ ≤ d := hA imax himax_A

/-- **Prefix-threshold blue/red greedy partition along any vertex ordering**: given a finite graph
`G`, a degeneracy bound `d : ℕ`, and an ordering `ord : Fin (Fintype.card V) ≃ V`, there exist a
blue vertex subset `B` and a bipartite spanning subgraph `H ≤ G` between `B` and `Finset.univ \ B`
such that `G.induce B` is `d`-subgraph-degenerate, every red vertex has `H`-degree at least `d + 1`
(giving `(d + 1) * (Finset.univ \ B).card ≤ Nat.card H.edgeSet` and `≤ H.edgeFinset.card`), and
each blue vertex `b ∈ B` has `H`-degree bounded by its forward degree in `ord`. -/
theorem exists_partition_bipartite_crossing_of_equiv [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (ord : Fin (Fintype.card V) ≃ V) :
    ∃ B : Finset V, ∃ H : SimpleGraph V,
      H ≤ G ∧
      H.IsBipartite ∧
      (G.induce (B : Set V)).IsSubgraphDegenerate d ∧
      (d + 1) * (Finset.univ \ B).card ≤ Nat.card H.edgeSet ∧
      (∀ [Fintype H.edgeSet], (d + 1) * (Finset.univ \ B).card ≤ H.edgeFinset.card) ∧
      (∀ b ∈ B, {w : V | H.Adj b w}.ncard ≤
        ({i : Fin (Fintype.card V) | ord.symm b < i ∧ G.Adj b (ord i)} :
          Set (Fin (Fintype.card V))).ncard) ∧
      Nat.card H.edgeSet ≤
        ∑ i : {i : Fin (Fintype.card V) // ord i ∈ B},
          ({j : Fin (Fintype.card V) | i.val < j ∧ G.Adj (ord i.val) (ord j)} :
            Set (Fin (Fintype.card V))).ncard := by
  classical
  let Bidx : Finset (Fin (Fintype.card V)) := greedyBlueIdxAux G d ord (Fintype.card V)
  let B : Finset V := Bidx.image ord
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧
        ((u ∈ B ∧ v ∉ B ∧ ord.symm u < ord.symm v) ∨
         (v ∈ B ∧ u ∉ B ∧ ord.symm v < ord.symm u))
      symm := ⟨fun _ _ ⟨hadj, h⟩ ↦ ⟨hadj.symm, h.symm⟩⟩
      loopless := ⟨fun u ⟨hadj, _⟩ ↦ G.loopless.irrefl u hadj⟩ }
  have hBipWith : H.IsBipartiteWith (B : Set V) ((Finset.univ \ B : Finset V) : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr disjoint_sdiff_self_right, ?_⟩
    rintro u v ⟨_, (⟨hu, hv, _⟩ | ⟨hv, hu, _⟩)⟩
    · exact Or.inl ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
    · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, hv⟩
  have hBdeg : (G.induce (B : Set V)).IsSubgraphDegenerate d :=
    isSubgraphDegenerate_induce_image_of_filter_card_le ord Bidx fun i hi ↦
      (mem_greedyBlueIdxAux_iff G d ord i).mp hi
  have hmemB_iff : ∀ v : V, v ∈ B ↔ ord.symm v ∈ Bidx := fun v ↦ by
    simp only [B, Finset.mem_image]
    exact ⟨fun ⟨i, hi, hiv⟩ ↦ hiv ▸ by simpa using hi,
      fun hv ↦ ⟨ord.symm v, hv, ord.apply_symm_apply v⟩⟩
  have hred_edge : (d + 1) * (Finset.univ \ B).card ≤ H.edgeFinset.card := by
    have hdeg_r : ∀ r ∈ Finset.univ \ B, d + 1 ≤ H.degree r := by
      intro r hr
      have hrnot : ord.symm r ∉ Bidx :=
        fun hmem ↦ (Finset.mem_sdiff.mp hr).2 ((hmemB_iff r).mpr hmem)
      have hge : d + 1 ≤ (Bidx.filter fun j ↦ j < ord.symm r ∧
          G.Adj (ord j) (ord (ord.symm r))).card := by
        have hnot := (mem_greedyBlueIdxAux_iff G d ord (ord.symm r)).not.mp hrnot
        change ¬ (Bidx.filter fun j ↦ j < ord.symm r ∧ G.Adj (ord j) (ord (ord.symm r))).card ≤ d
          at hnot
        omega
      refine hge.trans ?_
      refine Finset.card_le_card_of_injOn ord ?_ (ord.injective.injOn)
      intro j hj
      obtain ⟨hjB, hjlt, hadj⟩ := Finset.mem_filter.mp hj
      rw [ord.apply_symm_apply] at hadj
      rw [Finset.mem_coe, mem_neighborFinset]
      exact ⟨hadj.symm, Or.inr ⟨(hmemB_iff (ord j)).mpr (by simpa using hjB),
        (Finset.mem_sdiff.mp hr).2, by simpa using hjlt⟩⟩
    calc (d + 1) * (Finset.univ \ B).card
        = ∑ _r ∈ Finset.univ \ B, (d + 1) := by simp [mul_comm]
      _ ≤ ∑ r ∈ Finset.univ \ B, H.degree r := Finset.sum_le_sum hdeg_r
      _ = H.edgeFinset.card := isBipartiteWith_sum_degrees_eq_card_edges' hBipWith
  have hnat_eq : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, H.card_edgeSet]
  have hblue_deg : ∀ b ∈ B, {w : V | H.Adj b w}.ncard ≤
      ({i : Fin (Fintype.card V) | ord.symm b < i ∧ G.Adj b (ord i)} :
        Set (Fin (Fintype.card V))).ncard := by
    intro b hbB
    have hsub : ord.symm '' {w : V | H.Adj b w} ⊆
        {i : Fin (Fintype.card V) | ord.symm b < i ∧ G.Adj b (ord i)} := by
      rintro _ ⟨w, hadj, rfl⟩
      rcases hadj with ⟨hGadj, (⟨_, _, hlt⟩ | ⟨_, hbnot, _⟩)⟩
      · exact ⟨hlt, by simpa using hGadj⟩
      · exact (hbnot hbB).elim
    calc {w : V | H.Adj b w}.ncard
        = (ord.symm '' {w : V | H.Adj b w}).ncard :=
          (Set.ncard_image_of_injective _ ord.symm.injective).symm
      _ ≤ ({i : Fin (Fintype.card V) | ord.symm b < i ∧ G.Adj b (ord i)} :
            Set (Fin (Fintype.card V))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hsum_blue : Nat.card H.edgeSet ≤
      ∑ i : {i : Fin (Fintype.card V) // ord i ∈ B},
        ({j : Fin (Fintype.card V) | i.val < j ∧ G.Adj (ord i.val) (ord j)} :
          Set (Fin (Fintype.card V))).ncard := by
    have heq_deg : ∀ b : V, {w : V | H.Adj b w}.ncard = H.degree b := fun b ↦ by
      rw [← H.ncard_neighborSet]; rfl
    have heq_sum : ∑ b ∈ B, ({i : Fin (Fintype.card V) | ord.symm b < i ∧ G.Adj b (ord i)} :
          Set (Fin (Fintype.card V))).ncard =
        ∑ i : {i : Fin (Fintype.card V) // ord i ∈ B},
          ({j : Fin (Fintype.card V) | i.val < j ∧ G.Adj (ord i.val) (ord j)} :
            Set (Fin (Fintype.card V))).ncard := by
      rw [← Finset.sum_coe_sort B]
      let eB : {b : V // b ∈ B} ≃ {i : Fin (Fintype.card V) // ord i ∈ B} :=
        { toFun := fun b ↦ ⟨ord.symm b.val, by simp [b.property]⟩
          invFun := fun i ↦ ⟨ord i.val, i.property⟩
          left_inv := fun b ↦ Subtype.ext (ord.apply_symm_apply b.val)
          right_inv := fun i ↦ Subtype.ext (ord.symm_apply_apply i.val) }
      refine Fintype.sum_equiv eB _ _ fun b ↦ ?_
      simp [eB]
    calc Nat.card H.edgeSet
        = H.edgeFinset.card := hnat_eq
      _ = ∑ b ∈ B, H.degree b := (isBipartiteWith_sum_degrees_eq_card_edges hBipWith).symm
      _ = ∑ b ∈ B, {w : V | H.Adj b w}.ncard := by
          refine Finset.sum_congr rfl fun b _ ↦ (heq_deg b).symm
      _ ≤ ∑ b ∈ B, ({i : Fin (Fintype.card V) | ord.symm b < i ∧ G.Adj b (ord i)} :
            Set (Fin (Fintype.card V))).ncard := Finset.sum_le_sum hblue_deg
      _ = ∑ i : {i : Fin (Fintype.card V) // ord i ∈ B},
            ({j : Fin (Fintype.card V) | i.val < j ∧ G.Adj (ord i.val) (ord j)} :
              Set (Fin (Fintype.card V))).ncard := heq_sum
  refine ⟨B, H, fun _ _ h ↦ h.1, hBipWith.isBipartite, hBdeg, hnat_eq ▸ hred_edge, ?_, hblue_deg,
    hsum_blue⟩
  intro _
  rw [H.edgeFinset_card, ← Nat.card_eq_fintype_card, hnat_eq]
  exact hred_edge

/-- **Balanced greedy partition for $k$-degenerate graphs**: every finite $k$-subgraph-degenerate
graph admits a vertex partition $V = X \sqcup Y$ where `G.induce X` is `d`-subgraph-degenerate and
`(d + 1) * Y.card ≤ k * X.card`. -/
theorem exists_partition_isSubgraphDegenerate_mul_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : G.IsSubgraphDegenerate k) (d : ℕ) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
      (G.induce (X : Set V)).IsSubgraphDegenerate d ∧ (d + 1) * Y.card ≤ k * X.card := by
  classical
  obtain ⟨ord₀, hord₀⟩ := hk.isDegenerate
  let eCard : Fin (Fintype.card V) ≃ Fin (Nat.card V) :=
    (Fin.castOrderIso Fintype.card_eq_nat_card).toEquiv
  let ord : Fin (Fintype.card V) ≃ V := (Fin.revOrderIso.toEquiv.trans eCard).trans ord₀
  obtain ⟨B, H, _, _, hBdeg, hHlow, _, _, hHup⟩ :=
    exists_partition_bipartite_crossing_of_equiv G d ord
  refine ⟨B, Finset.univ \ B, disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ B), hBdeg, ?_⟩
  have hterm : ∀ i : {i : Fin (Fintype.card V) // ord i ∈ B},
      ({j : Fin (Fintype.card V) | i.val < j ∧ G.Adj (ord i.val) (ord j)} :
        Set (Fin (Fintype.card V))).ncard ≤ k := by
    intro ⟨i, _⟩
    let i₀ : Fin (Nat.card V) := eCard (Fin.rev i)
    let f : Fin (Fintype.card V) → Fin (Nat.card V) := fun j ↦ eCard (Fin.rev j)
    have hfinj : Function.Injective f := eCard.injective.comp Fin.rev_injective
    have hsub : f '' {j : Fin (Fintype.card V) | i < j ∧ G.Adj (ord i) (ord j)} ⊆
        {j₀ : Fin (Nat.card V) | j₀ < i₀ ∧ G.Adj (ord₀ j₀) (ord₀ i₀)} := by
      rintro _ ⟨j, ⟨hij, hadj⟩, rfl⟩
      have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      refine ⟨(Fin.castOrderIso Fintype.card_eq_nat_card).lt_iff_lt.mpr hrev, ?_⟩
      exact hadj.symm
    calc ({j : Fin (Fintype.card V) | i < j ∧ G.Adj (ord i) (ord j)} :
            Set (Fin (Fintype.card V))).ncard
        = (f '' {j : Fin (Fintype.card V) | i < j ∧ G.Adj (ord i) (ord j)}).ncard :=
          (Set.ncard_image_of_injective _ hfinj).symm
      _ ≤ ({j₀ : Fin (Nat.card V) | j₀ < i₀ ∧ G.Adj (ord₀ j₀) (ord₀ i₀)} :
            Set (Fin (Nat.card V))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ k := hord₀ i₀
  have hcardB : Fintype.card {i : Fin (Fintype.card V) // ord i ∈ B} = B.card := by
    let eB : {i : Fin (Fintype.card V) // ord i ∈ B} ≃ {v : V // v ∈ B} :=
      { toFun := fun i ↦ ⟨ord i.val, i.property⟩
        invFun := fun v ↦ ⟨ord.symm v.val, by simp⟩
        left_inv := fun i ↦ Subtype.ext (ord.symm_apply_apply i.val)
        right_inv := fun v ↦ Subtype.ext (ord.apply_symm_apply v.val) }
    rw [Fintype.card_congr eB, Fintype.card_coe]
  calc (d + 1) * (Finset.univ \ B).card
      ≤ Nat.card H.edgeSet := hHlow
    _ ≤ ∑ i : {i : Fin (Fintype.card V) // ord i ∈ B},
          ({j : Fin (Fintype.card V) | i.val < j ∧ G.Adj (ord i.val) (ord j)} :
            Set (Fin (Fintype.card V))).ncard := hHup
    _ ≤ ∑ _i : {i : Fin (Fintype.card V) // ord i ∈ B}, k :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = Fintype.card {i : Fin (Fintype.card V) // ord i ∈ B} * k := by simp
    _ = k * B.card := by rw [hcardB, mul_comm]

/-- **Complementary degeneracy partition for $k$-degenerate graphs**: for `d < k`, every finite
`k`-subgraph-degenerate graph admits a vertex partition `V = X ⊔ Y` where `G.induce X` is
`d`-subgraph-degenerate and `G.induce Y` is `(k - d - 1)`-subgraph-degenerate. -/
theorem exists_partition_isSubgraphDegenerate_sub [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d k : ℕ} (hdk : d < k) (hk : G.IsSubgraphDegenerate k) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
      (G.induce (X : Set V)).IsSubgraphDegenerate d ∧
      (G.induce (Y : Set V)).IsSubgraphDegenerate (k - d - 1) := by
  classical
  obtain ⟨ord₀, hord₀⟩ := hk.isDegenerate
  let eCard : Fin (Fintype.card V) ≃ Fin (Nat.card V) :=
    (Fin.castOrderIso Fintype.card_eq_nat_card).toEquiv
  let ord : Fin (Fintype.card V) ≃ V := eCard.trans ord₀
  have hord : G.IsDegeneracyOrdering k ord := by
    intro i
    have hsub : eCard '' {j : Fin (Fintype.card V) | j < i ∧ G.Adj (ord j) (ord i)} ⊆
        {j₀ : Fin (Nat.card V) | j₀ < eCard i ∧ G.Adj (ord₀ j₀) (ord₀ (eCard i))} := by
      rintro _ ⟨j, ⟨hjlt, hadj⟩, rfl⟩
      exact ⟨(Fin.castOrderIso Fintype.card_eq_nat_card).lt_iff_lt.mpr hjlt, hadj⟩
    calc ({j : Fin (Fintype.card V) | j < i ∧ G.Adj (ord j) (ord i)} :
            Set (Fin (Fintype.card V))).ncard
        = (eCard '' {j : Fin (Fintype.card V) | j < i ∧ G.Adj (ord j) (ord i)}).ncard :=
          (Set.ncard_image_of_injective _ eCard.injective).symm
      _ ≤ ({j₀ : Fin (Nat.card V) | j₀ < eCard i ∧ G.Adj (ord₀ j₀) (ord₀ (eCard i))} :
            Set (Fin (Nat.card V))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ k := hord₀ (eCard i)
  let Bidx : Finset (Fin (Fintype.card V)) := greedyBlueIdxAux G d ord (Fintype.card V)
  let X : Finset V := Bidx.image ord
  let Y : Finset V := Bidxᶜ.image ord
  refine ⟨X, Y, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_iff_ne]
    rintro u hu v hv rfl
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hv
    have hij' : j = i := ord.injective (hji.trans hij.symm)
    exact (Finset.mem_compl.mp hj) (hij' ▸ hi)
  · ext v
    simp only [Finset.mem_univ, iff_true, X, Y]
    by_cases hv : ord.symm v ∈ Bidx
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ord.symm v, hv, ord.apply_symm_apply v⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨ord.symm v, Finset.mem_compl.mpr hv, ord.apply_symm_apply v⟩)
  · exact isSubgraphDegenerate_induce_image_of_filter_card_le ord Bidx fun i hi ↦
      (mem_greedyBlueIdxAux_iff G d ord i).mp hi
  · refine isSubgraphDegenerate_induce_image_of_filter_card_le ord Bidxᶜ fun i hi ↦ ?_
    have hi_not : i ∉ Bidx := Finset.mem_compl.mp hi
    have hlow : d + 1 ≤ (Bidx.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i)).card := by
      have hnot := (mem_greedyBlueIdxAux_iff G d ord i).not.mp hi_not
      change ¬ (Bidx.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i)).card ≤ d at hnot
      omega
    have htot : (Finset.univ.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i)).card ≤ k := by
      rw [← Set.ncard_coe_finset]
      simpa [Finset.coe_filter] using hord i
    have hpart : (Bidx.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i)).card +
        (Bidxᶜ.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i)).card =
        (Finset.univ.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i)).card := by
      rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_compl]
      exact Finset.disjoint_filter_filter disjoint_compl_right
    rw [Nat.sub_sub, Nat.le_sub_iff_add_le hdk]
    omega

/-- **Clow--Kim--Stacho general degeneracy bound**: every finite $k$-subgraph-degenerate graph
satisfies `(d + 1) * Fintype.card V ≤ (k + d + 1) * G.inducedDegenerateNum d`. -/
theorem mul_inducedDegenerateNum_ge_of_isSubgraphDegenerate [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : G.IsSubgraphDegenerate k) (d : ℕ) :
    (d + 1) * Fintype.card V ≤ (k + d + 1) * G.inducedDegenerateNum d := by
  classical
  obtain ⟨X, Y, hdisj, huniv, hX, hXY⟩ := exists_partition_isSubgraphDegenerate_mul_le hk d
  have hcard : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hXle : X.card ≤ G.inducedDegenerateNum d := hX.card_le_inducedDegenerateNum
  calc (d + 1) * Fintype.card V
      = (d + 1) * X.card + (d + 1) * Y.card := by rw [← hcard, mul_add]
    _ ≤ (d + 1) * X.card + k * X.card := add_le_add le_rfl hXY
    _ = (k + d + 1) * X.card := by ring
    _ ≤ (k + d + 1) * G.inducedDegenerateNum d := Nat.mul_le_mul_left _ hXle

/-- **Clow--Kim--Stacho additive bound**: for `d < k`, every finite $k$-subgraph-degenerate graph
satisfies `Fintype.card V ≤ G.inducedDegenerateNum d + G.inducedDegenerateNum (k - d - 1)`. -/
theorem card_le_inducedDegenerateNum_add_of_isSubgraphDegenerate [Fintype V] {G : SimpleGraph V}
    {d k : ℕ} (hdk : d < k) (hk : G.IsSubgraphDegenerate k) :
    Fintype.card V ≤ G.inducedDegenerateNum d + G.inducedDegenerateNum (k - d - 1) := by
  classical
  obtain ⟨X, Y, hdisj, huniv, hX, hY⟩ := exists_partition_isSubgraphDegenerate_sub hdk hk
  have hcard : Fintype.card V = X.card + Y.card := by
    rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hdisj]
  rw [hcard]
  exact Nat.add_le_add hX.card_le_inducedDegenerateNum hY.card_le_inducedDegenerateNum

/-- **Clow--Kim--Stacho sharpened bound under minimum-possible independence number**: for `d < k`,
if `G` is finite and `k`-subgraph-degenerate with `(k + 1) * G.indepNum ≤ Fintype.card V`, then
`(d + 1) * Fintype.card V ≤ (k + 1) * G.inducedDegenerateNum d`. -/
theorem mul_inducedDegenerateNum_ge_of_indepNum_le [Fintype V] {G : SimpleGraph V} {d k : ℕ}
    (hdk : d < k) (hk : G.IsSubgraphDegenerate k) (hind : (k + 1) * G.indepNum ≤ Fintype.card V) :
    (d + 1) * Fintype.card V ≤ (k + 1) * G.inducedDegenerateNum d := by
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_isSubgraphDegenerate_induce_card_eq (k - d - 1)
  have hS_indep : (G.induce (S : Set V)).indepNum ≤ G.indepNum := by
    rw [← inducedDegenerateNum_zero_eq_indepNum, ← inducedDegenerateNum_zero_eq_indepNum]
    exact G.inducedDegenerateNum_induce_le (S : Set V) 0
  have hS_card : G.inducedDegenerateNum (k - d - 1) ≤ (k - d) * G.indepNum := by
    have hle := hS.card_le_add_one_mul_indepNum
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hScard,
      show k - d - 1 + 1 = k - d by omega] at hle
    exact hle.trans (Nat.mul_le_mul_left _ hS_indep)
  have hadd := card_le_inducedDegenerateNum_add_of_isSubgraphDegenerate hdk hk
  have hlower : (d + 1) * G.indepNum ≤ G.inducedDegenerateNum d := by
    have hstep : (k + 1) * G.indepNum ≤ G.inducedDegenerateNum d + (k - d) * G.indepNum :=
      hind.trans (hadd.trans (add_le_add le_rfl hS_card))
    have hsplit : (k + 1) * G.indepNum = (d + 1) * G.indepNum + (k - d) * G.indepNum := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  calc (d + 1) * Fintype.card V
      ≤ (d + 1) * ((k + 1) * G.indepNum) :=
        Nat.mul_le_mul_left _ hk.card_le_add_one_mul_indepNum
    _ = (k + 1) * ((d + 1) * G.indepNum) := by ring
    _ ≤ (k + 1) * G.inducedDegenerateNum d := Nat.mul_le_mul_left _ hlower

end GreedyPartitionAndClowKimStacho

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Sharpness -/

section Witnesses

private lemma fin_four_indepNum_le_two_of_adj {G : SimpleGraph (Fin 4)}
    (h01 : G.Adj 0 1) (h23 : G.Adj 2 3) : G.indepNum ≤ 2 := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  have hpair : ∀ {a b : Fin 4}, G.Adj a b → (S ∩ {a, b}).card ≤ 1 := fun {a b} hab ↦
    Finset.card_le_one.mpr fun x hx y hy ↦ by
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
      by_contra hne
      rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
      · exact hne rfl
      · exact hS.isIndepSet hx.1 hy.1 hne hab
      · exact hS.isIndepSet hx.1 hy.1 hne hab.symm
      · exact hne rfl
  have hcov : S ⊆ S ∩ {0, 1} ∪ S ∩ {2, 3} := fun x hx ↦ by
    fin_cases x <;>
      first
      | exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
      | exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
  calc S.card ≤ (S ∩ {0, 1} ∪ S ∩ {2, 3}).card := Finset.card_le_card hcov
    _ ≤ (S ∩ {0, 1}).card + (S ∩ {2, 3}).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (hpair h01) (hpair h23)

/-- Complete graph witness `completeGraph (Fin 4)` (`K₄`): `a_d(K₄) = d + 1` for `0 ≤ d ≤ 3`. -/
theorem inducedDegenerateNum_witness_completeGraph_fin_four :
    (completeGraph (Fin 4)).inducedDegenerateNum 0 = 1 ∧
    (completeGraph (Fin 4)).inducedDegenerateNum 1 = 2 ∧
    (completeGraph (Fin 4)).inducedDegenerateNum 2 = 3 ∧
    (completeGraph (Fin 4)).inducedDegenerateNum 3 = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [completeGraph]

/-- Sharpness witness on `K₄`: the balanced Clow--Kim--Stacho inequality at `k = 3, d = 1` and
the `a₁ + fvs = |V|` complementarity identity are both tight on `completeGraph (Fin 4)`. -/
theorem completeGraph_fin_four_tightness :
    2 * Fintype.card (Fin 4) = (3 + 1) * (completeGraph (Fin 4)).inducedDegenerateNum 1 ∧
    ((completeGraph (Fin 4)).inducedDegenerateNum 1 : ℕ∞) +
      (completeGraph (Fin 4)).feedbackVertexNum = Fintype.card (Fin 4) := by
  have ha1 : (completeGraph (Fin 4)).inducedDegenerateNum 1 = 2 :=
    inducedDegenerateNum_witness_completeGraph_fin_four.2.1
  exact ⟨by rw [ha1]; decide,
    (completeGraph (Fin 4)).inducedDegenerateNum_one_add_feedbackVertexNum⟩

/-- Path graph witness `pathGraph 4` (`P₄`): `a₀(P₄) = 2` and `a₁(P₄) = 4`. -/
theorem inducedDegenerateNum_witness_pathGraph_four :
    (pathGraph 4).inducedDegenerateNum 0 = 2 ∧
    (pathGraph 4).inducedDegenerateNum 1 = 4 := by
  refine ⟨?_, ?_⟩
  · rw [inducedDegenerateNum_zero_eq_indepNum]
    refine le_antisymm (fin_four_indepNum_le_two_of_adj (by simp [pathGraph_adj])
      (by simp [pathGraph_adj])) ?_
    have hind : (pathGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [pathGraph_adj] at hab ⊢
    simpa using hind.card_le_indepNum
  · simpa using (isAcyclic_pathGraph 4).isSubgraphDegenerate_one.inducedDegenerateNum_eq_card

/-- Cycle graph witness `cycleGraph 4` (`C₄`): `a₀(C₄) = 2`, `a₁(C₄) = 3`, `a₂(C₄) = 4`, and `C₄`
is not `1`-subgraph-degenerate. -/
theorem inducedDegenerateNum_witness_cycleGraph_four :
    (cycleGraph 4).inducedDegenerateNum 0 = 2 ∧
    (cycleGraph 4).inducedDegenerateNum 1 = 3 ∧
    (cycleGraph 4).inducedDegenerateNum 2 = 4 ∧
    ¬ (cycleGraph 4).IsSubgraphDegenerate 1 := by
  have ha1 : (cycleGraph 4).inducedDegenerateNum 1 = 3 := by
    have hadd := (cycleGraph 4).inducedDegenerateNum_one_add_feedbackVertexNum
    rw [feedbackVertexNum_cycleGraph_four] at hadd
    norm_cast at hadd
    simp only [Fintype.card_fin] at hadd
    omega
  have ha2 : (cycleGraph 4).inducedDegenerateNum 2 = 4 := by
    have hreg : (cycleGraph 4).IsRegularOfDegree 2 :=
      fun v ↦ cycleGraph_degree_three_le (n := 1) (v := v)
    have hdeg2 : (cycleGraph 4).IsSubgraphDegenerate 2 :=
      (cycleGraph 4).isSubgraphDegenerate_maxDegree.mono hreg.maxDegree_eq.le
    simpa using hdeg2.inducedDegenerateNum_eq_card
  refine ⟨?_, ha1, ha2, fun h1 ↦ ?_⟩
  · rw [inducedDegenerateNum_zero_eq_indepNum]
    refine le_antisymm (fin_four_indepNum_le_two_of_adj (by decide) (by decide)) ?_
    have hind : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> revert hab <;> decide
    simpa using hind.card_le_indepNum
  · have h4 := h1.inducedDegenerateNum_eq_card
    simp only [Fintype.card_fin] at h4
    omega

/-- Disjoint-sum witness on `Fin 4`: `a₁(K₄ ⊕g P₄) = 6`. -/
theorem inducedDegenerateNum_sum_witness_fin_four :
    ((completeGraph (Fin 4)) ⊕g (pathGraph 4)).inducedDegenerateNum 1 = 6 := by
  rw [inducedDegenerateNum_sum,
    inducedDegenerateNum_witness_completeGraph_fin_four.2.1,
    inducedDegenerateNum_witness_pathGraph_four.2]

end Witnesses

end SimpleGraph
