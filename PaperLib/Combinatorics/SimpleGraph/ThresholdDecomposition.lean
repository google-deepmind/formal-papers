module

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.Split

import PaperLib.Combinatorics.SimpleGraph.VertexCritical

/-!
# Chvátal–Hammer Characterizations and Bag Decompositions of Threshold Graphs

Reusable Layer-3 simple-graph theory for threshold graphs (`SimpleGraph.IsThresholdGraph`),
establishing `{P₄, C₄, 2K₂}`-freeness, finite complementation and `⊕g ⊥` / `join ⊤` closure, the
extreme-vertex dichotomy, creation-sequence graphs (`SimpleGraph.thresholdSeqGraph`), alternating
bag threshold graphs (`SimpleGraph.thresholdBagGraph`), the five-way Chvátal–Hammer equivalence,
exact connectedness criteria, and minimal `4`-vertex separation and realization witnesses.

## Main declarations

* `SimpleGraph.not_isThresholdGraph_twoK2Graph`, `SimpleGraph.IsThresholdGraph.isCograph`,
  `SimpleGraph.IsThresholdGraph.isSplit`, `SimpleGraph.isThresholdGraph_compl_iff`,
  `SimpleGraph.isThresholdGraph_sum_bot_iff`, `SimpleGraph.isThresholdGraph_join_top_iff`,
  `SimpleGraph.exists_isolated_or_universal_of_free`
* `SimpleGraph.thresholdSeqGraph`, `SimpleGraph.thresholdSeqGraph_eq_weightedThresholdGraph`,
  `SimpleGraph.compl_thresholdSeqGraph`, `SimpleGraph.thresholdBagType`,
  `SimpleGraph.thresholdBagGraph`, `SimpleGraph.compl_thresholdBagGraph`,
  `SimpleGraph.thresholdBagGraphSuccIsoSumBot`, `SimpleGraph.thresholdBagGraphSuccIsoJoinTop`,
  `SimpleGraph.isThresholdGraph_thresholdBagGraph`
* `SimpleGraph.tfae_isThresholdGraph`, `SimpleGraph.isThresholdGraph_iff_forbidden`,
  `SimpleGraph.IsThresholdGraph.exists_iso_thresholdSeqGraph`,
  `SimpleGraph.IsThresholdGraph.exists_iso_thresholdBagGraph`,
  `SimpleGraph.IsThresholdGraph.exists_pos_iso_thresholdBagGraph`,
  `SimpleGraph.connected_thresholdBagGraph_iff`,
  `SimpleGraph.connected_thresholdBagGraph_false_iff`,
  `SimpleGraph.connected_thresholdBagGraph_true_iff`,
  `SimpleGraph.isCograph_and_c4Free_not_isThresholdGraph_twoK2Graph`,
  `SimpleGraph.diamondGraphIsoThresholdSeqGraph`, `SimpleGraph.diamondGraphIsoThresholdBagGraph`

## References

* Luiz Emilio Allem, Carlos Hoppen, João Lazzarin, Lucas Siviero Sibemberg, Fernando Colman
  Tura, *The minimum number of distinct eigenvalues of a threshold graph is at most $4$*,
  arXiv:2505.13024 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section ForbiddenAndClosure
variable {V W : Type*} {G : SimpleGraph V}

/-- The `4`-vertex disjoint-edge graph `twoK2Graph` is not a threshold graph. -/
theorem not_isThresholdGraph_twoK2Graph : ¬ twoK2Graph.IsThresholdGraph := by
  intro hG; obtain ⟨w, t, h⟩ := isThresholdGraph_iff.mp hG
  have hL : t < w (.inl 0) + w (.inl 1) :=
    (weightedThresholdGraph_adj.mp (h ▸ (by decide : twoK2Graph.Adj (.inl 0) (.inl 1)))).2
  have hR : t < w (.inr 0) + w (.inr 1) :=
    (weightedThresholdGraph_adj.mp (h ▸ (by decide : twoK2Graph.Adj (.inr 0) (.inr 1)))).2
  have h00 : ¬ (t < w (.inl 0) + w (.inr 0)) := fun hlt ↦
    not_twoK2Graph_adj_inl_inr 0 0 (h.symm ▸ ⟨by decide, hlt⟩)
  have h11 : ¬ (t < w (.inl 1) + w (.inr 1)) := fun hlt ↦
    not_twoK2Graph_adj_inl_inr 1 1 (h.symm ▸ ⟨by decide, hlt⟩)
  linarith

/-- No threshold graph on an arbitrary vertex type contains `pathGraph 4` as an induced subgraph. -/
theorem IsThresholdGraph.isEmpty_pathGraph_four_embedding (hG : G.IsThresholdGraph) :
    IsEmpty (pathGraph 4 ↪g G) :=
  ⟨fun f ↦ not_isThresholdGraph_pathGraph_four (f.isThresholdGraph hG)⟩

/-- No threshold graph on an arbitrary vertex type contains `cycleGraph 4` as an induced subgraph.
-/
theorem IsThresholdGraph.isEmpty_cycleGraph_four_embedding (hG : G.IsThresholdGraph) :
    IsEmpty (cycleGraph 4 ↪g G) :=
  ⟨fun f ↦ not_isThresholdGraph_cycleGraph_four (f.isThresholdGraph hG)⟩

/-- No threshold graph on an arbitrary vertex type contains `twoK2Graph` as an induced subgraph. -/
theorem IsThresholdGraph.isEmpty_twoK2Graph_embedding (hG : G.IsThresholdGraph) :
    IsEmpty (twoK2Graph ↪g G) :=
  ⟨fun f ↦ not_isThresholdGraph_twoK2Graph (f.isThresholdGraph hG)⟩

/-- Every threshold graph on an arbitrary (possibly infinite) vertex type is a cograph (`P₄`-free).
-/
theorem IsThresholdGraph.isCograph (hG : G.IsThresholdGraph) : G.IsCograph :=
  isCograph_iff.mpr hG.isEmpty_pathGraph_four_embedding

/-- Every threshold graph on an arbitrary (possibly infinite) vertex type is a split graph. -/
theorem IsThresholdGraph.isSplit (hG : G.IsThresholdGraph) : G.IsSplit := by
  obtain ⟨w, t, rfl⟩ := isThresholdGraph_iff.mp hG
  refine isSplit_iff_exists_isClique_isIndepSet_compl.mpr ⟨{v | t / 2 < w v}, ?_, ?_⟩
  · intro u hu v hv hne
    have hu' : t / 2 < w u := hu; have hv' : t / 2 < w v := hv; exact ⟨hne, by linarith⟩
  · intro u hu v hv _ hadj
    have hu' : ¬ (t / 2 < w u) := hu; have hv' : ¬ (t / 2 < w v) := hv; linarith [hadj.2]

/-- On a finite vertex type, the complement `Gᶜ` of a threshold graph `G` is a threshold graph. -/
theorem IsThresholdGraph.compl [Finite V] (hG : G.IsThresholdGraph) : Gᶜ.IsThresholdGraph := by
  cases nonempty_fintype V; obtain ⟨w, t, rfl⟩ := isThresholdGraph_iff.mp hG
  let S : Finset ℝ :=
    ((Finset.univ ×ˢ Finset.univ).image fun p : V × V ↦ w p.1 + w p.2).filter (t < ·)
  by_cases hS : S.Nonempty
  · let m : ℝ := S.min' hS
    have htm : t < m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine isThresholdGraph_iff.mpr ⟨fun v ↦ -w v, -(t + m) / 2, ?_⟩
    ext u v; simp only [compl_adj, weightedThresholdGraph_adj]
    refine and_congr_right fun hne ↦ ⟨fun hnadj ↦ ?_, fun hlt htlt ↦ ?_⟩
    · have hnlt : ¬ (t < w u + w v) := fun h ↦ hnadj ⟨hne, h⟩; linarith
    · have hm_le : m ≤ w u + w v := Finset.min'_le S _
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u, v), by simp, rfl⟩, htlt.2⟩)
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hbot : weightedThresholdGraph w t = ⊥ := by
      ext u v; simp only [weightedThresholdGraph_adj, bot_adj, iff_false, not_and]; intro _ htlt
      have hmem : w u + w v ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u, v), by simp, rfl⟩, htlt⟩
      rw [hS] at hmem; exact Finset.notMem_empty _ hmem
    rw [hbot, compl_bot]; exact isThresholdGraph_top

/-- On a finite vertex type, `Gᶜ` is a threshold graph if and only if `G` is a threshold graph. -/
@[simp] theorem isThresholdGraph_compl_iff [Finite V] :
    Gᶜ.IsThresholdGraph ↔ G.IsThresholdGraph :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsThresholdGraph.compl⟩

/-- Adjoining an arbitrary edgeless summand `⊥ : SimpleGraph W` to a finite threshold graph `G`
preserves the threshold property. -/
theorem IsThresholdGraph.sum_bot [Finite V] (hG : G.IsThresholdGraph) (W : Type*) :
    (G ⊕g (⊥ : SimpleGraph W)).IsThresholdGraph := by
  cases nonempty_fintype V; obtain ⟨w, t, rfl⟩ := isThresholdGraph_iff.mp hG
  let B : ℝ := ∑ x : V, |w x|
  let w₀ : ℝ := min (t - B) (t / 2)
  have hw_le (u : V) : w u ≤ B := (le_abs_self (w u)).trans
    (Finset.single_le_sum (fun x _ ↦ abs_nonneg (w x)) (Finset.mem_univ u))
  have hw₀1 : w₀ ≤ t - B := min_le_left _ _; have hw₀2 : w₀ ≤ t / 2 := min_le_right _ _
  refine isThresholdGraph_iff.mpr ⟨Sum.elim w (fun _ ↦ w₀), t, ?_⟩
  ext (u | y₁) (v | y₂)
  · simp [weightedThresholdGraph_adj]
  · simp only [not_adj_sum_inl_inr, weightedThresholdGraph_adj, Sum.elim_inl, Sum.elim_inr,
      false_iff, not_and]; intro _; have := hw_le u; linarith
  · have hnot : ¬ (weightedThresholdGraph w t ⊕g (⊥ : SimpleGraph W)).Adj (.inr y₁) (.inl v) :=
      fun h ↦ not_adj_sum_inl_inr v y₁ h.symm
    simp only [hnot, weightedThresholdGraph_adj, Sum.elim_inr, Sum.elim_inl, false_iff, not_and]
    intro _; have := hw_le v; linarith
  · simp only [sum_adj_inr, bot_adj, weightedThresholdGraph_adj, Sum.elim_inr, false_iff,
      not_and]; intro _; linarith

/-- For finite `V` and arbitrary `W`, `G ⊕g (⊥ : SimpleGraph W)` is threshold iff `G` is threshold.
-/
@[simp] theorem isThresholdGraph_sum_bot_iff [Finite V] :
    (G ⊕g (⊥ : SimpleGraph W)).IsThresholdGraph ↔ G.IsThresholdGraph :=
  ⟨Embedding.sumInl.isThresholdGraph, fun hG ↦ hG.sum_bot W⟩

/-- Joining an arbitrary complete graph `⊤ : SimpleGraph W` to a finite threshold graph `G`
preserves the threshold property. -/
theorem IsThresholdGraph.join_top [Finite V] (hG : G.IsThresholdGraph) (W : Type*) :
    (G.join (⊤ : SimpleGraph W)).IsThresholdGraph := by
  cases nonempty_fintype V; obtain ⟨w, t, rfl⟩ := isThresholdGraph_iff.mp hG
  let B : ℝ := ∑ x : V, |w x|
  let w₁ : ℝ := max (t + B + 1) (t / 2 + 1)
  have hw_ge (u : V) : -B ≤ w u := (neg_le_neg (Finset.single_le_sum (fun x _ ↦ abs_nonneg (w x))
    (Finset.mem_univ u))).trans (neg_abs_le (w u))
  have hw₁1 : t + B + 1 ≤ w₁ := le_max_left _ _; have hw₁2 : t / 2 + 1 ≤ w₁ := le_max_right _ _
  refine isThresholdGraph_iff.mpr ⟨Sum.elim w (fun _ ↦ w₁), t, ?_⟩
  ext (u | y₁) (v | y₂)
  · simp [weightedThresholdGraph_adj]
  · simp only [join_adj_inl_inr, weightedThresholdGraph_adj, ne_eq, reduceCtorEq,
      not_false_eq_true, Sum.elim_inl, Sum.elim_inr, true_and, true_iff]
    have := hw_ge u; linarith
  · simp only [join_adj_inr_inl, weightedThresholdGraph_adj, ne_eq, reduceCtorEq,
      not_false_eq_true, Sum.elim_inr, Sum.elim_inl, true_and, true_iff]
    have := hw_ge v; linarith
  · simp only [join_adj_inr, top_adj, weightedThresholdGraph_adj, ne_eq, Sum.inr.injEq,
      Sum.elim_inr]; exact (and_iff_left_iff_imp.mpr fun _ ↦ by linarith).symm

/-- For finite `V` and arbitrary `W`, `G.join (⊤ : SimpleGraph W)` is threshold iff `G` is
threshold. -/
@[simp] theorem isThresholdGraph_join_top_iff [Finite V] :
    (G.join (⊤ : SimpleGraph W)).IsThresholdGraph ↔ G.IsThresholdGraph :=
  ⟨Embedding.joinInl.isThresholdGraph, fun hG ↦ hG.join_top W⟩

end ForbiddenAndClosure

section ExtremeVertex

/-- **Extreme-vertex dichotomy**: every nonempty finite `{P₄, C₄, 2K₂}`-free simple graph possesses
either an isolated vertex or a universal (dominating) vertex. -/
theorem exists_isolated_or_universal_of_free {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hP4 : IsEmpty (pathGraph 4 ↪g G)) (hC4 : IsEmpty (cycleGraph 4 ↪g G))
    (h2K2 : IsEmpty (twoK2Graph ↪g G)) :
    (∃ v : V, ∀ u : V, ¬ G.Adj v u) ∨ (∃ v : V, ∀ u : V, u ≠ v → G.Adj v u) := by
  cases nonempty_fintype V; classical
  by_cases hiso : ∃ v : V, ∀ u : V, ¬ G.Adj v u
  · exact .inl hiso
  · right; push Not at hiso
    let N (x : V) : Finset V := Finset.univ.filter (G.Adj x)
    obtain ⟨v, -, hv_max⟩ :=
      Finset.exists_max_image Finset.univ (fun x ↦ (N x).card) Finset.univ_nonempty
    refine ⟨v, fun u huv ↦ ?_⟩; by_contra hn_vu
    obtain ⟨w, hadj_uw⟩ := hiso u
    have hdeg_le : (N w).card ≤ (N v).card := hv_max w (Finset.mem_univ w)
    have hnot_sub : ¬ (N v \ {w} ⊆ N w) := fun hsub ↦ by
      have hu_Nw : u ∈ N w := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj_uw.symm⟩
      have hu_not_Nv : u ∉ N v := fun h ↦ hn_vu (Finset.mem_filter.mp h).2
      by_cases hvw : G.Adj v w
      · have hw_Nv : w ∈ N v := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩
        have hv_Nw : v ∈ N w := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvw.symm⟩
        have hv_not : v ∉ N v \ {w} := fun h ↦
          G.loopless.irrefl v (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
        have hu_not : u ∉ insert v (N v \ {w}) := by
          simp only [Finset.mem_insert, Finset.mem_sdiff, not_or, not_and]
          exact ⟨huv, fun h _ ↦ hu_not_Nv h⟩
        have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨hu_Nw, Finset.insert_subset_iff.mpr ⟨hv_Nw, hsub⟩⟩)
        rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not,
          Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hw_Nv] at hcard
        have hpos : 1 ≤ (N v).card := Finset.card_pos.mpr ⟨w, hw_Nv⟩; omega
      · have hw_not_Nv : w ∉ N v := fun h ↦ hvw (Finset.mem_filter.mp h).2
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hw_not_Nv] at hsub
        have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hu_Nw, hsub⟩)
        rw [Finset.card_insert_of_notMem hu_not_Nv] at hcard; omega
    obtain ⟨z, hz_in, hz_out⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨hz_Nv, hz_ne_w⟩ := Finset.mem_sdiff.mp hz_in
    have hadj_vz : G.Adj v z := (Finset.mem_filter.mp hz_Nv).2
    have hzw_ne : z ≠ w := Finset.notMem_singleton.mp hz_ne_w
    have hn_zw : ¬ G.Adj z w :=
      fun h ↦ hz_out (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h.symm⟩)
    by_cases hvw : G.Adj v w <;> by_cases hzu : G.Adj z u
    · have h2K2c : IsEmpty (twoK2Graph ↪g Gᶜ) := by
        rwa [isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl, compl_compl]
      exact h2K2c.false (twoK2GraphEmbedding (G := Gᶜ) ⟨huv.symm, hn_vu⟩ ⟨hzw_ne, hn_zw⟩
        (fun h ↦ h.2 hadj_vz) (fun h ↦ h.2 hvw) (fun h ↦ h.2 hzu.symm) (fun h ↦ h.2 hadj_uw))
    · exact (isCograph_iff_forall_four.mp (isCograph_iff.mpr hP4)) z v w u
        ⟨hadj_vz.symm, hvw, hadj_uw.symm, hn_zw, hzu, hn_vu⟩
    · exact (isCograph_iff_forall_four.mp (isCograph_iff.mpr hP4)) v z u w
        ⟨hadj_vz, hzu, hadj_uw, hn_vu, hvw, hn_zw⟩
    · exact h2K2.false (twoK2GraphEmbedding hadj_vz hadj_uw hn_vu hvw hzu hn_zw)

end ExtremeVertex

section CreationSequenceAndBags

/-- The creation-sequence threshold graph on `Fin n` associated to `b : Fin n → Bool`: distinct
vertices `u ≠ v` are adjacent if and only if `b (max u v) = true`. -/
@[expose] def thresholdSeqGraph {n : ℕ} (b : Fin n → Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ b (max u v) = true
  symm := ⟨fun u v h ↦ ⟨h.1.symm, max_comm u v ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.thresholdSeqGraph`. -/
instance instDecidableRelThresholdSeqGraphAdj {n : ℕ} (b : Fin n → Bool) :
    DecidableRel (thresholdSeqGraph b).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ b (max u v) = true))

/-- Definitional expansion of `SimpleGraph.thresholdSeqGraph`. -/
lemma thresholdSeqGraph_def {n : ℕ} (b : Fin n → Bool) :
    thresholdSeqGraph b =
      { Adj := fun u v ↦ u ≠ v ∧ b (max u v) = true
        symm := ⟨fun u v h ↦ ⟨h.1.symm, max_comm u v ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.thresholdSeqGraph`. -/
@[simp, grind =] theorem thresholdSeqGraph_adj {n : ℕ} {b : Fin n → Bool} {u v : Fin n} :
    (thresholdSeqGraph b).Adj u v ↔ u ≠ v ∧ b (max u v) = true := Iff.rfl

/-- For `u < v` in `Fin n`, `u` and `v` are adjacent in `thresholdSeqGraph b` iff `b v = true`. -/
theorem thresholdSeqGraph_adj_of_lt {n : ℕ} {b : Fin n → Bool} {u v : Fin n} (huv : u < v) :
    (thresholdSeqGraph b).Adj u v ↔ b v = true := by
  rw [thresholdSeqGraph_adj, max_eq_right huv.le, and_iff_right huv.ne]

/-- `thresholdSeqGraph b` depends only on `b i` at positive indices `0 < i.val`. -/
theorem thresholdSeqGraph_congr_of_pos {n : ℕ} {b₁ b₂ : Fin n → Bool}
    (h : ∀ i : Fin n, 0 < i.val → b₁ i = b₂ i) :
    thresholdSeqGraph b₁ = thresholdSeqGraph b₂ := by
  ext u v; simp only [thresholdSeqGraph_adj]; refine and_congr_right fun hne ↦ ?_
  have hpos : 0 < (max u v).val := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le]; exact Nat.lt_of_le_of_lt (Nat.zero_le u.val) hlt
    · rw [max_eq_left hgt.le]; exact Nat.lt_of_le_of_lt (Nat.zero_le v.val) hgt
  rw [h _ hpos]

/-- Updating `b` at index `⟨0, hn⟩` leaves `thresholdSeqGraph b` unchanged. -/
@[simp] theorem thresholdSeqGraph_update_zero {n : ℕ} (hn : 0 < n) (b : Fin n → Bool) (c : Bool) :
    thresholdSeqGraph (Function.update b ⟨0, hn⟩ c) = thresholdSeqGraph b :=
  thresholdSeqGraph_congr_of_pos fun _ hi ↦ Function.update_of_ne (Fin.ne_of_gt hi) c b

/-- Explicit exponential real-weight realization of `thresholdSeqGraph b` with weights `± 2 ^ i`
and threshold `0`. -/
theorem thresholdSeqGraph_eq_weightedThresholdGraph {n : ℕ} (b : Fin n → Bool) :
    thresholdSeqGraph b = weightedThresholdGraph
      (fun i : Fin n ↦ if b i then (2 : ℝ) ^ i.val else -((2 : ℝ) ^ i.val)) 0 := by
  ext u v; simp only [thresholdSeqGraph_adj, weightedThresholdGraph_adj]
  refine and_congr_right fun hne ↦ ?_
  wlog huv : u < v generalizing u v
  · rw [max_comm, add_comm]; exact this v u hne.symm ((lt_or_gt_of_ne hne).resolve_left huv)
  rw [max_eq_right huv.le]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ u.val := pow_pos (by norm_num) u.val
  have hpow : (2 : ℝ) ^ u.val < (2 : ℝ) ^ v.val := pow_lt_pow_right₀ (by norm_num) huv
  cases b v <;> cases b u <;> simp <;> linarith

/-- Every creation-sequence graph `thresholdSeqGraph b` is a threshold graph. -/
@[simp] theorem isThresholdGraph_thresholdSeqGraph {n : ℕ} (b : Fin n → Bool) :
    (thresholdSeqGraph b).IsThresholdGraph := by
  rw [thresholdSeqGraph_eq_weightedThresholdGraph]
  exact isThresholdGraph_weightedThresholdGraph _ _

/-- Complementation of `thresholdSeqGraph b` negates every bit of `b`. -/
theorem compl_thresholdSeqGraph {n : ℕ} (b : Fin n → Bool) :
    (thresholdSeqGraph b)ᶜ = thresholdSeqGraph (fun i ↦ !b i) := by
  ext u v; simp only [compl_adj, thresholdSeqGraph_adj]
  exact and_congr_right fun hne ↦ by simp [hne]

/-- Alternating bag-type parity at `0`-indexed bag `i : ℕ`: `true` encodes a clique-join (`⊗`) bag
and `false` encodes an independent-union (`∪`) bag, starting with `startJoin` at `i = 0`. -/
@[expose] def thresholdBagType (startJoin : Bool) (i : ℕ) : Bool :=
  if i % 2 = 0 then startJoin else !startJoin

/-- Definitional expansion of `SimpleGraph.thresholdBagType`. -/
lemma thresholdBagType_def (startJoin : Bool) (i : ℕ) :
    thresholdBagType startJoin i = (if i % 2 = 0 then startJoin else !startJoin) := rfl

/-- At bag index `0`, `thresholdBagType startJoin 0` equals `startJoin`. -/
@[simp] theorem thresholdBagType_zero (startJoin : Bool) :
    thresholdBagType startJoin 0 = startJoin := rfl

/-- When `startJoin = false`, bag `i` is a join bag (`true`) if and only if `i % 2 = 1`. -/
@[simp] theorem thresholdBagType_false_eq_true_iff {i : ℕ} :
    thresholdBagType false i = true ↔ i % 2 = 1 := by
  rw [thresholdBagType_def]; rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

/-- When `startJoin = true`, bag `i` is a join bag (`true`) if and only if `i % 2 = 0`. -/
@[simp] theorem thresholdBagType_true_eq_true_iff {i : ℕ} :
    thresholdBagType true i = true ↔ i % 2 = 0 := by
  rw [thresholdBagType_def]; rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

/-- Advancing from bag `i` to bag `i + 1` flips `thresholdBagType`. -/
theorem thresholdBagType_succ (startJoin : Bool) (i : ℕ) :
    thresholdBagType startJoin (i + 1) = !thresholdBagType startJoin i := by
  rw [thresholdBagType_def, thresholdBagType_def]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have h1 : (i + 1) % 2 = 1 := by omega
    cases startJoin <;> simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    cases startJoin <;> simp [h, h1]

/-- Negating `thresholdBagType startJoin i` flips the initial flag `startJoin`. -/
theorem not_thresholdBagType (startJoin : Bool) (i : ℕ) :
    (!thresholdBagType startJoin i) = thresholdBagType (!startJoin) i := by
  rw [thresholdBagType_def, thresholdBagType_def]; by_cases h : i % 2 = 0 <;> simp [h]

/-- The alternating bag threshold graph on `Σ i : Fin r, Fin (a i)` with initial bag flag
`startJoin : Bool` and bag sizes `a : Fin r → ℕ`. -/
@[expose] def thresholdBagGraph {r : ℕ} (startJoin : Bool) (a : Fin r → ℕ) :
    SimpleGraph (Σ i : Fin r, Fin (a i)) where
  Adj u v := u ≠ v ∧ thresholdBagType startJoin (max u.1 v.1).val = true
  symm := ⟨fun u v h ↦ ⟨h.1.symm, max_comm u.1 v.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.thresholdBagGraph`. -/
instance instDecidableRelThresholdBagGraphAdj {r : ℕ} (startJoin : Bool) (a : Fin r → ℕ) :
    DecidableRel (thresholdBagGraph startJoin a).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ thresholdBagType startJoin (max u.1 v.1).val = true))

/-- Definitional expansion of `SimpleGraph.thresholdBagGraph`. -/
lemma thresholdBagGraph_def {r : ℕ} (startJoin : Bool) (a : Fin r → ℕ) :
    thresholdBagGraph startJoin a =
      { Adj := fun u v ↦ u ≠ v ∧ thresholdBagType startJoin (max u.1 v.1).val = true
        symm := ⟨fun u v h ↦ ⟨h.1.symm, max_comm u.1 v.1 ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.thresholdBagGraph`. -/
@[simp, grind =] theorem thresholdBagGraph_adj {r : ℕ} {startJoin : Bool} {a : Fin r → ℕ}
    {u v : Σ i : Fin r, Fin (a i)} :
    (thresholdBagGraph startJoin a).Adj u v ↔
      u ≠ v ∧ thresholdBagType startJoin (max u.1 v.1).val = true := Iff.rfl

/-- Intra-bag adjacency in `thresholdBagGraph startJoin a`. -/
theorem thresholdBagGraph_adj_same {r : ℕ} {startJoin : Bool} {a : Fin r → ℕ} {i : Fin r}
    {x y : Fin (a i)} :
    (thresholdBagGraph startJoin a).Adj ⟨i, x⟩ ⟨i, y⟩ ↔
      x ≠ y ∧ thresholdBagType startJoin i.val = true := by simp

/-- Inter-bag adjacency in `thresholdBagGraph startJoin a` for `i < j`. -/
theorem thresholdBagGraph_adj_of_lt {r : ℕ} {startJoin : Bool} {a : Fin r → ℕ} {i j : Fin r}
    {x : Fin (a i)} {y : Fin (a j)} (hij : i < j) :
    (thresholdBagGraph startJoin a).Adj ⟨i, x⟩ ⟨j, y⟩ ↔
      thresholdBagType startJoin j.val = true := by
  have hne : (⟨i, x⟩ : Σ k : Fin r, Fin (a k)) ≠ ⟨j, y⟩ := fun h ↦ hij.ne (congrArg Sigma.fst h)
  rw [thresholdBagGraph_adj, max_eq_right hij.le, and_iff_right hne]

/-- Complementation of `thresholdBagGraph startJoin a` flips `startJoin` and preserves `a`. -/
theorem compl_thresholdBagGraph {r : ℕ} (startJoin : Bool) (a : Fin r → ℕ) :
    (thresholdBagGraph startJoin a)ᶜ = thresholdBagGraph (!startJoin) a := by
  ext u v; simp only [compl_adj, thresholdBagGraph_adj, ← not_thresholdBagType]
  exact and_congr_right fun hne ↦ by simp [hne]

/-- Canonical equivalence splitting `Σ i : Fin (r + 1), Fin (a i)` into the first `r` bags and the
last bag `Fin (a (Fin.last r))`. -/
@[expose] def thresholdBagSuccEquiv {r : ℕ} (a : Fin (r + 1) → ℕ) :
    (Σ i : Fin (r + 1), Fin (a i)) ≃
      (Σ i : Fin r, Fin ((a ∘ Fin.castSucc) i)) ⊕ Fin (a (Fin.last r)) where
  toFun u := Fin.lastCases (motive := fun i ↦ Fin (a i) → _)
    (fun x ↦ .inr x) (fun j x ↦ .inl ⟨j, x⟩) u.1 u.2
  invFun | .inl ⟨j, x⟩ => ⟨j.castSucc, x⟩ | .inr x => ⟨Fin.last r, x⟩
  left_inv := by rintro ⟨i, x⟩; revert x; exact Fin.lastCases (by simp) (fun _ _ ↦ by simp) i
  right_inv := by rintro (⟨j, x⟩ | x) <;> simp

@[simp, grind =] theorem thresholdBagSuccEquiv_apply_castSucc {r : ℕ} (a : Fin (r + 1) → ℕ)
    (i : Fin r) (x : Fin (a i.castSucc)) :
    thresholdBagSuccEquiv a ⟨i.castSucc, x⟩ = .inl ⟨i, x⟩ := by
  simp [thresholdBagSuccEquiv]

@[simp, grind =] theorem thresholdBagSuccEquiv_apply_last {r : ℕ} (a : Fin (r + 1) → ℕ)
    (x : Fin (a (Fin.last r))) :
    thresholdBagSuccEquiv a ⟨Fin.last r, x⟩ = .inr x := by
  simp [thresholdBagSuccEquiv]

@[simp, grind =] theorem thresholdBagSuccEquiv_symm_inl {r : ℕ} (a : Fin (r + 1) → ℕ)
    (u : Σ i : Fin r, Fin ((a ∘ Fin.castSucc) i)) :
    (thresholdBagSuccEquiv a).symm (.inl u) = ⟨u.1.castSucc, u.2⟩ := rfl

@[simp, grind =] theorem thresholdBagSuccEquiv_symm_inr {r : ℕ} (a : Fin (r + 1) → ℕ)
    (x : Fin (a (Fin.last r))) :
    (thresholdBagSuccEquiv a).symm (.inr x) = ⟨Fin.last r, x⟩ := rfl

/-- Last-bag cotree decomposition when `thresholdBagType startJoin r = false`: peeling the last
independent bag splits `thresholdBagGraph startJoin a` as a disjoint sum with `⊥`. -/
@[expose] def thresholdBagGraphSuccIsoSumBot {r : ℕ} {startJoin : Bool} (a : Fin (r + 1) → ℕ)
    (htype : thresholdBagType startJoin r = false) :
    thresholdBagGraph startJoin a ≃g
      thresholdBagGraph startJoin (a ∘ Fin.castSucc) ⊕g
        (⊥ : SimpleGraph (Fin (a (Fin.last r)))) where
  toEquiv := thresholdBagSuccEquiv a
  map_rel_iff' {u v} := by
    rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩; revert x y
    refine Fin.lastCases (fun x ↦ Fin.lastCases (fun _ ↦ by simp [htype])
      (fun _ _ ↦ by simp [max_eq_left (Fin.le_last _), htype]) j)
      (fun k₁ x ↦ ?_) i
    refine Fin.lastCases
      (fun _ ↦ by simp [max_eq_right (Fin.le_last _), htype])
      (fun k₂ y ↦ ?_) j
    have hne : (⟨k₁.castSucc, x⟩ : Σ idx : Fin (r + 1), Fin (a idx)) ≠ ⟨k₂.castSucc, y⟩ ↔
        (⟨k₁, x⟩ : Σ idx : Fin r, Fin ((a ∘ Fin.castSucc) idx)) ≠ ⟨k₂, y⟩ :=
      (thresholdBagSuccEquiv a).injective.ne_iff.symm.trans (by simp)
    simp [hne]

@[simp] theorem thresholdBagGraphSuccIsoSumBot_apply_castSucc {r : ℕ} {startJoin : Bool}
    (a : Fin (r + 1) → ℕ) (htype : thresholdBagType startJoin r = false) (i : Fin r)
    (x : Fin (a i.castSucc)) :
    thresholdBagGraphSuccIsoSumBot a htype ⟨i.castSucc, x⟩ = .inl ⟨i, x⟩ := by
  simp [thresholdBagGraphSuccIsoSumBot]

@[simp] theorem thresholdBagGraphSuccIsoSumBot_apply_last {r : ℕ} {startJoin : Bool}
    (a : Fin (r + 1) → ℕ) (htype : thresholdBagType startJoin r = false)
    (x : Fin (a (Fin.last r))) :
    thresholdBagGraphSuccIsoSumBot a htype ⟨Fin.last r, x⟩ = .inr x := by
  simp [thresholdBagGraphSuccIsoSumBot]

@[simp] theorem thresholdBagGraphSuccIsoSumBot_symm_inl {r : ℕ} {startJoin : Bool}
    (a : Fin (r + 1) → ℕ) (htype : thresholdBagType startJoin r = false)
    (u : Σ i : Fin r, Fin ((a ∘ Fin.castSucc) i)) :
    (thresholdBagGraphSuccIsoSumBot a htype).symm (.inl u) = ⟨u.1.castSucc, u.2⟩ := by
  simp [thresholdBagGraphSuccIsoSumBot]

@[simp] theorem thresholdBagGraphSuccIsoSumBot_symm_inr {r : ℕ} {startJoin : Bool}
    (a : Fin (r + 1) → ℕ) (htype : thresholdBagType startJoin r = false)
    (x : Fin (a (Fin.last r))) :
    (thresholdBagGraphSuccIsoSumBot a htype).symm (.inr x) = ⟨Fin.last r, x⟩ := by
  simp [thresholdBagGraphSuccIsoSumBot]

/-- Last-bag cotree decomposition when `thresholdBagType startJoin r = true`: peeling the last
clique-join bag splits `thresholdBagGraph startJoin a` as a complete join with `⊤`. -/
@[expose] def thresholdBagGraphSuccIsoJoinTop {r : ℕ} {startJoin : Bool} (a : Fin (r + 1) → ℕ)
    (htype : thresholdBagType startJoin r = true) :
    thresholdBagGraph startJoin a ≃g
      (thresholdBagGraph startJoin (a ∘ Fin.castSucc)).join
        (⊤ : SimpleGraph (Fin (a (Fin.last r)))) where
  toEquiv := thresholdBagSuccEquiv a
  map_rel_iff' {u v} := by
    rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩; revert x y
    refine Fin.lastCases
      (fun x ↦ Fin.lastCases (fun _ ↦ by simp [htype]) (fun k y ↦ ?_) j)
      (fun k₁ x ↦ Fin.lastCases (fun y ↦ ?_) (fun k₂ y ↦ ?_) j) i
    · have hne : (⟨Fin.last r, x⟩ : Σ idx : Fin (r + 1), Fin (a idx)) ≠ ⟨k.castSucc, y⟩ :=
        fun h ↦ (Fin.castSucc_lt_last k).ne' (congrArg Sigma.fst h)
      simp [max_eq_left (Fin.le_last _), htype, hne]
    · have hne : (⟨k₁.castSucc, x⟩ : Σ idx : Fin (r + 1), Fin (a idx)) ≠ ⟨Fin.last r, y⟩ :=
        fun h ↦ (Fin.castSucc_lt_last k₁).ne (congrArg Sigma.fst h)
      simp [max_eq_right (Fin.le_last _), htype, hne]
    · have hne : (⟨k₁.castSucc, x⟩ : Σ idx : Fin (r + 1), Fin (a idx)) ≠ ⟨k₂.castSucc, y⟩ ↔
          (⟨k₁, x⟩ : Σ idx : Fin r, Fin ((a ∘ Fin.castSucc) idx)) ≠ ⟨k₂, y⟩ :=
        (thresholdBagSuccEquiv a).injective.ne_iff.symm.trans (by simp)
      simp [hne]

@[simp] theorem thresholdBagGraphSuccIsoJoinTop_apply_castSucc {r : ℕ} {startJoin : Bool}
    (a : Fin (r + 1) → ℕ) (htype : thresholdBagType startJoin r = true) (i : Fin r)
    (x : Fin (a i.castSucc)) :
    thresholdBagGraphSuccIsoJoinTop a htype ⟨i.castSucc, x⟩ = .inl ⟨i, x⟩ := by
  simp [thresholdBagGraphSuccIsoJoinTop]

@[simp] theorem thresholdBagGraphSuccIsoJoinTop_apply_last {r : ℕ} {startJoin : Bool}
    (a : Fin (r + 1) → ℕ) (htype : thresholdBagType startJoin r = true)
    (x : Fin (a (Fin.last r))) :
    thresholdBagGraphSuccIsoJoinTop a htype ⟨Fin.last r, x⟩ = .inr x := by
  simp [thresholdBagGraphSuccIsoJoinTop]

@[simp] theorem thresholdBagGraphSuccIsoJoinTop_symm_inl {r : ℕ} {startJoin : Bool}
    (a : Fin (r + 1) → ℕ) (htype : thresholdBagType startJoin r = true)
    (u : Σ i : Fin r, Fin ((a ∘ Fin.castSucc) i)) :
    (thresholdBagGraphSuccIsoJoinTop a htype).symm (.inl u) = ⟨u.1.castSucc, u.2⟩ := by
  simp [thresholdBagGraphSuccIsoJoinTop]

@[simp] theorem thresholdBagGraphSuccIsoJoinTop_symm_inr {r : ℕ} {startJoin : Bool}
    (a : Fin (r + 1) → ℕ) (htype : thresholdBagType startJoin r = true)
    (x : Fin (a (Fin.last r))) :
    (thresholdBagGraphSuccIsoJoinTop a htype).symm (.inr x) = ⟨Fin.last r, x⟩ := by
  simp [thresholdBagGraphSuccIsoJoinTop]

/-- Every alternating bag threshold graph `thresholdBagGraph startJoin a` is a threshold graph. -/
@[simp] theorem isThresholdGraph_thresholdBagGraph {r : ℕ} (startJoin : Bool) (a : Fin r → ℕ) :
    (thresholdBagGraph startJoin a).IsThresholdGraph := by
  induction r with
  | zero =>
    have hbot : thresholdBagGraph startJoin a = ⊥ := by ext ⟨i, _⟩ _; exact i.elim0
    rw [hbot]; exact isThresholdGraph_bot
  | succ r ih =>
    cases htype : thresholdBagType startJoin r
    · exact (thresholdBagGraphSuccIsoSumBot a htype).isThresholdGraph_iff.mpr
        ((ih (a ∘ Fin.castSucc)).sum_bot _)
    · exact (thresholdBagGraphSuccIsoJoinTop a htype).isThresholdGraph_iff.mpr
        ((ih (a ∘ Fin.castSucc)).join_top _)

end CreationSequenceAndBags

section ChvatalHammerAndConnectedness

private def finSuccSumOneEquiv (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Fin 1 where
  toFun := Fin.lastCases (.inr 0) (fun j ↦ .inl j)
  invFun | .inl j => j.castSucc | .inr _ => Fin.last n
  left_inv := Fin.lastCases (by simp) (fun _ ↦ by simp)
  right_inv | .inl _ => by simp | .inr i => by simp [Subsingleton.elim 0 i]

private lemma max_castSucc_eq {n : ℕ} (i j : Fin n) :
    max i.castSucc j.castSucc = (max i j).castSucc := by
  rcases le_total i j with h | h
  · rw [max_eq_right h, max_eq_right (Fin.castSucc_le_castSucc_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (Fin.castSucc_le_castSucc_iff.mpr h)]

private def thresholdSeqSnocFalseIso {n : ℕ} (b' : Fin n → Bool) :
    thresholdSeqGraph (Fin.snoc b' false) ≃g thresholdSeqGraph b' ⊕g (⊥ : SimpleGraph (Fin 1)) where
  toEquiv := finSuccSumOneEquiv n
  map_rel_iff' {u v} := by
    refine Fin.lastCases ?_ ?_ u
    · refine Fin.lastCases (by simp [finSuccSumOneEquiv])
        (fun _ ↦ by simp [finSuccSumOneEquiv, max_eq_left (Fin.le_last _)]) v
    · intro i; refine Fin.lastCases
        (by simp [finSuccSumOneEquiv, max_eq_right (Fin.le_last _)])
        (fun _ ↦ by simp [finSuccSumOneEquiv, max_castSucc_eq,
          (Fin.castSucc_injective n).ne_iff]) v

private def thresholdSeqSnocTrueIso {n : ℕ} (b' : Fin n → Bool) :
    thresholdSeqGraph (Fin.snoc b' true) ≃g
      (thresholdSeqGraph b').join (⊤ : SimpleGraph (Fin 1)) where
  toEquiv := finSuccSumOneEquiv n
  map_rel_iff' {u v} := by
    refine Fin.lastCases ?_ ?_ u
    · refine Fin.lastCases (by simp [finSuccSumOneEquiv])
        (fun j ↦ by simp [finSuccSumOneEquiv, max_eq_left (Fin.le_last _),
          (Fin.castSucc_lt_last j).ne']) v
    · intro i; refine Fin.lastCases
        (by simp [finSuccSumOneEquiv, max_eq_right (Fin.le_last _),
          (Fin.castSucc_lt_last i).ne])
        (fun _ ↦ by simp [finSuccSumOneEquiv, max_castSucc_eq,
          (Fin.castSucc_injective n).ne_iff]) v

private def sumCongrRightBot {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (eG : G₁ ≃g G₂) (eW : W₁ ≃ W₂) : G₁ ⊕g (⊥ : SimpleGraph W₁) ≃g G₂ ⊕g (⊥ : SimpleGraph W₂) where
  toEquiv := Equiv.sumCongr eG.toEquiv eW
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp [eG.map_adj_iff]

private def joinCongrRightTop {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (eG : G₁ ≃g G₂) (eW : W₁ ≃ W₂) :
    G₁.join (⊤ : SimpleGraph W₁) ≃g G₂.join (⊤ : SimpleGraph W₂) where
  toEquiv := Equiv.sumCongr eG.toEquiv eW
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp [eG.map_adj_iff, eW.injective.ne_iff]

private def sumBotAddOneIso {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    (G ⊕g (⊥ : SimpleGraph (Fin m))) ⊕g (⊥ : SimpleGraph (Fin 1)) ≃g
      G ⊕g (⊥ : SimpleGraph (Fin (m + 1))) where
  toEquiv := (Equiv.sumAssoc V (Fin m) (Fin 1)).trans (Equiv.sumCongr (Equiv.refl V) finSumFinEquiv)
  map_rel_iff' {x y} := by rcases x with (u | i) | i <;> rcases y with (v | j) | j <;> simp

private def joinTopAddOneIso {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    (G.join (⊤ : SimpleGraph (Fin m))).join (⊤ : SimpleGraph (Fin 1)) ≃g
      G.join (⊤ : SimpleGraph (Fin (m + 1))) where
  toEquiv := (Equiv.sumAssoc V (Fin m) (Fin 1)).trans (Equiv.sumCongr (Equiv.refl V) finSumFinEquiv)
  map_rel_iff' {x y} := by
    rcases x with (u | i) | i <;> rcases y with (v | j) | j <;>
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
        finSumFinEquiv.injective.ne_iff]

private def thresholdBagGraphCongr {r : ℕ} (startJoin : Bool) {a₁ a₂ : Fin r → ℕ}
    (h : a₁ = a₂) : thresholdBagGraph startJoin a₁ ≃g thresholdBagGraph startJoin a₂ :=
  h ▸ Iso.refl

private lemma exists_iso_thresholdSeqGraph_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n →
      (∀ S : Set W, S.Nonempty →
        (∃ v : S, ∀ u : S, ¬ (H.induce S).Adj v u) ∨
          (∃ v : S, ∀ u : S, u ≠ v → (H.induce S).Adj v u)) →
      ∃ b : Fin n → Bool, (∀ h : 0 < n, b ⟨0, h⟩ = false) ∧
        Nonempty (H ≃g thresholdSeqGraph b)
  | 0, W, _, H, hcard, _ => by
    have hEmpty : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Fin.elim0, fun h ↦ absurd h (Nat.not_lt_zero 0),
      ⟨{ toEquiv := Equiv.equivOfIsEmpty W (Fin 0), map_rel_iff' := fun {a} ↦ hEmpty.elim a }⟩⟩
  | 1, W, _, H, hcard, _ => by
    have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    refine ⟨fun _ ↦ false, fun _ ↦ rfl, ⟨{
      toEquiv := Fintype.equivFinOfCardEq hcard
      map_rel_iff' {x y} := by have := Subsingleton.elim x y; subst this; simp }⟩⟩
  | m + 2, W, _, H, hcard, hextr => by
    classical
    have hne_univ : (Set.univ : Set W).Nonempty :=
      have : Nonempty W := Fintype.card_pos_iff.mp (by omega); Set.univ_nonempty
    obtain ⟨v₀, flag, hv₀⟩ : ∃ (v₀ : W) (flag : Bool),
        ∀ u : W, u ≠ v₀ → (H.Adj u v₀ ↔ flag = true) := by
      rcases hextr Set.univ hne_univ with ⟨⟨v₀, _⟩, hv⟩ | ⟨⟨v₀, _⟩, hv⟩
      · exact ⟨v₀, false, fun u _ ↦
          iff_of_false (fun hadj ↦ hv ⟨u, trivial⟩ hadj.symm) Bool.false_ne_true⟩
      · exact ⟨v₀, true, fun u hu ↦
          iff_of_true (hv ⟨u, trivial⟩ (Subtype.coe_ne_coe.mp hu)).symm rfl⟩
    let U : Set W := {v₀}ᶜ
    have hsum : Fintype.card ({v₀} : Set W) + Fintype.card U = Fintype.card W :=
      Fintype.card_sum.symm.trans (Fintype.card_congr (Equiv.Set.sumCompl ({v₀} : Set W)))
    have h1 : Fintype.card ({v₀} : Set W) = 1 := Fintype.card_unique
    have hextrU : ∀ T : Set U, T.Nonempty →
        (∃ v : T, ∀ u : T, ¬ ((H.induce U).induce T).Adj v u) ∨
          (∃ v : T, ∀ u : T, u ≠ v → ((H.induce U).induce T).Adj v u) := fun T hT ↦ by
      rcases hextr (Subtype.val '' T) (hT.image _) with ⟨⟨_, ⟨v, hvT, rfl⟩⟩, hv⟩ |
          ⟨⟨_, ⟨v, hvT, rfl⟩⟩, hv⟩
      · exact .inl ⟨⟨v, hvT⟩, fun ⟨u, huT⟩ hadj ↦ hv ⟨u.val, u, huT, rfl⟩ hadj⟩
      · exact .inr ⟨⟨v, hvT⟩, fun ⟨u, huT⟩ hne ↦ hv ⟨u.val, u, huT, rfl⟩ fun hval ↦
          hne (Subtype.ext (Subtype.ext (Subtype.mk.inj hval)))⟩
    obtain ⟨b', hb'0, ⟨e'⟩⟩ :=
      exists_iso_thresholdSeqGraph_aux (m + 1) (H.induce U) (by omega) hextrU
    let eqv1 : ↥Uᶜ ≃ Fin 1 :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ ⟨v₀, fun h ↦ h rfl⟩,
        left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (not_not.mp hx).symm,
        right_inv := fun i ↦ by fin_cases i; rfl }
    have hb0 (c : Bool) : ∀ h : 0 < m + 2,
        (Fin.snoc b' c : Fin (m + 2) → Bool) ⟨0, h⟩ = false := fun _ ↦ by
      change Fin.snoc (α := fun _ ↦ Bool) b' c (Fin.castSucc ⟨0, by omega⟩) = false
      rw [Fin.snoc_castSucc]; exact hb'0 (by omega)
    cases flag
    · have hno : ∀ ⦃u v : W⦄, u ∈ U → v ∉ U → ¬ H.Adj u v := fun u v hu hv hadj ↦ by
        rw [not_not.mp hv] at hadj; exact Bool.false_ne_true ((hv₀ u hu).mp hadj)
      let isoBot : H.induce Uᶜ ≃g (⊥ : SimpleGraph (Fin 1)) :=
        { toEquiv := eqv1, map_rel_iff' {x y} := by
            have hxy := eqv1.injective (Subsingleton.elim (eqv1 x) (eqv1 y)); subst hxy; simp }
      exact ⟨Fin.snoc b' false, hb0 false, ⟨(induceComplSumIso H U hno).symm.trans
        ((Iso.sumCongr e' isoBot).trans (thresholdSeqSnocFalseIso b').symm)⟩⟩
    · have hall : ∀ ⦃u v : W⦄, u ∈ U → v ∉ U → H.Adj u v := fun u v hu hv ↦ by
        rw [not_not.mp hv]; exact (hv₀ u hu).mpr rfl
      let isoTop : H.induce Uᶜ ≃g (⊤ : SimpleGraph (Fin 1)) :=
        { toEquiv := eqv1, map_rel_iff' {x y} := by
            have hxy := eqv1.injective (Subsingleton.elim (eqv1 x) (eqv1 y)); subst hxy; simp }
      exact ⟨Fin.snoc b' true, hb0 true, ⟨(induceComplJoinIso H U hall).symm.trans
        ((Iso.joinCongr e' isoTop).trans (thresholdSeqSnocTrueIso b').symm)⟩⟩

private lemma exists_iso_thresholdBagGraph_of_seq :
    ∀ n : ℕ, ∀ b : Fin n → Bool, (∀ h : 0 < n, b ⟨0, h⟩ = false) →
      ∃ (r : ℕ) (a : Fin r → ℕ), (∀ i, 1 ≤ a i) ∧
        Nonempty (thresholdSeqGraph b ≃g thresholdBagGraph false a)
  | 0, _, _ =>
    ⟨0, Fin.elim0, fun i ↦ i.elim0, ⟨{
      toEquiv := { toFun := fun i ↦ i.elim0, invFun := fun u ↦ u.1.elim0,
                   left_inv := fun i ↦ i.elim0, right_inv := fun u ↦ u.1.elim0 }
      map_rel_iff' := fun {i} ↦ i.elim0 }⟩⟩
  | 1, _, _ =>
    ⟨1, fun _ ↦ 1, fun _ ↦ le_rfl, ⟨{
      toEquiv := { toFun := fun _ ↦ ⟨0, 0⟩, invFun := fun _ ↦ 0,
                   left_inv := fun i ↦ by fin_cases i; rfl,
                   right_inv := fun ⟨i, x⟩ ↦ by fin_cases i; fin_cases x; rfl }
      map_rel_iff' {u v} := by fin_cases u; fin_cases v; simp }⟩⟩
  | m + 2, b, hb0 => by
    let b' : Fin (m + 1) → Bool := b ∘ Fin.castSucc
    have hb_eq : b = Fin.snoc b' (b (Fin.last (m + 1))) := by
      ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [b']) i
    obtain ⟨r', a', ha', ⟨e'⟩⟩ :=
      exists_iso_thresholdBagGraph_of_seq (m + 1) b' fun _ ↦ hb0 (by omega)
    have hr'_pos : 0 < r' := by
      by_contra hr0; have hr0' : r' = 0 := by omega
      subst hr0'; exact (e' 0).1.elim0
    obtain ⟨k, rfl⟩ : ∃ k, r' = k + 1 := ⟨r' - 1, by omega⟩
    rw [hb_eq]
    by_cases hsame : b (Fin.last (m + 1)) = thresholdBagType false k
    · let a : Fin (k + 1) → ℕ := Fin.snoc (a' ∘ Fin.castSucc) (a' (Fin.last k) + 1)
      have ha : ∀ i, 1 ≤ a i := Fin.lastCases (by simp [a]) fun j ↦ by
        simpa [a] using ha' j.castSucc
      have ha_init : a ∘ Fin.castSucc = a' ∘ Fin.castSucc := funext fun _ ↦ by simp [a]
      have ha_last : a (Fin.last k) = a' (Fin.last k) + 1 := by simp [a]
      rw [hsame]; cases hbag : thresholdBagType false k
      · exact ⟨k + 1, a, ha, ⟨((thresholdSeqSnocFalseIso b').trans
          (sumCongrRightBot (e'.trans (thresholdBagGraphSuccIsoSumBot a' hbag))
            (Equiv.refl _))).trans
          ((sumBotAddOneIso _ _).trans ((sumCongrRightBot
            (thresholdBagGraphCongr false ha_init.symm) (finCongr ha_last.symm)).trans
              (thresholdBagGraphSuccIsoSumBot a hbag).symm))⟩⟩
      · exact ⟨k + 1, a, ha, ⟨((thresholdSeqSnocTrueIso b').trans
          (joinCongrRightTop (e'.trans (thresholdBagGraphSuccIsoJoinTop a' hbag))
            (Equiv.refl _))).trans
          ((joinTopAddOneIso _ _).trans ((joinCongrRightTop
            (thresholdBagGraphCongr false ha_init.symm) (finCongr ha_last.symm)).trans
              (thresholdBagGraphSuccIsoJoinTop a hbag).symm))⟩⟩
    · let a : Fin (k + 2) → ℕ := Fin.snoc a' 1
      have ha : ∀ i, 1 ≤ a i := Fin.lastCases (by simp [a]) fun j ↦ by simpa [a] using ha' j
      have ha_init : a ∘ Fin.castSucc = a' := funext fun _ ↦ by simp [a]
      have ha_last : a (Fin.last (k + 1)) = 1 := by simp [a]
      cases hflag : b (Fin.last (m + 1))
      · have hnext : thresholdBagType false (k + 1) = false := by
          rw [thresholdBagType_succ]
          cases hbag : thresholdBagType false k
          · exact absurd (hflag.trans hbag.symm) hsame
          · rfl
        exact ⟨k + 2, a, ha, ⟨((thresholdSeqSnocFalseIso b').trans
          (sumCongrRightBot (e'.trans (thresholdBagGraphCongr false ha_init.symm))
            (finCongr ha_last.symm))).trans (thresholdBagGraphSuccIsoSumBot a hnext).symm⟩⟩
      · have hnext : thresholdBagType false (k + 1) = true := by
          rw [thresholdBagType_succ]
          cases hbag : thresholdBagType false k
          · rfl
          · exact absurd (hflag.trans hbag.symm) hsame
        exact ⟨k + 2, a, ha, ⟨((thresholdSeqSnocTrueIso b').trans
          (joinCongrRightTop (e'.trans (thresholdBagGraphCongr false ha_init.symm))
            (finCongr ha_last.symm))).trans (thresholdBagGraphSuccIsoJoinTop a hnext).symm⟩⟩

/-- **Chvátal–Hammer Theorem (`List.TFAE`)**: for any finite simple graph `G : SimpleGraph V`,
being a threshold graph, excluding `{P₄, C₄, 2K₂}`, possessing an isolated or universal vertex in
every nonempty induced subgraph, being isomorphic to a normalized creation-sequence graph
`thresholdSeqGraph b`, and being isomorphic to a positive-bag standard alternating bag graph
`thresholdBagGraph false a` are all equivalent. -/
theorem tfae_isThresholdGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    List.TFAE [
      G.IsThresholdGraph,
      IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G),
      ∀ S : Set V, S.Nonempty →
        (∃ v : S, ∀ u : S, ¬ (G.induce S).Adj v u) ∨
          (∃ v : S, ∀ u : S, u ≠ v → (G.induce S).Adj v u),
      ∃ b : Fin (Fintype.card V) → Bool,
        (∀ h : 0 < Fintype.card V, b ⟨0, h⟩ = false) ∧ Nonempty (G ≃g thresholdSeqGraph b),
      ∃ (r : ℕ) (a : Fin r → ℕ),
        (∀ i, 1 ≤ a i) ∧ Nonempty (G ≃g thresholdBagGraph false a)] := by
  tfae_have 1 → 2 := fun hG ↦
    ⟨hG.isEmpty_pathGraph_four_embedding, hG.isEmpty_cycleGraph_four_embedding,
      hG.isEmpty_twoK2Graph_embedding⟩
  tfae_have 2 → 3 := fun ⟨hP4, hC4, h2K2⟩ S hS ↦ by
    let _ : Nonempty S := hS.to_subtype
    exact exists_isolated_or_universal_of_free
      ⟨fun f ↦ hP4.false ((Embedding.induce S).comp f)⟩
      ⟨fun f ↦ hC4.false ((Embedding.induce S).comp f)⟩
      ⟨fun f ↦ h2K2.false ((Embedding.induce S).comp f)⟩
  tfae_have 3 → 4 := exists_iso_thresholdSeqGraph_aux (Fintype.card V) G rfl
  tfae_have 4 → 5 := fun ⟨b, hb0, ⟨e⟩⟩ ↦ by
    obtain ⟨r, a, ha, ⟨e'⟩⟩ := exists_iso_thresholdBagGraph_of_seq (Fintype.card V) b hb0
    exact ⟨r, a, ha, ⟨e.trans e'⟩⟩
  tfae_have 5 → 1 := fun ⟨_, a, _, ⟨e⟩⟩ ↦
    e.isThresholdGraph_iff.mpr (isThresholdGraph_thresholdBagGraph false a)
  tfae_finish

/-- **Chvátal–Hammer forbidden-subgraph characterization**: a finite simple graph `G` is a
threshold graph iff it excludes induced copies of `pathGraph 4`, `cycleGraph 4`, and `twoK2Graph`.
-/
theorem isThresholdGraph_iff_forbidden {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsThresholdGraph ↔
      IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G) := by
  cases nonempty_fintype V; exact (tfae_isThresholdGraph G).out 1 2

/-- Every finite threshold graph `G : SimpleGraph V` is isomorphic to a creation-sequence graph
`thresholdSeqGraph b` normalized by `b ⟨0, _⟩ = false`. -/
theorem IsThresholdGraph.exists_iso_thresholdSeqGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) :
    ∃ b : Fin (Fintype.card V) → Bool,
      (∀ h : 0 < Fintype.card V, b ⟨0, h⟩ = false) ∧ Nonempty (G ≃g thresholdSeqGraph b) :=
  ((tfae_isThresholdGraph G).out 1 4).mp hG

/-- Every finite threshold graph `G : SimpleGraph V` is isomorphic to a standard alternating bag
threshold graph `thresholdBagGraph false a` with positive bag sizes `1 ≤ a i`. -/
theorem IsThresholdGraph.exists_iso_thresholdBagGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) :
    ∃ (r : ℕ) (a : Fin r → ℕ),
      (∀ i, 1 ≤ a i) ∧ Nonempty (G ≃g thresholdBagGraph false a) := by
  cases nonempty_fintype V; exact ((tfae_isThresholdGraph G).out 1 5).mp hG

/-- Every nonempty finite threshold graph `G : SimpleGraph V` is isomorphic to a standard
alternating bag threshold graph `thresholdBagGraph false a` on `1 ≤ r` nonempty bags. -/
theorem IsThresholdGraph.exists_pos_iso_thresholdBagGraph {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsThresholdGraph) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (a : Fin r → ℕ),
      (∀ i, 1 ≤ a i) ∧ Nonempty (G ≃g thresholdBagGraph false a) := by
  obtain ⟨r, a, ha, ⟨e⟩⟩ := hG.exists_iso_thresholdBagGraph
  refine ⟨r, ?_, a, ha, ⟨e⟩⟩
  by_contra hr0; have hr0' : r = 0 := by omega
  subst hr0'; obtain ⟨v₀⟩ := ‹Nonempty V›; exact (e v₀).1.elim0

private lemma eq_of_reachable_of_forall_not_adj {V : Type*} {G : SimpleGraph V} {z₀ u : V}
    (hiso : ∀ w : V, ¬ G.Adj z₀ w) (hr : G.Reachable z₀ u) : u = z₀ := by
  obtain ⟨p⟩ := hr; cases p with | nil => rfl | cons hadj _ => exact (hiso _ hadj).elim

/-- **General connectedness criterion for alternating bag threshold graphs**: for `1 ≤ r` and
positive bag sizes `1 ≤ a i`, `thresholdBagGraph startJoin a` is connected iff the last bag is a
join bag (`thresholdBagType startJoin (r - 1) = true`) or the entire graph is a singleton
(`r = 1 ∧ a ⟨0, hr⟩ = 1`). -/
theorem connected_thresholdBagGraph_iff {r : ℕ} (hr : 1 ≤ r) (startJoin : Bool) {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) :
    (thresholdBagGraph startJoin a).Connected ↔
      thresholdBagType startJoin (r - 1) = true ∨ (r = 1 ∧ a ⟨0, hr⟩ = 1) := by
  let iLast : Fin r := ⟨r - 1, by omega⟩
  let z₀ : Σ i : Fin r, Fin (a i) := ⟨iLast, ⟨0, ha iLast⟩⟩
  let _ : Nonempty (Σ i : Fin r, Fin (a i)) := ⟨z₀⟩
  cases hlast : thresholdBagType startJoin (r - 1)
  · have hiso : ∀ w : Σ i : Fin r, Fin (a i), ¬ (thresholdBagGraph startJoin a).Adj z₀ w := by
      intro w hadj; rw [thresholdBagGraph_adj] at hadj
      have hmax : max iLast w.1 = iLast := max_eq_left (Fin.le_def.mpr (by dsimp [iLast]; omega))
      have h1 := hadj.2; simp only [z₀, hmax, iLast, hlast] at h1
      exact Bool.false_ne_true h1
    simp only [Bool.false_eq_true, false_or]
    refine ⟨fun hconn ↦ ?_, fun ⟨hr1, ha0⟩ ↦ ⟨fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ ↦ ?_⟩⟩
    · have hr1 : r = 1 := by
        by_contra hne1
        let u₀ : Σ i : Fin r, Fin (a i) := ⟨⟨0, hr⟩, ⟨0, ha ⟨0, hr⟩⟩⟩
        have heq := eq_of_reachable_of_forall_not_adj hiso (hconn.preconnected z₀ u₀)
        have hidx : (0 : ℕ) = r - 1 := congrArg (fun x ↦ x.1.val) heq; omega
      subst hr1; refine ⟨rfl, ?_⟩; by_contra ha_ne1
      have ha_gt : 2 ≤ a ⟨0, hr⟩ := by have := ha ⟨0, hr⟩; omega
      let u₁ : Σ i : Fin 1, Fin (a i) := ⟨⟨0, hr⟩, ⟨1, by omega⟩⟩
      have heq := eq_of_reachable_of_forall_not_adj hiso (hconn.preconnected z₀ u₁)
      have hval : (1 : ℕ) = 0 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp heq).2); omega
    · have hi₁ : i₁ = ⟨0, hr⟩ := Fin.ext (by have := i₁.isLt; omega)
      have hi₂ : i₂ = ⟨0, hr⟩ := Fin.ext (by have := i₂.isLt; omega)
      subst hi₁ hi₂
      have hx : x₁ = x₂ := Fin.ext (by have := x₁.isLt; have := x₂.isLt; omega)
      subst hx; exact Reachable.rfl
  · refine iff_of_true ⟨fun u v ↦ ?_⟩ (.inl rfl)
    have hreach (x : Σ i : Fin r, Fin (a i)) : (thresholdBagGraph startJoin a).Reachable x z₀ := by
      by_cases hx : x = z₀
      · subst hx; exact Reachable.rfl
      · refine Adj.reachable ⟨hx, ?_⟩
        have hmax : max x.1 iLast = iLast := max_eq_right (Fin.le_def.mpr (by dsimp [iLast]; omega))
        simp only [z₀, hmax, iLast, hlast]
    exact (hreach u).trans (hreach v).symm

/-- **Connectedness criterion for standard alternating bag threshold graphs (`startJoin = false`)**:
for `1 ≤ r` and positive bag sizes `1 ≤ a i`, `thresholdBagGraph false a` is connected iff
`Even r` or `(r = 1 ∧ a ⟨0, hr⟩ = 1)`. -/
theorem connected_thresholdBagGraph_false_iff {r : ℕ} (hr : 1 ≤ r) {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) :
    (thresholdBagGraph false a).Connected ↔ Even r ∨ (r = 1 ∧ a ⟨0, hr⟩ = 1) := by
  rw [connected_thresholdBagGraph_iff hr false ha, thresholdBagType_false_eq_true_iff]
  have hev : (r - 1) % 2 = 1 ↔ Even r := by rw [Nat.even_iff]; omega
  rw [hev]

/-- **Connectedness criterion for join-initial alternating bag threshold graphs
(`startJoin = true`)**: for `1 ≤ r` and positive bag sizes `1 ≤ a i`, `thresholdBagGraph true a` is
connected iff `Odd r`. -/
theorem connected_thresholdBagGraph_true_iff {r : ℕ} (hr : 1 ≤ r) {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) :
    (thresholdBagGraph true a).Connected ↔ Odd r := by
  rw [connected_thresholdBagGraph_iff hr true ha, thresholdBagType_true_eq_true_iff]
  have hodd : (r - 1) % 2 = 0 ↔ Odd r := by rw [Nat.odd_iff]; omega
  rw [hodd]; exact or_iff_left_of_imp fun ⟨h1, _⟩ ↦ h1 ▸ odd_one

end ChvatalHammerAndConnectedness

section Witnesses

/-- `twoK2Graph` is a cograph (`P₄`-free), being the disjoint sum of two complete graphs. -/
theorem isCograph_twoK2Graph : twoK2Graph.IsCograph := isCograph_top.sum isCograph_top

/-- `twoK2Graph` is a cograph (`P₄`-free) and `C₄`-free yet not a threshold graph. -/
theorem isCograph_and_c4Free_not_isThresholdGraph_twoK2Graph :
    twoK2Graph.IsCograph ∧ IsEmpty (cycleGraph 4 ↪g twoK2Graph) ∧
      ¬ twoK2Graph.IsThresholdGraph :=
  ⟨isCograph_twoK2Graph, isEmpty_cycleGraph_four_embedding_twoK2Graph,
    not_isThresholdGraph_twoK2Graph⟩

/-- `cycleGraph 4` is a cograph (`P₄`-free) and `2K₂`-free yet not a threshold graph. -/
theorem isCograph_and_twoK2Free_not_isThresholdGraph_cycleGraph_four :
    (cycleGraph 4).IsCograph ∧ IsEmpty (twoK2Graph ↪g cycleGraph 4) ∧
      ¬ (cycleGraph 4).IsThresholdGraph :=
  ⟨isCograph_cycleGraph_four, isEmpty_twoK2Graph_embedding_cycleGraph_four,
    not_isThresholdGraph_cycleGraph_four⟩

/-- `pathGraph 4` is a split graph (hence `C₄`-free and `2K₂`-free) yet not a threshold graph. -/
theorem isSplit_and_c4Free_twoK2Free_not_isThresholdGraph_pathGraph_four :
    (pathGraph 4).IsSplit ∧ IsEmpty (cycleGraph 4 ↪g pathGraph 4) ∧
      IsEmpty (twoK2Graph ↪g pathGraph 4) ∧ ¬ (pathGraph 4).IsThresholdGraph :=
  ⟨isSplit_pathGraph_four, isSplit_pathGraph_four.isEmpty_cycleGraph_four_embedding,
    isSplit_pathGraph_four.isEmpty_twoK2Graph_embedding, not_isThresholdGraph_pathGraph_four⟩

/-- Explicit isomorphism `diamondGraph ≃g thresholdSeqGraph ![false, false, true, true]`. -/
@[expose] def diamondGraphIsoThresholdSeqGraph :
    diamondGraph ≃g thresholdSeqGraph ![false, false, true, true] where
  toFun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
  invFun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
  left_inv u := by fin_cases u <;> rfl
  right_inv u := by fin_cases u <;> rfl
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

@[simp, grind =] theorem diamondGraphIsoThresholdSeqGraph_apply (u : Fin 4) :
    diamondGraphIsoThresholdSeqGraph u =
      if u = 0 then 0 else if u = 1 then 2 else if u = 2 then 3 else 1 := by
  fin_cases u <;> rfl

@[simp, grind =] theorem diamondGraphIsoThresholdSeqGraph_symm_apply (u : Fin 4) :
    diamondGraphIsoThresholdSeqGraph.symm u =
      if u = 0 then 0 else if u = 1 then 3 else if u = 2 then 1 else 2 := by
  fin_cases u <;> rfl

/-- Explicit isomorphism identifying `diamondGraph` with `thresholdBagGraph false ![2, 2]`. -/
@[expose]
def diamondGraphIsoThresholdBagGraph : diamondGraph ≃g thresholdBagGraph false ![2, 2] where
  toFun | 0 => ⟨0, ⟨0, by decide⟩⟩ | 1 => ⟨1, ⟨0, by decide⟩⟩
        | 2 => ⟨1, ⟨1, by decide⟩⟩ | 3 => ⟨0, ⟨1, by decide⟩⟩
  invFun u := match u.1, u.2 with
    | 0, ⟨0, _⟩ => 0 | 0, ⟨1, _⟩ => 3 | 1, ⟨0, _⟩ => 1 | 1, ⟨1, _⟩ => 2
  left_inv u := by fin_cases u <;> rfl
  right_inv := fun ⟨i, x⟩ ↦ by fin_cases i <;> fin_cases x <;> rfl
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

@[simp, grind =] theorem diamondGraphIsoThresholdBagGraph_apply (u : Fin 4) :
    diamondGraphIsoThresholdBagGraph u =
      if u = 0 then ⟨0, ⟨0, Nat.zero_lt_two⟩⟩
      else if u = 1 then ⟨1, ⟨0, Nat.zero_lt_two⟩⟩
      else if u = 2 then ⟨1, ⟨1, Nat.one_lt_two⟩⟩
      else ⟨0, ⟨1, Nat.one_lt_two⟩⟩ := by
  fin_cases u <;> rfl

@[simp, grind =] theorem diamondGraphIsoThresholdBagGraph_symm_apply
    (u : Σ i : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) i)) :
    diamondGraphIsoThresholdBagGraph.symm u =
      if u.1 = 0 then (if u.2.val = 0 then 0 else 3)
      else (if u.2.val = 0 then 1 else 2) := by
  rcases u with ⟨i, x⟩; fin_cases i <;> fin_cases x <;> rfl

/-- Concrete non-degenerate connected witness: `thresholdBagGraph false ![2, 2]` is connected. -/
theorem connected_thresholdBagGraph_diamond : (thresholdBagGraph false ![2, 2]).Connected :=
  (connected_thresholdBagGraph_false_iff (by omega)
    (fun i ↦ by fin_cases i <;> simp)).mpr (.inl ⟨1, rfl⟩)
end Witnesses
end SimpleGraph
