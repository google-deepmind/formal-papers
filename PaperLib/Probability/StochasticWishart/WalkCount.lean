module

public import PaperLib.Probability.StochasticWishart.CycleForestEquiv

/-!
# Asymptotic Pairwise Wishart Walk Counts and Walk-Family Upper Bounds

Asymptotic enumeration of Type 1 (`IsTreePair`) and Type 2 (`IsUnicyclicPairAt`) walk pairs,
together with the general bounded-vertex walk-family upper bound:

1. Type 1 reduction (`isTreePair_iff_existsUnique_leading`) and a disjoint-tree sandwich bound,
   yielding `tendsto_card_treePair_div_pow`.
2. Type 2 double-counting reduction on `injCyclesOn`, yielding
   `tendsto_card_unicyclicPair_div_pow`.
3. General bounded-vertex walk-family upper bound `card_walkFamily_le_of_card_unionVertexFinset_le`.

## Main declarations

* `ProbabilityTheory.isTreePair_iff_existsUnique_leading`,
  `ProbabilityTheory.tendsto_card_treePair_div_pow`.
* `ProbabilityTheory.tendsto_card_unicyclicPair_div_pow`.
* `ProbabilityTheory.card_walkFamily_le_of_card_unionVertexFinset_le`.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Finset SimpleGraph Filter
open scoped BigOperators Topology

section PairwiseWalkCounting

variable {R C : Type*}

/-- **Type 1 reduction**: two positive-length walks form a tree pair iff there exists a unique
edge `e₀ : R × C` such that both are leading cycle walks on `singleEdgeWalk e₀.1 e₀.2` sharing
only `{Sum.inl e₀.1, Sum.inr e₀.2}`. -/
theorem isTreePair_iff_existsUnique_leading [DecidableEq R] [DecidableEq C] {p₁ p₂ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (w₁ : BipartiteClosedWalk R C p₁) (w₂ : BipartiteClosedWalk R C p₂) :
    IsTreePair w₁ w₂ ↔
      ∃! e₀ : R × C,
        IsLeadingCycleWalk (singleEdgeWalk e₀.1 e₀.2) w₁ ∧
        IsLeadingCycleWalk (singleEdgeWalk e₀.1 e₀.2) w₂ ∧
        w₁.vertexFinset ∩ w₂.vertexFinset = {Sum.inl e₀.1, Sum.inr e₀.2} := by
  constructor
  · rintro ⟨_, _, _, hV1, hV2, e₀, _, hm1, hm2, hinter, hother⟩
    have hlead : ∀ {p : ℕ} (hp : 0 < p) (w : BipartiteClosedWalk R C p),
        w.vertexFinset.card = p + 1 → w.edgeMult e₀ = 2 →
        (∀ e ∈ w.edgeFinset, e ≠ e₀ → w.edgeMult e = 2) →
        IsLeadingCycleWalk (singleEdgeWalk e₀.1 e₀.2) w := by
      intro p hp w hVw hme₀ hme
      refine (isLeadingCycleWalk_def _ _).mpr ⟨le_rfl, hp, fun e he ↦ ?_, fun e he ↦ ?_,
        fun e he _ ↦ ?_, hVw, fun _ ↦ ?_⟩
      · simp only [singleEdgeWalk_edgeFinset, Finset.mem_singleton] at he; subst he
        exact (BipartiteClosedWalk.mem_edgeFinset w e₀).mpr (by omega)
      · simp only [singleEdgeWalk_edgeFinset, Finset.mem_singleton] at he; subst he; simp [hme₀]
      · by_cases hee₀ : e = e₀
        · subst hee₀; omega
        · rw [hme e he hee₀]
      · have hEV : edgeEndpoints w.edgeFinset ⊆ w.vertexFinset := by rw [edgeEndpoints_edgeFinset]
        have hconn := w.connected_induce_vertexFinset hp
        have hsum2 : 2 * w.edgeFinset.card ≤ 2 * p := by
          rw [← w.sum_edgeMult_eq]
          calc 2 * w.edgeFinset.card = ∑ _e ∈ w.edgeFinset, 2 := by simp [mul_comm]
            _ ≤ ∑ e ∈ w.edgeFinset, w.edgeMult e := Finset.sum_le_sum fun e he ↦ by
                by_cases hee₀ : e = e₀
                · subst hee₀; omega
                · rw [hme e he hee₀]
        have hleV := card_le_card_edgeFinset_add_one_of_connected hEV hconn
        have htreeW := isTree_induce_bipartiteEdgeGraph_of_card_eq hEV hconn (by omega)
        have hpar := w.card_filter_evenEdge_eq_oddEdge_of_bridge Finset.Subset.rfl
          (not_reachable_erase_of_isTree hEV htreeW
            ((BipartiteClosedWalk.mem_edgeFinset w e₀).mpr (by omega)))
        rw [w.edgeMult_def, ← hpar] at hme₀
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega :
          0 < (Finset.univ.filter fun t : Fin p ↦ w.evenEdge t = e₀).card)
        exact ⟨t, (Finset.mem_filter.mp ht).2⟩
    have hm1_other : ∀ e ∈ w₁.edgeFinset, e ≠ e₀ → w₁.edgeMult e = 2 := fun e he hne ↦ by
      rcases hother e (Finset.mem_union_left _ he) hne with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (Nat.ne_of_gt ((BipartiteClosedWalk.mem_edgeFinset w₁ e).mp he))
    have hm2_other : ∀ e ∈ w₂.edgeFinset, e ≠ e₀ → w₂.edgeMult e = 2 := fun e he hne ↦ by
      rcases hother e (Finset.mem_union_right _ he) hne with ⟨_, h⟩ | ⟨_, h⟩
      · exact absurd h (Nat.ne_of_gt ((BipartiteClosedWalk.mem_edgeFinset w₂ e).mp he))
      · exact h
    refine ⟨e₀, ⟨hlead hp₁ w₁ hV1 hm1 hm1_other, hlead hp₂ w₂ hV2 hm2 hm2_other, hinter⟩, ?_⟩
    rintro e₁ ⟨_, _, hinter1⟩
    have he1_in : Sum.inl e₁.1 ∈ ({Sum.inl e₀.1, Sum.inr e₀.2} : Finset (R ⊕ C)) := by
      rw [← hinter, hinter1]; simp
    have he2_in : Sum.inr e₁.2 ∈ ({Sum.inl e₀.1, Sum.inr e₀.2} : Finset (R ⊕ C)) := by
      rw [← hinter, hinter1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, or_false, false_or] at he1_in he2_in
    exact Prod.ext he1_in he2_in
  · rintro ⟨e₀, ⟨h1, h2, hinter⟩, _⟩
    rcases (isLeadingCycleWalk_def _ _).mp h1 with ⟨_, _, hcE1, hm1_c, hm1_out, hV1, _⟩
    rcases (isLeadingCycleWalk_def _ _).mp h2 with ⟨_, _, hcE2, hm2_c, hm2_out, hV2, _⟩
    have he₀1 : e₀ ∈ w₁.edgeFinset := hcE1 (by simp)
    have he₀2 : e₀ ∈ w₂.edgeFinset := hcE2 (by simp)
    have hm1_eq : w₁.edgeMult e₀ = 2 := by simpa using hm1_c e₀ (by simp)
    have hm2_eq : w₂.edgeMult e₀ = 2 := by simpa using hm2_c e₀ (by simp)
    have htree_w : ∀ {p : ℕ} (hp : 0 < p) (w : BipartiteClosedWalk R C p),
        w.vertexFinset.card = p + 1 → (∀ e ∈ w.edgeFinset, 2 ≤ w.edgeMult e) →
        w.edgeFinset.card = p ∧ ∀ e ∈ w.edgeFinset, w.edgeMult e = 2 := by
      intro p hp w hVw hmult
      have hEV : edgeEndpoints w.edgeFinset ⊆ w.vertexFinset := by rw [edgeEndpoints_edgeFinset]
      have hleV :=
        card_le_card_edgeFinset_add_one_of_connected hEV (w.connected_induce_vertexFinset hp)
      have hsum : 2 * w.edgeFinset.card ≤ 2 * p := by
        rw [← w.sum_edgeMult_eq]
        calc 2 * w.edgeFinset.card = ∑ _e ∈ w.edgeFinset, 2 := by simp [mul_comm]
          _ ≤ ∑ e ∈ w.edgeFinset, w.edgeMult e := Finset.sum_le_sum hmult
      have hcardE : w.edgeFinset.card = p := by omega
      have hsum_eq : ∑ _e ∈ w.edgeFinset, 2 = ∑ e ∈ w.edgeFinset, w.edgeMult e := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, hcardE, w.sum_edgeMult_eq]
      exact ⟨hcardE, fun e he ↦ ((Finset.sum_eq_sum_iff_of_le hmult).mp hsum_eq e he).symm⟩
    obtain ⟨hE1, hm1_all⟩ := htree_w hp₁ w₁ hV1 fun e he ↦ by
      by_cases hee₀ : e = e₀
      · subst hee₀; omega
      · exact hm1_out e he (by simpa using hee₀)
    obtain ⟨hE2, hm2_all⟩ := htree_w hp₂ w₂ hV2 fun e he ↦ by
      by_cases hee₀ : e = e₀
      · subst hee₀; omega
      · exact hm2_out e he (by simpa using hee₀)
    have hinterE : w₁.edgeFinset ∩ w₂.edgeFinset = {e₀} := by
      ext e; simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨he1, he2⟩
        have h1' : Sum.inl e.1 ∈ ({Sum.inl e₀.1, Sum.inr e₀.2} : Finset (R ⊕ C)) :=
          hinter ▸ Finset.mem_inter.mpr ⟨w₁.inl_mem_vertexFinset_of_mem_edgeFinset he1,
            w₂.inl_mem_vertexFinset_of_mem_edgeFinset he2⟩
        have h2' : Sum.inr e.2 ∈ ({Sum.inl e₀.1, Sum.inr e₀.2} : Finset (R ⊕ C)) :=
          hinter ▸ Finset.mem_inter.mpr ⟨w₁.inr_mem_vertexFinset_of_mem_edgeFinset he1,
            w₂.inr_mem_vertexFinset_of_mem_edgeFinset he2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, or_false, false_or] at h1' h2'
        exact Prod.ext h1' h2'
      · rintro rfl; exact ⟨he₀1, he₀2⟩
    have hV_un : (w₁.vertexFinset ∪ w₂.vertexFinset).card = p₁ + p₂ := by
      have hcu := Finset.card_union_add_card_inter w₁.vertexFinset w₂.vertexFinset
      rw [hV1, hV2, hinter, Finset.card_pair (by simp)] at hcu; omega
    have hE_un : (w₁.edgeFinset ∪ w₂.edgeFinset).card + 1 = p₁ + p₂ := by
      have hcu := Finset.card_union_add_card_inter w₁.edgeFinset w₂.edgeFinset
      rw [hE1, hE2, hinterE, Finset.card_singleton] at hcu; omega
    have hEV : edgeEndpoints (w₁.edgeFinset ∪ w₂.edgeFinset) ⊆
        w₁.vertexFinset ∪ w₂.vertexFinset := fun v hv ↦ by
      rcases (mem_edgeEndpoints _ v).mp hv with ⟨r, c, hrc, rfl | rfl⟩
      · rcases Finset.mem_union.mp hrc with h | h
        · exact Finset.mem_union_left _ (w₁.inl_mem_vertexFinset_of_mem_edgeFinset h)
        · exact Finset.mem_union_right _ (w₂.inl_mem_vertexFinset_of_mem_edgeFinset h)
      · rcases Finset.mem_union.mp hrc with h | h
        · exact Finset.mem_union_left _ (w₁.inr_mem_vertexFinset_of_mem_edgeFinset h)
        · exact Finset.mem_union_right _ (w₂.inr_mem_vertexFinset_of_mem_edgeFinset h)
    have hconn : ((bipartiteEdgeGraph (w₁.edgeFinset ∪ w₂.edgeFinset)).induce
        ((w₁.vertexFinset ∪ w₂.vertexFinset : Finset (R ⊕ C)) : Set (R ⊕ C))).Connected :=
      { preconnected := fun u v ↦ by
          rw [reachable_induce_bipartiteEdgeGraph_iff hEV]
          have hroot : ∀ x ∈ w₁.vertexFinset ∪ w₂.vertexFinset,
              (bipartiteEdgeGraph (w₁.edgeFinset ∪ w₂.edgeFinset)).Reachable (Sum.inl e₀.1) x := by
            intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
            · exact w₁.reachable_of_mem_vertexFinset hp₁ Finset.subset_union_left
                (w₁.inl_mem_vertexFinset_of_mem_edgeFinset he₀1) hx1
            · exact w₂.reachable_of_mem_vertexFinset hp₂ Finset.subset_union_right
                (w₂.inl_mem_vertexFinset_of_mem_edgeFinset he₀2) hx2
          exact (hroot u.val u.property).symm.trans (hroot v.val v.property)
        nonempty := ⟨⟨Sum.inl e₀.1,
          Finset.mem_union_left _ (w₁.inl_mem_vertexFinset_of_mem_edgeFinset he₀1)⟩⟩ }
    have hT := isTree_induce_bipartiteEdgeGraph_of_card_eq hEV hconn (hE_un.trans hV_un.symm)
    refine ⟨hT, hV_un, hE_un, hV1, hV2, e₀, Finset.mem_union_left _ he₀1, hm1_eq, hm2_eq,
      hinter, fun e he hne ↦ ?_⟩
    rcases Finset.mem_union.mp he with he1 | he2
    · have hnot2 : e ∉ w₂.edgeFinset := fun h ↦
        hne (Finset.mem_singleton.mp (hinterE ▸ Finset.mem_inter.mpr ⟨he1, h⟩))
      exact Or.inl ⟨hm1_all e he1, (w₂.edgeMult_eq_zero_iff_notMem e).mpr hnot2⟩
    · have hnot1 : e ∉ w₁.edgeFinset := fun h ↦
        hne (Finset.mem_singleton.mp (hinterE ▸ Finset.mem_inter.mpr ⟨h, he2⟩))
      exact Or.inr ⟨(w₁.edgeMult_eq_zero_iff_notMem e).mpr hnot1, hm2_all e he2⟩

private lemma rowFinset_subset_of_isLeadingCycleWalk [DecidableEq R] [DecidableEq C]
    {r p : ℕ} {c : BipartiteClosedWalk R C r} {w : BipartiteClosedWalk R C p}
    (hw : IsLeadingCycleWalk c w) : c.rowFinset ⊆ w.rowFinset := by
  intro x hx
  rcases (BipartiteClosedWalk.mem_rowFinset c x).mp hx with ⟨t, rfl⟩
  have hmem := ((isLeadingCycleWalk_def c w).mp hw).2.2.1 (c.evenEdge_mem_edgeFinset t)
  rw [BipartiteClosedWalk.edgeFinset_def, Finset.mem_union, Finset.mem_image,
    Finset.mem_image] at hmem
  rcases hmem with ⟨k, _, hk⟩ | ⟨k, _, hk⟩ <;>
    exact (BipartiteClosedWalk.mem_rowFinset w _).mpr ⟨k, congrArg Prod.fst hk⟩

private lemma colFinset_subset_of_isLeadingCycleWalk [DecidableEq R] [DecidableEq C]
    {r p : ℕ} {c : BipartiteClosedWalk R C r} {w : BipartiteClosedWalk R C p}
    (hw : IsLeadingCycleWalk c w) : c.colFinset ⊆ w.colFinset := by
  intro y hy
  rcases (BipartiteClosedWalk.mem_colFinset c y).mp hy with ⟨t, rfl⟩
  have hmem := ((isLeadingCycleWalk_def c w).mp hw).2.2.1 (c.evenEdge_mem_edgeFinset t)
  rw [BipartiteClosedWalk.edgeFinset_def, Finset.mem_union, Finset.mem_image,
    Finset.mem_image] at hmem
  rcases hmem with ⟨k, _, hk⟩ | ⟨k, _, hk⟩
  · exact (BipartiteClosedWalk.mem_colFinset w _).mpr ⟨k, congrArg Prod.snd hk⟩
  · exact (BipartiteClosedWalk.mem_colFinset w _).mpr ⟨nextIdx k, congrArg Prod.snd hk⟩

private lemma card_disjoint_leadingCycleWalk_pair_bounds [DecidableEq R] [DecidableEq C]
    {p₁ p₂ r : ℕ} (hr : 1 ≤ r) (hrp1 : r ≤ p₁) (hrp2 : r ≤ p₂)
    (R₁ R₂ : Finset R) (C₁ C₂ : Finset C)
    (c c' : BipartiteClosedWalk R C r)
    [DecidablePred (IsLeadingCycleWalk c : BipartiteClosedWalk R C p₁ → Prop)]
    [DecidablePred (IsLeadingCycleWalk c' : BipartiteClosedWalk R C p₂ → Prop)]
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col)
    (hrow' : Function.Injective c'.row) (hcol' : Function.Injective c'.col)
    (hcR : c'.rowFinset = c.rowFinset) (hcC : c'.colFinset = c.colFinset)
    (hc_in₂ : c.rowFinset ⊆ R₂ ∧ c.colFinset ⊆ C₂) :
    let n₁ := ((walksOn R₁ C₁ p₁).filter fun w₁ ↦ IsLeadingCycleWalk c w₁).card
    let sumLo := ∑ S : CycleTreeForest Unit Unit r (p₂ - r),
      (R₂.card - (p₁ + r)).descFactorial S.newRows.length *
        (C₂.card - (p₁ + r)).descFactorial S.newCols.length
    let sumHi := ∑ S : CycleTreeForest Unit Unit r (p₂ - r),
      (R₂.card - r).descFactorial S.newRows.length *
        (C₂.card - r).descFactorial S.newCols.length
    let N := ((walksOn R₁ C₁ p₁ ×ˢ walksOn R₂ C₂ p₂).filter fun w ↦
      IsLeadingCycleWalk c w.1 ∧ IsLeadingCycleWalk c' w.2 ∧
        w.1.vertexFinset ∩ w.2.vertexFinset = c.vertexFinset).card
    n₁ * (p₂ * sumLo) ≤ N ∧ N ≤ n₁ * (p₂ * sumHi) := by
  intro n₁ sumLo sumHi N
  have hN_sum : N = ∑ w₁ ∈ (walksOn R₁ C₁ p₁).filter (IsLeadingCycleWalk c),
      ((walksOn (R₂ \ (w₁.rowFinset \ c.rowFinset))
        (C₂ \ (w₁.colFinset \ c.colFinset)) p₂).filter (IsLeadingCycleWalk c')).card := by
    dsimp only [N]; rw [Finset.card_filter, Finset.sum_product]
    have hsplit : ∀ w₁ ∈ walksOn R₁ C₁ p₁,
        (∑ w₂ ∈ walksOn R₂ C₂ p₂,
          if IsLeadingCycleWalk c w₁ ∧ IsLeadingCycleWalk c' w₂ ∧
              w₁.vertexFinset ∩ w₂.vertexFinset = c.vertexFinset then 1 else 0) =
        (if IsLeadingCycleWalk c w₁ then
          ((walksOn (R₂ \ (w₁.rowFinset \ c.rowFinset))
            (C₂ \ (w₁.colFinset \ c.colFinset)) p₂).filter (IsLeadingCycleWalk c')).card
        else 0) := by
      intro w₁ hw₁; split_ifs with hw1_lead
      · rw [← Finset.card_filter]; refine Finset.card_bij (fun w₂ _ ↦ w₂)
          ?_ (fun _ _ _ _ h ↦ h) ?_
        · intro w₂ hw₂
          rcases Finset.mem_filter.mp hw₂ with ⟨hw₂_mem, _, hcond1, hcond2⟩
          rw [mem_walksOn] at hw₂_mem
          refine Finset.mem_filter.mpr ⟨mem_walksOn.mpr
            ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨hw₂_mem.1 hx, fun hxd ↦ ?_⟩,
             fun y hy ↦ Finset.mem_sdiff.mpr ⟨hw₂_mem.2 hy, fun hyd ↦ ?_⟩⟩, hcond1⟩
          · rcases (BipartiteClosedWalk.mem_rowFinset w₁ x).mp
              (Finset.mem_sdiff.mp hxd).1 with ⟨t₁, ht₁⟩
            rcases (BipartiteClosedWalk.mem_rowFinset w₂ x).mp hx with ⟨t₂, ht₂⟩
            have hx_in : Sum.inl x ∈ w₁.vertexFinset ∩ w₂.vertexFinset :=
              Finset.mem_inter.mpr
                ⟨ht₁ ▸ w₁.inl_mem_vertexFinset t₁, ht₂ ▸ w₂.inl_mem_vertexFinset t₂⟩
            rw [hcond2, BipartiteClosedWalk.mem_vertexFinset] at hx_in
            rcases hx_in with ⟨t, ht⟩ | ⟨_, ht⟩
            · exact (Finset.mem_sdiff.mp hxd).2
                ((BipartiteClosedWalk.mem_rowFinset c x).mpr ⟨t, (Sum.inl.inj ht).symm⟩)
            · cases ht
          · rcases (BipartiteClosedWalk.mem_colFinset w₁ y).mp
              (Finset.mem_sdiff.mp hyd).1 with ⟨t₁, ht₁⟩
            rcases (BipartiteClosedWalk.mem_colFinset w₂ y).mp hy with ⟨t₂, ht₂⟩
            have hy_in : Sum.inr y ∈ w₁.vertexFinset ∩ w₂.vertexFinset :=
              Finset.mem_inter.mpr
                ⟨ht₁ ▸ w₁.inr_mem_vertexFinset t₁, ht₂ ▸ w₂.inr_mem_vertexFinset t₂⟩
            rw [hcond2, BipartiteClosedWalk.mem_vertexFinset] at hy_in
            rcases hy_in with ⟨_, ht⟩ | ⟨t, ht⟩
            · cases ht
            · exact (Finset.mem_sdiff.mp hyd).2
                ((BipartiteClosedWalk.mem_colFinset c y).mpr ⟨t, (Sum.inr.inj ht).symm⟩)
        · intro w₂ hw₂
          rcases Finset.mem_filter.mp hw₂ with ⟨hw₂_mem, hcond⟩
          rw [mem_walksOn] at hw₂_mem
          refine ⟨w₂, Finset.mem_filter.mpr ⟨mem_walksOn.mpr ⟨hw₂_mem.1.trans Finset.sdiff_subset,
            hw₂_mem.2.trans Finset.sdiff_subset⟩, hw1_lead, hcond, ?_⟩, rfl⟩
          have hinter : w₁.vertexFinset ∩ w₂.vertexFinset = c.vertexFinset := by
            apply Finset.Subset.antisymm
            · intro v hv; rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
              rcases (BipartiteClosedWalk.mem_vertexFinset w₂ v).mp hv2 with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · have h2 := (Finset.mem_sdiff.mp
                  (hw₂_mem.1 ((BipartiteClosedWalk.mem_rowFinset w₂ _).mpr ⟨t, rfl⟩))).2
                by_cases hc : w₂.row t ∈ c.rowFinset
                · rcases (BipartiteClosedWalk.mem_rowFinset c _).mp hc with ⟨k, hk⟩
                  rw [← hk]; exact c.inl_mem_vertexFinset k
                · exfalso; apply h2; rw [Finset.mem_sdiff]; refine ⟨?_, hc⟩
                  rcases (BipartiteClosedWalk.mem_vertexFinset w₁ _).mp hv1 with ⟨k, hk⟩ | ⟨_, hk⟩
                  · exact (BipartiteClosedWalk.mem_rowFinset w₁ _).mpr ⟨k, (Sum.inl.inj hk).symm⟩
                  · cases hk
              · have h2 := (Finset.mem_sdiff.mp
                  (hw₂_mem.2 ((BipartiteClosedWalk.mem_colFinset w₂ _).mpr ⟨t, rfl⟩))).2
                by_cases hc : w₂.col t ∈ c.colFinset
                · rcases (BipartiteClosedWalk.mem_colFinset c _).mp hc with ⟨k, hk⟩
                  rw [← hk]; exact c.inr_mem_vertexFinset k
                · exfalso; apply h2; rw [Finset.mem_sdiff]; refine ⟨?_, hc⟩
                  rcases (BipartiteClosedWalk.mem_vertexFinset w₁ _).mp hv1 with ⟨_, hk⟩ | ⟨k, hk⟩
                  · cases hk
                  · exact (BipartiteClosedWalk.mem_colFinset w₁ _).mpr ⟨k, (Sum.inr.inj hk).symm⟩
            · have hc1 : c.edgeFinset ⊆ w₁.edgeFinset :=
                ((isLeadingCycleWalk_def c w₁).mp hw1_lead).2.2.1
              have hc2 : c'.edgeFinset ⊆ w₂.edgeFinset :=
                ((isLeadingCycleWalk_def c' w₂).mp hcond).2.2.1
              have hcv1 : c.vertexFinset ⊆ w₁.vertexFinset := by
                rw [← edgeEndpoints_edgeFinset c, ← edgeEndpoints_edgeFinset w₁]
                exact edgeEndpoints_mono hc1
              have hcv2 : c.vertexFinset ⊆ w₂.vertexFinset := by
                have hcV : c.vertexFinset = c'.vertexFinset := by
                  ext v; simp only [BipartiteClosedWalk.mem_vertexFinset]
                  constructor <;> rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
                  · have hmem : c.row t ∈ c'.rowFinset := by
                      rw [hcR]; exact (BipartiteClosedWalk.mem_rowFinset c _).mpr ⟨t, rfl⟩
                    rcases (BipartiteClosedWalk.mem_rowFinset c' _).mp hmem with ⟨k, hk⟩
                    exact Or.inl ⟨k, congrArg Sum.inl hk.symm⟩
                  · have hmem : c.col t ∈ c'.colFinset := by
                      rw [hcC]; exact (BipartiteClosedWalk.mem_colFinset c _).mpr ⟨t, rfl⟩
                    rcases (BipartiteClosedWalk.mem_colFinset c' _).mp hmem with ⟨k, hk⟩
                    exact Or.inr ⟨k, congrArg Sum.inr hk.symm⟩
                  · have hmem : c'.row t ∈ c.rowFinset := by
                      rw [← hcR]; exact (BipartiteClosedWalk.mem_rowFinset c' _).mpr ⟨t, rfl⟩
                    rcases (BipartiteClosedWalk.mem_rowFinset c _).mp hmem with ⟨k, hk⟩
                    exact Or.inl ⟨k, congrArg Sum.inl hk.symm⟩
                  · have hmem : c'.col t ∈ c.colFinset := by
                      rw [← hcC]; exact (BipartiteClosedWalk.mem_colFinset c' _).mpr ⟨t, rfl⟩
                    rcases (BipartiteClosedWalk.mem_colFinset c _).mp hmem with ⟨k, hk⟩
                    exact Or.inr ⟨k, congrArg Sum.inr hk.symm⟩
                rw [hcV, ← edgeEndpoints_edgeFinset c', ← edgeEndpoints_edgeFinset w₂]
                exact edgeEndpoints_mono hc2
              exact Finset.subset_inter hcv1 hcv2
          exact hinter
      · simp [hw1_lead]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter]
  have hterm : ∀ w₁ ∈ (walksOn R₁ C₁ p₁).filter (IsLeadingCycleWalk c),
      p₂ * sumLo ≤ ((walksOn (R₂ \ (w₁.rowFinset \ c.rowFinset))
        (C₂ \ (w₁.colFinset \ c.colFinset)) p₂).filter (IsLeadingCycleWalk c')).card ∧
      ((walksOn (R₂ \ (w₁.rowFinset \ c.rowFinset))
        (C₂ \ (w₁.colFinset \ c.colFinset)) p₂).filter (IsLeadingCycleWalk c')).card ≤
          p₂ * sumHi := by
    intro w₁ hw₁
    have hw1_lead := (Finset.mem_filter.mp hw₁).2
    have hcR2 : c'.rowFinset ⊆ R₂ \ (w₁.rowFinset \ c.rowFinset) := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨hc_in₂.1 (hcR ▸ hx), fun hxd ↦ (Finset.mem_sdiff.mp hxd).2 (hcR ▸ hx)⟩
    have hcC2 : c'.colFinset ⊆ C₂ \ (w₁.colFinset \ c.colFinset) := fun y hy ↦
      Finset.mem_sdiff.mpr ⟨hc_in₂.2 (hcC ▸ hy), fun hyd ↦ (Finset.mem_sdiff.mp hyd).2 (hcC ▸ hy)⟩
    rw [card_leadingCycleWalk_eq hr hrp2 _ _ c' hrow' hcol' hcR2 hcC2]
    have hV_le : (w₁.rowFinset \ c.rowFinset).card ≤ p₁ ∧
        (w₁.colFinset \ c.colFinset).card ≤ p₁ := by
      have hcard1 : w₁.vertexFinset.card = p₁ + r :=
        ((isLeadingCycleWalk_def c w₁).mp hw1_lead).2.2.2.2.2.1
      rw [w₁.card_vertexFinset_eq_rowFinset_add_colFinset] at hcard1
      have hrow_c : c.rowFinset ⊆ w₁.rowFinset := rowFinset_subset_of_isLeadingCycleWalk hw1_lead
      have hcol_c : c.colFinset ⊆ w₁.colFinset := colFinset_subset_of_isLeadingCycleWalk hw1_lead
      have hcR_card : c.rowFinset.card = r := card_rowFinset_of_injective c hrow
      have hcC_card : c.colFinset.card = r := card_colFinset_of_injective c hcol
      have h1 := Finset.card_sdiff_of_subset hrow_c
      have h2 := Finset.card_sdiff_of_subset hcol_c
      rw [hcR_card] at h1; rw [hcC_card] at h2
      have h1' : r ≤ w₁.rowFinset.card := hcR_card ▸ Finset.card_le_card hrow_c
      have h2' : r ≤ w₁.colFinset.card := hcC_card ▸ Finset.card_le_card hcol_c
      omega
    have hR2_lo : R₂.card - (p₁ + r) ≤ (R₂ \ (w₁.rowFinset \ c.rowFinset)).card - r := by
      have := Finset.le_card_sdiff (w₁.rowFinset \ c.rowFinset) R₂; omega
    have hR2_hi : (R₂ \ (w₁.rowFinset \ c.rowFinset)).card - r ≤ R₂.card - r := by
      have := Finset.card_le_card (Finset.sdiff_subset (s := R₂) (t := w₁.rowFinset \ c.rowFinset))
      omega
    have hC2_lo : C₂.card - (p₁ + r) ≤ (C₂ \ (w₁.colFinset \ c.colFinset)).card - r := by
      have := Finset.le_card_sdiff (w₁.colFinset \ c.colFinset) C₂; omega
    have hC2_hi : (C₂ \ (w₁.colFinset \ c.colFinset)).card - r ≤ C₂.card - r := by
      have := Finset.card_le_card (Finset.sdiff_subset (s := C₂) (t := w₁.colFinset \ c.colFinset))
      omega
    constructor <;> refine Nat.mul_le_mul_left p₂ (Finset.sum_le_sum fun S _ ↦
      Nat.mul_le_mul (Nat.descFactorial_le _ (by first | exact hR2_lo | exact hR2_hi))
        (Nat.descFactorial_le _ (by first | exact hC2_lo | exact hC2_hi)))
  rw [hN_sum]; constructor
  · calc n₁ * (p₂ * sumLo)
        = ∑ _w₁ ∈ (walksOn R₁ C₁ p₁).filter (IsLeadingCycleWalk c), p₂ * sumLo := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun w₁ hw₁ ↦ (hterm w₁ hw₁).1
  · calc _ ≤ ∑ _w₁ ∈ (walksOn R₁ C₁ p₁).filter (IsLeadingCycleWalk c), p₂ * sumHi :=
            Finset.sum_le_sum fun w₁ hw₁ ↦ (hterm w₁ hw₁).2
      _ = n₁ * (p₂ * sumHi) := by rw [Finset.sum_const, smul_eq_mul]

/-- **Asymptotic Type 1 (tree pair) walk count**: normalized by `L ^ (p₁ + p₂)`, the number of
`IsTreePair` pairs converges to `p₁ * p₂ * μ₁₂ * ν₁₂ * W_{p₁, 1}(μ₁, ν₁) * W_{p₂, 1}(μ₂, ν₂)`.
-/
theorem tendsto_card_treePair_div_pow
    {R C : ℕ → Type*} [∀ L, DecidableEq (R L)] [∀ L, DecidableEq (C L)]
    {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (R₁ R₂ : ∀ L, Finset (R L)) (C₁ C₂ : ∀ L, Finset (C L))
    [hdec : ∀ L, DecidablePred fun w :
      BipartiteClosedWalk (R L) (C L) p₁ × BipartiteClosedWalk (R L) (C L) p₂ ↦
        IsTreePair w.1 w.2]
    {μ₁ ν₁ μ₂ ν₂ μ₁₂ ν₁₂ : ℝ}
    (hR₁ : Tendsto (fun L : ℕ ↦ ((R₁ L).card : ℝ) / L) atTop (𝓝 μ₁))
    (hC₁ : Tendsto (fun L : ℕ ↦ ((C₁ L).card : ℝ) / L) atTop (𝓝 ν₁))
    (hR₂ : Tendsto (fun L : ℕ ↦ ((R₂ L).card : ℝ) / L) atTop (𝓝 μ₂))
    (hC₂ : Tendsto (fun L : ℕ ↦ ((C₂ L).card : ℝ) / L) atTop (𝓝 ν₂))
    (hR₁₂ : Tendsto (fun L : ℕ ↦ (((R₁ L ∩ R₂ L).card : ℝ) / L)) atTop (𝓝 μ₁₂))
    (hC₁₂ : Tendsto (fun L : ℕ ↦ (((C₁ L ∩ C₂ L).card : ℝ) / L)) atTop (𝓝 ν₁₂)) :
    Tendsto (fun L : ℕ ↦
      (((walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂).filter fun w ↦
        IsTreePair w.1 w.2).card : ℝ) / (L : ℝ) ^ (p₁ + p₂))
      atTop
      (𝓝 ((p₁ : ℝ) * p₂ * μ₁₂ * ν₁₂ *
        narayanaWalkWeight p₁ 1 μ₁ ν₁ * narayanaWalkWeight p₂ 1 μ₂ ν₂)) := by
  have hfilt_eq (L : ℕ) :
      ((walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂).filter fun w ↦
        IsTreePair w.1 w.2) =
      @Finset.filter _ (fun w ↦ IsTreePair w.1 w.2) (Classical.decPred _)
        (walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂) := by
    ext; simp only [Finset.mem_filter]
  simp_rw [hfilt_eq]
  clear hfilt_eq hdec
  classical
  let loSeq : ℕ → ℕ := fun L ↦
    (R₁ L ∩ R₂ L).card * (C₁ L ∩ C₂ L).card *
      (p₁ * ∑ S : CycleTreeForest Unit Unit 1 (p₁ - 1),
        ((R₁ L).card - 1).descFactorial S.newRows.length *
          ((C₁ L).card - 1).descFactorial S.newCols.length) *
      (p₂ * ∑ S : CycleTreeForest Unit Unit 1 (p₂ - 1),
        ((R₂ L).card - (p₁ + 1)).descFactorial S.newRows.length *
          ((C₂ L).card - (p₁ + 1)).descFactorial S.newCols.length)
  let hiSeq : ℕ → ℕ := fun L ↦
    (R₁ L ∩ R₂ L).card * (C₁ L ∩ C₂ L).card *
      (p₁ * ∑ S : CycleTreeForest Unit Unit 1 (p₁ - 1),
        ((R₁ L).card - 1).descFactorial S.newRows.length *
          ((C₁ L).card - 1).descFactorial S.newCols.length) *
      (p₂ * ∑ S : CycleTreeForest Unit Unit 1 (p₂ - 1),
        ((R₂ L).card - 1).descFactorial S.newRows.length *
          ((C₂ L).card - 1).descFactorial S.newCols.length)
  have hbounds : ∀ L : ℕ,
      loSeq L ≤ ((walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂).filter fun w ↦
        IsTreePair w.1 w.2).card ∧
      ((walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂).filter fun w ↦
        IsTreePair w.1 w.2).card ≤ hiSeq L := by
    intro L
    let S₁₂ := (R₁ L ∩ R₂ L) ×ˢ (C₁ L ∩ C₂ L)
    let P := walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂
    have hpart : (P.filter fun w ↦ IsTreePair w.1 w.2).card =
        ∑ e₀ ∈ S₁₂, (P.filter fun w ↦
          IsLeadingCycleWalk (singleEdgeWalk e₀.1 e₀.2) w.1 ∧
          IsLeadingCycleWalk (singleEdgeWalk e₀.1 e₀.2) w.2 ∧
          w.1.vertexFinset ∩ w.2.vertexFinset = {Sum.inl e₀.1, Sum.inr e₀.2}).card := by
      have hcard : (P.filter fun w ↦ IsTreePair w.1 w.2).card =
          (S₁₂.sigma fun e₀ ↦ P.filter fun w ↦
            IsLeadingCycleWalk (singleEdgeWalk e₀.1 e₀.2) w.1 ∧
            IsLeadingCycleWalk (singleEdgeWalk e₀.1 e₀.2) w.2 ∧
            w.1.vertexFinset ∩ w.2.vertexFinset = {Sum.inl e₀.1, Sum.inr e₀.2}).card := by
        refine Finset.card_bij (fun w hw ↦
          let he := (isTreePair_iff_existsUnique_leading hp₁ hp₂ w.1 w.2).mp
            (Finset.mem_filter.mp hw).2
          ⟨Classical.choose he, w⟩) ?_ ?_ ?_
        · intro w hw
          have hmem := (Finset.mem_filter.mp hw).1
          have he := (isTreePair_iff_existsUnique_leading hp₁ hp₂ w.1 w.2).mp
            (Finset.mem_filter.mp hw).2
          have hspec := (Classical.choose_spec he).1
          set e₀ := Classical.choose he
          have he₀_r : e₀.1 ∈ (singleEdgeWalk e₀.1 e₀.2).rowFinset := by simp
          have he₀_c : e₀.2 ∈ (singleEdgeWalk e₀.1 e₀.2).colFinset := by simp
          have he₀1 : e₀.1 ∈ R₁ L ∩ R₂ L :=
            Finset.mem_inter.mpr
              ⟨(mem_walksOn.mp (Finset.mem_product.mp hmem).1).1
                  (rowFinset_subset_of_isLeadingCycleWalk hspec.1 he₀_r),
               (mem_walksOn.mp (Finset.mem_product.mp hmem).2).1
                  (rowFinset_subset_of_isLeadingCycleWalk hspec.2.1 he₀_r)⟩
          have he₀2 : e₀.2 ∈ C₁ L ∩ C₂ L :=
            Finset.mem_inter.mpr
              ⟨(mem_walksOn.mp (Finset.mem_product.mp hmem).1).2
                  (colFinset_subset_of_isLeadingCycleWalk hspec.1 he₀_c),
               (mem_walksOn.mp (Finset.mem_product.mp hmem).2).2
                  (colFinset_subset_of_isLeadingCycleWalk hspec.2.1 he₀_c)⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨he₀1, he₀2⟩,
            Finset.mem_filter.mpr ⟨hmem, hspec⟩⟩
        · intro _ _ _ _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
        · rintro ⟨e₀, w⟩ hw
          rcases Finset.mem_sigma.mp hw with ⟨_, hw'⟩
          dsimp only at hw'
          rcases Finset.mem_filter.mp hw' with ⟨hwP, hspec⟩
          have htree : IsTreePair w.1 w.2 :=
            (isTreePair_iff_existsUnique_leading hp₁ hp₂ w.1 w.2).mpr ⟨e₀, hspec, fun e₁ h1 ↦ by
              have h1v : Sum.inl e₁.1 ∈ ({Sum.inl e₀.1, Sum.inr e₀.2} : Finset (R L ⊕ C L)) := by
                rw [← hspec.2.2, h1.2.2]; simp
              have h2v : Sum.inr e₁.2 ∈ ({Sum.inl e₀.1, Sum.inr e₀.2} : Finset (R L ⊕ C L)) := by
                rw [← hspec.2.2, h1.2.2]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
                reduceCtorEq, or_false, false_or] at h1v h2v
              exact Prod.ext h1v h2v⟩
          refine ⟨w, Finset.mem_filter.mpr ⟨hwP, htree⟩, ?_⟩
          have he := (isTreePair_iff_existsUnique_leading hp₁ hp₂ w.1 w.2).mp htree
          have huniq := (Classical.choose_spec he).2 e₀ hspec
          exact Sigma.ext huniq.symm (heq_of_eq rfl)
      rw [hcard, Finset.card_sigma]
    have hterm : ∀ e₀ ∈ S₁₂,
        (p₁ * ∑ S : CycleTreeForest Unit Unit 1 (p₁ - 1),
          ((R₁ L).card - 1).descFactorial S.newRows.length *
            ((C₁ L).card - 1).descFactorial S.newCols.length) *
        (p₂ * ∑ S : CycleTreeForest Unit Unit 1 (p₂ - 1),
          ((R₂ L).card - (p₁ + 1)).descFactorial S.newRows.length *
            ((C₂ L).card - (p₁ + 1)).descFactorial S.newCols.length) ≤
        (P.filter fun w ↦
          IsLeadingCycleWalk (singleEdgeWalk e₀.1 e₀.2) w.1 ∧
          IsLeadingCycleWalk (singleEdgeWalk e₀.1 e₀.2) w.2 ∧
          w.1.vertexFinset ∩ w.2.vertexFinset = {Sum.inl e₀.1, Sum.inr e₀.2}).card ∧
        (P.filter fun w ↦
          IsLeadingCycleWalk (singleEdgeWalk e₀.1 e₀.2) w.1 ∧
          IsLeadingCycleWalk (singleEdgeWalk e₀.1 e₀.2) w.2 ∧
          w.1.vertexFinset ∩ w.2.vertexFinset = {Sum.inl e₀.1, Sum.inr e₀.2}).card ≤
        (p₁ * ∑ S : CycleTreeForest Unit Unit 1 (p₁ - 1),
          ((R₁ L).card - 1).descFactorial S.newRows.length *
            ((C₁ L).card - 1).descFactorial S.newCols.length) *
        (p₂ * ∑ S : CycleTreeForest Unit Unit 1 (p₂ - 1),
          ((R₂ L).card - 1).descFactorial S.newRows.length *
            ((C₂ L).card - 1).descFactorial S.newCols.length) := by
      intro e₀ he₀
      rcases Finset.mem_product.mp he₀ with ⟨he₀1, he₀2⟩
      have hcR1 : (singleEdgeWalk e₀.1 e₀.2).rowFinset ⊆ R₁ L := by
        simpa using (Finset.mem_inter.mp he₀1).1
      have hcC1 : (singleEdgeWalk e₀.1 e₀.2).colFinset ⊆ C₁ L := by
        simpa using (Finset.mem_inter.mp he₀2).1
      have hcR2 : (singleEdgeWalk e₀.1 e₀.2).rowFinset ⊆ R₂ L := by
        simpa using (Finset.mem_inter.mp he₀1).2
      have hcC2 : (singleEdgeWalk e₀.1 e₀.2).colFinset ⊆ C₂ L := by
        simpa using (Finset.mem_inter.mp he₀2).2
      have hinjR : Function.Injective (singleEdgeWalk e₀.1 e₀.2).row := fun a b _ ↦ by
        fin_cases a; fin_cases b; rfl
      have hinjC : Function.Injective (singleEdgeWalk e₀.1 e₀.2).col := fun a b _ ↦ by
        fin_cases a; fin_cases b; rfl
      have hb := card_disjoint_leadingCycleWalk_pair_bounds le_rfl hp₁ hp₂ (R₁ L) (R₂ L)
        (C₁ L) (C₂ L) (singleEdgeWalk e₀.1 e₀.2) (singleEdgeWalk e₀.1 e₀.2)
        hinjR hinjC hinjR hinjC rfl rfl ⟨hcR2, hcC2⟩
      rw [card_leadingCycleWalk_eq le_rfl hp₁ (R₁ L) (C₁ L) _ hinjR hinjC hcR1 hcC1] at hb
      simpa using hb
    rw [hpart]; constructor
    · calc loSeq L = ∑ _e₀ ∈ S₁₂, _ := by
            simp only [loSeq, S₁₂, Finset.card_product, Finset.sum_const, smul_eq_mul, mul_assoc]
        _ ≤ _ := Finset.sum_le_sum fun e₀ he₀ ↦ (hterm e₀ he₀).1
    · calc _ ≤ ∑ _e₀ ∈ S₁₂, _ := Finset.sum_le_sum fun e₀ he₀ ↦ (hterm e₀ he₀).2
        _ = hiSeq L := by
            simp only [hiSeq, S₁₂, Finset.card_product, Finset.sum_const, smul_eq_mul, mul_assoc]
  have hlim_lo : Tendsto (fun L : ℕ ↦ (loSeq L : ℝ) / (L : ℝ) ^ (p₁ + p₂)) atTop
      (𝓝 ((p₁ : ℝ) * p₂ * μ₁₂ * ν₁₂ *
        narayanaWalkWeight p₁ 1 μ₁ ν₁ * narayanaWalkWeight p₂ 1 μ₂ ν₂)) := by
    have heq : ∀ L : ℕ, (loSeq L : ℝ) / (L : ℝ) ^ (p₁ + p₂) =
        ((R₁ L ∩ R₂ L).card : ℝ) / L * (((C₁ L ∩ C₂ L).card : ℝ) / L) *
          ((p₁ : ℝ) * (((∑ S : CycleTreeForest Unit Unit 1 (p₁ - 1),
            ((R₁ L).card - 1).descFactorial S.newRows.length *
              ((C₁ L).card - 1).descFactorial S.newCols.length : ℕ) : ℝ) / (L : ℝ) ^ (p₁ - 1))) *
          ((p₂ : ℝ) * (((∑ S : CycleTreeForest Unit Unit 1 (p₂ - 1),
            ((R₂ L).card - (p₁ + 1)).descFactorial S.newRows.length *
              ((C₂ L).card - (p₁ + 1)).descFactorial S.newCols.length : ℕ) : ℝ) /
              (L : ℝ) ^ (p₂ - 1))) := fun L ↦ by
      have hexp : p₁ + p₂ = 1 + 1 + (p₁ - 1) + (p₂ - 1) := by omega
      simp only [loSeq]; push_cast
      conv_lhs => rw [hexp, pow_add, pow_add, pow_add, pow_one]
      ring
    simp_rw [heq]
    have hprod := (((hR₁₂.mul hC₁₂).mul ((tendsto_const_nhds (x := (p₁ : ℝ))).mul
      (tendsto_sum_descFactorial_div_pow le_rfl hp₁ (fun L ↦ (R₁ L).card - 1)
        (fun L ↦ (C₁ L).card - 1) (tendsto_nat_sub_div 1 hR₁) (tendsto_nat_sub_div 1 hC₁)))).mul
      ((tendsto_const_nhds (x := (p₂ : ℝ))).mul (tendsto_sum_descFactorial_div_pow le_rfl hp₂
        (fun L ↦ (R₂ L).card - (p₁ + 1)) (fun L ↦ (C₂ L).card - (p₁ + 1))
        (tendsto_nat_sub_div (p₁ + 1) hR₂) (tendsto_nat_sub_div (p₁ + 1) hC₂))))
    convert hprod using 2; ring
  have hlim_hi : Tendsto (fun L : ℕ ↦ (hiSeq L : ℝ) / (L : ℝ) ^ (p₁ + p₂)) atTop
      (𝓝 ((p₁ : ℝ) * p₂ * μ₁₂ * ν₁₂ *
        narayanaWalkWeight p₁ 1 μ₁ ν₁ * narayanaWalkWeight p₂ 1 μ₂ ν₂)) := by
    have heq : ∀ L : ℕ, (hiSeq L : ℝ) / (L : ℝ) ^ (p₁ + p₂) =
        ((R₁ L ∩ R₂ L).card : ℝ) / L * (((C₁ L ∩ C₂ L).card : ℝ) / L) *
          ((p₁ : ℝ) * (((∑ S : CycleTreeForest Unit Unit 1 (p₁ - 1),
            ((R₁ L).card - 1).descFactorial S.newRows.length *
              ((C₁ L).card - 1).descFactorial S.newCols.length : ℕ) : ℝ) / (L : ℝ) ^ (p₁ - 1))) *
          ((p₂ : ℝ) * (((∑ S : CycleTreeForest Unit Unit 1 (p₂ - 1),
            ((R₂ L).card - 1).descFactorial S.newRows.length *
              ((C₂ L).card - 1).descFactorial S.newCols.length : ℕ) : ℝ) / (L : ℝ) ^ (p₂ - 1))) :=
      fun L ↦ by
        have hexp : p₁ + p₂ = 1 + 1 + (p₁ - 1) + (p₂ - 1) := by omega
        simp only [hiSeq]; push_cast
        conv_lhs => rw [hexp, pow_add, pow_add, pow_add, pow_one]
        ring
    simp_rw [heq]
    have hprod := (((hR₁₂.mul hC₁₂).mul ((tendsto_const_nhds (x := (p₁ : ℝ))).mul
      (tendsto_sum_descFactorial_div_pow le_rfl hp₁ (fun L ↦ (R₁ L).card - 1)
        (fun L ↦ (C₁ L).card - 1) (tendsto_nat_sub_div 1 hR₁) (tendsto_nat_sub_div 1 hC₁)))).mul
      ((tendsto_const_nhds (x := (p₂ : ℝ))).mul (tendsto_sum_descFactorial_div_pow le_rfl hp₂
        (fun L ↦ (R₂ L).card - 1) (fun L ↦ (C₂ L).card - 1)
        (tendsto_nat_sub_div 1 hR₂) (tendsto_nat_sub_div 1 hC₂))))
    convert hprod using 2; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
    (Eventually.of_forall fun L ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hbounds L).1) (by positivity))
    (Eventually.of_forall fun L ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hbounds L).2) (by positivity))

private lemma isLeadingCycleWalk_or_reverse_of_unicyclic [DecidableEq R] [DecidableEq C]
    {p r : ℕ} (hr2 : 2 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (hrow : Function.Injective c.row)
    (hcol : Function.Injective c.col) {w : BipartiteClosedWalk R C p}
    (hcE : c.edgeFinset ⊆ w.edgeFinset) (hKmult : ∀ e ∈ c.edgeFinset, w.edgeMult e = 1)
    (hnotK : ∀ e ∈ w.edgeFinset, e ∉ c.edgeFinset → 2 ≤ w.edgeMult e)
    (hV : w.vertexFinset.card = p + r) :
    (IsLeadingCycleWalk c w ∨ IsLeadingCycleWalk c.reverse w) ∧
      ¬ (IsLeadingCycleWalk c w ∧ IsLeadingCycleWalk c.reverse w) := by
  have hr : 1 ≤ r := by omega
  let e₀ := c.evenEdge ⟨0, hr⟩
  have he₀ : e₀ ∈ c.edgeFinset := c.evenEdge_mem_edgeFinset ⟨0, hr⟩
  have hm1 := hKmult e₀ he₀
  rw [w.edgeMult_def] at hm1
  have hdisj_case : (∃ t, w.evenEdge t = e₀) ∨ (∃ t, w.oddEdge t = e₀) := by
    by_contra hnone; push Not at hnone
    have h1 : (Finset.univ.filter fun t : Fin p ↦ w.evenEdge t = e₀).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ ↦ hnone.1 t)
    have h2 : (Finset.univ.filter fun t : Fin p ↦ w.oddEdge t = e₀).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ ↦ hnone.2 t)
    omega
  have hrev_hit : ∀ s : Fin p, w.oddEdge s = e₀ → IsLeadingCycleWalk c.reverse w := by
    intro s hs
    have hw_rev : IsLeadingCycleWalk c w.reverse := by
      refine (isLeadingCycleWalk_def c w.reverse).mpr ⟨hr, hrp, by simpa using hcE,
        fun e he ↦ by simpa [show r ≠ 1 by omega] using hKmult e he,
        fun e he hec ↦ by simpa using hnotK e (by simpa using he) hec,
        by simpa using hV, fun _ ↦ ⟨BipartiteClosedWalk.revIdx s, by
          rw [BipartiteClosedWalk.reverse_evenEdge, BipartiteClosedWalk.revIdx_revIdx]; exact hs⟩⟩
    let sw := (leadingCycleWalkEquivShiftAnchor c hrow hcol) ⟨w.reverse, hw_rev⟩
    obtain ⟨_, u, _, _, _, _, hu_eq⟩ :=
      cycleVisitIndices_of_isAnchored hr hrp c hrow hcol sw.2.property
    have hu_last := hu_eq ⟨r - 1, by omega⟩
    have hsw_rev : sw.2.val = w.reverse.shift sw.1 := rfl
    rw [hsw_rev, BipartiteClosedWalk.shift_oddEdge, BipartiteClosedWalk.reverse_oddEdge] at hu_last
    have hce : c.oddEdge ⟨r - 1, by omega⟩ = c.reverse.evenEdge ⟨0, hr⟩ := by
      rw [BipartiteClosedWalk.reverse_evenEdge]; congr 1
    refine (isLeadingCycleWalk_def c.reverse w).mpr ⟨hr, hrp, by simpa using hcE,
      fun e he ↦ by
        rw [BipartiteClosedWalk.edgeFinset_reverse] at he
        simpa [show r ≠ 1 by omega] using hKmult e he,
      fun e he hec ↦ by rw [BipartiteClosedWalk.edgeFinset_reverse] at hec; exact hnotK e he hec,
      hV, fun _ ↦
        ⟨BipartiteClosedWalk.revIdx (BipartiteClosedWalk.addIdx sw.1 (u ⟨r - 1, by omega⟩)),
          hu_last.trans hce⟩⟩
  constructor
  · rcases hdisj_case with ⟨t, ht⟩ | ⟨s, hs⟩
    · left; exact (isLeadingCycleWalk_def c w).mpr ⟨hr, hrp, hcE,
        fun e he ↦ by simpa [show r ≠ 1 by omega] using hKmult e he, hnotK, hV,
        fun _ ↦ ⟨t, ht⟩⟩
    · right; exact hrev_hit s hs
  · rintro ⟨hl, hrl⟩
    let sw := (leadingCycleWalkEquivShiftAnchor c hrow hcol) ⟨w, hl⟩
    obtain ⟨_, u, _, _, _, _, hu_eq⟩ :=
      cycleVisitIndices_of_isAnchored hr hrp c hrow hcol sw.2.property
    have hu_last := hu_eq ⟨r - 1, by omega⟩
    have hsw : sw.2.val = w.shift sw.1 := rfl
    rw [hsw, BipartiteClosedWalk.shift_oddEdge] at hu_last
    have hce : c.oddEdge ⟨r - 1, by omega⟩ = c.reverse.evenEdge ⟨0, hr⟩ := by
      rw [BipartiteClosedWalk.reverse_evenEdge]; congr 1
    obtain ⟨t', ht'⟩ := ((isLeadingCycleWalk_def c.reverse w).mp hrl).2.2.2.2.2.2 hr
    have hm1' := hKmult _ (c.oddEdge_mem_edgeFinset ⟨r - 1, by omega⟩)
    rw [w.edgeMult_def] at hm1'
    have hpos_ev : 1 ≤ (Finset.univ.filter fun t : Fin p ↦
        w.evenEdge t = c.oddEdge ⟨r - 1, by omega⟩).card :=
      Finset.card_pos.mpr ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'.trans hce.symm⟩⟩
    have hpos_od : 1 ≤ (Finset.univ.filter fun t : Fin p ↦
        w.oddEdge t = c.oddEdge ⟨r - 1, by omega⟩).card :=
      Finset.card_pos.mpr ⟨BipartiteClosedWalk.addIdx sw.1 (u ⟨r - 1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_last⟩⟩
    omega

private lemma cycle_eq_shift_or_reverse_of_edgeFinset_eq [DecidableEq R] [DecidableEq C]
    {r : ℕ} (hr2 : 2 ≤ r) (c c₀ : BipartiteClosedWalk R C r)
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col)
    (hrow₀ : Function.Injective c₀.row) (hcol₀ : Function.Injective c₀.col)
    (hE : c.edgeFinset = c₀.edgeFinset) :
    ∃ s : Fin r, c = c₀.shift s ∨ c = c₀.reverse.shift s := by
  have hr : 0 < r := by omega
  have he0 : c.evenEdge ⟨0, hr⟩ ∈ c₀.edgeFinset := hE ▸ c.evenEdge_mem_edgeFinset ⟨0, hr⟩
  have hstep_match : ∀ c' : BipartiteClosedWalk R C r,
      Function.Injective c'.row → Function.Injective c'.col →
      c.edgeFinset = c'.edgeFinset → c.evenEdge ⟨0, hr⟩ = c'.evenEdge ⟨0, hr⟩ → c = c' := by
    intro c' hrow' hcol' hE' he0'
    have hrc : ∀ k : ℕ, (hk : k < r) →
        c.row ⟨k, hk⟩ = c'.row ⟨k, hk⟩ ∧ c.col ⟨k, hk⟩ = c'.col ⟨k, hk⟩ := by
      intro k hk; induction k with
      | zero => exact ⟨congrArg Prod.fst he0', congrArg Prod.snd he0'⟩
      | succ k ih =>
        obtain ⟨ihr, ihc⟩ := ih (by omega)
        have hodd_mem : c.oddEdge ⟨k, by omega⟩ ∈ c'.edgeFinset :=
          hE' ▸ c.oddEdge_mem_edgeFinset ⟨k, by omega⟩
        have hcol_eq : c.col ⟨k + 1, hk⟩ = c'.col ⟨k + 1, hk⟩ := by
          have hn : nextIdx (⟨k, by omega⟩ : Fin r) = ⟨k + 1, hk⟩ := nextIdx_eq_add_one _ hk
          rw [BipartiteClosedWalk.edgeFinset_def, Finset.mem_union, Finset.mem_image,
            Finset.mem_image] at hodd_mem
          rcases hodd_mem with ⟨m, _, hm⟩ | ⟨m, _, hm⟩
          · have hm_eq : m = ⟨k, by omega⟩ := hrow' ((congrArg Prod.fst hm).trans ihr)
            exfalso; have hcol_bad : c.col ⟨k + 1, hk⟩ = c.col ⟨k, by omega⟩ := by
              have h2 := congrArg Prod.snd hm
              rw [BipartiteClosedWalk.oddEdge_apply, hn] at h2
              exact h2.symm.trans (by rw [hm_eq]; exact ihc.symm)
            have hne : k + 1 = k := Fin.ext_iff.mp (hcol hcol_bad)
            omega
          · have hm_eq : m = ⟨k, by omega⟩ := hrow' ((congrArg Prod.fst hm).trans ihr)
            have h2 := congrArg Prod.snd hm
            simp only [BipartiteClosedWalk.oddEdge_apply, hm_eq, hn] at h2
            exact h2.symm
        have hev_mem : c.evenEdge ⟨k + 1, hk⟩ ∈ c'.edgeFinset :=
          hE' ▸ c.evenEdge_mem_edgeFinset ⟨k + 1, hk⟩
        have hrow_eq : c.row ⟨k + 1, hk⟩ = c'.row ⟨k + 1, hk⟩ := by
          rw [BipartiteClosedWalk.edgeFinset_def, Finset.mem_union, Finset.mem_image,
            Finset.mem_image] at hev_mem
          rcases hev_mem with ⟨m, _, hm⟩ | ⟨m, _, hm⟩
          · have hm_eq : m = ⟨k + 1, hk⟩ := hcol' ((congrArg Prod.snd hm).trans hcol_eq)
            exact (congrArg Prod.fst hm).symm.trans (hm_eq ▸ rfl)
          · have hn : nextIdx m = ⟨k + 1, hk⟩ := hcol' ((congrArg Prod.snd hm).trans hcol_eq)
            have hm_eq : m = ⟨k, by omega⟩ := nextIdx_injective r
              (hn.trans (nextIdx_eq_add_one (⟨k, by omega⟩ : Fin r) hk).symm)
            exfalso; have hrow_bad : c.row ⟨k + 1, hk⟩ = c.row ⟨k, by omega⟩ :=
              (congrArg Prod.fst hm).symm.trans (by rw [hm_eq]; exact ihr.symm)
            have hne : k + 1 = k := Fin.ext_iff.mp (hrow hrow_bad)
            omega
        exact ⟨hrow_eq, hcol_eq⟩
    ext k <;> [exact (hrc k.val k.isLt).1; exact (hrc k.val k.isLt).2]
  rw [BipartiteClosedWalk.edgeFinset_def, Finset.mem_union, Finset.mem_image,
    Finset.mem_image] at he0
  rcases he0 with ⟨s, _, hs⟩ | ⟨s, _, hs⟩
  · refine ⟨s, Or.inl (hstep_match (c₀.shift s)
      (fun _ _ h ↦ BipartiteClosedWalk.addIdx_injective s (hrow₀ h))
      (fun _ _ h ↦ BipartiteClosedWalk.addIdx_injective s (hcol₀ h))
      (by simpa using hE) (by simpa using hs.symm))⟩
  · refine ⟨BipartiteClosedWalk.revIdx s, Or.inr (hstep_match
      (c₀.reverse.shift (BipartiteClosedWalk.revIdx s))
      (fun _ _ h ↦ BipartiteClosedWalk.addIdx_injective _
        ((BipartiteClosedWalk.injective_reverse_row_iff c₀).mpr hrow₀ h))
      (fun _ _ h ↦ BipartiteClosedWalk.addIdx_injective _
        ((BipartiteClosedWalk.injective_reverse_col_iff c₀).mpr hcol₀ h))
      (by simpa using hE) (by
        rw [BipartiteClosedWalk.shift_evenEdge, BipartiteClosedWalk.addIdx_zero,
          BipartiteClosedWalk.reverse_evenEdge, BipartiteClosedWalk.revIdx_revIdx]
        exact hs.symm))⟩

private lemma isLeadingCycleWalk_shift_of_isLeading [DecidableEq R] [DecidableEq C]
    {p r : ℕ} (hr2 : 2 ≤ r) (c : BipartiteClosedWalk R C r)
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col)
    {w : BipartiteClosedWalk R C p} (hw : IsLeadingCycleWalk c w) (s : Fin r) :
    IsLeadingCycleWalk (c.shift s) w := by
  have hr : 1 ≤ r := by omega
  have hrp : r ≤ p := ((isLeadingCycleWalk_def c w).mp hw).2.1
  let sw := (leadingCycleWalkEquivShiftAnchor c hrow hcol) ⟨w, hw⟩
  obtain ⟨t, _, _, _, _, ht_eq, _⟩ :=
    cycleVisitIndices_of_isAnchored hr hrp c hrow hcol sw.2.property
  have hts := ht_eq s
  have hsw : sw.2.val = w.shift sw.1 := rfl
  rw [hsw, BipartiteClosedWalk.shift_evenEdge] at hts
  rcases (isLeadingCycleWalk_def c w).mp hw with ⟨_, _, hcE, hmc, hmo, hV, _⟩
  exact (isLeadingCycleWalk_def (c.shift s) w).mpr
    ⟨hr, hrp, by simpa using hcE, fun e he ↦ by simpa using hmc e (by simpa using he),
      fun e he hec ↦ hmo e he (by simpa using hec), hV,
      fun _ ↦ ⟨BipartiteClosedWalk.addIdx sw.1 (t s), by simpa using hts⟩⟩

private lemma isUnicyclicPairAt_double_count [DecidableEq R] [DecidableEq C] {p₁ p₂ r : ℕ}
    (hr2 : 2 ≤ r) (hrp1 : r ≤ p₁) (hrp2 : r ≤ p₂)
    (R₁ R₂ : Finset R) (C₁ C₂ : Finset C)
    (w₁ : BipartiteClosedWalk R C p₁) (hw₁ : w₁ ∈ walksOn R₁ C₁ p₁)
    (w₂ : BipartiteClosedWalk R C p₂) (hw₂ : w₂ ∈ walksOn R₂ C₂ p₂)
    [Decidable (IsUnicyclicPairAt w₁ w₂ r)]
    [∀ c : BipartiteClosedWalk R C r, Decidable (IsLeadingCycleWalk c w₁)]
    [∀ c : BipartiteClosedWalk R C r, Decidable (IsLeadingCycleWalk c w₂)] :
    ((injCyclesOn (R₁ ∩ R₂) (C₁ ∩ C₂) r).filter fun c ↦
      IsLeadingCycleWalk c w₁ ∧
      (IsLeadingCycleWalk c w₂ ∨ IsLeadingCycleWalk c.reverse w₂) ∧
      w₁.vertexFinset ∩ w₂.vertexFinset = c.vertexFinset).card =
      if IsUnicyclicPairAt w₁ w₂ r then r else 0 := by
  have hr : 1 ≤ r := by omega
  have hp₁ : 0 < p₁ := by omega
  have hp₂ : 0 < p₂ := by omega
  split_ifs with huni
  · classical
    rcases huni with ⟨_, _, _, hV, hE, hV1, hV2, K, c₀, hrow₀, hcol₀, rfl, hcE, hKcard, hinter,
      hKmult, hnotK, htree, hbridge, huniq⟩
    have hc1_lead := isLeadingCycleWalk_or_reverse_of_unicyclic hr2 hrp1 c₀ hrow₀ hcol₀
      (fun e he ↦ (BipartiteClosedWalk.mem_edgeFinset w₁ e).mpr (by have := (hKmult e he).1; omega))
      (fun e he ↦ (hKmult e he).1)
      (fun e he heK ↦ by
        rcases hnotK e (Finset.mem_union_left _ he) heK with ⟨h, _⟩ | ⟨h, _⟩
        · exact h.ge
        · exact absurd h (Nat.ne_of_gt ((BipartiteClosedWalk.mem_edgeFinset w₁ e).mp he))) hV1
    have hc2_lead := isLeadingCycleWalk_or_reverse_of_unicyclic hr2 hrp2 c₀ hrow₀ hcol₀
      (fun e he ↦ (BipartiteClosedWalk.mem_edgeFinset w₂ e).mpr (by have := (hKmult e he).2; omega))
      (fun e he ↦ (hKmult e he).2)
      (fun e he heK ↦ by
        rcases hnotK e (Finset.mem_union_right _ he) heK with ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd h (Nat.ne_of_gt ((BipartiteClosedWalk.mem_edgeFinset w₂ e).mp he))
        · exact h.ge) hV2
    let c₁ : BipartiteClosedWalk R C r := if IsLeadingCycleWalk c₀ w₁ then c₀ else c₀.reverse
    have hc1_w1 : IsLeadingCycleWalk c₁ w₁ := by
      dsimp only [c₁]; split_ifs with h
      · exact h
      · exact hc1_lead.1.resolve_left h
    have hc1_w2 : IsLeadingCycleWalk c₁ w₂ ∨ IsLeadingCycleWalk c₁.reverse w₂ := by
      dsimp only [c₁]; split_ifs
      · exact hc2_lead.1
      · rw [BipartiteClosedWalk.reverse_reverse]; exact hc2_lead.1.symm
    have hrow₁ : Function.Injective c₁.row := by
      dsimp only [c₁]; split_ifs
      · exact hrow₀
      · exact (BipartiteClosedWalk.injective_reverse_row_iff c₀).mpr hrow₀
    have hcol₁ : Function.Injective c₁.col := by
      dsimp only [c₁]; split_ifs
      · exact hcol₀
      · exact (BipartiteClosedWalk.injective_reverse_col_iff c₀).mpr hcol₀
    have hc1V : c₁.vertexFinset = c₀.vertexFinset := by dsimp only [c₁]; split_ifs <;> simp
    have hc1E : c₁.edgeFinset = c₀.edgeFinset := by dsimp only [c₁]; split_ifs <;> simp
    have hc1_in : c₁ ∈ injCyclesOn (R₁ ∩ R₂) (C₁ ∩ C₂) r := by
      rw [mem_injCyclesOn]
      have hw1' := mem_walksOn.mp hw₁; have hw2' := mem_walksOn.mp hw₂
      refine ⟨fun x hx ↦ Finset.mem_inter.mpr ?_, fun y hy ↦ Finset.mem_inter.mpr ?_, hrow₁, hcol₁⟩
      · rcases (BipartiteClosedWalk.mem_rowFinset c₁ x).mp hx with ⟨i, rfl⟩
        have hmem : Sum.inl (c₁.row i) ∈ w₁.vertexFinset ∩ w₂.vertexFinset := by
          rw [hinter, ← hc1V]; exact c₁.inl_mem_vertexFinset i
        rcases Finset.mem_inter.mp hmem with ⟨h1, h2⟩
        rcases (BipartiteClosedWalk.mem_vertexFinset w₁ _).mp h1 with ⟨t₁, ht1⟩ | ⟨_, ht1⟩
        · rcases (BipartiteClosedWalk.mem_vertexFinset w₂ _).mp h2 with ⟨t₂, ht2⟩ | ⟨_, ht2⟩
          · exact ⟨hw1'.1 ((BipartiteClosedWalk.mem_rowFinset w₁ _).mpr
                ⟨t₁, (Sum.inl.inj ht1).symm⟩),
              hw2'.1 ((BipartiteClosedWalk.mem_rowFinset w₂ _).mpr ⟨t₂, (Sum.inl.inj ht2).symm⟩)⟩
          · cases ht2
        · cases ht1
      · rcases (BipartiteClosedWalk.mem_colFinset c₁ y).mp hy with ⟨i, rfl⟩
        have hmem : Sum.inr (c₁.col i) ∈ w₁.vertexFinset ∩ w₂.vertexFinset := by
          rw [hinter, ← hc1V]; exact c₁.inr_mem_vertexFinset i
        rcases Finset.mem_inter.mp hmem with ⟨h1, h2⟩
        rcases (BipartiteClosedWalk.mem_vertexFinset w₁ _).mp h1 with ⟨_, ht1⟩ | ⟨t₁, ht1⟩
        · cases ht1
        · rcases (BipartiteClosedWalk.mem_vertexFinset w₂ _).mp h2 with ⟨_, ht2⟩ | ⟨t₂, ht2⟩
          · cases ht2
          · exact ⟨hw1'.2 ((BipartiteClosedWalk.mem_colFinset w₁ _).mpr
                ⟨t₁, (Sum.inr.inj ht1).symm⟩),
              hw2'.2 ((BipartiteClosedWalk.mem_colFinset w₂ _).mpr ⟨t₂, (Sum.inr.inj ht2).symm⟩)⟩
    have himg : ((injCyclesOn (R₁ ∩ R₂) (C₁ ∩ C₂) r).filter fun c ↦
        IsLeadingCycleWalk c w₁ ∧
        (IsLeadingCycleWalk c w₂ ∨ IsLeadingCycleWalk c.reverse w₂) ∧
        w₁.vertexFinset ∩ w₂.vertexFinset = c.vertexFinset) =
        Finset.univ.image (fun s : Fin r ↦ c₁.shift s) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hc_inj, hcw1, _, _⟩
        have hrow_c := (mem_injCyclesOn.mp hc_inj).2.2.1
        have hcol_c := (mem_injCyclesOn.mp hc_inj).2.2.2
        have hcE_sub : c.edgeFinset ⊆ c₁.edgeFinset := fun e he ↦ by
          have hew := ((isLeadingCycleWalk_def c w₁).mp hcw1).2.2.1 he
          have hm1 : w₁.edgeMult e = 1 := by
            simpa [show r ≠ 1 by omega] using
              ((isLeadingCycleWalk_def c w₁).mp hcw1).2.2.2.1 e he
          rw [hc1E]; by_contra heK
          rcases hnotK e (Finset.mem_union_left _ hew) heK with ⟨h2, _⟩ | ⟨h0, _⟩ <;> omega
        have hc_card := c.card_edgeFinset_of_injective hr2 hrow_c hcol_c
        have hc1_card := c₁.card_edgeFinset_of_injective hr2 hrow₁ hcol₁
        have hcE_eq := Finset.eq_of_subset_of_card_le hcE_sub (by omega)
        rcases cycle_eq_shift_or_reverse_of_edgeFinset_eq hr2 c c₁ hrow_c hcol_c hrow₁ hcol₁ hcE_eq
          with ⟨s, rfl | rfl⟩
        · exact ⟨s, rfl⟩
        · exfalso
          let sw := (leadingCycleWalkEquivShiftAnchor c₁ hrow₁ hcol₁) ⟨w₁, hc1_w1⟩
          obtain ⟨_, u, _, _, _, _, hu_eq⟩ :=
            cycleVisitIndices_of_isAnchored hr hrp1 c₁ hrow₁ hcol₁ sw.2.property
          let k₀ := BipartiteClosedWalk.revIdx s
          have hu_k := hu_eq k₀
          have hsw : sw.2.val = w₁.shift sw.1 := rfl
          rw [hsw, BipartiteClosedWalk.shift_oddEdge] at hu_k
          have hce : (c₁.reverse.shift s).evenEdge ⟨0, hr⟩ = c₁.oddEdge k₀ := by
            rw [BipartiteClosedWalk.shift_evenEdge, BipartiteClosedWalk.addIdx_zero,
              BipartiteClosedWalk.reverse_evenEdge]
          obtain ⟨t', ht'⟩ :=
            ((isLeadingCycleWalk_def (c₁.reverse.shift s) w₁).mp hcw1).2.2.2.2.2.2 hr
          have hm1' := ((isLeadingCycleWalk_def c₁ w₁).mp hc1_w1).2.2.2.1 (c₁.oddEdge k₀)
            (c₁.oddEdge_mem_edgeFinset k₀)
          simp only [show r ≠ 1 by omega, ↓reduceIte, w₁.edgeMult_def] at hm1'
          have h1 : 1 ≤ (Finset.univ.filter fun t : Fin p₁ ↦ w₁.evenEdge t = c₁.oddEdge k₀).card :=
            Finset.card_pos.mpr ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'.trans hce⟩⟩
          have h2 : 1 ≤ (Finset.univ.filter fun t : Fin p₁ ↦ w₁.oddEdge t = c₁.oddEdge k₀).card :=
            Finset.card_pos.mpr ⟨BipartiteClosedWalk.addIdx sw.1 (u k₀),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_k⟩⟩
          omega
      · rintro ⟨s, rfl⟩
        have hc1_mem := mem_injCyclesOn.mp hc1_in
        refine ⟨mem_injCyclesOn.mpr ⟨by rw [rowFinset_shift]; exact hc1_mem.1,
          by rw [colFinset_shift]; exact hc1_mem.2.1,
          fun _ _ h ↦ BipartiteClosedWalk.addIdx_injective s (hrow₁ h),
          fun _ _ h ↦ BipartiteClosedWalk.addIdx_injective s (hcol₁ h)⟩,
          isLeadingCycleWalk_shift_of_isLeading hr2 c₁ hrow₁ hcol₁ hc1_w1 s, ?_,
          by rw [BipartiteClosedWalk.vertexFinset_shift, hc1V, hinter]⟩
        rcases hc1_w2 with h2 | h2
        · exact Or.inl (isLeadingCycleWalk_shift_of_isLeading hr2 c₁ hrow₁ hcol₁ h2 s)
        · right
          have heq_rev : (c₁.shift s).reverse =
              c₁.reverse.shift (BipartiteClosedWalk.negIdx s) := by
            have hrev_add : ∀ s k : Fin r,
                BipartiteClosedWalk.revIdx (BipartiteClosedWalk.addIdx s k) =
                  BipartiteClosedWalk.addIdx (BipartiteClosedWalk.negIdx s)
                    (BipartiteClosedWalk.revIdx k) := by
              intro s k; ext
              have hs := s.isLt; have hk := k.isLt
              simp only [BipartiteClosedWalk.val_revIdx, BipartiteClosedWalk.val_addIdx,
                BipartiteClosedWalk.val_negIdx]
              by_cases hs0 : s.val = 0
              · simp [hs0, Nat.mod_eq_of_lt hk,
                  Nat.mod_eq_of_lt (by omega : r - 1 - k.val < r)]
              · have hneg_lt : r - s.val < r := by omega
                rw [Nat.mod_eq_of_lt hneg_lt]
                by_cases hsk : s.val + k.val < r
                · have hsub_lt :
                      r - s.val + (r - 1 - k.val) = (r - 1 - (s.val + k.val)) + r := by omega
                  rw [Nat.mod_eq_of_lt hsk, hsub_lt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega)]; omega
            have hneg_add : ∀ s k : Fin r,
                BipartiteClosedWalk.negIdx (BipartiteClosedWalk.addIdx s k) =
                  BipartiteClosedWalk.addIdx (BipartiteClosedWalk.negIdx s)
                    (BipartiteClosedWalk.negIdx k) := by
              intro s k; ext
              have hs := s.isLt; have hk := k.isLt
              simp only [BipartiteClosedWalk.val_negIdx, BipartiteClosedWalk.val_addIdx]
              by_cases hs0 : s.val = 0
              · simp [hs0, Nat.mod_eq_of_lt hk]
              · by_cases hk0 : k.val = 0
                · simp [hk0, Nat.mod_eq_of_lt hs]
                · rw [Nat.mod_eq_of_lt (by omega : r - s.val < r),
                    Nat.mod_eq_of_lt (by omega : r - k.val < r)]
                  by_cases hsk : s.val + k.val < r
                  · rw [Nat.mod_eq_of_lt hsk,
                      Nat.mod_eq_of_lt (by omega : r - (s.val + k.val) < r),
                      Nat.mod_eq_sub_mod (by omega : r ≤ (r - s.val) + (r - k.val)),
                      Nat.mod_eq_of_lt (by omega)]; omega
                  · rw [Nat.mod_eq_sub_mod (by omega : r ≤ s.val + k.val),
                      Nat.mod_eq_of_lt (by omega : s.val + k.val - r < r)]
                    by_cases hsk' : s.val + k.val = r
                    · have hr_sum : (r - s.val) + (r - k.val) = r := by omega
                      simp [hsk', hr_sum]
                    · rw [Nat.mod_eq_of_lt (by omega : r - (s.val + k.val - r) < r),
                        Nat.mod_eq_of_lt (by omega : (r - s.val) + (r - k.val) < r)]; omega
            ext k
            · simp only [BipartiteClosedWalk.reverse_row, BipartiteClosedWalk.shift_row,
                hrev_add, BipartiteClosedWalk.negIdx_negIdx]
            · simp only [BipartiteClosedWalk.reverse_col, BipartiteClosedWalk.shift_col,
                hneg_add, BipartiteClosedWalk.negIdx_negIdx]
          rw [heq_rev]
          exact isLeadingCycleWalk_shift_of_isLeading hr2 c₁.reverse
            ((BipartiteClosedWalk.injective_reverse_row_iff c₁).mpr hrow₁)
            ((BipartiteClosedWalk.injective_reverse_col_iff c₁).mpr hcol₁)
            h2 (BipartiteClosedWalk.negIdx s)
    rw [himg, Finset.card_image_of_injective _ fun s₁ s₂ h ↦ by
      have h0 := congrArg (fun c : BipartiteClosedWalk R C r ↦ c.row ⟨0, hr⟩) h
      simp only [BipartiteClosedWalk.shift_row, BipartiteClosedWalk.addIdx_zero] at h0
      exact hrow₁ h0, Finset.card_fin]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc_inj ⟨hcw1, hcw2, hinter⟩
    apply huni
    rcases mem_injCyclesOn.mp hc_inj with ⟨_, _, hrow, hcol⟩
    rcases (isLeadingCycleWalk_def c w₁).mp hcw1 with ⟨_, _, hK_sub1, hmc1, hmo1, hV1, _⟩
    have hV2 : w₂.vertexFinset.card = p₂ + r := by
      rcases hcw2 with h2 | h2 <;> exact ((isLeadingCycleWalk_def _ w₂).mp h2).2.2.2.2.2.1
    have hK_sub2 : c.edgeFinset ⊆ w₂.edgeFinset := by
      rcases hcw2 with h2 | h2
      · exact ((isLeadingCycleWalk_def c w₂).mp h2).2.2.1
      · simpa using ((isLeadingCycleWalk_def c.reverse w₂).mp h2).2.2.1
    have hK_mult : ∀ e ∈ c.edgeFinset, w₁.edgeMult e = 1 ∧ w₂.edgeMult e = 1 := fun e he ↦ by
      refine ⟨by simpa [show r ≠ 1 by omega] using hmc1 e he, ?_⟩
      rcases hcw2 with h2 | h2
      · simpa [show r ≠ 1 by omega] using
          ((isLeadingCycleWalk_def c w₂).mp h2).2.2.2.1 e he
      · simpa [show r ≠ 1 by omega] using
          ((isLeadingCycleWalk_def c.reverse w₂).mp h2).2.2.2.1 e (by simpa using he)
    have hV_un : (w₁.vertexFinset ∪ w₂.vertexFinset).card = p₁ + p₂ := by
      have hcu := Finset.card_union_add_card_inter w₁.vertexFinset w₂.vertexFinset
      rw [hV1, hV2, hinter, c.card_vertexFinset_of_injective hrow hcol] at hcu; omega
    have hEV : edgeEndpoints (w₁.edgeFinset ∪ w₂.edgeFinset) ⊆
        w₁.vertexFinset ∪ w₂.vertexFinset := fun v hv ↦ by
      rcases (mem_edgeEndpoints _ v).mp hv with ⟨r, c, hrc, rfl | rfl⟩
      · rcases Finset.mem_union.mp hrc with h | h
        · exact Finset.mem_union_left _ (w₁.inl_mem_vertexFinset_of_mem_edgeFinset h)
        · exact Finset.mem_union_right _ (w₂.inl_mem_vertexFinset_of_mem_edgeFinset h)
      · rcases Finset.mem_union.mp hrc with h | h
        · exact Finset.mem_union_left _ (w₁.inr_mem_vertexFinset_of_mem_edgeFinset h)
        · exact Finset.mem_union_right _ (w₂.inr_mem_vertexFinset_of_mem_edgeFinset h)
    have hconn : ((bipartiteEdgeGraph (w₁.edgeFinset ∪ w₂.edgeFinset)).induce
        ((w₁.vertexFinset ∪ w₂.vertexFinset : Finset (R ⊕ C)) : Set (R ⊕ C))).Connected :=
      { preconnected := fun u v ↦ by
          rw [reachable_induce_bipartiteEdgeGraph_iff hEV]
          have hroot : ∀ x ∈ w₁.vertexFinset ∪ w₂.vertexFinset,
              (bipartiteEdgeGraph (w₁.edgeFinset ∪ w₂.edgeFinset)).Reachable
                (Sum.inl (c.row ⟨0, hr⟩)) x := by
            intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
            · exact w₁.reachable_of_mem_vertexFinset hp₁ Finset.subset_union_left
                (w₁.inl_mem_vertexFinset_of_mem_edgeFinset
                  (hK_sub1 (c.evenEdge_mem_edgeFinset ⟨0, hr⟩))) hx1
            · exact w₂.reachable_of_mem_vertexFinset hp₂ Finset.subset_union_right
                (w₂.inl_mem_vertexFinset_of_mem_edgeFinset
                  (hK_sub2 (c.evenEdge_mem_edgeFinset ⟨0, hr⟩))) hx2
          exact (hroot u.val u.property).symm.trans (hroot v.val v.property)
        nonempty := ⟨⟨Sum.inl (c.row ⟨0, hr⟩), Finset.mem_union_left _
          (w₁.inl_mem_vertexFinset_of_mem_edgeFinset
            (hK_sub1 (c.evenEdge_mem_edgeFinset ⟨0, hr⟩)))⟩⟩ }
    have hc_E_sub : c.edgeFinset ⊆ w₁.edgeFinset ∪ w₂.edgeFinset :=
      hK_sub1.trans Finset.subset_union_left
    have hK_card := c.card_edgeFinset_of_injective hr2 hrow hcol
    have hmult_ge : ∀ e ∈ (w₁.edgeFinset ∪ w₂.edgeFinset) \ c.edgeFinset,
        2 ≤ w₁.edgeMult e + w₂.edgeMult e := fun e he ↦ by
      rcases Finset.mem_sdiff.mp he with ⟨he12, hec⟩
      rcases Finset.mem_union.mp he12 with he1 | he2
      · have := hmo1 e he1 hec; omega
      · rcases hcw2 with h2 | h2
        · have := ((isLeadingCycleWalk_def c w₂).mp h2).2.2.2.2.1 e he2 hec; omega
        · have := ((isLeadingCycleWalk_def c.reverse w₂).mp h2).2.2.2.2.1 e he2
            (by simpa using hec); omega
    have hsum_12 : ∑ e ∈ w₁.edgeFinset ∪ w₂.edgeFinset, (w₁.edgeMult e + w₂.edgeMult e) =
        2 * p₁ + 2 * p₂ := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ e ∈ w₁.edgeFinset ∪ w₂.edgeFinset, w₁.edgeMult e = 2 * p₁ := by
        rw [← w₁.sum_edgeMult_eq]; exact (Finset.sum_subset Finset.subset_union_left
          fun e _ hnot ↦ (w₁.edgeMult_eq_zero_iff_notMem e).mpr hnot).symm
      have h2 : ∑ e ∈ w₁.edgeFinset ∪ w₂.edgeFinset, w₂.edgeMult e = 2 * p₂ := by
        rw [← w₂.sum_edgeMult_eq]; exact (Finset.sum_subset Finset.subset_union_right
          fun e _ hnot ↦ (w₂.edgeMult_eq_zero_iff_notMem e).mpr hnot).symm
      rw [h1, h2]
    have hK_sum : ∑ e ∈ c.edgeFinset, (w₁.edgeMult e + w₂.edgeMult e) = 4 * r := by
      rw [Finset.sum_congr rfl fun e he ↦ by rw [(hK_mult e he).1, (hK_mult e he).2],
        Finset.sum_const, smul_eq_mul, hK_card]; omega
    have hE_le : (w₁.edgeFinset ∪ w₂.edgeFinset).card ≤ p₁ + p₂ := by
      have hsum := hsum_12; rw [← Finset.sum_sdiff hc_E_sub, hK_sum] at hsum
      have hs := Finset.card_sdiff_of_subset hc_E_sub; rw [hK_card] at hs
      have h2 : 2 * ((w₁.edgeFinset ∪ w₂.edgeFinset).card - 2 * r) ≤
          ∑ e ∈ (w₁.edgeFinset ∪ w₂.edgeFinset) \ c.edgeFinset,
            (w₁.edgeMult e + w₂.edgeMult e) := by
        calc 2 * ((w₁.edgeFinset ∪ w₂.edgeFinset).card - 2 * r) =
              ∑ _e ∈ (w₁.edgeFinset ∪ w₂.edgeFinset) \ c.edgeFinset, 2 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm, hs]
          _ ≤ _ := Finset.sum_le_sum hmult_ge
      omega
    have hE_ge := card_le_card_edgeFinset_add_one_of_connected hEV hconn
    have hE_ne : (w₁.edgeFinset ∪ w₂.edgeFinset).card + 1 ≠ p₁ + p₂ := fun hlt ↦ by
      have hT := isTree_induce_bipartiteEdgeGraph_of_card_eq hEV hconn (by omega)
      have hbr := not_reachable_erase_of_isTree hEV hT
        (hc_E_sub (c.evenEdge_mem_edgeFinset ⟨0, hr⟩))
      exact hbr ((c.reachable_erase_evenEdge_zero_of_injective hr2 hrow hcol).mono
        (bipartiteEdgeGraph_mono (Finset.erase_subset_erase _ hc_E_sub)))
    have hE_eq : (w₁.edgeFinset ∪ w₂.edgeFinset).card = p₁ + p₂ := by omega
    obtain ⟨r', K', c', hr2', hrow', hcol', rfl, hcE', hKcard', _, htree', hbridge', huniq'⟩ :=
      exists_unique_cycle_of_connected_card_eq hEV hconn (by rw [hE_eq, hV_un])
    have hnotK_2 : ∀ e ∈ (w₁.edgeFinset ∪ w₂.edgeFinset) \ c.edgeFinset,
        w₁.edgeMult e + w₂.edgeMult e = 2 := by
      have hsum := hsum_12; rw [← Finset.sum_sdiff hc_E_sub, hK_sum] at hsum
      have hs := Finset.card_sdiff_of_subset hc_E_sub; rw [hK_card, hE_eq] at hs
      have h2 : ∑ _e ∈ (w₁.edgeFinset ∪ w₂.edgeFinset) \ c.edgeFinset, 2 =
          ∑ e ∈ (w₁.edgeFinset ∪ w₂.edgeFinset) \ c.edgeFinset,
            (w₁.edgeMult e + w₂.edgeMult e) := by
        rw [Finset.sum_const, smul_eq_mul, hs]; omega
      intro e he; exact ((Finset.sum_eq_sum_iff_of_le hmult_ge).mp h2 e he).symm
    have hK_sub_K' : c.edgeFinset ⊆ c'.edgeFinset := fun e he ↦ by
      by_contra hnot
      have hbr := hbridge' e (hc_E_sub he) hnot
      have hreach : (bipartiteEdgeGraph ((w₁.edgeFinset ∪ w₂.edgeFinset).erase e)).Reachable
          (Sum.inl e.1) (Sum.inr e.2) := by
        rw [BipartiteClosedWalk.edgeFinset_def, Finset.mem_union, Finset.mem_image,
          Finset.mem_image] at he
        rcases he with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩
        · have h1 := (c.shift s).reachable_erase_evenEdge_zero_of_injective hr2
            (fun _ _ h ↦ BipartiteClosedWalk.addIdx_injective s (hrow h))
            (fun _ _ h ↦ BipartiteClosedWalk.addIdx_injective s (hcol h))
          simp only [BipartiteClosedWalk.shift_evenEdge, BipartiteClosedWalk.addIdx_zero,
            BipartiteClosedWalk.edgeFinset_shift] at h1
          exact h1.mono (bipartiteEdgeGraph_mono (Finset.erase_subset_erase _ hc_E_sub))
        · let cs := c.reverse.shift (BipartiteClosedWalk.revIdx s)
          have h1 := cs.reachable_erase_evenEdge_zero_of_injective hr2
            (fun _ _ h ↦ BipartiteClosedWalk.addIdx_injective _
              ((BipartiteClosedWalk.injective_reverse_row_iff c).mpr hrow h))
            (fun _ _ h ↦ BipartiteClosedWalk.addIdx_injective _
              ((BipartiteClosedWalk.injective_reverse_col_iff c).mpr hcol h))
          have hev : cs.evenEdge ⟨0, hr⟩ = c.oddEdge s := by
            dsimp only [cs]
            rw [BipartiteClosedWalk.shift_evenEdge, BipartiteClosedWalk.addIdx_zero,
              BipartiteClosedWalk.reverse_evenEdge, BipartiteClosedWalk.revIdx_revIdx]
          have hce : cs.edgeFinset = c.edgeFinset := by simp [cs]
          rw [hev, hce] at h1
          exact h1.mono (bipartiteEdgeGraph_mono (Finset.erase_subset_erase _ hc_E_sub))
      exact hbr hreach
    have hK_eq_K' : c'.edgeFinset = c.edgeFinset := by
      apply Finset.Subset.antisymm _ hK_sub_K'
      intro e' he'; by_contra hnot
      have hbr0 : ¬ (bipartiteEdgeGraph (((w₁.edgeFinset ∪ w₂.edgeFinset).erase e').erase
            (c.evenEdge ⟨0, hr⟩))).Reachable
          (Sum.inl (c.evenEdge ⟨0, hr⟩).1) (Sum.inr (c.evenEdge ⟨0, hr⟩).2) :=
        not_reachable_erase_of_isTree ((edgeEndpoints_mono (Finset.erase_subset e' _)).trans hEV)
          (htree' e' he')
          (Finset.mem_erase.mpr ⟨fun (h : c.evenEdge ⟨0, hr⟩ = e') ↦
              hnot (h ▸ c.evenEdge_mem_edgeFinset ⟨0, hr⟩),
            hc_E_sub (c.evenEdge_mem_edgeFinset ⟨0, hr⟩)⟩)
      exact hbr0 ((c.reachable_erase_evenEdge_zero_of_injective hr2 hrow hcol).mono
        (bipartiteEdgeGraph_mono (Finset.erase_subset_erase _
          fun e he ↦ Finset.mem_erase.mpr ⟨fun (h : e = e') ↦ hnot (h ▸ he), hc_E_sub he⟩)))
    have hnotK_pair : ∀ e ∈ w₁.edgeFinset ∪ w₂.edgeFinset, e ∉ c.edgeFinset →
        (w₁.edgeMult e = 2 ∧ w₂.edgeMult e = 0) ∨ (w₁.edgeMult e = 0 ∧ w₂.edgeMult e = 2) := by
      intro e he hec
      have h2 := hnotK_2 e (Finset.mem_sdiff.mpr ⟨he, hec⟩)
      rcases Finset.mem_union.mp he with he1 | he2
      · have := hmo1 e he1 hec; exact Or.inl ⟨by omega, by omega⟩
      · have : 2 ≤ w₂.edgeMult e := by
          rcases hcw2 with h2' | h2'
          · exact ((isLeadingCycleWalk_def c w₂).mp h2').2.2.2.2.1 e he2 hec
          · exact ((isLeadingCycleWalk_def c.reverse w₂).mp h2').2.2.2.2.1 e he2
              (by simpa using hec)
        exact Or.inr ⟨by omega, by omega⟩
    rw [hK_eq_K'] at htree' hbridge' huniq'
    exact ⟨hr2, hrp1, hrp2, hV_un, hE_eq, hV1, hV2, c.edgeFinset, c, hrow, hcol, rfl, hc_E_sub,
      hK_card, hinter, hK_mult, hnotK_pair, htree', hbridge', huniq'⟩

/-- **Asymptotic Type 2 (unicyclic pair) walk count**: for each `2 ≤ r ≤ min p₁ p₂`, normalized
by `L ^ (p₁ + p₂)`, the number of `IsUnicyclicPairAt · · r` pairs converges to
`(2 * p₁ * p₂ / r) * (μ₁₂ * ν₁₂)^r * W_{p₁, r}(μ₁, ν₁) * W_{p₂, r}(μ₂, ν₂)`. -/
theorem tendsto_card_unicyclicPair_div_pow
    {R C : ℕ → Type*} [∀ L, DecidableEq (R L)] [∀ L, DecidableEq (C L)]
    {p₁ p₂ r : ℕ} (hr2 : 2 ≤ r) (hrp1 : r ≤ p₁) (hrp2 : r ≤ p₂)
    (R₁ R₂ : ∀ L, Finset (R L)) (C₁ C₂ : ∀ L, Finset (C L))
    [hdec : ∀ L, DecidablePred fun w :
      BipartiteClosedWalk (R L) (C L) p₁ × BipartiteClosedWalk (R L) (C L) p₂ ↦
        IsUnicyclicPairAt w.1 w.2 r]
    {μ₁ ν₁ μ₂ ν₂ μ₁₂ ν₁₂ : ℝ}
    (hR₁ : Tendsto (fun L : ℕ ↦ ((R₁ L).card : ℝ) / L) atTop (𝓝 μ₁))
    (hC₁ : Tendsto (fun L : ℕ ↦ ((C₁ L).card : ℝ) / L) atTop (𝓝 ν₁))
    (hR₂ : Tendsto (fun L : ℕ ↦ ((R₂ L).card : ℝ) / L) atTop (𝓝 μ₂))
    (hC₂ : Tendsto (fun L : ℕ ↦ ((C₂ L).card : ℝ) / L) atTop (𝓝 ν₂))
    (hR₁₂ : Tendsto (fun L : ℕ ↦ (((R₁ L ∩ R₂ L).card : ℝ) / L)) atTop (𝓝 μ₁₂))
    (hC₁₂ : Tendsto (fun L : ℕ ↦ (((C₁ L ∩ C₂ L).card : ℝ) / L)) atTop (𝓝 ν₁₂)) :
    Tendsto (fun L : ℕ ↦
      (((walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂).filter fun w ↦
        IsUnicyclicPairAt w.1 w.2 r).card : ℝ) / (L : ℝ) ^ (p₁ + p₂))
      atTop
      (𝓝 ((2 * (p₁ : ℝ) * p₂ / r) * (μ₁₂ * ν₁₂) ^ r *
        narayanaWalkWeight p₁ r μ₁ ν₁ * narayanaWalkWeight p₂ r μ₂ ν₂)) := by
  have hfilt_eq (L : ℕ) :
      ((walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂).filter fun w ↦
        IsUnicyclicPairAt w.1 w.2 r) =
      @Finset.filter _ (fun w ↦ IsUnicyclicPairAt w.1 w.2 r) (Classical.decPred _)
        (walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂) := by
    ext; simp only [Finset.mem_filter]
  simp_rw [hfilt_eq]
  clear hfilt_eq hdec
  classical
  have hr : 1 ≤ r := by omega
  let loSeq : ℕ → ℕ := fun L ↦
    2 * ((R₁ L ∩ R₂ L).card.descFactorial r * (C₁ L ∩ C₂ L).card.descFactorial r) *
      (p₁ * ∑ S : CycleTreeForest Unit Unit r (p₁ - r),
        ((R₁ L).card - r).descFactorial S.newRows.length *
          ((C₁ L).card - r).descFactorial S.newCols.length) *
      (p₂ * ∑ S : CycleTreeForest Unit Unit r (p₂ - r),
        ((R₂ L).card - (p₁ + r)).descFactorial S.newRows.length *
          ((C₂ L).card - (p₁ + r)).descFactorial S.newCols.length)
  let hiSeq : ℕ → ℕ := fun L ↦
    2 * ((R₁ L ∩ R₂ L).card.descFactorial r * (C₁ L ∩ C₂ L).card.descFactorial r) *
      (p₁ * ∑ S : CycleTreeForest Unit Unit r (p₁ - r),
        ((R₁ L).card - r).descFactorial S.newRows.length *
          ((C₁ L).card - r).descFactorial S.newCols.length) *
      (p₂ * ∑ S : CycleTreeForest Unit Unit r (p₂ - r),
        ((R₂ L).card - r).descFactorial S.newRows.length *
          ((C₂ L).card - r).descFactorial S.newCols.length)
  have hbounds : ∀ L : ℕ,
      loSeq L ≤ r * ((walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂).filter fun w ↦
        IsUnicyclicPairAt w.1 w.2 r).card ∧
      r * ((walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂).filter fun w ↦
        IsUnicyclicPairAt w.1 w.2 r).card ≤ hiSeq L := by
    intro L
    let P := walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂
    let Cyc := injCyclesOn (R₁ L ∩ R₂ L) (C₁ L ∩ C₂ L) r
    have hdbl : r * (P.filter fun w ↦ IsUnicyclicPairAt w.1 w.2 r).card =
        ∑ c ∈ Cyc,
          ((P.filter fun w ↦ IsLeadingCycleWalk c w.1 ∧ IsLeadingCycleWalk c w.2 ∧
              w.1.vertexFinset ∩ w.2.vertexFinset = c.vertexFinset).card +
           (P.filter fun w ↦ IsLeadingCycleWalk c w.1 ∧ IsLeadingCycleWalk c.reverse w.2 ∧
              w.1.vertexFinset ∩ w.2.vertexFinset = c.vertexFinset).card) := by
      have hswap : ∑ w ∈ P, (Cyc.filter fun c ↦
            IsLeadingCycleWalk c w.1 ∧
            (IsLeadingCycleWalk c w.2 ∨ IsLeadingCycleWalk c.reverse w.2) ∧
            w.1.vertexFinset ∩ w.2.vertexFinset = c.vertexFinset).card =
          r * (P.filter fun w ↦ IsUnicyclicPairAt w.1 w.2 r).card := by
        rw [Finset.card_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rcases Finset.mem_product.mp hw with ⟨hw1, hw2⟩
        rw [isUnicyclicPairAt_double_count hr2 hrp1 hrp2 (R₁ L) (R₂ L) (C₁ L) (C₂ L)
          w.1 hw1 w.2 hw2]
        split_ifs <;> simp
      rw [← hswap]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hrow := (mem_injCyclesOn.mp hc).2.2.1
      have hcol := (mem_injCyclesOn.mp hc).2.2.2
      by_cases hnot_both : ¬ (IsLeadingCycleWalk c w.2 ∧ IsLeadingCycleWalk c.reverse w.2)
      · by_cases h1 : IsLeadingCycleWalk c w.1 <;>
          by_cases hv : w.1.vertexFinset ∩ w.2.vertexFinset = c.vertexFinset <;>
          by_cases h2 : IsLeadingCycleWalk c w.2 <;>
          by_cases h2r : IsLeadingCycleWalk c.reverse w.2 <;>
          simp_all
      · exfalso; push Not at hnot_both
        obtain ⟨h1, h2⟩ := hnot_both
        rcases (isLeadingCycleWalk_def c w.2).mp h1 with ⟨_, _, hcE, hmc, hmo, hV, _⟩
        exact (isLeadingCycleWalk_or_reverse_of_unicyclic hr2 hrp2 c hrow hcol hcE
          (fun e he ↦ by simpa [show r ≠ 1 by omega] using hmc e he) hmo hV).2 ⟨h1, h2⟩
    have hterm : ∀ c ∈ Cyc,
        2 * ((p₁ * ∑ S : CycleTreeForest Unit Unit r (p₁ - r),
          ((R₁ L).card - r).descFactorial S.newRows.length *
            ((C₁ L).card - r).descFactorial S.newCols.length) *
        (p₂ * ∑ S : CycleTreeForest Unit Unit r (p₂ - r),
          ((R₂ L).card - (p₁ + r)).descFactorial S.newRows.length *
            ((C₂ L).card - (p₁ + r)).descFactorial S.newCols.length)) ≤
        (P.filter fun w ↦ IsLeadingCycleWalk c w.1 ∧ IsLeadingCycleWalk c w.2 ∧
            w.1.vertexFinset ∩ w.2.vertexFinset = c.vertexFinset).card +
        (P.filter fun w ↦ IsLeadingCycleWalk c w.1 ∧ IsLeadingCycleWalk c.reverse w.2 ∧
            w.1.vertexFinset ∩ w.2.vertexFinset = c.vertexFinset).card ∧
        (P.filter fun w ↦ IsLeadingCycleWalk c w.1 ∧ IsLeadingCycleWalk c w.2 ∧
            w.1.vertexFinset ∩ w.2.vertexFinset = c.vertexFinset).card +
        (P.filter fun w ↦ IsLeadingCycleWalk c w.1 ∧ IsLeadingCycleWalk c.reverse w.2 ∧
            w.1.vertexFinset ∩ w.2.vertexFinset = c.vertexFinset).card ≤
        2 * ((p₁ * ∑ S : CycleTreeForest Unit Unit r (p₁ - r),
          ((R₁ L).card - r).descFactorial S.newRows.length *
            ((C₁ L).card - r).descFactorial S.newCols.length) *
        (p₂ * ∑ S : CycleTreeForest Unit Unit r (p₂ - r),
          ((R₂ L).card - r).descFactorial S.newRows.length *
            ((C₂ L).card - r).descFactorial S.newCols.length)) := by
      intro c hc
      rcases mem_injCyclesOn.mp hc with ⟨hcR, hcC, hrow, hcol⟩
      have hcR1 : c.rowFinset ⊆ R₁ L := hcR.trans Finset.inter_subset_left
      have hcC1 : c.colFinset ⊆ C₁ L := hcC.trans Finset.inter_subset_left
      have hcR2 : c.rowFinset ⊆ R₂ L := hcR.trans Finset.inter_subset_right
      have hcC2 : c.colFinset ⊆ C₂ L := hcC.trans Finset.inter_subset_right
      have hb1 := card_disjoint_leadingCycleWalk_pair_bounds hr hrp1 hrp2 (R₁ L) (R₂ L)
        (C₁ L) (C₂ L) c c hrow hcol hrow hcol rfl rfl ⟨hcR2, hcC2⟩
      have hb2 := card_disjoint_leadingCycleWalk_pair_bounds hr hrp1 hrp2 (R₁ L) (R₂ L)
        (C₁ L) (C₂ L) c c.reverse hrow hcol
        ((BipartiteClosedWalk.injective_reverse_row_iff c).mpr hrow)
        ((BipartiteClosedWalk.injective_reverse_col_iff c).mpr hcol)
        (rowFinset_reverse c) (colFinset_reverse c) ⟨hcR2, hcC2⟩
      rw [card_leadingCycleWalk_eq hr hrp1 (R₁ L) (C₁ L) c hrow hcol hcR1 hcC1] at hb1 hb2
      dsimp only [P]; omega
    rw [hdbl]; constructor
    · calc loSeq L = ∑ _c ∈ Cyc, _ := by
            simp only [loSeq, Cyc, card_injCyclesOn, Finset.sum_const, smul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun c hc ↦ (hterm c hc).1
    · calc _ ≤ ∑ _c ∈ Cyc, _ := Finset.sum_le_sum fun c hc ↦ (hterm c hc).2
        _ = hiSeq L := by
            simp only [hiSeq, Cyc, card_injCyclesOn, Finset.sum_const, smul_eq_mul]; ring
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlim_lo : Tendsto (fun L : ℕ ↦ (loSeq L : ℝ) / ((r : ℝ) * (L : ℝ) ^ (p₁ + p₂))) atTop
      (𝓝 ((2 * (p₁ : ℝ) * p₂ / r) * (μ₁₂ * ν₁₂) ^ r *
        narayanaWalkWeight p₁ r μ₁ ν₁ * narayanaWalkWeight p₂ r μ₂ ν₂)) := by
    have heq : ∀ L : ℕ, (loSeq L : ℝ) / ((r : ℝ) * (L : ℝ) ^ (p₁ + p₂)) =
        (2 / (r : ℝ)) * ((((R₁ L ∩ R₂ L).card.descFactorial r : ℝ) / (L : ℝ) ^ r) *
          (((C₁ L ∩ C₂ L).card.descFactorial r : ℝ) / (L : ℝ) ^ r)) *
          ((p₁ : ℝ) * (((∑ S : CycleTreeForest Unit Unit r (p₁ - r),
            ((R₁ L).card - r).descFactorial S.newRows.length *
              ((C₁ L).card - r).descFactorial S.newCols.length : ℕ) : ℝ) / (L : ℝ) ^ (p₁ - r))) *
          ((p₂ : ℝ) * (((∑ S : CycleTreeForest Unit Unit r (p₂ - r),
            ((R₂ L).card - (p₁ + r)).descFactorial S.newRows.length *
              ((C₂ L).card - (p₁ + r)).descFactorial S.newCols.length : ℕ) : ℝ) /
              (L : ℝ) ^ (p₂ - r))) := fun L ↦ by
      have hexp : p₁ + p₂ = r + r + (p₁ - r) + (p₂ - r) := by omega
      simp only [loSeq]; push_cast
      conv_lhs => rw [hexp, pow_add, pow_add, pow_add]
      ring
    simp_rw [heq]
    have hprod := (((tendsto_const_nhds (x := (2 : ℝ) / r)).mul
      ((tendsto_descFactorial_div_pow (fun L ↦ (R₁ L ∩ R₂ L).card) r hR₁₂).mul
        (tendsto_descFactorial_div_pow (fun L ↦ (C₁ L ∩ C₂ L).card) r hC₁₂))).mul
      ((tendsto_const_nhds (x := (p₁ : ℝ))).mul (tendsto_sum_descFactorial_div_pow hr hrp1
        (fun L ↦ (R₁ L).card - r) (fun L ↦ (C₁ L).card - r)
        (tendsto_nat_sub_div r hR₁) (tendsto_nat_sub_div r hC₁)))).mul
      ((tendsto_const_nhds (x := (p₂ : ℝ))).mul (tendsto_sum_descFactorial_div_pow hr hrp2
        (fun L ↦ (R₂ L).card - (p₁ + r)) (fun L ↦ (C₂ L).card - (p₁ + r))
        (tendsto_nat_sub_div (p₁ + r) hR₂) (tendsto_nat_sub_div (p₁ + r) hC₂)))
    convert hprod using 2; rw [mul_pow]; simp only [div_eq_mul_inv]; ring
  have hlim_hi : Tendsto (fun L : ℕ ↦ (hiSeq L : ℝ) / ((r : ℝ) * (L : ℝ) ^ (p₁ + p₂))) atTop
      (𝓝 ((2 * (p₁ : ℝ) * p₂ / r) * (μ₁₂ * ν₁₂) ^ r *
        narayanaWalkWeight p₁ r μ₁ ν₁ * narayanaWalkWeight p₂ r μ₂ ν₂)) := by
    have heq : ∀ L : ℕ, (hiSeq L : ℝ) / ((r : ℝ) * (L : ℝ) ^ (p₁ + p₂)) =
        (2 / (r : ℝ)) * ((((R₁ L ∩ R₂ L).card.descFactorial r : ℝ) / (L : ℝ) ^ r) *
          (((C₁ L ∩ C₂ L).card.descFactorial r : ℝ) / (L : ℝ) ^ r)) *
          ((p₁ : ℝ) * (((∑ S : CycleTreeForest Unit Unit r (p₁ - r),
            ((R₁ L).card - r).descFactorial S.newRows.length *
              ((C₁ L).card - r).descFactorial S.newCols.length : ℕ) : ℝ) / (L : ℝ) ^ (p₁ - r))) *
          ((p₂ : ℝ) * (((∑ S : CycleTreeForest Unit Unit r (p₂ - r),
            ((R₂ L).card - r).descFactorial S.newRows.length *
              ((C₂ L).card - r).descFactorial S.newCols.length : ℕ) : ℝ) /
              (L : ℝ) ^ (p₂ - r))) := fun L ↦ by
      have hexp : p₁ + p₂ = r + r + (p₁ - r) + (p₂ - r) := by omega
      simp only [hiSeq]; push_cast
      conv_lhs => rw [hexp, pow_add, pow_add, pow_add]
      ring
    simp_rw [heq]
    have hprod := (((tendsto_const_nhds (x := (2 : ℝ) / r)).mul
      ((tendsto_descFactorial_div_pow (fun L ↦ (R₁ L ∩ R₂ L).card) r hR₁₂).mul
        (tendsto_descFactorial_div_pow (fun L ↦ (C₁ L ∩ C₂ L).card) r hC₁₂))).mul
      ((tendsto_const_nhds (x := (p₁ : ℝ))).mul (tendsto_sum_descFactorial_div_pow hr hrp1
        (fun L ↦ (R₁ L).card - r) (fun L ↦ (C₁ L).card - r)
        (tendsto_nat_sub_div r hR₁) (tendsto_nat_sub_div r hC₁)))).mul
      ((tendsto_const_nhds (x := (p₂ : ℝ))).mul (tendsto_sum_descFactorial_div_pow hr hrp2
        (fun L ↦ (R₂ L).card - r) (fun L ↦ (C₂ L).card - r)
        (tendsto_nat_sub_div r hR₂) (tendsto_nat_sub_div r hC₂)))
    convert hprod using 2; rw [mul_pow]; simp only [div_eq_mul_inv]; ring
  have hmid : ∀ L : ℕ,
      (((walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂).filter fun w ↦
        IsUnicyclicPairAt w.1 w.2 r).card : ℝ) / (L : ℝ) ^ (p₁ + p₂) =
      ((r * ((walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂).filter fun w ↦
        IsUnicyclicPairAt w.1 w.2 r).card : ℕ) : ℝ) / ((r : ℝ) * (L : ℝ) ^ (p₁ + p₂)) := fun L ↦ by
    push_cast; rw [mul_div_mul_left _ _ hr_pos.ne']
  simp_rw [hmid]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
    (Eventually.of_forall fun L ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hbounds L).1) (by positivity))
    (Eventually.of_forall fun L ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hbounds L).2) (by positivity))

end PairwiseWalkCounting

section WalkFamilyBound

variable {R C : Type*}

/-- **Bounded-vertex walk-family upper bound**: the number of `k`-tuples of closed walks on
`R_pool × C_pool` of half-lengths `p i` whose union vertex set has cardinality at most `M` is at
most `(R_pool.card + C_pool.card + 1) ^ M * (M + 1) ^ (2 * ∑ i, p i)`. -/
theorem card_walkFamily_le_of_card_unionVertexFinset_le [DecidableEq R] [DecidableEq C]
    {k : ℕ} (p : Fin k → ℕ) (R_pool : Finset R) (C_pool : Finset C) (M : ℕ) :
    ((Fintype.piFinset fun i : Fin k ↦ walksOn R_pool C_pool (p i)).filter fun w ↦
      (unionVertexFinset w Finset.univ).card ≤ M).card ≤
      (R_pool.card + C_pool.card + 1) ^ M * (M + 1) ^ (2 * ∑ i : Fin k, p i) := by
  let V_pool : Finset (R ⊕ C) :=
    R_pool.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ C_pool.map ⟨Sum.inr, Sum.inr_injective⟩
  have hV_pool_card : V_pool.card = R_pool.card + C_pool.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    rw [Finset.disjoint_left]; intro x hx hy
    rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨_, _, h⟩; cases h
  have hsub_V : ∀ w ∈ Fintype.piFinset (fun i : Fin k ↦ walksOn R_pool C_pool (p i)),
      unionVertexFinset w Finset.univ ⊆ V_pool := by
    intro w hw v hv
    rcases (mem_unionVertexFinset w Finset.univ v).mp hv with ⟨i, _, hiv⟩
    have hwi := mem_walksOn.mp (Fintype.mem_piFinset.mp hw i)
    rcases (BipartiteClosedWalk.mem_vertexFinset (w i) v).mp hiv with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨_, hwi.1 (by simp [BipartiteClosedWalk.mem_rowFinset]), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨_, hwi.2 (by simp [BipartiteClosedWalk.mem_colFinset]), rfl⟩)
  have hex_code : ∀ (V : Finset (R ⊕ C)) (hVP : V ⊆ V_pool), V.card ≤ M →
      ∃ code : Fin M → Option ↥V_pool,
        ∀ v (hv : v ∈ V), ∃ a : Fin M, code a = some ⟨v, hVP hv⟩ := by
    intro V hVP hVM
    let L := V.attach.toList
    have hL_len : L.length = V.card := by simp [L]
    refine ⟨fun a ↦ if ha : a.val < L.length then
        some (⟨(L[a.val]'ha).val, hVP (L[a.val]'ha).property⟩)
        else none, fun v hv ↦ ?_⟩
    have hmem : (⟨v, hv⟩ : ↥V) ∈ L := by simp [L]
    rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hget⟩
    have hidxM : idx < M := lt_of_lt_of_le (hL_len ▸ hidx) hVM
    refine ⟨⟨idx, hidxM⟩, ?_⟩
    simp only [hidx, ↓reduceDIte, Option.some.injEq, Subtype.ext_iff]
    exact congrArg Subtype.val hget
  let Target := (Fin M → Option ↥V_pool) ×
    (∀ i : Fin k, (Fin (p i) → Fin (M + 1)) × (Fin (p i) → Fin (M + 1)))
  have hcard_Target : Fintype.card Target =
      (R_pool.card + C_pool.card + 1) ^ M * (M + 1) ^ (2 * ∑ i : Fin k, p i) := by
    simp only [Target, Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_coe,
      hV_pool_card, Fintype.card_pi, Fintype.card_fin]
    congr 1; simp_rw [← pow_add, ← two_mul, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  let S := (Fintype.piFinset fun i : Fin k ↦ walksOn R_pool C_pool (p i)).filter fun w ↦
    (unionVertexFinset w Finset.univ).card ≤ M
  let embed : ↥S → Target := fun ⟨w, hw⟩ ↦
    have hwP := (Finset.mem_filter.mp hw).1
    have hwM := (Finset.mem_filter.mp hw).2
    have hVP := hsub_V w hwP
    let hce := hex_code _ hVP hwM
    let code := Classical.choose hce
    have hspec := Classical.choose_spec hce
    (code, fun i ↦
      (fun t ↦ ⟨(Classical.choose (hspec (Sum.inl ((w i).row t))
          ((mem_unionVertexFinset w Finset.univ _).mpr ⟨i, Finset.mem_univ i,
            (w i).inl_mem_vertexFinset t⟩))).val, by omega⟩,
       fun t ↦ ⟨(Classical.choose (hspec (Sum.inr ((w i).col t))
          ((mem_unionVertexFinset w Finset.univ _).mpr ⟨i, Finset.mem_univ i,
            (w i).inr_mem_vertexFinset t⟩))).val, by omega⟩))
  have hinj : Function.Injective embed := by
    intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    have hc := congrArg Prod.fst heq
    have hf := congrArg Prod.snd heq
    apply Subtype.ext; funext i; ext t
    · have hf_i := congrFun hf i
      have hidx := congrArg Fin.val (congrFun (congrArg Prod.fst hf_i) t)
      dsimp only [embed] at hidx
      have hw1_spec := Classical.choose_spec (hex_code _ (hsub_V w₁ (Finset.mem_filter.mp hw₁).1)
        (Finset.mem_filter.mp hw₁).2)
      have hw2_spec := Classical.choose_spec (hex_code _ (hsub_V w₂ (Finset.mem_filter.mp hw₂).1)
        (Finset.mem_filter.mp hw₂).2)
      have hv1 : Sum.inl ((w₁ i).row t) ∈ unionVertexFinset w₁ Finset.univ :=
        (mem_unionVertexFinset w₁ Finset.univ _).mpr
          ⟨i, Finset.mem_univ i, (w₁ i).inl_mem_vertexFinset t⟩
      have hv2 : Sum.inl ((w₂ i).row t) ∈ unionVertexFinset w₂ Finset.univ :=
        (mem_unionVertexFinset w₂ Finset.univ _).mpr
          ⟨i, Finset.mem_univ i, (w₂ i).inl_mem_vertexFinset t⟩
      set a₁ := Classical.choose (hw1_spec (Sum.inl ((w₁ i).row t)) hv1)
      set a₂ := Classical.choose (hw2_spec (Sum.inl ((w₂ i).row t)) hv2)
      have ha_eq : a₁ = a₂ := Fin.ext hidx
      have hs1 := Classical.choose_spec (hw1_spec (Sum.inl ((w₁ i).row t)) hv1)
      have hs2 := Classical.choose_spec (hw2_spec (Sum.inl ((w₂ i).row t)) hv2)
      have hcode := congrFun hc a₁
      dsimp only [embed] at hcode
      have heq_opt :
          some (⟨Sum.inl ((w₁ i).row t),
            hsub_V w₁ (Finset.mem_filter.mp hw₁).1 hv1⟩ : ↥V_pool) =
          some ⟨Sum.inl ((w₂ i).row t),
            hsub_V w₂ (Finset.mem_filter.mp hw₂).1 hv2⟩ := by
        rw [← hs1, hcode, ha_eq, hs2]
      exact Sum.inl.inj (Subtype.ext_iff.mp (Option.some.inj heq_opt))
    · have hf_i := congrFun hf i
      have hidx := congrArg Fin.val (congrFun (congrArg Prod.snd hf_i) t)
      dsimp only [embed] at hidx
      have hw1_spec := Classical.choose_spec (hex_code _ (hsub_V w₁ (Finset.mem_filter.mp hw₁).1)
        (Finset.mem_filter.mp hw₁).2)
      have hw2_spec := Classical.choose_spec (hex_code _ (hsub_V w₂ (Finset.mem_filter.mp hw₂).1)
        (Finset.mem_filter.mp hw₂).2)
      have hv1 : Sum.inr ((w₁ i).col t) ∈ unionVertexFinset w₁ Finset.univ :=
        (mem_unionVertexFinset w₁ Finset.univ _).mpr
          ⟨i, Finset.mem_univ i, (w₁ i).inr_mem_vertexFinset t⟩
      have hv2 : Sum.inr ((w₂ i).col t) ∈ unionVertexFinset w₂ Finset.univ :=
        (mem_unionVertexFinset w₂ Finset.univ _).mpr
          ⟨i, Finset.mem_univ i, (w₂ i).inr_mem_vertexFinset t⟩
      set a₁ := Classical.choose (hw1_spec (Sum.inr ((w₁ i).col t)) hv1)
      set a₂ := Classical.choose (hw2_spec (Sum.inr ((w₂ i).col t)) hv2)
      have ha_eq : a₁ = a₂ := Fin.ext hidx
      have hs1 := Classical.choose_spec (hw1_spec (Sum.inr ((w₁ i).col t)) hv1)
      have hs2 := Classical.choose_spec (hw2_spec (Sum.inr ((w₂ i).col t)) hv2)
      have hcode := congrFun hc a₁
      dsimp only [embed] at hcode
      have heq_opt :
          some (⟨Sum.inr ((w₁ i).col t),
            hsub_V w₁ (Finset.mem_filter.mp hw₁).1 hv1⟩ : ↥V_pool) =
          some ⟨Sum.inr ((w₂ i).col t),
            hsub_V w₂ (Finset.mem_filter.mp hw₂).1 hv2⟩ := by
        rw [← hs1, hcode, ha_eq, hs2]
      exact Sum.inr.inj (Subtype.ext_iff.mp (Option.some.inj heq_opt))
  rw [← Fintype.card_coe S, ← hcard_Target]
  exact Fintype.card_le_of_injective embed hinj

end WalkFamilyBound

end ProbabilityTheory
