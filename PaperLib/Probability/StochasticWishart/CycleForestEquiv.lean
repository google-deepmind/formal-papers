module

public import PaperLib.Probability.StochasticWishart.CycleBijection
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Cycle-Forest Bijection and Single-Walk Asymptotic Enumeration

Exact decomposition, bijection, and single-walk falling-factorial enumeration for leading cycle
walks:

1. Exact decomposition `decomposeAnchoredCycleWalk` and bijection `leadingCycleWalkEquivForest`
   identifying leading cycle walks on `c` with `(s, f) : Fin p × CycleTreeForest R C r (p - r)`
   having distinct new labels disjoint from `c`.
2. Walk and injective-cycle pools `walksOn`, `injCyclesOn`, single-edge walk `singleEdgeWalk`,
   and exact falling-factorial formula `card_leadingCycleWalk_eq`.
3. Real-polynomial extension `sum_pow_length_cycleTreeForest` and asymptotic convergence
   `tendsto_card_leadingCycleWalk_div_pow` to `p * narayanaWalkWeight p r μ₁ ν₁`.

## Main declarations

* `ProbabilityTheory.leadingCycleWalkEquivForest`,
  `ProbabilityTheory.leadingCycleWalkEquivForest_symm_rowFinset`,
  `ProbabilityTheory.leadingCycleWalkEquivForest_symm_colFinset`.
* `ProbabilityTheory.walksOn`, `ProbabilityTheory.mem_walksOn`, `ProbabilityTheory.card_walksOn`.
* `ProbabilityTheory.card_leadingCycleWalk_eq`,
  `ProbabilityTheory.sum_pow_length_cycleTreeForest`,
  `ProbabilityTheory.tendsto_card_leadingCycleWalk_div_pow`.
* `ProbabilityTheory.singleEdgeWalk`, `ProbabilityTheory.injCyclesOn`,
  `ProbabilityTheory.card_injCyclesOn`.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset SimpleGraph Filter
open scoped BigOperators Topology

section LeadingCycleForestEquiv

variable {R C : Type*}

private lemma excursion_subwalk_props_T [DecidableEq R] [DecidableEq C] {p k : ℕ}
    {w : BipartiteClosedWalk R C p} {T : Finset (R × C)} (hT : T ⊆ w.edgeFinset)
    (htree : ((bipartiteEdgeGraph T).induce (w.vertexFinset : Set (R ⊕ C))).IsTree)
    (ws : BipartiteClosedWalk R C k) (hk : 0 < k) (hwsT : ws.edgeFinset ⊆ T) :
    ws.vertexFinset.card ≤ k + 1 ∧ ∀ e ∈ ws.edgeFinset, 2 ≤ ws.edgeMult e := by
  have hEV : edgeEndpoints T ⊆ w.vertexFinset := by
    rw [← edgeEndpoints_edgeFinset w]; exact edgeEndpoints_mono hT
  have hmult : ∀ e ∈ ws.edgeFinset, 2 ≤ ws.edgeMult e := fun e he ↦ by
    rcases ws.even_edgeMult_of_bridge hwsT
        (not_reachable_erase_of_isTree hEV htree (hwsT he)) with ⟨q, hq⟩
    have hpos := (BipartiteClosedWalk.mem_edgeFinset ws e).mp he
    omega
  have hsum : 2 * ws.edgeFinset.card ≤ 2 * k := by
    rw [← ws.sum_edgeMult_eq]
    calc 2 * ws.edgeFinset.card = ∑ _e ∈ ws.edgeFinset, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ ws.edgeFinset, ws.edgeMult e := Finset.sum_le_sum hmult
  have hEVs : edgeEndpoints ws.edgeFinset ⊆ ws.vertexFinset := by rw [edgeEndpoints_edgeFinset]
  have hV := card_le_card_edgeFinset_add_one_of_connected hEVs (ws.connected_induce_vertexFinset hk)
  exact ⟨by omega, hmult⟩

private lemma card_biUnion_eq_sum_of_le {α ι : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (U : Finset α)
    (hcover : U ⊆ s.biUnion f) (hsum : ∑ i ∈ s, (f i).card ≤ U.card) :
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) ∧ (∑ i ∈ s, (f i).card = U.card) := by
  classical
  have hU : U.card ≤ (s.biUnion f).card := Finset.card_le_card hcover
  have hbi : (s.biUnion f).card ≤ ∑ i ∈ s, (f i).card := Finset.card_biUnion_le
  have heq : (s.biUnion f).card = ∑ i ∈ s, (f i).card := le_antisymm hbi (hsum.trans hU)
  refine ⟨fun i hi j hj hij ↦ ?_, le_antisymm hsum (hU.trans hbi)⟩
  rw [Finset.disjoint_left]; intro x hxi hxj
  have hle1 : (s.biUnion f).card ≤ ((s.erase i).biUnion f).card + ((f i).card - 1) := by
    have hsub : s.biUnion f = f i ∪ (s.erase i).biUnion f := by
      ext y; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase]
      exact ⟨fun ⟨k, hk, hy⟩ ↦ by
          by_cases hki : k = i
          · exact Or.inl (hki ▸ hy)
          · exact Or.inr ⟨k, ⟨hki, hk⟩, hy⟩,
        by
          rintro (hy | ⟨k, ⟨_, hk⟩, hy⟩)
          · exact ⟨i, hi, hy⟩
          · exact ⟨k, hk, hy⟩⟩
    have hx_er : x ∈ (s.erase i).biUnion f :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hj⟩, hxj⟩
    have hpos : 1 ≤ (f i ∩ (s.erase i).biUnion f).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxi, hx_er⟩⟩
    have hcu := Finset.card_union_add_card_inter (f i) ((s.erase i).biUnion f)
    rw [← hsub] at hcu; omega
  have hle2 : ((s.erase i).biUnion f).card ≤ ∑ k ∈ s.erase i, (f k).card := Finset.card_biUnion_le
  have hadd := Finset.add_sum_erase s (fun k ↦ (f k).card) hi
  have hpos_i : 1 ≤ (f i).card := Finset.card_pos.mpr ⟨x, hxi⟩
  omega

private lemma sum_sub_split {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p) (t u : Fin r → Fin p)
    (ht0 : (t ⟨0, hr⟩).val = 0) (htu : ∀ i, (t i).val ≤ (u i).val)
    (hut : ∀ i (hi : i.val + 1 < r), (u i).val < (t ⟨i.val + 1, hi⟩).val) :
    (∑ i : Fin r, ((u i).val - (t i).val)) +
      (∑ i : Fin r,
        ((if hi : i.val + 1 < r then (t ⟨i.val + 1, hi⟩).val else p) - ((u i).val + 1))) =
        p - r := by
  let cut : ℕ → ℕ := fun k ↦ if hk : k < r then (t ⟨k, hk⟩).val else p
  have hcut0 : cut 0 = 0 := by
    dsimp only [cut]; split_ifs
    · exact ht0
    · omega
  have hcutr : cut r = p := by
    dsimp only [cut]; split_ifs
    · omega
    · rfl
  have htele : ∀ n ≤ r, ∑ k ∈ Finset.range n,
      (if hk : k < r then (((u ⟨k, hk⟩).val - (t ⟨k, hk⟩).val) +
        ((if hi : k + 1 < r then (t ⟨k + 1, hi⟩).val else p) - ((u ⟨k, hk⟩).val + 1)) + 1) else 0) =
      cut n - cut 0 := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hk : k < r := hn
      simp only [hk, ↓reduceDIte]
      have h1 : (t ⟨k, hk⟩).val ≤ (u ⟨k, hk⟩).val := htu ⟨k, hk⟩
      have hcutk : cut k = (t ⟨k, hk⟩).val := by simp only [cut, hk, ↓reduceDIte]
      rw [hcut0, Nat.sub_zero, hcutk]
      dsimp only [cut]; split_ifs with hk1
      · have h2 : (u ⟨k, hk⟩).val + 1 ≤ (t ⟨k + 1, hk1⟩).val := hut ⟨k, hk⟩ hk1
        omega
      · have h2 : (u ⟨k, hk⟩).val < p := (u ⟨k, hk⟩).isLt
        omega
  have hfin := htele r le_rfl
  rw [Finset.sum_range, hcut0, hcutr, Nat.sub_zero] at hfin
  simp only [Fin.isLt, ↓reduceDIte, Fin.eta, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, smul_eq_mul, mul_one] at hfin
  omega

/-- Decompose an anchored leading cycle walk on `c` into a `CycleTreeForest` with pairwise
distinct new labels disjoint from `c`. -/
lemma decomposeAnchoredCycleWalk [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (c : BipartiteClosedWalk R C r)
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col)
    {w : BipartiteClosedWalk R C p} (hw : IsAnchoredLeadingCycleWalk c w) :
    ∃ f : CycleTreeForest R C r (p - r),
      f.newRows.Nodup ∧ f.newCols.Nodup ∧
      (∀ x ∈ f.newRows, x ∉ c.rowFinset) ∧ (∀ y ∈ f.newCols, y ∉ c.colFinset) ∧
      buildAnchoredCycleWalk hr hrp c f = w := by
  have hp : 0 < p := lt_of_lt_of_le hr hrp
  obtain ⟨t, u, ht0, htu, hut, ht_eq, hu_eq⟩ :=
    cycleVisitIndices_of_isAnchored hr hrp c hrow hcol hw
  let bound : Fin r → ℕ := fun i ↦ if hi : i.val + 1 < r then (t ⟨i.val + 1, hi⟩).val else p
  have hbound_le : ∀ i : Fin r, bound i ≤ p := fun i ↦ by
    dsimp only [bound]; split_ifs with hi
    · exact (t ⟨i.val + 1, hi⟩).isLt.le
    · exact le_rfl
  have hu_lt_bound : ∀ i : Fin r, (u i).val < bound i := fun i ↦ by
    dsimp only [bound]; split_ifs with hi
    · exact hut i hi
    · exact (u i).isLt
  let a : Fin r → ℕ := fun i ↦ (u i).val - (t i).val
  let b : Fin r → ℕ := fun i ↦ bound i - ((u i).val + 1)
  have hsum_ab : ∑ i : Fin r, a i + ∑ i : Fin r, b i = p - r :=
    sum_sub_split hr hrp t u ht0 htu hut
  let rowsR : Fin r → List R := fun i ↦
    List.ofFn fun j : Fin (a i) ↦ w.row ⟨(t i).val + 1 + j.val, by
      have := (u i).isLt; have hj := j.isLt; dsimp only [a] at hj; omega⟩
  let colsR : Fin r → List C := fun i ↦
    List.ofFn fun j : Fin (a i) ↦ w.col (nextIdx ⟨(t i).val + j.val, by
      have := (u i).isLt; have hj := j.isLt; dsimp only [a] at hj; omega⟩)
  let rowsC : Fin r → List R := fun i ↦
    List.ofFn fun j : Fin (b i) ↦ w.row ⟨(u i).val + 1 + j.val, by
      have hbl := hbound_le i; have hj := j.isLt; dsimp only [b] at hj; omega⟩
  let colsC : Fin r → List C := fun i ↦
    List.ofFn fun j : Fin (b i) ↦ w.col (nextIdx ⟨(u i).val + 1 + j.val, by
      have hbl := hbound_le i; have hj := j.isLt; dsimp only [b] at hj; omega⟩)
  have hrr : ∀ i, (rowsR i).length = a i := fun i ↦ by simp [rowsR]
  have hcr : ∀ i, (colsR i).length = a i := fun i ↦ by simp [colsR]
  have hrc : ∀ i, (rowsC i).length = b i := fun i ↦ by simp [rowsC]
  have hcc : ∀ i, (colsC i).length = b i := fun i ↦ by simp [colsC]
  let e₀ := c.evenEdge ⟨0, hr⟩
  let T := if hr1 : r = 1 then w.edgeFinset else w.edgeFinset.erase e₀
  have hT_sub : T ⊆ w.edgeFinset := by
    dsimp only [T]; split_ifs
    · exact Finset.Subset.rfl
    · exact Finset.erase_subset _ _
  have htree : ((bipartiteEdgeGraph T).induce (w.vertexFinset : Set (R ⊕ C))).IsTree := by
    dsimp only [T]; split_ifs with hr1
    · rcases (isLeadingCycleWalk_def c w).mp hw.1 with
        ⟨_, _, hcE, hmult_c, hmult_out, hcardV, _⟩
      have hsum2 : 2 * w.edgeFinset.card ≤ 2 * p := by
        rw [← w.sum_edgeMult_eq]
        calc 2 * w.edgeFinset.card = ∑ _e ∈ w.edgeFinset, 2 := by simp [mul_comm]
          _ ≤ ∑ e ∈ w.edgeFinset, w.edgeMult e := Finset.sum_le_sum fun e he ↦ by
              by_cases hec : e ∈ c.edgeFinset
              · simp [hmult_c e hec, hr1]
              · exact hmult_out e he hec
      have hEV : edgeEndpoints w.edgeFinset ⊆ w.vertexFinset := by rw [edgeEndpoints_edgeFinset]
      have hconn := w.connected_induce_vertexFinset hp
      have hleV := card_le_card_edgeFinset_add_one_of_connected hEV hconn
      exact isTree_induce_bipartiteEdgeGraph_of_card_eq hEV hconn (by rw [hcardV, hr1]; omega)
    · exact tree_of_isAnchoredLeadingCycleWalk (by omega) c hrow hcol hw
  have he_ne_e₀ : ∀ (hr1 : r ≠ 1), (∀ s : Fin p, 0 < s.val → w.evenEdge s ≠ e₀) ∧
      (∀ s : Fin p, w.oddEdge s ≠ e₀) := fun hr1 ↦ by
    have hm1 : w.edgeMult e₀ = 1 := by
      have hm := ((isLeadingCycleWalk_def c w).mp hw.1).2.2.2.1 e₀
        (c.evenEdge_mem_edgeFinset ⟨0, hr⟩)
      simp only [hr1, ↓reduceIte] at hm; exact hm
    have hw0 : w.evenEdge ⟨0, hp⟩ = e₀ :=
      ((isAnchoredLeadingCycleWalk_def c w).mp hw).2 hp hr
    rw [w.edgeMult_def] at hm1
    have h1 : 1 ≤ (Finset.univ.filter fun s : Fin p ↦ w.evenEdge s = e₀).card :=
      Finset.card_pos.mpr ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩⟩
    refine ⟨fun s hs0 hs ↦ ?_, fun s hs ↦ ?_⟩
    · have h2 : 1 < (Finset.univ.filter fun t : Fin p ↦ w.evenEdge t = e₀).card :=
        Finset.one_lt_card.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩,
          ⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩,
          fun h ↦ by simp [h] at hs0⟩
      omega
    · have h2 : 1 ≤ (Finset.univ.filter fun t : Fin p ↦ w.oddEdge t = e₀).card :=
        Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      omega
  have hrow_t : ∀ i, w.row (t i) = c.row i := fun i ↦ congrArg Prod.fst (ht_eq i)
  have hcol_t : ∀ i, w.col (t i) = c.col i := fun i ↦ congrArg Prod.snd (ht_eq i)
  have hrow_u : ∀ i, w.row (u i) = c.row i := fun i ↦ congrArg Prod.fst (hu_eq i)
  have hcol_u : ∀ i, w.col (nextIdx (u i)) = c.col (nextIdx i) := fun i ↦
    congrArg Prod.snd (hu_eq i)
  have hmemT_even : ∀ s : Fin p, 0 < s.val → w.evenEdge s ∈ T := fun s hs0 ↦ by
    dsimp only [T]; split_ifs with hr1
    · exact w.evenEdge_mem_edgeFinset s
    · exact Finset.mem_erase.mpr ⟨(he_ne_e₀ hr1).1 s hs0, w.evenEdge_mem_edgeFinset s⟩
  have hmemT_odd : ∀ s : Fin p, w.oddEdge s ∈ T := fun s ↦ by
    dsimp only [T]; split_ifs with hr1
    · exact w.oddEdge_mem_edgeFinset s
    · exact Finset.mem_erase.mpr ⟨(he_ne_e₀ hr1).2 s, w.oddEdge_mem_edgeFinset s⟩
  have hrowSub_prop : ∀ i : Fin r, (ha : 0 < a i) →
      let ws := excursionWalkRow (rowsR i) (colsR i) (hrr i) (hcr i)
      ws.vertexFinset.card ≤ a i + 1 ∧ (∀ e ∈ ws.edgeFinset, 2 ≤ ws.edgeMult e) ∧
      Sum.inl (c.row i) ∈ ws.vertexFinset := by
    intro i ha; set ws := excursionWalkRow (rowsR i) (colsR i) (hrr i) (hcr i)
    have hui := (u i).isLt; have htu_i := htu i
    have hed : ws.edgeFinset ⊆ T := by
      intro e he; rw [BipartiteClosedWalk.edgeFinset_def] at he
      rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩
      · have hk : k.val < (u i).val - (t i).val := k.isLt
        have hlt1 : (t i).val + k.val < p := by omega
        have hlt2 : (t i).val + 1 + k.val < p := by omega
        have hn : nextIdx ⟨(t i).val + k.val, hlt1⟩ = ⟨(t i).val + 1 + k.val, hlt2⟩ :=
          (nextIdx_eq_add_one _ (by dsimp; omega)).trans (Fin.ext (by dsimp; omega))
        have heq : ws.evenEdge k = w.evenEdge ⟨(t i).val + 1 + k.val, hlt2⟩ := by
          simp [ws, BipartiteClosedWalk.evenEdge_apply, rowsR, colsR, hn]
        rw [heq]; exact hmemT_even _ (by dsimp; omega)
      · have hk : k.val < (u i).val - (t i).val := k.isLt
        by_cases hk1 : k.val + 1 < a i
        · have hn_ws : nextIdx k = ⟨k.val + 1, hk1⟩ := nextIdx_eq_add_one k hk1
          have hlt1 : (t i).val + 1 + k.val < p := by dsimp only [a] at hk; omega
          have h1 : (⟨(t i).val + (k.val + 1), by omega⟩ : Fin p) = ⟨(t i).val + 1 + k.val, hlt1⟩ :=
            Fin.ext (by dsimp; omega)
          have heq : ws.oddEdge k = w.oddEdge ⟨(t i).val + 1 + k.val, hlt1⟩ := by
            simp only [ws, BipartiteClosedWalk.oddEdge_apply, rowsR, colsR, hn_ws,
              excursionWalkRow_row, excursionWalkRow_col, List.getElem_ofFn]
            exact Prod.ext rfl (congrArg (fun x ↦ w.col (nextIdx x)) h1)
          rw [heq]; exact hmemT_odd _
        · have htop : k.val + 1 = a i := by have := k.isLt; omega
          have hn_ws : nextIdx k = ⟨0, ha⟩ := nextIdx_eq_zero k htop
          have ha_lt : (t i).val + 1 + k.val < p := by dsimp only [a] at htop; omega
          have hru' : (⟨(t i).val + 1 + k.val, ha_lt⟩ : Fin p) = u i :=
            Fin.ext (by dsimp only [a] at htop; dsimp; omega)
          have heq : ws.oddEdge k = w.oddEdge (t i) := by
            simp [ws, BipartiteClosedWalk.oddEdge_apply, rowsR, colsR, hn_ws, hru', hrow_u i,
              hrow_t i]
          rw [heq]; exact hmemT_odd _
    have hprops := excursion_subwalk_props_T hT_sub htree ws ha hed
    have ha_pos : 0 < (u i).val - (t i).val := ha
    have ha_lt : (t i).val + 1 + (a i - 1) < p := by dsimp only [a]; omega
    have hroot : Sum.inl (c.row i) ∈ ws.vertexFinset := by
      refine (BipartiteClosedWalk.mem_vertexFinset ws _).mpr (Or.inl ⟨⟨a i - 1, by omega⟩, ?_⟩)
      have hru' : (⟨(t i).val + 1 + (a i - 1), ha_lt⟩ : Fin p) = u i :=
        Fin.ext (by dsimp only [a]; omega)
      simp [ws, rowsR, hru', hrow_u i]
    exact ⟨hprops.1, hprops.2, hroot⟩
  have hcol_end : ∀ i : Fin r, 0 < b i →
      w.col (nextIdx ⟨(u i).val + b i, by
        have hbl := hbound_le i; have hbu := hu_lt_bound i; dsimp only [b]; omega⟩) =
        c.col (nextIdx i) := by
    intro i hb
    have hbl := hbound_le i; have hbu := hu_lt_bound i
    dsimp only [b, bound] at hb ⊢; split_ifs with hi
    · have hti1 := (t ⟨i.val + 1, hi⟩).isLt; have hut_i := hut i hi
      have hlt1 : (u i).val + ((t ⟨i.val + 1, hi⟩).val - ((u i).val + 1)) < p := by omega
      have hlt2 : (u i).val + ((t ⟨i.val + 1, hi⟩).val - ((u i).val + 1)) + 1 < p := by omega
      have hn : nextIdx ⟨(u i).val + ((t ⟨i.val + 1, hi⟩).val - ((u i).val + 1)), hlt1⟩ =
          ⟨(u i).val + ((t ⟨i.val + 1, hi⟩).val - ((u i).val + 1)) + 1, hlt2⟩ :=
        nextIdx_eq_add_one _ hlt2
      have hidx : nextIdx ⟨(u i).val + ((t ⟨i.val + 1, hi⟩).val - ((u i).val + 1)), hlt1⟩ =
          t ⟨i.val + 1, hi⟩ :=
        hn.trans (Fin.ext (by dsimp; omega))
      rw [hidx, hcol_t ⟨i.val + 1, hi⟩]; congr 1; exact (nextIdx_eq_add_one i hi).symm
    · have hir : i.val + 1 = r := by have := i.isLt; omega
      have hui := (u i).isLt
      rw [nextIdx_eq_zero ⟨(u i).val + (p - ((u i).val + 1)), by omega⟩ (by dsimp; omega)]
      have heq_c : c.col ⟨0, hr⟩ = c.col (nextIdx i) :=
        congrArg c.col (nextIdx_eq_zero i hir).symm
      have heq0 : (⟨0, hp⟩ : Fin p) = t ⟨0, hr⟩ := Fin.ext ht0.symm
      rw [← heq_c, ← hcol_t ⟨0, hr⟩, ← heq0]
  have hcolSub_prop : ∀ i : Fin r, (hb : 0 < b i) →
      let ws := excursionWalkCol (c.col (nextIdx i)) (rowsC i) (colsC i) (hrc i) (hcc i)
      ws.vertexFinset.card ≤ b i + 1 ∧ (∀ e ∈ ws.edgeFinset, 2 ≤ ws.edgeMult e) ∧
      Sum.inr (c.col (nextIdx i)) ∈ ws.vertexFinset := by
    intro i hb; set ws := excursionWalkCol (c.col (nextIdx i)) (rowsC i) (colsC i) (hrc i) (hcc i)
    have hbl := hbound_le i; have hbu := hu_lt_bound i
    dsimp only [b] at hb
    have hu1 : (u i).val + 1 < p := by omega
    have hnext_u : nextIdx (u i) = ⟨(u i).val + 1, hu1⟩ := nextIdx_eq_add_one (u i) hu1
    have hed : ws.edgeFinset ⊆ T := by
      intro e he; rw [BipartiteClosedWalk.edgeFinset_def] at he
      rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩
      · have hk : k.val < bound i - ((u i).val + 1) := k.isLt
        have hlt_k : (u i).val + 1 + k.val < p := by omega
        by_cases hk0 : k.val = 0
        · have heq : ws.evenEdge k = w.evenEdge ⟨(u i).val + 1, hu1⟩ := by
            simp only [ws, BipartiteClosedWalk.evenEdge_apply, excursionWalkCol_row,
              excursionWalkCol_col, hk0, ↓reduceIte, rowsC, List.getElem_ofFn, add_zero]
            rw [← hcol_u i, hnext_u]
          rw [heq]; exact hmemT_even _ (by dsimp; omega)
        · have hlt_p : (u i).val + 1 + (k.val - 1) < p := by omega
          have hn : nextIdx ⟨(u i).val + 1 + (k.val - 1), hlt_p⟩ = ⟨(u i).val + 1 + k.val, hlt_k⟩ :=
            (nextIdx_eq_add_one _ (by dsimp; omega)).trans (Fin.ext (by dsimp; omega))
          have hcol_k : w.col (nextIdx ⟨(u i).val + 1 + (k.val - 1), hlt_p⟩) =
              w.col ⟨(u i).val + 1 + k.val, hlt_k⟩ := congrArg w.col hn
          have heq : ws.evenEdge k = w.evenEdge ⟨(u i).val + 1 + k.val, hlt_k⟩ := by
            simp only [ws, BipartiteClosedWalk.evenEdge_apply, excursionWalkCol_row,
              excursionWalkCol_col, hk0, ↓reduceIte, rowsC, colsC, List.getElem_ofFn]
            exact Prod.ext rfl hcol_k
          rw [heq]; exact hmemT_even _ (by dsimp; omega)
      · have hk : k.val < bound i - ((u i).val + 1) := k.isLt
        have hlt_k : (u i).val + 1 + k.val < p := by omega
        by_cases hk1 : k.val + 1 < b i
        · have hn_ws : nextIdx k = ⟨k.val + 1, hk1⟩ := nextIdx_eq_add_one k hk1
          have heq : ws.oddEdge k = w.oddEdge ⟨(u i).val + 1 + k.val, hlt_k⟩ := by
            simp [ws, BipartiteClosedWalk.oddEdge_apply, hn_ws, rowsC, colsC,
              show k.val + 1 - 1 = k.val by omega]
          rw [heq]; exact hmemT_odd _
        · have htop : k.val + 1 = b i := by have := k.isLt; omega
          have hn_ws : nextIdx k = ⟨0, hb⟩ := nextIdx_eq_zero k htop
          have hlt_b : (u i).val + b i < p := by dsimp only [b]; omega
          have hidx_b : (⟨(u i).val + 1 + k.val, hlt_k⟩ : Fin p) = ⟨(u i).val + b i, hlt_b⟩ :=
            Fin.ext (by dsimp only [b] at htop; dsimp; omega)
          have hcol_eq : c.col (nextIdx i) = w.col (nextIdx ⟨(u i).val + 1 + k.val, hlt_k⟩) := by
            rw [hidx_b]; exact (hcol_end i hb).symm
          have heq : ws.oddEdge k = w.oddEdge ⟨(u i).val + 1 + k.val, hlt_k⟩ := by
            simp only [ws, BipartiteClosedWalk.oddEdge_apply, excursionWalkCol_row,
              excursionWalkCol_col, hn_ws, ↓reduceIte, rowsC, List.getElem_ofFn]
            exact Prod.ext rfl hcol_eq
          rw [heq]; exact hmemT_odd _
    have hprops := excursion_subwalk_props_T hT_sub htree ws hb hed
    have hroot : Sum.inr (c.col (nextIdx i)) ∈ ws.vertexFinset :=
      (BipartiteClosedWalk.mem_vertexFinset ws _).mpr
        (Or.inr ⟨⟨0, hb⟩, by simp [ws]⟩)
    exact ⟨hprops.1, hprops.2, hroot⟩
  let piece : Fin (1 + 2 * r) → Finset (R ⊕ C) := fun k ↦
    if hk0 : k.val = 0 then c.vertexFinset
    else if hkr : k.val - 1 < r then
      let i : Fin r := ⟨k.val - 1, hkr⟩
      if ha : 0 < a i then
        (excursionWalkRow (rowsR i) (colsR i) (hrr i) (hcr i)).vertexFinset \ {Sum.inl (c.row i)}
      else ∅
    else
      let i : Fin r := ⟨k.val - 1 - r, by omega⟩
      if hb : 0 < b i then
        (excursionWalkCol (c.col (nextIdx i)) (rowsC i) (colsC i) (hrc i) (hcc i)).vertexFinset \
          {Sum.inr (c.col (nextIdx i))}
      else ∅
  have hmem_c : piece ⟨0, by omega⟩ = c.vertexFinset := by simp [piece]
  have hpiece_row : ∀ i : Fin r, 0 < a i → piece ⟨1 + i.val, by omega⟩ =
      (excursionWalkRow (rowsR i) (colsR i) (hrr i) (hcr i)).vertexFinset \
        {Sum.inl (c.row i)} := fun i ha ↦ by
    have hne : (1 + i.val) ≠ 0 := by omega
    have hlt : 1 + i.val - 1 < r := by have := i.isLt; omega
    have hi_eq : (⟨1 + i.val - 1, hlt⟩ : Fin r) = i := Fin.ext (by simp)
    have h_eq : ∀ j : Fin r, j = i →
        (if ha' : 0 < a j then
          (excursionWalkRow (rowsR j) (colsR j) (hrr j) (hcr j)).vertexFinset \
            {Sum.inl (c.row j)}
        else ∅) =
        (excursionWalkRow (rowsR i) (colsR i) (hrr i) (hcr i)).vertexFinset \
          {Sum.inl (c.row i)} := by
      rintro j rfl; simp only [ha, ↓reduceDIte]
    dsimp only [piece]
    simp only [hne, hlt, ↓reduceDIte]
    exact h_eq ⟨1 + i.val - 1, hlt⟩ hi_eq
  have hpiece_col : ∀ i : Fin r, 0 < b i → piece ⟨1 + r + i.val, by omega⟩ =
      (excursionWalkCol (c.col (nextIdx i)) (rowsC i) (colsC i) (hrc i) (hcc i)).vertexFinset \
        {Sum.inr (c.col (nextIdx i))} := fun i hb ↦ by
    have hne : (1 + r + i.val) ≠ 0 := by omega
    have hnlt : ¬ (1 + r + i.val - 1 < r) := by omega
    have hi_eq : (⟨1 + r + i.val - 1 - r, by have := i.isLt; omega⟩ : Fin r) = i :=
      Fin.ext (by dsimp; omega)
    have h_eq : ∀ j : Fin r, j = i →
        (if hb' : 0 < b j then
          (excursionWalkCol (c.col (nextIdx j)) (rowsC j) (colsC j) (hrc j)
            (hcc j)).vertexFinset \ {Sum.inr (c.col (nextIdx j))}
        else ∅) =
        (excursionWalkCol (c.col (nextIdx i)) (rowsC i) (colsC i) (hrc i) (hcc i)).vertexFinset \
          {Sum.inr (c.col (nextIdx i))} := by
      rintro j rfl; simp only [hb, ↓reduceDIte]
    dsimp only [piece]
    simp only [hne, hnlt, ↓reduceDIte]
    exact h_eq ⟨1 + r + i.val - 1 - r, by have := i.isLt; omega⟩ hi_eq
  have hcover : w.vertexFinset ⊆ Finset.univ.biUnion piece := by
    intro v hv
    have hfind : ∀ s : Fin p, ∃ i : Fin r, (t i).val ≤ s.val ∧ s.val < bound i := by
      intro s
      let S := (Finset.range r).filter fun n ↦ if hn : n < r then (t ⟨n, hn⟩).val ≤ s.val else False
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega : 0 < r), by
          split_ifs
          · rw [show (⟨0, ‹_›⟩ : Fin r) = ⟨0, hr⟩ from rfl, ht0]; exact Nat.zero_le _
          · omega⟩⟩
      let m := S.max' hSne
      have hmS := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      have hmr : m < r := Finset.mem_range.mp hmS.1
      have hmle : (t ⟨m, hmr⟩).val ≤ s.val := by
        have h2 := hmS.2
        change (if hn : m < r then (t ⟨m, hn⟩).val ≤ s.val else False) at h2
        simp only [hmr, ↓reduceDIte] at h2; exact h2
      refine ⟨⟨m, hmr⟩, hmle, ?_⟩
      dsimp only [bound]; split_ifs with hm1
      · by_contra hge
        have hm1S : m + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hm1, by simp only [hm1, ↓reduceDIte]; exact le_of_not_gt hge⟩
        have := Finset.le_max' S (m + 1) hm1S; omega
      · exact s.isLt
    rcases (BipartiteClosedWalk.mem_vertexFinset w v).mp hv with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · obtain ⟨i, hti, hs_end⟩ := hfind s
      by_cases hst : s.val = (t i).val
      · have hsr : w.row s = c.row i := by rw [show s = t i from Fin.ext hst, hrow_t i]
        exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _,
          by rw [hmem_c, hsr]; exact c.inl_mem_vertexFinset i⟩
      · by_cases hsu : s.val ≤ (u i).val
        · have ha : 0 < a i := by dsimp only [a]; omega
          by_cases heqc : w.row s = c.row i
          · exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _,
              by rw [hmem_c, heqc]; exact c.inl_mem_vertexFinset i⟩
          · refine Finset.mem_biUnion.mpr ⟨⟨1 + i.val, by omega⟩, Finset.mem_univ _, ?_⟩
            rw [hpiece_row i ha, Finset.mem_sdiff, Finset.mem_singleton]
            refine ⟨(BipartiteClosedWalk.mem_vertexFinset _ _).mpr
              (Or.inl ⟨⟨s.val - ((t i).val + 1), by dsimp only [a]; omega⟩, ?_⟩), by simp [heqc]⟩
            simp [rowsR, show (t i).val + 1 + (s.val - ((t i).val + 1)) = s.val by omega]
        · have hb : 0 < b i := by dsimp only [b]; omega
          by_cases heqc : w.row s = c.row i
          · exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _,
              by rw [hmem_c, heqc]; exact c.inl_mem_vertexFinset i⟩
          · refine Finset.mem_biUnion.mpr ⟨⟨1 + r + i.val, by omega⟩, Finset.mem_univ _, ?_⟩
            rw [hpiece_col i hb, Finset.mem_sdiff, Finset.mem_singleton]
            refine ⟨(BipartiteClosedWalk.mem_vertexFinset _ _).mpr
              (Or.inl ⟨⟨s.val - ((u i).val + 1), by dsimp only [b]; omega⟩, ?_⟩), by simp⟩
            simp [rowsC, show (u i).val + 1 + (s.val - ((u i).val + 1)) = s.val by omega]
    · obtain ⟨s', rfl⟩ := (nextIdxEquiv p).surjective s
      simp only [nextIdxEquiv_apply]
      obtain ⟨i, hti, hs_end⟩ := hfind s'
      by_cases hsu : s'.val < (u i).val
      · have ha : 0 < a i := by dsimp only [a]; omega
        refine Finset.mem_biUnion.mpr ⟨⟨1 + i.val, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [hpiece_row i ha, Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨(BipartiteClosedWalk.mem_vertexFinset _ _).mpr
          (Or.inr ⟨⟨s'.val - (t i).val, by dsimp only [a]; omega⟩, ?_⟩), by simp⟩
        simp [colsR, show (t i).val + (s'.val - (t i).val) = s'.val by omega]
      · by_cases hsu_eq : s'.val = (u i).val
        · have hsc : w.col (nextIdx s') = c.col (nextIdx i) := by
            rw [show s' = u i from Fin.ext hsu_eq, hcol_u i]
          exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _,
            by rw [hmem_c, hsc]; exact c.inr_mem_vertexFinset (nextIdx i)⟩
        · have hb : 0 < b i := by dsimp only [b]; omega
          by_cases heqc : w.col (nextIdx s') = c.col (nextIdx i)
          · exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _,
              by rw [hmem_c, heqc]; exact c.inr_mem_vertexFinset (nextIdx i)⟩
          · refine Finset.mem_biUnion.mpr ⟨⟨1 + r + i.val, by omega⟩, Finset.mem_univ _, ?_⟩
            rw [hpiece_col i hb, Finset.mem_sdiff, Finset.mem_singleton]
            have hidx_pos : 0 < s'.val - (u i).val := by omega
            have hbi_lt : (u i).val + b i < p := by
              have hbl := hbound_le i; have hbu := hu_lt_bound i; dsimp only [b]; omega
            have hs_ne : s'.val ≠ (u i).val + b i := by
              intro heqs
              have hs_eq : s' = ⟨(u i).val + b i, hbi_lt⟩ := Fin.ext heqs
              exact heqc (hs_eq ▸ hcol_end i hb)
            have hidx_lt : s'.val - (u i).val < b i := by dsimp only [b] at hs_ne ⊢; omega
            refine ⟨(BipartiteClosedWalk.mem_vertexFinset _ _).mpr
              (Or.inr ⟨⟨s'.val - (u i).val, hidx_lt⟩, ?_⟩), by simp [heqc]⟩
            simp [Nat.ne_of_gt hidx_pos, colsC,
              show (u i).val + 1 + (s'.val - (u i).val - 1) = s'.val by omega]
  let cap : Fin (1 + 2 * r) → ℕ := fun k ↦
    if hk0 : k.val = 0 then 2 * r
    else if hkr : k.val - 1 < r then a ⟨k.val - 1, hkr⟩ else b ⟨k.val - 1 - r, by omega⟩
  have hcap_row : ∀ i : Fin r, cap ⟨1 + i.val, by omega⟩ = a i := fun i ↦ by
    have hne : (1 + i.val) ≠ 0 := by omega
    have hlt : 1 + i.val - 1 < r := by have := i.isLt; omega
    have hi_eq : (⟨1 + i.val - 1, hlt⟩ : Fin r) = i := Fin.ext (by simp)
    dsimp only [cap]; simp only [hne, hlt, hi_eq, ↓reduceDIte]
  have hcap_col : ∀ i : Fin r, cap ⟨1 + r + i.val, by omega⟩ = b i := fun i ↦ by
    have hne : (1 + r + i.val) ≠ 0 := by omega
    have hnlt : ¬ (1 + r + i.val - 1 < r) := by omega
    have hi_eq : (⟨1 + r + i.val - 1 - r, by have := i.isLt; omega⟩ : Fin r) = i :=
      Fin.ext (by dsimp; omega)
    dsimp only [cap]; simp only [hne, hnlt, hi_eq, ↓reduceDIte]
  have hpiece_le : ∀ k : Fin (1 + 2 * r), (piece k).card ≤ cap k := by
    intro k
    by_cases hk0 : k.val = 0
    · simp only [piece, cap, hk0, ↓reduceDIte]
      exact (c.card_vertexFinset_of_injective hrow hcol).le
    · by_cases hkr : k.val - 1 < r
      · simp only [piece, cap, hk0, hkr, ↓reduceDIte]
        split_ifs with ha
        · have hp' := hrowSub_prop ⟨k.val - 1, hkr⟩ ha
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp'.2.2),
            Finset.card_singleton]
          omega
        · simp
      · simp only [piece, cap, hk0, hkr, ↓reduceDIte]
        split_ifs with hb
        · have hp' := hcolSub_prop ⟨k.val - 1 - r, by omega⟩ hb
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp'.2.2),
            Finset.card_singleton]
          omega
        · simp
  have hsum_cap : ∑ k : Fin (1 + 2 * r), cap k = w.vertexFinset.card := by
    rw [Fin.sum_univ_add (a := 1) (b := 2 * r)]
    have h1 : (∑ k : Fin 1, cap (Fin.castAdd (2 * r) k)) = 2 * r := by
      rw [Fin.sum_univ_one]
      have hk0 : (Fin.castAdd (2 * r) (0 : Fin 1)).val = 0 := rfl
      dsimp only [cap]; simp only [hk0, ↓reduceDIte]
    have h2 : (∑ k : Fin (2 * r), cap (Fin.natAdd 1 k)) =
        ∑ i : Fin r, a i + ∑ i : Fin r, b i := by
      rw [← Equiv.sum_comp (finCongr (two_mul r)).symm, Fin.sum_univ_add (a := r) (b := r)]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx : Fin.natAdd 1 ((finCongr (two_mul r)).symm (Fin.castAdd r i)) =
            ⟨1 + i.val, by omega⟩ := Fin.ext (by dsimp)
        rw [hidx]; exact hcap_row i
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx : Fin.natAdd 1 ((finCongr (two_mul r)).symm (Fin.natAdd r i)) =
            ⟨1 + r + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hcap_col i
    rw [h1, h2, hsum_ab, ((isLeadingCycleWalk_def c w).mp hw.1).2.2.2.2.2.1]; omega
  obtain ⟨hdisj_piece, hsum_eq⟩ := card_biUnion_eq_sum_of_le Finset.univ piece w.vertexFinset hcover
    ((Finset.sum_le_sum fun k _ ↦ hpiece_le k).trans hsum_cap.le)
  have hdisj : ∀ j₁ j₂ : Fin (1 + 2 * r), j₁ ≠ j₂ → Disjoint (piece j₁) (piece j₂) :=
    fun j₁ j₂ hij ↦ hdisj_piece j₁ (Finset.mem_univ j₁) j₂ (Finset.mem_univ j₂) hij
  have hpiece_eq : ∀ k : Fin (1 + 2 * r), (piece k).card = cap k := fun k ↦
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hpiece_le j)).mp (hsum_eq.trans hsum_cap.symm) k
      (Finset.mem_univ k)
  have hrow_exc : ∀ i : Fin r, IsRowExcursion (a i) (c.row i) (rowsR i) (colsR i) := by
    intro i; refine ⟨hrr i, hcr i, fun ha ↦ ?_⟩
    have hp' := hrowSub_prop i ha
    have hpeq' : (piece ⟨1 + i.val, by omega⟩).card = a i :=
      (hpiece_eq ⟨1 + i.val, by omega⟩).trans (hcap_row i)
    rw [hpiece_row i ha, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp'.2.2),
      Finset.card_singleton] at hpeq'
    have htu_i := htu i; have hui := (u i).isLt; have ha' : 0 < (u i).val - (t i).val := ha
    have ha_lt : (t i).val + 1 + (a i - 1) < p := by dsimp only [a]; omega
    have hlast : (rowsR i)[a i - 1]'(by rw [hrr i]; omega) = c.row i := by
      have hidx : (⟨(t i).val + 1 + (a i - 1), ha_lt⟩ : Fin p) = u i :=
        Fin.ext (by dsimp only [a]; omega)
      simp only [rowsR, List.getElem_ofFn, hidx]
      exact hrow_u i
    exact ⟨hlast, by omega, hp'.2.1⟩
  have hcol_exc : ∀ i : Fin r,
      IsColExcursion (b i) (c.col (nextIdx i)) (rowsC i) (colsC i) := by
    intro i; refine ⟨hrc i, hcc i, fun hb ↦ ?_⟩
    have hp' := hcolSub_prop i hb
    have hpeq' : (piece ⟨1 + r + i.val, by omega⟩).card = b i :=
      (hpiece_eq ⟨1 + r + i.val, by omega⟩).trans (hcap_col i)
    rw [hpiece_col i hb, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp'.2.2),
      Finset.card_singleton] at hpeq'
    have hbl := hbound_le i; have hbu := hu_lt_bound i
    have hbi_lt : (u i).val + b i < p := by dsimp only [b]; omega
    have hlast : (colsC i)[b i - 1]'(by rw [hcc i]; omega) = c.col (nextIdx i) := by
      simp only [colsC, List.getElem_ofFn]
      have hidx : (⟨(u i).val + 1 + (b i - 1), by dsimp only [b]; omega⟩ : Fin p) =
          ⟨(u i).val + b i, hbi_lt⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; exact hcol_end i hb
    exact ⟨hlast, by omega, hp'.2.1⟩
  have hle_pr : ∀ i : Fin r, a i ≤ p - r ∧ b i ≤ p - r := fun i ↦ by
    have ha_le : a i ≤ ∑ k : Fin r, a k := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
    have hb_le : b i ≤ ∑ k : Fin r, b k := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  let rt : ∀ i : Fin r, PlanarTree R C true (a i) := fun i ↦
    PlanarTree.parseRow (a i) (c.row i) (rowsR i) (colsR i) (hrr i) (hcr i)
  let ct : ∀ j : Fin r, PlanarTree R C false (b ((nextIdxEquiv r).symm j)) := fun j ↦
    let i := (nextIdxEquiv r).symm j
    PlanarTree.parseCol (b i) (c.col (nextIdx i)) (rowsC i) (colsC i) (hrc i) (hcc i)
  let f : CycleTreeForest R C r (p - r) :=
    { rowSize := fun i ↦ ⟨a i, Nat.lt_succ_of_le (hle_pr i).1⟩
      colSize := fun j ↦ ⟨b ((nextIdxEquiv r).symm j), Nat.lt_succ_of_le (hle_pr _).2⟩
      sum_eq := by
        dsimp only
        rw [Equiv.sum_comp (nextIdxEquiv r).symm (fun i ↦ b i)]
        exact hsum_ab
      rowTrees := rt
      colTrees := ct }
  have hrt_spec : ∀ i, PlanarTree.rowsFromRow (c.row i) (f.rowTrees i) = rowsR i ∧
      PlanarTree.colsFromRow (c.row i) (f.rowTrees i) = colsR i ∧
      (f.rowTrees i).newRows.Nodup ∧ (f.rowTrees i).newCols.Nodup ∧
      c.row i ∉ (f.rowTrees i).newRows := fun i ↦
    parseRow_isRowExcursion (c.row i) (rowsR i) (colsR i) (hrr i) (hcr i) (hrow_exc i)
  have hct_spec : ∀ i,
      PlanarTree.rowsFromCol (c.col (nextIdx i)) (ct (nextIdx i)) = rowsC i ∧
      PlanarTree.colsFromCol (c.col (nextIdx i)) (ct (nextIdx i)) = colsC i ∧
      (ct (nextIdx i)).newRows.Nodup ∧ (ct (nextIdx i)).newCols.Nodup ∧
      c.col (nextIdx i) ∉ (ct (nextIdx i)).newCols := fun i ↦ by
    have hij : (nextIdxEquiv r).symm (nextIdx i) = i := (nextIdxEquiv r).symm_apply_apply i
    dsimp only [ct]; rw [hij]
    exact parseCol_isColExcursion (c.col (nextIdx i)) (rowsC i) (colsC i)
      (hrc i) (hcc i) (hcol_exc i)
  have hmem_piece_row : ∀ (i : Fin r),
      (∀ x ∈ (f.rowTrees i).newRows, Sum.inl x ∈ piece ⟨1 + i.val, by omega⟩) ∧
      (∀ y ∈ (f.rowTrees i).newCols, Sum.inr y ∈ piece ⟨1 + i.val, by omega⟩) := by
    intro i; obtain ⟨hrr_eq, hcr_eq, _, _, hrnmem⟩ := hrt_spec i; constructor
    · intro x hx
      have hx' : x ∈ rowsR i := by rw [← hrr_eq, PlanarTree.mem_rowsFromRow_iff]; exact Or.inl hx
      rcases List.mem_iff_getElem.mp hx' with ⟨k, hk, rfl⟩
      have ha : 0 < a i := by rw [hrr i] at hk; omega
      rw [hpiece_row i ha, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨(BipartiteClosedWalk.mem_vertexFinset _ _).mpr (Or.inl ⟨⟨k, hrr i ▸ hk⟩, rfl⟩),
        fun h ↦ hrnmem (by have heq := Sum.inl.inj h; rwa [← heq])⟩
    · intro y hy
      have hy' : y ∈ colsR i := by rw [← hcr_eq, PlanarTree.mem_colsFromRow_iff]; exact hy
      rcases List.mem_iff_getElem.mp hy' with ⟨k, hk, rfl⟩
      have ha : 0 < a i := by rw [hcr i] at hk; omega
      rw [hpiece_row i ha, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨(BipartiteClosedWalk.mem_vertexFinset _ _).mpr
        (Or.inr ⟨⟨k, hcr i ▸ hk⟩, rfl⟩), by simp⟩
  have hmem_piece_col : ∀ (i : Fin r),
      (∀ x ∈ (ct (nextIdx i)).newRows, Sum.inl x ∈ piece ⟨1 + r + i.val, by omega⟩) ∧
      (∀ y ∈ (ct (nextIdx i)).newCols, Sum.inr y ∈ piece ⟨1 + r + i.val, by omega⟩) := by
    intro i; obtain ⟨hrc_eq, hcc_eq, _, _, hcnmem⟩ := hct_spec i
    constructor
    · intro x hx
      have hx' : x ∈ rowsC i := by rw [← hrc_eq, PlanarTree.mem_rowsFromCol_iff]; exact hx
      rcases List.mem_iff_getElem.mp hx' with ⟨k, hk, rfl⟩
      have hb : 0 < b i := by rw [hrc i] at hk; omega
      rw [hpiece_col i hb, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨(BipartiteClosedWalk.mem_vertexFinset _ _).mpr
        (Or.inl ⟨⟨k, hrc i ▸ hk⟩, rfl⟩), by simp⟩
    · intro y hy
      have hy' : y ∈ colsC i := by rw [← hcc_eq, PlanarTree.mem_colsFromCol_iff]; exact Or.inl hy
      rcases List.mem_iff_getElem.mp hy' with ⟨k, hk, rfl⟩
      have hb : 0 < b i := by rw [hcc i] at hk; omega
      have hk1 : k + 1 < b i := by
        by_contra hge
        have hlast_idx : k = b i - 1 := by rw [hcc i] at hk; omega
        have hlast_eq : (colsC i)[k]'hk = c.col (nextIdx i) := by
          have := (isColExcursion_def (b i) (c.col (nextIdx i)) (rowsC i) (colsC i)).mp
            (hcol_exc i)
          rcases this with ⟨_, _, hb_last⟩
          simpa [hlast_idx] using (hb_last hb).1
        exact hcnmem (hlast_eq ▸ hy)
      rw [hpiece_col i hb, Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨(BipartiteClosedWalk.mem_vertexFinset _ _).mpr
        (Or.inr ⟨⟨k + 1, hk1⟩, by simp⟩),
        fun h ↦ hcnmem (by have heq := Sum.inr.inj h; rwa [← heq])⟩
  have hmem_piece_col' : ∀ (j : Fin r),
      let i := (nextIdxEquiv r).symm j
      (∀ x ∈ (f.colTrees j).newRows, Sum.inl x ∈ piece ⟨1 + r + i.val, by omega⟩) ∧
      (∀ y ∈ (f.colTrees j).newCols, Sum.inr y ∈ piece ⟨1 + r + i.val, by omega⟩) := fun j ↦ by
    have hij : nextIdx ((nextIdxEquiv r).symm j) = j := (nextIdxEquiv r).apply_symm_apply j
    have h := hmem_piece_col ((nextIdxEquiv r).symm j)
    rw [hij] at h
    exact h
  have hR_nodup : f.newRows.Nodup := by
    rw [CycleTreeForest.newRows_def, List.nodup_append, List.nodup_flatten, List.nodup_flatten]
    refine ⟨⟨fun l hl ↦ ?_, ?_⟩, ⟨fun l hl ↦ ?_, ?_⟩, ?_⟩
    · rw [List.mem_ofFn] at hl; rcases hl with ⟨i, rfl⟩; exact (hrt_spec i).2.2.1
    · rw [List.pairwise_iff_getElem]; intro i₁ i₂ hi₁ hi₂ hlt x hx₁ hx₂
      rw [List.length_ofFn] at hi₁ hi₂; rw [List.getElem_ofFn] at hx₁ hx₂
      exact Finset.disjoint_left.mp
        (hdisj ⟨1 + i₁, by omega⟩ ⟨1 + i₂, by omega⟩ (by simp [Fin.ext_iff]; omega))
        ((hmem_piece_row ⟨i₁, hi₁⟩).1 x hx₁) ((hmem_piece_row ⟨i₂, hi₂⟩).1 x hx₂)
    · rw [List.mem_ofFn] at hl; rcases hl with ⟨j, rfl⟩
      have hj := (nextIdxEquiv r).apply_symm_apply j
      change (ct j).newRows.Nodup; rw [← hj]; exact (hct_spec _).2.2.1
    · rw [List.pairwise_iff_getElem]; intro j₁ j₂ hj₁ hj₂ hlt x hx₁ hx₂
      rw [List.length_ofFn] at hj₁ hj₂; rw [List.getElem_ofFn] at hx₁ hx₂
      have hne : (nextIdxEquiv r).symm ⟨j₁, hj₁⟩ ≠ (nextIdxEquiv r).symm ⟨j₂, hj₂⟩ :=
        fun h ↦ Nat.ne_of_lt hlt (Fin.ext_iff.mp ((nextIdxEquiv r).symm.injective h))
      exact Finset.disjoint_left.mp
        (hdisj ⟨1 + r + ((nextIdxEquiv r).symm ⟨j₁, hj₁⟩).val, by omega⟩
          ⟨1 + r + ((nextIdxEquiv r).symm ⟨j₂, hj₂⟩).val, by omega⟩ (by simp [Fin.ext_iff]; omega))
        ((hmem_piece_col' ⟨j₁, hj₁⟩).1 x hx₁) ((hmem_piece_col' ⟨j₂, hj₂⟩).1 x hx₂)
    · intro x hx₁ y hx₂ hxy; subst hxy
      rw [List.mem_flatten] at hx₁ hx₂
      rcases hx₁ with ⟨l₁, hl₁, hxl₁⟩; rcases hx₂ with ⟨l₂, hl₂, hxl₂⟩
      rw [List.mem_ofFn] at hl₁ hl₂; rcases hl₁ with ⟨i, rfl⟩; rcases hl₂ with ⟨j, rfl⟩
      exact Finset.disjoint_left.mp
        (hdisj ⟨1 + i.val, by omega⟩ ⟨1 + r + ((nextIdxEquiv r).symm j).val, by omega⟩
          (by simp [Fin.ext_iff]; omega))
        ((hmem_piece_row i).1 x hxl₁) ((hmem_piece_col' j).1 x hxl₂)
  have hC_nodup : f.newCols.Nodup := by
    rw [CycleTreeForest.newCols_def, List.nodup_append, List.nodup_flatten, List.nodup_flatten]
    refine ⟨⟨fun l hl ↦ ?_, ?_⟩, ⟨fun l hl ↦ ?_, ?_⟩, ?_⟩
    · rw [List.mem_ofFn] at hl; rcases hl with ⟨i, rfl⟩; exact (hrt_spec i).2.2.2.1
    · rw [List.pairwise_iff_getElem]; intro i₁ i₂ hi₁ hi₂ hlt y hy₁ hy₂
      rw [List.length_ofFn] at hi₁ hi₂; rw [List.getElem_ofFn] at hy₁ hy₂
      exact Finset.disjoint_left.mp
        (hdisj ⟨1 + i₁, by omega⟩ ⟨1 + i₂, by omega⟩ (by simp [Fin.ext_iff]; omega))
        ((hmem_piece_row ⟨i₁, hi₁⟩).2 y hy₁) ((hmem_piece_row ⟨i₂, hi₂⟩).2 y hy₂)
    · rw [List.mem_ofFn] at hl; rcases hl with ⟨j, rfl⟩
      have hj := (nextIdxEquiv r).apply_symm_apply j
      change (ct j).newCols.Nodup; rw [← hj]; exact (hct_spec _).2.2.2.1
    · rw [List.pairwise_iff_getElem]; intro j₁ j₂ hj₁ hj₂ hlt y hy₁ hy₂
      rw [List.length_ofFn] at hj₁ hj₂; rw [List.getElem_ofFn] at hy₁ hy₂
      have hne : (nextIdxEquiv r).symm ⟨j₁, hj₁⟩ ≠ (nextIdxEquiv r).symm ⟨j₂, hj₂⟩ :=
        fun h ↦ Nat.ne_of_lt hlt (Fin.ext_iff.mp ((nextIdxEquiv r).symm.injective h))
      exact Finset.disjoint_left.mp
        (hdisj ⟨1 + r + ((nextIdxEquiv r).symm ⟨j₁, hj₁⟩).val, by omega⟩
          ⟨1 + r + ((nextIdxEquiv r).symm ⟨j₂, hj₂⟩).val, by omega⟩ (by simp [Fin.ext_iff]; omega))
        ((hmem_piece_col' ⟨j₁, hj₁⟩).2 y hy₁) ((hmem_piece_col' ⟨j₂, hj₂⟩).2 y hy₂)
    · intro x hx₁ y hx₂ hxy; subst hxy
      rw [List.mem_flatten] at hx₁ hx₂
      rcases hx₁ with ⟨l₁, hl₁, hxl₁⟩; rcases hx₂ with ⟨l₂, hl₂, hxl₂⟩
      rw [List.mem_ofFn] at hl₁ hl₂; rcases hl₁ with ⟨i, rfl⟩; rcases hl₂ with ⟨j, rfl⟩
      exact Finset.disjoint_left.mp
        (hdisj ⟨1 + i.val, by omega⟩ ⟨1 + r + ((nextIdxEquiv r).symm j).val, by omega⟩
          (by simp [Fin.ext_iff]; omega))
        ((hmem_piece_row i).2 x hxl₁) ((hmem_piece_col' j).2 x hxl₂)
  have hRc : ∀ x ∈ f.newRows, x ∉ c.rowFinset := by
    intro x hx hxc; rcases (BipartiteClosedWalk.mem_rowFinset c x).mp hxc with ⟨k, rfl⟩
    have hxc0 : Sum.inl (c.row k) ∈ piece ⟨0, by omega⟩ := by simp [piece, c.inl_mem_vertexFinset k]
    rw [CycleTreeForest.newRows_def, List.mem_append, List.mem_flatten, List.mem_flatten] at hx
    rcases hx with ⟨l, hl, hxl⟩ | ⟨l, hl, hxl⟩ <;> rw [List.mem_ofFn] at hl <;>
      rcases hl with ⟨i, rfl⟩
    · exact Finset.disjoint_left.mp
        (hdisj ⟨0, by omega⟩ ⟨1 + i.val, by omega⟩ (Fin.ext_iff.not.mpr (by dsimp; omega))) hxc0
        ((hmem_piece_row i).1 _ hxl)
    · exact Finset.disjoint_left.mp
        (hdisj ⟨0, by omega⟩ ⟨1 + r + ((nextIdxEquiv r).symm i).val, by omega⟩
          (Fin.ext_iff.not.mpr (by dsimp; omega))) hxc0 ((hmem_piece_col' i).1 _ hxl)
  have hCc : ∀ y ∈ f.newCols, y ∉ c.colFinset := by
    intro y hy hyc; rcases (BipartiteClosedWalk.mem_colFinset c y).mp hyc with ⟨k, rfl⟩
    have hyc0 : Sum.inr (c.col k) ∈ piece ⟨0, by omega⟩ := by simp [piece, c.inr_mem_vertexFinset k]
    rw [CycleTreeForest.newCols_def, List.mem_append, List.mem_flatten, List.mem_flatten] at hy
    rcases hy with ⟨l, hl, hyl⟩ | ⟨l, hl, hyl⟩ <;> rw [List.mem_ofFn] at hl <;>
      rcases hl with ⟨i, rfl⟩
    · exact Finset.disjoint_left.mp
        (hdisj ⟨0, by omega⟩ ⟨1 + i.val, by omega⟩ (Fin.ext_iff.not.mpr (by dsimp; omega))) hyc0
        ((hmem_piece_row i).2 _ hyl)
    · exact Finset.disjoint_left.mp
        (hdisj ⟨0, by omega⟩ ⟨1 + r + ((nextIdxEquiv r).symm i).val, by omega⟩
          (Fin.ext_iff.not.mpr (by dsimp; omega))) hyc0 ((hmem_piece_col' i).2 _ hyl)
  have hbuild : buildAnchoredCycleWalk hr hrp c f = w := by
    refine buildAnchoredCycleWalk_eq_of_slices hr hrp c f w t u ht0 htu hut hrow_t hcol_u
      (fun i ↦ (hrt_spec i).1.symm) (fun i ↦ (hrt_spec i).2.1.symm) ?_ ?_
    · intro i; exact (hct_spec i).1.symm
    · intro i; exact (hct_spec i).2.1.symm
  exact ⟨f, hR_nodup, hC_nodup, hRc, hCc, hbuild⟩

private lemma cycleTreeForest_ext {r m : ℕ} {f₁ f₂ : CycleTreeForest R C r m}
    (hr : f₁.rowSize = f₂.rowSize) (hc : f₁.colSize = f₂.colSize)
    (hrt : ∀ i, HEq (f₁.rowTrees i) (f₂.rowTrees i))
    (hct : ∀ j, HEq (f₁.colTrees j) (f₂.colTrees j)) : f₁ = f₂ := by
  cases f₁ with | mk rs₁ cs₁ _ rt₁ ct₁ =>
  cases f₂ with | mk rs₂ cs₂ _ rt₂ ct₂ =>
  dsimp only at hr hc hrt hct
  subst hr; subst hc; congr 1
  · funext i; exact eq_of_heq (hrt i)
  · funext j; exact eq_of_heq (hct j)

private lemma parseRow_heq_of_eq [DecidableEq R] [DecidableEq C] {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (r₀ : R) (rows : List R) (cols : List C) (hr : rows.length = k₁) (hc : cols.length = k₁)
    (t : PlanarTree R C true k₂)
    (hrows : rows = PlanarTree.rowsFromRow r₀ t) (hcols : cols = PlanarTree.colsFromRow r₀ t)
    (hR : t.newRows.Nodup) (hC : t.newCols.Nodup) (hr0 : r₀ ∉ t.newRows) :
    HEq (PlanarTree.parseRow k₁ r₀ rows cols hr hc) t := by
  subst hk; subst hrows; subst hcols
  exact heq_of_eq (PlanarTree.parseRow_rowsFrom_colsFrom r₀ t hR hC hr0)

private lemma parseCol_heq_of_eq [DecidableEq R] [DecidableEq C] {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (c₀ : C) (rows : List R) (cols : List C) (hr : rows.length = k₁) (hc : cols.length = k₁)
    (t : PlanarTree R C false k₂)
    (hrows : rows = PlanarTree.rowsFromCol c₀ t) (hcols : cols = PlanarTree.colsFromCol c₀ t)
    (hR : t.newRows.Nodup) (hC : t.newCols.Nodup) (hc0 : c₀ ∉ t.newCols) :
    HEq (PlanarTree.parseCol k₁ c₀ rows cols hr hc) t := by
  subst hk; subst hrows; subst hcols
  exact heq_of_eq (PlanarTree.parseCol_rowsFrom_colsFrom c₀ t hR hC hc0)

/-- Injectivity of `buildAnchoredCycleWalk` on `CycleTreeForest`s with pairwise distinct new labels
disjoint from `c`. -/
lemma buildAnchoredCycleWalk_injective [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (c : BipartiteClosedWalk R C r)
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col)
    {f₁ f₂ : CycleTreeForest R C r (p - r)}
    (hR₁ : f₁.newRows.Nodup) (hC₁ : f₁.newCols.Nodup)
    (hRc₁ : ∀ x ∈ f₁.newRows, x ∉ c.rowFinset) (hCc₁ : ∀ y ∈ f₁.newCols, y ∉ c.colFinset)
    (hR₂ : f₂.newRows.Nodup) (hC₂ : f₂.newCols.Nodup)
    (hRc₂ : ∀ x ∈ f₂.newRows, x ∉ c.rowFinset) (hCc₂ : ∀ y ∈ f₂.newCols, y ∉ c.colFinset)
    (heq : buildAnchoredCycleWalk hr hrp c f₁ = buildAnchoredCycleWalk hr hrp c f₂) :
    f₁ = f₂ := by
  have hp : 0 < p := lt_of_lt_of_le hr hrp
  set w := buildAnchoredCycleWalk hr hrp c f₁
  have hw₁ : IsAnchoredLeadingCycleWalk c w :=
    isAnchoredLeadingCycleWalk_build hr hrp c hrow hcol f₁ hR₁ hC₁ hRc₁ hCc₁
  obtain ⟨t₁, u₁, ht₁0, _, _, ht₁e, hu₁o, hrr₁, hcr₁, hrc₁, hcc₁⟩ :=
    buildAnchoredCycleWalk_block_indices hr hrp c f₁
  obtain ⟨t₂, u₂, ht₂0, _, _, ht₂e, hu₂o, hrr₂, hcr₂, hrc₂, hcc₂⟩ :=
    buildAnchoredCycleWalk_block_indices hr hrp c f₂
  rw [← heq] at ht₂e hu₂o hrr₂ hcr₂ hrc₂ hcc₂
  have ht_eq : t₁ = t₂ := by
    ext1 i
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, hr⟩ := Fin.ext hi0
      rw [hi]; exact Fin.ext (ht₁0.trans ht₂0.symm)
    · have hm1 := ((isLeadingCycleWalk_def c w).mp hw₁.1).2.2.2.1 (c.evenEdge i)
        (c.evenEdge_mem_edgeFinset i)
      simp only [show r ≠ 1 by omega, ↓reduceIte, w.edgeMult_def] at hm1
      have h1 : (Finset.univ.filter fun s : Fin p ↦ w.evenEdge s = c.evenEdge i).card = 1 := by
        have hpos : 0 < (Finset.univ.filter fun s : Fin p ↦ w.evenEdge s = c.evenEdge i).card :=
          Finset.card_pos.mpr ⟨t₁ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₁e i⟩⟩
        omega
      rcases Finset.card_eq_one.mp h1 with ⟨s, hs⟩
      have hs1 : t₁ i = s := Finset.mem_singleton.mp
        (by rw [← hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₁e i⟩)
      have hs2 : t₂ i = s := Finset.mem_singleton.mp
        (by rw [← hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₂e i⟩)
      exact hs1.trans hs2.symm
  have hu_eq : u₁ = u₂ := by
    ext1 i
    by_cases hr1 : r = 1
    · have hm2 := ((isLeadingCycleWalk_def c w).mp hw₁.1).2.2.2.1 (c.oddEdge i)
        (c.oddEdge_mem_edgeFinset i)
      simp only [hr1, ↓reduceIte, w.edgeMult_def] at hm2
      have hce : c.oddEdge i = c.evenEdge ⟨0, hr⟩ := by
        simp only [BipartiteClosedWalk.oddEdge_apply, BipartiteClosedWalk.evenEdge_apply]
        have hi0 : i = ⟨0, hr⟩ := Fin.ext (by have := i.isLt; omega)
        have hni0 : nextIdx i = ⟨0, hr⟩ := Fin.ext (by have := (nextIdx i).isLt; omega)
        rw [hni0, hi0]
      have hpos_ev : 1 ≤ (Finset.univ.filter fun s : Fin p ↦ w.evenEdge s = c.oddEdge i).card :=
        Finset.card_pos.mpr ⟨t₁ ⟨0, hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ht₁e ⟨0, hr⟩).trans hce.symm⟩⟩
      have hpos_od : 1 ≤ (Finset.univ.filter fun s : Fin p ↦ w.oddEdge s = c.oddEdge i).card :=
        Finset.card_pos.mpr ⟨u₁ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁o i⟩⟩
      have h1 : (Finset.univ.filter fun s : Fin p ↦ w.oddEdge s = c.oddEdge i).card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨s, hs⟩
      have hs1 : u₁ i = s := Finset.mem_singleton.mp
        (by rw [← hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁o i⟩)
      have hs2 : u₂ i = s := Finset.mem_singleton.mp
        (by rw [← hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂o i⟩)
      exact hs1.trans hs2.symm
    · have hm1 := ((isLeadingCycleWalk_def c w).mp hw₁.1).2.2.2.1 (c.oddEdge i)
        (c.oddEdge_mem_edgeFinset i)
      simp only [hr1, ↓reduceIte, w.edgeMult_def] at hm1
      have hpos_od : 1 ≤ (Finset.univ.filter fun s : Fin p ↦ w.oddEdge s = c.oddEdge i).card :=
        Finset.card_pos.mpr ⟨u₁ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁o i⟩⟩
      have h1 : (Finset.univ.filter fun s : Fin p ↦ w.oddEdge s = c.oddEdge i).card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨s, hs⟩
      have hs1 : u₁ i = s := Finset.mem_singleton.mp
        (by rw [← hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁o i⟩)
      have hs2 : u₂ i = s := Finset.mem_singleton.mp
        (by rw [← hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂o i⟩)
      exact hs1.trans hs2.symm
  subst ht_eq; subst hu_eq
  have hrs : f₁.rowSize = f₂.rowSize := by
    funext i; apply Fin.ext
    have h := congrArg List.length ((hrr₁ i).symm.trans (hrr₂ i))
    simpa using h
  have hcs : f₁.colSize = f₂.colSize := by
    funext j; obtain ⟨i, rfl⟩ := (nextIdxEquiv r).surjective j
    apply Fin.ext
    have h := congrArg List.length ((hrc₁ i).symm.trans (hrc₂ i))
    simpa using h
  have hRf₁ := hR₁; have hCf₁ := hC₁
  rw [CycleTreeForest.newRows_def, List.nodup_append, List.nodup_flatten,
    List.nodup_flatten] at hRf₁
  rw [CycleTreeForest.newCols_def, List.nodup_append, List.nodup_flatten,
    List.nodup_flatten] at hCf₁
  refine cycleTreeForest_ext hrs hcs (fun i ↦ ?_) (fun j ↦ ?_)
  · have hsz : (f₁.rowSize i).val = (f₂.rowSize i).val := congrArg Fin.val (congrFun hrs i)
    have hrows := (hrr₁ i).symm.trans (hrr₂ i)
    have hcols := (hcr₁ i).symm.trans (hcr₂ i)
    have hnr := hRf₁.1.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hnc := hCf₁.1.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hr0 : c.row i ∉ (f₁.rowTrees i).newRows := fun h ↦
      hRc₁ _ (CycleTreeForest.mem_newRows_of_rowTree h)
        ((BipartiteClosedWalk.mem_rowFinset c _).mpr ⟨i, rfl⟩)
    have hparse₁' := parseRow_heq_of_eq rfl (c.row i)
      (PlanarTree.rowsFromRow (c.row i) (f₁.rowTrees i))
      (PlanarTree.colsFromRow (c.row i) (f₁.rowTrees i)) (by simp) (by simp)
      (f₁.rowTrees i) rfl rfl hnr hnc hr0
    have hparse₂ := parseRow_heq_of_eq hsz (c.row i)
      (PlanarTree.rowsFromRow (c.row i) (f₁.rowTrees i))
      (PlanarTree.colsFromRow (c.row i) (f₁.rowTrees i)) (by simp) (by simp)
      (f₂.rowTrees i) hrows hcols
      ((List.nodup_flatten.mp ((List.nodup_append.mp
          (by rwa [CycleTreeForest.newRows_def] at hR₂)).1)).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
      ((List.nodup_flatten.mp ((List.nodup_append.mp
          (by rwa [CycleTreeForest.newCols_def] at hC₂)).1)).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
      (fun h ↦ hRc₂ _ (CycleTreeForest.mem_newRows_of_rowTree h)
        ((BipartiteClosedWalk.mem_rowFinset c _).mpr ⟨i, rfl⟩))
    exact hparse₁'.symm.trans hparse₂
  · obtain ⟨i, rfl⟩ := (nextIdxEquiv r).surjective j
    have hsz : (f₁.colSize (nextIdx i)).val = (f₂.colSize (nextIdx i)).val :=
      congrArg Fin.val (congrFun hcs (nextIdx i))
    have hrows := (hrc₁ i).symm.trans (hrc₂ i)
    have hcols := (hcc₁ i).symm.trans (hcc₂ i)
    have hnr := hRf₁.2.1.1 _ (List.mem_ofFn.mpr ⟨nextIdx i, rfl⟩)
    have hnc := hCf₁.2.1.1 _ (List.mem_ofFn.mpr ⟨nextIdx i, rfl⟩)
    have hc0 : c.col (nextIdx i) ∉ (f₁.colTrees (nextIdx i)).newCols := fun h ↦
      hCc₁ _ (CycleTreeForest.mem_newCols_of_colTree h)
        ((BipartiteClosedWalk.mem_colFinset c _).mpr ⟨nextIdx i, rfl⟩)
    have hparse₁' := parseCol_heq_of_eq rfl (c.col (nextIdx i))
      (PlanarTree.rowsFromCol (c.col (nextIdx i)) (f₁.colTrees (nextIdx i)))
      (PlanarTree.colsFromCol (c.col (nextIdx i)) (f₁.colTrees (nextIdx i))) (by simp) (by simp)
      (f₁.colTrees (nextIdx i)) rfl rfl hnr hnc hc0
    have hparse₂ := parseCol_heq_of_eq hsz (c.col (nextIdx i))
      (PlanarTree.rowsFromCol (c.col (nextIdx i)) (f₁.colTrees (nextIdx i)))
      (PlanarTree.colsFromCol (c.col (nextIdx i)) (f₁.colTrees (nextIdx i))) (by simp) (by simp)
      (f₂.colTrees (nextIdx i)) hrows hcols
      ((List.nodup_flatten.mp ((List.nodup_append.mp
          (by rwa [CycleTreeForest.newRows_def] at hR₂)).2.1)).1
        _ (List.mem_ofFn.mpr ⟨nextIdx i, rfl⟩))
      ((List.nodup_flatten.mp ((List.nodup_append.mp
          (by rwa [CycleTreeForest.newCols_def] at hC₂)).2.1)).1
        _ (List.mem_ofFn.mpr ⟨nextIdx i, rfl⟩))
      (fun h ↦ hCc₂ _ (CycleTreeForest.mem_newCols_of_colTree h)
        ((BipartiteClosedWalk.mem_colFinset c _).mpr ⟨nextIdx i, rfl⟩))
    exact hparse₁'.symm.trans hparse₂

/-- Bijection between anchored leading cycle walks of length `2 * p` on `c` and `CycleTreeForest`s
with pairwise distinct new labels disjoint from `c`. -/
noncomputable def anchoredCycleWalkEquivForest [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (c : BipartiteClosedWalk R C r)
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col) :
    { w : BipartiteClosedWalk R C p // IsAnchoredLeadingCycleWalk c w } ≃
      { f : CycleTreeForest R C r (p - r) //
        f.newRows.Nodup ∧ f.newCols.Nodup ∧
        (∀ x ∈ f.newRows, x ∉ c.rowFinset) ∧ (∀ y ∈ f.newCols, y ∉ c.colFinset) } where
  toFun w :=
    let h := decomposeAnchoredCycleWalk hr hrp c hrow hcol w.property
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1,
      (Classical.choose_spec h).2.2.1, (Classical.choose_spec h).2.2.2.1⟩
  invFun f := ⟨buildAnchoredCycleWalk hr hrp c f.val,
    isAnchoredLeadingCycleWalk_build hr hrp c hrow hcol f.val f.property.1 f.property.2.1
      f.property.2.2.1 f.property.2.2.2⟩
  left_inv w := Subtype.ext
    (Classical.choose_spec (decomposeAnchoredCycleWalk hr hrp c hrow hcol w.property)).2.2.2.2
  right_inv f := Subtype.ext (by
    dsimp only
    have hw := isAnchoredLeadingCycleWalk_build hr hrp c hrow hcol f.val
      f.property.1 f.property.2.1 f.property.2.2.1 f.property.2.2.2
    have hspec := Classical.choose_spec (decomposeAnchoredCycleWalk hr hrp c hrow hcol hw)
    exact buildAnchoredCycleWalk_injective hr hrp c hrow hcol
      hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
      f.property.1 f.property.2.1 f.property.2.2.1 f.property.2.2.2 hspec.2.2.2.2)

/-- **Cycle-Forest Bijection**: leading cycle walks of length `2 * p` on a fixed injective cycle `c`
of length `2 * r` (`1 ≤ r ≤ p`) correspond bijectively to `(s, f)` where `s : Fin p` is the cyclic
anchor position and `f : CycleTreeForest R C r (p - r)` has distinct new labels disjoint from `c`.
-/
noncomputable def leadingCycleWalkEquivForest [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (c : BipartiteClosedWalk R C r)
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col) :
    { w : BipartiteClosedWalk R C p // IsLeadingCycleWalk c w } ≃
      Fin p × { f : CycleTreeForest R C r (p - r) //
        f.newRows.Nodup ∧ f.newCols.Nodup ∧
        (∀ x ∈ f.newRows, x ∉ c.rowFinset) ∧ (∀ y ∈ f.newCols, y ∉ c.colFinset) } :=
  (leadingCycleWalkEquivShiftAnchor c hrow hcol).trans
    (Equiv.prodCongr (Equiv.refl (Fin p)) (anchoredCycleWalkEquivForest hr hrp c hrow hcol))

lemma rowFinset_shift [DecidableEq R] {p : ℕ}
    (w : BipartiteClosedWalk R C p) (s : Fin p) : (w.shift s).rowFinset = w.rowFinset := by
  ext x; simp only [BipartiteClosedWalk.mem_rowFinset, BipartiteClosedWalk.shift_row]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨_, ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨BipartiteClosedWalk.addIdx (BipartiteClosedWalk.negIdx s) t, by
      rw [← BipartiteClosedWalk.addIdx_assoc, BipartiteClosedWalk.addIdx_negIdx,
        BipartiteClosedWalk.zero_addIdx]
      exact ht⟩⟩

lemma colFinset_shift [DecidableEq C] {p : ℕ}
    (w : BipartiteClosedWalk R C p) (s : Fin p) : (w.shift s).colFinset = w.colFinset := by
  ext y; simp only [BipartiteClosedWalk.mem_colFinset, BipartiteClosedWalk.shift_col]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨_, ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨BipartiteClosedWalk.addIdx (BipartiteClosedWalk.negIdx s) t, by
      rw [← BipartiteClosedWalk.addIdx_assoc, BipartiteClosedWalk.addIdx_negIdx,
        BipartiteClosedWalk.zero_addIdx]
      exact ht⟩⟩

lemma rowFinset_reverse [DecidableEq R] {r : ℕ} (c : BipartiteClosedWalk R C r) :
    c.reverse.rowFinset = c.rowFinset := by
  ext x; simp only [BipartiteClosedWalk.mem_rowFinset, BipartiteClosedWalk.reverse_row]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, hk⟩, fun ⟨k, hk⟩ ↦ ⟨BipartiteClosedWalk.revIdx k, by simpa using hk⟩⟩

lemma colFinset_reverse [DecidableEq C] {r : ℕ} (c : BipartiteClosedWalk R C r) :
    c.reverse.colFinset = c.colFinset := by
  ext y; simp only [BipartiteClosedWalk.mem_colFinset, BipartiteClosedWalk.reverse_col]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, hk⟩, fun ⟨k, hk⟩ ↦ ⟨BipartiteClosedWalk.negIdx k, by simpa using hk⟩⟩

private lemma leadingCycleWalkEquivForest_symm_val [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (c : BipartiteClosedWalk R C r)
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col)
    (sf : Fin p × { f : CycleTreeForest R C r (p - r) //
        f.newRows.Nodup ∧ f.newCols.Nodup ∧
        (∀ x ∈ f.newRows, x ∉ c.rowFinset) ∧ (∀ y ∈ f.newCols, y ∉ c.colFinset) }) :
    ((leadingCycleWalkEquivForest hr hrp c hrow hcol).symm sf).val =
      (buildAnchoredCycleWalk hr hrp c sf.2.val).shift (BipartiteClosedWalk.negIdx sf.1) := rfl

@[simp]
lemma leadingCycleWalkEquivForest_symm_rowFinset [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (c : BipartiteClosedWalk R C r)
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col)
    (sf : Fin p × { f : CycleTreeForest R C r (p - r) //
        f.newRows.Nodup ∧ f.newCols.Nodup ∧
        (∀ x ∈ f.newRows, x ∉ c.rowFinset) ∧ (∀ y ∈ f.newCols, y ∉ c.colFinset) }) :
    ((leadingCycleWalkEquivForest hr hrp c hrow hcol).symm sf).val.rowFinset =
      c.rowFinset ∪ sf.2.val.newRows.toFinset := by
  rw [leadingCycleWalkEquivForest_symm_val, rowFinset_shift, rowFinset_buildAnchoredCycleWalk]

@[simp]
lemma leadingCycleWalkEquivForest_symm_colFinset [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (c : BipartiteClosedWalk R C r)
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col)
    (sf : Fin p × { f : CycleTreeForest R C r (p - r) //
        f.newRows.Nodup ∧ f.newCols.Nodup ∧
        (∀ x ∈ f.newRows, x ∉ c.rowFinset) ∧ (∀ y ∈ f.newCols, y ∉ c.colFinset) }) :
    ((leadingCycleWalkEquivForest hr hrp c hrow hcol).symm sf).val.colFinset =
      c.colFinset ∪ sf.2.val.newCols.toFinset := by
  rw [leadingCycleWalkEquivForest_symm_val, colFinset_shift, colFinset_buildAnchoredCycleWalk]

end LeadingCycleForestEquiv

section SingleWalkCounting

variable {R C : Type*}

/-- The finite set of bipartite closed walks of length `2 * p` whose row vertices lie in `R_pool`
and whose column vertices lie in `C_pool`. -/
def walksOn (R_pool : Finset R) (C_pool : Finset C) (p : ℕ) :
    Finset (BipartiteClosedWalk R C p) :=
  (Fintype.piFinset (fun _ : Fin p ↦ R_pool) ×ˢ
    Fintype.piFinset (fun _ : Fin p ↦ C_pool)).map
    ⟨fun x ↦ { row := x.1, col := x.2 }, fun x y h ↦ by
      cases x; cases y; simp only [BipartiteClosedWalk.mk.injEq] at h
      exact Prod.ext h.1 h.2⟩

lemma walksOn_def (R_pool : Finset R) (C_pool : Finset C)
    (p : ℕ) :
    walksOn R_pool C_pool p =
      (Fintype.piFinset (fun _ : Fin p ↦ R_pool) ×ˢ
        Fintype.piFinset (fun _ : Fin p ↦ C_pool)).map
        ⟨fun x ↦ { row := x.1, col := x.2 }, fun x y h ↦ by
          cases x; cases y; simp only [BipartiteClosedWalk.mk.injEq] at h
          exact Prod.ext h.1 h.2⟩ := rfl

@[simp, grind =]
lemma mem_walksOn [DecidableEq R] [DecidableEq C] {R_pool : Finset R} {C_pool : Finset C}
    {p : ℕ} {w : BipartiteClosedWalk R C p} :
    w ∈ walksOn R_pool C_pool p ↔ w.rowFinset ⊆ R_pool ∧ w.colFinset ⊆ C_pool := by
  simp only [walksOn, Finset.mem_map, Finset.mem_product, Fintype.mem_piFinset,
    Finset.subset_iff, BipartiteClosedWalk.mem_rowFinset, BipartiteClosedWalk.mem_colFinset]
  constructor
  · rintro ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩
    exact ⟨fun x ⟨t, ht⟩ ↦ ht ▸ hr t, fun y ⟨t, ht⟩ ↦ ht ▸ hc t⟩
  · rintro ⟨hr, hc⟩
    exact ⟨(w.row, w.col), ⟨fun t ↦ hr ⟨t, rfl⟩, fun t ↦ hc ⟨t, rfl⟩⟩, rfl⟩

@[simp]
lemma card_walksOn (R_pool : Finset R) (C_pool : Finset C)
    (p : ℕ) :
    (walksOn R_pool C_pool p).card = R_pool.card ^ p * C_pool.card ^ p := by
  rw [walksOn, Finset.card_map, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp

private lemma sigma_emb_eq {R C : Type*} {r m : ℕ} {R_sub : Finset R} {C_sub : Finset C}
    {S₁ S₂ : CycleTreeForest Unit Unit r m} (hS : S₁ = S₂)
    {p₁ : (Fin S₁.newRows.length ↪ ↥R_sub) × (Fin S₁.newCols.length ↪ ↥C_sub)}
    {p₂ : (Fin S₂.newRows.length ↪ ↥R_sub) × (Fin S₂.newCols.length ↪ ↥C_sub)}
    (hr : ∀ (i₁ : Fin S₁.newRows.length) (i₂ : Fin S₂.newRows.length),
      i₁.val = i₂.val → p₁.1 i₁ = p₂.1 i₂)
    (hc : ∀ (j₁ : Fin S₁.newCols.length) (j₂ : Fin S₂.newCols.length),
      j₁.val = j₂.val → p₁.2 j₁ = p₂.2 j₂) :
    (⟨S₁, p₁⟩ : Σ S : CycleTreeForest Unit Unit r m,
      (Fin S.newRows.length ↪ ↥R_sub) × (Fin S.newCols.length ↪ ↥C_sub)) = ⟨S₂, p₂⟩ := by
  subst hS; congr 1
  ext i <;> [exact congrArg Subtype.val (hr i i rfl); exact congrArg Subtype.val (hc i i rfl)]

private noncomputable def distinctOnEquivSigma {r m : ℕ}
    (R_sub : Finset R) (C_sub : Finset C) :
    { f : CycleTreeForest R C r m // f.IsDistinctOn R_sub C_sub } ≃
      Σ S : CycleTreeForest Unit Unit r m,
        (Fin S.newRows.length ↪ ↥R_sub) × (Fin S.newCols.length ↪ ↥C_sub) where
  toFun f :=
    let S := f.val.shape
    let hr : f.val.newRows.length = S.newRows.length := f.val.length_newRows_shape.symm
    let hc : f.val.newCols.length = S.newCols.length := f.val.length_newCols_shape.symm
    have hdis := (CycleTreeForest.isDistinctOn_iff _ _ _).mp f.property
    ⟨S,
      (⟨fun i ↦ ⟨f.val.newRows[i.val]'(hr.symm ▸ i.isLt), hdis.2.1 _ (List.getElem_mem _)⟩,
        fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hdis.1).mp (congrArg Subtype.val h))⟩,
       ⟨fun j ↦ ⟨f.val.newCols[j.val]'(hc.symm ▸ j.isLt), hdis.2.2.2 _ (List.getElem_mem _)⟩,
        fun _ _ h ↦
          Fin.ext ((List.Nodup.getElem_inj_iff hdis.2.2.1).mp (congrArg Subtype.val h))⟩)⟩
  invFun se :=
    let S := se.1
    let rs := List.ofFn fun i : Fin S.newRows.length ↦ (se.2.1 i).val
    let cs := List.ofFn fun j : Fin S.newCols.length ↦ (se.2.2 j).val
    ⟨CycleTreeForest.fill S rs cs (by simp [rs]) (by simp [cs]),
      (CycleTreeForest.isDistinctOn_iff _ _ _).mpr
        ⟨by rw [CycleTreeForest.newRows_fill]
            exact List.nodup_ofFn.mpr (fun _ _ h ↦ se.2.1.injective (Subtype.ext h)),
         fun x hx ↦ by
            rw [CycleTreeForest.newRows_fill, List.mem_ofFn] at hx
            rcases hx with ⟨i, rfl⟩; exact (se.2.1 i).property,
         by rw [CycleTreeForest.newCols_fill]
            exact List.nodup_ofFn.mpr (fun _ _ h ↦ se.2.2.injective (Subtype.ext h)),
         fun y hy ↦ by
            rw [CycleTreeForest.newCols_fill, List.mem_ofFn] at hy
            rcases hy with ⟨j, rfl⟩; exact (se.2.2 j).property⟩⟩
  left_inv f := by
    apply Subtype.ext; dsimp only
    have hr : f.val.newRows.length = f.val.shape.newRows.length := f.val.length_newRows_shape.symm
    have hc : f.val.newCols.length = f.val.shape.newCols.length := f.val.length_newCols_shape.symm
    refine Eq.trans (CycleTreeForest.fill_congr rfl ?_ ?_ _ _ _ _)
      (CycleTreeForest.fill_newRows_newCols f.val)
    · refine List.ext_getElem (List.length_ofFn.trans hr.symm) fun i hi _ ↦ by
        rw [List.getElem_ofFn]; rfl
    · refine List.ext_getElem (List.length_ofFn.trans hc.symm) fun j hj _ ↦ by
        rw [List.getElem_ofFn]; rfl
  right_inv se := by
    rcases se with ⟨S, e₁, e₂⟩
    dsimp only
    let rs := List.ofFn fun i : Fin S.newRows.length ↦ (e₁ i).val
    let cs := List.ofFn fun j : Fin S.newCols.length ↦ (e₂ j).val
    refine sigma_emb_eq (CycleTreeForest.shape_fill S rs cs (by simp [rs]) (by simp [cs]))
      (fun i₁ i₂ hi ↦ Subtype.ext ?_) (fun j₁ j₂ hj ↦ Subtype.ext ?_)
    · dsimp only
      simp only [CycleTreeForest.newRows_fill, rs, List.getElem_ofFn]
      exact congrArg (fun k ↦ (e₁ k).val) (Fin.ext hi)
    · dsimp only
      simp only [CycleTreeForest.newCols_fill, cs, List.getElem_ofFn]
      exact congrArg (fun k ↦ (e₂ k).val) (Fin.ext hj)

/-- Exact falling-factorial count of leading cycle walks of length `2 * p` on a fixed injective
`2 * r`-cycle `c` using vertices from `R_pool × C_pool`. -/
theorem card_leadingCycleWalk_eq [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (R_pool : Finset R) (C_pool : Finset C)
    (c : BipartiteClosedWalk R C r)
    [DecidablePred (IsLeadingCycleWalk c : BipartiteClosedWalk R C p → Prop)]
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col)
    (hcR : c.rowFinset ⊆ R_pool) (hcC : c.colFinset ⊆ C_pool) :
    ((walksOn R_pool C_pool p).filter fun w ↦ IsLeadingCycleWalk c w).card =
      p * ∑ S : CycleTreeForest Unit Unit r (p - r),
        (R_pool.card - r).descFactorial S.newRows.length *
          (C_pool.card - r).descFactorial S.newCols.length := by
  let e := leadingCycleWalkEquivForest hr hrp c hrow hcol
  have hbij₁ : { w // w ∈ (walksOn R_pool C_pool p).filter fun w ↦ IsLeadingCycleWalk c w } ≃
      Fin p × { f : CycleTreeForest R C r (p - r) //
        f.IsDistinctOn (R_pool \ c.rowFinset) (C_pool \ c.colFinset) } :=
    { toFun := fun w ↦ by
        let sf := e ⟨w.val, (Finset.mem_filter.mp w.property).2⟩
        have hw_on : ((e.symm sf).val) ∈ walksOn R_pool C_pool p := by
          have heq : (e.symm sf).val = w.val := congrArg Subtype.val (e.left_inv _)
          rw [heq]; exact (Finset.mem_filter.mp w.property).1
        have hrow_sub := (mem_walksOn.mp hw_on).1
        have hcol_sub := (mem_walksOn.mp hw_on).2
        rw [leadingCycleWalkEquivForest_symm_rowFinset hr hrp c hrow hcol sf] at hrow_sub
        rw [leadingCycleWalkEquivForest_symm_colFinset hr hrp c hrow hcol sf] at hcol_sub
        exact (sf.1, ⟨sf.2.val, (CycleTreeForest.isDistinctOn_iff _ _ _).mpr
          ⟨sf.2.property.1, fun x hx ↦ Finset.mem_sdiff.mpr
            ⟨hrow_sub (Finset.mem_union_right _ (List.mem_toFinset.mpr hx)),
              sf.2.property.2.2.1 x hx⟩,
           sf.2.property.2.1, fun y hy ↦ Finset.mem_sdiff.mpr
            ⟨hcol_sub (Finset.mem_union_right _ (List.mem_toFinset.mpr hy)),
              sf.2.property.2.2.2 y hy⟩⟩⟩)
      invFun := fun sf ↦
        have hdis := (CycleTreeForest.isDistinctOn_iff _ _ _).mp sf.2.property
        let sf' : Fin p × { f : CycleTreeForest R C r (p - r) //
            f.newRows.Nodup ∧ f.newCols.Nodup ∧
            (∀ x ∈ f.newRows, x ∉ c.rowFinset) ∧ (∀ y ∈ f.newCols, y ∉ c.colFinset) } :=
          (sf.1, ⟨sf.2.val, hdis.1, hdis.2.2.1,
            fun x hx ↦ (Finset.mem_sdiff.mp (hdis.2.1 x hx)).2,
            fun y hy ↦ (Finset.mem_sdiff.mp (hdis.2.2.2 y hy)).2⟩)
        ⟨(e.symm sf').val, Finset.mem_filter.mpr ⟨mem_walksOn.mpr
          ⟨by rw [leadingCycleWalkEquivForest_symm_rowFinset hr hrp c hrow hcol sf']
              exact Finset.union_subset hcR fun x hx ↦
                (Finset.mem_sdiff.mp (hdis.2.1 x (List.mem_toFinset.mp hx))).1,
           by rw [leadingCycleWalkEquivForest_symm_colFinset hr hrp c hrow hcol sf']
              exact Finset.union_subset hcC fun y hy ↦
                (Finset.mem_sdiff.mp (hdis.2.2.2 y (List.mem_toFinset.mp hy))).1⟩,
          (e.symm sf').property⟩⟩
      left_inv := fun w ↦ Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val (e.left_inv ⟨w.val, (Finset.mem_filter.mp w.property).2⟩))
      right_inv := fun sf ↦ by
        rcases sf with ⟨s, ⟨f, hf⟩⟩
        dsimp only
        have hdis := (CycleTreeForest.isDistinctOn_iff _ _ _).mp hf
        let sf' : Fin p × { f : CycleTreeForest R C r (p - r) //
            f.newRows.Nodup ∧ f.newCols.Nodup ∧
            (∀ x ∈ f.newRows, x ∉ c.rowFinset) ∧ (∀ y ∈ f.newCols, y ∉ c.colFinset) } :=
          (s, ⟨f, hdis.1, hdis.2.2.1,
            fun x hx ↦ (Finset.mem_sdiff.mp (hdis.2.1 x hx)).2,
            fun y hy ↦ (Finset.mem_sdiff.mp (hdis.2.2.2 y hy)).2⟩)
        have hright : e (e.symm sf') = sf' := e.right_inv sf'
        have h1 : (e (e.symm sf')).1 = s := congrArg Prod.fst hright
        have h2 : (e (e.symm sf')).2.val = f := congrArg (fun q ↦ q.2.val) hright
        exact Prod.ext h1 (Subtype.ext h2) }
  let hbij := hbij₁.trans ((Equiv.refl (Fin p)).prodCongr
    (distinctOnEquivSigma (R_pool \ c.rowFinset) (C_pool \ c.colFinset)))
  rw [← Fintype.card_coe ((walksOn R_pool C_pool p).filter fun w ↦ IsLeadingCycleWalk c w),
    Fintype.card_congr hbij, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
    Finset.card_sdiff_of_subset hcR, card_rowFinset_of_injective c hrow,
    Finset.card_sdiff_of_subset hcC, card_colFinset_of_injective c hcol]

private lemma poly_eval_eq_of_forall_nat (P Q : Polynomial ℝ)
    (h : ∀ k : ℕ, P.eval (k : ℝ) = Q.eval (k : ℝ)) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℝ := (Finset.range ((P - Q).natDegree + 1)).image (Nat.cast : ℕ → ℝ)
  have hS : S ⊆ (P - Q).roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub).mpr
      (by simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, h k, sub_self]))
  have hle := (Finset.card_le_card hS).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P - Q)))
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hle
  omega

/-- Polynomial identity extending the `CycleTreeForest` power sum to arbitrary real parameters
`μ, ν : ℝ`. -/
theorem sum_pow_length_cycleTreeForest {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p) (μ ν : ℝ) :
    ∑ S : CycleTreeForest Unit Unit r (p - r),
      μ ^ S.newRows.length * ν ^ S.newCols.length = narayanaWalkWeight p r μ ν := by
  have hnat : ∀ k₂ : ℕ,
      ∑ S : CycleTreeForest Unit Unit r (p - r),
        μ ^ S.newRows.length * (k₂ : ℝ) ^ S.newCols.length =
          narayanaWalkWeight p r μ (k₂ : ℝ) := fun k₂ ↦ by
    let P : Polynomial ℝ := ∑ S : CycleTreeForest Unit Unit r (p - r),
      Polynomial.C ((k₂ : ℝ) ^ S.newCols.length) * Polynomial.X ^ S.newRows.length
    let Q : Polynomial ℝ := Polynomial.C ((r : ℝ) / p) * ∑ a ∈ Finset.range (p - r + 1),
      Polynomial.C ((p.choose a : ℝ) * (p.choose (p - r - a) : ℝ) * (k₂ : ℝ) ^ a) *
        Polynomial.X ^ (p - r - a)
    have hpq : P = Q := poly_eval_eq_of_forall_nat P Q fun k₁ ↦ by
      have hn := CycleTreeForest.sum_pow_length_cycleTreeForest_nat (p := p) (r := r) hr hrp k₁ k₂
      rw [narayanaWalkWeight_of_le hr hrp, Finset.mul_sum] at hn
      simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      calc ∑ x : CycleTreeForest Unit Unit r (p - r),
              (k₂ : ℝ) ^ x.newCols.length * (k₁ : ℝ) ^ x.newRows.length
          = ∑ x : CycleTreeForest Unit Unit r (p - r),
              (k₁ : ℝ) ^ x.newRows.length * (k₂ : ℝ) ^ x.newCols.length :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = ∑ x ∈ Finset.range (p - r + 1),
              (r : ℝ) / p * ((p.choose x : ℝ) * (p.choose (p - r - x) : ℝ) *
                (k₂ : ℝ) ^ x * (k₁ : ℝ) ^ (p - r - x)) := by simpa using hn
        _ = ∑ x ∈ Finset.range (p - r + 1),
              (r : ℝ) / p * ((p.choose x : ℝ) * (p.choose (p - r - x) : ℝ) * (k₂ : ℝ) ^ x *
                (k₁ : ℝ) ^ (p - r - x)) := rfl
    simpa [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, narayanaWalkWeight_of_le hr hrp, Finset.mul_sum,
      mul_assoc, mul_left_comm, mul_comm] using congrArg (Polynomial.eval μ) hpq
  let P₂ : Polynomial ℝ := ∑ S : CycleTreeForest Unit Unit r (p - r),
    Polynomial.C (μ ^ S.newRows.length) * Polynomial.X ^ S.newCols.length
  let Q₂ : Polynomial ℝ := Polynomial.C ((r : ℝ) / p) * ∑ a ∈ Finset.range (p - r + 1),
    Polynomial.C ((p.choose a : ℝ) * (p.choose (p - r - a) : ℝ) * μ ^ (p - r - a)) *
      Polynomial.X ^ a
  have hpq₂ : P₂ = Q₂ := poly_eval_eq_of_forall_nat P₂ Q₂ fun k₂ ↦ by
    have hn := hnat k₂
    rw [narayanaWalkWeight_of_le hr hrp, Finset.mul_sum] at hn
    simp only [P₂, Q₂, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    calc ∑ x : CycleTreeForest Unit Unit r (p - r),
            μ ^ x.newRows.length * (k₂ : ℝ) ^ x.newCols.length
        = ∑ x ∈ Finset.range (p - r + 1),
            (r : ℝ) / p * ((p.choose x : ℝ) * (p.choose (p - r - x) : ℝ) *
              (k₂ : ℝ) ^ x * μ ^ (p - r - x)) := hn
      _ = ∑ x ∈ Finset.range (p - r + 1),
            (r : ℝ) / p * ((p.choose x : ℝ) * (p.choose (p - r - x) : ℝ) * μ ^ (p - r - x) *
              (k₂ : ℝ) ^ x) := Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa [P₂, Q₂, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, narayanaWalkWeight_of_le hr hrp, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm] using congrArg (Polynomial.eval ν) hpq₂

private lemma cast_descFactorial_eq_prod (m k : ℕ) :
    (m.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((m : ℝ) - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih, mul_comm]
    by_cases hkm : k ≤ m
    · rw [Nat.cast_sub hkm]
    · have hm0 : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have hih0 : ∏ i ∈ Finset.range k, ((m : ℝ) - i) = 0 := by
        rw [← ih, hm0, Nat.cast_zero]
      simp [hih0]

lemma tendsto_descFactorial_div_pow (a : ℕ → ℕ) (k : ℕ) {μ : ℝ}
    (ha : Tendsto (fun L : ℕ ↦ (a L : ℝ) / L) atTop (𝓝 μ)) :
    Tendsto (fun L : ℕ ↦ ((a L).descFactorial k : ℝ) / (L : ℝ) ^ k) atTop (𝓝 (μ ^ k)) := by
  have heq : ∀ᶠ L : ℕ in atTop,
      ((a L).descFactorial k : ℝ) / (L : ℝ) ^ k =
        ∏ i ∈ Finset.range k, ((a L : ℝ) / L - (i : ℝ) / L) :=
    eventually_atTop.mpr ⟨1, fun L hL ↦ by
      rw [cast_descFactorial_eq_prod]
      calc (∏ i ∈ Finset.range k, ((a L : ℝ) - i)) / (L : ℝ) ^ k
          = (∏ i ∈ Finset.range k, ((a L : ℝ) - i)) /
              (∏ _i ∈ Finset.range k, (L : ℝ)) := by rw [Finset.prod_const, Finset.card_range]
        _ = ∏ i ∈ Finset.range k, (((a L : ℝ) - i) / L) := by rw [← Finset.prod_div_distrib]
        _ = ∏ i ∈ Finset.range k, ((a L : ℝ) / L - (i : ℝ) / L) :=
            Finset.prod_congr rfl fun i _ ↦ sub_div _ _ _⟩
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hpow : μ ^ k = ∏ _i ∈ Finset.range k, μ := by simp
  rw [hpow]; refine tendsto_finsetProd (Finset.range k) fun i _ ↦ ?_
  simpa using ha.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

lemma tendsto_sum_descFactorial_div_pow {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (a b : ℕ → ℕ) {μ ν : ℝ}
    (ha : Tendsto (fun L : ℕ ↦ (a L : ℝ) / L) atTop (𝓝 μ))
    (hb : Tendsto (fun L : ℕ ↦ (b L : ℝ) / L) atTop (𝓝 ν)) :
    Tendsto (fun L : ℕ ↦
      ((∑ S : CycleTreeForest Unit Unit r (p - r),
        (a L).descFactorial S.newRows.length * (b L).descFactorial S.newCols.length : ℕ) : ℝ) /
        (L : ℝ) ^ (p - r))
      atTop (𝓝 (narayanaWalkWeight p r μ ν)) := by
  have heq : ∀ᶠ L : ℕ in atTop,
      ((∑ S : CycleTreeForest Unit Unit r (p - r),
        (a L).descFactorial S.newRows.length * (b L).descFactorial S.newCols.length : ℕ) : ℝ) /
        (L : ℝ) ^ (p - r) =
        ∑ S : CycleTreeForest Unit Unit r (p - r),
          (((a L).descFactorial S.newRows.length : ℝ) / (L : ℝ) ^ S.newRows.length) *
          (((b L).descFactorial S.newCols.length : ℝ) / (L : ℝ) ^ S.newCols.length) :=
    eventually_atTop.mpr ⟨1, fun L _ ↦ by
      push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hexp : p - r = S.newRows.length + S.newCols.length :=
        S.length_newRows_add_length_newCols.symm
      have hpow : (L : ℝ) ^ (p - r) =
          (L : ℝ) ^ S.newRows.length * (L : ℝ) ^ S.newCols.length :=
        (congrArg (fun n ↦ (L : ℝ) ^ n) hexp).trans (pow_add _ _ _)
      rw [hpow, div_mul_div_comm]⟩
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  rw [← sum_pow_length_cycleTreeForest hr hrp μ ν]
  exact tendsto_finsetSum Finset.univ fun S _ ↦
    (tendsto_descFactorial_div_pow a S.newRows.length ha).mul
      (tendsto_descFactorial_div_pow b S.newCols.length hb)

lemma tendsto_nat_sub_div {a : ℕ → ℕ} {μ : ℝ} (c : ℕ)
    (ha : Tendsto (fun L : ℕ ↦ (a L : ℝ) / L) atTop (𝓝 μ)) :
    Tendsto (fun L : ℕ ↦ ((a L - c : ℕ) : ℝ) / L) atTop (𝓝 μ) := by
  have hle : ∀ L, (a L - c : ℕ) ≤ a L := fun L ↦ Nat.sub_le _ _
  have hge : ∀ᶠ L : ℕ in atTop, (a L : ℝ) / L - (c : ℝ) / L ≤ ((a L - c : ℕ) : ℝ) / L :=
    eventually_atTop.mpr ⟨1, fun L hL ↦ by
      have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
      rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ hLpos.le
      by_cases h : c ≤ a L
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
        have hle' : (a L : ℝ) ≤ c := by exact_mod_cast (le_of_not_ge h)
        linarith⟩
  have hle' : ∀ᶠ L : ℕ in atTop, ((a L - c : ℕ) : ℝ) / L ≤ (a L : ℝ) / L :=
    eventually_atTop.mpr ⟨1, fun L hL ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle L)) (Nat.cast_nonneg _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using ha.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
    ha hge hle'

/-- Asymptotic count of leading cycle walks of length `2 * p` on a growing sequence of fixed
cycles `c L` (`1 ≤ r ≤ p`). -/
theorem tendsto_card_leadingCycleWalk_div_pow
    {R C : ℕ → Type*} [∀ L, DecidableEq (R L)] [∀ L, DecidableEq (C L)]
    {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (R_pool : ∀ L, Finset (R L)) (C_pool : ∀ L, Finset (C L))
    (c : ∀ L, BipartiteClosedWalk (R L) (C L) r)
    [∀ L, DecidablePred (IsLeadingCycleWalk (c L) : BipartiteClosedWalk (R L) (C L) p → Prop)]
    (hrow : ∀ L, Function.Injective (c L).row) (hcol : ∀ L, Function.Injective (c L).col)
    (hcR : ∀ L, (c L).rowFinset ⊆ R_pool L) (hcC : ∀ L, (c L).colFinset ⊆ C_pool L)
    {μ₁ ν₁ : ℝ}
    (hR : Tendsto (fun L : ℕ ↦ ((R_pool L).card : ℝ) / L) atTop (𝓝 μ₁))
    (hC : Tendsto (fun L : ℕ ↦ ((C_pool L).card : ℝ) / L) atTop (𝓝 ν₁)) :
    Tendsto (fun L : ℕ ↦
      (((walksOn (R_pool L) (C_pool L) p).filter fun w ↦ IsLeadingCycleWalk (c L) w).card : ℝ) /
        (L : ℝ) ^ (p - r))
      atTop (𝓝 ((p : ℝ) * narayanaWalkWeight p r μ₁ ν₁)) := by
  have heq : ∀ L : ℕ,
      (((walksOn (R_pool L) (C_pool L) p).filter fun w ↦ IsLeadingCycleWalk (c L) w).card : ℝ) /
        (L : ℝ) ^ (p - r) =
      (p : ℝ) *
        (((∑ S : CycleTreeForest Unit Unit r (p - r),
          ((R_pool L).card - r).descFactorial S.newRows.length *
            ((C_pool L).card - r).descFactorial S.newCols.length : ℕ) : ℝ) /
          (L : ℝ) ^ (p - r)) := fun L ↦ by
    rw [card_leadingCycleWalk_eq hr hrp (R_pool L) (C_pool L) (c L) (hrow L) (hcol L)
      (hcR L) (hcC L), Nat.cast_mul, mul_div_assoc]
  simp_rw [heq]
  exact tendsto_const_nhds.mul (tendsto_sum_descFactorial_div_pow hr hrp
    (fun L ↦ (R_pool L).card - r) (fun L ↦ (C_pool L).card - r)
    (tendsto_nat_sub_div r hR) (tendsto_nat_sub_div r hC))

/-- Single-edge bipartite closed walk of length `2 * 1 = 2` oscillating between `r₀` and `c₀`. -/
def singleEdgeWalk (r₀ : R) (c₀ : C) : BipartiteClosedWalk R C 1 where
  row _ := r₀
  col _ := c₀

@[simp] lemma singleEdgeWalk_row (r₀ : R) (c₀ : C) (t : Fin 1) :
    (singleEdgeWalk r₀ c₀).row t = r₀ := rfl

@[simp] lemma singleEdgeWalk_col (r₀ : R) (c₀ : C) (t : Fin 1) :
    (singleEdgeWalk r₀ c₀).col t = c₀ := rfl

@[simp] lemma singleEdgeWalk_evenEdge (r₀ : R) (c₀ : C) (t : Fin 1) :
    (singleEdgeWalk r₀ c₀).evenEdge t = (r₀, c₀) := rfl

@[simp] lemma singleEdgeWalk_oddEdge (r₀ : R) (c₀ : C) (t : Fin 1) :
    (singleEdgeWalk r₀ c₀).oddEdge t = (r₀, c₀) := rfl

@[simp] lemma singleEdgeWalk_rowFinset [DecidableEq R] (r₀ : R) (c₀ : C) :
    (singleEdgeWalk r₀ c₀).rowFinset = {r₀} := by
  ext x; simp [BipartiteClosedWalk.mem_rowFinset, eq_comm]

@[simp] lemma singleEdgeWalk_colFinset [DecidableEq C] (r₀ : R) (c₀ : C) :
    (singleEdgeWalk r₀ c₀).colFinset = {c₀} := by
  ext y; simp [BipartiteClosedWalk.mem_colFinset, eq_comm]

@[simp] lemma singleEdgeWalk_vertexFinset [DecidableEq R] [DecidableEq C] (r₀ : R) (c₀ : C) :
    (singleEdgeWalk r₀ c₀).vertexFinset = {Sum.inl r₀, Sum.inr c₀} := by
  ext v; simp [BipartiteClosedWalk.mem_vertexFinset]

@[simp] lemma singleEdgeWalk_edgeFinset [DecidableEq R] [DecidableEq C] (r₀ : R) (c₀ : C) :
    (singleEdgeWalk r₀ c₀).edgeFinset = {(r₀, c₀)} := by
  ext e; simp [BipartiteClosedWalk.edgeFinset_def]

/-- The finite set of injective oriented `2 * r`-cycles in `R_pool × C_pool`. -/
def injCyclesOn [DecidableEq R] [DecidableEq C] (R_pool : Finset R) (C_pool : Finset C)
    (r : ℕ) : Finset (BipartiteClosedWalk R C r) :=
  (walksOn R_pool C_pool r).filter fun c ↦
    Function.Injective c.row ∧ Function.Injective c.col

lemma injCyclesOn_def [DecidableEq R] [DecidableEq C] (R_pool : Finset R) (C_pool : Finset C)
    (r : ℕ) :
    injCyclesOn R_pool C_pool r =
      (walksOn R_pool C_pool r).filter fun c ↦
        Function.Injective c.row ∧ Function.Injective c.col := rfl

@[simp, grind =]
lemma mem_injCyclesOn [DecidableEq R] [DecidableEq C] {R_pool : Finset R} {C_pool : Finset C}
    {r : ℕ} {c : BipartiteClosedWalk R C r} :
    c ∈ injCyclesOn R_pool C_pool r ↔
      c.rowFinset ⊆ R_pool ∧ c.colFinset ⊆ C_pool ∧
        Function.Injective c.row ∧ Function.Injective c.col := by
  simp [injCyclesOn, and_assoc]

@[simp]
lemma card_injCyclesOn [DecidableEq R] [DecidableEq C] (R_pool : Finset R) (C_pool : Finset C)
    (r : ℕ) :
    (injCyclesOn R_pool C_pool r).card =
      R_pool.card.descFactorial r * C_pool.card.descFactorial r := by
  have heq : { c : BipartiteClosedWalk R C r // c ∈ injCyclesOn R_pool C_pool r } ≃
      (Fin r ↪ ↥R_pool) × (Fin r ↪ ↥C_pool) :=
    { toFun := fun c ↦
        have hc := mem_injCyclesOn.mp c.property
        (⟨fun i ↦ ⟨c.val.row i, hc.1 (by simp [BipartiteClosedWalk.mem_rowFinset])⟩,
          fun _ _ h ↦ hc.2.2.1 (congrArg Subtype.val h)⟩,
         ⟨fun i ↦ ⟨c.val.col i, hc.2.1 (by simp [BipartiteClosedWalk.mem_colFinset])⟩,
          fun _ _ h ↦ hc.2.2.2 (congrArg Subtype.val h)⟩)
      invFun := fun fg ↦
        ⟨{ row := fun i ↦ (fg.1 i).val, col := fun i ↦ (fg.2 i).val }, mem_injCyclesOn.mpr
          ⟨fun x hx ↦ by
             rcases (BipartiteClosedWalk.mem_rowFinset _ _).mp hx with ⟨i, rfl⟩
             exact (fg.1 i).property,
           fun y hy ↦ by
             rcases (BipartiteClosedWalk.mem_colFinset _ _).mp hy with ⟨i, rfl⟩
             exact (fg.2 i).property,
           fun _ _ h ↦ fg.1.injective (Subtype.ext h),
           fun _ _ h ↦ fg.2.injective (Subtype.ext h)⟩⟩
      left_inv := fun c ↦ Subtype.ext (by ext i <;> rfl)
      right_inv := fun fg ↦ Prod.ext (by ext i; rfl) (by ext i; rfl) }
  rw [← Fintype.card_coe (injCyclesOn R_pool C_pool r), Fintype.card_congr heq,
    Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_fin]

end SingleWalkCounting

end ProbabilityTheory
