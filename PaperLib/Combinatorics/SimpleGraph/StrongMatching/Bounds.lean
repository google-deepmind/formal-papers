module

public import PaperLib.Combinatorics.SimpleGraph.StrongMatching.Defs
public import PaperLib.Combinatorics.SimpleGraph.StrongMatching.Walks

import PaperLib.Probability.Combinatorics.ExtremalGraph.Independence
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Extremal Bounds and Sharpness Witnesses for `k`-Strong Matchings

Turán average-degree independence bounds, local-degree, simple-path, degree-moment, and metric
ball-packing extremal bounds for the `k`-strong matching number `SimpleGraph.strongMatchingNum`,
together with exact evaluations on `P₅` and `K₄` and the `K₂₀` sharpness witness.

## Main declarations

- **Turán average-degree independence bounds (`lem:sm_bounds_caro_wei_turan` item 2)**:
  `SimpleGraph.sq_card_div_sum_degree_add_card_le_indepNum`,
  `SimpleGraph.sum_degree_pos_of_card_le`,
  `SimpleGraph.sq_card_div_two_mul_sum_degree_le_indepNum`,
  `SimpleGraph.sq_card_div_two_mul_sum_degree_le_indepNum_of_one_le_degree`.
- **Maximum-degree lower bound (`thm:sm_bounds_extremal` item 1)**:
  `SimpleGraph.one_le_maxDegree_of_edgeSet_nonempty`,
  `SimpleGraph.degree_lineGraph_graphPower_add_one_le`,
  `SimpleGraph.ncard_edgeSet_div_eight_mul_maxDegree_pow_le_strongMatchingNum`,
  `SimpleGraph.card_edgeFinset_div_eight_mul_maxDegree_pow_le_strongMatchingNum`.
- **Simple-path average-degree and degree-moment lower bounds (`thm:sm_bounds_extremal` item 2,
  `rem:sm_bounds_corollaries` item 1)**:
  `SimpleGraph.one_le_degree_lineGraph_graphPower_of_noIsolatedEdges`,
  `SimpleGraph.degree_lineGraph_graphPower_le_simplePathCount`,
  `SimpleGraph.sum_degree_lineGraph_graphPower_le_sum_degree_mul_simplePathCount_sub_one`,
  `SimpleGraph.sum_degree_mul_simplePathCount_sub_one_pos`,
  `SimpleGraph.sq_ncard_edgeSet_div_four_mul_sum_simplePathCount_le_strongMatchingNum`,
  `SimpleGraph.sq_card_edgeFinset_div_four_mul_sum_simplePathCount_le_strongMatchingNum`,
  `SimpleGraph.sum_degree_mul_degree_sub_one_pos`,
  `SimpleGraph.sq_ncard_edgeSet_div_four_mul_sum_degree_mul_sub_one_le_strongMatchingNum_zero`,
  `SimpleGraph.two_mul_ncard_edgeSet_lt_sum_degree_pow`,
  `SimpleGraph.sum_degree_pow_sub_twice_ncard_edgeSet_pos`,
  `SimpleGraph.sq_ncard_edgeSet_div_four_mul_sum_degree_pow_sub_twice_le_strongMatchingNum`,
  `SimpleGraph.sq_ncard_edgeSet_div_four_mul_sum_degree_pow_le_strongMatchingNum`.
- **Ball-packing upper bounds (`thm:sm_bounds_extremal` item 3, `rem:sm_bounds_corollaries`
  item 2)**:
  `SimpleGraph.pairwiseDisjoint_closedBallFinset_of_isStrongMatching`,
  `SimpleGraph.strongMatchingNum_mul_min_card_closedBallFinset_le`,
  `SimpleGraph.min_card_closedBallFinset_pos`,
  `SimpleGraph.strongMatchingNum_le_card_div_min_card_closedBallFinset`,
  `SimpleGraph.strongMatchingNum_le_card_div_min_card_puncturedBallFinset`,
  `SimpleGraph.strongMatchingNum_le_card_div_min_card_puncturedBallFinset_of_one_le_degree`,
  `SimpleGraph.strongMatchingNum_le_card_div_min_card_closedBallFinset_half`,
  `SimpleGraph.strongMatchingNum_le_card_div_min_card_puncturedBallFinset_half`.
- **Concrete evaluations and `K₂₀` sharpness witness (`prop:sm_bounds_witnesses`)**:
  `SimpleGraph.two_mul_strongMatchingNum_zero_le_card`,
  `SimpleGraph.strongMatchingNum_pathGraph_five_one`,
  `SimpleGraph.strongMatchingNum_pathGraph_five_two`,
  `SimpleGraph.strongMatchingNum_top_fin_four_zero`,
  `SimpleGraph.strongMatchingNum_top_of_pos`,
  `SimpleGraph.strongMatchingNum_top_fin_four_one`,
  `SimpleGraph.strongMatchingNum_top_fin_twenty_one`,
  `SimpleGraph.k20_sharpness_witness`.

## References

* Ghurumuruhan Ganesan, *Strong and Weighted Matchings in Inhomogenous Random Graphs*,
  arXiv:2108.07650 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Turán Average-Degree Independence Bounds -/

section TuranBounds

/-- **Turán average-degree independence bound** (degree-sum form): on any nonempty finite
vertex type `W`, `|W| ^ 2 / (∑ x, d_H(x) + |W|) ≤ α(H)`. -/
theorem sq_card_div_sum_degree_add_card_le_indepNum {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (Fintype.card W : ℝ) ^ 2 / (∑ x : W, (H.degree x : ℝ) + (Fintype.card W : ℝ)) ≤
      (H.indepNum : ℝ) := by
  have hsum : ∑ x : W, (H.degree x : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by
    rw [← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  rw [hsum]
  exact H.sq_card_div_two_mul_card_edgeFinset_add_card_le_indepNum

/-- When `|W| ≤ ∑ x, d_H(x)` on a nonempty finite vertex type `W`, the degree sum is positive. -/
theorem sum_degree_pos_of_card_le {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W ≤ ∑ x : W, H.degree x) :
    (0 : ℝ) < ∑ x : W, (H.degree x : ℝ) := by
  have hW : 0 < Fintype.card W := Fintype.card_pos
  have hnat : 0 < ∑ x : W, H.degree x := lt_of_lt_of_le hW hcard
  rw [← Nat.cast_sum]
  exact Nat.cast_pos.mpr hnat

/-- **Turán average-degree independence bound** (halved-degree-sum form): when `W` is nonempty and
`|W| ≤ ∑ x, d_H(x)`, `|W| ^ 2 / (2 * ∑ x, d_H(x)) ≤ α(H)`. -/
theorem sq_card_div_two_mul_sum_degree_le_indepNum {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W ≤ ∑ x : W, H.degree x) :
    (Fintype.card W : ℝ) ^ 2 / (2 * ∑ x : W, (H.degree x : ℝ)) ≤ (H.indepNum : ℝ) := by
  have hsum_pos : (0 : ℝ) < ∑ x : W, (H.degree x : ℝ) := H.sum_degree_pos_of_card_le hcard
  have hden_pos : (0 : ℝ) < ∑ x : W, (H.degree x : ℝ) + (Fintype.card W : ℝ) := by positivity
  have hle_real : (Fintype.card W : ℝ) ≤ ∑ x : W, (H.degree x : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hcard
  have hden_le : ∑ x : W, (H.degree x : ℝ) + (Fintype.card W : ℝ) ≤
      2 * ∑ x : W, (H.degree x : ℝ) := by linarith
  refine le_trans ?_ H.sq_card_div_sum_degree_add_card_le_indepNum
  exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le

/-- Corollary of `SimpleGraph.sq_card_div_two_mul_sum_degree_le_indepNum` when every vertex of a
nonempty finite graph `H` has degree at least `1`. -/
theorem sq_card_div_two_mul_sum_degree_le_indepNum_of_one_le_degree {W : Type*} [Fintype W]
    [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ x : W, 1 ≤ H.degree x) :
    (Fintype.card W : ℝ) ^ 2 / (2 * ∑ x : W, (H.degree x : ℝ)) ≤ (H.indepNum : ℝ) :=
  H.sq_card_div_two_mul_sum_degree_le_indepNum <| by
    calc Fintype.card W = ∑ _x : W, 1 := by simp
      _ ≤ ∑ x : W, H.degree x := Finset.sum_le_sum fun x _ ↦ hdeg x

end TuranBounds

/-! ### 2. Line-Graph Local Finiteness and Maximum-Degree Lower Bound -/

/-- The line graph of a locally finite simple graph is locally finite. -/
noncomputable local instance instLocallyFiniteLineGraph {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] :
    G.lineGraph.LocallyFinite := fun e ↦ by
  classical
  have hfin : (G.lineGraph.neighborSet e).Finite := by
    induction h : e.val using Sym2.ind with
    | _ a b =>
      have hinc : (G.incidenceSet a ∪ G.incidenceSet b).Finite :=
        (G.incidenceSet a).toFinite.union (G.incidenceSet b).toFinite
      refine (hinc.preimage Subtype.val_injective.injOn).subset fun e' he' ↦ ?_
      obtain ⟨_, w, hw, hw'⟩ := lineGraph_adj_iff_exists.mp ((mem_neighborSet _ _ _).mp he')
      rw [h, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact Set.mem_union_left _ ⟨e'.property, hw'⟩
      · exact Set.mem_union_right _ ⟨e'.property, hw'⟩
  exact hfin.fintype

section MaxDegreeBound

variable {V : Type*}

/-- A finite simple graph with at least one edge has maximum degree at least `1`. -/
theorem one_le_maxDegree_of_edgeSet_nonempty [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : G.edgeSet.Nonempty) : 1 ≤ G.maxDegree := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    exact huv.degree_pos_left.trans_le (G.degree_le_maxDegree u)

private lemma sym2_eq_mk_of_mem_of_ne {a b : V} {s : Sym2 V} (ha : a ∈ s) (hb : b ∈ s)
    (hne : a ≠ b) : s = s(a, b) := by
  induction s using Sym2.ind with
  | _ x y =>
    rw [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne

private noncomputable def nbWalkFinset (G : SimpleGraph V) [Fintype V] (e : Sym2 V) (t : ℕ) :
    Finset (Fin (t + 2) → V) := by
  classical
  exact Finset.univ.filter fun w : Fin (t + 2) → V ↦
    s(w 0, w 1) = e ∧
      (∀ i : Fin (t + 1), G.Adj (w i.castSucc) (w i.succ)) ∧
      (∀ i : Fin t, w ⟨i.val + 2, by omega⟩ ≠ w ⟨i.val, by omega⟩)

private lemma mem_nbWalkFinset [Fintype V] {G : SimpleGraph V} {e : Sym2 V} {t : ℕ}
    {w : Fin (t + 2) → V} :
    w ∈ nbWalkFinset G e t ↔
      s(w 0, w 1) = e ∧
        (∀ i : Fin (t + 1), G.Adj (w i.castSucc) (w i.succ)) ∧
        (∀ i : Fin t, w ⟨i.val + 2, by omega⟩ ≠ w ⟨i.val, by omega⟩) := by
  classical simp [nbWalkFinset]

private lemma card_nbWalkFinset_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : Sym2 V) :
    ∀ t : ℕ, (nbWalkFinset G e t).card ≤ 2 * (G.maxDegree - 1) ^ t
  | 0 => by
    induction e using Sym2.ind with
    | _ a b =>
      classical
      let p₁ : Fin 2 → V := ![a, b]
      let p₂ : Fin 2 → V := ![b, a]
      have hsub : nbWalkFinset G s(a, b) 0 ⊆ {p₁, p₂} := fun w hw ↦ by
        rw [mem_nbWalkFinset] at hw
        rcases Sym2.eq_iff.mp hw.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [Finset.mem_insert]
          refine Or.inl ?_
          ext i
          fin_cases i <;> simp [p₁, h0, h1]
        · refine Finset.mem_insert_of_mem ?_
          rw [Finset.mem_singleton]
          ext i
          fin_cases i <;> simp [p₂, h0, h1]
      calc (nbWalkFinset G s(a, b) 0).card ≤ ({p₁, p₂} : Finset (Fin 2 → V)).card :=
            Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
        _ = 2 * (G.maxDegree - 1) ^ 0 := by simp
  | t + 1 => by
    classical
    have ih := card_nbWalkFinset_le (G := G) e t
    let target : Finset (Σ _ : Fin (t + 2) → V, V) :=
      (nbWalkFinset G e t).sigma fun w₀ ↦
        (G.neighborFinset (w₀ (Fin.last (t + 1)))).erase (w₀ ⟨t, by omega⟩)
    let f : (Fin (t + 3) → V) → (Fin (t + 2) → V) × V :=
      fun w ↦ (Fin.init w, w (Fin.last (t + 2)))
    let targetProd : Finset ((Fin (t + 2) → V) × V) :=
      target.image fun p ↦ (p.1, p.2)
    have hmaps : Set.MapsTo f (nbWalkFinset G e (t + 1) : Set (Fin (t + 3) → V))
        (targetProd : Set ((Fin (t + 2) → V) × V)) := by
      intro w hw
      rw [Finset.mem_coe, mem_nbWalkFinset] at hw
      rcases hw with ⟨he, hadj, hnb⟩
      have hw0 : Fin.init w ∈ nbWalkFinset G e t := by
        rw [mem_nbWalkFinset]
        refine ⟨?_, ?_, ?_⟩
        · simpa [Fin.init] using he
        · intro i
          simpa [Fin.init] using hadj i.castSucc
        · intro i
          simpa [Fin.init] using hnb i.castSucc
      have hx : w (Fin.last (t + 2)) ∈
          (G.neighborFinset ((Fin.init w) (Fin.last (t + 1)))).erase
            ((Fin.init w) ⟨t, by omega⟩) := by
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · simpa [Fin.init, Fin.last] using hnb (Fin.last t)
        · rw [mem_neighborFinset]
          simpa [Fin.init] using hadj (Fin.last (t + 1))
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨Fin.init w, w (Fin.last (t + 2))⟩, Finset.mem_sigma.mpr ⟨hw0, hx⟩, rfl⟩)
    have hinj : Set.InjOn f (nbWalkFinset G e (t + 1) : Set (Fin (t + 3) → V)) := by
      intro w₁ _ w₂ _ h
      have hi : Fin.init w₁ = Fin.init w₂ := congrArg Prod.fst h
      have hl : w₁ (Fin.last (t + 2)) = w₂ (Fin.last (t + 2)) := congrArg Prod.snd h
      rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, hi, hl]
    have hcard_le : (nbWalkFinset G e (t + 1)).card ≤ target.card :=
      (Finset.card_le_card_of_injOn f hmaps hinj).trans Finset.card_image_le
    have htarget_le : target.card ≤ (nbWalkFinset G e t).card * (G.maxDegree - 1) := by
      dsimp only [target]
      rw [Finset.card_sigma]
      calc ∑ w₀ ∈ nbWalkFinset G e t,
              ((G.neighborFinset (w₀ (Fin.last (t + 1)))).erase (w₀ ⟨t, by omega⟩)).card
          ≤ ∑ w₀ ∈ nbWalkFinset G e t, (G.maxDegree - 1) := by
            refine Finset.sum_le_sum fun w₀ hw₀ ↦ ?_
            rw [mem_nbWalkFinset] at hw₀
            have hadj_last : G.Adj (w₀ ⟨t, by omega⟩) (w₀ (Fin.last (t + 1))) := by
              simpa [Fin.last] using hw₀.2.1 (Fin.last t)
            have hmem : w₀ ⟨t, by omega⟩ ∈ G.neighborFinset (w₀ (Fin.last (t + 1))) :=
              (mem_neighborFinset _ _ _).mpr hadj_last.symm
            rw [Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
            exact Nat.sub_le_sub_right (G.degree_le_maxDegree _) 1
        _ = (nbWalkFinset G e t).card * (G.maxDegree - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
    calc (nbWalkFinset G e (t + 1)).card ≤ target.card := hcard_le
      _ ≤ (nbWalkFinset G e t).card * (G.maxDegree - 1) := htarget_le
      _ ≤ 2 * (G.maxDegree - 1) ^ t * (G.maxDegree - 1) := Nat.mul_le_mul_right _ ih
      _ = 2 * (G.maxDegree - 1) ^ (t + 1) := by rw [pow_succ, mul_assoc]

private lemma exists_nbWalkFinset_of_lineGraph_edist_eq [Fintype V]
    {G : SimpleGraph V} {e e' : G.edgeSet} {t : ℕ} (ht : 1 ≤ t)
    (hed : G.lineGraph.edist e e' = t) :
    ∃ w ∈ nbWalkFinset G e.val t, s(w ⟨t, by omega⟩, w (Fin.last (t + 1))) = e'.val := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hed
  let f : Fin (t + 1) → G.edgeSet := fun i ↦ p.getVert i.val
  have hf_walk : G.lineGraph.IsWalkTuple f := fun i ↦ by
    have hi : i.val < p.length := by omega
    simpa [f] using p.adj_getVert_succ hi
  have hf0 : f 0 = e := by simp [f]
  have hflast : f (Fin.last t) = e' := by
    dsimp only [f]
    rw [Fin.val_last, ← hp, p.getVert_length]
  have hmid : ∀ i : Fin t, ∃ u : V, u ∈ (f i.castSucc).val ∧ u ∈ (f i.succ).val := fun i ↦ by
    obtain ⟨_, u, hu1, hu2⟩ := lineGraph_adj_iff_exists.mp (hf_walk i)
    exact ⟨u, hu1, hu2⟩
  let mid : Fin t → V := fun i ↦ Classical.choose (hmid i)
  have hmid1 : ∀ i : Fin t, mid i ∈ (f i.castSucc).val := fun i ↦
    (Classical.choose_spec (hmid i)).1
  have hmid2 : ∀ i : Fin t, mid i ∈ (f i.succ).val := fun i ↦ (Classical.choose_spec (hmid i)).2
  have hm0 : mid ⟨0, ht⟩ ∈ e.val := hf0 ▸ hmid1 ⟨0, ht⟩
  obtain ⟨w0, hw0⟩ := Sym2.mem_iff_exists.mp hm0
  have hmt : mid ⟨t - 1, by omega⟩ ∈ e'.val := by
    have hlast_eq : (⟨t - 1, by omega⟩ : Fin t).succ = Fin.last t := by
      ext; dsimp; omega
    simpa [hflast, hlast_eq] using hmid2 ⟨t - 1, by omega⟩
  obtain ⟨wt1, hwt1⟩ := Sym2.mem_iff_exists.mp hmt
  let w : Fin (t + 2) → V := fun i ↦
    if hi0 : i.val = 0 then w0
    else if hit : i.val = t + 1 then wt1
    else mid ⟨i.val - 1, by omega⟩
  have hw_zero : w 0 = w0 := by simp [w]
  have hw_last : w (Fin.last (t + 1)) = wt1 := by simp [w]
  have hw_mid : ∀ i : Fin t, w ⟨i.val + 1, by omega⟩ = mid i := fun i ↦ by
    dsimp only [w]
    have hi : i.val < t := i.isLt
    rw [dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega))]
  have hw_mid_ne : ∀ i : Fin t, w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 1, by omega⟩ := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi0' : i = ⟨0, ht⟩ := Fin.ext hi0
      subst hi0'
      rw [show (⟨0, by omega⟩ : Fin (t + 2)) = 0 from rfl, hw_zero, hw_mid ⟨0, ht⟩]
      intro heq
      have hdiag : e.val.IsDiag := by
        rw [hw0, Sym2.mk_isDiag_iff]
        exact heq.symm
      exact G.not_isDiag_of_mem_edgeSet e.property hdiag
    · have hprev : i.val - 1 < t := by omega
      have h1 : w ⟨i.val, by omega⟩ = mid ⟨i.val - 1, hprev⟩ := by
        have hidx : (⟨i.val, by omega⟩ : Fin (t + 2)) = ⟨(i.val - 1) + 1, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx, hw_mid ⟨i.val - 1, hprev⟩]
      have h2 : w ⟨i.val + 1, by omega⟩ = mid i := hw_mid i
      rw [h1, h2]
      intro heq
      have hmem1 : mid ⟨i.val - 1, hprev⟩ ∈ (f ⟨i.val - 1, by omega⟩).val :=
        hmid1 ⟨i.val - 1, hprev⟩
      have hmem2 : mid ⟨i.val - 1, hprev⟩ ∈ (f i.succ).val := by
        rw [heq]
        exact hmid2 i
      have hed1 : G.lineGraph.edist (f ⟨i.val - 1, by omega⟩) (f i.succ) ≤ 1 :=
        lineGraph_edist_le_one_iff.mpr ⟨mid ⟨i.val - 1, hprev⟩, hmem1, hmem2⟩
      have hed0 : G.lineGraph.edist (f 0) (f ⟨i.val - 1, by omega⟩) ≤ (i.val - 1 : ℕ) :=
        hf_walk.edist_le_sub (a := 0) (b := ⟨i.val - 1, by omega⟩) (Nat.zero_le _)
      have hed2 : G.lineGraph.edist (f i.succ) (f (Fin.last t)) ≤ (t - (i.val + 1) : ℕ) :=
        hf_walk.edist_le_sub (a := i.succ) (b := Fin.last t)
          (by simp only [Fin.le_def, Fin.val_succ, Fin.val_last]; omega)
      have hsum_le : G.lineGraph.edist e e' ≤ ((t - 1 : ℕ) : ℕ∞) := by
        rw [← hf0, ← hflast]
        calc G.lineGraph.edist (f 0) (f (Fin.last t))
            ≤ G.lineGraph.edist (f 0) (f ⟨i.val - 1, by omega⟩) +
                G.lineGraph.edist (f ⟨i.val - 1, by omega⟩) (f (Fin.last t)) :=
              G.lineGraph.edist_triangle
          _ ≤ G.lineGraph.edist (f 0) (f ⟨i.val - 1, by omega⟩) +
                (G.lineGraph.edist (f ⟨i.val - 1, by omega⟩) (f i.succ) +
                  G.lineGraph.edist (f i.succ) (f (Fin.last t))) :=
              add_le_add le_rfl G.lineGraph.edist_triangle
          _ ≤ ((i.val - 1 : ℕ) : ℕ∞) + ((1 : ℕ) + ((t - (i.val + 1) : ℕ) : ℕ∞)) :=
              add_le_add hed0 (add_le_add hed1 hed2)
          _ = ((t - 1 : ℕ) : ℕ∞) := by
              norm_cast
              omega
      rw [hed] at hsum_le
      have hnat : t ≤ t - 1 := Nat.cast_le.mp hsum_le
      omega
  have hlast_ne : w ⟨t, by omega⟩ ≠ w (Fin.last (t + 1)) := by
    have hidx : (⟨t, by omega⟩ : Fin (t + 2)) = ⟨(t - 1) + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx, hw_mid ⟨t - 1, by omega⟩, hw_last]
    intro heq
    have hdiag : e'.val.IsDiag := by
      rw [hwt1, Sym2.mk_isDiag_iff]
      exact heq
    exact G.not_isDiag_of_mem_edgeSet e'.property hdiag
  have hf_eq : ∀ m : Fin (t + 1), (f m).val = s(w m.castSucc, w m.succ) := by
    intro m
    by_cases hm_last : m.val = t
    · have hm' : m = Fin.last t := Fin.ext hm_last
      subst hm'
      refine sym2_eq_mk_of_mem_of_ne ?_ ?_ (by simpa [Fin.last] using hlast_ne)
      · rw [hflast, hwt1]
        have hidx : (Fin.last t : Fin (t + 1)).castSucc = ⟨(t - 1) + 1, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx, hw_mid ⟨t - 1, by omega⟩]
        exact Sym2.mem_mk_left _ _
      · rw [hflast, hwt1, Fin.succ_last, hw_last]
        exact Sym2.mem_mk_right _ _
    · have hm_lt : m.val < t := by omega
      let m' : Fin t := ⟨m.val, hm_lt⟩
      have hm1 : (m.castSucc : Fin (t + 2)) = ⟨m'.val, by omega⟩ := rfl
      have hm2 : (m.succ : Fin (t + 2)) = ⟨m'.val + 1, by omega⟩ := rfl
      refine sym2_eq_mk_of_mem_of_ne ?_ ?_ (by rw [hm1, hm2]; exact hw_mid_ne m')
      · by_cases hm0 : m.val = 0
        · rw [show (m.castSucc : Fin (t + 2)) = 0 from Fin.ext (by dsimp; omega), hw_zero,
            show m = 0 from Fin.ext hm0, hf0, hw0]
          exact Sym2.mem_mk_right _ _
        · have hm_prev : m.val - 1 < t := by omega
          have hmem : mid ⟨m.val - 1, hm_prev⟩ ∈ (f m).val := by
            have hsuc : (⟨m.val - 1, hm_prev⟩ : Fin t).succ = m := by ext; dsimp; omega
            simpa [hsuc] using hmid2 ⟨m.val - 1, hm_prev⟩
          have hidx : (m.castSucc : Fin (t + 2)) = ⟨(m.val - 1) + 1, by omega⟩ := by
            ext; dsimp; omega
          rwa [hidx, hw_mid ⟨m.val - 1, hm_prev⟩]
      · have hmem : mid m' ∈ (f m).val := hmid1 m'
        have hidx : (m.succ : Fin (t + 2)) = ⟨m'.val + 1, by omega⟩ := rfl
        rwa [hidx, hw_mid m']
  refine ⟨w, mem_nbWalkFinset.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [hf0] using (hf_eq 0).symm
  · intro m
    have hmem_e : s(w m.castSucc, w m.succ) ∈ G.edgeSet := by
      rw [← hf_eq m]
      exact (f m).property
    exact hmem_e
  · intro i heq
    have h1 : (f i.castSucc).val = (f i.succ).val := by
      rw [hf_eq i.castSucc, hf_eq i.succ]
      have h1a : w (i.castSucc).castSucc = w ⟨i.val, by omega⟩ := rfl
      have h1b : w (i.castSucc).succ = w (i.succ).castSucc := rfl
      have h1c : w (i.succ).succ = w ⟨i.val + 2, by omega⟩ := rfl
      rw [h1a, h1b, h1c, heq, Sym2.eq_swap]
    exact (hf_walk i).ne (Subtype.ext h1)
  · have hflast' : (f (Fin.last t)).val = e'.val := congrArg Subtype.val hflast
    rw [← hflast', hf_eq (Fin.last t)]
    rfl

private lemma sum_Icc_pow_le_two_mul_pow_sub_one {d : ℕ} (hd : 2 ≤ d) :
    ∀ n : ℕ, ∑ t ∈ Finset.Icc 1 n, d ^ t ≤ 2 * (d ^ n - 1)
  | 0 => by simp
  | n + 1 => by
    have ih := sum_Icc_pow_le_two_mul_pow_sub_one hd n
    have hstep : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hstep, Finset.sum_insert hnot]
    have hdn : 1 ≤ d ^ n := Nat.one_le_pow n d (by omega)
    have hdn1 : 1 ≤ d ^ (n + 1) := Nat.one_le_pow (n + 1) d (by omega)
    have hmul : 2 * d ^ n ≤ d ^ (n + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right (d ^ n) hd
    omega

private lemma nat_add_one_le_two_pow : ∀ k : ℕ, k + 1 ≤ 2 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := nat_add_one_le_two_pow k
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [pow_succ]
    omega

/-- **Distance-shell degree bound on `L(G)^{(k+1)}`**: in any finite simple graph `G`, every
edge `e : G.edgeSet` satisfies `deg_{L(G)^{(k+1)}}(e) + 1 ≤ 8 * Δ(G) ^ (k + 1)`. -/
theorem degree_lineGraph_graphPower_add_one_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (k : ℕ) (e : G.edgeSet) :
    (G.lineGraph.graphPower (k + 1)).degree e + 1 ≤ 8 * G.maxDegree ^ (k + 1) := by
  have hdeg_ncard : (G.lineGraph.graphPower (k + 1)).degree e =
      ((G.lineGraph.graphPower (k + 1)).neighborSet e).ncard :=
    ((G.lineGraph.graphPower (k + 1)).ncard_neighborSet e).symm
  rw [hdeg_ncard]
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let H := G.lineGraph.graphPower (k + 1)
  let N : Finset G.edgeSet := Finset.univ.filter fun e' : G.edgeSet ↦ H.Adj e e'
  have hN_card : (H.neighborSet e).ncard = N.card := by
    rw [← Set.ncard_coe_finset N]
    congr 1
    ext e'
    simp [N, mem_neighborSet]
  rw [hN_card]
  let shell (t : ℕ) : Finset G.edgeSet :=
    Finset.univ.filter fun e' : G.edgeSet ↦ G.lineGraph.edist e e' = t
  have hsub_shell : N ⊆ (Finset.Icc 1 (k + 1)).biUnion shell := fun e' he' ↦ by
    have hadj : (G.lineGraph.graphPower (k + 1)).Adj e e' := (Finset.mem_filter.mp he').2
    rw [graphPower_adj] at hadj
    have hpos : 0 < G.lineGraph.edist e e' := edist_pos_of_ne hadj.1
    have hne_top : G.lineGraph.edist e e' ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) hadj.2
    let t : ℕ := (G.lineGraph.edist e e').toNat
    have ht_eq : G.lineGraph.edist e e' = t := (ENat.natCast_toNat hne_top).symm
    have ht_pos : 1 ≤ t := by
      have : (0 : ℕ∞) < (t : ℕ∞) := ht_eq ▸ hpos
      exact_mod_cast this
    have ht_le : t ≤ k + 1 := by
      have : (t : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := ht_eq ▸ hadj.2
      exact_mod_cast this
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_eq⟩⟩
  have hshell_le : ∀ t ∈ Finset.Icc 1 (k + 1), (shell t).card ≤ 2 * (G.maxDegree - 1) ^ t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    let phi : (Fin (t + 2) → V) → Sym2 V := fun w ↦ s(w ⟨t, by omega⟩, w (Fin.last (t + 1)))
    have himg : (shell t).image (Subtype.val : G.edgeSet → Sym2 V) ⊆
        (nbWalkFinset G e.val t).image phi := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e', he', rfl⟩
      have hed : G.lineGraph.edist e e' = t := (Finset.mem_filter.mp he').2
      obtain ⟨w, hw_mem, hw_eq⟩ := exists_nbWalkFinset_of_lineGraph_edist_eq ht1 hed
      exact Finset.mem_image.mpr ⟨w, hw_mem, hw_eq⟩
    calc (shell t).card = ((shell t).image (Subtype.val : G.edgeSet → Sym2 V)).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((nbWalkFinset G e.val t).image phi).card := Finset.card_le_card himg
      _ ≤ (nbWalkFinset G e.val t).card := Finset.card_image_le
      _ ≤ 2 * (G.maxDegree - 1) ^ t := card_nbWalkFinset_le (G := G) e.val t
  have hN_le : N.card + 1 ≤ 1 + 2 * ∑ t ∈ Finset.Icc 1 (k + 1), (G.maxDegree - 1) ^ t := by
    calc N.card + 1 ≤ ((Finset.Icc 1 (k + 1)).biUnion shell).card + 1 :=
          Nat.add_le_add_right (Finset.card_le_card hsub_shell) 1
      _ ≤ (∑ t ∈ Finset.Icc 1 (k + 1), (shell t).card) + 1 :=
          Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ t ∈ Finset.Icc 1 (k + 1), 2 * (G.maxDegree - 1) ^ t) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum hshell_le) 1
      _ = 1 + 2 * ∑ t ∈ Finset.Icc 1 (k + 1), (G.maxDegree - 1) ^ t := by
          rw [← Finset.mul_sum, add_comm]
  have hΔ : 1 ≤ G.maxDegree := one_le_maxDegree_of_edgeSet_nonempty ⟨e.val, e.property⟩
  refine hN_le.trans ?_
  rcases Nat.lt_trichotomy G.maxDegree 2 with hlt2 | heq2 | hgt2
  · have hΔ1 : G.maxDegree = 1 := by omega
    rw [hΔ1]
    have hzero : ∀ t ∈ Finset.Icc 1 (k + 1), (1 - 1 : ℕ) ^ t = 0 := fun t ht ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      simp [zero_pow (by omega : t ≠ 0)]
    rw [Finset.sum_congr rfl hzero]
    simp
  · rw [heq2]
    have hsum_one : ∑ t ∈ Finset.Icc 1 (k + 1), (2 - 1 : ℕ) ^ t = k + 1 := by simp
    rw [hsum_one]
    have hpow := nat_add_one_le_two_pow k
    calc 1 + 2 * (k + 1) ≤ 4 * (k + 1) := by omega
      _ ≤ 4 * 2 ^ k := Nat.mul_le_mul_left 4 hpow
      _ ≤ 8 * 2 ^ (k + 1) := by
          rw [pow_succ']
          omega
  · have hd : 2 ≤ G.maxDegree - 1 := by omega
    have hgeo := sum_Icc_pow_le_two_mul_pow_sub_one hd (k + 1)
    have hpow_le : (G.maxDegree - 1) ^ (k + 1) ≤ G.maxDegree ^ (k + 1) :=
      Nat.pow_le_pow_left (Nat.sub_le _ _) _
    have hpos : 1 ≤ (G.maxDegree - 1) ^ (k + 1) := Nat.one_le_pow (k + 1) _ (by omega)
    calc 1 + 2 * ∑ t ∈ Finset.Icc 1 (k + 1), (G.maxDegree - 1) ^ t
        ≤ 1 + 2 * (2 * ((G.maxDegree - 1) ^ (k + 1) - 1)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 hgeo) 1
      _ ≤ 4 * (G.maxDegree - 1) ^ (k + 1) := by omega
      _ ≤ 8 * G.maxDegree ^ (k + 1) := by
          have := Nat.mul_le_mul_left 4 hpow_le
          omega

/-- **Maximum-degree lower bound (`ncard` form)**: if `E(G)` is nonempty, then
`|E(G)| / (8 * Δ(G) ^ (k + 1)) ≤ ν_k(G)`. -/
theorem ncard_edgeSet_div_eight_mul_maxDegree_pow_le_strongMatchingNum [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hE : G.edgeSet.Nonempty) (k : ℕ) :
    (G.edgeSet.ncard : ℝ) / (8 * (G.maxDegree : ℝ) ^ (k + 1)) ≤
      (G.strongMatchingNum k : ℝ) := by
  rw [G.strongMatchingNum_eq_indepNum_lineGraph_graphPower k]
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let H := G.lineGraph.graphPower (k + 1)
  have hΔ : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by
    exact_mod_cast one_le_maxDegree_of_edgeSet_nonempty hE
  have hden_pos : (0 : ℝ) < 8 * (G.maxDegree : ℝ) ^ (k + 1) := by positivity
  have hcw := H.sum_inv_ncard_neighborSet_add_one_le_indepNum
  have hterm : ∀ e : G.edgeSet,
      (1 : ℝ) / (8 * (G.maxDegree : ℝ) ^ (k + 1)) ≤
        (1 : ℝ) / (((H.neighborSet e).ncard : ℝ) + 1) := fun e ↦ by
    have hle_nat := G.degree_lineGraph_graphPower_add_one_le k e
    rw [← (G.lineGraph.graphPower (k + 1)).ncard_neighborSet e] at hle_nat
    have hle_real : ((H.neighborSet e).ncard : ℝ) + 1 ≤ 8 * (G.maxDegree : ℝ) ^ (k + 1) := by
      exact_mod_cast hle_nat
    exact one_div_le_one_div_of_le (by positivity) hle_real
  have hsum_le : (Fintype.card G.edgeSet : ℝ) / (8 * (G.maxDegree : ℝ) ^ (k + 1)) ≤
      ∑ e : G.edgeSet, (1 : ℝ) / (((H.neighborSet e).ncard : ℝ) + 1) := by
    calc (Fintype.card G.edgeSet : ℝ) / (8 * (G.maxDegree : ℝ) ^ (k + 1))
        = ∑ _e : G.edgeSet, (1 : ℝ) / (8 * (G.maxDegree : ℝ) ^ (k + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ e : G.edgeSet, (1 : ℝ) / (((H.neighborSet e).ncard : ℝ) + 1) :=
          Finset.sum_le_sum fun e _ ↦ hterm e
  rw [Set.fintypeCard_eq_ncard] at hsum_le
  exact hsum_le.trans hcw

/-- **Maximum-degree lower bound (`edgeFinset` form)**: if `G.edgeFinset` is nonempty, then
`|E(G)| / (8 * Δ(G) ^ (k + 1)) ≤ ν_k(G)`. -/
theorem card_edgeFinset_div_eight_mul_maxDegree_pow_le_strongMatchingNum [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hE : G.edgeFinset.Nonempty) (k : ℕ) :
    (G.edgeFinset.card : ℝ) / (8 * (G.maxDegree : ℝ) ^ (k + 1)) ≤
      (G.strongMatchingNum k : ℝ) := by
  have hE' : G.edgeSet.Nonempty := by
    obtain ⟨e, he⟩ := hE
    exact ⟨e, G.mem_edgeFinset.mp he⟩
  have hcard : (G.edgeFinset.card : ℝ) = (G.edgeSet.ncard : ℝ) := by
    rw [G.edgeFinset_card, Set.fintypeCard_eq_ncard]
  rw [hcard]
  exact G.ncard_edgeSet_div_eight_mul_maxDegree_pow_le_strongMatchingNum hE' k

end MaxDegreeBound

/-! ### 3. Simple-Path Average-Degree and Degree-Moment Lower Bounds -/

section SimplePathAverageBounds

variable {V : Type*}

/-- If `G` has no isolated edges, then every edge `e : G.edgeSet` has degree at least `1` in
`G.lineGraph.graphPower (k + 1)`. -/
theorem one_le_degree_lineGraph_graphPower_of_noIsolatedEdges {G : SimpleGraph V}
    [G.LocallyFinite] (hno : G.NoIsolatedEdges) (k : ℕ) (e : G.edgeSet) :
    1 ≤ (G.lineGraph.graphPower (k + 1)).degree e := by
  obtain ⟨e', he', hne, v, hv1, hv2⟩ := hno.exists_ne_not_disjoint e.property
  let e'' : G.edgeSet := ⟨e', he'⟩
  have hne'' : e ≠ e'' := fun h ↦ hne (congrArg Subtype.val h).symm
  have hadj : (G.lineGraph.graphPower (k + 1)).Adj e e'' :=
    lineGraph_graphPower_adj_iff.mpr ⟨hne'', v, hv1, v, hv2, by simp⟩
  exact hadj.degree_pos_left

private def lastEdgeSym2 (p : Σ j : ℕ, Fin (j + 1) → V) : Sym2 V :=
  s(p.2 ⟨p.1 - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, p.2 (Fin.last p.1))

private lemma one_pair_mem_simplePathTupleFinset [Fintype V]
    {G : SimpleGraph V} {w w' : V} (hww' : G.Adj w w') (k : ℕ) :
    (⟨1, ![w, w']⟩ : Σ j : ℕ, Fin (j + 1) → V) ∈ G.simplePathTupleFinset w (k + 1) := by
  rw [mem_simplePathTupleFinset]
  exact ⟨Nat.le_refl 1, Nat.le_add_left 1 k, rfl, isSimplePathTuple_one_iff.mpr hww'⟩

private lemma exists_simplePathTuple_lastEdge_of_edist_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w w' : V} {k : ℕ}
    {e e' : G.edgeSet} (he : e.val = s(w, w')) (hne : e' ≠ e)
    {y' : V} (hy' : y' ∈ e'.val) (hed : G.edist w y' ≤ k) :
    ∃ p ∈ (G.simplePathTupleFinset w (k + 1)).erase ⟨1, ![w, w']⟩,
      lastEdgeSym2 p = e'.val := by
  obtain ⟨z0, hz0⟩ := Sym2.mem_iff_exists.mp hy'
  have h_aux : ∀ {a b : V}, e'.val = s(a, b) → G.edist w a ≤ k → G.edist w a ≤ G.edist w b →
      ∃ p ∈ (G.simplePathTupleFinset w (k + 1)).erase ⟨1, ![w, w']⟩,
        lastEdgeSym2 p = e'.val := by
    intro a b hab hed_a hed_ab
    have hne_top : G.edist w a ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed_a
    let j : ℕ := (G.edist w a).toNat
    have hj_eq : G.edist w a = j := (ENat.natCast_toNat hne_top).symm
    have hj_le : j ≤ k := by
      have : (j : ℕ∞) ≤ (k : ℕ∞) := hj_eq ▸ hed_a
      exact_mod_cast this
    obtain ⟨z, hz_path, hz0', hzlast, hzed⟩ := exists_simplePathTuple_of_edist_eq hj_eq
    have hadj_ab : G.Adj a b := by
      have hmem : s(a, b) ∈ G.edgeSet := hab ▸ e'.property
      exact hmem
    have hb_not_mem : b ∉ Set.range z := by
      rintro ⟨i, rfl⟩
      by_cases hi_last : i.val = j
      · have hi' : i = Fin.last j := Fin.ext hi_last
        rw [hi', hzlast] at hadj_ab
        exact G.ne_of_adj hadj_ab rfl
      · by_cases hi_prev : i.val + 1 = j
        · have hlt : G.edist w (z i) < G.edist w a := by
            rw [hzed i, hj_eq]
            exact_mod_cast (by omega : i.val < j)
          exact not_lt_of_ge hed_ab hlt
        · have htri := G.edist_triangle (u := w) (v := z i) (w := a)
          have hadj_ba : G.edist (z i) a = 1 := edist_eq_one_iff_adj.mpr hadj_ab.symm
          rw [hzed i, hadj_ba, hj_eq] at htri
          have hnat : j ≤ i.val + 1 := by exact_mod_cast htri
          omega
    have hsnoc_path : G.IsSimplePathTuple (Fin.snoc z b) :=
      isSimplePathTuple_snoc_iff.mpr ⟨hb_not_mem, hzlast ▸ hadj_ab, hz_path⟩
    let p : Σ m : ℕ, Fin (m + 1) → V := ⟨j + 1, Fin.snoc z b⟩
    have hp_mem : p ∈ G.simplePathTupleFinset w (k + 1) := by
      rw [mem_simplePathTupleFinset]
      refine ⟨Nat.le_add_left 1 j, Nat.add_le_add_right hj_le 1, ?_, hsnoc_path⟩
      simpa [p, Fin.snoc] using hz0'
    have hp_last : lastEdgeSym2 p = e'.val := by
      dsimp only [p, lastEdgeSym2]
      have hidx : (⟨(j + 1) - 1, Nat.lt_succ_of_le (Nat.sub_le (j + 1) 1)⟩ : Fin (j + 2)) =
          (Fin.last j).castSucc := by
        ext; dsimp
      rw [hidx, Fin.snoc_castSucc, Fin.snoc_last, hzlast, hab]
    have hp_ne : p ≠ ⟨1, ![w, w']⟩ := by
      intro heq
      have hcon : lastEdgeSym2 p = lastEdgeSym2 ⟨1, ![w, w']⟩ := congrArg lastEdgeSym2 heq
      have hlast1 : lastEdgeSym2 ⟨1, ![w, w']⟩ = s(w, w') := by
        simp [lastEdgeSym2]
      rw [hp_last, hlast1, ← he] at hcon
      exact hne (Subtype.ext hcon)
    exact ⟨p, Finset.mem_erase.mpr ⟨hp_ne, hp_mem⟩, hp_last⟩
  rcases le_total (G.edist w y') (G.edist w z0) with hle | hle
  · exact h_aux hz0 hed hle
  · exact h_aux (hz0.trans Sym2.eq_swap) (hle.trans hed) hle

/-- **Per-edge simple-path degree bound**: for every edge `e = s(u, v)` of a finite simple graph
`G`, `deg_{L(G)^{(k+1)}}(e) ≤ (p_{k+1}(u) - 1) + (p_{k+1}(v) - 1)`. -/
theorem degree_lineGraph_graphPower_le_simplePathCount [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (k : ℕ) {u v : V} (huv : G.Adj u v) :
    (G.lineGraph.graphPower (k + 1)).degree ⟨s(u, v), huv⟩ ≤
      (G.simplePathCount u (k + 1) - 1) + (G.simplePathCount v (k + 1) - 1) := by
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  have hdeg_ncard : (G.lineGraph.graphPower (k + 1)).degree e =
      ((G.lineGraph.graphPower (k + 1)).neighborSet e).ncard :=
    ((G.lineGraph.graphPower (k + 1)).ncard_neighborSet e).symm
  rw [hdeg_ncard]
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let H := G.lineGraph.graphPower (k + 1)
  let N : Finset G.edgeSet := Finset.univ.filter fun e' : G.edgeSet ↦ H.Adj e e'
  have hN_card : (H.neighborSet e).ncard = N.card := by
    rw [← Set.ncard_coe_finset N]
    congr 1
    ext e'
    simp [N, mem_neighborSet]
  rw [hN_card]
  let Au : Finset (Σ j : ℕ, Fin (j + 1) → V) :=
    (G.simplePathTupleFinset u (k + 1)).erase ⟨1, ![u, v]⟩
  let Av : Finset (Σ j : ℕ, Fin (j + 1) → V) :=
    (G.simplePathTupleFinset v (k + 1)).erase ⟨1, ![v, u]⟩
  have himg : N.image (Subtype.val : G.edgeSet → Sym2 V) ⊆
      Au.image lastEdgeSym2 ∪ Av.image lastEdgeSym2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨e', he', rfl⟩
    have hadj : (G.lineGraph.graphPower (k + 1)).Adj e e' := (Finset.mem_filter.mp he').2
    obtain ⟨hne, y, hy, y', hy', hed⟩ := lineGraph_graphPower_adj_iff.mp hadj
    have hy_uv : y = u ∨ y = v := by simpa [e, Sym2.mem_iff] using hy
    rcases hy_uv with hyu | hyv
    · rw [hyu] at hed
      obtain ⟨p, hp_mem, hp_eq⟩ := exists_simplePathTuple_lastEdge_of_edist_le
        (rfl : e.val = s(u, v)) hne.symm hy' hed
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp_mem, hp_eq⟩)
    · rw [hyv] at hed
      obtain ⟨p, hp_mem, hp_eq⟩ := exists_simplePathTuple_lastEdge_of_edist_le
        (Sym2.eq_swap : e.val = s(v, u)) hne.symm hy' hed
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp_mem, hp_eq⟩)
  have hAu_card : Au.card = G.simplePathCount u (k + 1) - 1 := by
    rw [simplePathCount_def, Finset.card_erase_of_mem (one_pair_mem_simplePathTupleFinset huv k)]
  have hAv_card : Av.card = G.simplePathCount v (k + 1) - 1 := by
    rw [simplePathCount_def,
      Finset.card_erase_of_mem (one_pair_mem_simplePathTupleFinset huv.symm k)]
  calc N.card = (N.image (Subtype.val : G.edgeSet → Sym2 V)).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (Au.image lastEdgeSym2 ∪ Av.image lastEdgeSym2).card := Finset.card_le_card himg
    _ ≤ (Au.image lastEdgeSym2).card + (Av.image lastEdgeSym2).card := Finset.card_union_le _ _
    _ ≤ Au.card + Av.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = (G.simplePathCount u (k + 1) - 1) + (G.simplePathCount v (k + 1) - 1) := by
        rw [hAu_card, hAv_card]

/-- **Summed degree bound on `L(G)^{(k+1)}`**:
`∑ e : G.edgeSet, deg_{L(G)^{(k+1)}}(e) ≤ ∑ u : V, d_G(u) * (p_{k+1}(u) - 1)`. -/
theorem sum_degree_lineGraph_graphPower_le_sum_degree_mul_simplePathCount_sub_one
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] (k : ℕ) :
    ∑ e : G.edgeSet, (G.lineGraph.graphPower (k + 1)).degree e ≤
      ∑ u : V, G.degree u * (G.simplePathCount u (k + 1) - 1) := by
  classical
  let f : V → ℕ := fun u ↦ G.simplePathCount u (k + 1) - 1
  let S : Finset (Σ _ : V, V) := Finset.univ.sigma fun u : V ↦ G.neighborFinset u
  have hedge_le : ∀ e : G.edgeSet, (G.lineGraph.graphPower (k + 1)).degree e ≤
      ∑ p ∈ S.filter (fun p : Σ _ : V, V ↦ s(p.1, p.2) = e.val), f p.1 := by
    intro e
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := hs
      have hne : (⟨u, v⟩ : Σ _ : V, V) ≠ ⟨v, u⟩ := by
        intro heq
        exact G.ne_of_adj huv (congrArg Sigma.fst heq)
      have hfib : S.filter (fun p : Σ _ : V, V ↦ s(p.1, p.2) = s(u, v)) =
          {⟨u, v⟩, ⟨v, u⟩} := by
        ext ⟨a, b⟩
        simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
          mem_neighborFinset, Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton,
          Sigma.mk.inj_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, heq_of_eq rfl⟩
          · exact Or.inr ⟨rfl, heq_of_eq rfl⟩
        · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
          · cases eq_of_heq h
            exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · cases eq_of_heq h
            exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfib, Finset.sum_pair hne]
      exact G.degree_lineGraph_graphPower_le_simplePathCount k huv
  have hsum_eq : ∑ e ∈ G.edgeFinset,
      ∑ p ∈ S.filter (fun p : Σ _ : V, V ↦ s(p.1, p.2) = e), f p.1 =
      ∑ p ∈ S, f p.1 := by
    have hmap : ∀ p ∈ S, s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦ by
      rw [Finset.mem_sigma, mem_neighborFinset] at hp
      exact G.mem_edgeFinset.mpr hp.2
    exact Finset.sum_fiberwise_of_maps_to hmap fun p ↦ f p.1
  have hsum_vert : ∑ p ∈ S, f p.1 = ∑ u : V, G.degree u * f u := by
    dsimp only [S]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree u, smul_eq_mul]
  have hsum_coe : ∑ e : G.edgeSet, (G.lineGraph.graphPower (k + 1)).degree e ≤
      ∑ e ∈ G.edgeFinset, ∑ p ∈ S.filter (fun p : Σ _ : V, V ↦ s(p.1, p.2) = e), f p.1 := by
    have hbij : ∑ e : G.edgeSet, (G.lineGraph.graphPower (k + 1)).degree e =
        ∑ e ∈ G.edgeFinset.attach,
          (G.lineGraph.graphPower (k + 1)).degree ⟨e.val, G.mem_edgeFinset.mp e.property⟩ := by
      refine Finset.sum_bij (fun e _ ↦ ⟨e.val, G.mem_edgeFinset.mpr e.property⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G.edgeFinset → Sym2 V) h))
        (fun e _ ↦ ⟨⟨e.val, G.mem_edgeFinset.mp e.property⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← Finset.sum_coe_sort G.edgeFinset]
    exact Finset.sum_le_sum fun e _ ↦ hedge_le ⟨e.val, G.mem_edgeFinset.mp e.property⟩
  exact hsum_coe.trans (hsum_eq.trans hsum_vert).le

/-- Under `E(G) ≠ ∅` and no isolated edges, `∑ u : V, d_G(u) * (p_{k+1}(u) - 1) > 0`. -/
theorem sum_degree_mul_simplePathCount_sub_one_pos [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : G.edgeSet.Nonempty) (hno : G.NoIsolatedEdges) (k : ℕ) :
    0 < ∑ u : V, G.degree u * (G.simplePathCount u (k + 1) - 1) := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    have hdeg_two : 2 ≤ G.degree u ∨ 2 ≤ G.degree v :=
      (noIsolatedEdges_iff_forall_adj_two_le_degree.mp hno) huv
    have hpos_vertex : ∀ w : V, 2 ≤ G.degree w →
        1 ≤ G.degree w * (G.simplePathCount w (k + 1) - 1) := fun w hw ↦ by
      have hp : G.degree w ≤ G.simplePathCount w (k + 1) :=
        G.degree_le_simplePathCount w (Nat.succ_pos k)
      have hp1 : 1 ≤ G.simplePathCount w (k + 1) - 1 := by omega
      exact Nat.mul_pos (by omega) hp1
    rcases hdeg_two with hu | hv
    · exact lt_of_lt_of_le (hpos_vertex u hu)
        (Finset.single_le_sum (f := fun w ↦ G.degree w * (G.simplePathCount w (k + 1) - 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))
    · exact lt_of_lt_of_le (hpos_vertex v hv)
        (Finset.single_le_sum (f := fun w ↦ G.degree w * (G.simplePathCount w (k + 1) - 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))

private lemma cast_degree_mul_simplePathCount_sub_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (u : V) :
    ((G.degree u * (G.simplePathCount u (k + 1) - 1) : ℕ) : ℝ) =
      (G.degree u : ℝ) * ((G.simplePathCount u (k + 1) : ℝ) - 1) := by
  by_cases hdeg : G.degree u = 0
  · simp [hdeg]
  · have hle : 1 ≤ G.simplePathCount u (k + 1) :=
      (Nat.pos_of_ne_zero hdeg).trans_le (G.degree_le_simplePathCount u (Nat.succ_pos k))
    rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_one]

private lemma sq_card_div_two_mul_sum_ncard_neighborSet_le_indepNum {W : Type*} [Fintype W]
    [Nonempty W] (H : SimpleGraph W) (hcard : Fintype.card W ≤ ∑ x : W, (H.neighborSet x).ncard) :
    (Fintype.card W : ℝ) ^ 2 / (2 * ∑ x : W, ((H.neighborSet x).ncard : ℝ)) ≤
      (H.indepNum : ℝ) := by
  classical
  simpa only [H.ncard_neighborSet] using
    H.sq_card_div_two_mul_sum_degree_le_indepNum (by simpa only [H.ncard_neighborSet] using hcard)

/-- **Simple-path average-degree lower bound (`ncard` form)**: if `E(G) ≠ ∅` and `G` has no
isolated edges, then
`|E(G)| ^ 2 / (4 * ∑ u : V, d_G(u) * (p_{k+1}(u) - 1)) ≤ ν_k(G)`. -/
theorem sq_ncard_edgeSet_div_four_mul_sum_simplePathCount_le_strongMatchingNum [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hE : G.edgeSet.Nonempty)
    (hno : G.NoIsolatedEdges) (k : ℕ) :
    (G.edgeSet.ncard : ℝ) ^ 2 /
        (4 * ∑ u : V, (G.degree u : ℝ) * ((G.simplePathCount u (k + 1) : ℝ) - 1)) ≤
      (G.strongMatchingNum k : ℝ) := by
  rw [G.strongMatchingNum_eq_indepNum_lineGraph_graphPower k]
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Nonempty G.edgeSet := ⟨⟨hE.some, hE.some_mem⟩⟩
  let H := G.lineGraph.graphPower (k + 1)
  have hdeg_ge : ∀ e : G.edgeSet, 1 ≤ (H.neighborSet e).ncard := fun e ↦ by
    have h1 := G.one_le_degree_lineGraph_graphPower_of_noIsolatedEdges hno k e
    rwa [← (G.lineGraph.graphPower (k + 1)).ncard_neighborSet e] at h1
  have hcard_le : Fintype.card G.edgeSet ≤ ∑ e : G.edgeSet, (H.neighborSet e).ncard := by
    calc Fintype.card G.edgeSet = ∑ _e : G.edgeSet, 1 := by simp
      _ ≤ ∑ e : G.edgeSet, (H.neighborSet e).ncard := Finset.sum_le_sum fun e _ ↦ hdeg_ge e
  have hturan := sq_card_div_two_mul_sum_ncard_neighborSet_le_indepNum H hcard_le
  have hsum_deg_pos : (0 : ℝ) < ∑ e : G.edgeSet, ((H.neighborSet e).ncard : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Fintype.card_pos hcard_le)
  have hsum_le_nat : ∑ e : G.edgeSet, (H.neighborSet e).ncard ≤
      ∑ u : V, G.degree u * (G.simplePathCount u (k + 1) - 1) := by
    have h1 := G.sum_degree_lineGraph_graphPower_le_sum_degree_mul_simplePathCount_sub_one k
    have hcongr : ∑ e : G.edgeSet, (H.neighborSet e).ncard =
        ∑ e : G.edgeSet, (G.lineGraph.graphPower (k + 1)).degree e := by
      refine Finset.sum_congr rfl fun e _ ↦
        (G.lineGraph.graphPower (k + 1)).ncard_neighborSet e
    exact hcongr ▸ h1
  have hsum_cast : (∑ u : V, (G.degree u : ℝ) * ((G.simplePathCount u (k + 1) : ℝ) - 1)) =
      ((∑ u : V, G.degree u * (G.simplePathCount u (k + 1) - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ ↦ (cast_degree_mul_simplePathCount_sub_one G k u).symm
  have hsum_le_real : ∑ e : G.edgeSet, ((H.neighborSet e).ncard : ℝ) ≤
      ∑ u : V, (G.degree u : ℝ) * ((G.simplePathCount u (k + 1) : ℝ) - 1) := by
    rw [hsum_cast, ← Nat.cast_sum]
    exact_mod_cast hsum_le_nat
  have hden_le : 2 * ∑ e : G.edgeSet, ((H.neighborSet e).ncard : ℝ) ≤
      4 * ∑ u : V, (G.degree u : ℝ) * ((G.simplePathCount u (k + 1) : ℝ) - 1) := by
    linarith
  have hcard_eq : (Fintype.card G.edgeSet : ℝ) = (G.edgeSet.ncard : ℝ) := by
    rw [Set.fintypeCard_eq_ncard]
  rw [hcard_eq] at hturan
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le).trans hturan

/-- **Simple-path average-degree lower bound (`edgeFinset` form)**: if `G.edgeFinset` is nonempty
and `G` has no isolated edges, then
`|E(G)| ^ 2 / (4 * ∑ u : V, d_G(u) * (p_{k+1}(u) - 1)) ≤ ν_k(G)`. -/
theorem sq_card_edgeFinset_div_four_mul_sum_simplePathCount_le_strongMatchingNum [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hE : G.edgeFinset.Nonempty) (hno : G.NoIsolatedEdges) (k : ℕ) :
    (G.edgeFinset.card : ℝ) ^ 2 /
        (4 * ∑ u : V, (G.degree u : ℝ) * ((G.simplePathCount u (k + 1) : ℝ) - 1)) ≤
      (G.strongMatchingNum k : ℝ) := by
  have hE' : G.edgeSet.Nonempty := by
    obtain ⟨e, he⟩ := hE
    exact ⟨e, G.mem_edgeFinset.mp he⟩
  have hcard : (G.edgeFinset.card : ℝ) = (G.edgeSet.ncard : ℝ) := by
    rw [G.edgeFinset_card, Set.fintypeCard_eq_ncard]
  rw [hcard]
  exact G.sq_ncard_edgeSet_div_four_mul_sum_simplePathCount_le_strongMatchingNum hE' hno k

/-- Under `E(G) ≠ ∅` and no isolated edges, `∑ u : V, d_G(u) * (d_G(u) - 1) > 0`. -/
theorem sum_degree_mul_degree_sub_one_pos [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : G.edgeSet.Nonempty) (hno : G.NoIsolatedEdges) :
    0 < ∑ u : V, G.degree u * (G.degree u - 1) := by
  simpa only [G.simplePathCount_one] using G.sum_degree_mul_simplePathCount_sub_one_pos hE hno 0

/-- Specialization of
`SimpleGraph.sq_ncard_edgeSet_div_four_mul_sum_simplePathCount_le_strongMatchingNum`
to `k = 0`: `|E(G)| ^ 2 / (4 * ∑ u : V, d_G(u) * (d_G(u) - 1)) ≤ ν_0(G)`. -/
theorem sq_ncard_edgeSet_div_four_mul_sum_degree_mul_sub_one_le_strongMatchingNum_zero
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hE : G.edgeSet.Nonempty)
    (hno : G.NoIsolatedEdges) :
    (G.edgeSet.ncard : ℝ) ^ 2 /
        (4 * ∑ u : V, (G.degree u : ℝ) * ((G.degree u : ℝ) - 1)) ≤
      (G.strongMatchingNum 0 : ℝ) := by
  simpa only [G.simplePathCount_one] using
    G.sq_ncard_edgeSet_div_four_mul_sum_simplePathCount_le_strongMatchingNum hE hno 0

private lemma sum_degree_mul_simplePathCount_sub_one_add_two_mul_ncard [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∑ u : V, G.degree u * (G.simplePathCount u (k + 1) - 1)) + 2 * G.edgeSet.ncard =
      ∑ u : V, G.degree u * G.simplePathCount u (k + 1) := by
  classical
  have h2E : 2 * G.edgeSet.ncard = ∑ u : V, G.degree u := by
    rw [← Set.fintypeCard_eq_ncard, G.card_edgeSet, ← G.sum_degrees_eq_twice_card_edges]
  rw [h2E, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hdeg : G.degree u = 0
  · simp [hdeg]
  · have hle : 1 ≤ G.simplePathCount u (k + 1) :=
      (Nat.pos_of_ne_zero hdeg).trans_le (G.degree_le_simplePathCount u (Nat.succ_pos k))
    calc G.degree u * (G.simplePathCount u (k + 1) - 1) + G.degree u
        = G.degree u * ((G.simplePathCount u (k + 1) - 1) + 1) := by ring
      _ = G.degree u * G.simplePathCount u (k + 1) := by rw [Nat.sub_add_cancel hle]

/-- Under `E(G) ≠ ∅` and no isolated edges, `2 * |E(G)| < ∑_{s=2}^{k+2} ∑_{v} d_G(v)^s`. -/
theorem two_mul_ncard_edgeSet_lt_sum_degree_pow [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : G.edgeSet.Nonempty) (hno : G.NoIsolatedEdges) (k : ℕ) :
    2 * G.edgeSet.ncard < ∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, G.degree v ^ s := by
  have hpos := G.sum_degree_mul_simplePathCount_sub_one_pos hE hno k
  have heq := sum_degree_mul_simplePathCount_sub_one_add_two_mul_ncard G k
  have hle := G.sum_degree_mul_simplePathCount_le (k + 1)
  have hadd : k + 1 + 1 = k + 2 := rfl
  rw [hadd] at hle
  omega

/-- Under `E(G) ≠ ∅` and no isolated edges,
`0 < ∑_{s=2}^{k+2} ∑_{v} d_G(v)^s - 2 * |E(G)|`. -/
theorem sum_degree_pow_sub_twice_ncard_edgeSet_pos [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : G.edgeSet.Nonempty) (hno : G.NoIsolatedEdges) (k : ℕ) :
    0 < (∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, G.degree v ^ s) - 2 * G.edgeSet.ncard :=
  Nat.sub_pos_of_lt (G.two_mul_ncard_edgeSet_lt_sum_degree_pow hE hno k)

/-- **Degree-moment lower bound** (subtracted `2 * |E(G)|` denominator): if `E(G) ≠ ∅` and `G`
has no isolated edges, then
`|E(G)| ^ 2 / (4 * (∑_{s=2}^{k+2} ∑_v d_G(v)^s - 2 * |E(G)|)) ≤ ν_k(G)`. -/
theorem sq_ncard_edgeSet_div_four_mul_sum_degree_pow_sub_twice_le_strongMatchingNum [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hE : G.edgeSet.Nonempty)
    (hno : G.NoIsolatedEdges) (k : ℕ) :
    (G.edgeSet.ncard : ℝ) ^ 2 /
        (4 * ((∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s) -
          2 * (G.edgeSet.ncard : ℝ))) ≤
      (G.strongMatchingNum k : ℝ) := by
  have hpos_sp : (0 : ℝ) <
      ∑ u : V, (G.degree u : ℝ) * ((G.simplePathCount u (k + 1) : ℝ) - 1) := by
    have h1 := G.sum_degree_mul_simplePathCount_sub_one_pos hE hno k
    have hcast : (∑ u : V, (G.degree u : ℝ) * ((G.simplePathCount u (k + 1) : ℝ) - 1)) =
        ((∑ u : V, G.degree u * (G.simplePathCount u (k + 1) - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun u _ ↦ (cast_degree_mul_simplePathCount_sub_one G k u).symm
    rw [hcast]
    exact Nat.cast_pos.mpr h1
  have heq_nat := sum_degree_mul_simplePathCount_sub_one_add_two_mul_ncard G k
  have hle_nat := G.sum_degree_mul_simplePathCount_le (k + 1)
  have hadd : k + 1 + 1 = k + 2 := rfl
  rw [hadd] at hle_nat
  have hsub_nat : ∑ u : V, G.degree u * (G.simplePathCount u (k + 1) - 1) ≤
      (∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, G.degree v ^ s) - 2 * G.edgeSet.ncard := by
    omega
  have hlt_nat := G.two_mul_ncard_edgeSet_lt_sum_degree_pow hE hno k
  have hcast_pow :
      (∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s) - 2 * (G.edgeSet.ncard : ℝ) =
        (((∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, G.degree v ^ s) - 2 * G.edgeSet.ncard : ℕ) :
          ℝ) := by
    rw [Nat.cast_sub hlt_nat.le, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    simp only [Nat.cast_sum, Nat.cast_pow]
  have hcast_sp : (∑ u : V, (G.degree u : ℝ) * ((G.simplePathCount u (k + 1) : ℝ) - 1)) =
      ((∑ u : V, G.degree u * (G.simplePathCount u (k + 1) - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ ↦ (cast_degree_mul_simplePathCount_sub_one G k u).symm
  have hden_le : 4 * ∑ u : V, (G.degree u : ℝ) * ((G.simplePathCount u (k + 1) : ℝ) - 1) ≤
      4 * ((∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s) -
        2 * (G.edgeSet.ncard : ℝ)) := by
    rw [hcast_sp, hcast_pow]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsub_nat) (by norm_num)
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le).trans
    (G.sq_ncard_edgeSet_div_four_mul_sum_simplePathCount_le_strongMatchingNum hE hno k)

/-- **Degree-moment lower bound** (unsubtracted denominator): if `E(G) ≠ ∅` and `G` has no
isolated edges, then
`|E(G)| ^ 2 / (4 * ∑_{s=2}^{k+2} ∑_v d_G(v)^s) ≤ ν_k(G)`. -/
theorem sq_ncard_edgeSet_div_four_mul_sum_degree_pow_le_strongMatchingNum [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hE : G.edgeSet.Nonempty)
    (hno : G.NoIsolatedEdges) (k : ℕ) :
    (G.edgeSet.ncard : ℝ) ^ 2 /
        (4 * ∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s) ≤
      (G.strongMatchingNum k : ℝ) := by
  have hlt_nat := G.two_mul_ncard_edgeSet_lt_sum_degree_pow hE hno k
  have hsub_pos : (0 : ℝ) <
      (∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s) -
        2 * (G.edgeSet.ncard : ℝ) := by
    have h1 : (2 : ℝ) * (G.edgeSet.ncard : ℝ) <
        ∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s := by
      have : ((2 * G.edgeSet.ncard : ℕ) : ℝ) <
          ((∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, G.degree v ^ s : ℕ) : ℝ) := by
        exact_mod_cast hlt_nat
      simpa [Nat.cast_sum, Nat.cast_pow] using this
    linarith
  have hden_le : 4 * ((∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s) -
      2 * (G.edgeSet.ncard : ℝ)) ≤
      4 * ∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s := by
    have hnonneg : (0 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := Nat.cast_nonneg _
    linarith
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le).trans
    (G.sq_ncard_edgeSet_div_four_mul_sum_degree_pow_sub_twice_le_strongMatchingNum hE hno k)

end SimplePathAverageBounds

/-! ### 4. Metric Ball-Packing Upper Bounds -/

section BallPackingBounds

variable {V : Type*}

/-- Choosing one endpoint `u e ∈ e` for each edge `e` of a `k`-strong matching `M` yields
pairwise disjoint closed `r`-balls `G.closedBallFinset (u e) r` whenever `2 * r ≤ k`. -/
theorem pairwiseDisjoint_closedBallFinset_of_isStrongMatching [Fintype V] {G : SimpleGraph V}
    {k r : ℕ} {M : Finset (Sym2 V)} (hM : G.IsStrongMatching k (M : Set (Sym2 V)))
    (hr : 2 * r ≤ k) (u : Sym2 V → V) (hu : ∀ e ∈ M, u e ∈ e) :
    (M : Set (Sym2 V)).PairwiseDisjoint (fun e ↦ G.closedBallFinset (u e) r) := by
  intro e₁ he₁ e₂ he₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_closedBallFinset] at hw₁ hw₂
  have hlt := hM.lt_edist he₁ he₂ hne (hu e₁ he₁) (hu e₂ he₂)
  have htri : G.edist (u e₁) (u e₂) ≤ (k : ℕ∞) := by
    have hcomm : G.edist w (u e₂) = G.edist (u e₂) w := edist_comm
    calc G.edist (u e₁) (u e₂) ≤ G.edist (u e₁) w + G.edist w (u e₂) :=
          G.edist_triangle
      _ = G.edist (u e₁) w + G.edist (u e₂) w := by rw [hcomm]
      _ ≤ (r : ℕ∞) + (r : ℕ∞) := add_le_add hw₁ hw₂
      _ ≤ (k : ℕ∞) := by
          norm_cast
          omega
  exact not_lt_of_ge htri hlt

/-- **Cleared-denominator ball-packing upper bound**: if `V` is nonempty and `2 * r ≤ k`, then
`ν_k(G) * min_{v ∈ V} |B_r(v)| ≤ |V|`. -/
theorem strongMatchingNum_mul_min_card_closedBallFinset_le [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k r : ℕ} (hr : 2 * r ≤ k) :
    G.strongMatchingNum k *
        (Finset.univ.image (fun v : V ↦ (G.closedBallFinset v r).card)).min'
          (Finset.univ_nonempty.image _) ≤
      Fintype.card V := by
  classical
  obtain ⟨M, hM, hMcard⟩ := G.exists_finset_isStrongMatching_card_eq_strongMatchingNum k
  let u : Sym2 V → V := fun e ↦ e.out.1
  have hu : ∀ e ∈ M, u e ∈ e := fun e _ ↦ Sym2.out_fst_mem e
  have hdisj := G.pairwiseDisjoint_closedBallFinset_of_isStrongMatching hM hr u hu
  let m : ℕ :=
    (Finset.univ.image (fun v : V ↦ (G.closedBallFinset v r).card)).min'
      (Finset.univ_nonempty.image _)
  have hm_le : ∀ v : V, m ≤ (G.closedBallFinset v r).card := fun v ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  calc G.strongMatchingNum k * m = M.card * m := by rw [hMcard]
    _ = ∑ _e ∈ M, m := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ e ∈ M, (G.closedBallFinset (u e) r).card := Finset.sum_le_sum fun e _ ↦ hm_le (u e)
    _ = (M.biUnion fun e ↦ G.closedBallFinset (u e) r).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Every nonempty finite simple graph has `0 < min_{v ∈ V} |B_r(v)|`. -/
theorem min_card_closedBallFinset_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) (r : ℕ) :
    0 < (Finset.univ.image (fun v : V ↦ (G.closedBallFinset v r).card)).min'
      (Finset.univ_nonempty.image _) := by
  rw [Finset.lt_min'_iff]
  intro n hn
  rcases Finset.mem_image.mp hn with ⟨v, _, rfl⟩
  exact G.one_le_card_closedBallFinset v r

/-- **Closed-ball packing upper bound**: for `V` nonempty and `2 * r ≤ k`,
`ν_k(G) ≤ |V| / min_{v ∈ V} |B_r(v)|`. -/
theorem strongMatchingNum_le_card_div_min_card_closedBallFinset [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k r : ℕ} (hr : 2 * r ≤ k) :
    (G.strongMatchingNum k : ℝ) ≤
      (Fintype.card V : ℝ) /
        ((Finset.univ.image (fun v : V ↦ (G.closedBallFinset v r).card)).min'
          (Finset.univ_nonempty.image _) : ℝ) := by
  have hm_pos : (0 : ℝ) <
      ((Finset.univ.image (fun v : V ↦ (G.closedBallFinset v r).card)).min'
        (Finset.univ_nonempty.image _) : ℝ) :=
    Nat.cast_pos.mpr (G.min_card_closedBallFinset_pos r)
  rw [le_div_iff₀ hm_pos]
  exact_mod_cast G.strongMatchingNum_mul_min_card_closedBallFinset_le hr

/-- **Punctured-ball packing upper bound**: when `V` is nonempty, `2 * r ≤ k`, and
`0 < |B_r^\circ(v)|` for every `v : V`, `ν_k(G) ≤ |V| / min_{v ∈ V} |B_r^\circ(v)|`. -/
theorem strongMatchingNum_le_card_div_min_card_puncturedBallFinset [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k r : ℕ} (hr : 2 * r ≤ k)
    (hpos : ∀ v : V, 0 < (G.puncturedBallFinset v r).card) :
    (G.strongMatchingNum k : ℝ) ≤
      (Fintype.card V : ℝ) /
        ((Finset.univ.image (fun v : V ↦ (G.puncturedBallFinset v r).card)).min'
          (Finset.univ_nonempty.image _) : ℝ) := by
  let mp : ℕ :=
    (Finset.univ.image (fun v : V ↦ (G.puncturedBallFinset v r).card)).min'
      (Finset.univ_nonempty.image _)
  let mc : ℕ :=
    (Finset.univ.image (fun v : V ↦ (G.closedBallFinset v r).card)).min'
      (Finset.univ_nonempty.image _)
  have hmp_pos : 0 < mp := by
    rw [Finset.lt_min'_iff]
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨v, _, rfl⟩
    exact hpos v
  have hmp_le_mc : mp ≤ mc := by
    refine Finset.le_min' _ _ _ fun n hn ↦ ?_
    rcases Finset.mem_image.mp hn with ⟨v, _, rfl⟩
    have hmp_v : mp ≤ (G.puncturedBallFinset v r).card :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    have hpc : (G.puncturedBallFinset v r).card ≤ (G.closedBallFinset v r).card := by
      rw [G.card_closedBallFinset_eq_card_puncturedBallFinset_add_one v r]
      exact Nat.le_add_right _ 1
    exact hmp_v.trans hpc
  have hclosed := G.strongMatchingNum_le_card_div_min_card_closedBallFinset hr
  have hdiv : (Fintype.card V : ℝ) / (mc : ℝ) ≤ (Fintype.card V : ℝ) / (mp : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hmp_pos)
      (by exact_mod_cast hmp_le_mc)
  exact hclosed.trans hdiv

/-- Corollary of `SimpleGraph.strongMatchingNum_le_card_div_min_card_puncturedBallFinset` when
`1 ≤ r`, `2 * r ≤ k`, and every vertex has degree at least `1`. -/
theorem strongMatchingNum_le_card_div_min_card_puncturedBallFinset_of_one_le_degree [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k r : ℕ} (hr1 : 1 ≤ r)
    (hrk : 2 * r ≤ k) (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    (G.strongMatchingNum k : ℝ) ≤
      (Fintype.card V : ℝ) /
        ((Finset.univ.image (fun v : V ↦ (G.puncturedBallFinset v r).card)).min'
          (Finset.univ_nonempty.image _) : ℝ) :=
  G.strongMatchingNum_le_card_div_min_card_puncturedBallFinset hrk fun v ↦
    G.card_puncturedBallFinset_pos_of_pos_degree hr1 (hdeg v)

/-- Half-radius closed-ball packing upper bound (`r = k / 2`):
`ν_k(G) ≤ |V| / min_{v ∈ V} |B_{⌊k/2⌋}(v)|`. -/
theorem strongMatchingNum_le_card_div_min_card_closedBallFinset_half [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    (G.strongMatchingNum k : ℝ) ≤
      (Fintype.card V : ℝ) /
        ((Finset.univ.image (fun v : V ↦ (G.closedBallFinset v (k / 2)).card)).min'
          (Finset.univ_nonempty.image _) : ℝ) :=
  G.strongMatchingNum_le_card_div_min_card_closedBallFinset (Nat.mul_div_le k 2)

/-- Half-radius punctured-ball packing upper bound (`r = k / 2`) when every vertex has
`0 < |B_{⌊k/2⌋}^\circ(v)|`. -/
theorem strongMatchingNum_le_card_div_min_card_puncturedBallFinset_half [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ)
    (hpos : ∀ v : V, 0 < (G.puncturedBallFinset v (k / 2)).card) :
    (G.strongMatchingNum k : ℝ) ≤
      (Fintype.card V : ℝ) /
        ((Finset.univ.image (fun v : V ↦ (G.puncturedBallFinset v (k / 2)).card)).min'
          (Finset.univ_nonempty.image _) : ℝ) :=
  G.strongMatchingNum_le_card_div_min_card_puncturedBallFinset (Nat.mul_div_le k 2) hpos

end BallPackingBounds

/-! ### 5. Concrete Evaluations and `K₂₀` Sharpness Witness -/

section ConcreteWitnesses

variable {V : Type*}

/-- Every `0`-strong matching (and hence `ν_0(G)`) covers `2 * ν_0(G) ≤ |V|` vertices. -/
theorem two_mul_strongMatchingNum_zero_le_card [Fintype V] (G : SimpleGraph V) :
    2 * G.strongMatchingNum 0 ≤ Fintype.card V := by
  classical
  obtain ⟨M, hM, hMcard⟩ := G.exists_finset_isStrongMatching_card_eq_strongMatchingNum 0
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint (fun e : Sym2 V ↦ e.toFinset) := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact Set.disjoint_left.mp (hM.disjoint_edges he₁ he₂ hne)
      (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)
  have hcard2 : ∀ e ∈ M, e.toFinset.card = 2 := fun e he ↦
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hM.subset_edgeSet he))
  calc 2 * G.strongMatchingNum 0 = M.card * 2 := by rw [← hMcard, mul_comm]
    _ = ∑ _e ∈ M, 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ e ∈ M, e.toFinset.card := Finset.sum_congr rfl fun e he ↦ (hcard2 e he).symm
    _ = (M.biUnion Sym2.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Exact `1`-strong matching number of the `5`-vertex path graph: `ν_1(P₅) = 2`. -/
theorem strongMatchingNum_pathGraph_five_one : (pathGraph 5).strongMatchingNum 1 = 2 := by
  let M : Finset (Sym2 (Fin 5)) := {s(0, 1), s(3, 4)}
  have hM_ind : (pathGraph 5).IsInducedMatching (M : Set (Sym2 (Fin 5))) := by
    simpa [M] using isInducedMatching_pair_pathGraph_five
  have hM_sm : (pathGraph 5).IsStrongMatching 1 (M : Set (Sym2 (Fin 5))) :=
    isStrongMatching_one_iff_isInducedMatching.mpr hM_ind
  have hM_card : M.card = 2 := Finset.card_pair (by decide)
  have hlo : 2 ≤ (pathGraph 5).strongMatchingNum 1 := hM_card ▸ hM_sm.card_le_strongMatchingNum
  have hup : (pathGraph 5).strongMatchingNum 1 ≤ 2 := by
    have h0 := (pathGraph 5).strongMatchingNum_anti_k (by decide : 0 ≤ 1)
    have h2 := (pathGraph 5).two_mul_strongMatchingNum_zero_le_card
    rw [Fintype.card_fin] at h2
    omega
  exact le_antisymm hup hlo

/-- Exact `2`-strong matching number of the `5`-vertex path graph: `ν_2(P₅) = 1`. -/
theorem strongMatchingNum_pathGraph_five_two : (pathGraph 5).strongMatchingNum 2 = 1 := by
  have h01 : s((0 : Fin 5), 1) ∈ (pathGraph 5).edgeSet := by simp [pathGraph_adj]
  have hlo : 1 ≤ (pathGraph 5).strongMatchingNum 2 :=
    strongMatchingNum_pos_iff.mpr ⟨s(0, 1), h01⟩
  have hup : (pathGraph 5).strongMatchingNum 2 ≤ 1 := by
    obtain ⟨M, hM, hMcard⟩ :=
      (pathGraph 5).exists_finset_isStrongMatching_card_eq_strongMatchingNum 2
    rw [← hMcard, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    by_contra hne
    have hcover : ∀ e ∈ (pathGraph 5).edgeSet, ∃ x ∈ e, x = (1 : Fin 5) ∨ x = 3 := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : (pathGraph 5).Adj a b := he
        fin_cases a <;> fin_cases b <;> simp [pathGraph_adj] at hadj <;>
          first
          | exact ⟨1, by decide, Or.inl rfl⟩
          | exact ⟨3, by decide, Or.inr rfl⟩
    obtain ⟨x, hx1, hx13⟩ := hcover e₁ (hM.subset_edgeSet he₁)
    obtain ⟨y, hy2, hy13⟩ := hcover e₂ (hM.subset_edgeSet he₂)
    have hlt := hM.lt_edist he₁ he₂ hne hx1 hy2
    have hle : (pathGraph 5).edist x y ≤ (2 : ℕ∞) := by
      rw [edist_pathGraph]
      rcases hx13 with rfl | rfl <;> rcases hy13 with rfl | rfl <;> decide
    exact not_lt_of_ge hle hlt
  exact le_antisymm hup hlo

/-- Exact `0`-strong matching number of `K₄`: `ν_0(K₄) = 2`. -/
theorem strongMatchingNum_top_fin_four_zero :
    (⊤ : SimpleGraph (Fin 4)).strongMatchingNum 0 = 2 := by
  let M : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
  have hM : (⊤ : SimpleGraph (Fin 4)).IsStrongMatching 0 (M : Set (Sym2 (Fin 4))) := by
    rw [isStrongMatching_zero_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> simp
    · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact absurd rfl hne
      · rw [Set.disjoint_left]; intro a ha hb; fin_cases a <;> simp at ha hb
      · rw [Set.disjoint_left]; intro a ha hb; fin_cases a <;> simp at ha hb
      · exact absurd rfl hne
  have hlo : 2 ≤ (⊤ : SimpleGraph (Fin 4)).strongMatchingNum 0 := by
    have hcard : M.card = 2 := Finset.card_pair (by decide)
    exact hcard ▸ hM.card_le_strongMatchingNum
  have hup : (⊤ : SimpleGraph (Fin 4)).strongMatchingNum 0 ≤ 2 := by
    have h2 := (⊤ : SimpleGraph (Fin 4)).two_mul_strongMatchingNum_zero_le_card
    rw [Fintype.card_fin] at h2
    omega
  exact le_antisymm hup hlo

/-- For any finite complete graph `K_n` with `2 ≤ |V|` and `1 ≤ k`, `ν_k(K_n) = 1`. -/
theorem strongMatchingNum_top_of_pos [Fintype V] (hV : 2 ≤ Fintype.card V) {k : ℕ}
    (hk : 1 ≤ k) : (⊤ : SimpleGraph V).strongMatchingNum k = 1 :=
  strongMatchingNum_top_eq_one (by simpa [Nat.card_eq_fintype_card] using hV) hk

/-- Exact `1`-strong matching number of `K₄`: `ν_1(K₄) = 1`. -/
theorem strongMatchingNum_top_fin_four_one :
    (⊤ : SimpleGraph (Fin 4)).strongMatchingNum 1 = 1 :=
  strongMatchingNum_top_of_pos (by decide) (by decide)

/-- Exact `1`-strong matching number of `K₂₀`: `ν_1(K₂₀) = 1`. -/
theorem strongMatchingNum_top_fin_twenty_one :
    (⊤ : SimpleGraph (Fin 20)).strongMatchingNum 1 = 1 :=
  strongMatchingNum_top_of_pos (by decide) (by decide)

/-- **Sharpness witness on `K₂₀`** (`prop:sm_witnesses` item 3): `K₂₀ := ⊤ : SimpleGraph (Fin 20)`
has `190` edges, no isolated edges, `ν_1(K₂₀) = 1`, and for every vertex `u`, `d(u) = 19`,
`|B_2^\circ(u)| = 19`, and `|B_2(u)| = 20`, so replacing `p_2(u)` by `|B_2^\circ(u)|` or
`|B_2(u)|` in `SimpleGraph.sq_ncard_edgeSet_div_four_mul_sum_simplePathCount_le_strongMatchingNum`
produces invalid upper-side expressions `95 / 72 > 1` and `5 / 4 > 1`. -/
theorem k20_sharpness_witness :
    (⊤ : SimpleGraph (Fin 20)).edgeSet.ncard = 190 ∧
      (⊤ : SimpleGraph (Fin 20)).NoIsolatedEdges ∧
      (⊤ : SimpleGraph (Fin 20)).strongMatchingNum 1 = 1 ∧
      (∀ u : Fin 20,
        (⊤ : SimpleGraph (Fin 20)).degree u = 19 ∧
          ((⊤ : SimpleGraph (Fin 20)).puncturedBallFinset u 2).card = 19 ∧
          ((⊤ : SimpleGraph (Fin 20)).closedBallFinset u 2).card = 20) ∧
      ((⊤ : SimpleGraph (Fin 20)).strongMatchingNum 1 : ℝ) < 95 / 72 ∧
      (95 / 72 : ℝ) =
        ((⊤ : SimpleGraph (Fin 20)).edgeSet.ncard : ℝ) ^ 2 /
          (4 * ∑ u : Fin 20,
            ((⊤ : SimpleGraph (Fin 20)).degree u : ℝ) *
              ((((⊤ : SimpleGraph (Fin 20)).puncturedBallFinset u 2).card : ℝ) - 1)) ∧
      ((⊤ : SimpleGraph (Fin 20)).strongMatchingNum 1 : ℝ) < 5 / 4 ∧
      (5 / 4 : ℝ) =
        ((⊤ : SimpleGraph (Fin 20)).edgeSet.ncard : ℝ) ^ 2 /
          (4 * ∑ u : Fin 20,
            ((⊤ : SimpleGraph (Fin 20)).degree u : ℝ) *
              ((((⊤ : SimpleGraph (Fin 20)).closedBallFinset u 2).card : ℝ) - 1)) := by
  let K₂₀ : SimpleGraph (Fin 20) := ⊤
  have hncard : K₂₀.edgeSet.ncard = 190 := by
    rw [← Set.fintypeCard_eq_ncard, card_edgeSet, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
    decide
  have hdeg : ∀ u : Fin 20, K₂₀.degree u = 19 := fun u ↦ by
    rw [complete_graph_degree u, Fintype.card_fin]
  have hno : K₂₀.NoIsolatedEdges :=
    noIsolatedEdges_iff_forall_adj_two_le_degree.mpr fun {u v} _ ↦
      Or.inl (by rw [hdeg u]; decide)
  have hsm : K₂₀.strongMatchingNum 1 = 1 := strongMatchingNum_top_fin_twenty_one
  have hballs : ∀ u : Fin 20,
      K₂₀.degree u = 19 ∧
        (K₂₀.puncturedBallFinset u 2).card = 19 ∧
        (K₂₀.closedBallFinset u 2).card = 20 := fun u ↦ by
    have hclosed : (K₂₀.closedBallFinset u 2).card = 20 := by
      rw [closedBallFinset_top_of_pos u (by decide), Finset.card_univ, Fintype.card_fin]
    have hpunct : (K₂₀.puncturedBallFinset u 2).card = 19 := by
      have h1 := K₂₀.card_closedBallFinset_eq_card_puncturedBallFinset_add_one u 2
      omega
    exact ⟨hdeg u, hpunct, hclosed⟩
  have h_eq1 : (95 / 72 : ℝ) =
      (K₂₀.edgeSet.ncard : ℝ) ^ 2 /
        (4 * ∑ u : Fin 20,
          (K₂₀.degree u : ℝ) * (((K₂₀.puncturedBallFinset u 2).card : ℝ) - 1)) := by
    have hsum1 : ∑ u : Fin 20,
        (K₂₀.degree u : ℝ) * (((K₂₀.puncturedBallFinset u 2).card : ℝ) - 1) = 6840 := by
      have hterm : ∀ u : Fin 20,
          (K₂₀.degree u : ℝ) * (((K₂₀.puncturedBallFinset u 2).card : ℝ) - 1) =
            (19 : ℝ) * (19 - 1) := fun u ↦ by
        rw [(hballs u).1, (hballs u).2.1]
        norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num
    rw [hncard, hsum1]
    norm_num
  have h_eq2 : (5 / 4 : ℝ) =
      (K₂₀.edgeSet.ncard : ℝ) ^ 2 /
        (4 * ∑ u : Fin 20,
          (K₂₀.degree u : ℝ) * (((K₂₀.closedBallFinset u 2).card : ℝ) - 1)) := by
    have hsum2 : ∑ u : Fin 20,
        (K₂₀.degree u : ℝ) * (((K₂₀.closedBallFinset u 2).card : ℝ) - 1) = 7220 := by
      have hterm : ∀ u : Fin 20,
          (K₂₀.degree u : ℝ) * (((K₂₀.closedBallFinset u 2).card : ℝ) - 1) =
            (19 : ℝ) * (20 - 1) := fun u ↦ by
        rw [(hballs u).1, (hballs u).2.2]
        norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num
    rw [hncard, hsum2]
    norm_num
  refine ⟨hncard, hno, hsm, hballs, ?_, h_eq1, ?_, h_eq2⟩
  · rw [hsm]
    norm_num
  · rw [hsm]
    norm_num

end ConcreteWitnesses

end SimpleGraph
