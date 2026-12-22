module

public import PaperLib.Combinatorics.EdgeColoring.SubgraphConflictFree
public import Mathlib.Data.Nat.Log
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cycle and Complete-Graph Conflict-Free Edge-Coloring Bounds

This module establishes exact conflict-free and subgraph conflict-free chromatic indices for all
cycle graphs $C_n$ ($n \ge 3$), proves the logarithmic upper bounds
$\chi'_{\mathrm{sCF}}(K_n) \le \lceil \log_2(n - 1) \rceil$ ($n \ge 3$) and
$\chi'_{\mathrm{CF}}(K_n) \le \lceil \log_2(n - 1) \rceil + 1$ ($n \ge 2$) on complete graphs via
recursive dyadic halving, and records concrete sharpness and separation witnesses on $K_2$, $P_3$,
$C_3$, and $K_4$ under standard Lean axioms.

## Main declarations

- **Cycle graphs ($n \ge 3$)**:
  `SimpleGraph.isConflictFreeEdgeColorable_cycleGraph_two`,
  `SimpleGraph.not_isConflictFreeEdgeColorable_cycleGraph_one`,
  `SimpleGraph.conflictFreeChromaticIndex_cycleGraph`,
  `SimpleGraph.isSubgraphConflictFreeEdgeColorable_cycleGraph_one_iff`,
  `SimpleGraph.subgraphConflictFreeChromaticIndex_cycleGraph`.
- **Complete graphs via recursive dyadic halving**:
  `SimpleGraph.isSubgraphConflictFreeEdgeColorable_top_clog`,
  `SimpleGraph.subgraphConflictFreeChromaticIndex_top_le_clog`,
  `SimpleGraph.isConflictFreeEdgeColorable_top_clog`,
  `SimpleGraph.conflictFreeChromaticIndex_top_le_clog`.
- **Concrete sharpness and separation witnesses ($K_2$, $P_3$, $C_3$, $K_4$)**:
  `SimpleGraph.isConflictFreeEdgeColorable_top_fin_two`,
  `SimpleGraph.conflictFreeChromaticIndex_top_fin_two`,
  `SimpleGraph.subgraphConflictFreeChromaticIndex_top_fin_two`,
  `SimpleGraph.isConflictFreeEdgeColorable_pathGraph_three`,
  `SimpleGraph.not_isConflictFreeEdgeColorable_pathGraph_three_one`,
  `SimpleGraph.conflictFreeChromaticIndex_pathGraph_three`,
  `SimpleGraph.chromaticNumber_lineGraph_pathGraph_three`,
  `SimpleGraph.isSubgraphConflictFreeEdgeColorable_pathGraph_three_one`,
  `SimpleGraph.subgraphConflictFreeChromaticIndex_pathGraph_three`,
  `SimpleGraph.isSubgraphConflictFreeEdgeColorable_cycleGraph_three_one`,
  `SimpleGraph.subgraphConflictFreeChromaticIndex_cycleGraph_three`,
  `SimpleGraph.conflictFreeChromaticIndex_cycleGraph_three`,
  `SimpleGraph.chromaticNumber_lineGraph_cycleGraph_three`,
  `SimpleGraph.not_isConflictFreeEdgeColorable_top_fin_four_two`,
  `SimpleGraph.isConflictFreeEdgeColorable_top_fin_four_three`,
  `SimpleGraph.conflictFreeChromaticIndex_top_fin_four`,
  `SimpleGraph.isSubgraphConflictFreeEdgeColorable_top_fin_four_two`,
  `SimpleGraph.not_isSubgraphConflictFreeEdgeColorable_top_fin_four_one`,
  `SimpleGraph.subgraphConflictFreeChromaticIndex_top_fin_four`.

## References

* Yuxin Jin, Yuping Gao, *Conflict-free chromatic index of bipartite graphs*, arXiv:2604.24183
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Exact Cycle Evaluations ($C_n$, $n \ge 3$) -/

section CycleGraphs

private lemma fin_val_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private def cycleEdgeAt {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).edgeSet :=
  ⟨s(i, i + 1), TauCeti.cycleGraph_adj_add_one hn i⟩

private lemma cycleEdgeAt_injective {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Function.Injective (cycleEdgeAt hn) := by
  intro i j hij
  rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h, _⟩ | ⟨rfl, h⟩
  · exact h
  · exfalso
    have h2 : ((1 : Fin n) + 1) = 0 :=
      add_left_cancel (a := j) (by rw [← add_assoc, h, add_zero])
    have hval : ((1 : Fin n) + 1).val = 0 := congrArg Fin.val h2
    rw [Fin.val_add, fin_val_one hn, Nat.mod_eq_of_lt (a := 2) (b := n) (by omega)] at hval
    omega

private lemma cycleEdgeAt_surjective {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Function.Surjective (cycleEdgeAt hn) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : (cycleGraph n).Adj u v := he
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with h | h
    · subst h; exact ⟨u, rfl⟩
    · subst h; exact ⟨v, Subtype.ext Sym2.eq_swap⟩

private lemma mem_closedEdgeNeighborSet_cycleEdgeAt_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (i j : Fin n) :
    cycleEdgeAt hn j ∈ (cycleGraph n).closedEdgeNeighborSet (cycleEdgeAt hn i) ↔
      j = i - 1 ∨ j = i ∨ j = i + 1 := by
  simp only [cycleEdgeAt, mem_closedEdgeNeighborSet_iff, Sym2.mem_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, (rfl | rfl), (h | h)⟩
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl (eq_sub_iff_add_eq.mpr h.symm)
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inr (Or.inl (add_right_cancel h.symm))
  · rintro (rfl | rfl | rfl)
    · exact ⟨i, Or.inl rfl, Or.inr (sub_add_cancel i 1).symm⟩
    · exact ⟨j, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨i + 1, Or.inr rfl, Or.inl rfl⟩

private lemma fin2_unique_of_not_monochromatic (x y z : Fin 2) (h : ¬ (x = y ∧ y = z)) :
    (x ≠ y ∧ x ≠ z) ∨ (y ≠ x ∧ y ≠ z) ∨ (z ≠ x ∧ z ≠ y) := by
  revert x y z h; decide

private lemma exists_unique_fin2_of_not_monochromatic {α : Type*} {a b c : α} (g : α → Fin 2)
    (hmono : ¬ (g a = g b ∧ g b = g c)) :
    ∃ col : Fin 2, ∃! x : α, (x = a ∨ x = b ∨ x = c) ∧ g x = col := by
  rcases fin2_unique_of_not_monochromatic (g a) (g b) (g c) hmono with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨g a, a, ⟨Or.inl rfl, rfl⟩, fun x ⟨hx, hgx⟩ ↦ ?_⟩
    rcases hx with rfl | rfl | rfl <;> [rfl; exact absurd hgx.symm h1; exact absurd hgx.symm h2]
  · refine ⟨g b, b, ⟨Or.inr (Or.inl rfl), rfl⟩, fun x ⟨hx, hgx⟩ ↦ ?_⟩
    rcases hx with rfl | rfl | rfl <;> [exact absurd hgx.symm h1; rfl; exact absurd hgx.symm h2]
  · refine ⟨g c, c, ⟨Or.inr (Or.inr rfl), rfl⟩, fun x ⟨hx, hgx⟩ ↦ ?_⟩
    rcases hx with rfl | rfl | rfl <;> [exact absurd hgx.symm h1; exact absurd hgx.symm h2; rfl]

private def cycleCFColor {n : ℕ} (i : Fin n) : Fin 2 :=
  if i.val % 3 = 0 then 1 else 0

private lemma not_monochromatic_cycleCFColor {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    ¬ (cycleCFColor (i - 1) = cycleCFColor i ∧ cycleCFColor i = cycleCFColor (i + 1)) := by
  have h1_val : (1 : Fin n).val = 1 := fin_val_one hn
  by_cases hx0 : i.val = 0
  · have hi : cycleCFColor i = 1 := by simp [cycleCFColor, hx0]
    have hip1_val : (i + 1).val = 1 := by
      rw [Fin.val_add, hx0, h1_val, Nat.zero_add, Nat.mod_eq_of_lt (a := 1) (b := n) (by omega)]
    have hip1 : cycleCFColor (i + 1) = 0 := by simp [cycleCFColor, hip1_val]
    rintro ⟨_, hR⟩
    rw [hi, hip1] at hR
    exact Fin.zero_ne_one hR.symm
  · by_cases hxn : i.val = n - 1
    · have hip1_val : (i + 1).val = 0 := by
        rw [Fin.val_add, hxn, h1_val, Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hip1 : cycleCFColor (i + 1) = 1 := by simp [cycleCFColor, hip1_val]
      have him1_val : (i - 1).val = n - 2 := by
        rw [Fin.val_sub_one_of_ne_zero (fun h ↦ hx0 (congrArg Fin.val h)), hxn]
        omega
      rintro ⟨hL, hR⟩
      rw [hip1] at hR
      have hi_mod : i.val % 3 = 0 := by
        simp only [cycleCFColor] at hR
        split_ifs at hR with hm
        · exact hm
        · exact absurd hR Fin.zero_ne_one
      have him1_col : cycleCFColor (i - 1) = 1 := hL.trans hR
      have him1_mod : (i - 1).val % 3 = 0 := by
        simp only [cycleCFColor] at him1_col
        split_ifs at him1_col with hm
        · exact hm
        · exact absurd him1_col Fin.zero_ne_one
      omega
    · have him1_val : (i - 1).val = i.val - 1 :=
        Fin.val_sub_one_of_ne_zero (fun h ↦ hx0 (congrArg Fin.val h))
      have hip1_val : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      rintro ⟨hL, hR⟩
      simp only [cycleCFColor, him1_val, hip1_val] at hL hR
      have hi_lt := i.isLt
      split_ifs at hL hR <;> omega

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is `2`-conflict-free edge-colorable. -/
theorem isConflictFreeEdgeColorable_cycleGraph_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsConflictFreeEdgeColorable 2 := by
  classical
  have hn_ne : NeZero n := ⟨by omega⟩
  let eqv : Fin n ≃ (cycleGraph n).edgeSet :=
    Equiv.ofBijective (cycleEdgeAt hn) ⟨cycleEdgeAt_injective hn, cycleEdgeAt_surjective hn⟩
  let φ : (cycleGraph n).EdgeLabeling (Fin 2) := fun e ↦ cycleCFColor (eqv.symm e)
  refine ⟨φ, fun e ↦ ?_⟩
  let i := eqv.symm e
  have he : eqv i = e := eqv.apply_symm_apply e
  obtain ⟨col, j₀, ⟨hj₀_mem, hj₀_col⟩, huniq⟩ :=
    exists_unique_fin2_of_not_monochromatic cycleCFColor (not_monochromatic_cycleCFColor hn i)
  refine ⟨col, eqv j₀, ⟨?_, ?_⟩, fun e' ⟨he', hcol'⟩ ↦ ?_⟩
  · rw [← he]; exact (mem_closedEdgeNeighborSet_cycleEdgeAt_iff hn i j₀).mpr hj₀_mem
  · dsimp only [φ]; rw [eqv.symm_apply_apply]; exact hj₀_col
  · let j := eqv.symm e'
    have he'j : eqv j = e' := eqv.apply_symm_apply e'
    rw [← he, ← he'j] at he'
    rw [← he'j, huniq j ⟨(mem_closedEdgeNeighborSet_cycleEdgeAt_iff hn i j).mp he', hcol'⟩]

/-- For `3 ≤ n`, `cycleGraph n` is not `1`-conflict-free edge-colorable. -/
theorem not_isConflictFreeEdgeColorable_cycleGraph_one {n : ℕ} (hn : 3 ≤ n) :
    ¬ (cycleGraph n).IsConflictFreeEdgeColorable 1 := by
  have hn_ne : NeZero n := ⟨by omega⟩
  rw [isConflictFreeEdgeColorable_one_iff_forall_subsingleton_neighborSet]
  intro h
  have hadj1 : (cycleGraph n).Adj 0 1 := by simpa using TauCeti.cycleGraph_adj_add_one hn 0
  have hadj2 : (cycleGraph n).Adj 0 (-1) := by
    simpa using (TauCeti.cycleGraph_adj_add_one hn (-1)).symm
  have hval := congrArg Fin.val (h 0 hadj1 hadj2 : (1 : Fin n) = -1)
  have h1 : (1 : Fin n).val = 1 := fin_val_one hn
  have hm1 : (-1 : Fin n).val = n - 1 := by
    have hz : (0 - 1 : Fin n) = -1 := zero_sub 1
    rw [← hz, Fin.sub_def, Fin.val_zero, h1]
    exact Nat.mod_eq_of_lt (a := n - 1 + 0) (b := n) (by omega)
  omega

/-- Every cycle graph `cycleGraph n` on `3 ≤ n` vertices has conflict-free chromatic index `2`. -/
theorem conflictFreeChromaticIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).conflictFreeChromaticIndex = 2 := by
  rw [show (2 : ℕ∞) = ((1 + 1 : ℕ) : ℕ∞) by rfl, conflictFreeChromaticIndex_eq_succ_iff]
  exact ⟨isConflictFreeEdgeColorable_cycleGraph_two hn,
    not_isConflictFreeEdgeColorable_cycleGraph_one hn⟩

private lemma fin_cycle_neighbors_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (j : Fin n) :
    j + 1 ≠ j ∧ j + 1 ≠ j - 1 ∧ j ≠ j - 1 := by
  have h1 : (1 : Fin n).val = 1 := fin_val_one hn
  have h1_ne : (1 : Fin n) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [h1, Fin.val_zero] at hv
    omega
  refine ⟨fun h ↦ h1_ne (add_left_cancel (a := j) (by simpa using h)), fun h ↦ ?_,
    fun h ↦ h1_ne (add_left_cancel (a := j - 1) (by rw [sub_add_cancel, add_zero]; exact h))⟩
  have h2 : (1 : Fin n) + 1 = 0 :=
    add_left_cancel (a := j - 1) (by
      calc j - 1 + (1 + 1) = j - 1 + 1 + 1 := (add_assoc _ _ _).symm
        _ = j + 1 := by rw [sub_add_cancel]
        _ = j - 1 := h
        _ = j - 1 + 0 := (add_zero _).symm)
  have hval : ((1 : Fin n) + 1).val = 0 := congrArg Fin.val h2
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (a := 2) (b := n) (by omega)] at hval
  omega

/-- For `3 ≤ n`, `cycleGraph n` is `1`-subgraph-conflict-free edge-colorable if and only if
`3 ∣ n`. -/
theorem isSubgraphConflictFreeEdgeColorable_cycleGraph_one_iff {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsSubgraphConflictFreeEdgeColorable 1 ↔ 3 ∣ n := by
  classical
  have hn_ne : NeZero n := ⟨by omega⟩
  have h1_val : (1 : Fin n).val = 1 := fin_val_one hn
  let eqv : Fin n ≃ (cycleGraph n).edgeSet :=
    Equiv.ofBijective (cycleEdgeAt hn) ⟨cycleEdgeAt_injective hn, cycleEdgeAt_surjective hn⟩
  rw [isSubgraphConflictFreeEdgeColorable_one_iff]
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun hdvd ↦ ?_⟩
  · let S : Finset (Fin n) := Finset.univ.filter fun j ↦ eqv j ∈ F
    let P : Fin n → Fin n → Prop := fun i j ↦ j = i - 1 ∨ j = i ∨ j = i + 1
    have hrow : ∀ i : Fin n, (S.filter (P i)).card = 1 := fun i ↦ by
      obtain ⟨f₀, ⟨hf₀_nbhd, hf₀F⟩, huniq⟩ := hF (eqv i)
      let j₀ := eqv.symm f₀
      have hj₀ : eqv j₀ = f₀ := eqv.apply_symm_apply f₀
      rw [← hj₀] at hf₀_nbhd hf₀F
      refine Finset.card_eq_one.mpr ⟨j₀, Finset.ext fun j ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, P, Finset.mem_singleton]
      refine ⟨fun ⟨hjF, hjP⟩ ↦ ?_, fun hjeq ↦ hjeq ▸
        ⟨hf₀F, (mem_closedEdgeNeighborSet_cycleEdgeAt_iff hn i j₀).mp hf₀_nbhd⟩⟩
      exact eqv.injective ((huniq (eqv j)
        ⟨(mem_closedEdgeNeighborSet_cycleEdgeAt_iff hn i j).mpr hjP, hjF⟩).trans hj₀.symm)
    have hcol : ∀ j : Fin n, (Finset.univ.filter (fun i ↦ P i j)).card = 3 := fun j ↦ by
      have hset : Finset.univ.filter (fun i : Fin n ↦ P i j) = {j + 1, j, j - 1} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro (rfl | rfl | rfl)
          · exact Or.inl (sub_add_cancel i 1).symm
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (add_sub_cancel_right i 1).symm)
        · rintro (rfl | rfl | rfl)
          · exact Or.inl (add_sub_cancel_right j 1).symm
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_add_cancel j 1).symm)
      obtain ⟨hne1, hne2, hne3⟩ := fin_cycle_neighbors_ne hn j
      rw [hset, Finset.card_insert_of_notMem (by simp [hne1, hne2]),
        Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
    have hsum1 : (∑ i : Fin n, ∑ j ∈ S, if P i j then 1 else 0) = n := by
      calc (∑ i : Fin n, ∑ j ∈ S, if P i j then 1 else 0)
          = ∑ i : Fin n, (S.filter (P i)).card := by simp only [Finset.sum_boole, Nat.cast_id]
        _ = ∑ _ : Fin n, 1 := Finset.sum_congr rfl fun i _ ↦ hrow i
        _ = n := by simp
    have hsum2 : (∑ i : Fin n, ∑ j ∈ S, if P i j then 1 else 0) = S.card * 3 := by
      rw [Finset.sum_comm]
      calc (∑ j ∈ S, ∑ i : Fin n, if P i j then 1 else 0)
          = ∑ j ∈ S, (Finset.univ.filter (fun i ↦ P i j)).card := by
            simp only [Finset.sum_boole, Nat.cast_id]
        _ = ∑ _ ∈ S, 3 := Finset.sum_congr rfl fun j _ ↦ hcol j
        _ = S.card * 3 := by simp
    exact ⟨S.card, by omega⟩
  · refine ⟨{e | (eqv.symm e).val % 3 = 0}, fun e ↦ ?_⟩
    let i := eqv.symm e
    have he : eqv i = e := eqv.apply_symm_apply e
    have hstep : ∀ x : Fin n, (x + 1).val % 3 = (x.val + 1) % 3 := fun x ↦ by
      rw [Fin.val_add, h1_val, Nat.mod_mod_of_dvd _ hdvd]
    have hi_mod : i.val % 3 = ((i - 1).val + 1) % 3 := by
      have hs := hstep (i - 1); rwa [sub_add_cancel] at hs
    have hip1_mod : (i + 1).val % 3 = ((i - 1).val + 2) % 3 := by
      rw [hstep i]; omega
    obtain ⟨hne1, hne2, hne3⟩ := fin_cycle_neighbors_ne hn i
    let j₀ : Fin n :=
      if (i - 1).val % 3 = 0 then i - 1 else if i.val % 3 = 0 then i else i + 1
    have hj₀ : (j₀ = i - 1 ∨ j₀ = i ∨ j₀ = i + 1) ∧ j₀.val % 3 = 0 ∧
        ∀ j : Fin n, (j = i - 1 ∨ j = i ∨ j = i + 1) → j.val % 3 = 0 → j = j₀ := by
      refine ⟨?_, ?_, fun j hj hmod ↦ ?_⟩
      · dsimp only [j₀]; split_ifs <;> tauto
      · dsimp only [j₀]; split_ifs <;> omega
      · rcases hj with rfl | rfl | rfl <;> dsimp only [j₀] <;> split_ifs <;>
          first | rfl | omega
    refine ⟨eqv j₀, ⟨?_, ?_⟩, fun f ⟨hf_nbhd, hfF⟩ ↦ ?_⟩
    · rw [← he]; exact (mem_closedEdgeNeighborSet_cycleEdgeAt_iff hn i j₀).mpr hj₀.1
    · change (eqv.symm (eqv j₀)).val % 3 = 0
      rw [eqv.symm_apply_apply]; exact hj₀.2.1
    · let j := eqv.symm f
      have hfj : eqv j = f := eqv.apply_symm_apply f
      rw [← he, ← hfj] at hf_nbhd
      rw [← hfj, hj₀.2.2 j ((mem_closedEdgeNeighborSet_cycleEdgeAt_iff hn i j).mp hf_nbhd) hfF]

/-- Exact subgraph conflict-free chromatic index of cycle graphs ($n \ge 3$):
$\chi'_{\mathrm{sCF}}(C_n) = 1$ if $3 \mid n$, and $\chi'_{\mathrm{sCF}}(C_n) = 2$ otherwise. -/
theorem subgraphConflictFreeChromaticIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).subgraphConflictFreeChromaticIndex = if 3 ∣ n then 1 else 2 := by
  have hn_ne : NeZero n := ⟨by omega⟩
  split_ifs with hdvd
  · rw [show (1 : ℕ∞) = ((0 + 1 : ℕ) : ℕ∞) by rfl, subgraphConflictFreeChromaticIndex_eq_succ_iff,
      isSubgraphConflictFreeEdgeColorable_zero_iff]
    refine ⟨(isSubgraphConflictFreeEdgeColorable_cycleGraph_one_iff hn).mpr hdvd, fun hbot ↦ ?_⟩
    have hadj : (cycleGraph n).Adj 0 1 := by simpa using TauCeti.cycleGraph_adj_add_one hn 0
    exact (bot_adj _ _).mp (hbot ▸ hadj)
  · rw [show (2 : ℕ∞) = ((1 + 1 : ℕ) : ℕ∞) by rfl, subgraphConflictFreeChromaticIndex_eq_succ_iff]
    exact ⟨(isConflictFreeEdgeColorable_cycleGraph_two hn).isSubgraphConflictFreeEdgeColorable,
      mt (isSubgraphConflictFreeEdgeColorable_cycleGraph_one_iff hn).mp hdvd⟩

end CycleGraphs

/-! ### 2. Complete Graphs ($K_n$, $n \ge 2$) via Recursive Dyadic Matchings -/

section CompleteGraphs

private def cliqueK (t : ℕ) : ℕ := Nat.clog 2 (2 * t)

private def cliqueTa (t : ℕ) : ℕ := 2 ^ (cliqueK t - 2)

private def cliqueTb (t : ℕ) : ℕ := t - cliqueTa t

private def cliqueA (t : ℕ) : ℕ := 2 * cliqueTa t

private lemma even_clog_split {t : ℕ} (ht : 2 ≤ t) :
    2 ≤ cliqueK t ∧ cliqueA t = 2 * cliqueTa t ∧ cliqueTb t = t - cliqueTa t ∧
      1 ≤ cliqueTa t ∧ cliqueTa t < t ∧ t ≤ cliqueA t ∧
      1 ≤ cliqueTb t ∧ cliqueTb t ≤ cliqueTa t ∧ cliqueTb t < t ∧
      cliqueK (cliqueTa t) = cliqueK t - 1 ∧ cliqueK (cliqueTb t) ≤ cliqueK t - 1 := by
  have hk_gt : 1 < cliqueK t := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
  have hk2 : 2 ≤ cliqueK t := by omega
  have hta_mul : 2 * cliqueTa t = 2 ^ (cliqueK t - 1) := by
    dsimp only [cliqueTa]
    rw [show cliqueK t - 1 = (cliqueK t - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hta_pos : 1 ≤ cliqueTa t := Nat.one_le_pow _ _ (by omega)
  have hlt_2t : 2 * cliqueTa t < 2 * t := by
    rw [hta_mul]
    simpa [cliqueK] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 2 * t)
  have hle_pow : 2 * t ≤ 4 * cliqueTa t := by
    have h1 : 2 * t ≤ 2 ^ cliqueK t := Nat.le_pow_clog Nat.one_lt_two (2 * t)
    rw [show cliqueK t = (cliqueK t - 1) + 1 by omega, Nat.pow_succ, ← hta_mul] at h1
    omega
  have hclog_a : cliqueK (cliqueTa t) = cliqueK t - 1 := by
    change Nat.clog 2 (2 * cliqueTa t) = cliqueK t - 1
    rw [hta_mul, Nat.clog_pow 2 (cliqueK t - 1) Nat.one_lt_two]
  have hclog_b : cliqueK (cliqueTb t) ≤ cliqueK t - 1 := by
    rw [← hclog_a]
    exact Nat.clog_mono_right 2 (by dsimp only [cliqueTb]; omega)
  have ha_eq : cliqueA t = 2 * cliqueTa t := rfl
  have htb_eq : cliqueTb t = t - cliqueTa t := rfl
  exact ⟨hk2, ha_eq, htb_eq, hta_pos, by omega, by omega, by omega, by omega, by omega,
    hclog_a, hclog_b⟩

private def evenCliqueCol (t u v : ℕ) : ℕ :=
  if 2 ≤ t then
    if 2 * t ≤ u ∨ 2 * t ≤ v then 0
    else if u < cliqueA t ∧ v < cliqueA t then
      evenCliqueCol (cliqueTa t) u v
    else if cliqueA t ≤ u ∧ cliqueA t ≤ v then
      if u = v + cliqueTb t ∨ v = u + cliqueTb t then cliqueK t
      else evenCliqueCol (cliqueTb t) (u - cliqueA t) (v - cliqueA t)
    else 0
  else
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 else 0
termination_by t
decreasing_by
  · exact (even_clog_split ‹2 ≤ t›).2.2.2.2.1
  · exact (even_clog_split ‹2 ≤ t›).2.2.2.2.2.2.2.2.1

private lemma evenCliqueCol_of_ge_two {t : ℕ} (ht2 : 2 ≤ t) (u v : ℕ) :
    evenCliqueCol t u v =
      if 2 * t ≤ u ∨ 2 * t ≤ v then 0
      else if u < cliqueA t ∧ v < cliqueA t then evenCliqueCol (cliqueTa t) u v
      else if cliqueA t ≤ u ∧ cliqueA t ≤ v then
        if u = v + cliqueTb t ∨ v = u + cliqueTb t then cliqueK t
        else evenCliqueCol (cliqueTb t) (u - cliqueA t) (v - cliqueA t)
      else 0 := by
  rw [evenCliqueCol]; simp only [ht2, ↓reduceIte]

private lemma evenCliqueCol_one (u v : ℕ) :
    evenCliqueCol 1 u v = if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 else 0 := by
  rw [evenCliqueCol]; simp

private lemma evenCliqueCol_eq_zero_of_ge {t u v : ℕ} (ht1 : 1 ≤ t) (h : 2 * t ≤ u ∨ 2 * t ≤ v) :
    evenCliqueCol t u v = 0 := by
  by_cases ht2 : 2 ≤ t
  · rw [evenCliqueCol_of_ge_two ht2, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]
  · have ht_eq : t = 1 := by omega
    subst ht_eq
    rw [evenCliqueCol_one]
    split_ifs <;> omega

private lemma evenCliqueCol_left {t u v : ℕ} (ht2 : 2 ≤ t)
    (hu : u < cliqueA t) (hv : v < cliqueA t) :
    evenCliqueCol t u v = evenCliqueCol (cliqueTa t) u v := by
  have hsp := even_clog_split ht2
  rw [evenCliqueCol_of_ge_two ht2]
  split_ifs <;> first | rfl | omega

private lemma evenCliqueCol_cross {t u v : ℕ} (ht2 : 2 ≤ t)
    (hu : u < cliqueA t) (hv : cliqueA t ≤ v) :
    evenCliqueCol t u v = 0 := by
  rw [evenCliqueCol_of_ge_two ht2]
  split_ifs <;> first | rfl | omega

private lemma evenCliqueCol_right_nonshift {t u v : ℕ} (ht2 : 2 ≤ t)
    (hu : cliqueA t ≤ u) (hu2 : u < 2 * t) (hv : cliqueA t ≤ v) (hv2 : v < 2 * t)
    (hns : ¬ (u = v + cliqueTb t ∨ v = u + cliqueTb t)) :
    evenCliqueCol t u v = evenCliqueCol (cliqueTb t) (u - cliqueA t) (v - cliqueA t) := by
  rw [evenCliqueCol_of_ge_two ht2]
  split_ifs <;> first | rfl | omega

private def CliqueEdgeNbhd (m u v : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 < p.2 ∧ p.2 < m ∧ (p.1 = u ∨ p.1 = v ∨ p.2 = u ∨ p.2 = v)

private def EvenCliqueSpec (t : ℕ) : Prop :=
  (∀ u v, evenCliqueCol t u v = evenCliqueCol t v u) ∧
  (∀ u, evenCliqueCol t u u = 0) ∧
  (∀ u v, evenCliqueCol t u v ≤ cliqueK t) ∧
  (2 ≤ t → ∀ u v, u < cliqueA t → cliqueA t ≤ v → evenCliqueCol t u v = 0) ∧
  (2 ≤ t → ∀ i, i < t → evenCliqueCol t i (i + t) = 0) ∧
  (∀ u, u < 2 * t → ∃ c, c ≠ 0 ∧ ∃! w, w < 2 * t ∧ w ≠ u ∧ evenCliqueCol t u w = c) ∧
  (∀ u v, u < 2 * t → v < 2 * t → u ≠ v →
    ∃ c, c ≠ 0 ∧ ∃! p : ℕ × ℕ, CliqueEdgeNbhd (2 * t) u v p ∧ evenCliqueCol t p.1 p.2 = c)

private lemma evenCliqueSpec_one : EvenCliqueSpec 1 := by
  have hclog2 : cliqueK 1 = 1 := by decide
  refine ⟨?_, ?_, ?_, fun h ↦ by omega, fun h ↦ by omega, ?_, ?_⟩
  · intro u v; simp only [evenCliqueCol_one]; split_ifs <;> first | rfl | omega
  · intro u; simp only [evenCliqueCol_one]; split_ifs <;> first | rfl | omega
  · intro u v; rw [evenCliqueCol_one, hclog2]; split_ifs <;> omega
  · intro u hu
    refine ⟨1, by omega, 1 - u, ⟨by omega, by omega, ?_⟩, fun w ⟨hw, _, hcol⟩ ↦ ?_⟩
    · rw [evenCliqueCol_one]; split_ifs <;> omega
    · rw [evenCliqueCol_one] at hcol; split_ifs at hcol; omega
  · intro u v hu hv huv
    refine ⟨1, by omega, (0, 1), ⟨⟨by omega, by omega, by omega⟩, by simp [evenCliqueCol_one]⟩,
      fun ⟨x, y⟩ ⟨⟨hxy, hy2, _⟩, _⟩ ↦ ?_⟩
    ext <;> dsimp only <;> omega

private lemma evenCliqueCol_eq_k_iff {t : ℕ} (ht2 : 2 ≤ t)
    (hle_a : ∀ u v, evenCliqueCol (cliqueTa t) u v ≤ cliqueK (cliqueTa t))
    (hle_b : ∀ u v, evenCliqueCol (cliqueTb t) u v ≤ cliqueK (cliqueTb t))
    {x y : ℕ} (hx : x < 2 * t) (hy : y < 2 * t) :
    evenCliqueCol t x y = cliqueK t ↔
      cliqueA t ≤ x ∧ cliqueA t ≤ y ∧ (x = y + cliqueTb t ∨ y = x + cliqueTb t) := by
  have hsp := even_clog_split ht2
  have ha := hle_a x y
  have hb := hle_b (x - cliqueA t) (y - cliqueA t)
  rw [evenCliqueCol_of_ge_two ht2]
  split_ifs <;> constructor <;> intro h <;> omega

private lemma evenCliqueSpec_vtx_step {t : ℕ} (ht2 : 2 ≤ t)
    (hle_a : ∀ u v, evenCliqueCol (cliqueTa t) u v ≤ cliqueK (cliqueTa t))
    (hle_b : ∀ u v, evenCliqueCol (cliqueTb t) u v ≤ cliqueK (cliqueTb t))
    (hvtx_a : ∀ u, u < cliqueA t →
      ∃ c, c ≠ 0 ∧ ∃! w, w < cliqueA t ∧ w ≠ u ∧ evenCliqueCol (cliqueTa t) u w = c)
    (u : ℕ) (hu : u < 2 * t) :
    ∃ c, c ≠ 0 ∧ ∃! w, w < 2 * t ∧ w ≠ u ∧ evenCliqueCol t u w = c := by
  have hsp := even_clog_split ht2
  by_cases hua : u < cliqueA t
  · obtain ⟨c, hc0, w₀, ⟨hw₀_lt, hw₀_ne, hw₀_col⟩, huniq⟩ := hvtx_a u hua
    refine ⟨c, hc0, w₀, ⟨by omega, hw₀_ne, ?_⟩, fun w ⟨hw_lt, hw_ne, hw_col⟩ ↦ ?_⟩
    · rw [evenCliqueCol_left ht2 hua hw₀_lt]; exact hw₀_col
    · by_cases hwa : w < cliqueA t
      · rw [evenCliqueCol_left ht2 hua hwa] at hw_col
        exact huniq w ⟨hwa, hw_ne, hw_col⟩
      · exact False.elim (hc0 ((evenCliqueCol_cross ht2 hua (by omega)).symm.trans hw_col).symm)
  · let w₀ := if u - cliqueA t < cliqueTb t then u + cliqueTb t else u - cliqueTb t
    have hw₀ : cliqueA t ≤ w₀ ∧ w₀ < 2 * t ∧ w₀ ≠ u ∧
        (u = w₀ + cliqueTb t ∨ w₀ = u + cliqueTb t) := by
      dsimp only [w₀]; split_ifs <;> omega
    refine ⟨cliqueK t, by omega, w₀, ⟨hw₀.2.1, hw₀.2.2.1,
        (evenCliqueCol_eq_k_iff ht2 hle_a hle_b hu hw₀.2.1).mpr ⟨by omega, hw₀.1, hw₀.2.2.2⟩⟩,
      fun w ⟨hw_lt, _, hw_col⟩ ↦ ?_⟩
    obtain ⟨_, _, hsh⟩ := (evenCliqueCol_eq_k_iff ht2 hle_a hle_b hu hw_lt).mp hw_col
    dsimp only [w₀]; split_ifs <;> omega

private lemma evenCliqueSpec_cross_edge {t : ℕ} (ht2 : 2 ≤ t)
    (hle_a : ∀ u v, evenCliqueCol (cliqueTa t) u v ≤ cliqueK (cliqueTa t))
    (hle_b : ∀ u v, evenCliqueCol (cliqueTb t) u v ≤ cliqueK (cliqueTb t))
    {u₀ v₀ : ℕ} (hu₀ : u₀ < cliqueA t) (hv₀a : cliqueA t ≤ v₀) (hv₀ : v₀ < 2 * t) :
    ∃ c, c ≠ 0 ∧ ∃! p : ℕ × ℕ,
      CliqueEdgeNbhd (2 * t) u₀ v₀ p ∧ evenCliqueCol t p.1 p.2 = c := by
  have hsp := even_clog_split ht2
  let p₀ : ℕ × ℕ :=
    if v₀ - cliqueA t < cliqueTb t then (v₀, v₀ + cliqueTb t) else (v₀ - cliqueTb t, v₀)
  have hp₀ : p₀.1 < p₀.2 ∧ p₀.2 < 2 * t ∧ cliqueA t ≤ p₀.1 ∧ cliqueA t ≤ p₀.2 ∧
      p₀.2 = p₀.1 + cliqueTb t ∧ (p₀.1 = v₀ ∨ p₀.2 = v₀) := by
    dsimp only [p₀]; split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine ⟨cliqueK t, by omega, p₀, ⟨⟨hp₀.1, hp₀.2.1, by omega⟩,
      (evenCliqueCol_eq_k_iff ht2 hle_a hle_b (by omega) hp₀.2.1).mpr
        ⟨hp₀.2.2.1, hp₀.2.2.2.1, Or.inr hp₀.2.2.2.2.1⟩⟩,
    fun ⟨x, y⟩ ⟨⟨hxy, hy2t, hinc⟩, hcol⟩ ↦ ?_⟩
  obtain ⟨_, _, hsh⟩ := (evenCliqueCol_eq_k_iff ht2 hle_a hle_b (by omega) hy2t).mp hcol
  ext <;> dsimp only [p₀] <;> split_ifs <;> omega

private lemma evenCliqueSpec_edge_step {t : ℕ} (ht2 : 2 ≤ t)
    (hle_a : ∀ u v, evenCliqueCol (cliqueTa t) u v ≤ cliqueK (cliqueTa t))
    (hle_b : ∀ u v, evenCliqueCol (cliqueTb t) u v ≤ cliqueK (cliqueTb t))
    (hshift_b : 2 ≤ cliqueTb t →
      ∀ i, i < cliqueTb t → evenCliqueCol (cliqueTb t) i (i + cliqueTb t) = 0)
    (hedge_a : ∀ u v, u < cliqueA t → v < cliqueA t → u ≠ v →
      ∃ c, c ≠ 0 ∧ ∃! p : ℕ × ℕ,
        CliqueEdgeNbhd (cliqueA t) u v p ∧ evenCliqueCol (cliqueTa t) p.1 p.2 = c)
    (hedge_b : ∀ u v, u < 2 * cliqueTb t → v < 2 * cliqueTb t → u ≠ v →
      ∃ c, c ≠ 0 ∧ ∃! p : ℕ × ℕ,
        CliqueEdgeNbhd (2 * cliqueTb t) u v p ∧ evenCliqueCol (cliqueTb t) p.1 p.2 = c)
    (u v : ℕ) (hu : u < 2 * t) (hv : v < 2 * t) (huv : u ≠ v) :
    ∃ c, c ≠ 0 ∧ ∃! p : ℕ × ℕ, CliqueEdgeNbhd (2 * t) u v p ∧ evenCliqueCol t p.1 p.2 = c := by
  have hsp := even_clog_split ht2
  by_cases hboth_a : u < cliqueA t ∧ v < cliqueA t
  · obtain ⟨c, hc0, ⟨x₀, y₀⟩, ⟨⟨hx₀y₀, hy₀a, hinc₀⟩, hcol₀⟩, huniq⟩ :=
      hedge_a u v hboth_a.1 hboth_a.2 huv
    refine ⟨c, hc0, (x₀, y₀), ⟨⟨hx₀y₀, by omega, hinc₀⟩, ?_⟩,
      fun ⟨x, y⟩ ⟨⟨hxy, hy2t, hinc⟩, hcol⟩ ↦ ?_⟩
    · rw [evenCliqueCol_left ht2 (by omega) hy₀a]; exact hcol₀
    · by_cases hya : y < cliqueA t
      · rw [evenCliqueCol_left ht2 (by omega) hya] at hcol
        exact huniq (x, y) ⟨⟨hxy, hya, hinc⟩, hcol⟩
      · have hzero := evenCliqueCol_cross ht2 (u := x) (v := y) (by omega) (by omega)
        exact False.elim (hc0 (hzero.symm.trans hcol).symm)
  · by_cases hboth_b : cliqueA t ≤ u ∧ cliqueA t ≤ v
    · by_cases htb2 : 2 ≤ cliqueTb t
      · obtain ⟨c, hc0, ⟨x', y'⟩, ⟨⟨hx'y', hy'b, hinc'⟩, hcol'⟩, huniq⟩ :=
          hedge_b (u - cliqueA t) (v - cliqueA t) (by omega) (by omega) (by omega)
        have hc_lt_k : c < cliqueK t := lt_of_le_of_lt (hcol' ▸ hle_b x' y') (by omega)
        have hnot_shift : y' ≠ x' + cliqueTb t := fun hsh ↦
          hc0 ((hshift_b htb2 x' (by omega)).symm.trans (hsh ▸ hcol')).symm
        refine ⟨c, hc0, (cliqueA t + x', cliqueA t + y'),
          ⟨⟨by omega, by omega, by dsimp only at hinc' ⊢; omega⟩, ?_⟩,
          fun ⟨x, y⟩ ⟨⟨hxy, hy2t, hinc⟩, hcol⟩ ↦ ?_⟩
        · rw [evenCliqueCol_right_nonshift ht2 (by omega) (by omega) (by omega) (by omega)
            (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
          exact hcol'
        · by_cases hxa : x < cliqueA t
          · have hzero := evenCliqueCol_cross ht2 hxa (v := y) (by omega)
            exact False.elim (hc0 (hzero.symm.trans hcol).symm)
          · dsimp only at hxy hy2t hinc hcol
            have hnot_m : ¬ (x = y + cliqueTb t ∨ y = x + cliqueTb t) := fun hm ↦ by
              have hk_eq := (evenCliqueCol_eq_k_iff ht2 hle_a hle_b (by omega) hy2t).mpr
                ⟨by omega, by omega, hm⟩
              omega
            rw [evenCliqueCol_right_nonshift ht2 (by omega) (by omega) (by omega) hy2t
              hnot_m] at hcol
            have heq' := huniq (x - cliqueA t, y - cliqueA t)
              ⟨⟨by omega, by omega, by omega⟩, hcol⟩
            have hfst := congrArg Prod.fst heq'
            have hsnd := congrArg Prod.snd heq'
            ext <;> dsimp only <;> omega
      · refine ⟨cliqueK t, by omega, (cliqueA t, cliqueA t + 1),
          ⟨⟨by omega, by omega, by omega⟩,
            (evenCliqueCol_eq_k_iff ht2 hle_a hle_b (by omega) (by omega)).mpr
              ⟨le_rfl, by omega, Or.inr (by omega)⟩⟩,
          fun ⟨x, y⟩ ⟨⟨hxy, hy2t, _⟩, hcol⟩ ↦ ?_⟩
        dsimp only at hcol
        obtain ⟨_, _, _⟩ := (evenCliqueCol_eq_k_iff ht2 hle_a hle_b (by omega) hy2t).mp hcol
        ext <;> dsimp only <;> omega
    · by_cases hua : u < cliqueA t
      · exact evenCliqueSpec_cross_edge ht2 hle_a hle_b hua (by omega) hv
      · obtain ⟨c, hc0, p₀, hp₀, huniq⟩ :=
          evenCliqueSpec_cross_edge (u₀ := v) (v₀ := u) ht2 hle_a hle_b (by omega) (by omega) hu
        have hcomm : ∀ p : ℕ × ℕ,
            CliqueEdgeNbhd (2 * t) u v p ↔ CliqueEdgeNbhd (2 * t) v u p := by
          rintro ⟨x, y⟩
          simp only [CliqueEdgeNbhd]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩,
            fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩⟩
        exact ⟨c, hc0, p₀, ⟨(hcomm p₀).mpr hp₀.1, hp₀.2⟩,
          fun p ⟨hp, hcol⟩ ↦ huniq p ⟨(hcomm p).mp hp, hcol⟩⟩

private lemma evenCliqueSpec_holds : ∀ t : ℕ, 1 ≤ t → EvenCliqueSpec t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases ht2 : 2 ≤ t
    · have hsp := even_clog_split ht2
      obtain ⟨hsym_a, hdiag_a, hle_a, hcross_a, _, hvtx_a, hedge_a⟩ :=
        ih (cliqueTa t) hsp.2.2.2.2.1 hsp.2.2.2.1
      obtain ⟨hsym_b, hdiag_b, hle_b, _, hshift_b, _, hedge_b⟩ :=
        ih (cliqueTb t) hsp.2.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1
      have hvtx_a' : ∀ u, u < cliqueA t → ∃ c, c ≠ 0 ∧ ∃! w, w < cliqueA t ∧ w ≠ u ∧
          evenCliqueCol (cliqueTa t) u w = c := by
        simpa only [← hsp.2.1] using hvtx_a
      have hedge_a' : ∀ u v, u < cliqueA t → v < cliqueA t → u ≠ v →
          ∃ c, c ≠ 0 ∧ ∃! p : ℕ × ℕ,
            CliqueEdgeNbhd (cliqueA t) u v p ∧ evenCliqueCol (cliqueTa t) p.1 p.2 = c := by
        simpa only [← hsp.2.1] using hedge_a
      refine ⟨?_, ?_, ?_, fun _ u v hu hv ↦ evenCliqueCol_cross ht2 hu hv, ?_,
        evenCliqueSpec_vtx_step ht2 hle_a hle_b hvtx_a',
        evenCliqueSpec_edge_step ht2 hle_a hle_b hshift_b hedge_a' hedge_b⟩
      · intro u v
        rw [evenCliqueCol_of_ge_two ht2 u v, evenCliqueCol_of_ge_two ht2 v u]
        split_ifs
        all_goals first
          | rfl
          | exact hsym_a u v
          | exact hsym_b (u - cliqueA t) (v - cliqueA t)
          | omega
      · intro u
        rw [evenCliqueCol_of_ge_two ht2]
        split_ifs <;> first | rfl | exact hdiag_a u | exact hdiag_b (u - cliqueA t) | omega
      · intro u v
        rw [evenCliqueCol_of_ge_two ht2]
        have ha := hle_a u v
        have hb := hle_b (u - cliqueA t) (v - cliqueA t)
        split_ifs <;> omega
      · intro _ i hi
        by_cases hia : cliqueA t ≤ i + t
        · exact evenCliqueCol_cross ht2 (by omega) hia
        · rw [evenCliqueCol_left ht2 (by omega) (by omega)]
          have ha_cut : cliqueA (cliqueTa t) = cliqueTa t := by
            change 2 * 2 ^ (cliqueK (cliqueTa t) - 2) = cliqueTa t
            rw [hsp.2.2.2.2.2.2.2.2.2.1]
            have hk3 : 3 ≤ cliqueK t := by
              by_contra hk_lt
              have hk_eq : cliqueK t = 2 := by omega
              have hta1 : cliqueTa t = 1 := by simp [cliqueTa, hk_eq]
              omega
            dsimp only [cliqueTa]
            rw [show cliqueK t - 2 = (cliqueK t - 1 - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          exact hcross_a (by omega) i (i + t) (by rw [ha_cut]; omega) (by rw [ha_cut]; omega)
    · have ht1 : t = 1 := by omega
      exact ht1 ▸ evenCliqueSpec_one

private lemma clog_two_mul_eq_clog_pred {t : ℕ} (ht : 2 ≤ t) :
    Nat.clog 2 (2 * t) = Nat.clog 2 (2 * t - 1) := by
  refine le_antisymm ?_ (Nat.clog_mono_right 2 (by omega))
  set r := Nat.clog 2 (2 * t - 1)
  have hr_pos : 0 < r := Nat.clog_pos Nat.one_lt_two (by omega)
  have hle : 2 * t - 1 ≤ 2 ^ r := Nat.le_pow_clog Nat.one_lt_two (2 * t - 1)
  have hpow_even : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by omega)

/-- Every complete graph `⊤ : SimpleGraph (Fin n)` with `3 ≤ n` is
`(Nat.clog 2 (n - 1))`-subgraph-conflict-free edge-colorable. -/
theorem isSubgraphConflictFreeEdgeColorable_top_clog {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).IsSubgraphConflictFreeEdgeColorable (Nat.clog 2 (n - 1)) := by
  let t := n / 2
  have ht1 : 1 ≤ t := by omega
  have hclog_eq : cliqueK t = Nat.clog 2 (n - 1) := by
    dsimp only [cliqueK]
    by_cases hn3 : n = 3
    · subst hn3; rfl
    · exact if hpar : n = 2 * t then hpar ▸ clog_two_mul_eq_clog_pred (by omega)
        else by rw [show n - 1 = 2 * t by omega]
  obtain ⟨hsym, _, hle, _, _, hvtx, hedge⟩ := evenCliqueSpec_holds t ht1
  let k := Nat.clog 2 (n - 1)
  let f : ∀ u v : Fin n, (⊤ : SimpleGraph (Fin n)).Adj u v → Option (Fin k) := fun u v _ ↦
    if hc : evenCliqueCol t u.val v.val = 0 then none
    else some ⟨evenCliqueCol t u.val v.val - 1, by have := hle u.val v.val; omega⟩
  have hf_symm : ∀ (u v : Fin n) (huv : (⊤ : SimpleGraph (Fin n)).Adj u v),
      f v u huv.symm = f u v huv := fun u v _ ↦ by
    dsimp only [f]; simp only [hsym v.val u.val]
  let ψ : (⊤ : SimpleGraph (Fin n)).EdgeLabeling (Option (Fin k)) := EdgeLabeling.mk f hf_symm
  have hψ_iff : ∀ (a b : Fin n) (hab : (⊤ : SimpleGraph (Fin n)).Adj a b) (c : Fin k),
      ψ ⟨s(a, b), hab⟩ = some c ↔ evenCliqueCol t a.val b.val = c.val + 1 := by
    intro a b hab c
    rw [← EdgeLabeling.get_eq ψ a b hab, EdgeLabeling.get_mk]
    dsimp only [f]
    split_ifs with hz
    · simp [hz]
    · simp only [Option.some.injEq, Fin.ext_iff]
      omega
  have hlt_of_ne_zero : ∀ a b : Fin n, ∀ c ≠ 0, evenCliqueCol t a.val b.val = c →
      a.val < 2 * t ∧ b.val < 2 * t := fun a b c hc0 hcol ↦ by
    by_contra hnot
    exact hc0 ((evenCliqueCol_eq_zero_of_ge ht1 (by omega)).symm.trans hcol).symm
  rw [isSubgraphConflictFreeEdgeColorable_iff_option]
  refine ⟨ψ, fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv_adj : (⊤ : SimpleGraph (Fin n)).Adj u v := he
    have huv_ne : u.val ≠ v.val := fun h ↦ huv_adj.ne (Fin.ext h)
    by_cases hboth : u.val < 2 * t ∧ v.val < 2 * t
    · obtain ⟨c, hc0, ⟨x₀, y₀⟩, ⟨⟨hx₀y₀, hy₀2t, hinc₀⟩, hcol₀⟩, huniq⟩ :=
        hedge u.val v.val hboth.1 hboth.2 huv_ne
      let cFin : Fin k := ⟨c - 1, by have := hcol₀ ▸ hle x₀ y₀; omega⟩
      have hc_eq : c = cFin.val + 1 := by dsimp only [cFin]; omega
      let u₀ : Fin n := ⟨x₀, by omega⟩
      let v₀ : Fin n := ⟨y₀, by omega⟩
      have huv₀ : (⊤ : SimpleGraph (Fin n)).Adj u₀ v₀ := fun h ↦ by
        have hval : x₀ = y₀ := congrArg Fin.val h
        omega
      refine ⟨cFin, ⟨s(u₀, v₀), huv₀⟩, ⟨?_, (hψ_iff u₀ v₀ huv₀ cFin).mpr (hcol₀.trans hc_eq)⟩,
        fun ⟨e', he'⟩ ⟨he'_mem, hcol'⟩ ↦ ?_⟩
      · rw [mem_closedEdgeNeighborSet_mk_iff huv_adj]
        simp only [Sym2.mem_iff, Fin.ext_iff, u₀, v₀]; omega
      · rw [mem_closedEdgeNeighborSet_mk_iff huv_adj] at he'_mem
        induction e' using Sym2.ind with
        | _ a b =>
          have hab_adj : (⊤ : SimpleGraph (Fin n)).Adj a b := he'
          have hab_col : evenCliqueCol t a.val b.val = c :=
            ((hψ_iff a b hab_adj cFin).mp hcol').trans hc_eq.symm
          have hab_lt := hlt_of_ne_zero a b c hc0 hab_col
          simp only [Sym2.mem_iff, Fin.ext_iff] at he'_mem
          rcases lt_or_gt_of_ne (fun h ↦ hab_adj.ne (Fin.ext h) : a.val ≠ b.val) with hlt | hgt
          · have heq := huniq (a.val, b.val) ⟨⟨hlt, hab_lt.2, by omega⟩, hab_col⟩
            have ha : a = u₀ := Fin.ext (congrArg Prod.fst heq)
            have hb : b = v₀ := Fin.ext (congrArg Prod.snd heq)
            subst ha; subst hb; rfl
          · have heq := huniq (b.val, a.val)
              ⟨⟨hgt, hab_lt.1, by omega⟩, (hsym b.val a.val).trans hab_col⟩
            have hb : b = u₀ := Fin.ext (congrArg Prod.fst heq)
            have ha : a = v₀ := Fin.ext (congrArg Prod.snd heq)
            subst ha; subst hb; exact Subtype.ext Sym2.eq_swap
    · let z : Fin n := if u.val < 2 * t then u else v
      have hz_lt : z.val < 2 * t := by
        have := u.isLt; have := v.isLt; dsimp only [z]; split_ifs <;> omega
      have hother_eq : (z = u ∧ v.val = 2 * t) ∨ (z = v ∧ u.val = 2 * t) := by
        have := u.isLt; have := v.isLt
        dsimp only [z]
        split_ifs <;> [exact Or.inl ⟨rfl, by omega⟩; exact Or.inr ⟨rfl, by omega⟩]
      obtain ⟨c, hc0, w₀, ⟨hw₀_lt, hw₀_ne, hw₀_col⟩, huniq⟩ := hvtx z.val hz_lt
      let cFin : Fin k := ⟨c - 1, by have := hw₀_col ▸ hle z.val w₀; omega⟩
      have hc_eq : c = cFin.val + 1 := by dsimp only [cFin]; omega
      let wFin : Fin n := ⟨w₀, by omega⟩
      have hzw : (⊤ : SimpleGraph (Fin n)).Adj z wFin := fun h ↦ hw₀_ne (congrArg Fin.val h).symm
      refine ⟨cFin, ⟨s(z, wFin), hzw⟩, ⟨?_, (hψ_iff z wFin hzw cFin).mpr (hw₀_col.trans hc_eq)⟩,
        fun ⟨e', he'⟩ ⟨he'_mem, hcol'⟩ ↦ ?_⟩
      · rw [mem_closedEdgeNeighborSet_mk_iff huv_adj]
        rcases hother_eq with ⟨hz, _⟩ | ⟨hz, _⟩
        · rw [← hz]; exact Or.inl (Sym2.mem_mk_left _ _)
        · rw [← hz]; exact Or.inr (Sym2.mem_mk_left _ _)
      · rw [mem_closedEdgeNeighborSet_mk_iff huv_adj] at he'_mem
        induction e' using Sym2.ind with
        | _ a b =>
          have hab_adj : (⊤ : SimpleGraph (Fin n)).Adj a b := he'
          have hab_col : evenCliqueCol t a.val b.val = c :=
            ((hψ_iff a b hab_adj cFin).mp hcol').trans hc_eq.symm
          have hab_lt := hlt_of_ne_zero a b c hc0 hab_col
          have hmem_z : z ∈ s(a, b) := by
            rcases hother_eq with ⟨hz, hv2t⟩ | ⟨hz, hu2t⟩
            · rw [hz]
              exact he'_mem.resolve_right fun hv_mem ↦ by
                rcases Sym2.mem_iff.mp hv_mem with h1 | h1 <;>
                  (have := congrArg Fin.val h1; omega)
            · rw [hz]
              exact he'_mem.resolve_left fun hu_mem ↦ by
                rcases Sym2.mem_iff.mp hu_mem with h1 | h1 <;>
                  (have := congrArg Fin.val h1; omega)
          have hab_ne : a.val ≠ b.val := fun h ↦ hab_adj.ne (Fin.ext h)
          rcases Sym2.mem_iff.mp hmem_z with hza | hzb
          · have hbFin : b = wFin := Fin.ext (huniq b.val
              ⟨hab_lt.2, by rw [hza]; exact hab_ne.symm, by rwa [hza]⟩)
            apply Subtype.ext; change s(a, b) = s(z, wFin)
            rw [hza, hbFin]
          · have haFin : a = wFin := Fin.ext (huniq a.val
              ⟨hab_lt.1, by rw [hzb]; exact hab_ne,
                by rw [hzb]; exact (hsym b.val a.val).trans hab_col⟩)
            apply Subtype.ext; change s(a, b) = s(z, wFin)
            rw [hzb, haFin]
            exact Sym2.eq_swap

/-- Upper bound on the subgraph conflict-free chromatic index of complete graphs ($n \ge 3$):
$\chi'_{\mathrm{sCF}}(K_n) \le \lceil \log_2(n - 1) \rceil$. -/
theorem subgraphConflictFreeChromaticIndex_top_le_clog {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).subgraphConflictFreeChromaticIndex ≤ Nat.clog 2 (n - 1) :=
  (isSubgraphConflictFreeEdgeColorable_top_clog hn).subgraphConflictFreeChromaticIndex_le

/-- Every complete graph `⊤ : SimpleGraph (Fin n)` with `2 ≤ n` is
`(Nat.clog 2 (n - 1) + 1)`-conflict-free edge-colorable. -/
theorem isConflictFreeEdgeColorable_top_clog {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).IsConflictFreeEdgeColorable (Nat.clog 2 (n - 1) + 1) := by
  by_cases hn2 : n = 2
  · subst hn2
    change (⊤ : SimpleGraph (Fin 2)).IsConflictFreeEdgeColorable 1
    rw [isConflictFreeEdgeColorable_one_iff_forall_subsingleton_neighborSet]
    intro v w₁ hw₁ w₂ hw₂
    have h1 : v ≠ w₁ := hw₁
    have h2 : v ≠ w₂ := hw₂
    fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> simp_all
  · exact (isSubgraphConflictFreeEdgeColorable_top_clog (by omega)).isConflictFreeEdgeColorable_succ

/-- Upper bound on the conflict-free chromatic index of complete graphs ($n \ge 2$):
$\chi'_{\mathrm{CF}}(K_n) \le \lceil \log_2(n - 1) \rceil + 1$. -/
theorem conflictFreeChromaticIndex_top_le_clog {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).conflictFreeChromaticIndex ≤ (Nat.clog 2 (n - 1) + 1 : ℕ) :=
  (isConflictFreeEdgeColorable_top_clog hn).conflictFreeChromaticIndex_le

end CompleteGraphs

/-! ### 3. Concrete Sharpness and Separation Witnesses ($K_2$, $P_3$, $C_3$, $K_4$) -/

section ConcreteWitnesses

/-- $K_2$ on `Fin 2` is `1`-conflict-free edge-colorable. -/
theorem isConflictFreeEdgeColorable_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsConflictFreeEdgeColorable 1 :=
  isConflictFreeEdgeColorable_top_clog le_rfl

/-- Exact evaluation $\chi'_{\mathrm{CF}}(K_2) = 1$. -/
theorem conflictFreeChromaticIndex_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).conflictFreeChromaticIndex = 1 := by
  rw [show (1 : ℕ∞) = ((0 + 1 : ℕ) : ℕ∞) by rfl, conflictFreeChromaticIndex_eq_succ_iff,
    isConflictFreeEdgeColorable_zero_iff]
  refine ⟨isConflictFreeEdgeColorable_top_fin_two, fun hbot ↦ ?_⟩
  exact (bot_adj _ _).mp (hbot ▸ (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1))

/-- Exact evaluation $\chi'_{\mathrm{sCF}}(K_2) = 1$. -/
theorem subgraphConflictFreeChromaticIndex_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).subgraphConflictFreeChromaticIndex = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← conflictFreeChromaticIndex_top_fin_two]
    exact (⊤ : SimpleGraph (Fin 2)).subgraphConflictFreeChromaticIndex_le_conflictFreeChromaticIndex
  · rw [Order.one_le_iff_ne_zero]
    simp only [ne_eq, subgraphConflictFreeChromaticIndex_eq_zero_iff]
    exact fun hbot ↦ (bot_adj _ _).mp (hbot ▸ (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1))

private def pathGraphThreeColoring : (pathGraph 3).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk (fun u v _ ↦ if u = 0 ∨ v = 0 then 0 else 1)
    (fun u v _ ↦ by split_ifs <;> tauto)

private lemma isProperEdgeColoring_pathGraphThreeColoring :
    (pathGraph 3).IsProperEdgeColoring pathGraphThreeColoring := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  simp only [pathGraphThreeColoring, ← EdgeLabeling.get_eq, EdgeLabeling.get_mk] at hcol
  fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> simp_all [pathGraph_adj]

/-- The $3$-vertex path graph `pathGraph 3` ($P_3$) is `2`-conflict-free edge-colorable. -/
theorem isConflictFreeEdgeColorable_pathGraph_three :
    (pathGraph 3).IsConflictFreeEdgeColorable 2 :=
  ⟨pathGraphThreeColoring, isProperEdgeColoring_pathGraphThreeColoring.isConflictFreeEdgeColoring⟩

/-- The $3$-vertex path graph `pathGraph 3` ($P_3$) is not `1`-conflict-free edge-colorable. -/
theorem not_isConflictFreeEdgeColorable_pathGraph_three_one :
    ¬ (pathGraph 3).IsConflictFreeEdgeColorable 1 := by
  rw [isConflictFreeEdgeColorable_one_iff_forall_subsingleton_neighborSet]
  intro h
  have h10 : (pathGraph 3).Adj 1 0 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  exact absurd (h 1 h10 h12) (by decide)

/-- Exact evaluation $\chi'_{\mathrm{CF}}(P_3) = 2$. -/
theorem conflictFreeChromaticIndex_pathGraph_three :
    (pathGraph 3).conflictFreeChromaticIndex = 2 := by
  rw [show (2 : ℕ∞) = ((1 + 1 : ℕ) : ℕ∞) by rfl, conflictFreeChromaticIndex_eq_succ_iff]
  exact ⟨isConflictFreeEdgeColorable_pathGraph_three,
    not_isConflictFreeEdgeColorable_pathGraph_three_one⟩

/-- Exact evaluation of the ordinary chromatic index $\chi'(P_3) = 2$. -/
theorem chromaticNumber_lineGraph_pathGraph_three :
    (pathGraph 3).lineGraph.chromaticNumber = 2 := by
  refine le_antisymm ?_ ?_
  · exact (colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
      ⟨pathGraphThreeColoring, isProperEdgeColoring_pathGraphThreeColoring⟩).chromaticNumber_le
  · rw [← conflictFreeChromaticIndex_pathGraph_three]
    exact (pathGraph 3).conflictFreeChromaticIndex_le_chromaticNumber_lineGraph

/-- The $3$-vertex path graph `pathGraph 3` ($P_3$) is `1`-subgraph-conflict-free edge-colorable
(coloring only the single edge `s(0, 1)`). -/
theorem isSubgraphConflictFreeEdgeColorable_pathGraph_three_one :
    (pathGraph 3).IsSubgraphConflictFreeEdgeColorable 1 := by
  refine isSubgraphConflictFreeEdgeColorable_one_of_exists_edge
    ⟨⟨s(0, 1), by simp [pathGraph_adj]⟩, fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : (pathGraph 3).Adj u v := he
    simp only [mem_closedEdgeNeighborSet_iff, Sym2.mem_iff]
    fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]

/-- Exact evaluation $\chi'_{\mathrm{sCF}}(P_3) = 1$, witnessing strict inequality
$\chi'_{\mathrm{sCF}}(P_3) < \chi'_{\mathrm{CF}}(P_3)$ on trees. -/
theorem subgraphConflictFreeChromaticIndex_pathGraph_three :
    (pathGraph 3).subgraphConflictFreeChromaticIndex = 1 := by
  rw [show (1 : ℕ∞) = ((0 + 1 : ℕ) : ℕ∞) by rfl, subgraphConflictFreeChromaticIndex_eq_succ_iff,
    isSubgraphConflictFreeEdgeColorable_zero_iff]
  exact ⟨isSubgraphConflictFreeEdgeColorable_pathGraph_three_one, fun hbot ↦
    (bot_adj _ _).mp (hbot ▸ (by simp [pathGraph_adj] : (pathGraph 3).Adj 0 1))⟩

/-- The triangle `cycleGraph 3` ($C_3$) is `1`-subgraph-conflict-free edge-colorable. -/
theorem isSubgraphConflictFreeEdgeColorable_cycleGraph_three_one :
    (cycleGraph 3).IsSubgraphConflictFreeEdgeColorable 1 :=
  (isSubgraphConflictFreeEdgeColorable_cycleGraph_one_iff le_rfl).mpr (dvd_refl 3)

/-- Exact evaluation $\chi'_{\mathrm{sCF}}(C_3) = 1$, witnessing tightness of
$\chi'_{\mathrm{CF}}(G) \le \chi'_{\mathrm{sCF}}(G) + 1$ on $C_3$. -/
theorem subgraphConflictFreeChromaticIndex_cycleGraph_three :
    (cycleGraph 3).subgraphConflictFreeChromaticIndex = 1 := by
  simpa using subgraphConflictFreeChromaticIndex_cycleGraph (n := 3) le_rfl

/-- Exact evaluation $\chi'_{\mathrm{CF}}(C_3) = 2$. -/
theorem conflictFreeChromaticIndex_cycleGraph_three :
    (cycleGraph 3).conflictFreeChromaticIndex = 2 :=
  conflictFreeChromaticIndex_cycleGraph le_rfl

/-- Exact evaluation of the ordinary chromatic index $\chi'(C_3) = 3$. -/
theorem chromaticNumber_lineGraph_cycleGraph_three :
    (cycleGraph 3).lineGraph.chromaticNumber = 3 := by
  rw [cycleGraph_three_eq_top]
  exact chromaticNumber_lineGraph_top_fin_three

private def k4Edge : Fin 6 → (⊤ : SimpleGraph (Fin 4)).edgeSet
  | 0 => ⟨s(0, 1), by decide⟩
  | 1 => ⟨s(2, 3), by decide⟩
  | 2 => ⟨s(0, 2), by decide⟩
  | 3 => ⟨s(1, 3), by decide⟩
  | 4 => ⟨s(0, 3), by decide⟩
  | 5 => ⟨s(1, 2), by decide⟩

private def k4Opp : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4

private lemma k4Opp_involutive (i : Fin 6) : k4Opp (k4Opp i) = i := by
  fin_cases i <;> rfl

private lemma k4Edge_injective : Function.Injective k4Edge := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [k4Edge, Subtype.ext_iff] at h ⊢

private lemma k4Edge_surjective : Function.Surjective k4Edge := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := he
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd rfl huv
      | exact ⟨0, rfl⟩ | exact ⟨0, Subtype.ext Sym2.eq_swap⟩
      | exact ⟨1, rfl⟩ | exact ⟨1, Subtype.ext Sym2.eq_swap⟩
      | exact ⟨2, rfl⟩ | exact ⟨2, Subtype.ext Sym2.eq_swap⟩
      | exact ⟨3, rfl⟩ | exact ⟨3, Subtype.ext Sym2.eq_swap⟩
      | exact ⟨4, rfl⟩ | exact ⟨4, Subtype.ext Sym2.eq_swap⟩
      | exact ⟨5, rfl⟩ | exact ⟨5, Subtype.ext Sym2.eq_swap⟩

private lemma mem_closedEdgeNeighborSet_k4Edge_iff (i j : Fin 6) :
    k4Edge j ∈ (⊤ : SimpleGraph (Fin 4)).closedEdgeNeighborSet (k4Edge i) ↔ j ≠ k4Opp i := by
  fin_cases i <;> fin_cases j <;> simp [k4Edge, k4Opp]

private lemma card_erase_eq_one_cases {T : Finset (Fin 6)} {x : Fin 6}
    (h : (T.erase x).card = 1) : (x ∉ T ∧ T.card = 1) ∨ (x ∈ T ∧ T.card = 2) := by
  by_cases hx : x ∈ T
  · have hpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨x, hx⟩
    rw [Finset.card_erase_of_mem hx] at h
    exact Or.inr ⟨hx, by omega⟩
  · rw [Finset.erase_eq_of_notMem hx] at h
    exact Or.inl ⟨hx, h⟩

/-- $K_4$ on `Fin 4` is not `2`-conflict-free edge-colorable. -/
theorem not_isConflictFreeEdgeColorable_top_fin_four_two :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsConflictFreeEdgeColorable 2 := by
  rintro ⟨φ, hφ⟩
  let g : Fin 6 → Fin 2 := fun j ↦ φ (k4Edge j)
  let S : Fin 2 → Finset (Fin 6) := fun c ↦ Finset.univ.filter fun j ↦ g j = c
  have hpart : S 0 ∪ S 1 = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, S]
    have hv := (g j).isLt
    omega
  have hdisj : Disjoint (S 0) (S 1) := by
    rw [Finset.disjoint_left]
    intro j hj0 hj1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj0 hj1
    exact Fin.zero_ne_one (hj0.symm.trans hj1)
  have hsum : (S 0).card + (S 1).card = 6 := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hpart] at hu
    simpa using hu.symm
  have hnbhd : ∀ i : Fin 6,
      ((k4Opp i ∉ S 0 ∧ (S 0).card = 1) ∨ (k4Opp i ∈ S 0 ∧ (S 0).card = 2)) ∨
        ((k4Opp i ∉ S 1 ∧ (S 1).card = 1) ∨ (k4Opp i ∈ S 1 ∧ (S 1).card = 2)) := fun i ↦ by
    obtain ⟨c, e₀, ⟨he₀_mem, he₀_col⟩, huniq⟩ := hφ (k4Edge i)
    obtain ⟨j₀, rfl⟩ := k4Edge_surjective e₀
    have hc_card : ((S c).erase (k4Opp i)).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨j₀, Finset.ext fun j ↦ ?_⟩
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, S, g]
      refine ⟨fun ⟨hne, hjcol⟩ ↦ k4Edge_injective (huniq (k4Edge j)
        ⟨(mem_closedEdgeNeighborSet_k4Edge_iff i j).mpr hne, hjcol⟩), fun hjeq ↦ ?_⟩
      rw [hjeq]
      exact ⟨(mem_closedEdgeNeighborSet_k4Edge_iff i j₀).mp he₀_mem, he₀_col⟩
    fin_cases c
    · exact Or.inl (card_erase_eq_one_cases hc_card)
    · exact Or.inr (card_erase_eq_one_cases hc_card)
  rcases hnbhd 0 with (⟨_, ha1⟩ | ⟨_, ha2⟩) | (⟨_, hb1⟩ | ⟨_, hb2⟩)
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp ha1
    have hj₀_mem : j₀ ∈ S 0 := hj₀ ▸ Finset.mem_singleton_self j₀
    rcases hnbhd (k4Opp j₀) with (⟨hnot, _⟩ | ⟨_, ha2⟩) | (⟨_, hb1⟩ | ⟨_, hb2⟩)
    · rw [k4Opp_involutive] at hnot; exact hnot hj₀_mem
    · omega
    · omega
    · omega
  · have hall : S 0 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦ by
      rcases hnbhd (k4Opp j) with (⟨_, ha1⟩ | ⟨hmem, _⟩) | (⟨_, hb1⟩ | ⟨_, hb2⟩)
      · omega
      · rwa [k4Opp_involutive] at hmem
      · omega
      · omega
    rw [hall] at ha2; revert ha2; decide
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hb1
    have hj₀_mem : j₀ ∈ S 1 := hj₀ ▸ Finset.mem_singleton_self j₀
    rcases hnbhd (k4Opp j₀) with (⟨_, ha1⟩ | ⟨_, ha2⟩) | (⟨hnot, _⟩ | ⟨_, hb2⟩)
    · omega
    · omega
    · rw [k4Opp_involutive] at hnot; exact hnot hj₀_mem
    · omega
  · have hall : S 1 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦ by
      rcases hnbhd (k4Opp j) with (⟨_, ha1⟩ | ⟨_, ha2⟩) | (⟨_, hb1⟩ | ⟨hmem, _⟩)
      · omega
      · omega
      · omega
      · rwa [k4Opp_involutive] at hmem
    rw [hall] at hb2; revert hb2; decide

/-- $K_4$ on `Fin 4` is `3`-conflict-free edge-colorable. -/
theorem isConflictFreeEdgeColorable_top_fin_four_three :
    (⊤ : SimpleGraph (Fin 4)).IsConflictFreeEdgeColorable 3 := by
  have h := isConflictFreeEdgeColorable_top_clog (n := 4) (by omega)
  rwa [show Nat.clog 2 (4 - 1) + 1 = 3 by decide] at h

/-- Exact evaluation $\chi'_{\mathrm{CF}}(K_4) = 3$, demonstrating tightness of the logarithmic
upper bound $\lceil \log_2(n - 1) \rceil + 1$ at $n = 4$. -/
theorem conflictFreeChromaticIndex_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).conflictFreeChromaticIndex = 3 := by
  rw [show (3 : ℕ∞) = ((2 + 1 : ℕ) : ℕ∞) by rfl, conflictFreeChromaticIndex_eq_succ_iff]
  exact ⟨isConflictFreeEdgeColorable_top_fin_four_three,
    not_isConflictFreeEdgeColorable_top_fin_four_two⟩

/-- $K_4$ on `Fin 4` is `2`-subgraph-conflict-free edge-colorable. -/
theorem isSubgraphConflictFreeEdgeColorable_top_fin_four_two :
    (⊤ : SimpleGraph (Fin 4)).IsSubgraphConflictFreeEdgeColorable 2 := by
  have h := isSubgraphConflictFreeEdgeColorable_top_clog (n := 4) (by omega)
  rwa [show Nat.clog 2 (4 - 1) = 2 by decide] at h

/-- $K_4$ on `Fin 4` is not `1`-subgraph-conflict-free edge-colorable. -/
theorem not_isSubgraphConflictFreeEdgeColorable_top_fin_four_one :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsSubgraphConflictFreeEdgeColorable 1 :=
  fun h1 ↦ not_isConflictFreeEdgeColorable_top_fin_four_two h1.isConflictFreeEdgeColorable_succ

/-- Exact evaluation $\chi'_{\mathrm{sCF}}(K_4) = 2$. -/
theorem subgraphConflictFreeChromaticIndex_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).subgraphConflictFreeChromaticIndex = 2 := by
  rw [show (2 : ℕ∞) = ((1 + 1 : ℕ) : ℕ∞) by rfl, subgraphConflictFreeChromaticIndex_eq_succ_iff]
  exact ⟨isSubgraphConflictFreeEdgeColorable_top_fin_four_two,
    not_isSubgraphConflictFreeEdgeColorable_top_fin_four_one⟩

end ConcreteWitnesses

end SimpleGraph
