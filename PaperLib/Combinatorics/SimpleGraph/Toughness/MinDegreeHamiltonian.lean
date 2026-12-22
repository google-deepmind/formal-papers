module

public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.SimpleGraph.Toughness.ChvatalErdos
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.SimpleGraph.Toughness.MinCompAttachment
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum-Degree Hamiltonicity Criteria for Tough Graphs

This module develops the interaction between graph toughness `SimpleGraph.IsTough` and minimum
degree `SimpleGraph.minDegree` in sufficient conditions for Hamiltonicity:

1. **Structural properties and base cases**: any `t`-tough graph (`t > 0`) satisfying
   `|V| / (t + 1) - 1 < G.minDegree` is automatically `1`-tough (and `2`-vertex-connected when
   `3 ≤ |V|`); the Hamiltonicity conclusion holds directly when `0 < t ≤ 1` and `|V|` is even
   (via Dirac's theorem), as well as for all `t > 0` when `3 ≤ |V| ≤ 4`.
2. **Hypothesis-sharpness counterexamples**: `K_{m, m + 1}` (`m ≥ 1`) attains exact equality
   `|V| / (t + 1) - 1 = G.minDegree` at `t = m / (m + 1) > 0` without being Hamiltonian (and for
   `m ≥ 2` violates Hamiltonicity at `t = 1` when `IsTough 1` is omitted), `chvatalSevenGraph`
   shows integer degree sharpness at `t = 1`, and `K₂` (`⊤` on `Fin 2`) shows sharpness of
   `3 ≤ |V|` for all `t > 0`.
3. **Bauer–Broersma–van den Heuvel–Veldman theorem (1995)** and its contrapositive minimum-degree
   and vertex-count bounds, proved via longest-cycle minimum-component analysis, block-cut
   end-block decomposition, Dirac's `(u, v)`-path theorem with exceptional vertices, and toughness
   prefix-cutset lower bounds.

## Main declarations

* `SimpleGraph.isTough_one_of_isTough_of_div_sub_one_lt_minDegree`,
  `SimpleGraph.isVertexConnected_two_of_isTough_of_div_sub_one_lt_minDegree`: automatic
  `1`-toughness and `2`-connectivity under `|V| / (t + 1) - 1 < G.minDegree`.
* `SimpleGraph.isHamiltonian_of_div_sub_one_lt_minDegree_of_le_one_of_even`,
  `SimpleGraph.isHamiltonian_of_isTough_of_div_sub_one_lt_minDegree_of_card_le_four`:
  even-order (`0 < t ≤ 1`) and small-order (`3 ≤ |V| ≤ 4`) base cases.
* `SimpleGraph.minDegree_completeBipartiteGraph_succ`,
  `SimpleGraph.div_sub_one_eq_minDegree_completeBipartiteGraph_succ`,
  `SimpleGraph.div_two_sub_one_lt_minDegree_completeBipartiteGraph_succ`,
  `SimpleGraph.minDegree_chvatalSevenGraph`, `SimpleGraph.not_isHamiltonian_top_fin_two`:
  sharpness witnesses across all hypotheses.
* `SimpleGraph.isHamiltonian_of_isTough_of_div_sub_one_lt_minDegree`: the
  Bauer–Broersma–van den Heuvel–Veldman minimum-degree Hamiltonicity theorem (1995).
* `SimpleGraph.minDegree_le_div_sub_one_of_isTough_of_not_isHamiltonian`,
  `SimpleGraph.mul_minDegree_add_one_le_card_of_isTough_of_not_isHamiltonian`,
  `SimpleGraph.isHamiltonian_of_isTough_nat_of_card_lt_mul_minDegree_add_one`: contrapositive
  degree/order bounds and natural-number toughness specialization.

## References

* Lingjuan Shi, Songling Shan, *A note on hamiltonian cycles in $4$-tough $(P_2\cup kP_1)$-free
  graphs*, arXiv:2202.06192 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Automatic `1`-Toughness and Base Cases -/

section BaseCases

/-- **Automatic `1`-toughness**: any `t`-tough finite simple graph (`t > 0`) satisfying
`|V| / (t + 1) - 1 < G.minDegree` is automatically `1`-tough. -/
theorem isTough_one_of_isTough_of_div_sub_one_lt_minDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℝ} (ht : 0 < t) (htough : G.IsTough t)
    (hdeg : (Fintype.card V : ℝ) / (t + 1) - 1 < (G.minDegree : ℝ)) :
    G.IsTough 1 := by
  classical
  rw [isTough_iff] at htough ⊢
  intro S hc
  rw [one_mul]
  let c := Nat.card (G.induce Sᶜ).ConnectedComponent
  let s := S.ncard
  let n := Fintype.card V
  change (c : ℝ) ≤ (s : ℝ)
  by_contra hlt
  have hs_lt_c : s < c := by exact_mod_cast not_le.mp hlt
  have htc : t * (c : ℝ) ≤ (s : ℝ) := htough S hc
  have hn_eq : s + Fintype.card ↑Sᶜ = n := by
    have h1 := Set.ncard_add_ncard_compl S
    rwa [Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq Sᶜ, Nat.card_eq_fintype_card] at h1
  let fib : (G.induce Sᶜ).ConnectedComponent → Finset ↑Sᶜ := fun K ↦
    univ.filter fun x : ↑Sᶜ ↦ (G.induce Sᶜ).connectedComponentMk x = K
  have hfib_sum : ∑ K, (fib K).card = Fintype.card ↑Sᶜ := by
    have hcard : (univ : Finset ↑Sᶜ).card = ∑ K ∈ univ, (fib K).card :=
      card_eq_sum_card_fiberwise fun x _ ↦ mem_univ ((G.induce Sᶜ).connectedComponentMk x)
    exact hcard.symm
  have hc_fintype : Fintype.card (G.induce Sᶜ).ConnectedComponent = c :=
    (Nat.card_eq_fintype_card).symm
  have hfib_pos : ∀ K, 1 ≤ (fib K).card := fun K ↦ by
    obtain ⟨u, rfl⟩ := K.exists_rep
    exact Finset.card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, rfl⟩⟩
  have hcomp_deg : ∀ K, G.minDegree + 1 ≤ (fib K).card + s := fun K ↦ by
    obtain ⟨u, huK⟩ := K.exists_rep
    let KC : Finset V := (fib K).map ⟨Subtype.val, Subtype.val_injective⟩
    have hKC_card : KC.card = (fib K).card := card_map _
    have hu_mem : u.val ∈ KC := mem_map.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, huK⟩, rfl⟩
    have hsub : G.neighborFinset u.val ⊆ (KC.erase u.val) ∪ S.toFinset := fun w hw ↦ by
      rw [mem_neighborFinset] at hw
      by_cases hwS : w ∈ S
      · exact mem_union_right _ (Set.mem_toFinset.mpr hwS)
      · refine mem_union_left _ (mem_erase.mpr ⟨hw.ne', mem_map.mpr ⟨⟨w, hwS⟩, ?_, rfl⟩⟩)
        exact mem_filter.mpr ⟨mem_univ _,
          (ConnectedComponent.connectedComponentMk_eq_of_adj
            (show (G.induce Sᶜ).Adj ⟨w, hwS⟩ u from hw.symm)).trans huK⟩
    have hdeg_le : G.degree u.val ≤ (KC.erase u.val).card + S.toFinset.card :=
      (card_le_card hsub).trans (card_union_le _ _)
    have herase : (KC.erase u.val).card + 1 = (fib K).card :=
      (card_erase_add_one hu_mem).trans hKC_card
    have hmin : G.minDegree ≤ G.degree u.val := G.minDegree_le_degree u.val
    have hS_card : S.toFinset.card = s := by
      simpa [s, Set.coe_toFinset] using (Set.ncard_coe_finset S.toFinset).symm
    rw [hS_card] at hdeg_le
    omega
  have hc_le_compl : c ≤ Fintype.card ↑Sᶜ := by
    calc c = ∑ _K : (G.induce Sᶜ).ConnectedComponent, 1 := by simp [hc_fintype]
      _ ≤ ∑ K, (fib K).card := Finset.sum_le_sum fun K _ ↦ hfib_pos K
      _ = Fintype.card ↑Sᶜ := hfib_sum
  have hdeg_sum : c * (G.minDegree + 1) ≤ Fintype.card ↑Sᶜ + c * s := by
    calc c * (G.minDegree + 1)
        = ∑ _K : (G.induce Sᶜ).ConnectedComponent, (G.minDegree + 1) := by simp [hc_fintype]
      _ ≤ ∑ K, ((fib K).card + s) := Finset.sum_le_sum fun K _ ↦ hcomp_deg K
      _ = (∑ K, (fib K).card) + c * s := by simp [Finset.sum_add_distrib, hc_fintype]
      _ = Fintype.card ↑Sᶜ + c * s := by rw [hfib_sum]
  have hn_lt : (n : ℝ) < (t + 1) * ((G.minDegree : ℝ) + 1) := by
    have ht1 : 0 < t + 1 := by linarith
    have h1 : (n : ℝ) / (t + 1) < (G.minDegree : ℝ) + 1 := by dsimp [n]; linarith
    rwa [div_lt_iff₀ ht1, mul_comm] at h1
  have hcn_lt : (c : ℝ) * (n : ℝ) < ((s : ℝ) + (c : ℝ)) * ((G.minDegree : ℝ) + 1) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
    have hmul : (c : ℝ) * (n : ℝ) < (c : ℝ) * ((t + 1) * ((G.minDegree : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left hn_lt hc_pos
    have hle : (c : ℝ) * (t + 1) ≤ (s : ℝ) + (c : ℝ) := by linarith
    exact hmul.trans_le (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (by positivity))
  have hdeg_real :
      (c : ℝ) * ((G.minDegree : ℝ) + 1) ≤ ((n : ℝ) - (s : ℝ)) + (c : ℝ) * (s : ℝ) := by
    have hnat : c * (G.minDegree + 1) + s ≤ n + c * s := by omega
    have hr : ((c * (G.minDegree + 1) + s : ℕ) : ℝ) ≤ ((n + c * s : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr; linarith
  have hn_ge_sc : (s : ℝ) + (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show s + c ≤ n by omega)
  have hs_le_cm1 : (s : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hs_lt_c
  have hc_ge2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hquad1 :
      (c : ℝ) * ((c : ℝ) * (n : ℝ)) <
        ((s : ℝ) + (c : ℝ)) * (((n : ℝ) - (s : ℝ)) + (c : ℝ) * (s : ℝ)) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
    have hsc_pos : (0 : ℝ) < (s : ℝ) + (c : ℝ) := by positivity
    calc (c : ℝ) * ((c : ℝ) * (n : ℝ))
        < (c : ℝ) * (((s : ℝ) + (c : ℝ)) * ((G.minDegree : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hcn_lt hc_pos
      _ = ((s : ℝ) + (c : ℝ)) * ((c : ℝ) * ((G.minDegree : ℝ) + 1)) := by ring
      _ ≤ ((s : ℝ) + (c : ℝ)) * (((n : ℝ) - (s : ℝ)) + (c : ℝ) * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hdeg_real hsc_pos.le
  have hquad2 :
      ((c : ℝ) ^ 2 - (c : ℝ) - (s : ℝ)) * (n : ℝ) <
        ((s : ℝ) + (c : ℝ)) * (((c : ℝ) - 1) * (s : ℝ)) := by
    linarith [show ((c : ℝ) ^ 2 - (c : ℝ) - (s : ℝ)) * (n : ℝ) =
        (c : ℝ) * ((c : ℝ) * (n : ℝ)) - ((s : ℝ) + (c : ℝ)) * (n : ℝ) by ring,
      show ((s : ℝ) + (c : ℝ)) * (((n : ℝ) - (s : ℝ)) + (c : ℝ) * (s : ℝ)) =
        ((s : ℝ) + (c : ℝ)) * (n : ℝ) + ((s : ℝ) + (c : ℝ)) * (((c : ℝ) - 1) * (s : ℝ)) by ring]
  have hcoeff_nonneg : 0 ≤ (c : ℝ) ^ 2 - (c : ℝ) - (s : ℝ) := by nlinarith
  have hbound_n :
      ((c : ℝ) ^ 2 - (c : ℝ) - (s : ℝ)) * ((s : ℝ) + (c : ℝ)) ≤
        ((c : ℝ) ^ 2 - (c : ℝ) - (s : ℝ)) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hn_ge_sc hcoeff_nonneg
  have hlt_prod :
      ((s : ℝ) + (c : ℝ)) * ((c : ℝ) ^ 2 - (c : ℝ) - (s : ℝ)) <
        ((s : ℝ) + (c : ℝ)) * (((c : ℝ) - 1) * (s : ℝ)) := by
    linarith [show ((s : ℝ) + (c : ℝ)) * ((c : ℝ) ^ 2 - (c : ℝ) - (s : ℝ)) =
      ((c : ℝ) ^ 2 - (c : ℝ) - (s : ℝ)) * ((s : ℝ) + (c : ℝ)) by ring]
  have hcancel :
      (c : ℝ) ^ 2 - (c : ℝ) - (s : ℝ) < ((c : ℝ) - 1) * (s : ℝ) :=
    lt_of_mul_lt_mul_left hlt_prod (by positivity)
  nlinarith

/-- Any `t`-tough graph (`t > 0`) on `3 ≤ |V|` vertices with `|V| / (t + 1) - 1 < G.minDegree` is
`2`-vertex-connected. -/
theorem isVertexConnected_two_of_isTough_of_div_sub_one_lt_minDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℝ} (ht : 0 < t) (hn : 3 ≤ Fintype.card V) (htough : G.IsTough t)
    (hdeg : (Fintype.card V : ℝ) / (t + 1) - 1 < (G.minDegree : ℝ)) :
    G.IsVertexConnected 2 := by
  by_cases htop : G = ⊤
  · subst htop
    rw [isVertexConnected_top_iff, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card]
    exact_mod_cast hn
  · have h1 : G.IsTough (1 : ℕ) := by
      simpa using isTough_one_of_isTough_of_div_sub_one_lt_minDegree ht htough hdeg
    simpa using h1.isVertexConnected_two_mul htop

/-- **Even-order base case (`0 < t ≤ 1`)**: when `0 < t ≤ 1` and `|V| ≥ 3` is even, the degree
condition `|V| / (t + 1) - 1 < G.minDegree` implies `|V| ≤ 2 * G.minDegree`, so `G` is Hamiltonian
by Dirac's theorem. -/
theorem isHamiltonian_of_div_sub_one_lt_minDegree_of_le_one_of_even
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hn : 3 ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (hdeg : (Fintype.card V : ℝ) / (t + 1) - 1 < (G.minDegree : ℝ)) :
    G.IsHamiltonian := by
  obtain ⟨m, hm⟩ := heven
  have hdiv : (m : ℝ) ≤ (Fintype.card V : ℝ) / (t + 1) := by
    rw [le_div_iff₀ (by linarith), hm]
    push_cast
    nlinarith
  have hlt_deg : (m : ℝ) - 1 < (G.minDegree : ℝ) := by linarith
  have hm_le : m ≤ G.minDegree := by
    have hlt_nat : m < G.minDegree + 1 := by
      exact_mod_cast (by linarith : (m : ℝ) < G.minDegree + 1)
    omega
  exact isHamiltonian_of_dirac hn fun v ↦ by
    have := G.minDegree_le_degree v
    omega

/-- **Small-order base case (`3 ≤ |V| ≤ 4`)**: for any `t > 0` and `3 ≤ |V| ≤ 4`, every `t`-tough
graph satisfying `|V| / (t + 1) - 1 < G.minDegree` is Hamiltonian (an elementary direct proof via
Dirac's theorem; also subsumed by `isHamiltonian_of_isTough_of_div_sub_one_lt_minDegree`). -/
theorem isHamiltonian_of_isTough_of_div_sub_one_lt_minDegree_of_card_le_four
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℝ} (ht : 0 < t) (hn3 : 3 ≤ Fintype.card V) (hn4 : Fintype.card V ≤ 4)
    (htough : G.IsTough t) (hdeg : (Fintype.card V : ℝ) / (t + 1) - 1 < (G.minDegree : ℝ)) :
    G.IsHamiltonian := by
  have hconn2 := isVertexConnected_two_of_isTough_of_div_sub_one_lt_minDegree ht hn3 htough hdeg
  refine isHamiltonian_of_dirac hn3 fun v ↦ ?_
  have hdeg2 : 2 ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    by_contra hlt
    have hs : (G.neighborSet v).encard < 2 := by
      rw [← Set.coe_ncard_eq_encard]
      exact_mod_cast not_le.mp hlt
    have hpre := (isVertexConnected_iff.mp hconn2).2 hs
    have hv_compl : v ∈ (G.neighborSet v)ᶜ := fun h ↦ G.loopless.irrefl v h
    have hex_w : ∃ w : V, w ≠ v ∧ w ∉ G.neighborSet v := by
      have hcard_nb : (G.neighborSet v).ncard ≤ 1 := by omega
      have hcard_ins : (insert v (G.neighborSet v)).ncard ≤ 2 :=
        (Set.ncard_insert_le v _).trans (by omega)
      have hne_univ : insert v (G.neighborSet v) ≠ Set.univ := fun heq ↦ by
        rw [heq, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard_ins; omega
      obtain ⟨w, hw⟩ := Set.nonempty_compl.mpr hne_univ
      rw [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hw
      exact ⟨w, hw.1, hw.2⟩
    obtain ⟨w, hw_ne, hw_compl⟩ := hex_w
    obtain ⟨p⟩ := hpre ⟨v, hv_compl⟩ ⟨w, hw_compl⟩
    cases p with
    | nil => exact hw_ne rfl
    | @cons _ z _ hadj _ => exact z.property hadj
  omega

end BaseCases

/-! ### 2. Hypothesis-Sharpness Witnesses -/

section SharpnessWitnesses

/-- For every `m : ℕ`, the unbalanced complete bipartite graph `K_{m, m + 1}` has minimum degree
equal to `m`. -/
theorem minDegree_completeBipartiteGraph_succ (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin (m + 1))).Adj] :
    (completeBipartiteGraph (Fin m) (Fin (m + 1))).minDegree = m := by
  let G := completeBipartiteGraph (Fin m) (Fin (m + 1))
  have hdeg_inl : ∀ i : Fin m, G.degree (Sum.inl i) = m + 1 := fun i ↦ by
    rw [← card_neighborFinset_eq_degree]
    have heq : G.neighborFinset (Sum.inl i) = univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x <;> simp [G]
    rw [heq, card_map, card_fin]
  have hdeg_inr : ∀ j : Fin (m + 1), G.degree (Sum.inr j) = m := fun j ↦ by
    rw [← card_neighborFinset_eq_degree]
    have heq : G.neighborFinset (Sum.inr j) = univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; cases x <;> simp [G]
    rw [heq, card_map, card_fin]
  refine le_antisymm ?_ ?_
  · have hle := G.minDegree_le_degree (Sum.inr 0)
    rwa [hdeg_inr 0] at hle
  · have : Nonempty (Fin m ⊕ Fin (m + 1)) := ⟨Sum.inr 0⟩
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    rcases v with i | j
    · rw [hdeg_inl i]; omega
    · rw [hdeg_inr j]

/-- **Sharpness of strict `<` in the degree threshold**: for every `1 ≤ m`, `K_{m, m + 1}` on
`2 * m + 1 ≥ 3` vertices is `(m / (m + 1))`-tough, attains exact equality
`|V| / (t + 1) - 1 = G.minDegree` at `t = m / (m + 1) > 0`, and is not Hamiltonian. -/
theorem div_sub_one_eq_minDegree_completeBipartiteGraph_succ (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin (m + 1))).Adj] (hm : 1 ≤ m) :
    0 < (m : ℝ) / ((m : ℝ) + 1) ∧
      3 ≤ Fintype.card (Fin m ⊕ Fin (m + 1)) ∧
      (completeBipartiteGraph (Fin m) (Fin (m + 1))).IsTough ((m : ℝ) / ((m : ℝ) + 1)) ∧
      (Fintype.card (Fin m ⊕ Fin (m + 1)) : ℝ) / (((m : ℝ) / ((m : ℝ) + 1)) + 1) - 1 =
        ((completeBipartiteGraph (Fin m) (Fin (m + 1))).minDegree : ℝ) ∧
      ¬ (completeBipartiteGraph (Fin m) (Fin (m + 1))).IsHamiltonian := by
  refine ⟨by positivity, ?_, isTough_div_completeBipartiteGraph_succ m, ?_,
    not_isHamiltonian_completeBipartiteGraph_succ hm⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  · rw [minDegree_completeBipartiteGraph_succ m, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2m1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    push_cast
    field_simp
    ring

/-- **Sharpness of the `IsTough t` hypothesis**: for every `2 ≤ m`, `K_{m, m + 1}` satisfies
`3 ≤ |V|` and `|V| / (1 + 1) - 1 < G.minDegree` at `t = 1 > 0`, yet is neither `1`-tough nor
Hamiltonian. -/
theorem div_two_sub_one_lt_minDegree_completeBipartiteGraph_succ (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin (m + 1))).Adj] (hm : 2 ≤ m) :
    3 ≤ Fintype.card (Fin m ⊕ Fin (m + 1)) ∧
      (Fintype.card (Fin m ⊕ Fin (m + 1)) : ℝ) / ((1 : ℝ) + 1) - 1 <
        ((completeBipartiteGraph (Fin m) (Fin (m + 1))).minDegree : ℝ) ∧
      ¬ (completeBipartiteGraph (Fin m) (Fin (m + 1))).IsTough 1 ∧
      ¬ (completeBipartiteGraph (Fin m) (Fin (m + 1))).IsHamiltonian := by
  have hm1 : 1 ≤ m := by omega
  refine ⟨?_, ?_, not_isTough_one_completeBipartiteGraph_succ hm1,
    not_isHamiltonian_completeBipartiteGraph_succ hm1⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  · rw [minDegree_completeBipartiteGraph_succ m, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    push_cast; linarith

/-- **Integer degree sharpness at `t = 1`**: Chvátal's seven-vertex `1`-tough non-Hamiltonian graph
has minimum degree `2` (one integer unit below `⌈7 / (1 + 1) - 1⌉ = 3`). -/
theorem minDegree_chvatalSevenGraph : chvatalSevenGraph.minDegree = 2 := by
  have hdeg3 : chvatalSevenGraph.degree 3 = 2 := by
    rw [← card_neighborFinset_eq_degree]
    have heq : chvatalSevenGraph.neighborFinset 3 = ({0, 6} : Finset (Fin 7)) := by
      ext x; fin_cases x <;> simp [mem_neighborFinset]
    rw [heq]; decide
  refine le_antisymm ?_ ?_
  · have hle := chvatalSevenGraph.minDegree_le_degree 3
    rwa [hdeg3] at hle
  · obtain ⟨v, hv⟩ := chvatalSevenGraph.exists_minimal_degree_vertex
    rw [hv]
    have hge2 : ∀ u : Fin 7, 2 ≤ chvatalSevenGraph.degree u := fun u ↦ by
      rw [← card_neighborFinset_eq_degree]
      fin_cases u
      · exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 7)).card).trans (card_le_card fun x hx ↦ by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [mem_neighborFinset])
      · exact (by decide : 2 ≤ ({0, 2} : Finset (Fin 7)).card).trans (card_le_card fun x hx ↦ by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [mem_neighborFinset])
      · exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 7)).card).trans (card_le_card fun x hx ↦ by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [mem_neighborFinset])
      · exact (by decide : 2 ≤ ({0, 6} : Finset (Fin 7)).card).trans (card_le_card fun x hx ↦ by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [mem_neighborFinset])
      · exact (by decide : 2 ≤ ({1, 6} : Finset (Fin 7)).card).trans (card_le_card fun x hx ↦ by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [mem_neighborFinset])
      · exact (by decide : 2 ≤ ({2, 6} : Finset (Fin 7)).card).trans (card_le_card fun x hx ↦ by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [mem_neighborFinset])
      · exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 7)).card).trans (card_le_card fun x hx ↦ by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [mem_neighborFinset])
    exact hge2 v

/-- **Sharpness of `3 ≤ |V|`**: the complete graph `⊤` on `Fin 2` is `t`-tough and satisfies
`|V| / (t + 1) - 1 < minDegree` for every `t > 0`, yet is not Hamiltonian. -/
theorem not_isHamiltonian_top_fin_two {t : ℝ} (ht : 0 < t) :
    (⊤ : SimpleGraph (Fin 2)).IsTough t ∧
      (Fintype.card (Fin 2) : ℝ) / (t + 1) - 1 < ((⊤ : SimpleGraph (Fin 2)).minDegree : ℝ) ∧
      ¬ (⊤ : SimpleGraph (Fin 2)).IsHamiltonian := by
  have hmin : (⊤ : SimpleGraph (Fin 2)).minDegree = 1 := by decide
  refine ⟨isTough_top t, ?_, fun hH ↦ ?_⟩
  · rw [Fintype.card_fin, hmin]
    have hlt : (2 : ℝ) / (t + 1) < 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    push_cast; linarith
  · obtain ⟨_, p, hp⟩ := hH (by decide)
    have hlen := hp.isCycle.three_le_length
    have heq := hp.length_eq
    rw [Fintype.card_fin] at heq; omega

end SharpnessWitnesses

/-! ### 3. The Bauer–Broersma–van den Heuvel–Veldman Theorem and Corollaries -/

/-- **Bauer–Broersma–van den Heuvel–Veldman theorem** (D. Bauer, H. J. Broersma,
J. van den Heuvel, and H. J. Veldman, *Long cycles in graphs with prescribed toughness and minimum
degree*, Discrete Math. 141(1–3) (1995), 1–10): every `t`-tough finite simple graph (`0 < t`) on
`3 ≤ Fintype.card V` vertices with `(Fintype.card V : ℝ) / (t + 1) - 1 < (G.minDegree : ℝ)` is
Hamiltonian. -/
theorem isHamiltonian_of_isTough_of_div_sub_one_lt_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℝ} (ht : 0 < t) (hn : 3 ≤ Fintype.card V) (htough : G.IsTough t)
    (hdeg : (Fintype.card V : ℝ) / (t + 1) - 1 < (G.minDegree : ℝ)) :
    G.IsHamiltonian := by
  have htough1 : G.IsTough 1 := isTough_one_of_isTough_of_div_sub_one_lt_minDegree ht htough hdeg
  let t' : ℝ := max t 1
  have ht1 : 1 ≤ t' := le_max_right t 1
  have htough' : G.IsTough t' := by
    by_cases hle : t ≤ 1
    · simpa [t', max_eq_right hle] using htough1
    · simpa [t', max_eq_left (le_of_not_ge hle)] using htough
  have hdeg' : (Fintype.card V : ℝ) / (t' + 1) - 1 < (G.minDegree : ℝ) := by
    have hdiv : (Fintype.card V : ℝ) / (t' + 1) ≤ (Fintype.card V : ℝ) / (t + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith)
        (by linarith [le_max_left t 1])
    linarith
  exact isHamiltonian_of_one_le_isTough_of_div_sub_one_lt_minDegree ht1 hn htough' hdeg'

/-- **Contrapositive minimum-degree upper bound**: if `G` is a `t`-tough (`0 < t`) non-Hamiltonian
graph on `3 ≤ Fintype.card V` vertices, then `(G.minDegree : ℝ) ≤ |V| / (t + 1) - 1`. -/
theorem minDegree_le_div_sub_one_of_isTough_of_not_isHamiltonian
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℝ} (ht : 0 < t) (hn : 3 ≤ Fintype.card V) (htough : G.IsTough t)
    (hnot : ¬ G.IsHamiltonian) :
    (G.minDegree : ℝ) ≤ (Fintype.card V : ℝ) / (t + 1) - 1 := by
  by_contra hlt
  exact hnot (isHamiltonian_of_isTough_of_div_sub_one_lt_minDegree ht hn htough (not_le.mp hlt))

/-- **Contrapositive vertex-count lower bound**: if `G` is a `t`-tough (`0 < t`) non-Hamiltonian
graph on `3 ≤ Fintype.card V` vertices, then `(t + 1) * (G.minDegree + 1) ≤ |V|`. -/
theorem mul_minDegree_add_one_le_card_of_isTough_of_not_isHamiltonian
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℝ} (ht : 0 < t) (hn : 3 ≤ Fintype.card V) (htough : G.IsTough t)
    (hnot : ¬ G.IsHamiltonian) :
    (t + 1) * ((G.minDegree : ℝ) + 1) ≤ (Fintype.card V : ℝ) := by
  have hle := minDegree_le_div_sub_one_of_isTough_of_not_isHamiltonian ht hn htough hnot
  have h1 : (G.minDegree : ℝ) + 1 ≤ (Fintype.card V : ℝ) / (t + 1) := by linarith
  rwa [le_div_iff₀ (by linarith), mul_comm] at h1

/-- **Natural-number toughness specialization**: for `1 ≤ k`, any `k`-tough graph on
`3 ≤ Fintype.card V` vertices with `Fintype.card V < (k + 1) * (G.minDegree + 1)` is
Hamiltonian. -/
theorem isHamiltonian_of_isTough_nat_of_card_lt_mul_minDegree_add_one
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ Fintype.card V) (htough : G.IsTough k)
    (hcard : Fintype.card V < (k + 1) * (G.minDegree + 1)) :
    G.IsHamiltonian := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine isHamiltonian_of_isTough_of_div_sub_one_lt_minDegree hk_pos hn htough ?_
  have hreal : (Fintype.card V : ℝ) < ((k : ℝ) + 1) * ((G.minDegree : ℝ) + 1) := by
    exact_mod_cast hcard
  have hdiv : (Fintype.card V : ℝ) / ((k : ℝ) + 1) < (G.minDegree : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact hreal
  linarith

end SimpleGraph
