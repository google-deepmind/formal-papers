module

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.CommonNeighborhood
import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.IndependentTuples

/-!
# Host-Induced Bounded-Degree Bipartite Graphs

This module formalizes the Fox–Nenadov–Pham host-induced embedding theorem for bipartite graphs of
one-sided bounded maximum degree inside locally sparse host graphs: if `H` is a finite bipartite
graph whose left part has maximum degree at most `d ≥ 1`, then for every `c > 0` there exists
`C > 0` such that every nonempty finite `(c, t)`-locally sparse host `Γ` (`t > 0`) and spanning
subgraph `G ≤ Γ` with `#G.edgeFinset ≥ C * t ^ (1 / d) * (Fintype.card V) ^ (2 - 1 / d)`
contains a copy of `H` in `G` that is induced in `Γ`
(`SimpleGraph.exists_hasHostInducedCopy_of_coloring_degree_le`,
`SimpleGraph.exists_hasHostInducedCopy_of_isBipartiteWith_degree_le`).

## Main declarations

- `SimpleGraph.exists_hasHostInducedCopy_of_coloring_degree_le`
- `SimpleGraph.exists_hasHostInducedCopy_of_isBipartiteWith_degree_le`

## References

* Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, Shumin Sun, *Induced even cycles in locally
  sparse graphs*, arXiv:2411.12659 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

universe u v

namespace SimpleGraph

private lemma mul_rpow_inv_two_sub_inv_pow {C t n : ℝ} (ht : 0 ≤ t) (hn : 0 ≤ n)
    {d : ℕ} (hd : 1 ≤ d) :
    (C * t ^ (1 / (d : ℝ)) * n ^ (2 - 1 / (d : ℝ))) ^ d =
      C ^ d * t * n ^ (2 * d - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_pow : (t ^ (1 / (d : ℝ))) ^ d = t := by
    rw [← Real.rpow_mul_natCast ht, one_div, inv_mul_cancel₀ hd0, Real.rpow_one]
  have hn_pow : (n ^ (2 - 1 / (d : ℝ))) ^ d = n ^ (2 * d - 1) := by
    rw [← Real.rpow_mul_natCast hn]
    have hexp : (2 - 1 / (d : ℝ)) * (d : ℝ) = ((2 * d - 1 : ℕ) : ℝ) := by
      have hsub : 1 ≤ 2 * d := by omega
      rw [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, sub_mul, one_div,
        inv_mul_cancel₀ hd0]
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, mul_pow, ht_pow, hn_pow]

private lemma exists_padded_bipartite_model {W : Type v} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hbip : ∃ col : H.Coloring Bool, ∀ w : W, col w = false → H.degree w ≤ d) :
    ∃ (a₀ b₀ : ℕ) (H₀ : SimpleGraph (Fin a₀ ⊕ Fin b₀)) (_ : DecidableRel H₀.Adj)
      (_ : H ↪g H₀),
      2 ≤ a₀ ∧ 2 ≤ b₀ ∧ d ≤ b₀ ∧
      (∀ i₁ i₂ : Fin a₀, ¬ H₀.Adj (.inl i₁) (.inl i₂)) ∧
      (∀ j₁ j₂ : Fin b₀, ¬ H₀.Adj (.inr j₁) (.inr j₂)) ∧
      (∀ i : Fin a₀, #(univ.filter fun j : Fin b₀ ↦ H₀.Adj (.inl i) (.inr j)) ≤ d) := by
  classical
  obtain ⟨col, hdeg⟩ := hbip
  let WA := {w : W // col w = false}
  let WB := {w : W // col w = true}
  let a₀ := Fintype.card WA + 2
  let b₀ := Fintype.card WB + max 2 d
  have heA : Fintype.card (WA ⊕ Fin 2) = a₀ := by simp [a₀]
  have heB : Fintype.card (WB ⊕ Fin (max 2 d)) = b₀ := by simp [b₀]
  let eA : WA ⊕ Fin 2 ≃ Fin a₀ := Fintype.equivFinOfCardEq heA
  let eB : WB ⊕ Fin (max 2 d) ≃ Fin b₀ := Fintype.equivFinOfCardEq heB
  let toSum : W → Fin a₀ ⊕ Fin b₀ := fun w ↦
    if h : col w = false then .inl (eA (.inl ⟨w, h⟩))
    else .inr (eB (.inl ⟨w, Bool.eq_true_of_not_eq_false h⟩))
  have htoSum_inj : Function.Injective toSum := by
    intro w₁ w₂ heq
    dsimp [toSum] at heq
    by_cases h₁ : col w₁ = false <;> by_cases h₂ : col w₂ = false
    · rw [dite_eq_left h₁, dite_eq_left h₂] at heq
      exact congrArg Subtype.val (Sum.inl.inj (eA.injective (Sum.inl.inj heq)))
    · rw [dite_eq_left h₁, dite_eq_right h₂] at heq
      exact nomatch heq
    · rw [dite_eq_right h₁, dite_eq_left h₂] at heq
      exact nomatch heq
    · rw [dite_eq_right h₁, dite_eq_right h₂] at heq
      exact congrArg Subtype.val (Sum.inl.inj (eB.injective (Sum.inr.inj heq)))
  let ι : W ↪ Fin a₀ ⊕ Fin b₀ := ⟨toSum, htoSum_inj⟩
  let H₀ : SimpleGraph (Fin a₀ ⊕ Fin b₀) := H.map ι
  let embH : H ↪g H₀ := ⟨ι, map_adj_apply⟩
  refine ⟨a₀, b₀, H₀, inferInstance, embH, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro i₁ i₂ hadj
    rcases (map_adj ι H _ _).mp hadj with ⟨w₁, w₂, hww, hw₁, hw₂⟩
    have hc₁ : col w₁ = false := by
      by_contra h
      simp [ι, toSum, h] at hw₁
    have hc₂ : col w₂ = false := by
      by_contra h
      simp [ι, toSum, h] at hw₂
    exact col.valid hww (hc₁.trans hc₂.symm)
  · intro j₁ j₂ hadj
    rcases (map_adj ι H _ _).mp hadj with ⟨w₁, w₂, hww, hw₁, hw₂⟩
    have hc₁ : col w₁ = true := by
      by_contra h
      have hf : col w₁ = false := Bool.eq_false_iff.mpr h
      simp [ι, toSum, hf] at hw₁
    have hc₂ : col w₂ = true := by
      by_contra h
      have hf : col w₂ = false := Bool.eq_false_iff.mpr h
      simp [ι, toSum, hf] at hw₂
    exact col.valid hww (hc₁.trans hc₂.symm)
  · intro i
    rcases hp : eA.symm i with ⟨w, hw⟩ | k_pad
    · have hi : ι w = .inl i := by
        simp only [ι, Function.Embedding.coeFn_mk, toSum, hw, dite_true]
        rw [← hp, eA.apply_symm_apply]
      have hsub : (univ.filter fun j : Fin b₀ ↦ H₀.Adj (.inl i) (.inr j)).map
          ⟨Sum.inr, Sum.inr_injective⟩ ⊆ (H.neighborFinset w).map ι := by
        intro z hz
        rcases mem_map.mp hz with ⟨j, hj, rfl⟩
        rw [mem_filter] at hj
        rw [← hi] at hj
        rcases (map_adj ι H _ _).mp hj.2 with ⟨w', u, hwu, hw', hu⟩
        cases ι.injective hw'
        exact mem_map.mpr ⟨u, (H.mem_neighborFinset w u).mpr hwu, hu⟩
      calc
        #(univ.filter fun j : Fin b₀ ↦ H₀.Adj (.inl i) (.inr j))
          = #((univ.filter fun j : Fin b₀ ↦ H₀.Adj (.inl i) (.inr j)).map
              ⟨Sum.inr, Sum.inr_injective⟩) := (card_map _).symm
        _ ≤ #((H.neighborFinset w).map ι) := card_le_card hsub
        _ = H.degree w := by rw [card_map, card_neighborFinset_eq_degree]
        _ ≤ d := hdeg w hw
    · have hempty : (univ.filter fun j : Fin b₀ ↦ H₀.Adj (.inl i) (.inr j)) = ∅ := by
        rw [filter_eq_empty_iff]
        intro j _ hadj
        rcases (map_adj ι H _ _).mp hadj with ⟨w, _, -, hw, _⟩
        dsimp [ι, toSum] at hw
        split_ifs at hw with hcw
        have heq : eA (.inl ⟨w, hcw⟩) = i := Sum.inl.inj hw
        have hsymm : (.inl ⟨w, hcw⟩ : WA ⊕ Fin 2) = eA.symm i := by
          rw [← heq, eA.symm_apply_apply]
        rw [hp] at hsymm
        exact nomatch hsymm
      rw [hempty, card_empty]
      omega

private lemma card_bad_nonNeighbor_tuples_le {V : Type u} (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] {c₀ t : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1) (ht : 0 < t)
    (hΓ : Γ.IsLocallySparse c₀ t) {U : Finset V} (hU_pos : 0 < (#U : ℝ)) :
    ∀ (q : ℕ) (W : Finset V), t ≤ c₀ ^ q * (#W : ℝ) →
      (#((Fintype.piFinset fun _ : Fin q ↦ U).filter fun z : Fin q → V ↦
        (#(W.filter fun x ↦ ∀ i : Fin q, ¬ Γ.Adj x (z i)) : ℝ) < c₀ ^ q * (#W : ℝ)) : ℝ) ≤
          (q : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ q := by
  classical
  intro q
  induction q with
  | zero =>
    intro W _
    have hempty : ((Fintype.piFinset fun _ : Fin 0 ↦ U).filter fun z : Fin 0 → V ↦
        (#(W.filter fun x ↦ ∀ i : Fin 0, ¬ Γ.Adj x (z i)) : ℝ) < c₀ ^ 0 * (#W : ℝ)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro z _
      simp
    rw [hempty]
    simp
  | succ q ih =>
    intro W hW
    have htW : t ≤ (#W : ℝ) := by
      have hc_le1 : c₀ ^ (q + 1) ≤ 1 := pow_le_one₀ hc0.le hc1
      exact hW.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hc_le1)
    let W₁ (u : V) : Finset V := W.filter fun x ↦ ¬ Γ.Adj x u
    let BadHead : Finset V := U.filter fun u ↦ (#(W₁ u) : ℝ) < c₀ * (#W : ℝ)
    have hBadHead : (#BadHead : ℝ) ≤ t := by
      refine (hΓ.card_lt_of_disjoint_forall_few_nonNeighbors ht htW fun u hu ↦ ?_).le
      have hcomm : W.filter (fun x ↦ ¬ Γ.Adj u x) = W₁ u := by
        ext x
        simp [W₁, Γ.adj_comm]
      rw [hcomm]
      exact (mem_filter.mp hu).2
    let BadAll := (Fintype.piFinset fun _ : Fin (q + 1) ↦ U).filter fun z : Fin (q + 1) → V ↦
      (#(W.filter fun x ↦ ∀ i : Fin (q + 1), ¬ Γ.Adj x (z i)) : ℝ) < c₀ ^ (q + 1) * (#W : ℝ)
    let TailU := Fintype.piFinset fun _ : Fin q ↦ U
    let BadTail (u : V) := TailU.filter fun z' : Fin q → V ↦
      (#((W₁ u).filter fun x ↦ ∀ i : Fin q, ¬ Γ.Adj x (z' i)) : ℝ) < c₀ ^ q * (#(W₁ u) : ℝ)
    let GoodHead := U \ BadHead
    let Fib (u : V) : Finset (Fin q → V) := if u ∈ BadHead then TailU else BadTail u
    have hcov : #BadAll ≤ #(U.sigma Fib) := by
      refine card_le_card_of_injOn (fun z ↦ ⟨z 0, Fin.tail z⟩) ?_ ?_
      · intro z hz
        rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hz
        rcases hz with ⟨hzU, hz_lt⟩
        rw [mem_coe, mem_sigma]
        refine ⟨hzU 0, ?_⟩
        dsimp only [Fib]
        split_ifs with hu_bad
        · exact Fintype.mem_piFinset.mpr fun i ↦ hzU i.succ
        · have hu_good : c₀ * (#W : ℝ) ≤ (#(W₁ (z 0)) : ℝ) := by
            by_contra! hlt
            exact hu_bad (mem_filter.mpr ⟨hzU 0, hlt⟩)
          rw [mem_filter]
          refine ⟨Fintype.mem_piFinset.mpr fun i ↦ hzU i.succ, ?_⟩
          have hfilt_eq : (W₁ (z 0)).filter (fun x ↦ ∀ i : Fin q, ¬ Γ.Adj x (Fin.tail z i)) =
              W.filter (fun x ↦ ∀ i : Fin (q + 1), ¬ Γ.Adj x (z i)) := by
            ext x
            change x ∈ (W.filter fun x ↦ ¬ Γ.Adj x (z 0)).filter
                (fun x ↦ ∀ i : Fin q, ¬ Γ.Adj x (z i.succ)) ↔
              x ∈ W.filter fun x ↦ ∀ i : Fin (q + 1), ¬ Γ.Adj x (z i)
            rw [mem_filter, mem_filter, mem_filter, Fin.forall_fin_succ, and_assoc]
          rw [hfilt_eq]
          calc
            (#(W.filter fun x ↦ ∀ i : Fin (q + 1), ¬ Γ.Adj x (z i)) : ℝ)
              < c₀ ^ (q + 1) * (#W : ℝ) := hz_lt
            _ = c₀ ^ q * (c₀ * (#W : ℝ)) := by rw [pow_succ]; ring
            _ ≤ c₀ ^ q * (#(W₁ (z 0)) : ℝ) := by gcongr
      · intro z₁ _ z₂ _ heq
        have h0 : z₁ 0 = z₂ 0 := congrArg Sigma.fst heq
        have htail : Fin.tail z₁ = Fin.tail z₂ := eq_of_heq (Sigma.mk.inj heq).2
        ext i
        refine Fin.cases h0 (fun j ↦ ?_) i
        exact congrFun htail j
    have hTailU_card : (#TailU : ℝ) = (#U : ℝ) ^ q := by
      simp [TailU, Fintype.card_piFinset]
    have hsplit : U = BadHead ∪ GoodHead := by
      ext u
      simp only [GoodHead, mem_union, mem_sdiff]
      by_cases h : u ∈ BadHead
      · simp [h, (mem_filter.mp h).1]
      · simp [h]
    have hdisj_bg : Disjoint BadHead GoodHead := disjoint_sdiff_self_right
    have hUq_nonneg : 0 ≤ (#U : ℝ) ^ q := pow_nonneg (Nat.cast_nonneg _) q
    have hsum_fib : (#(U.sigma Fib) : ℝ) ≤
        ((q + 1 : ℕ) : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ (q + 1) := by
      have hsum_eq : (#(U.sigma Fib) : ℝ) =
          (∑ u ∈ BadHead, (#(Fib u) : ℝ)) + ∑ u ∈ GoodHead, (#(Fib u) : ℝ) := by
        rw [card_sigma, Nat.cast_sum, hsplit, sum_union hdisj_bg]
      have h1 : ∑ u ∈ BadHead, (#(Fib u) : ℝ) ≤ t * (#U : ℝ) ^ q := by
        have heq : ∀ u ∈ BadHead, (#(Fib u) : ℝ) = (#U : ℝ) ^ q := by
          intro u hu
          dsimp only [Fib]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, hTailU_card]
        rw [sum_congr rfl heq, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hBadHead hUq_nonneg
      have h2 : ∑ u ∈ GoodHead, (#(Fib u) : ℝ) ≤
          (#U : ℝ) * ((q : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ q) := by
        have hle_good : ∀ u ∈ GoodHead,
            (#(Fib u) : ℝ) ≤ (q : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ q := by
          intro u hu
          rcases mem_sdiff.mp hu with ⟨huU, hu_not_bad⟩
          have hu_ge : c₀ * (#W : ℝ) ≤ (#(W₁ u) : ℝ) := by
            by_contra! hlt
            exact hu_not_bad (mem_filter.mpr ⟨huU, hlt⟩)
          have hW₁_hyp : t ≤ c₀ ^ q * (#(W₁ u) : ℝ) := by
            calc
              t ≤ c₀ ^ (q + 1) * (#W : ℝ) := hW
              _ = c₀ ^ q * (c₀ * (#W : ℝ)) := by rw [pow_succ]; ring
              _ ≤ c₀ ^ q * (#(W₁ u) : ℝ) := by gcongr
          dsimp only [Fib]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_not_bad]
          exact ih (W₁ u) hW₁_hyp
        have hGood_le : (#GoodHead : ℝ) ≤ (#U : ℝ) :=
          Nat.cast_le.mpr (card_le_card sdiff_subset)
        have hrhs_nonneg : 0 ≤ (q : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ q :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg ht.le hU_pos.le)) hUq_nonneg
        calc
          ∑ u ∈ GoodHead, (#(Fib u) : ℝ)
            ≤ ∑ _u ∈ GoodHead, ((q : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ q) :=
              sum_le_sum hle_good
          _ = (#GoodHead : ℝ) * ((q : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ q) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ (#U : ℝ) * ((q : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ q) :=
              mul_le_mul_of_nonneg_right hGood_le hrhs_nonneg
      have hident : t * (#U : ℝ) ^ q +
          (#U : ℝ) * ((q : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ q) =
          ((q + 1 : ℕ) : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ (q + 1) := by
        have htU : t / (#U : ℝ) * (#U : ℝ) = t := div_mul_cancel₀ t hU_pos.ne'
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        calc
          t * (#U : ℝ) ^ q + (#U : ℝ) * ((q : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ q)
            = (t + (q : ℝ) * (t / (#U : ℝ) * (#U : ℝ))) * (#U : ℝ) ^ q := by ring
          _ = (t + (q : ℝ) * t) * (#U : ℝ) ^ q := by rw [htU]
          _ = ((q : ℝ) + 1) * (t / (#U : ℝ) * (#U : ℝ)) * (#U : ℝ) ^ q := by
              rw [htU]; ring
          _ = ((q : ℝ) + 1) * (t / (#U : ℝ)) * ((#U : ℝ) ^ q * (#U : ℝ)) := by ring
      linarith
    exact (Nat.cast_le.mpr hcov).trans hsum_fib

private lemma card_bad_for_vertex_lt {V : Type u} (Γ G : SimpleGraph V)
    [DecidableRel Γ.Adj] [DecidableRel G.Adj] {X U : Finset V} {c₀ t M ε₀ L : ℝ}
    (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1) (ht : 0 < t) (hM1 : 1 ≤ M) (hL_pos : 0 < L)
    (hΓ : Γ.IsLocallySparse c₀ t) (hLt_U : L * t < (#U : ℝ))
    {d b₀ : ℕ}
    (hLight_d : (#((Fintype.piFinset fun _ : Fin d ↦ U).filter fun τ : Fin d → V ↦
      (#(X.filter fun x ↦ ∀ j : Fin d, G.Adj x (τ j)) : ℝ) < M * t) : ℝ) < ε₀ * (#U : ℝ) ^ d)
    (S : Finset (Fin b₀)) (hS_le : #S ≤ d) (hcM : 1 ≤ c₀ ^ b₀ * M) :
    (#((Fintype.piFinset fun _ : Fin b₀ ↦ U).filter fun y : Fin b₀ → V ↦
      (#(X.filter fun x ↦ (∀ j ∈ S, G.Adj x (y j)) ∧ (∀ j ∈ univ \ S, ¬ Γ.Adj x (y j))) : ℝ) <
        c₀ ^ b₀ * M * t) : ℝ) <
      (ε₀ + (b₀ : ℝ) / L) * (#U : ℝ) ^ b₀ := by
  classical
  have hU_pos : 0 < (#U : ℝ) := lt_trans (mul_pos hL_pos ht) hLt_U
  let T : Finset (Fin b₀) := univ \ S
  let q := #T
  have hrq : #S + q = b₀ := by
    have hu : S ∪ T = univ := union_sdiff_of_subset (subset_univ S)
    have hd_st : Disjoint S T := disjoint_sdiff_self_right
    have hcard := card_union_of_disjoint hd_st
    rw [hu, card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  have hq_le : q ≤ b₀ := by omega
  have heT : Fintype.card T = q := Fintype.card_coe T
  let eT : Fin q ≃ T := (Fintype.equivFinOfCardEq heT).symm
  let US := Fintype.piFinset fun _ : S ↦ U
  let UQ := Fintype.piFinset fun _ : Fin q ↦ U
  let W₀ (σ : S → V) : Finset V := X.filter fun x ↦ ∀ s : S, G.Adj x (σ s)
  let LightS := US.filter fun σ ↦ (#(W₀ σ) : ℝ) < M * t
  let HeavyS := US \ LightS
  let BadQ (σ : S → V) := UQ.filter fun z : Fin q → V ↦
    (#((W₀ σ).filter fun x ↦ ∀ i : Fin q, ¬ Γ.Adj x (z i)) : ℝ) < c₀ ^ q * (#(W₀ σ) : ℝ)
  let FibS (σ : S → V) : Finset (Fin q → V) := if σ ∈ LightS then UQ else BadQ σ
  let BadY := (Fintype.piFinset fun _ : Fin b₀ ↦ U).filter fun y : Fin b₀ → V ↦
    (#(X.filter fun x ↦ (∀ j ∈ S, G.Adj x (y j)) ∧ (∀ j ∈ T, ¬ Γ.Adj x (y j))) : ℝ) <
      c₀ ^ b₀ * M * t
  have hcov : #BadY ≤ #(US.sigma FibS) := by
    refine card_le_card_of_injOn (fun y ↦ ⟨fun s : S ↦ y s.val, fun i : Fin q ↦ y (eT i).val⟩) ?_ ?_
    · intro y hy
      rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hy
      rcases hy with ⟨hyU, hy_lt⟩
      rw [mem_coe, mem_sigma]
      have hσ_mem : (fun s : S ↦ y s.val) ∈ US := Fintype.mem_piFinset.mpr fun s ↦ hyU s.val
      refine ⟨hσ_mem, ?_⟩
      dsimp only [FibS]
      split_ifs with hlight
      · exact Fintype.mem_piFinset.mpr fun i ↦ hyU (eT i).val
      · have hheavy : M * t ≤ (#(W₀ (fun s : S ↦ y s.val)) : ℝ) := by
          by_contra! hlt
          exact hlight (mem_filter.mpr ⟨hσ_mem, hlt⟩)
        rw [mem_filter]
        refine ⟨Fintype.mem_piFinset.mpr fun i ↦ hyU (eT i).val, ?_⟩
        have hfilt_eq : (W₀ (fun s : S ↦ y s.val)).filter
            (fun x ↦ ∀ i : Fin q, ¬ Γ.Adj x (y (eT i).val)) =
            X.filter (fun x ↦ (∀ j ∈ S, G.Adj x (y j)) ∧ (∀ j ∈ T, ¬ Γ.Adj x (y j))) := by
          ext x
          simp only [W₀, mem_filter, Subtype.forall, and_assoc]
          refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
          exact ⟨fun h j hj ↦ by simpa using h (eT.symm ⟨j, hj⟩),
            fun h i ↦ h (eT i).val (eT i).property⟩
        rw [hfilt_eq]
        have hc_pow : c₀ ^ b₀ ≤ c₀ ^ q := pow_le_pow_of_le_one hc0.le hc1 hq_le
        calc
          (#(X.filter fun x ↦ (∀ j ∈ S, G.Adj x (y j)) ∧ (∀ j ∈ T, ¬ Γ.Adj x (y j))) : ℝ)
            < c₀ ^ b₀ * M * t := hy_lt
          _ ≤ c₀ ^ q * (M * t) := by rw [mul_assoc]; gcongr
          _ ≤ c₀ ^ q * (#(W₀ (fun s : S ↦ y s.val)) : ℝ) := by gcongr
    · intro y₁ _ y₂ _ heq
      have h1 : (fun s : S ↦ y₁ s.val) = (fun s : S ↦ y₂ s.val) := congrArg Sigma.fst heq
      have h2 : (fun i : Fin q ↦ y₁ (eT i).val) = (fun i : Fin q ↦ y₂ (eT i).val) :=
        eq_of_heq (Sigma.mk.inj heq).2
      ext j
      by_cases hj : j ∈ S
      · exact congrFun h1 ⟨j, hj⟩
      · have hjT : j ∈ T := mem_sdiff.mpr ⟨mem_univ j, hj⟩
        have hv := congrFun h2 (eT.symm ⟨j, hjT⟩)
        simpa using hv
  have hLightS_lt : (#LightS : ℝ) < ε₀ * (#U : ℝ) ^ (#S) :=
    card_light_subset_lt G hU_pos hLight_d S hS_le
  have hUQ_card : (#UQ : ℝ) = (#U : ℝ) ^ q := by simp [UQ, Fintype.card_piFinset]
  have hUS_card : (#US : ℝ) = (#U : ℝ) ^ (#S) := by
    simp [US, Fintype.card_piFinset]
  have hsplit : US = LightS ∪ HeavyS := by
    ext σ
    simp only [HeavyS, mem_union, mem_sdiff]
    by_cases h : σ ∈ LightS
    · simp [h, (mem_filter.mp h).1]
    · simp [h]
  have hdisj_lh : Disjoint LightS HeavyS := disjoint_sdiff_self_right
  have hpart1 : ∑ σ ∈ LightS, (#(FibS σ) : ℝ) < ε₀ * (#U : ℝ) ^ b₀ := by
    have heq : ∀ σ ∈ LightS, (#(FibS σ) : ℝ) = (#U : ℝ) ^ q := by
      intro σ hσ
      dsimp only [FibS]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ h, hUQ_card]
    rw [sum_congr rfl heq, sum_const, nsmul_eq_mul]
    calc
      (#LightS : ℝ) * (#U : ℝ) ^ q
        < (ε₀ * (#U : ℝ) ^ (#S)) * (#U : ℝ) ^ q :=
          mul_lt_mul_of_pos_right hLightS_lt (pow_pos hU_pos q)
      _ = ε₀ * (#U : ℝ) ^ b₀ := by rw [mul_assoc, ← pow_add, hrq]
  have hpart2 : ∑ σ ∈ HeavyS, (#(FibS σ) : ℝ) ≤ ((b₀ : ℝ) / L) * (#U : ℝ) ^ b₀ := by
    have hle_heavy : ∀ σ ∈ HeavyS,
        (#(FibS σ) : ℝ) ≤ (q : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ q := by
      intro σ hσ
      rcases mem_sdiff.mp hσ with ⟨hσUS, hσ_not_light⟩
      have hW₀_ge : M * t ≤ (#(W₀ σ) : ℝ) := by
        by_contra! hlt
        exact hσ_not_light (mem_filter.mpr ⟨hσUS, hlt⟩)
      have hW₀_hyp : t ≤ c₀ ^ q * (#(W₀ σ) : ℝ) := by
        have hc_pow : c₀ ^ b₀ ≤ c₀ ^ q := pow_le_pow_of_le_one hc0.le hc1 hq_le
        calc
          t = 1 * t := (one_mul t).symm
          _ ≤ (c₀ ^ b₀ * M) * t := by gcongr
          _ ≤ c₀ ^ q * (M * t) := by rw [mul_assoc]; gcongr
          _ ≤ c₀ ^ q * (#(W₀ σ) : ℝ) := by gcongr
      dsimp only [FibS]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ_not_light]
      exact card_bad_nonNeighbor_tuples_le Γ hc0 hc1 ht hΓ hU_pos q (W₀ σ) hW₀_hyp
    have hHeavy_le : (#HeavyS : ℝ) ≤ (#U : ℝ) ^ (#S) :=
      (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans_eq hUS_card
    have htU_le : t / (#U : ℝ) ≤ 1 / L := by
      rw [div_le_div_iff₀ hU_pos hL_pos]
      linarith
    have hq_le_b : (q : ℝ) ≤ (b₀ : ℝ) := Nat.cast_le.mpr hq_le
    have hUq_nn : 0 ≤ (#U : ℝ) ^ q := pow_nonneg hU_pos.le q
    have hUS_nn : 0 ≤ (#U : ℝ) ^ (#S) := pow_nonneg hU_pos.le (#S)
    have htU_nn : 0 ≤ t / (#U : ℝ) := div_nonneg ht.le hU_pos.le
    calc
      ∑ σ ∈ HeavyS, (#(FibS σ) : ℝ)
        ≤ ∑ _σ ∈ HeavyS, ((q : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ q) := sum_le_sum hle_heavy
      _ = (#HeavyS : ℝ) * ((q : ℝ) * (t / (#U : ℝ)) * (#U : ℝ) ^ q) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (#U : ℝ) ^ (#S) * ((b₀ : ℝ) * (1 / L) * (#U : ℝ) ^ q) := by
          refine mul_le_mul hHeavy_le ?_
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) htU_nn) hUq_nn) hUS_nn
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hq_le_b htU_le htU_nn (Nat.cast_nonneg _)) hUq_nn
      _ = ((b₀ : ℝ) / L) * ((#U : ℝ) ^ (#S) * (#U : ℝ) ^ q) := by ring
      _ = ((b₀ : ℝ) / L) * (#U : ℝ) ^ b₀ := by rw [← pow_add, hrq]
  calc
    (#BadY : ℝ)
      ≤ (#(US.sigma FibS) : ℝ) := Nat.cast_le.mpr hcov
    _ = ∑ σ ∈ LightS, (#(FibS σ) : ℝ) + ∑ σ ∈ HeavyS, (#(FibS σ) : ℝ) := by
        rw [card_sigma, Nat.cast_sum, hsplit, sum_union hdisj_lh]
    _ < ε₀ * (#U : ℝ) ^ b₀ + ((b₀ : ℝ) / L) * (#U : ℝ) ^ b₀ :=
        add_lt_add_of_lt_of_le hpart1 hpart2
    _ = (ε₀ + (b₀ : ℝ) / L) * (#U : ℝ) ^ b₀ := by ring

private lemma hasHostInducedCopy_of_bipartite_parts {V : Type u} {a₀ b₀ : ℕ}
    {H₀ : SimpleGraph (Fin a₀ ⊕ Fin b₀)} {Γ G : SimpleGraph V} (hGΓ : G ≤ Γ)
    (hnoA : ∀ i₁ i₂, ¬ H₀.Adj (.inl i₁) (.inl i₂))
    (hnoB : ∀ j₁ j₂, ¬ H₀.Adj (.inr j₁) (.inr j₂))
    {X Y : Finset V} (hdisjXY : Disjoint X Y)
    {x : Fin a₀ → V} (hxX : ∀ a, x a ∈ X) (hx_inj : Function.Injective x)
    (hx_indep : Γ.IsIndepSet (Set.range x))
    {y : Fin b₀ → V} (hyY : ∀ j, y j ∈ Y) (hy_inj : Function.Injective y)
    (hy_indep : Γ.IsIndepSet (Set.range y))
    (hG_adj : ∀ a j, H₀.Adj (.inl a) (.inr j) → G.Adj (x a) (y j))
    (hΓ_nadj : ∀ a j, ¬ H₀.Adj (.inl a) (.inr j) → ¬ Γ.Adj (x a) (y j)) :
    HasHostInducedCopy H₀ G Γ := by
  rw [hasHostInducedCopy_iff]
  have hφ_inj : Function.Injective (Sum.elim x y) := by
    intro u₁ u₂ heq
    rcases u₁ with a₁ | j₁ <;> rcases u₂ with a₂ | j₂
    · exact congrArg Sum.inl (hx_inj heq)
    · dsimp at heq
      exact absurd (hyY j₂) (Finset.disjoint_left.mp hdisjXY (heq ▸ hxX a₁))
    · dsimp at heq
      exact absurd (heq ▸ hyY j₁) (Finset.disjoint_left.mp hdisjXY (hxX a₂))
    · exact congrArg Sum.inr (hy_inj heq)
  let φ : H₀ ↪g Γ :=
    { toFun := Sum.elim x y
      inj' := hφ_inj
      map_rel_iff' := by
        intro u₁ u₂
        rcases u₁ with a₁ | j₁ <;> rcases u₂ with a₂ | j₂
        · simp [isIndepSet_range_iff.mp hx_indep a₁ a₂, hnoA a₁ a₂]
        · dsimp
          exact ⟨fun hΓ_xy ↦ by_contra fun hn ↦ hΓ_nadj a₁ j₂ hn hΓ_xy,
            fun hH_xy ↦ hGΓ (hG_adj a₁ j₂ hH_xy)⟩
        · dsimp
          rw [Γ.adj_comm, H₀.adj_comm]
          exact ⟨fun hΓ_xy ↦ by_contra fun hn ↦ hΓ_nadj a₂ j₁ hn hΓ_xy,
            fun hH_xy ↦ hGΓ (hG_adj a₂ j₁ hH_xy)⟩
        · simp [isIndepSet_range_iff.mp hy_indep j₁ j₂, hnoB j₁ j₂] }
  refine ⟨φ, fun u₁ u₂ hadj ↦ ?_⟩
  rcases u₁ with a₁ | j₁ <;> rcases u₂ with a₂ | j₂
  · exact absurd hadj (hnoA a₁ a₂)
  · exact hG_adj a₁ j₂ hadj
  · exact (hG_adj a₂ j₁ hadj.symm).symm
  · exact absurd hadj (hnoB j₁ j₂)

private lemma hasHostInducedCopy_of_few_light_tuples {V : Type u} {a₀ b₀ d : ℕ}
    (ha₀ : 2 ≤ a₀) (hb₀ : 2 ≤ b₀)
    (H₀ : SimpleGraph (Fin a₀ ⊕ Fin b₀)) [DecidableRel H₀.Adj]
    (hnoA : ∀ i₁ i₂, ¬ H₀.Adj (.inl i₁) (.inl i₂))
    (hnoB : ∀ j₁ j₂, ¬ H₀.Adj (.inr j₁) (.inr j₂))
    (hdegA : ∀ i : Fin a₀, #(univ.filter fun j : Fin b₀ ↦ H₀.Adj (.inl i) (.inr j)) ≤ d)
    (Γ G : SimpleGraph V) [DecidableRel G.Adj] {c₀ t M ε₀ L : ℝ}
    (hc0_pos : 0 < c₀) (hc0_half : c₀ ≤ 1 / 2) (ht1 : 1 < t)
    (hM1 : 1 ≤ M) (hM_a : (a₀ : ℝ) ^ 2 * (c₀ ^ (a₀ ^ 2 + b₀))⁻¹ ≤ M)
    (hL_pos : 0 < L) (hL_b : (b₀ : ℝ) ^ 2 * (c₀ ^ (b₀ ^ 2))⁻¹ ≤ L)
    (hcoeff : (a₀ : ℝ) * (ε₀ + (b₀ : ℝ) / L) ≤ (1 / 2) * c₀ ^ (b₀ ^ 2))
    (hΓ : Γ.IsLocallySparse c₀ t) (hGΓ : G ≤ Γ)
    {X Y U : Finset V} (hdisjXY : Disjoint X Y) (hUY : U ⊆ Y) (hLt_U : L * t < (#U : ℝ))
    (hLight_d : (#((Fintype.piFinset fun _ : Fin d ↦ U).filter fun τ : Fin d → V ↦
      (#(X.filter fun x ↦ ∀ j : Fin d, G.Adj x (τ j)) : ℝ) < M * t) : ℝ) <
        ε₀ * (#U : ℝ) ^ d) :
    HasHostInducedCopy H₀ G Γ := by
  classical
  have ht : 0 < t := by linarith
  have hc0_le1 : c₀ ≤ 1 := hc0_half.trans (by norm_num)
  have hU_pos : 0 < (#U : ℝ) := lt_trans (mul_pos hL_pos ht) hLt_U
  let GoodIndepY := (Fintype.piFinset fun _ : Fin b₀ ↦ U).filter fun y : Fin b₀ → V ↦
    Function.Injective y ∧ Γ.IsIndepSet (Set.range y)
  have hGoodY_ge : c₀ ^ (b₀ ^ 2) * (#U : ℝ) ^ b₀ ≤ (#GoodIndepY : ℝ) := by
    have hm_U : (b₀ : ℝ) ^ 2 * (c₀ ^ (b₀ ^ 2))⁻¹ * t ≤ (#U : ℝ) :=
      (mul_le_mul_of_nonneg_right hL_b ht.le).trans hLt_U.le
    simpa [GoodIndepY] using
      card_independent_tuples_ge_of_isLocallySparse Γ hc0_pos hc0_half ht1.le hΓ hb₀
        (fun _ : Fin b₀ ↦ U) hm_U (fun _ ↦ le_rfl)
  let S_nbhd (a : Fin a₀) : Finset (Fin b₀) :=
    univ.filter fun j : Fin b₀ ↦ H₀.Adj (.inl a) (.inr j)
  let V_cand (y : Fin b₀ → V) (a : Fin a₀) : Finset V :=
    X.filter fun x ↦
      (∀ j ∈ S_nbhd a, G.Adj x (y j)) ∧ (∀ j ∈ univ \ S_nbhd a, ¬ Γ.Adj x (y j))
  let BadForA (a : Fin a₀) := (Fintype.piFinset fun _ : Fin b₀ ↦ U).filter fun y : Fin b₀ → V ↦
    (#(V_cand y a) : ℝ) < c₀ ^ b₀ * M * t
  have hprod_M : (a₀ : ℝ) ^ 2 * (c₀ ^ (a₀ ^ 2))⁻¹ ≤ c₀ ^ b₀ * M := by
    have hcb_ne : c₀ ^ b₀ ≠ 0 := pow_ne_zero _ hc0_pos.ne'
    have hid : (a₀ : ℝ) ^ 2 * (c₀ ^ (a₀ ^ 2))⁻¹ =
        c₀ ^ b₀ * ((a₀ : ℝ) ^ 2 * (c₀ ^ (a₀ ^ 2 + b₀))⁻¹) := by
      rw [pow_add, mul_inv]
      calc
        (a₀ : ℝ) ^ 2 * (c₀ ^ (a₀ ^ 2))⁻¹
          = (c₀ ^ b₀ * (c₀ ^ b₀)⁻¹) * ((a₀ : ℝ) ^ 2 * (c₀ ^ (a₀ ^ 2))⁻¹) := by
              rw [mul_inv_cancel₀ hcb_ne, one_mul]
        _ = c₀ ^ b₀ * ((a₀ : ℝ) ^ 2 * ((c₀ ^ (a₀ ^ 2))⁻¹ * (c₀ ^ b₀)⁻¹)) := by ring
    exact hid.trans_le (by gcongr)
  have hcM : 1 ≤ c₀ ^ b₀ * M := by
    have ha1 : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ a₀)
    have hca_ge1 : (1 : ℝ) ≤ (c₀ ^ (a₀ ^ 2))⁻¹ :=
      one_le_inv₀ (pow_pos hc0_pos _) |>.mpr (pow_le_one₀ hc0_pos.le hc0_le1)
    exact (by nlinarith : (1 : ℝ) ≤ (a₀ : ℝ) ^ 2 * (c₀ ^ (a₀ ^ 2))⁻¹).trans hprod_M
  have hBadA_lt : ∀ a : Fin a₀, (#(BadForA a) : ℝ) < (ε₀ + (b₀ : ℝ) / L) * (#U : ℝ) ^ b₀ :=
    fun a ↦ card_bad_for_vertex_lt Γ G hc0_pos hc0_le1 ht hM1 hL_pos hΓ hLt_U hLight_d
      (S_nbhd a) (hdegA a) hcM
  have hUnionBad_lt : (#(univ.biUnion BadForA) : ℝ) < (#GoodIndepY : ℝ) := by
    have ha_ne : (univ : Finset (Fin a₀)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    have hsum_lt : ∑ a : Fin a₀, (#(BadForA a) : ℝ) <
        (a₀ : ℝ) * ((ε₀ + (b₀ : ℝ) / L) * (#U : ℝ) ^ b₀) := by
      calc
        ∑ a : Fin a₀, (#(BadForA a) : ℝ)
          < ∑ _a : Fin a₀, ((ε₀ + (b₀ : ℝ) / L) * (#U : ℝ) ^ b₀) :=
            sum_lt_sum_of_nonempty ha_ne fun a _ ↦ hBadA_lt a
        _ = (a₀ : ℝ) * ((ε₀ + (b₀ : ℝ) / L) * (#U : ℝ) ^ b₀) := by simp [sum_const, nsmul_eq_mul]
    have hbiU : (#(univ.biUnion BadForA) : ℝ) ≤ ∑ a : Fin a₀, (#(BadForA a) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hhalf_lt : (1 / 2) * c₀ ^ (b₀ ^ 2) * (#U : ℝ) ^ b₀ <
        c₀ ^ (b₀ ^ 2) * (#U : ℝ) ^ b₀ := by
      have hpos : 0 < c₀ ^ (b₀ ^ 2) * (#U : ℝ) ^ b₀ := by positivity
      linarith
    calc
      (#(univ.biUnion BadForA) : ℝ)
        ≤ ∑ a : Fin a₀, (#(BadForA a) : ℝ) := hbiU
      _ < (a₀ : ℝ) * ((ε₀ + (b₀ : ℝ) / L) * (#U : ℝ) ^ b₀) := hsum_lt
      _ = ((a₀ : ℝ) * (ε₀ + (b₀ : ℝ) / L)) * (#U : ℝ) ^ b₀ := by ring
      _ ≤ ((1 / 2) * c₀ ^ (b₀ ^ 2)) * (#U : ℝ) ^ b₀ := by gcongr
      _ = (1 / 2) * c₀ ^ (b₀ ^ 2) * (#U : ℝ) ^ b₀ := by ring
      _ < c₀ ^ (b₀ ^ 2) * (#U : ℝ) ^ b₀ := hhalf_lt
      _ ≤ (#GoodIndepY : ℝ) := hGoodY_ge
  have hsdiff_ne : (GoodIndepY \ univ.biUnion BadForA).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
    exact (Nat.cast_le.mpr (card_le_card hempty)).not_gt hUnionBad_lt
  obtain ⟨y, hy_mem⟩ := hsdiff_ne
  rcases mem_sdiff.mp hy_mem with ⟨hy_good, hy_not_bad⟩
  rw [mem_filter, Fintype.mem_piFinset] at hy_good
  rcases hy_good with ⟨hyU, hy_inj, hy_indep⟩
  have hV_large : ∀ a : Fin a₀,
      (a₀ : ℝ) ^ 2 * (c₀ ^ (a₀ ^ 2))⁻¹ * t ≤ (#(V_cand y a) : ℝ) := by
    intro a
    have hge : c₀ ^ b₀ * M * t ≤ (#(V_cand y a) : ℝ) := by
      by_contra! hlt
      exact hy_not_bad (mem_biUnion.mpr ⟨a, mem_univ a,
        mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hyU, hlt⟩⟩)
    exact (mul_le_mul_of_nonneg_right hprod_M ht.le).trans hge
  obtain ⟨x, hxV, hx_inj, hx_indep⟩ :=
    exists_injective_isIndepSet_of_isLocallySparse Γ hc0_pos hc0_half ht1.le hΓ ha₀
      (V_cand y) le_rfl hV_large
  refine hasHostInducedCopy_of_bipartite_parts hGΓ hnoA hnoB hdisjXY
    (fun a ↦ (mem_filter.mp (hxV a)).1) hx_inj hx_indep (fun j ↦ hUY (hyU j)) hy_inj hy_indep
    (fun a j hadj ↦ (mem_filter.mp (hxV a)).2.1 j (mem_filter.mpr ⟨mem_univ j, hadj⟩))
    fun a j hnadj ↦ (mem_filter.mp (hxV a)).2.2 j
      (mem_sdiff.mpr ⟨mem_univ j, fun hmem ↦ hnadj (mem_filter.mp hmem).2⟩)

/-- **Fox–Nenadov–Pham bounded-degree bipartite embedding theorem** (`Bool`-coloring form): if `H`
is a finite simple graph admitting a `Bool`-coloring in which every vertex of color `false` has
degree at most `d` (`1 ≤ d`), then for every `c > 0` there exists `C > 0` such that every nonempty
finite `(c, t)`-locally sparse host `Γ` (`t > 0`) and spanning subgraph `G ≤ Γ` with
`C * t ^ (1 / d) * (Fintype.card V) ^ (2 - 1 / d) ≤ #G.edgeFinset` contains a `Γ`-induced copy of
`H` in `G`. -/
theorem exists_hasHostInducedCopy_of_coloring_degree_le
    {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {d : ℕ} (hd : 1 ≤ d)
    (hbip : ∃ col : H.Coloring Bool, ∀ w : W, col w = false → H.degree w ≤ d)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V]
        (Γ G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ},
        0 < t → Γ.IsLocallySparse c t → G ≤ Γ →
        C * t ^ (1 / (d : ℝ)) * (Fintype.card V : ℝ) ^ (2 - 1 / (d : ℝ)) ≤
          (#G.edgeFinset : ℝ) →
        HasHostInducedCopy H G Γ := by
  obtain ⟨a₀, b₀, H₀, _, embH, ha₀, hb₀, _, hnoA, hnoB, hdegA⟩ :=
    exists_padded_bipartite_model H hd hbip
  let c₀ : ℝ := min c (1 / 2)
  have hc0_pos : 0 < c₀ := lt_min hc (by norm_num)
  have hc0_half : c₀ ≤ 1 / 2 := min_le_right _ _
  have hc0_le_c : c₀ ≤ c := min_le_left _ _
  have ha₀_pos : 0 < (a₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb₀_pos : 0 < (b₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  let M : ℝ := max 1 ((a₀ : ℝ) ^ 2 * (c₀ ^ (a₀ ^ 2 + b₀))⁻¹)
  let ε₀ : ℝ := c₀ ^ (b₀ ^ 2) / (4 * (a₀ : ℝ))
  let L : ℝ := max ((b₀ : ℝ) ^ 2 * (c₀ ^ (b₀ ^ 2))⁻¹)
    (4 * (a₀ : ℝ) * (b₀ : ℝ) / c₀ ^ (b₀ ^ 2))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hε₀_pos : 0 < ε₀ := by positivity
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hcoeff : (a₀ : ℝ) * (ε₀ + (b₀ : ℝ) / L) ≤ (1 / 2) * c₀ ^ (b₀ ^ 2) := by
    have ha_eps : (a₀ : ℝ) * ε₀ = c₀ ^ (b₀ ^ 2) / 4 := by
      dsimp [ε₀]
      calc
        (a₀ : ℝ) * (c₀ ^ (b₀ ^ 2) / (4 * (a₀ : ℝ)))
          = c₀ ^ (b₀ ^ 2) / 4 * ((a₀ : ℝ) / (a₀ : ℝ)) := by ring
        _ = c₀ ^ (b₀ ^ 2) / 4 := by rw [div_self ha₀_pos.ne', mul_one]
    have ha_bL : (a₀ : ℝ) * ((b₀ : ℝ) / L) ≤ c₀ ^ (b₀ ^ 2) / 4 := by
      have hL2 : 4 * (a₀ : ℝ) * (b₀ : ℝ) / c₀ ^ (b₀ ^ 2) ≤ L := le_max_right _ _
      rw [show (a₀ : ℝ) * ((b₀ : ℝ) / L) = ((a₀ : ℝ) * (b₀ : ℝ)) / L by ring,
        div_le_div_iff₀ hL_pos (by norm_num)]
      have hmul := (div_le_iff₀ (pow_pos hc0_pos (b₀ ^ 2))).mp hL2
      linarith
    linarith
  let K₀ : ℝ := max 2 (max (2 * M + 1) (max (2 * L + 1) (2 * M ^ d / ε₀ + 1)))
  let C : ℝ := 2 * K₀
  have hK₀_ge2 : 2 ≤ K₀ := le_max_left _ _
  have hK₀_ge1 : 1 ≤ K₀ := by linarith
  have hC_gt2 : 2 < C := by dsimp [C]; linarith
  have hC_L : 2 * L < (C / 2) ^ d := by
    have h1 : 2 * L + 1 ≤ K₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : K₀ ≤ K₀ ^ d := le_self_pow₀ hK₀_ge1 (by omega)
    rw [show C / 2 = K₀ by dsimp [C]; ring]
    linarith
  have hC_M : M ^ d < (1 / 2) * ε₀ * (C / 2) ^ (d ^ 2) := by
    have h1 : 2 * M ^ d / ε₀ + 1 ≤ K₀ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : K₀ ≤ K₀ ^ (d ^ 2) := le_self_pow₀ hK₀_ge1 (by positivity)
    rw [show C / 2 = K₀ by dsimp [C]; ring]
    have hmul := (div_lt_iff₀ hε₀_pos).mp (by linarith : 2 * M ^ d / ε₀ < K₀ ^ (d ^ 2))
    linarith
  refine ⟨C, by linarith, ?_⟩
  intro V _ _ Γ G _ t ht hΓ_c hGΓ hedge
  classical
  have hΓ : Γ.IsLocallySparse c₀ t := hΓ_c.mono_c hc0_le_c
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hedge_pos : 0 < (#G.edgeFinset : ℝ) :=
    (by positivity : 0 < C * t ^ (1 / (d : ℝ)) * n ^ (2 - 1 / (d : ℝ))).trans_le hedge
  have ht1 : 1 < t := by
    obtain ⟨e, he⟩ := card_pos.mp (Nat.cast_pos.mp hedge_pos)
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    exact hΓ.one_lt_of_adj hc0_pos (hGΓ he)
  obtain ⟨X, Y, hdisjXY, hcut⟩ := exists_bipartition_card_interedges_ge_half G
  have heXY_ge : (C / 2) * t ^ (1 / (d : ℝ)) * n ^ (2 - 1 / (d : ℝ)) ≤
      (#(G.interedges X Y) : ℝ) := by
    have hcutR : (#G.edgeFinset : ℝ) ≤ 2 * (#(G.interedges X Y) : ℝ) := by exact_mod_cast hcut
    linarith
  have heXY_pos : 0 < (#(G.interedges X Y) : ℝ) := lt_of_lt_of_le (by positivity) heXY_ge
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := card_pos.mp (Nat.cast_pos.mp heXY_pos)
  have hX_ne : X.Nonempty := ⟨x₀, (G.mem_interedges_iff.mp hxy₀).1⟩
  have hY_ne : Y.Nonempty := ⟨y₀, (G.mem_interedges_iff.mp hxy₀).2.1⟩
  have heXY_pow : (C / 2) ^ d * t * n ^ (2 * d - 1) ≤ (#(G.interedges X Y) : ℝ) ^ d := by
    have hp := pow_le_pow_left₀ (by positivity) heXY_ge d
    rwa [mul_rpow_inv_two_sub_inv_pow ht.le hn_pos.le hd] at hp
  obtain ⟨U, hUY, hLt_U, hLight_d⟩ :=
    exists_common_neighborhood_few_light_tuples G hX_ne hY_ne hd ht hM_pos hL_pos.le
      hε₀_pos hC_gt2 (Nat.cast_le.mpr (card_le_univ X)) (Nat.cast_le.mpr (card_le_univ Y))
      heXY_pow hC_L hC_M
  exact (hasHostInducedCopy_of_few_light_tuples ha₀ hb₀ H₀ hnoA hnoB hdegA Γ G hc0_pos hc0_half
    ht1 hM1 (le_max_right _ _) hL_pos (le_max_left _ _) hcoeff hΓ hGΓ hdisjXY hUY hLt_U
    hLight_d).of_embedding_left embH

/-- **Fox–Nenadov–Pham bounded-degree bipartite embedding theorem** (`IsBipartiteWith` form): if
`H` is bipartite with parts `(A, B)` such that every vertex `a ∈ A` has degree at most `d`
(`1 ≤ d`), then for every `c > 0` there exists `C > 0` such that every nonempty finite
`(c, t)`-locally sparse host `Γ` (`t > 0`) and spanning subgraph `G ≤ Γ` with
`C * t ^ (1 / d) * (Fintype.card V) ^ (2 - 1 / d) ≤ #G.edgeFinset` contains a `Γ`-induced copy of
`H` in `G`. -/
theorem exists_hasHostInducedCopy_of_isBipartiteWith_degree_le
    {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {d : ℕ} (hd : 1 ≤ d)
    (hbip : ∃ A B : Set W, H.IsBipartiteWith A B ∧ ∀ a ∈ A, H.degree a ≤ d)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V]
        (Γ G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ},
        0 < t → Γ.IsLocallySparse c t → G ≤ Γ →
        C * t ^ (1 / (d : ℝ)) * (Fintype.card V : ℝ) ^ (2 - 1 / (d : ℝ)) ≤
          (#G.edgeFinset : ℝ) →
        HasHostInducedCopy H G Γ := by
  classical
  obtain ⟨A, B, hAB, hdeg⟩ := hbip
  let col : H.Coloring Bool := Coloring.mk (fun w ↦ decide (w ∉ A)) fun {u w} hadj hcol ↦ by
    rcases hAB.mem_of_adj hadj with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
    · have hwA : w ∉ A := Set.disjoint_right.mp hAB.disjoint hwB
      simp [huA, hwA] at hcol
    · have huA : u ∉ A := Set.disjoint_right.mp hAB.disjoint huB
      simp [huA, hwA] at hcol
  refine exists_hasHostInducedCopy_of_coloring_degree_le H hd ⟨col, fun w hw ↦ ?_⟩ hc
  change decide (w ∉ A) = false at hw
  exact hdeg w (by simpa using hw)

end SimpleGraph
