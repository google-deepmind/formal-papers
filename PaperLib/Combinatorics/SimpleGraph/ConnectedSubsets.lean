module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Enumeration of Rooted Connected Induced Subsets in Bounded-Degree Graphs

This module establishes Noga Alon's upper bounds (Alon 1991, *A parallel algorithmic version of the
Local Lemma*, Lemma 2.1) on the number of $w$-element vertex subsets $W \subseteq V$ containing a
prescribed root vertex $u \in V$ whose induced subgraph $G[W]$ is connected, when every vertex of
$G$ has degree at most $d$:

1. **Exact binomial bound $\binom{dw}{w - 1}$**: fixing a listing of $N_G(v)$ of length at most $d$
   at each vertex $v \in V$, a $w$-step breadth-first exploration queue starting from $Q_0 = [u]$
   visits all $w$ vertices of any connected $W \subseteq V$ ($u \in W$, $|W| = w \ge 1$) while
   recording at step $i < w$ the index subset $S_i \subseteq \mathrm{Fin}\,d$ of newly discovered
   $W$-neighbors of $Q_i[i]$. Because $\sum_{i=0}^{w-1} |S_i| = w - 1$ and $Q_w$ is reconstructed
   from $(S_i)_{i < w}$ without reference to $W$, the map $W \mapsto \{(i, c) \mid c \in S_i\}$
   injects rooted connected $w$-subsets into $(w - 1)$-subsets of $\mathrm{Fin}\,w \times
   \mathrm{Fin}\,d$, yielding the upper bound $\binom{dw}{w - 1}$ in `Finset.filter`,
   `Set (Finset V)`, and `Set (Set V)` formulations.
2. **Strict exponential bound $< (e d)^w$**: combining
   $(w - 1)!\,\binom{dw}{w - 1} \le (dw)^{w - 1}$ with the strict Taylor-series inequality
   $1 + w^w / w! \le \sum_{i=0}^w w^i / i! \le e^w$ yields $\binom{dw}{w - 1} < (e d)^w$ for
   $d \ge 1$ and $w \ge 1$
   (`Nat.cast_choose_mul_sub_one_lt_exp_mul_pow`), and hence strictly fewer than $(e d)^w$ rooted
   connected $w$-subsets for every $w \in \mathbb{N}$ whenever $d \ge 1$.
3. **Concrete witnesses and $d = 0$ sharpness**: exact evaluations on $C_4$ ($d = 2, w = 2$, count
   $2 \le 4$) and $K_4$ ($d = 3, w = 2$, count $3 \le 6 < (3e)^2$), together with sharpness of
   $1 \le d$ on $K_1 = (\mathrm{Fin}\,1, \bot)$ at $d = 0, w = 1$ where the count is $1 =
   \binom{0}{0}$ while $(e \cdot 0)^1 = 0$.

## Main declarations

- `Nat.cast_choose_mul_sub_one_lt_exp_mul_pow`: for $1 \le d$ and $1 \le w$,
  `((d * w).choose (w - 1) : ℝ) < (Real.exp 1 * (d : ℝ)) ^ w`.
- `SimpleGraph.ncard_setOf_finset_connected_induce_eq_card_filter`,
  `SimpleGraph.ncard_setOf_connected_induce_eq_ncard_finset`: cardinality bridges between
  `Set (Set V)`, `Set (Finset V)`, and `Finset.univ.filter`.
- `SimpleGraph.card_filter_connected_induce_le_choose`,
  `SimpleGraph.ncard_setOf_finset_connected_induce_le_choose`,
  `SimpleGraph.ncard_setOf_connected_induce_le_choose`,
  `SimpleGraph.ncard_setOf_connected_induce_le_choose_of_degree_le`: exact $\binom{dw}{w - 1}$
  upper bounds on rooted connected induced subsets of size $w \ge 1$.
- `SimpleGraph.card_filter_connected_induce_lt_exp_mul_pow`,
  `SimpleGraph.ncard_setOf_finset_connected_induce_lt_exp_mul_pow`,
  `SimpleGraph.ncard_setOf_connected_induce_lt_exp_mul_pow`,
  `SimpleGraph.ncard_setOf_connected_induce_lt_exp_mul_pow_of_degree_le`,
  `SimpleGraph.ncard_setOf_finset_connected_induce_le_exp_mul_pow`,
  `SimpleGraph.ncard_setOf_connected_induce_le_exp_mul_pow`: strict and non-strict $(e d)^w$ upper
  bounds for $d \ge 1$ and arbitrary $w \in \mathbb{N}$.
- `SimpleGraph.ncard_setOf_connected_induce_cycleGraph_four_two`,
  `SimpleGraph.ncard_setOf_connected_induce_top_fin_four_two`,
  `SimpleGraph.not_ncard_setOf_connected_induce_lt_exp_mul_pow_zero`: positive and sharpness
  witnesses.

## References

* Noga Alon, *Connectivity Graph-Codes*, arXiv:2308.07653 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset Nat

/-! ### 1. Standalone Binomial–Exponential Inequality -/

namespace Nat

/-- For integers `1 ≤ d` and `1 ≤ w`, `((d * w).choose (w - 1) : ℝ) < (Real.exp 1 * d) ^ w`. -/
theorem cast_choose_mul_sub_one_lt_exp_mul_pow {d w : ℕ} (hd : 1 ≤ d) (hw : 1 ≤ w) :
    ((d * w).choose (w - 1) : ℝ) < (Real.exp 1 * (d : ℝ)) ^ w := by
  have hdesc : (w - 1)! * (d * w).choose (w - 1) ≤ (d * w) ^ (w - 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (d * w) (w - 1)
  have hw_eq : w - 1 + 1 = w := Nat.sub_add_cancel hw
  have hfact : w * (w - 1)! = w ! := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    simp [Nat.factorial_succ]
  have hmul_nat : (d * w).choose (w - 1) * w ! ≤ d ^ w * w ^ w := by
    calc
      (d * w).choose (w - 1) * w !
        = (d * w).choose (w - 1) * 1 * w ! := by rw [mul_one]
      _ ≤ (d * w).choose (w - 1) * d * w ! :=
          Nat.mul_le_mul_right (w !) (Nat.mul_le_mul_left _ hd)
      _ = (w - 1)! * (d * w).choose (w - 1) * (d * w) := by
          rw [← hfact]
          ring
      _ ≤ (d * w) ^ (w - 1) * (d * w) := Nat.mul_le_mul_right (d * w) hdesc
      _ = (d * w) ^ w := by rw [← pow_succ, hw_eq]
      _ = d ^ w * w ^ w := Nat.mul_pow d w w
  have hchoose_le : ((d * w).choose (w - 1) : ℝ) ≤ (d : ℝ) ^ w * ((w : ℝ) ^ w / (w ! : ℝ)) := by
    have hwf_pos : (0 : ℝ) < (w ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos w)
    rw [← mul_div_assoc, le_div_iff₀ hwf_pos]
    exact_mod_cast hmul_nat
  have hexp_sum : 1 + (w : ℝ) ^ w / (w ! : ℝ) ≤ (Real.exp 1) ^ w := by
    have h0w : (0 : ℕ) ≠ w := by omega
    have hsub : ({0, w} : Finset ℕ) ⊆ Finset.range (w + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]
      omega
    calc
      1 + (w : ℝ) ^ w / (w ! : ℝ)
        = ∑ i ∈ ({0, w} : Finset ℕ), (w : ℝ) ^ i / (i ! : ℝ) := by
            rw [Finset.sum_pair h0w]
            simp
      _ ≤ ∑ i ∈ Finset.range (w + 1), (w : ℝ) ^ i / (i ! : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by positivity
      _ ≤ Real.exp (w : ℝ) := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg w) (w + 1)
      _ = (Real.exp 1) ^ w := by rw [← Real.exp_natCast_mul, mul_one]
  have hterm_lt : (w : ℝ) ^ w / (w ! : ℝ) < (Real.exp 1) ^ w := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ w := by
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  calc
    ((d * w).choose (w - 1) : ℝ)
      ≤ (d : ℝ) ^ w * ((w : ℝ) ^ w / (w ! : ℝ)) := hchoose_le
    _ < (d : ℝ) ^ w * (Real.exp 1) ^ w := mul_lt_mul_of_pos_left hterm_lt hd_pos
    _ = (Real.exp 1 * (d : ℝ)) ^ w := by rw [mul_comm ((d : ℝ) ^ w), ← mul_pow]

end Nat

/-! ### 2. Breadth-First Queue Encoding and Exact Binomial Bounds -/

namespace SimpleGraph

section BfsEncoding

variable {V : Type*}

private def decodeChildren (L : V → List V) (d : ℕ) (hL_len : ∀ x, (L x).length ≤ d)
    (x : V) (S : Finset (Fin d)) : List V :=
  ((List.finRange (L x).length).filter fun k ↦ ⟨k.val,
    k.isLt.trans_le (hL_len x)⟩ ∈ S).map (L x).get

private def encodeChildren [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (W : Finset V) (Q : List V) (x : V) : Finset (Fin d) :=
  (((List.finRange (L x).length).filter fun k ↦ (L x).get k ∈ W ∧ (L x).get k ∉ Q).map
    fun k ↦ (⟨k.val, k.isLt.trans_le (hL_len x)⟩ : Fin d)).toFinset

private lemma mem_encodeChildren_cast [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (W : Finset V) (Q : List V) (x : V)
    (k : Fin (L x).length) :
    (⟨k.val, k.isLt.trans_le (hL_len x)⟩ : Fin d) ∈ encodeChildren L d hL_len W Q x ↔
      (L x).get k ∈ W ∧ (L x).get k ∉ Q := by
  simp only [encodeChildren, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨k', hk', heq⟩
    have hkk' : k' = k := Fin.ext (Fin.mk.inj heq)
    rw [← hkk']
    simpa using hk'
  · intro hk
    exact ⟨k, by simpa using hk, rfl⟩

private lemma decodeChildren_encodeChildren [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (W : Finset V) (Q : List V) (x : V) :
    decodeChildren L d hL_len x (encodeChildren L d hL_len W Q x) =
      ((List.finRange (L x).length).filter fun k ↦ (L x).get k ∈ W ∧ (L x).get k ∉ Q).map
        (L x).get := by
  simp only [decodeChildren]
  congr 1
  refine List.filter_congr fun k _ ↦ ?_
  simp [mem_encodeChildren_cast]

private lemma card_encodeChildren [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (W : Finset V) (Q : List V) (x : V) :
    #(encodeChildren L d hL_len W Q x) =
      (decodeChildren L d hL_len x (encodeChildren L d hL_len W Q x)).length := by
  rw [decodeChildren_encodeChildren]
  set K := (List.finRange (L x).length).filter fun k ↦ (L x).get k ∈ W ∧ (L x).get k ∉ Q
  have hK_nodup : K.Nodup := (List.nodup_finRange _).filter _
  have hinj :
      Function.Injective (fun k : Fin (L x).length ↦ (⟨k.val,
        k.isLt.trans_le (hL_len x)⟩ : Fin d)) :=
    fun a b h ↦ Fin.ext (Fin.mk.inj h)
  change #(K.map _).toFinset = (K.map (L x).get).length
  rw [List.toFinset_card_of_nodup (hK_nodup.map hinj), List.length_map, List.length_map]

private lemma nodup_decodeChildren_encodeChildren [DecidableEq V] (L : V → List V)
    (hL_nodup : ∀ x, (L x).Nodup) (d : ℕ) (hL_len : ∀ x, (L x).length ≤ d)
    (W : Finset V) (Q : List V) (x : V) :
    (decodeChildren L d hL_len x (encodeChildren L d hL_len W Q x)).Nodup := by
  rw [decodeChildren_encodeChildren]
  exact ((List.nodup_finRange _).filter _).map (List.nodup_iff_injective_get.mp (hL_nodup x))

private lemma mem_decodeChildren_encodeChildren [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (W : Finset V) (Q : List V) (x y : V) :
    y ∈ decodeChildren L d hL_len x (encodeChildren L d hL_len W Q x) ↔
      y ∈ L x ∧ y ∈ W ∧ y ∉ Q := by
  rw [decodeChildren_encodeChildren]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨hyW, hyQ⟩, rfl⟩
    exact ⟨List.get_mem (L x) k, hyW, hyQ⟩
  · rintro ⟨hyL, hyW, hyQ⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hyL
    exact ⟨k, ⟨hyW, hyQ⟩, rfl⟩

private def bfsDecode (L : V → List V) (d : ℕ) (hL_len : ∀ x, (L x).length ≤ d)
    (u : V) (S : ℕ → Finset (Fin d)) : ℕ → List V
  | 0 => [u]
  | i + 1 =>
    let Q := bfsDecode L d hL_len u S i
    match Q[i]? with
    | some x => Q ++ decodeChildren L d hL_len x (S i)
    | none => Q

private lemma bfsDecode_congr (L : V → List V) (d : ℕ) (hL_len : ∀ x, (L x).length ≤ d)
    (u : V) {S₁ S₂ : ℕ → Finset (Fin d)} :
    ∀ {n : ℕ}, (∀ j < n, S₁ j = S₂ j) →
      bfsDecode L d hL_len u S₁ n = bfsDecode L d hL_len u S₂ n
  | 0, _ => rfl
  | i + 1, h => by
    have ih := bfsDecode_congr L d hL_len u (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
    simp only [bfsDecode, ih, h i (Nat.lt_succ_self i)]

private def bfsQueue [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) : ℕ → List V
  | 0 => [u]
  | i + 1 =>
    let Q := bfsQueue L d hL_len u W i
    match Q[i]? with
    | some x => Q ++ decodeChildren L d hL_len x (encodeChildren L d hL_len W Q x)
    | none => Q

private def bfsStepSet [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) (i : ℕ) : Finset (Fin d) :=
  let Q := bfsQueue L d hL_len u W i
  match Q[i]? with
  | some x => encodeChildren L d hL_len W Q x
  | none => ∅

private lemma bfsDecode_bfsStepSet [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) :
    ∀ n : ℕ, bfsDecode L d hL_len u (bfsStepSet L d hL_len u W) n = bfsQueue L d hL_len u W n
  | 0 => rfl
  | i + 1 => by
    have ih := bfsDecode_bfsStepSet L d hL_len u W i
    simp only [bfsDecode, bfsQueue, bfsStepSet, ih]
    cases (bfsQueue L d hL_len u W i)[i]? <;> rfl

private lemma bfsQueue_mem_root [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) :
    ∀ n : ℕ, u ∈ bfsQueue L d hL_len u W n
  | 0 => List.mem_singleton_self u
  | i + 1 => by
    have ih := bfsQueue_mem_root L d hL_len u W i
    simp only [bfsQueue]
    cases (bfsQueue L d hL_len u W i)[i]? with
    | none => exact ih
    | some x => exact List.mem_append_left _ ih

private lemma bfsQueue_nodup [DecidableEq V] (L : V → List V) (hL_nodup : ∀ x, (L x).Nodup)
    (d : ℕ) (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) :
    ∀ n : ℕ, (bfsQueue L d hL_len u W n).Nodup
  | 0 => List.nodup_singleton u
  | i + 1 => by
    have ih := bfsQueue_nodup L hL_nodup d hL_len u W i
    simp only [bfsQueue]
    cases (bfsQueue L d hL_len u W i)[i]? with
    | none => exact ih
    | some x =>
      refine List.nodup_append.mpr
        ⟨ih, nodup_decodeChildren_encodeChildren L hL_nodup d hL_len W _ x, ?_⟩
      intro a ha b hb hab
      subst hab
      exact ((mem_decodeChildren_encodeChildren L d hL_len W _ x a).mp hb).2.2 ha

private lemma bfsQueue_subset [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) {u : V} {W : Finset V} (hu : u ∈ W) :
    ∀ n : ℕ, ∀ y ∈ bfsQueue L d hL_len u W n, y ∈ W
  | 0, _, hy => List.mem_singleton.mp hy ▸ hu
  | i + 1, y, hy => by
    have ih := bfsQueue_subset L d hL_len hu i
    simp only [bfsQueue] at hy
    revert hy
    cases (bfsQueue L d hL_len u W i)[i]? with
    | none => exact ih y
    | some x =>
      intro hy
      rcases List.mem_append.mp hy with hyQ | hyC
      · exact ih y hyQ
      · exact ((mem_decodeChildren_encodeChildren L d hL_len W _ x y).mp hyC).2.1

private lemma bfsQueue_length_eq [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) :
    ∀ n : ℕ, (bfsQueue L d hL_len u W n).length =
      1 + ∑ j ∈ Finset.range n, #(bfsStepSet L d hL_len u W j)
  | 0 => by simp [bfsQueue]
  | i + 1 => by
    have ih := bfsQueue_length_eq L d hL_len u W i
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    simp only [bfsQueue, bfsStepSet]
    cases (bfsQueue L d hL_len u W i)[i]? with
    | none => simp
    | some x =>
      rw [List.length_append, card_encodeChildren]

private lemma bfsQueue_neighbor_closed [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) :
    ∀ n : ℕ, ∀ k < n, ∀ x, (bfsQueue L d hL_len u W n)[k]? = some x →
      ∀ y ∈ L x, y ∈ W → y ∈ bfsQueue L d hL_len u W n
  | 0, _, hk, _, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | i + 1, k, hk, x, hx, y, hyL, hyW => by
    have ih := bfsQueue_neighbor_closed L d hL_len u W i
    simp only [bfsQueue] at hx ⊢
    revert hx
    cases hQi : (bfsQueue L d hL_len u W i)[i]? with
    | none =>
      intro hx
      have hlen_le : (bfsQueue L d hL_len u W i).length ≤ i := List.getElem?_eq_none_iff.mp hQi
      obtain ⟨hk_len, _⟩ := List.getElem?_eq_some_iff.mp hx
      exact ih k (Nat.lt_of_lt_of_le hk_len hlen_le) x hx y hyL hyW
    | some x₀ =>
      intro hx
      obtain ⟨hi_len, _⟩ := List.getElem?_eq_some_iff.mp hQi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkeq
      · rw [List.getElem?_append_left (Nat.lt_trans hlt hi_len)] at hx
        exact List.mem_append_left _ (ih k hlt x hx y hyL hyW)
      · subst hkeq
        rw [List.getElem?_append_left hi_len] at hx
        have hxx₀ : x₀ = x := Option.some.inj (hQi.symm.trans hx)
        subst hxx₀
        by_cases hyQ : y ∈ bfsQueue L d hL_len u W k
        · exact List.mem_append_left _ hyQ
        · refine List.mem_append_right _ ?_
          exact (mem_decodeChildren_encodeChildren L d hL_len W _ x₀ y).mpr ⟨hyL, hyW, hyQ⟩

private lemma bfsQueue_toFinset_eq_of_connected [DecidableEq V] {G : SimpleGraph V}
    (L : V → List V) (hL_nodup : ∀ x, (L x).Nodup)
    (hL_mem : ∀ x y, y ∈ L x ↔ G.Adj x y) (d : ℕ) (hL_len : ∀ x, (L x).length ≤ d)
    {u : V} {W : Finset V} {w : ℕ} (hu : u ∈ W) (hw_card : #W = w)
    (hconn : (G.induce (W : Set V)).Connected) :
    (bfsQueue L d hL_len u W w).toFinset = W := by
  set Q := bfsQueue L d hL_len u W w
  have hQ_nodup : Q.Nodup := bfsQueue_nodup L hL_nodup d hL_len u W w
  have hQ_sub : Q.toFinset ⊆ W := fun y hy ↦
    bfsQueue_subset L d hL_len hu w y (List.mem_toFinset.mp hy)
  by_contra hne
  have hlt : #Q.toFinset < #W := Finset.card_lt_card (lt_of_le_of_ne hQ_sub hne)
  have hQ_len_lt : Q.length < w := by
    rw [← List.toFinset_card_of_nodup hQ_nodup]
    exact hw_card ▸ hlt
  have hclosed : ∀ a ∈ Q, ∀ b ∈ W, G.Adj a b → b ∈ Q := by
    intro a ha b hb hadj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    exact bfsQueue_neighbor_closed L d hL_len u W w k (Nat.lt_trans hk hQ_len_lt) Q[k]
      (List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩) b ((hL_mem Q[k] b).mpr hadj) hb
  have hwalk_mem : ∀ {x y : (W : Set V)}, (G.induce (W : Set V)).Walk x y → x.val ∈ Q →
    y.val ∈ Q := by
    intro x y p hxQ
    induction p with
    | nil => exact hxQ
    | @cons a b c hab _ ih =>
      exact ih (hclosed a.val hxQ b.val (Finset.mem_coe.mp b.property) hab)
  have hW_sub : W ⊆ Q.toFinset := by
    intro z hz
    rw [List.mem_toFinset]
    obtain ⟨p⟩ := hconn.preconnected ⟨u, Finset.mem_coe.mpr hu⟩ ⟨z, Finset.mem_coe.mpr hz⟩
    exact hwalk_mem p (bfsQueue_mem_root L d hL_len u W w)
  exact hne (Finset.Subset.antisymm hQ_sub hW_sub)

private lemma bfsQueue_eq_of_getElem?_eq_none [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) {m : ℕ}
    (hm : (bfsQueue L d hL_len u W m)[m]? = none) :
    ∀ t : ℕ, bfsQueue L d hL_len u W (m + t) = bfsQueue L d hL_len u W m
  | 0 => rfl
  | t + 1 => by
    have ih := bfsQueue_eq_of_getElem?_eq_none L d hL_len u W hm t
    have hle : (bfsQueue L d hL_len u W m).length ≤ m := List.getElem?_eq_none_iff.mp hm
    have hnone : (bfsQueue L d hL_len u W m)[m + t]? = none :=
      List.getElem?_eq_none_iff.mpr (hle.trans (Nat.le_add_right m t))
    rw [← add_assoc]
    dsimp [bfsQueue]
    rw [ih, hnone]

private def bfsRowEmbedding {k d : ℕ} (i : Fin k) : Fin d ↪ Fin k × Fin d :=
  ⟨Prod.mk i, fun _ _ h ↦ (Prod.mk.inj h).2⟩

private def bfsMatrixCode [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) (k : ℕ) :
    Finset (Fin k × Fin d) :=
  Finset.univ.biUnion fun i : Fin k ↦ (bfsStepSet L d hL u W i.val).map (bfsRowEmbedding i)

private lemma mem_bfsMatrixCode [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) {k : ℕ} (i : Fin k) (c : Fin d) :
    (i, c) ∈ bfsMatrixCode L d hL u W k ↔ c ∈ bfsStepSet L d hL u W i.val := by
  simp only [bfsMatrixCode, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨i', c', hc', heq⟩
    have hpair : (i', c') = (i, c) := heq
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact hc'
  · intro hc
    exact ⟨i, c, hc, rfl⟩

private lemma card_bfsMatrixCode_row [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) {k j : ℕ} (hj : j < k) :
    #((bfsMatrixCode L d hL u W k).filter fun p ↦ p.1.val = j) = #(bfsStepSet L d hL u W j) := by
  have heq :
      ((bfsMatrixCode L d hL u W k).filter fun p ↦ p.1.val = j) =
        (bfsStepSet L d hL u W j).map (bfsRowEmbedding (⟨j, hj⟩ : Fin k)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_map, bfsRowEmbedding]
    constructor
    · rintro ⟨hp, hpj⟩
      refine ⟨p.2, hpj ▸ (mem_bfsMatrixCode L d hL u W p.1 p.2).mp hp, ?_⟩
      exact Prod.ext (Fin.ext hpj.symm) rfl
    · rintro ⟨c, hc, rfl⟩
      exact ⟨(mem_bfsMatrixCode L d hL u W ⟨j, hj⟩ c).mpr hc, rfl⟩
  rw [heq, Finset.card_map]

private lemma card_bfsMatrixCode [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) (k : ℕ) :
    #(bfsMatrixCode L d hL u W k) = ∑ j ∈ Finset.range k, #(bfsStepSet L d hL u W j) := by
  have hdisj :
      ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint fun i : Fin k ↦
        (bfsStepSet L d hL u W i.val).map (bfsRowEmbedding i) := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    obtain ⟨c₁, _, hp₁⟩ := Finset.mem_map.mp hp₁
    obtain ⟨c₂, _, hp₂⟩ := Finset.mem_map.mp hp₂
    have hpair : (i₁, c₁) = (i₂, c₂) := hp₁.trans hp₂.symm
    exact hne (Prod.mk.inj hpair).1
  rw [bfsMatrixCode, Finset.card_biUnion hdisj]
  simp only [Finset.card_map]
  exact Fin.sum_univ_eq_sum_range (fun j ↦ #(bfsStepSet L d hL u W j)) k

private lemma bfsMatrixCode_ballot [DecidableEq V] {G : SimpleGraph V} (L : V → List V)
    (hLn : ∀ x, (L x).Nodup) (hLm : ∀ x y, y ∈ L x ↔ G.Adj x y) (d : ℕ)
    (hL : ∀ x, (L x).length ≤ d) {u : V} {W : Finset V} {k : ℕ}
    (hk : 1 ≤ k) (hu : u ∈ W) (hcard : #W = k) (hconn : (G.induce (W : Set V)).Connected) :
    #(bfsMatrixCode L d hL u W k) = k - 1 ∧
      ∀ m < k, m ≤ ∑ j ∈ Finset.range m, #((bfsMatrixCode L d hL u W k).filter
        fun p ↦ p.1.val = j) := by
  have hlen : (bfsQueue L d hL u W k).length = k := by
    rw [← List.toFinset_card_of_nodup (bfsQueue_nodup L hLn d hL u W k),
      bfsQueue_toFinset_eq_of_connected L hLn hLm d hL hu hcard hconn, hcard]
  constructor
  · rw [card_bfsMatrixCode]
    have hsum := bfsQueue_length_eq L d hL u W k
    have hadd : (∑ j ∈ Finset.range k, #(bfsStepSet L d hL u W j)) + 1 = (k - 1) + 1 := by
      rw [Nat.sub_add_cancel hk]
      omega
    exact Nat.add_right_cancel hadd
  · intro m hm
    have hm_lt : m < (bfsQueue L d hL u W m).length := by
      by_contra! hle
      have hnone := List.getElem?_eq_none_iff.mpr hle
      have hfreeze := bfsQueue_eq_of_getElem?_eq_none L d hL u W hnone (k - m)
      rw [Nat.add_sub_cancel' hm.le] at hfreeze
      rw [← hfreeze, hlen] at hle
      omega
    have hrows : ∑ j ∈ Finset.range m, #((bfsMatrixCode L d hL u W k).filter
          fun p ↦ p.1.val = j) = ∑ j ∈ Finset.range m, #(bfsStepSet L d hL u W j) :=
      Finset.sum_congr rfl fun j hj ↦ card_bfsMatrixCode_row L d hL u W
        (Nat.lt_trans (Finset.mem_range.mp hj) hm)
    rw [hrows]
    have hlen_m := bfsQueue_length_eq L d hL u W m
    omega

private lemma eq_of_bfsMatrixCode_eq [DecidableEq V] {G : SimpleGraph V} (L : V → List V)
    (hLn : ∀ x, (L x).Nodup) (hLm : ∀ x y, y ∈ L x ↔ G.Adj x y) (d : ℕ)
    (hL : ∀ x, (L x).length ≤ d) {u : V} {W₁ W₂ : Finset V} {k : ℕ}
    (hu₁ : u ∈ W₁) (hc₁ : #W₁ = k) (hcon₁ : (G.induce (W₁ : Set V)).Connected)
    (hu₂ : u ∈ W₂) (hc₂ : #W₂ = k) (hcon₂ : (G.induce (W₂ : Set V)).Connected)
    (heq : bfsMatrixCode L d hL u W₁ k = bfsMatrixCode L d hL u W₂ k) : W₁ = W₂ := by
  have hstep : ∀ j < k, bfsStepSet L d hL u W₁ j = bfsStepSet L d hL u W₂ j := by
    intro j hj
    ext c
    rw [← mem_bfsMatrixCode L d hL u W₁ ⟨j, hj⟩ c, heq, mem_bfsMatrixCode L d hL u W₂ ⟨j, hj⟩ c]
  have hQ : bfsQueue L d hL u W₁ k = bfsQueue L d hL u W₂ k := by
    rw [← bfsDecode_bfsStepSet L d hL u W₁ k, ← bfsDecode_bfsStepSet L d hL u W₂ k]
    exact bfsDecode_congr L d hL u hstep
  rw [← bfsQueue_toFinset_eq_of_connected L hLn hLm d hL hu₁ hc₁ hcon₁,
    ← bfsQueue_toFinset_eq_of_connected L hLn hLm d hL hu₂ hc₂ hcon₂, hQ]

/-- Rooted connected sets admit an injective encoding by rows of newly discovered neighbors.
A size-`k` set with `1 ≤ k` uses `k - 1` positions, and its first `m < k` rows contain at least `m`
positions. Forgetting the prefix condition gives the binomial bound; retaining it allows
cyclic shifts in the Raney bound. -/
theorem exists_injOn_connected_induce_ballotCode [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) (d k : ℕ)
    (hdeg : ∀ v, G.degree v ≤ d) (hk : 1 ≤ k) :
    let ℱ := Finset.univ.filter fun W : Finset V ↦
      u ∈ W ∧ #W = k ∧ (G.induce (W : Set V)).Connected
    ∃ code : Finset V → Finset (Fin k × Fin d), Set.InjOn code (ℱ : Set (Finset V)) ∧
      ∀ W ∈ ℱ, #(code W) = k - 1 ∧ ∀ m < k, m ≤ ∑ j ∈ Finset.range m,
        #((code W).filter fun p ↦ p.1.val = j) := by
  let L : V → List V := fun x ↦ (G.neighborFinset x).toList
  have hLn : ∀ x, (L x).Nodup := fun x ↦ Finset.nodup_toList _
  have hLm : ∀ x y, y ∈ L x ↔ G.Adj x y := fun x y ↦
    Finset.mem_toList.trans (G.mem_neighborFinset x y)
  have hL : ∀ x, (L x).length ≤ d := fun x ↦ by
    rw [Finset.length_toList, G.card_neighborFinset_eq_degree]
    exact hdeg x
  dsimp only
  refine ⟨fun W ↦ bfsMatrixCode L d hL u W k, ?_, ?_⟩
  · intro W₁ h₁ W₂ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨hu₁, hc₁, hcon₁⟩ := h₁
    obtain ⟨hu₂, hc₂, hcon₂⟩ := h₂
    exact eq_of_bfsMatrixCode_eq L hLn hLm d hL hu₁ hc₁ hcon₁ hu₂ hc₂ hcon₂ heq
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    obtain ⟨hu, hc, hconn⟩ := hW
    exact bfsMatrixCode_ballot L hLn hLm d hL hk hu hc hconn

end BfsEncoding

section ConnectedSubsetBounds

variable {V : Type*}

/-- On a finite decidable graph, the `Set.ncard` of rooted connected `Finset` subsets of size `w`
equals the cardinality of the corresponding `Finset.univ.filter`. -/
theorem ncard_setOf_finset_connected_induce_eq_card_filter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (w : ℕ) :
    {W : Finset V | u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected}.ncard =
      #(Finset.univ.filter fun W : Finset V ↦
        u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected) := by
  have hcoe :
      ((Finset.univ.filter fun W : Finset V ↦
        u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected : Finset (Finset V)) :
          Set (Finset V)) =
        {W : Finset V | u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected} := by
    ext W
    simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- On a finite vertex type, the `Set.ncard` of rooted connected vertex subsets `W : Set V` of
cardinality `w` equals the `Set.ncard` of rooted connected `Finset` subsets of cardinality `w`. -/
theorem ncard_setOf_connected_induce_eq_ncard_finset [Finite V] (G : SimpleGraph V)
    (u : V) (w : ℕ) :
    {W : Set V | u ∈ W ∧ W.ncard = w ∧ (G.induce W).Connected}.ncard =
      {W : Finset V | u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected}.ncard := by
  have himg :
      (fun W : Finset V ↦ (W : Set V)) ''
        {W : Finset V | u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected} =
          {W : Set V | u ∈ W ∧ W.ncard = w ∧ (G.induce W).Connected} := by
    ext S
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨W, ⟨huW, hcard, hconn⟩, rfl⟩
      exact ⟨Finset.mem_coe.mpr huW, (Set.ncard_coe_finset W).trans hcard, hconn⟩
    · rintro ⟨huS, hcard, hconn⟩
      have hfin : S.Finite := Set.toFinite S
      refine ⟨hfin.toFinset, ⟨hfin.mem_toFinset.mpr huS, ?_, ?_⟩, hfin.coe_toFinset⟩
      · rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hcard]
      · rwa [hfin.coe_toFinset]
  rw [← himg, Set.ncard_image_of_injective _ Finset.coe_injective]

/-- **Rooted connected induced subset binomial bound (`Finset.filter` form)**: if every vertex of
`G` has degree at most `d` and `1 ≤ w`, then at most `(d * w).choose (w - 1)` subsets `W : Finset V`
satisfy `u ∈ W`, `#W = w`, and `(G.induce (W : Set V)).Connected`. -/
theorem card_filter_connected_induce_le_choose [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) {d w : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hw : 1 ≤ w) :
    #(Finset.univ.filter fun W : Finset V ↦
      u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected) ≤ (d * w).choose (w - 1) := by
  let ℱ := Finset.univ.filter fun W : Finset V ↦
    u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected
  obtain ⟨code, hinj, hballot⟩ := exists_injOn_connected_induce_ballotCode u d w hdeg hw
  have hmaps :
      Set.MapsTo code (ℱ : Set (Finset V))
        ((Finset.univ : Finset (Fin w × Fin d)).powersetCard (w - 1) : Set _) := by
    intro W hW
    obtain ⟨hsize, _⟩ := hballot W hW
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsize⟩
  calc
    #ℱ ≤ #((Finset.univ : Finset (Fin w × Fin d)).powersetCard (w - 1)) :=
      Finset.card_le_card_of_injOn code hmaps hinj
    _ = (#(Finset.univ : Finset (Fin w × Fin d))).choose (w - 1) :=
      Finset.card_powersetCard (w - 1) Finset.univ
    _ = (w * d).choose (w - 1) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    _ = (d * w).choose (w - 1) := by rw [Nat.mul_comm]

/-- **Rooted connected induced subset binomial bound (`Set (Finset V)` form)**: on a finite vertex
type, if `(G.neighborSet v).ncard ≤ d` for all `v : V` and `1 ≤ w`, then at most
`(d * w).choose (w - 1)` finite subsets `W : Finset V` satisfy `u ∈ W`, `#W = w`, and
`(G.induce (W : Set V)).Connected`. -/
theorem ncard_setOf_finset_connected_induce_le_choose [Finite V] {G : SimpleGraph V}
    (u : V) {d w : ℕ} (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hw : 1 ≤ w) :
    {W : Finset V | u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected}.ncard ≤
      (d * w).choose (w - 1) := by
  cases nonempty_fintype V
  classical
  rw [ncard_setOf_finset_connected_induce_eq_card_filter]
  refine card_filter_connected_induce_le_choose u (fun v ↦ ?_) hw
  rw [← G.ncard_neighborSet v]
  exact hdeg v

/-- **Rooted connected induced subset binomial bound (`Set V` form)**: on a finite vertex type, if
`(G.neighborSet v).ncard ≤ d` for all `v : V` and `1 ≤ w`, then at most `(d * w).choose (w - 1)`
subsets `W : Set V` satisfy `u ∈ W`, `W.ncard = w`, and `(G.induce W).Connected`. -/
theorem ncard_setOf_connected_induce_le_choose [Finite V] {G : SimpleGraph V}
    (u : V) {d w : ℕ} (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hw : 1 ≤ w) :
    {W : Set V | u ∈ W ∧ W.ncard = w ∧ (G.induce W).Connected}.ncard ≤
      (d * w).choose (w - 1) := by
  rw [ncard_setOf_connected_induce_eq_ncard_finset]
  exact ncard_setOf_finset_connected_induce_le_choose u hdeg hw

/-- Convenience `G.degree` wrapper for `SimpleGraph.ncard_setOf_connected_induce_le_choose`. -/
theorem ncard_setOf_connected_induce_le_choose_of_degree_le [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (u : V) {d w : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (hw : 1 ≤ w) :
    {W : Set V | u ∈ W ∧ W.ncard = w ∧ (G.induce W).Connected}.ncard ≤
      (d * w).choose (w - 1) :=
  ncard_setOf_connected_induce_le_choose u (fun v ↦ (G.ncard_neighborSet v).trans_le (hdeg v)) hw

/-! ### 3. Strict and Non-Strict Exponential Upper Bounds -/

/-- **Alon's exponential bound on rooted connected induced subsets (`Set (Finset V)` form)**: on a
finite vertex type, if `(G.neighborSet v).ncard ≤ d` for all `v : V` and `1 ≤ d`, then for every
`w : ℕ` the number of rooted connected `Finset` subsets of size `w` containing `u` is strictly less
than `(Real.exp 1 * d) ^ w`. -/
theorem ncard_setOf_finset_connected_induce_lt_exp_mul_pow [Finite V] {G : SimpleGraph V}
    (u : V) {d : ℕ} (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hd : 1 ≤ d) (w : ℕ) :
    ({W : Finset V | u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected}.ncard : ℝ) <
      (Real.exp 1 * (d : ℝ)) ^ w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have hempty :
        {W : Finset V | u ∈ W ∧ #W = 0 ∧ (G.induce (W : Set V)).Connected} = ∅ := by
      ext W
      simp only [Set.mem_ofPred_eq, Finset.card_eq_zero, Set.mem_empty_iff_false, iff_false]
      rintro ⟨huW, rfl, -⟩
      exact Finset.notMem_empty u huW
    rw [hempty, Set.ncard_empty]
    simp
  · calc
      ({W : Finset V | u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected}.ncard : ℝ)
        ≤ ((d * w).choose (w - 1) : ℝ) := by
            exact_mod_cast ncard_setOf_finset_connected_induce_le_choose u hdeg hw
      _ < (Real.exp 1 * (d : ℝ)) ^ w := Nat.cast_choose_mul_sub_one_lt_exp_mul_pow hd hw

/-- **Alon's exponential bound on rooted connected induced subsets (`Set V` form)**: on a finite
vertex type, if `(G.neighborSet v).ncard ≤ d` for all `v : V` and `1 ≤ d`, then for every `w : ℕ`
the number of rooted connected subsets `W : Set V` of cardinality `w` containing `u` is strictly
less than `(Real.exp 1 * d) ^ w`. -/
theorem ncard_setOf_connected_induce_lt_exp_mul_pow [Finite V] {G : SimpleGraph V}
    (u : V) {d : ℕ} (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hd : 1 ≤ d) (w : ℕ) :
    ({W : Set V | u ∈ W ∧ W.ncard = w ∧ (G.induce W).Connected}.ncard : ℝ) <
      (Real.exp 1 * (d : ℝ)) ^ w := by
  rw [ncard_setOf_connected_induce_eq_ncard_finset]
  exact ncard_setOf_finset_connected_induce_lt_exp_mul_pow u hdeg hd w

/-- Convenience `G.degree` wrapper for `SimpleGraph.ncard_setOf_connected_induce_lt_exp_mul_pow`. -/
theorem ncard_setOf_connected_induce_lt_exp_mul_pow_of_degree_le [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (u : V) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hd : 1 ≤ d) (w : ℕ) :
    ({W : Set V | u ∈ W ∧ W.ncard = w ∧ (G.induce W).Connected}.ncard : ℝ) <
      (Real.exp 1 * (d : ℝ)) ^ w :=
  ncard_setOf_connected_induce_lt_exp_mul_pow u
    (fun v ↦ (G.ncard_neighborSet v).trans_le (hdeg v)) hd w

/-- **Alon's exponential bound on rooted connected induced subsets (`Finset.filter` form)**: if
every vertex of `G` has degree at most `d` and `1 ≤ d`, then for every `w : ℕ` the count of rooted
connected `Finset` subsets of size `w` containing `u` is strictly less than
`(Real.exp 1 * d) ^ w`. -/
theorem card_filter_connected_induce_lt_exp_mul_pow [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hd : 1 ≤ d) (w : ℕ) :
    (#(Finset.univ.filter fun W : Finset V ↦
      u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected) : ℝ) <
      (Real.exp 1 * (d : ℝ)) ^ w := by
  rw [← ncard_setOf_finset_connected_induce_eq_card_filter]
  exact ncard_setOf_finset_connected_induce_lt_exp_mul_pow u
    (fun v ↦ (G.ncard_neighborSet v).trans_le (hdeg v)) hd w

/-- Non-strict exponential upper bound (`Set (Finset V)` form) for `1 ≤ d` and arbitrary `w : ℕ`. -/
theorem ncard_setOf_finset_connected_induce_le_exp_mul_pow [Finite V] {G : SimpleGraph V}
    (u : V) {d : ℕ} (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hd : 1 ≤ d) (w : ℕ) :
    ({W : Finset V | u ∈ W ∧ #W = w ∧ (G.induce (W : Set V)).Connected}.ncard : ℝ) ≤
      (Real.exp 1 * (d : ℝ)) ^ w :=
  (ncard_setOf_finset_connected_induce_lt_exp_mul_pow u hdeg hd w).le

/-- Non-strict exponential upper bound (`Set V` form) for `1 ≤ d` and arbitrary `w : ℕ`. -/
theorem ncard_setOf_connected_induce_le_exp_mul_pow [Finite V] {G : SimpleGraph V}
    (u : V) {d : ℕ} (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hd : 1 ≤ d) (w : ℕ) :
    ({W : Set V | u ∈ W ∧ W.ncard = w ∧ (G.induce W).Connected}.ncard : ℝ) ≤
      (Real.exp 1 * (d : ℝ)) ^ w :=
  (ncard_setOf_connected_induce_lt_exp_mul_pow u hdeg hd w).le

end ConnectedSubsetBounds

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `cycleGraph 4` (`d = 2`, `w = 2` at root `0`): every vertex has degree `2`,
and exactly `2` subsets of size `2` containing `0` induce connected subgraphs (`{0, 1}` and
`{0, 3}`), satisfying `2 ≤ (2 * 2).choose 1 = 4`. -/
theorem ncard_setOf_connected_induce_cycleGraph_four_two :
    (∀ v : Fin 4, ((cycleGraph 4).neighborSet v).ncard ≤ 2) ∧
      {W : Set (Fin 4) |
        (0 : Fin 4) ∈ W ∧ W.ncard = 2 ∧ ((cycleGraph 4).induce W).Connected}.ncard = 2 ∧
      {W : Set (Fin 4) |
        (0 : Fin 4) ∈ W ∧ W.ncard = 2 ∧ ((cycleGraph 4).induce W).Connected}.ncard ≤
        (2 * 2).choose (2 - 1) := by
  have hdeg : ∀ v : Fin 4, (cycleGraph 4).degree v ≤ 2 := by decide
  have hncard_deg : ∀ v : Fin 4, ((cycleGraph 4).neighborSet v).ncard ≤ 2 := fun v ↦
    ((cycleGraph 4).ncard_neighborSet v).trans_le (hdeg v)
  have hcount :
      {W : Set (Fin 4) |
        (0 : Fin 4) ∈ W ∧ W.ncard = 2 ∧ ((cycleGraph 4).induce W).Connected}.ncard = 2 := by
    rw [ncard_setOf_connected_induce_eq_ncard_finset,
      ncard_setOf_finset_connected_induce_eq_card_filter]
    decide
  exact ⟨hncard_deg, hcount, ncard_setOf_connected_induce_le_choose 0 hncard_deg (by omega)⟩

/-- Positive witness on `⊤ : SimpleGraph (Fin 4)` (`d = 3`, `w = 2` at root `0`): every vertex has
degree `3`, and all `3` pairs containing `0` induce `K₂`, satisfying `3 ≤ (3 * 2).choose 1 = 6` and
`(3 : ℝ) < (Real.exp 1 * 3) ^ 2`. -/
theorem ncard_setOf_connected_induce_top_fin_four_two :
    (∀ v : Fin 4, ((⊤ : SimpleGraph (Fin 4)).neighborSet v).ncard ≤ 3) ∧
      {W : Set (Fin 4) |
        (0 : Fin 4) ∈ W ∧ W.ncard = 2 ∧ ((⊤ : SimpleGraph (Fin 4)).induce W).Connected}.ncard = 3 ∧
      {W : Set (Fin 4) |
        (0 : Fin 4) ∈ W ∧ W.ncard = 2 ∧ ((⊤ : SimpleGraph (Fin 4)).induce W).Connected}.ncard ≤
        (3 * 2).choose (2 - 1) ∧
      ({W : Set (Fin 4) |
        (0 : Fin 4) ∈ W ∧ W.ncard = 2 ∧
          ((⊤ : SimpleGraph (Fin 4)).induce W).Connected}.ncard : ℝ) <
        (Real.exp 1 * (3 : ℝ)) ^ 2 := by
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v ≤ 3 := by decide
  have hncard_deg : ∀ v : Fin 4, ((⊤ : SimpleGraph (Fin 4)).neighborSet v).ncard ≤ 3 := fun v ↦
    ((⊤ : SimpleGraph (Fin 4)).ncard_neighborSet v).trans_le (hdeg v)
  have hcount :
      {W : Set (Fin 4) |
        (0 : Fin 4) ∈ W ∧ W.ncard = 2 ∧ ((⊤ : SimpleGraph (Fin 4)).induce W).Connected}.ncard =
        3 := by
    rw [ncard_setOf_connected_induce_eq_ncard_finset,
      ncard_setOf_finset_connected_induce_eq_card_filter]
    decide
  exact ⟨hncard_deg, hcount, ncard_setOf_connected_induce_le_choose 0 hncard_deg (by omega),
    ncard_setOf_connected_induce_lt_exp_mul_pow 0 hncard_deg (by omega) 2⟩

/-- Sharpness of `1 ≤ d` in `SimpleGraph.ncard_setOf_connected_induce_lt_exp_mul_pow`: at `d = 0`
and `w = 1` on `⊥ : SimpleGraph (Fin 1)`, the singleton `{0}` induces a connected subgraph
(so the count equals `1 = (0 * 1).choose 0`), whereas `(Real.exp 1 * 0) ^ 1 = 0 < 1`. -/
theorem not_ncard_setOf_connected_induce_lt_exp_mul_pow_zero :
    (∀ v : Fin 1, ((⊥ : SimpleGraph (Fin 1)).neighborSet v).ncard ≤ 0) ∧
      {W : Set (Fin 1) |
        (0 : Fin 1) ∈ W ∧ W.ncard = 1 ∧ ((⊥ : SimpleGraph (Fin 1)).induce W).Connected}.ncard = 1 ∧
      ¬ (({W : Set (Fin 1) |
        (0 : Fin 1) ∈ W ∧ W.ncard = 1 ∧
          ((⊥ : SimpleGraph (Fin 1)).induce W).Connected}.ncard : ℝ) <
        (Real.exp 1 * (0 : ℝ)) ^ 1) := by
  have hdeg : ∀ v : Fin 1, (⊥ : SimpleGraph (Fin 1)).degree v ≤ 0 := by decide
  have hncard_deg : ∀ v : Fin 1, ((⊥ : SimpleGraph (Fin 1)).neighborSet v).ncard ≤ 0 := fun v ↦
    ((⊥ : SimpleGraph (Fin 1)).ncard_neighborSet v).trans_le (hdeg v)
  have hcount :
      {W : Set (Fin 1) |
        (0 : Fin 1) ∈ W ∧ W.ncard = 1 ∧ ((⊥ : SimpleGraph (Fin 1)).induce W).Connected}.ncard =
        1 := by
    rw [ncard_setOf_connected_induce_eq_ncard_finset,
      ncard_setOf_finset_connected_induce_eq_card_filter]
    decide
  refine ⟨hncard_deg, hcount, ?_⟩
  rw [hcount]
  norm_num

end Witnesses

end SimpleGraph
