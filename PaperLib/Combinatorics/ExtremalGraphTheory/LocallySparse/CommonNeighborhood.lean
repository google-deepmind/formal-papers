module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Density

import Mathlib.Tactic.Linarith

/-!
# Max-Cut Bipartitions and Dependent Random Choice Common Neighborhoods

This module provides graph bipartition and dependent random choice common-neighborhood estimates on
finite vertex subsets of a simple graph `G : SimpleGraph V`:

1. **Max-cut bipartition (`SimpleGraph.exists_bipartition_card_interedges_ge_half`)**: every finite
   simple graph `G` admits a disjoint bipartition `X, Y : Finset V` capturing at least half of all
   edges across the cut (`#G.edgeFinset ≤ 2 * #(G.interedges X Y)`).
2. **Dependent random choice common-neighborhood lemma
   (`SimpleGraph.exists_common_neighborhood_few_light_tuples`)**: given nonempty finsets `X, Y` of
   size at most `n` with sufficiently many interedges (`(C / 2) ^ d * t * n ^ (2 * d - 1) ≤
   #(G.interedges X Y) ^ d`), there exists a subset `U ⊆ Y` of size `L * t < #U` containing
   strictly fewer than `ε₀ * (#U) ^ d` ordered `d`-tuples whose `G`-common neighborhood in `X` has
   size strictly less than `M * t`.
3. **Subset projection bound for light tuples (`SimpleGraph.card_light_subset_lt`)**: transferring a
   bound on light `d`-tuples in `U ^ d` to light `S`-tuples in `U ^ S` for any `S` with `#S ≤ d`.

## Main declarations

- `SimpleGraph.exists_bipartition_card_interedges_ge_half`
- `SimpleGraph.exists_common_neighborhood_few_light_tuples`
- `SimpleGraph.card_light_subset_lt`

## References

* Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, Shumin Sun, *Induced even cycles in locally
  sparse graphs*, arXiv:2411.12659 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

universe u

namespace SimpleGraph

private lemma pow_sum_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {d : ℕ} (hd : 1 ≤ d) :
    (∑ i ∈ s, f i) ^ d ≤ (#s : ℝ) ^ (d - 1) * ∑ i ∈ s, f i ^ d := by
  have hcheb : ∀ m : ℕ, (∑ i ∈ s, f i) * (∑ i ∈ s, f i ^ m) ≤
      (#s : ℝ) * ∑ i ∈ s, f i ^ (m + 1) := by
    intro m
    have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) * (f i ^ m - f j ^ m) := by
      refine sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦ ?_
      rcases le_total (f i) (f j) with hij | hji
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hij)
          (sub_nonpos.mpr (pow_le_pow_left₀ (hf i hi) hij m))
      · exact mul_nonneg (sub_nonneg.mpr hji)
          (sub_nonneg.mpr (pow_le_pow_left₀ (hf j hj) hji m))
    have hexpand : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) * (f i ^ m - f j ^ m)) =
        2 * ((#s : ℝ) * ∑ i ∈ s, f i ^ (m + 1) - (∑ i ∈ s, f i) * ∑ i ∈ s, f i ^ m) := by
      have hterm : ∀ i j, (f i - f j) * (f i ^ m - f j ^ m) =
          (f i ^ (m + 1) + f j ^ (m + 1)) - (f i * f j ^ m + f j * f i ^ m) := by
        intro i j
        rw [pow_succ', pow_succ']
        ring
      calc
        ∑ i ∈ s, ∑ j ∈ s, (f i - f j) * (f i ^ m - f j ^ m)
          = ∑ i ∈ s, ∑ j ∈ s,
              ((f i ^ (m + 1) + f j ^ (m + 1)) - (f i * f j ^ m + f j * f i ^ m)) := by
              simp_rw [hterm]
        _ = (#s : ℝ) * ∑ i ∈ s, f i ^ (m + 1) + (#s : ℝ) * ∑ j ∈ s, f j ^ (m + 1) -
              ((∑ i ∈ s, f i) * ∑ j ∈ s, f j ^ m + (∑ i ∈ s, f i ^ m) * ∑ j ∈ s, f j) := by
              simp_rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul,
                ← mul_sum, ← sum_mul]
              ring
        _ = 2 * ((#s : ℝ) * ∑ i ∈ s, f i ^ (m + 1) - (∑ i ∈ s, f i) * ∑ i ∈ s, f i ^ m) := by
              ring
    linarith
  have hind : ∀ m : ℕ, (∑ i ∈ s, f i) ^ (m + 1) ≤ (#s : ℝ) ^ m * ∑ i ∈ s, f i ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        (∑ i ∈ s, f i) ^ (m + 2)
          = (∑ i ∈ s, f i) * (∑ i ∈ s, f i) ^ (m + 1) := by rw [pow_succ']
        _ ≤ (∑ i ∈ s, f i) * ((#s : ℝ) ^ m * ∑ i ∈ s, f i ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left ih (sum_nonneg hf)
        _ = (#s : ℝ) ^ m * ((∑ i ∈ s, f i) * ∑ i ∈ s, f i ^ (m + 1)) := by ring
        _ ≤ (#s : ℝ) ^ m * ((#s : ℝ) * ∑ i ∈ s, f i ^ (m + 2)) :=
            mul_le_mul_of_nonneg_left (hcheb (m + 1)) (by positivity)
        _ = (#s : ℝ) ^ (m + 1) * ∑ i ∈ s, f i ^ (m + 2) := by rw [pow_succ]; ring
  have hd1 : d - 1 + 1 = d := by omega
  simpa [hd1] using hind (d - 1)

private lemma card_interedges_eq_sum_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    #(G.interedges A B) = ∑ a ∈ A, #(B.filter (G.Adj a)) := by
  simp_rw [interedges_def, card_filter, sum_product]

private lemma card_interedges_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    #(G.interedges A B) = #(G.interedges B A) :=
  have := G.symm
  Rel.card_interedges_comm A B

/-- **Max-cut bipartition bound**: every finite simple graph `G` admits a disjoint bipartition
`Disjoint X Y` of its vertex set such that `#G.edgeFinset ≤ 2 * #(G.interedges X Y)`. -/
theorem exists_bipartition_card_interedges_ge_half {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ X Y : Finset V, Disjoint X Y ∧ #G.edgeFinset ≤ 2 * #(G.interedges X Y) := by
  classical
  obtain ⟨X, -, hmax⟩ := exists_max_image univ (fun S : Finset V ↦ #(G.interedges S (univ \ S)))
    ⟨∅, mem_univ ∅⟩
  let Y : Finset V := univ \ X
  have hdisj : Disjoint X Y := disjoint_sdiff_self_right
  have hunion : X ∪ Y = univ := union_sdiff_of_subset (subset_univ X)
  have hX_flip : ∀ x ∈ X, #(X.filter (G.Adj x)) ≤ #(Y.filter (G.Adj x)) := by
    intro x hx
    have hcompl : univ \ (X.erase x) = insert x Y := by
      ext v
      simp only [Y, mem_sdiff, mem_univ, true_and, mem_erase, mem_insert]
      by_cases hvx : v = x
      · simp [hvx]
      · simp [hvx]
    have hxY : x ∉ Y := fun hy ↦ (mem_sdiff.mp hy).2 hx
    have hle : #(G.interedges (X.erase x) (univ \ X.erase x)) ≤ #(G.interedges X Y) :=
      hmax (X.erase x) (mem_univ _)
    rw [hcompl] at hle
    have h1 : #(G.interedges X Y) = #(Y.filter (G.Adj x)) + #(G.interedges (X.erase x) Y) := by
      conv_lhs => rw [← insert_erase hx]
      rw [card_interedges_eq_sum_filter, sum_insert (notMem_erase x X),
        ← card_interedges_eq_sum_filter]
    have h2 : #(G.interedges (X.erase x) (insert x Y)) =
        #(X.filter (G.Adj x)) + #(G.interedges (X.erase x) Y) := by
      rw [card_interedges_comm, card_interedges_eq_sum_filter, sum_insert hxY,
        ← card_interedges_eq_sum_filter, card_interedges_comm]
      have herase : (X.erase x).filter (G.Adj x) = X.filter (G.Adj x) := by
        ext v
        simp only [mem_filter, mem_erase]
        exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨(G.ne_of_adj h.2).symm, h.1⟩, h.2⟩⟩
      rw [herase]
    omega
  have hY_flip : ∀ y ∈ Y, #(Y.filter (G.Adj y)) ≤ #(X.filter (G.Adj y)) := by
    intro y hy
    have hyX : y ∉ X := (mem_sdiff.mp hy).2
    have hcompl : univ \ insert y X = Y.erase y := by
      ext v
      simp only [Y, mem_sdiff, mem_univ, true_and, mem_insert, mem_erase]
      tauto
    have hle : #(G.interedges (insert y X) (univ \ insert y X)) ≤ #(G.interedges X Y) :=
      hmax (insert y X) (mem_univ _)
    rw [hcompl] at hle
    have h1 : #(G.interedges X Y) = #(X.filter (G.Adj y)) + #(G.interedges X (Y.erase y)) := by
      conv_lhs => rw [← insert_erase hy]
      rw [card_interedges_comm, card_interedges_eq_sum_filter, sum_insert (notMem_erase y Y),
        ← card_interedges_eq_sum_filter, card_interedges_comm]
    have h2 : #(G.interedges (insert y X) (Y.erase y)) =
        #(Y.filter (G.Adj y)) + #(G.interedges X (Y.erase y)) := by
      rw [card_interedges_eq_sum_filter, sum_insert hyX, ← card_interedges_eq_sum_filter]
      have herase : (Y.erase y).filter (G.Adj y) = Y.filter (G.Adj y) := by
        ext v
        simp only [mem_filter, mem_erase]
        exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨(G.ne_of_adj h.2).symm, h.1⟩, h.2⟩⟩
      rw [herase]
    omega
  have hdeg_split : ∀ v : V, G.degree v = #(X.filter (G.Adj v)) + #(Y.filter (G.Adj v)) := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset v = univ.filter (G.Adj v) := by
      ext w
      simp [mem_neighborFinset]
    rw [hnf, ← hunion, filter_union,
      card_union_of_disjoint (disjoint_filter_filter hdisj)]
  have hsum_deg : 2 * #G.edgeFinset ≤ 4 * #(G.interedges X Y) := by
    calc
      2 * #G.edgeFinset
        = ∑ v : V, G.degree v := (G.sum_degrees_eq_twice_card_edges).symm
      _ = ∑ v ∈ X ∪ Y, G.degree v := by rw [hunion]
      _ = (∑ x ∈ X, G.degree x) + ∑ y ∈ Y, G.degree y := sum_union hdisj
      _ ≤ (∑ x ∈ X, 2 * #(Y.filter (G.Adj x))) + ∑ y ∈ Y, 2 * #(X.filter (G.Adj y)) := by
          gcongr with x hx y hy
          · have := hX_flip x hx; rw [hdeg_split x]; omega
          · have := hY_flip y hy; rw [hdeg_split y]; omega
      _ = 2 * #(G.interedges X Y) + 2 * #(G.interedges Y X) := by
          rw [← mul_sum, ← mul_sum, card_interedges_eq_sum_filter, card_interedges_eq_sum_filter]
      _ = 4 * #(G.interedges X Y) := by
          rw [card_interedges_comm G Y X]; ring
  exact ⟨X, Y, hdisj, by omega⟩

private lemma sum_common_neighborhood_pow_bounds {V : Type u}
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} (hX_ne : X.Nonempty)
    (hY_ne : Y.Nonempty) {d : ℕ} (hd : 1 ≤ d) {n t C L : ℝ} (ht : 0 < t)
    (hL : 0 ≤ L) (hC : 2 < C) (hX_le_n : (#X : ℝ) ≤ n) (hY_le_n : (#Y : ℝ) ≤ n)
    (heXY : (C / 2) ^ d * t * n ^ (2 * d - 1) ≤ (#(G.interedges X Y) : ℝ) ^ d)
    (hC_L : 2 * L < (C / 2) ^ d) :
    2 * (L * t) ^ d * (#X : ℝ) ^ d <
      (∑ ω ∈ Fintype.piFinset (fun _ : Fin d ↦ X),
        (#(Y.filter fun y ↦ ∀ i : Fin d, G.Adj (ω i) y) : ℝ) ^ d) ∧
    (C / 2) ^ (d ^ 2) * t ^ d * (#Y : ℝ) ^ d ≤
      ∑ ω ∈ Fintype.piFinset (fun _ : Fin d ↦ X),
        (#(Y.filter fun y ↦ ∀ i : Fin d, G.Adj (ω i) y) : ℝ) ^ d := by
  let Ω : Finset (Fin d → V) := Fintype.piFinset fun _ : Fin d ↦ X
  let U : (Fin d → V) → Finset V := fun ω ↦ Y.filter fun y ↦ ∀ i : Fin d, G.Adj (ω i) y
  change 2 * (L * t) ^ d * (#X : ℝ) ^ d < (∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d) ∧
    (C / 2) ^ (d ^ 2) * t ^ d * (#Y : ℝ) ^ d ≤ ∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d
  classical
  have hΩ_card : (#Ω : ℝ) = (#X : ℝ) ^ d := by simp [Ω, Fintype.card_piFinset]
  have hX_pos : 0 < (#X : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
  have hY_pos : 0 < (#Y : ℝ) := Nat.cast_pos.mpr hY_ne.card_pos
  have hn : 0 < n := hX_pos.trans_le hX_le_n
  have hS1_eq : ∑ ω ∈ Ω, (#(U ω) : ℝ) = ∑ y ∈ Y, (#(X.filter (G.Adj y)) : ℝ) ^ d := by
    have hnat : ∑ ω ∈ Ω, #(U ω) = ∑ y ∈ Y, #(X.filter (G.Adj y)) ^ d := by
      have hU_card : ∀ ω ∈ Ω, #(U ω) = ∑ y ∈ Y, if ∀ i : Fin d, G.Adj (ω i) y then 1 else 0 :=
        fun ω _ ↦ card_filter _ _
      rw [sum_congr rfl hU_card, sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [← card_filter]
      have hpi : Ω.filter (fun ω ↦ ∀ i : Fin d, G.Adj (ω i) y) =
          Fintype.piFinset fun _ : Fin d ↦ X.filter (G.Adj y) := by
        ext ω
        simp [Ω, Fintype.mem_piFinset, G.adj_comm, forall_and]
      rw [hpi, Fintype.card_piFinset, prod_const, card_fin]
    exact_mod_cast hnat
  let S₁ : ℝ := ∑ ω ∈ Ω, (#(U ω) : ℝ)
  have hS1_nonneg : 0 ≤ S₁ := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have heXY_pow : (#(G.interedges X Y) : ℝ) ^ d ≤ (#Y : ℝ) ^ (d - 1) * S₁ := by
    have he_sum : (#(G.interedges X Y) : ℝ) = ∑ y ∈ Y, (#(X.filter (G.Adj y)) : ℝ) := by
      rw [card_interedges_comm, card_interedges_eq_sum_filter, Nat.cast_sum]
    rw [he_sum]
    simpa [S₁, hS1_eq] using
      pow_sum_le_card_pow_mul_sum_pow Y (fun y ↦ (#(X.filter (G.Adj y)) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) hd
  have hS1_lower : (C / 2) ^ d * t * (#X : ℝ) ^ d ≤ S₁ := by
    have hXY_n : (#Y : ℝ) ^ (d - 1) * (#X : ℝ) ^ d ≤ n ^ (2 * d - 1) := by
      calc
        (#Y : ℝ) ^ (d - 1) * (#X : ℝ) ^ d ≤ n ^ (d - 1) * n ^ d := by gcongr
        _ = n ^ (2 * d - 1) := by rw [← pow_add]; congr 1; omega
    have hmul : (#Y : ℝ) ^ (d - 1) * ((C / 2) ^ d * t * (#X : ℝ) ^ d) ≤
        (#Y : ℝ) ^ (d - 1) * S₁ := by
      calc
        (#Y : ℝ) ^ (d - 1) * ((C / 2) ^ d * t * (#X : ℝ) ^ d)
          = (C / 2) ^ d * t * ((#Y : ℝ) ^ (d - 1) * (#X : ℝ) ^ d) := by ring
        _ ≤ (C / 2) ^ d * t * n ^ (2 * d - 1) := by gcongr
        _ ≤ (#(G.interedges X Y) : ℝ) ^ d := heXY
        _ ≤ (#Y : ℝ) ^ (d - 1) * S₁ := heXY_pow
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hS1_pow_le : S₁ ^ d ≤ ((#X : ℝ) ^ d) ^ (d - 1) * ∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d := by
    simpa [S₁, hΩ_card] using
      pow_sum_le_card_pow_mul_sum_pow Ω (fun ω ↦ (#(U ω) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hd
  refine ⟨?_, ?_⟩
  · have h2Lt : 2 * L * t * (#X : ℝ) ^ d < S₁ :=
      (by gcongr : 2 * L * t * (#X : ℝ) ^ d < (C / 2) ^ d * t * (#X : ℝ) ^ d).trans_le hS1_lower
    have hpow_lt : (2 * L * t * (#X : ℝ) ^ d) ^ d < S₁ ^ d :=
      pow_lt_pow_left₀ h2Lt (by positivity) (by omega)
    have h2_le_pow : (2 : ℝ) ≤ 2 ^ d := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd)
    have h2_split : 2 * (L * t) ^ d * ((#X : ℝ) ^ d) ^ d ≤ (2 * L * t * (#X : ℝ) ^ d) ^ d := by
      calc
        2 * (L * t) ^ d * ((#X : ℝ) ^ d) ^ d
          ≤ 2 ^ d * (L * t) ^ d * ((#X : ℝ) ^ d) ^ d := by gcongr
        _ = (2 * L * t * (#X : ℝ) ^ d) ^ d := by ring
    have hxd : ((#X : ℝ) ^ d) ^ (d - 1) * (#X : ℝ) ^ d = ((#X : ℝ) ^ d) ^ d := by
      rw [← pow_succ]; congr 1; omega
    have hchain : ((#X : ℝ) ^ d) ^ (d - 1) * (2 * (L * t) ^ d * (#X : ℝ) ^ d) <
        ((#X : ℝ) ^ d) ^ (d - 1) * ∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d := by
      calc
        ((#X : ℝ) ^ d) ^ (d - 1) * (2 * (L * t) ^ d * (#X : ℝ) ^ d)
          = 2 * (L * t) ^ d * (((#X : ℝ) ^ d) ^ (d - 1) * (#X : ℝ) ^ d) := by ring
        _ = 2 * (L * t) ^ d * ((#X : ℝ) ^ d) ^ d := by rw [hxd]
        _ ≤ (2 * L * t * (#X : ℝ) ^ d) ^ d := h2_split
        _ < S₁ ^ d := hpow_lt
        _ ≤ ((#X : ℝ) ^ d) ^ (d - 1) * ∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d := hS1_pow_le
    exact lt_of_mul_lt_mul_left hchain (by positivity)
  · let P : ℝ := (#Y : ℝ) ^ ((d - 1) * d) * (#X : ℝ) ^ (d * (d - 1))
    have hP_le_n : P * (#Y : ℝ) ^ d ≤ n ^ ((2 * d - 1) * d) := by
      have hexp1 : (d - 1) * d + d = d * d := by
        obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        simp only [add_tsub_cancel_right]; ring
      have hexp2 : d * d + d * (d - 1) = (2 * d - 1) * d := by
        obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, add_tsub_cancel_right]; ring
      calc
        P * (#Y : ℝ) ^ d
          = ((#Y : ℝ) ^ ((d - 1) * d) * (#Y : ℝ) ^ d) * (#X : ℝ) ^ (d * (d - 1)) := by
              dsimp [P]; ring
        _ = (#Y : ℝ) ^ (d * d) * (#X : ℝ) ^ (d * (d - 1)) := by rw [← pow_add, hexp1]
        _ ≤ n ^ (d * d) * n ^ (d * (d - 1)) := by gcongr
        _ = n ^ ((2 * d - 1) * d) := by rw [← pow_add, hexp2]
    have he_d2 : (C / 2) ^ (d ^ 2) * t ^ d * n ^ ((2 * d - 1) * d) ≤
        ((#(G.interedges X Y) : ℝ) ^ d) ^ d := by
      calc
        (C / 2) ^ (d ^ 2) * t ^ d * n ^ ((2 * d - 1) * d)
          = ((C / 2) ^ d * t * n ^ (2 * d - 1)) ^ d := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, sq]
        _ ≤ ((#(G.interedges X Y) : ℝ) ^ d) ^ d := pow_le_pow_left₀ (by positivity) heXY d
    have he_S1_d : ((#(G.interedges X Y) : ℝ) ^ d) ^ d ≤ P * ∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d := by
      calc
        ((#(G.interedges X Y) : ℝ) ^ d) ^ d
          ≤ ((#Y : ℝ) ^ (d - 1) * S₁) ^ d := pow_le_pow_left₀ (by positivity) heXY_pow d
        _ = (#Y : ℝ) ^ ((d - 1) * d) * S₁ ^ d := by rw [mul_pow, ← pow_mul]
        _ ≤ (#Y : ℝ) ^ ((d - 1) * d) *
              (((#X : ℝ) ^ d) ^ (d - 1) * ∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d) := by gcongr
        _ = P * ∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d := by dsimp [P]; rw [← pow_mul]; ring
    have hmul : P * ((C / 2) ^ (d ^ 2) * t ^ d * (#Y : ℝ) ^ d) ≤
        P * ∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d := by
      calc
        P * ((C / 2) ^ (d ^ 2) * t ^ d * (#Y : ℝ) ^ d)
          = (C / 2) ^ (d ^ 2) * t ^ d * (P * (#Y : ℝ) ^ d) := by ring
        _ ≤ (C / 2) ^ (d ^ 2) * t ^ d * n ^ ((2 * d - 1) * d) := by gcongr
        _ ≤ ((#(G.interedges X Y) : ℝ) ^ d) ^ d := he_d2
        _ ≤ P * ∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d := he_S1_d
    exact le_of_mul_le_mul_left hmul (by positivity)

/-- **Dependent random choice common-neighborhood lemma**: given nonempty vertex finsets `X, Y` of
sizes at most `n` in `G` with `1 ≤ d`, `0 < t`, `0 < M`, `0 ≤ L`, `0 < ε₀`, `2 < C`,
`(C / 2) ^ d * t * n ^ (2 * d - 1) ≤ #(G.interedges X Y) ^ d`, `2 * L < (C / 2) ^ d`, and
`M ^ d < (1 / 2) * ε₀ * (C / 2) ^ (d ^ 2)`, there exists `U ⊆ Y` of cardinality `L * t < #U`
containing strictly fewer than `ε₀ * (#U) ^ d` ordered `d`-tuples `τ : Fin d → V` whose `G`-common
neighborhood in `X` has size strictly less than `M * t`. -/
theorem exists_common_neighborhood_few_light_tuples {V : Type u}
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} (hX_ne : X.Nonempty)
    (hY_ne : Y.Nonempty) {d : ℕ} (hd : 1 ≤ d) {n t C M L ε₀ : ℝ} (ht : 0 < t)
    (hM : 0 < M) (hL : 0 ≤ L) (hε₀ : 0 < ε₀) (hC : 2 < C)
    (hX_le_n : (#X : ℝ) ≤ n) (hY_le_n : (#Y : ℝ) ≤ n)
    (heXY : (C / 2) ^ d * t * n ^ (2 * d - 1) ≤ (#(G.interedges X Y) : ℝ) ^ d)
    (hC_L : 2 * L < (C / 2) ^ d)
    (hC_M : M ^ d < (1 / 2) * ε₀ * (C / 2) ^ (d ^ 2)) :
    ∃ U : Finset V, U ⊆ Y ∧ L * t < (#U : ℝ) ∧
      (#((Fintype.piFinset fun _ : Fin d ↦ U).filter fun τ : Fin d → V ↦
        (#(X.filter fun x ↦ ∀ j : Fin d, G.Adj x (τ j)) : ℝ) < M * t) : ℝ) <
          ε₀ * (#U : ℝ) ^ d := by
  let Ω : Finset (Fin d → V) := Fintype.piFinset fun _ : Fin d ↦ X
  let U : (Fin d → V) → Finset V := fun ω ↦ Y.filter fun y ↦ ∀ i : Fin d, G.Adj (ω i) y
  obtain ⟨hU_gt_L, hsum_Ud_lower⟩ :=
    sum_common_neighborhood_pow_bounds G hX_ne hY_ne hd ht hL hC hX_le_n hY_le_n heXY hC_L
  classical
  have hΩ_card : (#Ω : ℝ) = (#X : ℝ) ^ d := by simp [Ω, Fintype.card_piFinset]
  have hY_pos : 0 < (#Y : ℝ) := Nat.cast_pos.mpr hY_ne.card_pos
  let Light : (Fin d → V) → Finset (Fin d → V) := fun ω ↦
    (Fintype.piFinset fun _ : Fin d ↦ U ω).filter fun τ ↦
      (#(X.filter fun x ↦ ∀ j : Fin d, G.Adj x (τ j)) : ℝ) < M * t
  have hL_term : ε₀ * (L * t) ^ d * (#X : ℝ) ^ d <
      (ε₀ / 2) * ∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d := by
    have hmul_eps := mul_lt_mul_of_pos_left hU_gt_L (show 0 < ε₀ / 2 by positivity)
    linarith
  have hLight_sum_le : ∑ ω ∈ Ω, (#(Light ω) : ℝ) ≤ (#Y : ℝ) ^ d * (M * t) ^ d := by
    let AllLight : Finset (Fin d → V) :=
      (Fintype.piFinset fun _ : Fin d ↦ Y).filter fun τ ↦
        (#(X.filter fun x ↦ ∀ j : Fin d, G.Adj x (τ j)) : ℝ) < M * t
    have hswap : ∑ ω ∈ Ω, #(Light ω) =
        ∑ τ ∈ AllLight, #(X.filter fun x ↦ ∀ j : Fin d, G.Adj x (τ j)) ^ d := by
      have hmem : ∀ ω ∈ Ω,
          #(Light ω) = ∑ τ ∈ AllLight, if ∀ i j : Fin d, G.Adj (ω i) (τ j) then 1 else 0 := by
        intro ω _
        rw [← card_filter]
        congr 1
        ext τ
        simp only [Light, AllLight, U, mem_filter, Fintype.mem_piFinset]
        exact ⟨fun h ↦ ⟨⟨fun j ↦ (h.1 j).1, h.2⟩, fun i j ↦ (h.1 j).2 i⟩,
          fun h ↦ ⟨fun j ↦ ⟨h.1.1 j, fun i ↦ h.2 i j⟩, h.1.2⟩⟩
      rw [sum_congr rfl hmem, sum_comm]
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [← card_filter]
      have hpi : Ω.filter (fun ω ↦ ∀ i j : Fin d, G.Adj (ω i) (τ j)) =
          Fintype.piFinset fun _ : Fin d ↦ X.filter fun x ↦ ∀ j : Fin d, G.Adj x (τ j) := by
        ext ω
        simp [Ω, Fintype.mem_piFinset, forall_and]
      rw [hpi, Fintype.card_piFinset, prod_const, card_fin]
    have hreal_eq : ∑ ω ∈ Ω, (#(Light ω) : ℝ) =
        ∑ τ ∈ AllLight, (#(X.filter fun x ↦ ∀ j : Fin d, G.Adj x (τ j)) : ℝ) ^ d := by
      exact_mod_cast hswap
    have hall_card : (#AllLight : ℝ) ≤ (#Y : ℝ) ^ d :=
      (Nat.cast_le.mpr (card_filter_le _ _)).trans_eq (by simp [Fintype.card_piFinset])
    rw [hreal_eq]
    calc
      ∑ τ ∈ AllLight, (#(X.filter fun x ↦ ∀ j : Fin d, G.Adj x (τ j)) : ℝ) ^ d
        ≤ ∑ _τ ∈ AllLight, (M * t) ^ d :=
          sum_le_sum fun τ hτ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (mem_filter.mp hτ).2.le d
      _ = (#AllLight : ℝ) * (M * t) ^ d := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (#Y : ℝ) ^ d * (M * t) ^ d := by gcongr
  have hLight_term : ∑ ω ∈ Ω, (#(Light ω) : ℝ) < (ε₀ / 2) * ∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d := by
    calc
      ∑ ω ∈ Ω, (#(Light ω) : ℝ)
        ≤ (#Y : ℝ) ^ d * (M * t) ^ d := hLight_sum_le
      _ = M ^ d * (t ^ d * (#Y : ℝ) ^ d) := by ring
      _ < ((1 / 2) * ε₀ * (C / 2) ^ (d ^ 2)) * (t ^ d * (#Y : ℝ) ^ d) := by gcongr
      _ = (ε₀ / 2) * ((C / 2) ^ (d ^ 2) * t ^ d * (#Y : ℝ) ^ d) := by ring
      _ ≤ (ε₀ / 2) * ∑ ω ∈ Ω, (#(U ω) : ℝ) ^ d := by gcongr
  have hsum_strict : ∑ ω ∈ Ω, (ε₀ * (L * t) ^ d + (#(Light ω) : ℝ)) <
      ∑ ω ∈ Ω, (ε₀ * (#(U ω) : ℝ) ^ d) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hΩ_card, ← mul_sum]
    have hcomm : (#X : ℝ) ^ d * (ε₀ * (L * t) ^ d) = ε₀ * (L * t) ^ d * (#X : ℝ) ^ d := by ring
    rw [hcomm]
    linarith
  have hexists : ∃ ω₀ ∈ Ω, ε₀ * (L * t) ^ d + (#(Light ω₀) : ℝ) < ε₀ * (#(U ω₀) : ℝ) ^ d := by
    by_contra! hle
    exact (sum_le_sum hle).not_gt hsum_strict
  obtain ⟨ω₀, -, hω₀⟩ := hexists
  refine ⟨U ω₀, filter_subset _ Y, ?_, ?_⟩
  · have hLight_nonneg : 0 ≤ (#(Light ω₀) : ℝ) := Nat.cast_nonneg _
    have hpow_lt : (L * t) ^ d < (#(U ω₀) : ℝ) ^ d :=
      lt_of_mul_lt_mul_left (by linarith : ε₀ * (L * t) ^ d < ε₀ * (#(U ω₀) : ℝ) ^ d) hε₀.le
    by_contra! hle
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hle d).not_gt hpow_lt
  · have hLt_nonneg : 0 ≤ ε₀ * (L * t) ^ d := by positivity
    linarith

/-- **Subset projection bound for light tuples**: if `0 < (#U : ℝ)` and strictly fewer than
`ε₀ * (#U) ^ d` ordered `d`-tuples in `U ^ d` have `G`-common neighborhood in `X` of size strictly
less than `M * t`, then for every subset `S : Finset (Fin b₀)` with `#S ≤ d`, strictly fewer than
`ε₀ * (#U) ^ (#S)` ordered `S`-tuples in `U ^ S` have `G`-common neighborhood in `X` of size
strictly less than `M * t`. -/
theorem card_light_subset_lt {V : Type*} {b₀ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {X U : Finset V} (hU_pos : 0 < (#U : ℝ))
    {d : ℕ} {M t ε₀ : ℝ}
    (hLight_d : (#((Fintype.piFinset fun _ : Fin d ↦ U).filter fun τ : Fin d → V ↦
      (#(X.filter fun x ↦ ∀ j : Fin d, G.Adj x (τ j)) : ℝ) < M * t) : ℝ) < ε₀ * (#U : ℝ) ^ d)
    (S : Finset (Fin b₀)) (hS : #S ≤ d) :
    (#((Fintype.piFinset fun _ : S ↦ U).filter fun σ : S → V ↦
      (#(X.filter fun x ↦ ∀ s : S, G.Adj x (σ s)) : ℝ) < M * t) : ℝ) <
        ε₀ * (#U : ℝ) ^ (#S) := by
  classical
  let r := #S
  have heS : Fintype.card S = r := Fintype.card_coe S
  let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq heS).symm
  let LightS := (Fintype.piFinset fun _ : S ↦ U).filter fun σ : S → V ↦
    (#(X.filter fun x ↦ ∀ s : S, G.Adj x (σ s)) : ℝ) < M * t
  let Pad := Fintype.piFinset fun _ : Fin (d - r) ↦ U
  let LightD := (Fintype.piFinset fun _ : Fin d ↦ U).filter fun τ : Fin d → V ↦
    (#(X.filter fun x ↦ ∀ j : Fin d, G.Adj x (τ j)) : ℝ) < M * t
  let extMap : (S → V) × (Fin (d - r) → V) → (Fin d → V) := fun p k ↦
    if hk : k.val < r then p.1 (eS ⟨k.val, hk⟩) else p.2 ⟨k.val - r, by omega⟩
  have hinj : #(LightS ×ˢ Pad) ≤ #LightD := by
    refine card_le_card_of_injOn extMap ?_ ?_
    · intro p hp
      rcases mem_product.mp hp with ⟨hp1, hp2⟩
      rw [mem_filter, Fintype.mem_piFinset] at hp1
      rw [Fintype.mem_piFinset] at hp2
      rw [mem_coe, mem_filter, Fintype.mem_piFinset]
      refine ⟨fun k ↦ ?_, ?_⟩
      · dsimp [extMap]
        split_ifs with hk
        · exact hp1.1 _
        · exact hp2 _
      · have hsub : (X.filter fun x ↦ ∀ j : Fin d, G.Adj x (extMap p j)) ⊆
            X.filter fun x ↦ ∀ s : S, G.Adj x (p.1 s) := by
          intro x hx
          rcases mem_filter.mp hx with ⟨hxX, hxj⟩
          refine mem_filter.mpr ⟨hxX, fun s ↦ ?_⟩
          let i : Fin r := eS.symm s
          have hik : i.val < d := i.isLt.trans_le hS
          have hval := hxj ⟨i.val, hik⟩
          simpa [extMap, i.isLt, i] using hval
        exact (Nat.cast_le.mpr (card_le_card hsub)).trans_lt hp1.2
    · intro p₁ _ p₂ _ heq
      apply Prod.ext
      · ext s
        let i : Fin r := eS.symm s
        have hik : i.val < d := i.isLt.trans_le hS
        have hval := congrFun heq ⟨i.val, hik⟩
        simpa [extMap, i.isLt, i] using hval
      · ext j
        have hjk : r + j.val < d := by omega
        have hnot : ¬ (r + j.val < r) := by omega
        have hval := congrFun heq ⟨r + j.val, hjk⟩
        have hsub_eq : (⟨r + j.val - r, by omega⟩ : Fin (d - r)) = j := by
          ext; dsimp; omega
        simpa [extMap, hnot, hsub_eq] using hval
  have hPad_card : (#Pad : ℝ) = (#U : ℝ) ^ (d - r) := by
    simp [Pad, Fintype.card_piFinset]
  have hmul : (#LightS : ℝ) * (#U : ℝ) ^ (d - r) < (ε₀ * (#U : ℝ) ^ r) * (#U : ℝ) ^ (d - r) := by
    have h1 : (#LightS : ℝ) * (#Pad : ℝ) ≤ (#LightD : ℝ) := by
      simpa [card_product] using (Nat.cast_le.mpr hinj : (#(LightS ×ˢ Pad) : ℝ) ≤ (#LightD : ℝ))
    rw [hPad_card] at h1
    calc
      (#LightS : ℝ) * (#U : ℝ) ^ (d - r)
        ≤ (#LightD : ℝ) := h1
      _ < ε₀ * (#U : ℝ) ^ d := hLight_d
      _ = (ε₀ * (#U : ℝ) ^ r) * (#U : ℝ) ^ (d - r) := by
          rw [mul_assoc, ← pow_add, show r + (d - r) = d by omega]
  exact lt_of_mul_lt_mul_right hmul (by positivity)

end SimpleGraph
