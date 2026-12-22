module

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-!
# Independent Tuples in Locally Sparse Graphs

This module establishes the Fox–Nenadov–Pham independent tuple lemma for `(c, t)`-locally sparse
graphs (`SimpleGraph.IsLocallySparse`) together with helper API characterizing when the range of
a tuple is an independent set:

1. **Independent ranges of tuples**: `SimpleGraph.isIndepSet_range_iff` equates
   `G.IsIndepSet (Set.range x)` with pairwise non-adjacency of coordinates `x i` and `x j`, and
   `SimpleGraph.instDecidableIsIndepSetRange` provides a scoped `Decidable` instance
   (`open scoped SimpleGraph`) for finite index types and decidable graph adjacency.
2. **Fox–Nenadov–Pham independent tuple lemma**: in a `(c, t)`-locally sparse graph `G` with
   `0 < c ≤ 1 / 2` and `1 ≤ t`, for `2 ≤ k`, `(k : ℝ) ^ 2 * (c ^ (k ^ 2))⁻¹ * t ≤ m`, and any
   `k` finite vertex subsets `F : Fin k → Finset V` of sizes `#(F i) ≥ m`, at least
   `c ^ (k ^ 2) * ∏ i, #(F i)` tuples `x ∈ Fintype.piFinset F` are injective and have
   `G`-independent range (`SimpleGraph.card_independent_tuples_ge_of_isLocallySparse`), yielding
   in particular at least one injective independent transversal
   (`SimpleGraph.exists_injective_isIndepSet_of_isLocallySparse`).

All proofs use only the standard Lean axioms.

## Main declarations

- `SimpleGraph.isIndepSet_range_iff`, `SimpleGraph.instDecidableIsIndepSetRange`.
- `SimpleGraph.card_independent_tuples_ge_of_isLocallySparse`,
  `SimpleGraph.exists_injective_isIndepSet_of_isLocallySparse`.

## References

* Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, Shumin Sun, *Induced even cycles in locally
  sparse graphs*, arXiv:2411.12659 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-- For any map `x : ι → V`, its range `Set.range x` is an independent set in `G` if and only if
no two coordinates `x i` and `x j` are adjacent in `G`. -/
theorem isIndepSet_range_iff {ι V : Type*} {G : SimpleGraph V} {x : ι → V} :
    G.IsIndepSet (Set.range x) ↔ ∀ i j : ι, ¬ G.Adj (x i) (x j) := by
  constructor
  · intro h i j hadj
    exact h ⟨i, rfl⟩ ⟨j, rfl⟩ (G.ne_of_adj hadj) hadj
  · rintro h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact h i j

/-- Scoped decidability (`open scoped SimpleGraph`) of `G.IsIndepSet (Set.range x)` for a tuple
`x : ι → V` indexed by a `Fintype` into a simple graph with decidable adjacency. -/
scoped instance instDecidableIsIndepSetRange {ι V : Type*} [Fintype ι] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ι → V) : Decidable (G.IsIndepSet (Set.range x)) :=
  decidable_of_iff (∀ i j : ι, ¬ G.Adj (x i) (x j)) isIndepSet_range_iff.symm

private lemma exists_good_head_subset_of_isLocallySparse {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c t m : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    (ht : 1 ≤ t) (hG : G.IsLocallySparse c t) {k n : ℕ} (hk : 2 ≤ k) (hn_pos : 0 < n)
    (hnk : n + 1 ≤ k) (hm : (k : ℝ) ^ 2 * (c ^ (k ^ 2))⁻¹ * t ≤ m)
    (U : Fin (n + 1) → Finset V)
    (hU : ∀ j : Fin (n + 1), (c / 2) ^ (k - (n + 1)) * m ≤ (#(U j) : ℝ)) :
    ∃ Good₀ ⊆ U 0, c * (#(U 0) : ℝ) ≤ (#Good₀ : ℝ) ∧
      ∀ v ∈ Good₀, ∀ i : Fin n,
        (c / 2) * (#(U i.succ) : ℝ) ≤
          (#((U i.succ).filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w) : ℝ) := by
  have hc_le1 : c ≤ 1 := hc1.trans (by norm_num)
  have hc2_le : c ^ 2 ≤ c / 2 := by nlinarith
  have hcinv_ge : 2 ≤ c⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hc0]
    linarith
  have hU_large : ∀ j : Fin (n + 1), (k : ℝ) ^ 2 * (c⁻¹ ^ 4) * t ≤ (#(U j) : ℝ) := by
    intro j
    have hr_le : k - (n + 1) ≤ k - 2 := by omega
    have hpow1 : (c / 2) ^ (k - 2) ≤ (c / 2) ^ (k - (n + 1)) :=
      pow_le_pow_of_le_one (by positivity) (by linarith) hr_le
    have hpow2 : (c ^ 2) ^ (k - 2) ≤ (c / 2) ^ (k - 2) :=
      pow_le_pow_left₀ (by positivity) hc2_le _
    have hexp_le : 2 * (k - 2) + 4 ≤ k ^ 2 := by
      have hk2 : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
      have hsub : 2 * (k - 2) + 4 = 2 * k := by omega
      nlinarith
    have hpow3 : c ^ (k ^ 2) ≤ c ^ (2 * (k - 2) + 4) :=
      pow_le_pow_of_le_one hc0.le hc_le1 hexp_le
    have hinv_le : (c ^ 4)⁻¹ ≤ c ^ (2 * (k - 2)) * (c ^ (k ^ 2))⁻¹ := by
      rw [pow_add] at hpow3
      have hck_pos : 0 < c ^ (k ^ 2) := pow_pos hc0 _
      have hc4_pos : 0 < c ^ 4 := pow_pos hc0 _
      rw [inv_le_iff_one_le_mul₀ hc4_pos]
      calc
        1 = c ^ (k ^ 2) * (c ^ (k ^ 2))⁻¹ := (mul_inv_cancel₀ hck_pos.ne').symm
        _ ≤ (c ^ (2 * (k - 2)) * c ^ 4) * (c ^ (k ^ 2))⁻¹ := by gcongr
        _ = (c ^ (2 * (k - 2)) * (c ^ (k ^ 2))⁻¹) * c ^ 4 := by ring
    have hstep : c ^ (2 * (k - 2)) ≤ (c / 2) ^ (k - (n + 1)) := by
      rw [pow_mul]
      exact hpow2.trans hpow1
    calc
      (k : ℝ) ^ 2 * (c⁻¹ ^ 4) * t
        = (k : ℝ) ^ 2 * t * (c ^ 4)⁻¹ := by rw [inv_pow]; ring
      _ ≤ (k : ℝ) ^ 2 * t * (c ^ (2 * (k - 2)) * (c ^ (k ^ 2))⁻¹) := by gcongr
      _ ≤ (k : ℝ) ^ 2 * t * ((c / 2) ^ (k - (n + 1)) * (c ^ (k ^ 2))⁻¹) := by gcongr
      _ = (c / 2) ^ (k - (n + 1)) * ((k : ℝ) ^ 2 * (c ^ (k ^ 2))⁻¹ * t) := by ring
      _ ≤ (c / 2) ^ (k - (n + 1)) * m := by gcongr
      _ ≤ (#(U j) : ℝ) := hU j
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hksq_ge4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hcinv4_ge : 8 * c⁻¹ ≤ c⁻¹ ^ 4 := by
    have h3 : (8 : ℝ) ≤ c⁻¹ ^ 3 := by
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ c⁻¹ ^ 3 := pow_le_pow_left₀ (by norm_num) hcinv_ge 3
    calc
      8 * c⁻¹ ≤ c⁻¹ ^ 3 * c⁻¹ := by gcongr
      _ = c⁻¹ ^ 4 := by ring
  have hcinv4_ge16 : (16 : ℝ) ≤ c⁻¹ ^ 4 := by linarith
  have ht_U : ∀ j : Fin (n + 1), t ≤ (#(U j) : ℝ) := by
    intro j
    have h1 := hU_large j
    have h2 : 1 * 1 * t ≤ (k : ℝ) ^ 2 * (c⁻¹ ^ 4) * t := by gcongr <;> linarith
    linarith
  have hc_U : ∀ j : Fin (n + 1), 2 / c ≤ (#(U j) : ℝ) := by
    intro j
    have h1 := hU_large j
    have h2 : 4 * (8 * c⁻¹) * 1 ≤ (k : ℝ) ^ 2 * (c⁻¹ ^ 4) * t := by gcongr
    rw [div_eq_mul_inv]
    linarith
  have hn_U0 : 2 * (n : ℝ) * t ≤ (#(U 0) : ℝ) := by
    have h1 := hU_large 0
    have hn_le_k : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : n ≤ k)
    have hn_le_ksq : (n : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h2 : (n : ℝ) * 16 * t ≤ (k : ℝ) ^ 2 * (c⁻¹ ^ 4) * t := by gcongr
    linarith
  let U' (v : V) (i : Fin n) : Finset V :=
    (U i.succ).filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w
  let Bad (i : Fin n) : Finset V :=
    (U 0).filter fun v ↦ (#(U' v i) : ℝ) < (c / 2) * (#(U i.succ) : ℝ)
  have hBad_lt : ∀ i : Fin n, (#(Bad i) : ℝ) < t := fun i ↦
    hG.card_lt_of_forall_few_nonNeighbors hc0 (by linarith) (ht_U i.succ) (hc_U i.succ)
      fun v hv ↦ (mem_filter.mp hv).2
  let Good₀ : Finset V := U 0 \ univ.biUnion Bad
  have hGood₀_card : c * (#(U 0) : ℝ) ≤ (#Good₀ : ℝ) := by
    have hsub : U 0 ⊆ Good₀ ∪ univ.biUnion Bad := fun v hv ↦ by
      rw [mem_union]
      exact if hmem : v ∈ univ.biUnion Bad then Or.inr hmem
        else Or.inl (mem_sdiff.mpr ⟨hv, hmem⟩)
    have hcard_nat : #(U 0) ≤ #Good₀ + ∑ i : Fin n, #(Bad i) := by
      calc
        #(U 0) ≤ #(Good₀ ∪ univ.biUnion Bad) := card_le_card hsub
        _ ≤ #Good₀ + #(univ.biUnion Bad) := card_union_le _ _
        _ ≤ #Good₀ + ∑ i : Fin n, #(Bad i) := by gcongr; exact card_biUnion_le
    have hcard_real : (#(U 0) : ℝ) ≤ (#Good₀ : ℝ) + ∑ i : Fin n, (#(Bad i) : ℝ) := by
      exact_mod_cast hcard_nat
    have hsum_bad : ∑ i : Fin n, (#(Bad i) : ℝ) ≤ (n : ℝ) * t := by
      calc
        ∑ i : Fin n, (#(Bad i) : ℝ) ≤ ∑ _i : Fin n, t := sum_le_sum fun i _ ↦ (hBad_lt i).le
        _ = (n : ℝ) * t := by simp
    have hhalf : (1 / 2 : ℝ) * (#(U 0) : ℝ) ≤ (#Good₀ : ℝ) := by linarith
    have hc_u0 : c * (#(U 0) : ℝ) ≤ (1 / 2 : ℝ) * (#(U 0) : ℝ) := by gcongr
    exact hc_u0.trans hhalf
  refine ⟨Good₀, sdiff_subset, hGood₀_card, fun v hv i ↦ ?_⟩
  rcases mem_sdiff.mp hv with ⟨hvU0, hvNotBad⟩
  by_contra! hlt
  exact hvNotBad (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hvU0, hlt⟩⟩)

private lemma card_indep_tuples_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c t m : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (ht : 1 ≤ t)
    (hG : G.IsLocallySparse c t) {k : ℕ} (hk : 2 ≤ k)
    (hm : (k : ℝ) ^ 2 * (c ^ (k ^ 2))⁻¹ * t ≤ m) :
    ∀ n : ℕ, 1 ≤ n → n ≤ k → ∀ U : Fin n → Finset V,
      (∀ j : Fin n, (c / 2) ^ (k - n) * m ≤ (#(U j) : ℝ)) →
      c ^ (n ^ 2) * (∏ j : Fin n, (#(U j) : ℝ)) ≤
        (#((Fintype.piFinset U).filter
          fun x ↦ Function.Injective x ∧ G.IsIndepSet (Set.range x)) : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro hn1
    omega
  | succ n ih =>
    intro _ hnk U hU
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hfilt :
          ((Fintype.piFinset U).filter
            fun x ↦ Function.Injective x ∧ G.IsIndepSet (Set.range x)) =
              Fintype.piFinset U := by
        refine filter_true_of_mem fun x _ ↦ ⟨fun i j _ ↦ Fin.ext (by omega), ?_⟩
        rw [isIndepSet_range_iff]
        intro i j
        rw [show i = j from Fin.ext (by omega)]
        exact G.loopless.irrefl (x j)
      rw [hfilt, Fintype.card_piFinset, Nat.cast_prod]
      have hprod_nonneg : 0 ≤ ∏ j : Fin 1, (#(U j) : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hc_le_one : c ^ (1 ^ 2) ≤ 1 := by simpa using hc1.trans (by norm_num)
      nlinarith
    · have hc2_le : c ^ 2 ≤ c / 2 := by nlinarith
      obtain ⟨Good₀, hGood₀_sub, hGood₀_card, hv_good_all⟩ :=
        exists_good_head_subset_of_isLocallySparse G hc0 hc1 ht hG hk hn_pos hnk hm U hU
      let U' (v : V) (i : Fin n) : Finset V :=
        (U i.succ).filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w
      let GoodTuples {r : ℕ} (W : Fin r → Finset V) : Finset (Fin r → V) :=
        (Fintype.piFinset W).filter
          fun x ↦ Function.Injective x ∧ G.IsIndepSet (Set.range x)
      have htail_bound : ∀ v ∈ Good₀,
          c ^ (n ^ 2 + 2 * n) * (∏ i : Fin n, (#(U i.succ) : ℝ)) ≤
            (#(GoodTuples (U' v)) : ℝ) := by
        intro v hv
        have hv_good : ∀ i : Fin n, (c / 2) * (#(U i.succ) : ℝ) ≤ (#(U' v i) : ℝ) :=
          hv_good_all v hv
        have hU'_hyp : ∀ i : Fin n, (c / 2) ^ (k - n) * m ≤ (#(U' v i) : ℝ) := by
          intro i
          have hk_sub : k - n = k - (n + 1) + 1 := by omega
          rw [hk_sub, pow_succ']
          calc
            c / 2 * (c / 2) ^ (k - (n + 1)) * m
              = (c / 2) * ((c / 2) ^ (k - (n + 1)) * m) := by ring
            _ ≤ (c / 2) * (#(U i.succ) : ℝ) := by gcongr; exact hU i.succ
            _ ≤ (#(U' v i) : ℝ) := hv_good i
        have hih := ih hn_pos (by omega) (U' v) hU'_hyp
        have hprod_le : c ^ (2 * n) * (∏ i : Fin n, (#(U i.succ) : ℝ)) ≤
            ∏ i : Fin n, (#(U' v i) : ℝ) := by
          have h1 :
              ∏ i : Fin n, (c ^ 2 * (#(U i.succ) : ℝ)) ≤
                ∏ i : Fin n, (#(U' v i) : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
            calc
              c ^ 2 * (#(U i.succ) : ℝ) ≤ (c / 2) * (#(U i.succ) : ℝ) := by gcongr
              _ ≤ (#(U' v i) : ℝ) := hv_good i
          simpa [prod_mul_distrib, prod_const, pow_mul] using h1
        calc
          c ^ (n ^ 2 + 2 * n) * (∏ i : Fin n, (#(U i.succ) : ℝ))
            = c ^ (n ^ 2) * (c ^ (2 * n) * ∏ i : Fin n, (#(U i.succ) : ℝ)) := by
              rw [pow_add, mul_assoc]
          _ ≤ c ^ (n ^ 2) * (∏ i : Fin n, (#(U' v i) : ℝ)) := by gcongr
          _ ≤ (#(GoodTuples (U' v)) : ℝ) := hih
      let S : Finset (Σ _ : V, Fin n → V) := Good₀.sigma fun v ↦ GoodTuples (U' v)
      have hS_le : #S ≤ #(GoodTuples U) := by
        refine card_le_card_of_injOn (fun p ↦ Fin.cons p.1 p.2) ?_ ?_
        · intro p hp
          rcases mem_sigma.mp hp with ⟨hp1, hp2⟩
          have hvU0 : p.1 ∈ U 0 := hGood₀_sub hp1
          rw [mem_filter, Fintype.mem_piFinset] at hp2
          rcases hp2 with ⟨hy_mem, hy_inj, hy_indep⟩
          rw [isIndepSet_range_iff] at hy_indep
          have hy_U : ∀ i : Fin n, p.2 i ∈ U i.succ ∧ p.2 i ≠ p.1 ∧ ¬ G.Adj p.1 (p.2 i) := by
            intro i
            simpa [U', mem_filter] using hy_mem i
          rw [mem_coe, mem_filter, Fintype.mem_piFinset]
          refine ⟨?_, ?_, ?_⟩
          · intro j
            refine Fin.cases hvU0 (fun i ↦ ?_) j
            simpa using (hy_U i).1
          · intro j₁ j₂
            refine Fin.cases ?_ (fun i₁ ↦ ?_) j₁ <;>
              refine Fin.cases ?_ (fun i₂ ↦ ?_) j₂ <;> intro heq
            · rfl
            · simp only [Fin.cons_zero, Fin.cons_succ] at heq
              exact absurd heq.symm (hy_U i₂).2.1
            · simp only [Fin.cons_zero, Fin.cons_succ] at heq
              exact absurd heq (hy_U i₁).2.1
            · simp only [Fin.cons_succ] at heq
              exact congrArg Fin.succ (hy_inj heq)
          · rw [isIndepSet_range_iff]
            intro j₁ j₂
            refine Fin.cases ?_ (fun i₁ ↦ ?_) j₁
            · refine Fin.cases ?_ (fun i₂ ↦ ?_) j₂
              · simp
              · simpa using (hy_U i₂).2.2
            · refine Fin.cases ?_ (fun i₂ ↦ ?_) j₂
              · simpa [G.adj_comm] using (hy_U i₁).2.2
              · simpa using hy_indep i₁ i₂
        · intro p₁ _ p₂ _ heq
          have hv : p₁.1 = p₂.1 := by simpa using congrFun heq 0
          cases p₁ with | mk v₁ y₁ =>
          cases p₂ with | mk v₂ y₂ =>
          dsimp at hv
          subst hv
          congr 1
          ext i
          simpa using congrFun heq i.succ
      have hS_real : ∑ v ∈ Good₀, (#(GoodTuples (U' v)) : ℝ) ≤ (#(GoodTuples U) : ℝ) := by
        have h1 : (#S : ℝ) ≤ (#(GoodTuples U) : ℝ) := Nat.cast_le.mpr hS_le
        simpa [S, card_sigma] using h1
      calc
        c ^ ((n + 1) ^ 2) * (∏ j : Fin (n + 1), (#(U j) : ℝ))
          = (c * (#(U 0) : ℝ)) *
              (c ^ (n ^ 2 + 2 * n) * ∏ i : Fin n, (#(U i.succ) : ℝ)) := by
            rw [Fin.prod_univ_succ, show (n + 1) ^ 2 = 1 + (n ^ 2 + 2 * n) by ring, pow_add,
              pow_one]
            ring
        _ ≤ (#Good₀ : ℝ) *
              (c ^ (n ^ 2 + 2 * n) * ∏ i : Fin n, (#(U i.succ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right hGood₀_card ?_
            exact mul_nonneg (pow_nonneg hc0.le _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        _ = ∑ _v ∈ Good₀, (c ^ (n ^ 2 + 2 * n) * ∏ i : Fin n, (#(U i.succ) : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Good₀, (#(GoodTuples (U' v)) : ℝ) :=
            sum_le_sum fun v hv ↦ htail_bound v hv
        _ ≤ (#(GoodTuples U) : ℝ) := hS_real

/-- **Fox–Nenadov–Pham independent tuple lemma**: in a `(c, t)`-locally sparse graph `G` with
`0 < c ≤ 1 / 2` and `1 ≤ t`, if `2 ≤ k`, `(k : ℝ) ^ 2 * (c ^ (k ^ 2))⁻¹ * t ≤ m`, and `F` is a
family of `k` finite vertex sets each of size at least `m`, then at least
`c ^ (k ^ 2) * ∏ i, #(F i)` tuples `x ∈ Fintype.piFinset F` are injective and have
`G`-independent range. -/
theorem card_independent_tuples_ge_of_isLocallySparse {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c t m : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    (ht : 1 ≤ t) (hG : G.IsLocallySparse c t) {k : ℕ} (hk : 2 ≤ k) (F : Fin k → Finset V)
    (hm : (k : ℝ) ^ 2 * (c ^ (k ^ 2))⁻¹ * t ≤ m) (hF : ∀ i, m ≤ (#(F i) : ℝ)) :
    c ^ (k ^ 2) * (∏ i : Fin k, (#(F i) : ℝ)) ≤
      (#((Fintype.piFinset F).filter
        fun x ↦ Function.Injective x ∧ G.IsIndepSet (Set.range x)) : ℝ) :=
  card_indep_tuples_aux G hc0 hc1 ht hG hk hm k (by omega) le_rfl F (by simpa using hF)

/-- Existence form of the Fox–Nenadov–Pham independent tuple lemma: under the same hypotheses,
there exists an injective transversal `x : Fin k → V` (`x i ∈ F i`) whose image is an independent
set in `G`. -/
theorem exists_injective_isIndepSet_of_isLocallySparse {V : Type*} (G : SimpleGraph V)
    {c t m : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (ht : 1 ≤ t) (hG : G.IsLocallySparse c t)
    {k : ℕ} (hk : 2 ≤ k) (F : Fin k → Finset V)
    (hm : (k : ℝ) ^ 2 * (c ^ (k ^ 2))⁻¹ * t ≤ m) (hF : ∀ i, m ≤ (#(F i) : ℝ)) :
    ∃ x : Fin k → V, (∀ i, x i ∈ F i) ∧ Function.Injective x ∧ G.IsIndepSet (Set.range x) := by
  classical
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hprod_pos : 0 < c ^ (k ^ 2) * ∏ i : Fin k, (#(F i) : ℝ) :=
    mul_pos (pow_pos hc0 _) (Finset.prod_pos fun i _ ↦ lt_of_lt_of_le hm_pos (hF i))
  have hcard := hprod_pos.trans_le
    (card_independent_tuples_ge_of_isLocallySparse G hc0 hc1 ht hG hk F hm hF)
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.cast_pos.mp hcard)
  rw [mem_filter, Fintype.mem_piFinset] at hx
  exact ⟨x, hx.1, hx.2.1, hx.2.2⟩

end SimpleGraph
