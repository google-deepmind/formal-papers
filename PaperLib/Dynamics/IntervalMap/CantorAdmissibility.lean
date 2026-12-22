/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IntervalMap.CantorRealBase

/-!
# Quasigreedy Expansions of `1` and Charlier–Cisternino Lexicographic Admissibility

This module formalizes the quasigreedy expansion $d_{\boldsymbol{\beta}}^*(1)$ of $1$ in a Cantor
real base $\boldsymbol{\beta} = (\beta_k)_{k \in \mathbb{N}}$ with divergent prefix product, proves
its lexicographic maximality among infinite-support $\boldsymbol{\beta}$-representations of $1$ and
its recursive relation to the greedy expansion $d_{\boldsymbol{\beta}}(1)$, and establishes the
Charlier–Cisternino lexicographic characterization of greedy expansions on $[0, 1)$. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Numeration.quasiGreedyRem`: quasigreedy remainder sequence $r_k^*$ of $1$ in base
  $\boldsymbol{\beta}$.
* `Numeration.quasiGreedyOne`: quasigreedy digit sequence
  $d_{\boldsymbol{\beta}}^*(1)_k = \lceil \beta_k r_k^* \rceil_+ - 1$.

## Main results

* `Numeration.quasiGreedyRem_mem_Ioc`, `Numeration.quasiGreedyOne_lt_base`,
  `Numeration.one_le_quasiGreedyOne_zero`, `Numeration.quasiGreedyOne_sum_range_add_rem`:
  basic bounds $r_k^* \in (0, 1]$, $d_k^* < \beta_k$, $1 \le d_0^*$, and finite telescoping
  identity.
* `Numeration.isCantorRep_quasiGreedyOne`, `Numeration.infinite_support_quasiGreedyOne`,
  `Numeration.toLex_le_quasiGreedyOne_of_isCantorRep_of_infinite`:
  $d_{\boldsymbol{\beta}}^*(1)$ is an infinite-support $\boldsymbol{\beta}$-representation of $1$
  and is lexicographically maximal among all infinite-support $\boldsymbol{\beta}$-representations
  of $1$.
* `Numeration.quasiGreedyOne_eq_greedyDigit_one_of_infinite`,
  `Numeration.quasiGreedyOne_of_greedyDigit_one_eq_zero_after`:
  coincidence with $d_{\boldsymbol{\beta}}(1)$ when infinite-support, and block-restart formula when
  $d_{\boldsymbol{\beta}}(1)$ terminates.
* `Numeration.exists_mem_Ico_greedyDigit_eq_iff`,
  `Numeration.exists_mem_Ico_greedyDigit_intCast_eq_iff`:
  Charlier–Cisternino lexicographic admissibility characterization of greedy expansions on
  $[0, 1)$.

## References

* W. Parry, *On the $\beta$-expansions of real numbers*, Acta Math. Acad. Sci. Hungar. **11**
  (1960), 401–416, `doi:10.1007/bf02020954`.
* É. Charlier and C. Cisternino, *Expansions in Cantor real bases*, Monatsh. Math. **195** (2021),
  585–610, `doi:10.1007/s00605-021-01598-6`, `arXiv:2102.07722`.
* M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  `doi:10.1017/cbo9781107326019`.
* Zuzana Masáková, Edita Pelantová, *Periodicity and pure periodicity in alternate base
  systems*, arXiv:2402.01367 (2024) (source licensed under CC BY 4.0).

## Tags

Cantor real base, quasigreedy expansion, Parry admissibility, lexicographic order,
numeration system
-/

public section

open Filter Finset
open scoped Topology

namespace Numeration

/-! ### 1. Quasigreedy Expansion of `1` -/

/-- Quasigreedy remainder sequence `r*_k` of `1` in base `β : ℕ → ℝ`, defined recursively by
`r*_0 = 1` and `r*_{k+1} = β_k r*_k - (⌈β_k r*_k⌉₊ - 1)`. -/
@[expose] noncomputable def quasiGreedyRem (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => β k * quasiGreedyRem β k - ((⌈β k * quasiGreedyRem β k⌉₊ - 1 : ℕ) : ℝ)

/-- Quasigreedy digit sequence `d*_β(1)_k = ⌈β_k r*_k⌉₊ - 1` of `1` in base `β : ℕ → ℝ`. -/
@[expose] noncomputable def quasiGreedyOne (β : ℕ → ℝ) (k : ℕ) : ℕ :=
  ⌈β k * quasiGreedyRem β k⌉₊ - 1

/-- Definitional characterization of `Numeration.quasiGreedyOne`. -/
theorem quasiGreedyOne_def (β : ℕ → ℝ) (k : ℕ) :
    quasiGreedyOne β k = ⌈β k * quasiGreedyRem β k⌉₊ - 1 := rfl

@[simp, grind =] theorem quasiGreedyRem_zero (β : ℕ → ℝ) : quasiGreedyRem β 0 = 1 := rfl

@[simp, grind =] theorem quasiGreedyRem_succ (β : ℕ → ℝ) (k : ℕ) :
    quasiGreedyRem β (k + 1) = β k * quasiGreedyRem β k - (quasiGreedyOne β k : ℝ) := rfl

/-- For `IsCantorBase β`, every quasigreedy remainder satisfies `quasiGreedyRem β k ∈ (0, 1]`. -/
theorem quasiGreedyRem_mem_Ioc {β : ℕ → ℝ} (hβ : IsCantorBase β) :
    ∀ k : ℕ, quasiGreedyRem β k ∈ Set.Ioc 0 1
  | 0 => ⟨zero_lt_one, le_rfl⟩
  | k + 1 => by
    obtain ⟨hr0, _⟩ := quasiGreedyRem_mem_Ioc hβ k
    have hz0 : 0 < β k * quasiGreedyRem β k := mul_pos (hβ.pos k) hr0
    have hc1 : 1 ≤ ⌈β k * quasiGreedyRem β k⌉₊ := Nat.ceil_pos.mpr hz0
    rw [quasiGreedyRem_succ, quasiGreedyOne_def, Nat.cast_sub hc1, Nat.cast_one]
    exact ⟨by linarith [Nat.ceil_lt_add_one hz0.le],
      by linarith [Nat.le_ceil (β k * quasiGreedyRem β k)]⟩

/-- For `IsCantorBase β`, every quasigreedy digit satisfies `(quasiGreedyOne β k : ℝ) < β k`. -/
theorem quasiGreedyOne_lt_base {β : ℕ → ℝ} (hβ : IsCantorBase β) (k : ℕ) :
    (quasiGreedyOne β k : ℝ) < β k := by
  have hr_k := quasiGreedyRem_mem_Ioc hβ k
  have hr_succ := (quasiGreedyRem_mem_Ioc hβ (k + 1)).1
  rw [quasiGreedyRem_succ] at hr_succ
  have hmul_le : β k * quasiGreedyRem β k ≤ β k := mul_le_of_le_one_right (hβ.pos k).le hr_k.2
  linarith

/-- For `IsCantorBase β`, `1 ≤ quasiGreedyOne β 0`. -/
theorem one_le_quasiGreedyOne_zero {β : ℕ → ℝ} (hβ : IsCantorBase β) : 1 ≤ quasiGreedyOne β 0 := by
  rw [quasiGreedyOne_def, quasiGreedyRem_zero, mul_one]
  have hceil : 1 < ⌈β 0⌉₊ := Nat.cast_lt.mp (by exact_mod_cast (hβ 0).trans_le (Nat.le_ceil _))
  omega

/-- Finite telescoping identity for `quasiGreedyOne` in a Cantor real base `β`. -/
theorem quasiGreedyOne_sum_range_add_rem {β : ℕ → ℝ} (hβ : IsCantorBase β) (n : ℕ) :
    1 = ∑ k ∈ Finset.range n, (quasiGreedyOne β k : ℝ) / baseProd β (k + 1) +
      quasiGreedyRem β n / baseProd β n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ih]
    congr 1
    have hb : β n ≠ 0 := hβ.ne_zero n
    have hp : baseProd β n ≠ 0 := hβ.baseProd_ne_zero n
    rw [quasiGreedyRem_succ, baseProd_succ]
    field_simp [hb, hp]
    ring

/-- Under `IsCantorBase β` and `HasDivergentProd β`, `quasiGreedyOne β` is a `β`-representation of
`1`. -/
theorem isCantorRep_quasiGreedyOne {β : ℕ → ℝ} (hβ : IsCantorBase β) (hdiv : HasDivergentProd β) :
    IsCantorRep β 1 (quasiGreedyOne β) := by
  rw [isCantorRep_iff, hasSum_iff_tendsto_nat_of_nonneg fun k ↦
    div_nonneg (Nat.cast_nonneg _) (hβ.baseProd_pos (k + 1)).le]
  have hrem_tendsto : Tendsto (fun n : ℕ ↦ quasiGreedyRem β n / baseProd β n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ div_nonneg (quasiGreedyRem_mem_Ioc hβ n).1.le (hβ.baseProd_pos n).le)
      (fun n ↦ div_le_div_of_nonneg_right (quasiGreedyRem_mem_Ioc hβ n).2 (hβ.baseProd_pos n).le)
      (hdiv.tendsto_div_nhds_zero 1)
  have hsum : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (quasiGreedyOne β k : ℝ) / baseProd β (k + 1)) =
      fun n : ℕ ↦ 1 - quasiGreedyRem β n / baseProd β n := by
    ext n
    linarith [quasiGreedyOne_sum_range_add_rem hβ n]
  rw [hsum]
  simpa using tendsto_const_nhds.sub hrem_tendsto

/-- Under `IsCantorBase β` and `HasDivergentProd β`, `quasiGreedyOne β` has infinitely many nonzero
digits. -/
theorem infinite_support_quasiGreedyOne {β : ℕ → ℝ} (hβ : IsCantorBase β)
    (hdiv : HasDivergentProd β) : {k : ℕ | quasiGreedyOne β k ≠ 0}.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  set N := M + 1
  have hN : ∀ k ≥ N, quasiGreedyOne β k = 0 := fun k hk ↦
    by_contra fun hne ↦ absurd (hM hne) (by omega)
  have hrem_mul : ∀ m : ℕ,
      quasiGreedyRem β (N + m) = baseProd (shiftBase β N) m * quasiGreedyRem β N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, quasiGreedyRem_succ, hN (N + m) (by omega), Nat.cast_zero, sub_zero, ih,
        baseProd_succ, shiftBase_apply]
      ring
  have hrN_pos : 0 < quasiGreedyRem β N := (quasiGreedyRem_mem_Ioc hβ N).1
  have hbdd : ∀ m : ℕ, baseProd (shiftBase β N) m ≤ 1 / quasiGreedyRem β N := fun m ↦ by
    rw [le_div_iff₀ hrN_pos, ← hrem_mul m]
    exact (quasiGreedyRem_mem_Ioc hβ (N + m)).2
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (tendsto_atTop.mp (hdiv.shiftBase hβ N) (1 / quasiGreedyRem β N + 1))
  linarith [hbdd m, hm m le_rfl]

private lemma lt_quasiGreedyOne_prefix_sum_eq {β : ℕ → ℝ} {b : ℕ → ℕ} {m : ℕ}
    (hpre : ∀ j < m, quasiGreedyOne β j = b j) :
    ∑ j ∈ Finset.range m, (b j : ℝ) / baseProd β (j + 1) =
      ∑ j ∈ Finset.range m, (quasiGreedyOne β j : ℝ) / baseProd β (j + 1) :=
  Finset.sum_congr rfl fun j hj ↦ by rw [hpre j (Finset.mem_range.mp hj)]

/-- Lexicographic maximality of `quasiGreedyOne β` among all `β`-representations of `1` with
infinitely many nonzero digits. -/
theorem toLex_le_quasiGreedyOne_of_isCantorRep_of_infinite {β : ℕ → ℝ} (hβ : IsCantorBase β)
    {b : ℕ → ℕ} (hb : IsCantorRep β 1 b) (hinf : {k : ℕ | b k ≠ 0}.Infinite) :
    toLex b ≤ toLex (quasiGreedyOne β) := by
  by_contra! hlt
  obtain ⟨m, hpre, hm⟩ := hlt
  change ∀ j < m, quasiGreedyOne β j = b j at hpre
  change quasiGreedyOne β m < b m at hm
  -- Step 1: Isolate a nonzero tail term `b k` beyond index `m` to get strict inequality at `m`.
  obtain ⟨k, hk_mem, hkm⟩ := hinf.exists_gt m
  have hbk_pos : 0 < (b k : ℝ) / baseProd β (k + 1) :=
    div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_mem)) (hβ.baseProd_pos (k + 1))
  have hsub : insert k (Finset.range (m + 1)) ⊆ Finset.range (k + 1) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj') (by omega))
  have hk_not_mem : k ∉ Finset.range (m + 1) := by simp; omega
  have hsum_ins : ∑ j ∈ insert k (Finset.range (m + 1)), (b j : ℝ) / baseProd β (j + 1) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
      div_nonneg (Nat.cast_nonneg _) (hβ.baseProd_pos (j + 1)).le).trans
      (sum_le_hasSum (Finset.range (k + 1)) (fun j _ ↦
        div_nonneg (Nat.cast_nonneg _) (hβ.baseProd_pos (j + 1)).le) hb)
  rw [Finset.sum_insert hk_not_mem, Finset.sum_range_succ] at hsum_ins
  -- Step 2: Cancel the common prefix and contradict `d*_m = ⌈β_m r*_m⌉₊ - 1 < b_m`.
  have hpre_sum := lt_quasiGreedyOne_prefix_sum_eq (β := β) (b := b) hpre
  have hdiv_lt : (b m : ℝ) / baseProd β (m + 1) < quasiGreedyRem β m / baseProd β m := by
    linarith [quasiGreedyOne_sum_range_add_rem hβ m, hsum_ins, hbk_pos, hpre_sum]
  rw [baseProd_succ, div_mul_eq_div_div, div_right_comm,
    div_lt_div_iff_of_pos_right (hβ.baseProd_pos m), div_lt_iff₀ (hβ.pos m), mul_comm] at hdiv_lt
  have hbm_lt : b m < ⌈β m * quasiGreedyRem β m⌉₊ :=
    Nat.cast_lt.mp (hdiv_lt.trans_le (Nat.le_ceil _))
  rw [quasiGreedyOne_def] at hm
  omega

/-- When `greedyDigit β 1` has infinitely many nonzero digits, `quasiGreedyOne β` coincides with
`greedyDigit β 1`. -/
theorem quasiGreedyOne_eq_greedyDigit_one_of_infinite {β : ℕ → ℝ} (hβ : IsCantorBase β)
    (hdiv : HasDivergentProd β) (hinf : {k : ℕ | greedyDigit β 1 k ≠ 0}.Infinite) :
    quasiGreedyOne β = greedyDigit β 1 := by
  refine toLex.injective (le_antisymm ?_ ?_)
  · exact toLex_le_greedyDigit_of_isCantorRep hβ (isCantorRep_quasiGreedyOne hβ hdiv)
  · exact toLex_le_quasiGreedyOne_of_isCantorRep_of_infinite hβ
      (isCantorRep_greedyDigit hβ hdiv ⟨zero_le_one, le_rfl⟩) hinf

private lemma quasiGreedy_restart_aux {β : ℕ → ℝ} {k : ℕ} (hr : quasiGreedyRem β k = 1) :
    ∀ t : ℕ, quasiGreedyRem β (k + t) = quasiGreedyRem (shiftBase β k) t ∧
      quasiGreedyOne β (k + t) = quasiGreedyOne (shiftBase β k) t
  | 0 => by
    refine ⟨by simpa using hr, ?_⟩
    rw [add_zero, quasiGreedyOne_def, quasiGreedyOne_def, hr, quasiGreedyRem_zero, shiftBase_apply,
      add_zero]
  | t + 1 => by
    obtain ⟨hrem_t, hdig_t⟩ := quasiGreedy_restart_aux hr t
    have hrem_s : quasiGreedyRem β (k + (t + 1)) = quasiGreedyRem (shiftBase β k) (t + 1) := by
      rw [← add_assoc, quasiGreedyRem_succ, quasiGreedyRem_succ, shiftBase_apply, hrem_t, hdig_t]
    refine ⟨hrem_s, ?_⟩
    rw [quasiGreedyOne_def, quasiGreedyOne_def, shiftBase_apply, hrem_s]

private lemma ceil_sub_one_eq_floor_of_lt {z : ℝ} (hgt : (⌊z⌋₊ : ℝ) < z) :
    ⌈z⌉₊ - 1 = ⌊z⌋₊ := by
  have hlt : z ≤ ((⌊z⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one z).le
  have hc_gt : ⌊z⌋₊ < ⌈z⌉₊ := Nat.cast_lt.mp (hgt.trans_le (Nat.le_ceil z))
  have hc_le : ⌈z⌉₊ ≤ ⌊z⌋₊ + 1 := Nat.ceil_le.mpr hlt
  omega

/-- Finite-`d_β(1)` block-restart formula for `quasiGreedyOne`: if `greedyDigit β 1 m ≠ 0` and
`greedyDigit β 1 k = 0` for all `k > m`, then `quasiGreedyOne β` agrees with `greedyDigit β 1`
before `m`, equals `greedyDigit β 1 m - 1` at `m`, and restarts as
`quasiGreedyOne (shiftBase β (m + 1))` after `m`. -/
theorem quasiGreedyOne_of_greedyDigit_one_eq_zero_after {β : ℕ → ℝ} (hβ : IsCantorBase β)
    (hdiv : HasDivergentProd β) {m : ℕ} (hm : greedyDigit β 1 m ≠ 0)
    (hz : ∀ k > m, greedyDigit β 1 k = 0) (k : ℕ) :
    quasiGreedyOne β k =
      if k < m then greedyDigit β 1 k
      else if k = m then greedyDigit β 1 m - 1
      else quasiGreedyOne (shiftBase β (m + 1)) (k - (m + 1)) := by
  -- Step 1: Vanishing tail digits imply `greedyRem β 1 (m + 1) = 0` and positive remainders `≤ m`.
  have hrep1 := isCantorRep_greedyDigit hβ hdiv ⟨zero_le_one, le_rfl⟩
  have hsum_m1 : ∑ j ∈ Finset.range (m + 1), (greedyDigit β 1 j : ℝ) / baseProd β (j + 1) = 1 := by
    refine tendsto_nhds_unique ?_ hrep1.tendsto_sum_nat
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m + 1, fun N hN ↦ ?_⟩)
    refine Finset.sum_subset (Finset.range_mono (Nat.le_of_lt_succ (Nat.lt_succ_of_le hN)))
      fun j _ hjm ↦ ?_
    rw [hz j (by simp only [Finset.mem_range, not_lt] at hjm; omega), Nat.cast_zero, zero_div]
  have hrem_m1 : greedyRem β 1 (m + 1) = 0 := by
    have htel := greedyDigit_sum_range_add_rem hβ 1 (m + 1)
    have hdiv0 : greedyRem β 1 (m + 1) / baseProd β (m + 1) = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv0).resolve_right (hβ.baseProd_ne_zero (m + 1))
  have hrem_pos : ∀ j ≤ m, 0 < greedyRem β 1 j := fun j hj ↦ by
    refine lt_of_le_of_ne (greedyRem_nonneg hβ zero_le_one j) fun h0 ↦ hm ?_
    have hr_zero : greedyRem β 1 m = 0 := by
      rw [show m = j + (m - j) by omega, greedyRem_add, ← h0, greedyRem_zero_left]
    simp [greedyDigit_def, hr_zero]
  -- Step 2: Up to index `m`, `quasiGreedyRem` tracks `greedyRem` and `quasiGreedyOne` tracks
  -- `greedyDigit` strictly before `m`.
  have hagree : ∀ j ≤ m, quasiGreedyRem β j = greedyRem β 1 j ∧
      (j < m → quasiGreedyOne β j = greedyDigit β 1 j) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨rfl, fun hj0 ↦ ?_⟩
      have hr1_pos : 0 < greedyRem β 1 1 := hrem_pos 1 hj0
      rw [greedyRem_succ, greedyRem_zero, greedyDigit_def, greedyRem_zero] at hr1_pos
      rw [quasiGreedyOne_def, quasiGreedyRem_zero, greedyDigit_def, greedyRem_zero]
      exact ceil_sub_one_eq_floor_of_lt (by linarith)
    | succ j ih =>
      obtain ⟨hrem_j, hdig_j⟩ := ih (Nat.le_of_succ_le hj)
      have hd_eq : quasiGreedyOne β j = greedyDigit β 1 j := hdig_j (Nat.lt_of_succ_le hj)
      have hr_s : quasiGreedyRem β (j + 1) = greedyRem β 1 (j + 1) := by
        rw [quasiGreedyRem_succ, greedyRem_succ, hrem_j, hd_eq]
      refine ⟨hr_s, fun hjs ↦ ?_⟩
      have hr_pos : 0 < greedyRem β 1 (j + 2) := hrem_pos (j + 2) hjs
      rw [greedyRem_succ, greedyDigit_def] at hr_pos
      rw [quasiGreedyOne_def, hr_s, greedyDigit_def]
      exact ceil_sub_one_eq_floor_of_lt (by linarith)
  -- Step 3: At `m`, `quasiGreedyOne β m = d_m - 1`, resetting `quasiGreedyRem β (m + 1) = 1`.
  have hrem_m : quasiGreedyRem β m = greedyRem β 1 m := (hagree m le_rfl).1
  have hmul_m : β m * greedyRem β 1 m = (greedyDigit β 1 m : ℝ) := by
    rw [greedyRem_succ] at hrem_m1; linarith
  have hqm : quasiGreedyOne β m = greedyDigit β 1 m - 1 := by
    rw [quasiGreedyOne_def, hrem_m, hmul_m, Nat.ceil_natCast]
  have hqrem_m1 : quasiGreedyRem β (m + 1) = 1 := by
    have hd1 : 1 ≤ greedyDigit β 1 m := Nat.pos_of_ne_zero hm
    rw [quasiGreedyRem_succ, hrem_m, hmul_m, hqm, Nat.cast_sub hd1, Nat.cast_one]
    ring
  split_ifs with hlt heq
  · exact (hagree k hlt.le).2 hlt
  · subst heq; exact hqm
  · have hstep := (quasiGreedy_restart_aux hqrem_m1 (k - (m + 1))).2
    rw [show m + 1 + (k - (m + 1)) = k by omega] at hstep
    exact hstep

/-! ### 2. Charlier–Cisternino Lexicographic Admissibility -/

private lemma prefix_sum_tail_bound_lt_one {β : ℕ → ℝ} (hβ : IsCantorBase β) {m : ℕ}
    {d : ℕ → ℕ} {r : ℝ} (hpre : ∀ k < m, d k = quasiGreedyOne β k)
    (hm : d m < quasiGreedyOne β m) (hr_le : r ≤ 1) :
    ∑ k ∈ Finset.range m, (d k : ℝ) / baseProd β (k + 1) +
        ((d m : ℝ) / baseProd β (m + 1) + r / baseProd β (m + 1)) < 1 := by
  have hpre_sum := (lt_quasiGreedyOne_prefix_sum_eq fun j hj ↦ (hpre j hj).symm)
  have hbm_le : (d m : ℝ) + 1 ≤ (quasiGreedyOne β m : ℝ) := by exact_mod_cast hm
  have hmid_le : (d m : ℝ) / baseProd β (m + 1) + r / baseProd β (m + 1) ≤
      (quasiGreedyOne β m : ℝ) / baseProd β (m + 1) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (hβ.baseProd_pos (m + 1)).le
  have hq_tel := quasiGreedyOne_sum_range_add_rem hβ (m + 1)
  rw [Finset.sum_range_succ] at hq_tel
  have hqrem_pos : 0 < quasiGreedyRem β (m + 1) / baseProd β (m + 1) :=
    div_pos (quasiGreedyRem_mem_Ioc hβ (m + 1)).1 (hβ.baseProd_pos (m + 1))
  linarith

private lemma partial_sum_lt_one_of_shift_lt_quasiGreedyOne {β : ℕ → ℝ} (hβ : IsCantorBase β)
    {a : ℕ → ℕ} (ha : ∀ i : ℕ, toLex (shiftSeq a i) < toLex (quasiGreedyOne (shiftBase β i))) :
    ∀ n i : ℕ,
      ∑ k ∈ Finset.range n, ((shiftSeq a i k : ℕ) : ℝ) / baseProd (shiftBase β i) (k + 1) < 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i
    rcases Nat.eq_zero_or_pos n with rfl | _
    · simp
    let β' := shiftBase β i
    have hβ' : IsCantorBase β' := hβ.shiftBase i
    obtain ⟨m, hpre, hm⟩ := ha i
    change ∀ k < m, shiftSeq a i k = quasiGreedyOne β' k at hpre
    change shiftSeq a i m < quasiGreedyOne β' m at hm
    by_cases hnm : n ≤ m
    · have hsum_eq : ∑ k ∈ Finset.range n, ((shiftSeq a i k : ℕ) : ℝ) / baseProd β' (k + 1) =
          ∑ k ∈ Finset.range n, (quasiGreedyOne β' k : ℝ) / baseProd β' (k + 1) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hpre k (lt_of_lt_of_le (Finset.mem_range.mp hk) hnm)]
      have hpos : 0 < quasiGreedyRem β' n / baseProd β' n :=
        div_pos (quasiGreedyRem_mem_Ioc hβ' n).1 (hβ'.baseProd_pos n)
      linarith [quasiGreedyOne_sum_range_add_rem hβ' n, hsum_eq, hpos]
    · have hsplit : n = (m + 1) + (n - (m + 1)) := by omega
      rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ, add_assoc]
      have htail : ∑ t ∈ Finset.range (n - (m + 1)),
            ((shiftSeq a i (m + 1 + t) : ℕ) : ℝ) / baseProd β' (m + 1 + t + 1) =
          (∑ t ∈ Finset.range (n - (m + 1)),
            ((shiftSeq a (i + m + 1) t : ℕ) : ℝ) / baseProd (shiftBase β (i + m + 1)) (t + 1)) /
            baseProd β' (m + 1) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hbp : baseProd β' (m + 1 + t + 1) =
            baseProd β' (m + 1) * baseProd (shiftBase β (i + m + 1)) (t + 1) := by
          rw [show m + 1 + t + 1 = (m + 1) + (t + 1) by omega, baseProd_add,
            shiftBase_shiftBase, add_assoc]
        rw [hbp, shiftSeq_apply, shiftSeq_apply, show i + (m + 1 + t) = i + m + 1 + t by omega,
          div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, ← mul_assoc]
      rw [htail]
      exact prefix_sum_tail_bound_lt_one hβ' hpre hm
        (ih (n - (m + 1)) (by omega) (i + m + 1)).le

private lemma greedyDigit_shift_lt_quasiGreedyOne {β : ℕ → ℝ} (hβ : IsCantorBase β)
    (hdiv : HasDivergentProd β) {x : ℝ} (hx : x ∈ Set.Ico 0 1) (i : ℕ) :
    toLex (shiftSeq (greedyDigit β x) i) < toLex (quasiGreedyOne (shiftBase β i)) := by
  rw [shiftSeq_greedyDigit]
  let β' := shiftBase β i
  let y := greedyRem β x i
  have hβ' : IsCantorBase β' := hβ.shiftBase i
  have hdiv' : HasDivergentProd β' := hdiv.shiftBase hβ i
  have hy : y ∈ Set.Ico 0 1 := greedyRem_mem_Ico hβ hx i
  by_contra hnot
  have hle' : toLex (quasiGreedyOne β') ≤ toLex (greedyDigit β' y) := not_lt.mp hnot
  have hne : quasiGreedyOne β' ≠ greedyDigit β' y := fun heq ↦ by
    have h1 := isCantorRep_quasiGreedyOne hβ' hdiv'
    have hy_rep := isCantorRep_greedyDigit hβ' hdiv' ⟨hy.1, hy.2.le⟩
    rw [heq] at h1
    linarith [h1.unique hy_rep, hy.2]
  obtain ⟨j, hpre, hj⟩ := lt_of_le_of_ne hle' fun h ↦ hne (toLex.injective h)
  change ∀ t < j, quasiGreedyOne β' t = greedyDigit β' y t at hpre
  change quasiGreedyOne β' j < greedyDigit β' y j at hj
  have hpre_sum := lt_quasiGreedyOne_prefix_sum_eq (β := β') (b := greedyDigit β' y) hpre
  have hrem_div : greedyRem β' y j / baseProd β' j < quasiGreedyRem β' j / baseProd β' j := by
    linarith [greedyDigit_sum_range_add_rem hβ' y j, quasiGreedyOne_sum_range_add_rem hβ' j,
      hy.2, hpre_sum]
  have hrem_lt : greedyRem β' y j < quasiGreedyRem β' j :=
    (div_lt_div_iff_of_pos_right (hβ'.baseProd_pos j)).mp hrem_div
  have hmul_lt : β' j * greedyRem β' y j < β' j * quasiGreedyRem β' j :=
    mul_lt_mul_of_pos_left hrem_lt (hβ'.pos j)
  have hfl_lt : (greedyDigit β' y j : ℝ) < (⌈β' j * quasiGreedyRem β' j⌉₊ : ℝ) :=
    (Nat.floor_le (mul_nonneg (hβ'.pos j).le (greedyRem_nonneg hβ' hy.1 j))).trans_lt
      (hmul_lt.trans_le (Nat.le_ceil _))
  have hnat_lt : greedyDigit β' y j < ⌈β' j * quasiGreedyRem β' j⌉₊ := Nat.cast_lt.mp hfl_lt
  rw [quasiGreedyOne_def] at hj
  omega

private lemma shiftedSum_step_one {β : ℕ → ℝ} (hβ : IsCantorBase β) {a : ℕ → ℕ}
    {s : ℕ → ℝ}
    (hs_step : ∀ i m : ℕ, s i = ∑ k ∈ Finset.range m,
        ((shiftSeq a i k : ℕ) : ℝ) / baseProd (shiftBase β i) (k + 1) +
      s (i + m) / baseProd (shiftBase β i) m)
    (i : ℕ) : β i * s i = (a i : ℝ) + s (i + 1) := by
  have hstep1 := hs_step i 1
  simp only [Finset.sum_range_one, shiftSeq_apply, add_zero, baseProd_succ,
    baseProd_zero, one_mul, shiftBase_apply] at hstep1
  have hbi : β i ≠ 0 := hβ.ne_zero i
  field_simp [hbi] at hstep1
  linarith

/-- Characterization of admissible `ℕ`-valued greedy expansions on `[0, 1)` under `IsCantorBase β`
and `HasDivergentProd β`. -/
theorem exists_mem_Ico_greedyDigit_eq_iff {β : ℕ → ℝ} (hβ : IsCantorBase β)
    (hdiv : HasDivergentProd β) (a : ℕ → ℕ) :
    (∃ x ∈ Set.Ico (0 : ℝ) 1, greedyDigit β x = a) ↔
      ∀ i : ℕ, toLex (shiftSeq a i) < toLex (quasiGreedyOne (shiftBase β i)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩ i
    exact greedyDigit_shift_lt_quasiGreedyOne hβ hdiv hx i
  · intro ha
    -- Step 1: Sum the shifted `β`-series `s i` and verify `0 ≤ s i ≤ 1` via uniform partial-sum
    -- bounds.
    let f : ℕ → ℕ → ℝ := fun i k ↦ ((shiftSeq a i k : ℕ) : ℝ) / baseProd (shiftBase β i) (k + 1)
    have hf_nonneg : ∀ i k, 0 ≤ f i k := fun i k ↦
      div_nonneg (Nat.cast_nonneg _) ((hβ.shiftBase i).baseProd_pos (k + 1)).le
    have hf_sum : ∀ i, Summable (f i) := fun i ↦
      summable_of_sum_range_le (hf_nonneg i) fun n ↦
        (partial_sum_lt_one_of_shift_lt_quasiGreedyOne hβ ha n i).le
    let s : ℕ → ℝ := fun i ↦ ∑' k : ℕ, f i k
    have hs_has : ∀ i, HasSum (f i) (s i) := fun i ↦ (hf_sum i).hasSum
    have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦
      ge_of_tendsto' (hs_has i) fun J ↦ Finset.sum_nonneg fun k _ ↦ hf_nonneg i k
    have hs_le_one : ∀ i, s i ≤ 1 := fun i ↦
      le_of_tendsto' (hs_has i).tendsto_sum_nat fun n ↦
        (partial_sum_lt_one_of_shift_lt_quasiGreedyOne hβ ha n i).le
    -- Step 2: Establish the prefix-shift splitting identity for `s i` and deduce `s i < 1`.
    have hs_step : ∀ i m : ℕ, s i = ∑ k ∈ Finset.range m, f i k +
        s (i + m) / baseProd (shiftBase β i) m := fun i m ↦ by
      have h1 : HasSum (fun k : ℕ ↦ f i (k + m)) (s i - ∑ k ∈ Finset.range m, f i k) :=
        (hasSum_nat_add_iff' (f := f i) m).mpr (hs_has i)
      have h2 : HasSum (fun k : ℕ ↦ f i (k + m)) (s (i + m) / baseProd (shiftBase β i) m) := by
        have hcongr : (fun k : ℕ ↦ f i (k + m)) =
            fun k : ℕ ↦ (baseProd (shiftBase β i) m)⁻¹ * f (i + m) k := by
          ext k
          dsimp [f]
          have hbp : baseProd (shiftBase β i) (k + m + 1) =
              baseProd (shiftBase β i) m * baseProd (shiftBase β (i + m)) (k + 1) := by
            rw [show k + m + 1 = m + (k + 1) by omega, baseProd_add, shiftBase_shiftBase]
          rw [hbp, shiftSeq_apply, shiftSeq_apply, show i + (k + m) = i + m + k by omega]
          field_simp [(hβ.shiftBase i).baseProd_ne_zero m,
            (hβ.shiftBase (i + m)).baseProd_ne_zero (k + 1)]
        rw [hcongr, div_eq_inv_mul]
        exact (hs_has (i + m)).mul_left _
      linarith [h1.unique h2]
    have hs_lt_one : ∀ i : ℕ, s i < 1 := fun i ↦ by
      let β' := shiftBase β i
      have hβ' : IsCantorBase β' := hβ.shiftBase i
      obtain ⟨m, hpre, hm⟩ := ha i
      change ∀ k < m, shiftSeq a i k = quasiGreedyOne β' k at hpre
      change shiftSeq a i m < quasiGreedyOne β' m at hm
      rw [hs_step i (m + 1), Finset.sum_range_succ, add_assoc]
      exact prefix_sum_tail_bound_lt_one hβ' hpre hm (hs_le_one (i + (m + 1)))
    -- Step 3: Inductively identify `greedyRem β (s 0) i = s i` and `greedyDigit β (s 0) i = a i`.
    have hmul_step : ∀ i : ℕ, β i * s i = (a i : ℝ) + s (i + 1) :=
      shiftedSum_step_one hβ hs_step
    have hrec : ∀ i : ℕ, greedyRem β (s 0) i = s i ∧ greedyDigit β (s 0) i = a i := by
      intro i
      induction i with
      | zero =>
        refine ⟨rfl, ?_⟩
        rw [greedyDigit_def, greedyRem_zero, hmul_step 0]
        exact (Nat.floor_eq_iff (by linarith [hs_nonneg 1])).mpr
          ⟨by linarith [hs_nonneg 1], by linarith [hs_lt_one 1]⟩
      | succ i ih =>
        have hrem_next : greedyRem β (s 0) (i + 1) = s (i + 1) := by
          rw [greedyRem_succ, ih.1, ih.2, hmul_step i]; ring
        refine ⟨hrem_next, ?_⟩
        rw [greedyDigit_def, hrem_next, hmul_step (i + 1)]
        exact (Nat.floor_eq_iff (by linarith [hs_nonneg (i + 2)])).mpr
          ⟨by linarith [hs_nonneg (i + 2)], by linarith [hs_lt_one (i + 2)]⟩
    exact ⟨s 0, ⟨hs_nonneg 0, hs_lt_one 0⟩, funext fun i ↦ (hrec i).2⟩

/-- Charlier–Cisternino lexicographic admissibility characterization on integer sequences
`a : ℕ → ℤ` under `IsCantorBase β` and `HasDivergentProd β`. -/
theorem exists_mem_Ico_greedyDigit_intCast_eq_iff {β : ℕ → ℝ} (hβ : IsCantorBase β)
    (hdiv : HasDivergentProd β) (a : ℕ → ℤ) :
    (∃ x ∈ Set.Ico (0 : ℝ) 1, ∀ k, a k = (greedyDigit β x k : ℤ)) ↔
      ∀ i : ℕ, toLex (0 : ℕ → ℤ) ≤ toLex (shiftSeq a i) ∧
        toLex (shiftSeq a i) < toLex (fun k ↦ (quasiGreedyOne (shiftBase β i) k : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, ha_eq⟩ i
    have hnat := (exists_mem_Ico_greedyDigit_eq_iff hβ hdiv (greedyDigit β x)).mp ⟨x, hx, rfl⟩ i
    have hshift_eq : shiftSeq a i = fun k ↦ (greedyDigit β x (i + k) : ℤ) := by
      ext k; exact ha_eq (i + k)
    rw [hshift_eq]
    refine ⟨Pi.toLex_monotone fun k ↦ Nat.cast_nonneg _, ?_⟩
    obtain ⟨m, hpre, hm⟩ := hnat
    refine ⟨m, fun j hj ↦ ?_, ?_⟩
    · simpa only [Pi.toLex_apply, shiftSeq_apply] using congrArg (Nat.cast : ℕ → ℤ) (hpre j hj)
    · simpa only [Pi.toLex_apply, shiftSeq_apply] using Int.ofNat_lt.mpr hm
  · intro ha
    have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
      have hle := Pi.apply_le_of_toLex (ha k).1 (i := 0) (by simp)
      simpa using hle
    let b : ℕ → ℕ := fun k ↦ (a k).toNat
    have hab : ∀ k, a k = (b k : ℤ) := fun k ↦ (Int.toNat_of_nonneg (ha_nonneg k)).symm
    have hb_lex : ∀ i : ℕ, toLex (shiftSeq b i) < toLex (quasiGreedyOne (shiftBase β i)) := by
      intro i
      obtain ⟨m, hpre, hm⟩ := (ha i).2
      refine ⟨m, fun j hj ↦ ?_, ?_⟩
      · have h := hpre j hj
        simp only [Pi.toLex_apply, shiftSeq_apply, hab] at h
        exact Int.ofNat.inj h
      · simp only [Pi.toLex_apply, shiftSeq_apply, hab] at hm
        exact Int.ofNat_lt.mp hm
    obtain ⟨x, hx, hgx⟩ := (exists_mem_Ico_greedyDigit_eq_iff hβ hdiv b).mpr hb_lex
    exact ⟨x, hx, fun k ↦ (hab k).trans (congrArg (Nat.cast : ℕ → ℤ) (congrFun hgx k).symm)⟩

end Numeration
