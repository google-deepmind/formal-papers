/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GaleRyser.Basic

/-!
# Constructive Gale--Ryser Theorem

This module proves the Gale--Ryser theorem characterizing the row-sum and column-sum vectors of
`{0, 1}`-valued matrices over `ℕ`, via the constructive column-by-column greedy algorithm with
rightmost tie-breaking:

1. **Single-column greedy step (`Matrix.galeRyserStep`)**: given an antitone row-sum vector
   `r : Fin m → ℕ` and a target column sum `d ≤ m`, places `d` ones in the largest rows with
   rightmost tie-breaking inside the threshold plateau, preserving antitonicity of the residual
   row-sum vector and maintaining the conjugate-partition majorization invariant.
2. **Constructive realization (`Matrix.galeRyserMatrixAntitone`, `Matrix.galeRyserMatrix`)**:
   explicit recursive construction of a `{0, 1}`-valued `m × n` matrix realizing any feasible
   pair `(r, c)`, with `O(m · n)` arithmetic steps across `n` columns.
3. **Gale--Ryser characterization**: general unsorted (`exists_isZeroOneValued_rowSum_colSum_iff`),
   antitone (`exists_isZeroOneValued_antitone_iff`), monotone line-sum
   (`exists_monotoneLineSum_isZeroOneValued_iff`), and real-majorization bridge
   (`exists_isZeroOneValued_rowSum_colSum_iff_real_majorizedBy`).
4. **Concrete witnesses**: realizable `(2, 2, 1)` / `(2, 2, 1)` and sharp non-realizable
   `(3, 2, 0)` / `(3, 1, 1)` witnesses on `Fin 3 × Fin 3`.

## Main declarations

* `Matrix.galeRyserStep`, `Matrix.galeRyserMatrixAntitone`, `Matrix.galeRyserMatrix`
* `Matrix.isZeroOneValued_galeRyserMatrixAntitone`, `Matrix.rowSum_galeRyserMatrixAntitone`,
  `Matrix.colSum_galeRyserMatrixAntitone`
* `Matrix.isZeroOneValued_galeRyserMatrix`, `Matrix.rowSum_galeRyserMatrix`,
  `Matrix.colSum_galeRyserMatrix`
* `Matrix.exists_isZeroOneValued_rowSum_colSum_iff`,
  `Matrix.exists_isZeroOneValued_antitone_iff`,
  `Matrix.exists_monotoneLineSum_isZeroOneValued_iff`,
  `Matrix.exists_isZeroOneValued_rowSum_colSum_iff_real_majorizedBy`
* `Matrix.exists_galeRyser_realizable_fin3`, `Matrix.exists_galeRyser_nonrealizable_fin3`
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### 1. Rightmost-tie-breaking greedy column step -/

section GreedyStep

variable {m n : ℕ}

/-- One greedy Gale--Ryser column step with rightmost tie-breaking: given an antitone row-sum
vector `r : Fin m → ℕ` and target column sum `d`, places `1` in all rows strictly exceeding the
threshold value `v = r ⟨d - 1, _⟩` and in the rightmost `d - a` rows of the plateau `{i | r i = v}`
(returning the zero column if `d = 0` or `m < d`). -/
def galeRyserStep (r : Fin m → ℕ) (d : ℕ) : Fin m → ℕ :=
  if h : 0 < d ∧ d ≤ m then
    let v := r ⟨d - 1, by omega⟩
    let a := (univ.filter fun i : Fin m ↦ v < r i).card
    let b := (univ.filter fun i : Fin m ↦ v ≤ r i).card
    fun i ↦ if i.val < a ∨ (b - (d - a) ≤ i.val ∧ i.val < b) then 1 else 0
  else fun _ ↦ 0

lemma galeRyserStep_def (r : Fin m → ℕ) (d : ℕ) :
    galeRyserStep r d =
      if h : 0 < d ∧ d ≤ m then
        let v := r ⟨d - 1, by omega⟩
        let a := (univ.filter fun i : Fin m ↦ v < r i).card
        let b := (univ.filter fun i : Fin m ↦ v ≤ r i).card
        fun i ↦ if i.val < a ∨ (b - (d - a) ≤ i.val ∧ i.val < b) then 1 else 0
      else fun _ ↦ 0 := rfl

@[simp, grind =]
lemma galeRyserStep_zero (r : Fin m → ℕ) : galeRyserStep r 0 = 0 := by
  ext i; simp [galeRyserStep]

lemma galeRyserStep_le_one (r : Fin m → ℕ) (d : ℕ) (i : Fin m) :
    galeRyserStep r d i ≤ 1 := by
  unfold galeRyserStep
  split_ifs
  · dsimp only
    split_ifs <;> omega
  · simp

lemma galeRyserStep_eq_zero_or_one (r : Fin m → ℕ) (d : ℕ) (i : Fin m) :
    galeRyserStep r d i = 0 ∨ galeRyserStep r d i = 1 := by
  have := galeRyserStep_le_one r d i
  omega

private lemma prefixSum_split {a k : ℕ} (hak : a ≤ k) (x : Fin m → ℕ) :
    TauCeti.prefixSum k x =
      TauCeti.prefixSum a x + ∑ i : Fin m with a ≤ i.val ∧ i.val < k, x i := by
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, ← sum_union]
  · congr 1; ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [mem_filter, mem_univ, true_and] at hi1 hi2
    omega

private lemma card_filter_Ico_fin {l u : ℕ} (hlu : l ≤ u) (hum : u ≤ m) :
    (univ.filter fun i : Fin m ↦ l ≤ i.val ∧ i.val < u).card = u - l := by
  have hdisj : Disjoint (univ.filter fun i : Fin m ↦ i.val < l)
      (univ.filter fun i : Fin m ↦ l ≤ i.val ∧ i.val < u) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    omega
  have hunion : (univ.filter fun i : Fin m ↦ i.val < l) ∪
      (univ.filter fun i : Fin m ↦ l ≤ i.val ∧ i.val < u) =
      univ.filter fun i : Fin m ↦ i.val < u := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
  have hcard := card_union_of_disjoint hdisj
  rw [hunion] at hcard
  have hlt (t : ℕ) (ht : t ≤ m) : (univ.filter fun i : Fin m ↦ i.val < t).card = t := by
    have hbij : (univ.filter fun i : Fin m ↦ i.val < t) = univ.map (Fin.castLEEmb ht) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, card_map, card_fin]
  rw [hlt u hum, hlt l (hlu.trans hum)] at hcard
  omega

/-- If `r` is antitone, `c : Fin (n + 1) → ℕ` is bounded by `m`, `d = c (Fin.last n) > 0`, and
`r` is majorized by `conjugateTuple m c`, then the threshold entry `r ⟨d - 1, _⟩` is positive. -/
private lemma threshold_pos_of_prefixSum_le {r : Fin m → ℕ} {c : Fin (n + 1) → ℕ}
    (hr : Antitone r) (hc : ∀ j, c j ≤ m)
    (hpref : ∀ k ≤ m, TauCeti.prefixSum k r ≤ TauCeti.prefixSum k (conjugateTuple m c))
    (hsum : ∑ i, r i = ∑ j, c j) (hd : 0 < c (Fin.last n)) :
    1 ≤ r ⟨c (Fin.last n) - 1, by have := hc (Fin.last n); omega⟩ := by
  set d := c (Fin.last n) with hd_def
  have hdm : d ≤ m := hc (Fin.last n)
  by_contra hv0
  have hv : r ⟨d - 1, by omega⟩ = 0 := by
    have : ¬ 1 ≤ r ⟨d - 1, by omega⟩ := hv0
    omega
  have htail : ∀ i : Fin m, ¬ i.val < d - 1 → r i = 0 := fun i hi ↦ by
    have hle : r i ≤ r ⟨d - 1, by omega⟩ := hr (Fin.le_def.mpr (show d - 1 ≤ i.val by omega))
    omega
  have hrsum : ∑ i, r i = TauCeti.prefixSum (d - 1) r := by
    rw [TauCeti.prefixSum_def, ← sum_filter_add_sum_filter_not univ (fun i : Fin m ↦ i.val < d -
        1) r]
    have hzero : ∑ i : Fin m with ¬ i.val < d - 1, r i = 0 :=
      sum_eq_zero fun i hi ↦ htail i (mem_filter.mp hi).2
    omega
  have hle := hpref (d - 1) (by omega)
  rw [prefixSum_conjugateTuple_eq_sum_min c (by omega)] at hle
  have hlt : ∑ j : Fin (n + 1), min (d - 1) (c j) < ∑ j : Fin (n + 1), c j := by
    refine sum_lt_sum (fun j _ ↦ min_le_right _ _) ⟨Fin.last n, mem_univ _, ?_⟩
    simp only [d]
    omega
  omega

private lemma antitone_sub_block_indicator {r col : Fin m → ℕ} {v a p b : ℕ}
    (hr : Antitone r) (ha_iff : ∀ i : Fin m, i.val < a ↔ v < r i)
    (hb_iff : ∀ i : Fin m, i.val < b ↔ v ≤ r i) (hap : a ≤ p) (hpb : p < b)
    (hcol_eq : ∀ i : Fin m, col i = if i.val < a ∨ (p ≤ i.val ∧ i.val < b) then 1 else 0) :
    Antitone fun i ↦ r i - col i := by
  intro i j hij
  have hrij : r j ≤ r i := hr hij
  dsimp only
  rw [hcol_eq i, hcol_eq j]
  by_cases hi1 : i.val < a
  · have hri : v < r i := (ha_iff i).mp hi1
    by_cases hj1 : j.val < a
    · simp [hi1, hj1]; omega
    · have hrj : r j ≤ v := by have := (ha_iff j).not.mp hj1; omega
      simp only [hi1, true_or, ↓reduceIte, hj1, false_or]
      split_ifs <;> omega
  · by_cases hi2 : i.val < p
    · have hri_ge : v ≤ r i := (hb_iff i).mp (by omega)
      have hri_le : r i ≤ v := by have := (ha_iff i).not.mp hi1; omega
      have hj1 : ¬ j.val < a := by omega
      have hrj_le : r j ≤ v := by have := (ha_iff j).not.mp hj1; omega
      simp only [hi1, false_or, show ¬ (p ≤ i.val ∧ i.val < b) by omega, ↓reduceIte, hj1]
      split_ifs <;> omega
    · by_cases hi3 : i.val < b
      · have hri_ge : v ≤ r i := (hb_iff i).mp hi3
        have hri_le : r i ≤ v := by have := (ha_iff i).not.mp hi1; omega
        have hj1 : ¬ j.val < a := by omega
        by_cases hj3 : j.val < b
        · have hrj_ge : v ≤ r j := (hb_iff j).mp hj3
          have hrj_le : r j ≤ v := by have := (ha_iff j).not.mp hj1; omega
          simp [hi1, hj1, show p ≤ i.val ∧ i.val < b by omega, show p ≤ j.val ∧ j.val < b by omega]
          omega
        · have hrj_lt : r j < v := by have := (hb_iff j).not.mp hj3; omega
          simp [hi1, hj1, show p ≤ i.val ∧ i.val < b by omega, hj3]
          omega
      · have hj1 : ¬ j.val < a := by omega
        have hj3 : ¬ j.val < b := by omega
        simp [hi1, hi3, hj1, hj3, hrij]

private lemma prefixSum_sub_le_conjugate_init {r col : Fin m → ℕ} {c : Fin (n + 1) → ℕ}
    {v a p b : ℕ} (ha_iff : ∀ i : Fin m, i.val < a ↔ v < r i)
    (hb_iff : ∀ i : Fin m, i.val < b ↔ v ≤ r i)
    (ha_lt_d : a < c (Fin.last n)) (hd_le_b : c (Fin.last n) ≤ b) (hb_le_m : b ≤ m)
    (hcol_eq : ∀ i : Fin m, col i = if i.val < a ∨ (p ≤ i.val ∧ i.val < b) then 1 else 0)
    (hcol_le : ∀ i : Fin m, col i ≤ r i) (hcol_sum : ∑ i : Fin m, col i = c (Fin.last n))
    (hpref : ∀ k ≤ m, TauCeti.prefixSum k r ≤ TauCeti.prefixSum k (conjugateTuple m c)) :
    ∀ k ≤ m, TauCeti.prefixSum k (fun i ↦ r i - col i) ≤
      TauCeti.prefixSum k (conjugateTuple m (Fin.init c)) := by
  set d := c (Fin.last n)
  have hpref_le_a : ∀ k ≤ a,
      TauCeti.prefixSum k (fun i ↦ r i - col i) ≤
        TauCeti.prefixSum k (conjugateTuple m (Fin.init c)) := by
    intro k hka
    have hk_le_m : k ≤ m := by omega
    have h1 := hpref k hk_le_m
    rw [prefixSum_conjugateTuple_succ c hk_le_m, min_eq_left (by omega : k ≤ d)] at h1
    have hcard_k : (univ.filter fun i : Fin m ↦ i.val < k).card = k := by
      simpa using card_filter_Ico_fin (m := m) (Nat.zero_le k) hk_le_m
    have hadd : TauCeti.prefixSum k (fun i ↦ r i - col i) + k = TauCeti.prefixSum k r := by
      calc TauCeti.prefixSum k (fun i ↦ r i - col i) + k
          = ∑ i : Fin m with i.val < k, (r i - col i) + ∑ i : Fin m with i.val < k, 1 := by
            rw [TauCeti.prefixSum_def, sum_const, smul_eq_mul, mul_one, hcard_k]
        _ = ∑ i : Fin m with i.val < k, (r i - col i + 1) := by rw [← sum_add_distrib]
        _ = TauCeti.prefixSum k r := by
            rw [TauCeti.prefixSum_def]
            refine sum_congr rfl fun i hi ↦ ?_
            have hik : i.val < k := (mem_filter.mp hi).2
            have hci : col i = 1 := by simp [hcol_eq i, show i.val < a by omega]
            have hle := hcol_le i; rw [hci] at hle ⊢; omega
    omega
  have hpref_ge_b : ∀ k, b ≤ k → k ≤ m →
      TauCeti.prefixSum k (fun i ↦ r i - col i) ≤
        TauCeti.prefixSum k (conjugateTuple m (Fin.init c)) := by
    intro k hbk hkm
    have h1 := hpref k hkm
    rw [prefixSum_conjugateTuple_succ c hkm, min_eq_right (by omega : d ≤ k)] at h1
    have hsplit := sum_filter_add_sum_filter_not univ (fun i : Fin m ↦ i.val < k) col
    have htail0 : ∑ i : Fin m with ¬ i.val < k, col i = 0 :=
      sum_eq_zero fun i hi ↦ by
        have hik : ¬ i.val < k := (mem_filter.mp hi).2
        rw [hcol_eq i]; simp [show ¬ (i.val < a ∨ p ≤ i.val ∧ i.val < b) by omega]
    have hcol_pref : TauCeti.prefixSum k col = d := by rw [TauCeti.prefixSum_def]; omega
    have hadd : TauCeti.prefixSum k (fun i ↦ r i - col i) + TauCeti.prefixSum k col =
        TauCeti.prefixSum k r := by
      rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, TauCeti.prefixSum_def, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hcol_le i)
    omega
  intro k hkm
  by_cases hka : k ≤ a
  · exact hpref_le_a k hka
  · by_cases hbk : b ≤ k
    · exact hpref_ge_b k hbk hkm
    · have hak : a < k := by omega
      have hkb : k < b := by omega
      set r' : Fin m → ℕ := fun i ↦ r i - col i
      set q : Fin m → ℕ := conjugateTuple m (Fin.init c)
      have hq_anti : Antitone q := antitone_conjugateTuple m (Fin.init c)
      have hr'_mid : ∀ t : Fin m, a ≤ t.val → t.val < b → v - 1 ≤ r' t ∧ r' t ≤ v := by
        intro t hat htb
        have hrt_ge : v ≤ r t := (hb_iff t).mp htb
        have hrt_le : r t ≤ v := by have := (ha_iff t).not.mp (by omega); omega
        have hct : col t ≤ 1 := by rw [hcol_eq t]; split_ifs <;> omega
        simp only [r']; omega
      have hga : TauCeti.prefixSum a r' ≤ TauCeti.prefixSum a q := hpref_le_a a le_rfl
      have hgb : TauCeti.prefixSum b r' ≤ TauCeti.prefixSum b q := hpref_ge_b b le_rfl hb_le_m
      by_cases hqk : v ≤ q ⟨k, by omega⟩
      · rw [prefixSum_split (le_of_lt hak) r', prefixSum_split (le_of_lt hak) q]
        refine add_le_add hga (sum_le_sum fun t ht ↦ ?_)
        simp only [mem_filter, mem_univ, true_and] at ht
        have hqt : v ≤ q t := hqk.trans (hq_anti (Fin.le_def.mpr (show t.val ≤ k by omega)))
        exact (hr'_mid t ht.1 (by omega)).2.trans hqt
      · have hqk_le : q ⟨k, by omega⟩ ≤ v - 1 := by omega
        have htail : ∑ t : Fin m with k ≤ t.val ∧ t.val < b, q t ≤
            ∑ t : Fin m with k ≤ t.val ∧ t.val < b, r' t := by
          refine sum_le_sum fun t ht ↦ ?_
          simp only [mem_filter, mem_univ, true_and] at ht
          have hqt : q t ≤ v - 1 :=
            (hq_anti (Fin.le_def.mpr (show k ≤ t.val by omega))).trans hqk_le
          exact hqt.trans (hr'_mid t (by omega) ht.2).1
        rw [prefixSum_split (le_of_lt hkb) r', prefixSum_split (le_of_lt hkb) q] at hgb
        omega

/-- Key invariant of the greedy rightmost-tie-breaking step: subtracting `galeRyserStep r d`
from an antitone `r` produces an antitone residual `r'` with `col ≤ r`, `∑ col = d`,
`∑ r' = ∑ Fin.init c`, and `prefixSum k r' ≤ prefixSum k (conjugateTuple m (Fin.init c))` for
every `k ≤ m`. -/
private lemma galeRyserStep_invariant {r : Fin m → ℕ} {c : Fin (n + 1) → ℕ}
    (hr : Antitone r) (hc : ∀ j, c j ≤ m)
    (hpref : ∀ k ≤ m, TauCeti.prefixSum k r ≤ TauCeti.prefixSum k (conjugateTuple m c))
    (hsum : ∑ i, r i = ∑ j, c j) :
    let col := galeRyserStep r (c (Fin.last n))
    let r' := fun i ↦ r i - col i
    (∀ i, col i ≤ r i) ∧
      ∑ i, col i = c (Fin.last n) ∧
      Antitone r' ∧
      (∀ k ≤ m, TauCeti.prefixSum k r' ≤ TauCeti.prefixSum k (conjugateTuple m (Fin.init c))) ∧
      ∑ i, r' i = ∑ j, Fin.init c j := by
  set d := c (Fin.last n)
  have hdm : d ≤ m := hc (Fin.last n)
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hcol : galeRyserStep r d = 0 := by rw [hd0]; exact galeRyserStep_zero r
    refine ⟨fun i ↦ by simp [hcol], by simp [hd0], ?_, ?_, ?_⟩
    · simpa [hcol] using hr
    · intro k hk
      have h1 := hpref k hk
      rw [prefixSum_conjugateTuple_succ c hk, show c (Fin.last n) = 0 from hd0,
        Nat.min_zero, add_zero] at h1
      simpa [hcol] using h1
    · have hsc : ∑ j : Fin (n + 1), c j = ∑ j : Fin n, Fin.init c j + d := by
        rw [Fin.sum_univ_castSucc]; rfl
      simpa [hcol, hd0] using hsum.trans hsc
  · have hv_pos : 1 ≤ r ⟨d - 1, by omega⟩ :=
      threshold_pos_of_prefixSum_le hr hc hpref hsum hdpos
    set v := r ⟨d - 1, by omega⟩
    set a := (univ.filter fun i : Fin m ↦ v < r i).card
    set b := (univ.filter fun i : Fin m ↦ v ≤ r i).card
    set p := b - (d - a)
    have ha_iff : ∀ i : Fin m, i.val < a ↔ v < r i := fun _ ↦
      Tuple.lt_card_gt_iff_apply_gt_of_antitone hr
    have hb_iff : ∀ i : Fin m, i.val < b ↔ v ≤ r i := fun _ ↦
      Tuple.lt_card_ge_iff_apply_ge_of_antitone hr
    have ha_lt_d : a < d := by
      have hnot : ¬ (d - 1 < a) := fun hlt ↦ lt_irrefl v ((ha_iff ⟨d - 1, by omega⟩).mp hlt)
      omega
    have hd_le_b : d ≤ b := by
      have hlt : d - 1 < b := (hb_iff ⟨d - 1, by omega⟩).mpr le_rfl; omega
    have hb_le_m : b ≤ m := by simpa using card_le_univ (univ.filter fun i : Fin m ↦ v ≤ r i)
    have hap : a ≤ p := by omega
    have hpb : p < b := by omega
    have hcol_eq : ∀ i : Fin m, galeRyserStep r d i =
        if i.val < a ∨ (p ≤ i.val ∧ i.val < b) then 1 else 0 := fun i ↦ by
      simp [galeRyserStep, hdpos, hdm, v, a, b, p]
    have hcol_le : ∀ i : Fin m, galeRyserStep r d i ≤ r i := fun i ↦ by
      rw [hcol_eq i]
      split_ifs with h
      · rcases h with hia | ⟨_, hib⟩
        · have := (ha_iff i).mp hia; omega
        · have := (hb_iff i).mp hib; omega
      · exact Nat.zero_le _
    have hcol_sum : ∑ i : Fin m, galeRyserStep r d i = d := by
      simp_rw [hcol_eq]; rw [sum_boole, Nat.cast_id]
      have hdisj : Disjoint (univ.filter fun i : Fin m ↦ i.val < a)
          (univ.filter fun i : Fin m ↦ p ≤ i.val ∧ i.val < b) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
      have hunion : (univ.filter fun i : Fin m ↦ i.val < a ∨ p ≤ i.val ∧ i.val < b) =
          (univ.filter fun i : Fin m ↦ i.val < a) ∪
            (univ.filter fun i : Fin m ↦ p ≤ i.val ∧ i.val < b) := by
        ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
      rw [hunion, card_union_of_disjoint hdisj,
        show (univ.filter fun i : Fin m ↦ i.val < a).card = a by
          simpa using card_filter_Ico_fin (m := m) (Nat.zero_le a) (by omega),
        card_filter_Ico_fin (le_of_lt hpb) hb_le_m]
      omega
    have hsum_r' : ∑ i : Fin m, (r i - galeRyserStep r d i) = ∑ j : Fin n, Fin.init c j := by
      have hadd : ∑ i : Fin m, (r i - galeRyserStep r d i) + ∑ i : Fin m, galeRyserStep r d i =
          ∑ i : Fin m, r i := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hcol_le i)
      have hsc : ∑ j : Fin (n + 1), c j = ∑ j : Fin n, Fin.init c j + d := by
        rw [Fin.sum_univ_castSucc]; rfl
      omega
    exact ⟨hcol_le, hcol_sum,
      antitone_sub_block_indicator hr ha_iff hb_iff hap hpb hcol_eq,
      prefixSum_sub_le_conjugate_init ha_iff hb_iff ha_lt_d hd_le_b hb_le_m hcol_eq hcol_le
        hcol_sum hpref,
      hsum_r'⟩

end GreedyStep

/-! ### 2. Constructive Gale--Ryser realization -/

section ConstructiveRealization

variable {m n : ℕ}

/-- Constructive column-by-column Gale--Ryser algorithm for an antitone row-sum vector
`r : Fin m → ℕ` and column-sum vector `c : Fin n → ℕ`. -/
def galeRyserMatrixAntitone : ∀ {n : ℕ}, (Fin m → ℕ) → (Fin n → ℕ) → Matrix (Fin m) (Fin n) ℕ
  | 0, _, _ => Matrix.of fun _ j ↦ Fin.elim0 j
  | _ + 1, r, c =>
    let col := galeRyserStep r (c (Fin.last _))
    let rest := galeRyserMatrixAntitone (fun i ↦ r i - col i) (Fin.init c)
    Matrix.of fun i ↦ Fin.snoc (rest i) (col i)

/-- Constructive Gale--Ryser realization for an arbitrary (possibly unsorted) row-sum vector
`r : Fin m → ℕ` and column-sum vector `c : Fin n → ℕ`, obtained by sorting `r` descending,
running `galeRyserMatrixAntitone`, and permuting rows back. -/
noncomputable def galeRyserMatrix (r : Fin m → ℕ) (c : Fin n → ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  (galeRyserMatrixAntitone (r ∘ Tuple.sortDesc r) c).submatrix (Tuple.sortDesc r).symm id

lemma galeRyserMatrix_def (r : Fin m → ℕ) (c : Fin n → ℕ) :
    galeRyserMatrix r c =
      (galeRyserMatrixAntitone (r ∘ Tuple.sortDesc r) c).submatrix (Tuple.sortDesc r).symm id :=
  rfl

@[simp, grind =]
lemma galeRyserMatrixAntitone_succ_last (r : Fin m → ℕ) (c : Fin (n + 1) → ℕ) (i : Fin m) :
    galeRyserMatrixAntitone r c i (Fin.last n) = galeRyserStep r (c (Fin.last n)) i := by
  simp [galeRyserMatrixAntitone]

@[simp, grind =]
lemma galeRyserMatrixAntitone_succ_castSucc (r : Fin m → ℕ) (c : Fin (n + 1) → ℕ)
    (i : Fin m) (j : Fin n) :
    galeRyserMatrixAntitone r c i (Fin.castSucc j) =
      galeRyserMatrixAntitone (fun k ↦ r k - galeRyserStep r (c (Fin.last n)) k)
        (Fin.init c) i j := by
  simp [galeRyserMatrixAntitone]

@[simp, grind =]
lemma galeRyserMatrix_apply (r : Fin m → ℕ) (c : Fin n → ℕ) (i : Fin m) (j : Fin n) :
    galeRyserMatrix r c i j =
      galeRyserMatrixAntitone (r ∘ Tuple.sortDesc r) c ((Tuple.sortDesc r).symm i) j :=
  rfl

/-- `galeRyserMatrixAntitone r c` is always `{0, 1}`-valued. -/
theorem isZeroOneValued_galeRyserMatrixAntitone :
    ∀ {n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ), (galeRyserMatrixAntitone r c).IsZeroOneValued
  | 0, _, _ => fun _ j ↦ Fin.elim0 j
  | n + 1, r, c => by
    intro i j
    refine Fin.lastCases ?_ ?_ j
    · simp only [galeRyserMatrixAntitone, of_apply, Fin.snoc_last]
      exact galeRyserStep_eq_zero_or_one r (c (Fin.last n)) i
    · intro k
      simp only [galeRyserMatrixAntitone, of_apply, Fin.snoc_castSucc]
      exact isZeroOneValued_galeRyserMatrixAntitone _ (Fin.init c) i k

/-- `galeRyserMatrix r c` is always `{0, 1}`-valued. -/
theorem isZeroOneValued_galeRyserMatrix (r : Fin m → ℕ) (c : Fin n → ℕ) :
    (galeRyserMatrix r c).IsZeroOneValued :=
  (isZeroOneValued_galeRyserMatrixAntitone (r ∘ Tuple.sortDesc r) c).submatrix _ _

private lemma galeRyserMatrixAntitone_spec :
    ∀ {n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ},
      Antitone r → (∀ j, c j ≤ m) →
      (∀ k ≤ m, TauCeti.prefixSum k r ≤ TauCeti.prefixSum k (conjugateTuple m c)) →
      ∑ i, r i = ∑ j, c j →
      (galeRyserMatrixAntitone r c).rowSum = r ∧ (galeRyserMatrixAntitone r c).colSum = c
  | 0, r, c, _, _, _, hsum => by
    constructor
    · ext i
      have hr0 : ∀ i : Fin m, r i = 0 := by
        have : ∑ i : Fin m, r i = 0 := by simpa using hsum
        exact fun i ↦ Nat.eq_zero_of_le_zero (by
          rw [← this]; exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
      simp [rowSum_apply, hr0 i]
    · ext j; exact Fin.elim0 j
  | n + 1, r, c, hr, hc, hpref, hsum => by
    obtain ⟨hcol_le, hcol_sum, hr'_anti, hpref', hsum'⟩ :=
      galeRyserStep_invariant hr hc hpref hsum
    have hc' : ∀ j, Fin.init c j ≤ m := fun j ↦ hc (Fin.castSucc j)
    obtain ⟨hrow_rest, hcol_rest⟩ :=
      galeRyserMatrixAntitone_spec hr'_anti hc' hpref' hsum'
    constructor
    · ext i
      have hrow_i : (galeRyserMatrixAntitone r c).rowSum i =
          (galeRyserMatrixAntitone (fun k ↦ r k - galeRyserStep r (c (Fin.last n)) k)
            (Fin.init c)).rowSum i + galeRyserStep r (c (Fin.last n)) i := by
        simp only [galeRyserMatrixAntitone, rowSum_apply, of_apply, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last]
      rw [hrow_i, hrow_rest]
      exact Nat.sub_add_cancel (hcol_le i)
    · ext j
      refine Fin.lastCases ?_ ?_ j
      · simpa only [galeRyserMatrixAntitone, colSum_apply, of_apply, Fin.snoc_last] using hcol_sum
      · intro k
        have hk : (galeRyserMatrixAntitone r c).colSum (Fin.castSucc k) =
            (galeRyserMatrixAntitone (fun i ↦ r i - galeRyserStep r (c (Fin.last n)) i)
              (Fin.init c)).colSum k := by
          simp only [galeRyserMatrixAntitone, colSum_apply, of_apply, Fin.snoc_castSucc]
        rw [hk, hcol_rest]
        rfl

/-- Under the Gale--Ryser majorization conditions for antitone `r`, `galeRyserMatrixAntitone r c`
has row sums `r`. -/
theorem rowSum_galeRyserMatrixAntitone {r : Fin m → ℕ} {c : Fin n → ℕ}
    (hr : Antitone r) (hc : ∀ j, c j ≤ m) (hmaj : NatMajorizedBy r (conjugateTuple m c)) :
    (galeRyserMatrixAntitone r c).rowSum = r := by
  rw [natMajorizedBy_iff_of_antitone hr (antitone_conjugateTuple m c),
    sum_conjugateTuple hc] at hmaj
  exact (galeRyserMatrixAntitone_spec hr hc hmaj.1 hmaj.2).1

/-- Under the Gale--Ryser majorization conditions for antitone `r`, `galeRyserMatrixAntitone r c`
has column sums `c`. -/
theorem colSum_galeRyserMatrixAntitone {r : Fin m → ℕ} {c : Fin n → ℕ}
    (hr : Antitone r) (hc : ∀ j, c j ≤ m) (hmaj : NatMajorizedBy r (conjugateTuple m c)) :
    (galeRyserMatrixAntitone r c).colSum = c := by
  rw [natMajorizedBy_iff_of_antitone hr (antitone_conjugateTuple m c),
    sum_conjugateTuple hc] at hmaj
  exact (galeRyserMatrixAntitone_spec hr hc hmaj.1 hmaj.2).2

/-- Under the general Gale--Ryser conditions, `galeRyserMatrix r c` has row sums `r`. -/
theorem rowSum_galeRyserMatrix {r : Fin m → ℕ} {c : Fin n → ℕ}
    (hc : ∀ j, c j ≤ m) (hmaj : NatMajorizedBy r (conjugateTuple m c)) :
    (galeRyserMatrix r c).rowSum = r := by
  have hmaj' : NatMajorizedBy (r ∘ Tuple.sortDesc r) (conjugateTuple m c) :=
    (natMajorizedBy_comp_perm_left_iff r (conjugateTuple m c) (Tuple.sortDesc r)).mpr hmaj
  ext i
  rw [galeRyserMatrix_def]
  have hid : (galeRyserMatrixAntitone (r ∘ Tuple.sortDesc r) c).submatrix
      (Tuple.sortDesc r).symm (Equiv.refl (Fin n)) =
      (galeRyserMatrixAntitone (r ∘ Tuple.sortDesc r) c).submatrix (Tuple.sortDesc r).symm id := rfl
  rw [← hid, rowSum_submatrix_equiv,
    rowSum_galeRyserMatrixAntitone (Tuple.antitone_sortDesc r) hc hmaj']
  simp

/-- Under the general Gale--Ryser conditions, `galeRyserMatrix r c` has column sums `c`. -/
theorem colSum_galeRyserMatrix {r : Fin m → ℕ} {c : Fin n → ℕ}
    (hc : ∀ j, c j ≤ m) (hmaj : NatMajorizedBy r (conjugateTuple m c)) :
    (galeRyserMatrix r c).colSum = c := by
  have hmaj' : NatMajorizedBy (r ∘ Tuple.sortDesc r) (conjugateTuple m c) :=
    (natMajorizedBy_comp_perm_left_iff r (conjugateTuple m c) (Tuple.sortDesc r)).mpr hmaj
  ext j
  rw [galeRyserMatrix_def, colSum_submatrix_equiv,
    colSum_galeRyserMatrixAntitone (Tuple.antitone_sortDesc r) hc hmaj']
  rfl

end ConstructiveRealization

/-! ### 3. Main Gale--Ryser theorems -/

section GaleRyserTheorems

variable {m n : ℕ}

/-- **Gale--Ryser Theorem (general unsorted form)**: there exists a `{0, 1}`-valued `m × n` matrix
with row sums `r` and column sums `c` if and only if every `c j ≤ m` and `r` is discretely
majorized by the conjugate tuple `conjugateTuple m c`. -/
theorem exists_isZeroOneValued_rowSum_colSum_iff (r : Fin m → ℕ) (c : Fin n → ℕ) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ, A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = c) ↔
      (∀ j, c j ≤ m) ∧ NatMajorizedBy r (conjugateTuple m c) := by
  constructor
  · rintro ⟨A, hA, rfl, rfl⟩
    exact ⟨fun j ↦ by simpa using hA.colSum_le_card j, hA.natMajorizedBy_conjugateTuple⟩
  · rintro ⟨hc, hmaj⟩
    exact ⟨galeRyserMatrix r c, isZeroOneValued_galeRyserMatrix r c,
      rowSum_galeRyserMatrix hc hmaj, colSum_galeRyserMatrix hc hmaj⟩

/-- **Gale--Ryser Theorem (antitone row-sum form)**: when `r` is antitone, a `{0, 1}`-valued
`m × n` matrix with row sums `r` and column sums `c` exists if and only if `∀ j, c j ≤ m`,
every prefix sum of `r` is at most that of `conjugateTuple m c`, and `∑ i, r i = ∑ j, c j`. -/
theorem exists_isZeroOneValued_antitone_iff {r : Fin m → ℕ} (hr : Antitone r) (c : Fin n → ℕ) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ, A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = c) ↔
      (∀ j, c j ≤ m) ∧
        (∀ k ≤ m, TauCeti.prefixSum k r ≤ TauCeti.prefixSum k (conjugateTuple m c)) ∧
        ∑ i, r i = ∑ j, c j := by
  rw [exists_isZeroOneValued_rowSum_colSum_iff,
    natMajorizedBy_iff_of_antitone hr (antitone_conjugateTuple m c)]
  refine ⟨fun ⟨hc, hpref, hsum⟩ ↦ ⟨hc, hpref, hsum.trans (sum_conjugateTuple hc)⟩,
    fun ⟨hc, hpref, hsum⟩ ↦ ⟨hc, hpref, hsum.trans (sum_conjugateTuple hc).symm⟩⟩

/-- **Gale--Ryser Theorem (monotone line-sum form)**: when both `r` and `c` are antitone, a
`{0, 1}`-valued `m × n` matrix with monotone line sums `r` and `c` exists under the exact same
prefix-sum and total-sum conditions. -/
theorem exists_monotoneLineSum_isZeroOneValued_iff {r : Fin m → ℕ} {c : Fin n → ℕ}
    (hr : Antitone r) (hc : Antitone c) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ,
        A.IsZeroOneValued ∧ A.IsMonotoneLineSum ∧ A.rowSum = r ∧ A.colSum = c) ↔
      (∀ j, c j ≤ m) ∧
        (∀ k ≤ m, TauCeti.prefixSum k r ≤ TauCeti.prefixSum k (conjugateTuple m c)) ∧
        ∑ i, r i = ∑ j, c j := by
  rw [← exists_isZeroOneValued_antitone_iff hr c]
  constructor
  · rintro ⟨A, hA, _, hrow, hcol⟩; exact ⟨A, hA, hrow, hcol⟩
  · rintro ⟨A, hA, hrow, hcol⟩
    exact ⟨A, hA, by rw [isMonotoneLineSum_iff, hrow, hcol]; exact ⟨hr, hc⟩, hrow, hcol⟩

/-- **Gale--Ryser Theorem (real majorization bridge)**: a `{0, 1}`-valued matrix with line sums
`(r, c)` exists if and only if `∀ j, c j ≤ m` and `(r : Fin m → ℝ)` is majorized by
`(conjugateTuple m c : Fin m → ℝ)` in the sense of `TauCeti.MajorizedBy`. -/
theorem exists_isZeroOneValued_rowSum_colSum_iff_real_majorizedBy
    (r : Fin m → ℕ) (c : Fin n → ℕ) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ, A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = c) ↔
      (∀ j, c j ≤ m) ∧
        TauCeti.MajorizedBy (fun i ↦ (r i : ℝ)) (fun i ↦ (conjugateTuple m c i : ℝ)) := by
  rw [exists_isZeroOneValued_rowSum_colSum_iff, natMajorizedBy_iff_real_majorizedBy]

end GaleRyserTheorems

/-! ### 4. Concrete realizable and non-realizable witnesses -/

section Witnesses

/-- Concrete realizable witness on `Fin 3 × Fin 3`: the monotone pair `(2, 2, 1)` / `(2, 2, 1)`
admits a `{0, 1}`-valued matrix with monotone line sums. -/
theorem exists_galeRyser_realizable_fin3 :
    ∃ A : Matrix (Fin 3) (Fin 3) ℕ,
      A.IsZeroOneValued ∧ A.IsMonotoneLineSum ∧
        A.rowSum = ![2, 2, 1] ∧ A.colSum = ![2, 2, 1] := by
  have hr : Antitone (![2, 2, 1] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [exists_monotoneLineSum_isZeroOneValued_iff hr hr]
  refine ⟨fun j ↦ by fin_cases j <;> simp, fun k hk ↦ ?_, by simp [Fin.sum_univ_three]⟩
  rw [prefixSum_conjugateTuple_eq_sum_min _ hk]
  interval_cases k <;> simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_three]

/-- Concrete sharp non-realizable witness on `Fin 3 × Fin 3`: `(3, 2, 0)` / `(3, 1, 1)` are both
antitone, bounded by `3`, and have equal total sum `5`, yet admit no `{0, 1}`-matrix realization
because majorization fails at `k = 2`. -/
theorem exists_galeRyser_nonrealizable_fin3 :
    let r : Fin 3 → ℕ := ![3, 2, 0]
    let c : Fin 3 → ℕ := ![3, 1, 1]
    Antitone r ∧ Antitone c ∧ (∀ i, r i ≤ 3) ∧ (∀ j, c j ≤ 3) ∧
      (∑ i, r i = ∑ j, c j) ∧
      ¬ ∃ A : Matrix (Fin 3) (Fin 3) ℕ, A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = c := by
  have hr : Antitone (![3, 2, 0] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hc : Antitone (![3, 1, 1] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨hr, hc, fun i ↦ by fin_cases i <;> simp, fun j ↦ by fin_cases j <;> simp,
    by simp [Fin.sum_univ_three], ?_⟩
  rw [exists_isZeroOneValued_antitone_iff hr]
  intro h
  have h2 := h.2.1 2 (by omega)
  rw [prefixSum_conjugateTuple_eq_sum_min _ (by omega)] at h2
  simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_three] at h2

end Witnesses

end Matrix
