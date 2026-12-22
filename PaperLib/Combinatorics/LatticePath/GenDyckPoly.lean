/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Analytic.Pringsheim
public import PaperLib.Combinatorics.LatticePath.GenDyck

/-!
# Generalized `m`-Dyck Paths: Characteristic Polynomials and Height Generating Series

Characteristic polynomials `genDyckCharPoly m h` and first-return generating series
`genDyckHeightSeries m h` for height-bounded closed generalized `m`-Dyck paths, establishing the
polynomial recurrence `genDyckCharPoly_succ`, the generating-series recurrence
`genDyckHeightSeries_recurrence`, and the rational identity
`P_{m, h + 1}(X) * R_h(X) = P_{m, h}(X)`.

## Main declarations

- `Combinatorics.genDyckCharPoly`, `Combinatorics.genDyckCharPoly_eq_one_of_le`,
  `Combinatorics.coeff_zero_genDyckCharPoly`, `Combinatorics.constantCoeff_genDyckCharPoly`,
  `Combinatorics.genDyckCharPoly_succ`.
- `Combinatorics.genDyckHeightSeries`, `Combinatorics.genDyckHeightSeries_def`,
  `Combinatorics.instHasNonnegCoeffsGenDyckHeightSeries`,
  `Combinatorics.constantCoeff_genDyckHeightSeries`,
  `Combinatorics.genDyckHeightSeries_eq_one_of_lt`,
  `Combinatorics.genDyckHeightSeries_recurrence`,
  `Combinatorics.genDyckCharPoly_mul_genDyckHeightSeries`.

## References

* Adam Sanitt, John Talbot, *The density Tur\'an problem for hypergraphs*, arXiv:2108.13709
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped PowerSeries

namespace Combinatorics

/-! ### Characteristic polynomials -/

/-- Characteristic polynomial `P_{m, n}` governing closed `h`-height-bounded generalized
`m`-Dyck paths. -/
noncomputable def genDyckCharPoly (m n : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n / (m + 1) + 1),
    (-Polynomial.X) ^ i * Polynomial.C (((n - m * i).choose i : ℕ) : ℝ)

/-- Definitional unfolding lemma for `genDyckCharPoly`. -/
theorem genDyckCharPoly_def (m n : ℕ) :
    genDyckCharPoly m n =
      ∑ i ∈ Finset.range (n / (m + 1) + 1),
        (-Polynomial.X) ^ i * Polynomial.C (((n - m * i).choose i : ℕ) : ℝ) := by
  unfold genDyckCharPoly; rfl

/-- For `n ≤ m`, `genDyckCharPoly m n = 1`. -/
@[simp, grind =]
theorem genDyckCharPoly_eq_one_of_le {m n : ℕ} (hn : n ≤ m) :
    genDyckCharPoly m n = 1 := by
  rw [genDyckCharPoly_def, Nat.div_eq_of_lt (Nat.lt_succ_of_le hn), zero_add,
    Finset.sum_range_one]
  simp

/-- The degree-`0` coefficient of `genDyckCharPoly m n` is `1`. -/
@[simp, grind =]
theorem coeff_zero_genDyckCharPoly (m n : ℕ) : (genDyckCharPoly m n).coeff 0 = 1 := by
  rw [genDyckCharPoly_def, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [Polynomial.lcoeff_apply, pow_succ', neg_mul, Polynomial.coeff_mul_C, Polynomial.coeff_neg,
      Polynomial.coeff_X_mul_zero, neg_zero, zero_mul]
  · intro h0; simp at h0

/-- The constant coefficient of `genDyckCharPoly m n` is `1`. -/
theorem constantCoeff_genDyckCharPoly (m n : ℕ) :
    Polynomial.constantCoeff (genDyckCharPoly m n) = 1 := by simp

private theorem genDyckCharPoly_eq_sum_of_le {m n N : ℕ} (hN : n / (m + 1) + 1 ≤ N) :
    genDyckCharPoly m n =
      ∑ i ∈ Finset.range N,
        (-Polynomial.X) ^ i * Polynomial.C (((n - m * i).choose i : ℕ) : ℝ) := by
  rw [genDyckCharPoly_def]
  have hsub : (∑ i ∈ Finset.range (n / (m + 1) + 1),
        (-Polynomial.X) ^ i * Polynomial.C (((n - m * i).choose i : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range N,
        (-Polynomial.X) ^ i * Polynomial.C (((n - m * i).choose i : ℕ) : ℝ) := by
    refine Finset.sum_subset (Finset.range_mono hN) fun i hi hni ↦ ?_
    rw [Finset.mem_range] at hi hni
    have hmule : n < (m + 1) * i := by
      by_contra hle; push Not at hle
      have hdiv : i ≤ n / (m + 1) :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (by rw [mul_comm]; exact hle)
      omega
    have hdiv0 := Nat.zero_le (n / (m + 1))
    have hi1 : 1 ≤ i := by omega
    have hmul : (m + 1) * i = m * i + i := by ring
    have hlt' : n < m * i + i := by linarith
    have hlt : n - m * i < i := by by_cases hmi : m * i ≤ n <;> omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  exact hsub

/-- Recurrence relation for `genDyckCharPoly` when `1 ≤ m` and `m ≤ n`. -/
theorem genDyckCharPoly_succ {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    genDyckCharPoly m (n + 1) =
      genDyckCharPoly m n - Polynomial.X * genDyckCharPoly m (n - m) := by
  have h1 : (n + 1) / (m + 1) + 1 ≤ n + 2 := by have := Nat.div_le_self (n + 1) (m + 1); omega
  have h2 : n / (m + 1) + 1 ≤ n + 2 := by have := Nat.div_le_self n (m + 1); omega
  have h3 : (n - m) / (m + 1) + 1 ≤ n + 1 := by have := Nat.div_le_self (n - m) (m + 1); omega
  rw [genDyckCharPoly_eq_sum_of_le h1, genDyckCharPoly_eq_sum_of_le h2,
    genDyckCharPoly_eq_sum_of_le h3, Finset.mul_sum]
  have hsum1 :
      (∑ i ∈ Finset.range (n + 2),
          (-Polynomial.X) ^ i * Polynomial.C ((((n + 1 - m * i).choose i : ℕ) : ℝ))) =
        1 + ∑ i ∈ Finset.range (n + 1), (-Polynomial.X) ^ (i + 1) *
          Polynomial.C ((((n + 1 - m * (i + 1)).choose (i + 1) : ℕ) : ℝ)) := by
    rw [Finset.sum_range_succ']; simp [add_comm]
  have hsum2 :
      (∑ i ∈ Finset.range (n + 2),
          (-Polynomial.X) ^ i * Polynomial.C (((n - m * i).choose i : ℕ) : ℝ)) =
        1 + ∑ i ∈ Finset.range (n + 1), (-Polynomial.X) ^ (i + 1) *
          Polynomial.C (((n - m * (i + 1)).choose (i + 1) : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ']; simp [add_comm]
  rw [hsum1, hsum2, sub_eq_add_neg, add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : n - m - m * i = n - m * (i + 1) := by rw [Nat.sub_sub, mul_add, mul_one, add_comm m]
  have hch : (n + 1 - m * (i + 1)).choose (i + 1) =
      (n - m * (i + 1)).choose (i + 1) + (n - m * (i + 1)).choose i := by
    by_cases hmi : m * (i + 1) ≤ n
    · rw [show n + 1 - m * (i + 1) = (n - m * (i + 1)) + 1 by omega, Nat.choose_succ_succ,
        add_comm]
    · have hi1 : 1 ≤ i := by
        by_contra hi0; have hi0' : i = 0 := by omega
        subst hi0'; omega
      rw [show n + 1 - m * (i + 1) = 0 by omega, show n - m * (i + 1) = 0 by omega]
      simp [Nat.choose_eq_zero_of_lt (by omega : 0 < i)]
  rw [hsub, hch, Nat.cast_add, map_add, mul_add]
  have hterm : -(Polynomial.X * ((-Polynomial.X) ^ i *
        Polynomial.C (((n - m * (i + 1)).choose i : ℕ) : ℝ))) =
      (-Polynomial.X) ^ (i + 1) * Polynomial.C (((n - m * (i + 1)).choose i : ℕ) : ℝ) := by
    rw [pow_succ']; ring
  rw [hterm]

/-! ### First-return generating series -/

/-- Formal generating series of closed `h`-height-bounded generalized `m`-Dyck paths indexed by
fall count `t`. -/
noncomputable def genDyckHeightSeries (m h : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun t ↦ ((genDyckFinset m (t * (m + 1)) 0 0 (some h) none).card : ℝ)

/-- Definitional unfolding lemma for `genDyckHeightSeries`. -/
theorem genDyckHeightSeries_def (m h : ℕ) :
    genDyckHeightSeries m h =
      PowerSeries.mk fun t ↦ ((genDyckFinset m (t * (m + 1)) 0 0 (some h) none).card : ℝ) := by
  unfold genDyckHeightSeries; rfl

/-- Every coefficient of `genDyckHeightSeries m h` is non-negative. -/
instance instHasNonnegCoeffsGenDyckHeightSeries (m h : ℕ) :
    PowerSeries.HasNonnegCoeffs (genDyckHeightSeries m h) :=
  PowerSeries.hasNonnegCoeffs_mk_iff.mpr fun _ ↦ Nat.cast_nonneg _

/-- The constant coefficient of `genDyckHeightSeries m h` is `1`. -/
@[simp, grind =]
theorem constantCoeff_genDyckHeightSeries (m h : ℕ) :
    PowerSeries.constantCoeff (genDyckHeightSeries m h) = 1 := by
  rw [genDyckHeightSeries_def, PowerSeries.constantCoeff_mk, zero_mul]
  have hset : genDyckFinset m 0 0 0 (some h) none = {GenDyckPath.empty m 0} := by
    ext p; simp only [mem_genDyckFinset_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ by ext i; exact i.elim0, ?_⟩
    rintro rfl; refine ⟨fun h' hh' k _ ↦ ?_, fun d hd ↦ by simp at hd⟩
    obtain rfl := Option.some.inj hh'; simp
  rw [hset, Finset.card_singleton, Nat.cast_one]

/-- When `1 ≤ m` and `h < m`, no non-empty closed path stays at height at most `h`, so
`genDyckHeightSeries m h = 1`. -/
@[simp, grind =]
theorem genDyckHeightSeries_eq_one_of_lt {m h : ℕ} (hm : 1 ≤ m) (hh : h < m) :
    genDyckHeightSeries m h = 1 := by
  ext t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_genDyckHeightSeries,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_one]
  · rw [genDyckHeightSeries_def, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht.ne', Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro p hp; rw [mem_genDyckFinset_iff] at hp
    have hbd := hp.1 h rfl; have hf := p.mul_add_one_fallCount_eq
    have hfpos : 0 < p.fallCount := by nlinarith
    rw [GenDyckPath.fallCount_def, Finset.card_pos] at hfpos
    obtain ⟨i, hi⟩ := hfpos; rw [Finset.mem_filter] at hi
    have hmi := p.le_height_of_step_fall i.isLt hi.2
    have hih := hbd i.val i.isLt.le; omega

/-! ### First-return and last-visit decomposition -/

private noncomputable def firstReturn {m s : ℕ} (p : GenDyckPath m s 0 0) (hs : 0 < s) : ℕ :=
  ((Finset.Icc 1 s).filter fun k ↦ p.height k = 0).min'
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs, le_rfl⟩, p.height_self⟩⟩

private theorem firstReturn_mem {m s : ℕ} (p : GenDyckPath m s 0 0) (hs : 0 < s) :
    firstReturn p hs ∈ (Finset.Icc 1 s).filter fun k ↦ p.height k = 0 :=
  Finset.min'_mem ((Finset.Icc 1 s).filter fun k ↦ p.height k = 0) _

private theorem one_le_firstReturn {m s : ℕ} (p : GenDyckPath m s 0 0) (hs : 0 < s) :
    1 ≤ firstReturn p hs := (Finset.mem_Icc.mp (Finset.mem_filter.mp (firstReturn_mem p hs)).1).1

private theorem firstReturn_le {m s : ℕ} (p : GenDyckPath m s 0 0) (hs : 0 < s) :
    firstReturn p hs ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp (firstReturn_mem p hs)).1).2

private theorem height_firstReturn {m s : ℕ} (p : GenDyckPath m s 0 0) (hs : 0 < s) :
    p.height (firstReturn p hs) = 0 := (Finset.mem_filter.mp (firstReturn_mem p hs)).2

private theorem pos_height_of_lt_firstReturn {m s k : ℕ} (p : GenDyckPath m s 0 0) (hs : 0 < s)
    (hk1 : 1 ≤ k) (hkT : k < firstReturn p hs) : 0 < p.height k := by
  by_contra h0
  exact hkT.not_ge (Finset.min'_le _ k (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hk1, hkT.le.trans (firstReturn_le p hs)⟩, by omega⟩))

private theorem m_add_one_le_firstReturn {m s : ℕ} (p : GenDyckPath m s 0 0) (hs : 0 < s) :
    m + 1 ≤ firstReturn p hs := by
  let a : GenDyckPath m (firstReturn p hs) 0 0 :=
    (p.take (firstReturn p hs) (firstReturn_le p hs)).cast rfl rfl (height_firstReturn p hs)
  have hmul := a.mul_add_one_fallCount_eq; have h1 := one_le_firstReturn p hs
  have hf : 1 ≤ a.fallCount := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  calc m + 1 = (m + 1) * 1 := (mul_one _).symm
    _ ≤ (m + 1) * a.fallCount := Nat.mul_le_mul_left (m + 1) hf
    _ = firstReturn p hs := hmul

private theorem height_one_of_pos_length {m T : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (a : GenDyckPath m T 0 0) : a.height 1 = 1 := by
  cases hstep : a.steps ⟨0, hT⟩ with
  | rise => simpa using a.height_succ_rise hT hstep
  | fall => have := a.le_height_of_step_fall hT hstep; simp at this; omega

private theorem height_pred_of_closed {m T : ℕ} (hT : 2 ≤ T) (a : GenDyckPath m T 0 0) :
    a.height (T - 1) = m := by
  cases hstep : a.steps ⟨T - 1, by omega⟩ with
  | rise =>
    have h := a.height_succ_rise (by omega) hstep
    rw [show T - 1 + 1 = T by omega, a.height_self] at h; omega
  | fall =>
    have := a.le_height_of_step_fall (by omega) hstep
    have h := a.height_succ_fall (by omega) hstep
    rw [show T - 1 + 1 = T by omega, a.height_self] at h; omega

private theorem steps_pred_of_closed {m T : ℕ} (hT : 2 ≤ T) (a : GenDyckPath m T 0 0) :
    a.steps ⟨T - 1, by omega⟩ = .fall := by
  cases hstep : a.steps ⟨T - 1, by omega⟩ with
  | fall => rfl
  | rise =>
    have h := a.height_succ_rise (by omega) hstep
    rw [show T - 1 + 1 = T by omega, a.height_self] at h; omega

private noncomputable def lastVisit {m T : ℕ} (a : GenDyckPath m T 0 0) (hm : 1 ≤ m)
    (hT : m + 1 ≤ T) (c : ℕ) : ℕ :=
  if hc : 1 ≤ c ∧ c ≤ m then
    ((Finset.Icc 1 (T - 1)).filter fun k ↦ a.height k ≤ c).max' ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by
        rw [height_one_of_pos_length hm (by omega) a]; exact hc.1⟩⟩
  else 0

private theorem lastVisit_zero {m T : ℕ} (a : GenDyckPath m T 0 0) (hm : 1 ≤ m)
    (hT : m + 1 ≤ T) : lastVisit a hm hT 0 = 0 := by simp [lastVisit]

private theorem lastVisit_mem {m T c : ℕ} (a : GenDyckPath m T 0 0) (hm : 1 ≤ m)
    (hT : m + 1 ≤ T) (hc1 : 1 ≤ c) (hcm : c ≤ m) :
    lastVisit a hm hT c ∈ (Finset.Icc 1 (T - 1)).filter fun k ↦ a.height k ≤ c := by
  rw [lastVisit]; split_ifs with h
  · exact Finset.max'_mem ((Finset.Icc 1 (T - 1)).filter fun k ↦ a.height k ≤ c) _
  · exact absurd ⟨hc1, hcm⟩ h

private theorem lastVisit_bounds {m T c : ℕ} (a : GenDyckPath m T 0 0) (hm : 1 ≤ m)
    (hT : m + 1 ≤ T) (hc1 : 1 ≤ c) (hcm : c ≤ m) :
    1 ≤ lastVisit a hm hT c ∧ lastVisit a hm hT c ≤ T - 1 :=
  Finset.mem_Icc.mp (Finset.mem_filter.mp (lastVisit_mem a hm hT hc1 hcm)).1

private theorem le_lastVisit_of_mem {m T c k : ℕ} (a : GenDyckPath m T 0 0) (hm : 1 ≤ m)
    (hT : m + 1 ≤ T) (hc1 : 1 ≤ c) (hcm : c ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ T - 1)
    (hka : a.height k ≤ c) : k ≤ lastVisit a hm hT c := by
  rw [lastVisit]; split_ifs with h
  · exact Finset.le_max' ((Finset.Icc 1 (T - 1)).filter fun k ↦ a.height k ≤ c) k
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hka⟩)
  · exact absurd ⟨hc1, hcm⟩ h

private theorem lastVisit_self {m T : ℕ} (a : GenDyckPath m T 0 0) (hm : 1 ≤ m)
    (hT : m + 1 ≤ T) : lastVisit a hm hT m = T - 1 :=
  le_antisymm (lastVisit_bounds a hm hT hm le_rfl).2
    (le_lastVisit_of_mem a hm hT hm le_rfl (by omega) le_rfl
      (by rw [height_pred_of_closed (by omega) a]))

private theorem height_gt_of_lastVisit_lt {m T c k : ℕ} (a : GenDyckPath m T 0 0) (hm : 1 ≤ m)
    (hT : m + 1 ≤ T) (hc1 : 1 ≤ c) (hcm : c ≤ m)
    (huk : lastVisit a hm hT c < k) (hkT : k ≤ T - 1) : c + 1 ≤ a.height k := by
  by_contra hlt
  have h1 := (lastVisit_bounds a hm hT hc1 hcm).1
  have := le_lastVisit_of_mem a hm hT hc1 hcm (by omega) hkT (by omega); omega

private theorem lastVisit_lt_pred_of_lt {m T c : ℕ} (a : GenDyckPath m T 0 0) (hm : 1 ≤ m)
    (hT : m + 1 ≤ T) (hc1 : 1 ≤ c) (hcm : c < m) : lastVisit a hm hT c < T - 1 := by
  have hmem := Finset.mem_filter.mp (lastVisit_mem a hm hT hc1 hcm.le)
  refine lt_of_le_of_ne (Finset.mem_Icc.mp hmem.1).2 fun heq ↦ ?_
  have h2 := hmem.2; rw [heq, height_pred_of_closed (by omega) a] at h2; omega

private theorem height_lastVisit_eq {m T c : ℕ} (a : GenDyckPath m T 0 0) (hm : 1 ≤ m)
    (hT : m + 1 ≤ T) (hc1 : 1 ≤ c) (hcm : c ≤ m) : a.height (lastVisit a hm hT c) = c := by
  rcases eq_or_lt_of_le hcm with rfl | hlt
  · rw [lastVisit_self a hm hT, height_pred_of_closed (by omega) a]
  · have hltp := lastVisit_lt_pred_of_lt a hm hT hc1 hlt
    have hge := height_gt_of_lastVisit_lt a hm hT hc1 hlt.le
      (lt_add_one (lastVisit a hm hT c)) hltp
    have hle := (Finset.mem_filter.mp (lastVisit_mem a hm hT hc1 hlt.le)).2
    have hstep : a.height (lastVisit a hm hT c + 1) ≤ a.height (lastVisit a hm hT c) + 1 := by
      cases h : a.steps ⟨lastVisit a hm hT c, by omega⟩ with
      | rise => rw [a.height_succ_rise (by omega) h]
      | fall => rw [a.height_succ_fall (by omega) h]; omega
    omega

private theorem step_lastVisit_eq_rise {m T c : ℕ} (a : GenDyckPath m T 0 0) (hm : 1 ≤ m)
    (hT : m + 1 ≤ T) (hcm : c < m) :
    a.steps ⟨lastVisit a hm hT c, by
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · rw [lastVisit_zero]; omega
      · have := lastVisit_lt_pred_of_lt a hm hT hcpos hcm; omega⟩ = .rise := by
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · cases hstep : a.steps ⟨lastVisit a hm hT 0, by rw [lastVisit_zero]; omega⟩ with
    | rise => rfl
    | fall =>
      have hmle := a.le_height_of_step_fall _ hstep
      simp only [lastVisit_zero, GenDyckPath.height_zero] at hmle; omega
  · have hltp := lastVisit_lt_pred_of_lt a hm hT hcpos hcm
    cases hstep : a.steps ⟨lastVisit a hm hT c, by omega⟩ with
    | rise => rfl
    | fall =>
      have hsucc := a.height_succ_fall _ hstep
      have hge := height_gt_of_lastVisit_lt a hm hT hcpos hcm.le
        (lt_add_one (lastVisit a hm hT c)) hltp
      have hle := (Finset.mem_filter.mp (lastVisit_mem a hm hT hcpos hcm.le)).2
      omega

private theorem lastVisit_add_one_le_succ {m T c : ℕ} (a : GenDyckPath m T 0 0) (hm : 1 ≤ m)
    (hT : m + 1 ≤ T) (hcm : c < m) :
    lastVisit a hm hT c + 1 ≤ lastVisit a hm hT (c + 1) := by
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · rw [lastVisit_zero, zero_add]; exact (lastVisit_bounds a hm hT le_rfl hm).1
  · have hltp := lastVisit_lt_pred_of_lt a hm hT hcpos hcm
    have hsucc := a.height_succ_rise (by omega) (step_lastVisit_eq_rise a hm hT hcm)
    rw [height_lastVisit_eq a hm hT hcpos hcm.le] at hsucc
    exact le_lastVisit_of_mem a hm hT (by omega) hcm (by omega) hltp hsucc.le

private noncomputable def lastVisitSeg {m T : ℕ} (a : GenDyckPath m T 0 0) (hm : 1 ≤ m)
    (hT : m + 1 ≤ T) (hprim : ∀ k, 1 ≤ k → k < T → 0 < a.height k) (j : ℕ) (hj : j < m) :
    GenDyckPath m (lastVisit a hm hT (j + 1) - (lastVisit a hm hT j + 1)) 0 0 :=
  have hjm : j + 1 ≤ m := by omega
  have hu1 := lastVisit_add_one_le_succ a hm hT hj
  have hbd2 := (lastVisit_bounds a hm hT (by omega) hjm).2
  have hu2 : lastVisit a hm hT (j + 1) ≤ T := hbd2.trans (Nat.sub_le T 1)
  have hlo : a.height (lastVisit a hm hT j + 1) = j + 1 := by
    have hsucc := a.height_succ_rise (by omega) (step_lastVisit_eq_rise a hm hT hj)
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [lastVisit_zero] at hsucc ⊢; simpa using hsucc
    · rwa [height_lastVisit_eq a hm hT hjpos hj.le] at hsucc
  have hhi : a.height (lastVisit a hm hT (j + 1)) = j + 1 :=
    height_lastVisit_eq a hm hT (by omega) hjm
  ((a.take (lastVisit a hm hT (j + 1)) hu2).drop (lastVisit a hm hT j + 1) hu1).cast rfl
    (by rw [GenDyckPath.height_take _ _ _ hu1, hlo, zero_add])
    (by rw [hhi, zero_add])
    |>.shiftDown fun r hr ↦ by
      have hlt2 : lastVisit a hm hT j + 1 + r ≤ lastVisit a hm hT (j + 1) := by omega
      rw [GenDyckPath.height_cast, GenDyckPath.height_drop, GenDyckPath.height_take _ _ _ hlt2]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [lastVisit_zero] at hr hlt2 ⊢
        have h1m : 1 ≤ m := by omega
        have := (lastVisit_bounds a hm hT le_rfl h1m).2
        exact hprim (1 + r) (by omega) (by omega)
      · exact height_gt_of_lastVisit_lt a hm hT hjpos hj.le (by omega) (by omega)

private def archLen (s : ℕ → ℕ) (c : ℕ) : ℕ := ∑ j ∈ Finset.range c, (1 + s j)

private theorem archLen_succ (s : ℕ → ℕ) (c : ℕ) : archLen s (c + 1) = archLen s c + (1 + s c) :=
  Finset.sum_range_succ _ c

private theorem archLen_mono (s : ℕ → ℕ) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    archLen s c₁ ≤ archLen s c₂ := Finset.sum_le_sum_of_subset (Finset.range_mono hc)

private theorem archLen_sum_eq (m : ℕ) (k : Fin (m + 1) → ℕ) :
    archLen (fun j ↦ if hj : j < m then k ⟨j, by omega⟩ * (m + 1) else 0) m + 1 =
      (∑ j : Fin m, k j.castSucc) * (m + 1) + (m + 1) := by
  let sFun : ℕ → ℕ := fun j ↦ if hj : j < m then k ⟨j, by omega⟩ * (m + 1) else 0
  rw [archLen, ← Fin.sum_univ_eq_sum_range (fun j ↦ 1 + sFun j), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_mul]
  have hcongr : ∑ x : Fin m, sFun x.val = ∑ x : Fin m, k x.castSucc * (m + 1) :=
    Finset.sum_congr rfl fun x _ ↦ by simp only [sFun, x.isLt, ↓reduceDIte]; rfl
  rw [hcongr]; omega

private def buildArch (m : ℕ) (s : ℕ → ℕ) (f : ∀ j : ℕ, GenDyckPath m (s j) 0 0) :
    ∀ c : ℕ, GenDyckPath m (archLen s c) 0 c
  | 0 => (GenDyckPath.empty m 0).cast (by simp [archLen]) rfl rfl
  | c + 1 =>
    ((buildArch m s f c).append
      ((GenDyckPath.singleRise m c).append
        (((f c).shiftUp (c + 1)).cast rfl (zero_add (c + 1)) (zero_add (c + 1))))).cast
      (archLen_succ s c).symm rfl rfl

private theorem height_buildArch_archLen (m : ℕ) (s : ℕ → ℕ)
    (f : ∀ j : ℕ, GenDyckPath m (s j) 0 0) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    (buildArch m s f c₂).height (archLen s c₁) = c₁ := by
  induction c₂ with
  | zero => obtain rfl : c₁ = 0 := Nat.le_zero.mp hc; simp [archLen, buildArch]
  | succ c₂ ih =>
    rcases eq_or_lt_of_le hc with rfl | hlt
    · exact GenDyckPath.height_self _
    · rw [buildArch, GenDyckPath.height_cast,
        GenDyckPath.height_append_of_le _ _ (archLen_mono s (Nat.lt_succ_iff.mp hlt)),
        ih (Nat.lt_succ_iff.mp hlt)]

private theorem le_height_buildArch_of_archLen_lt (m : ℕ) (s : ℕ → ℕ)
    (f : ∀ j : ℕ, GenDyckPath m (s j) 0 0) {c₁ c₂ r : ℕ} (hc : c₁ ≤ c₂)
    (h1 : archLen s c₁ < r) (h2 : r ≤ archLen s c₂) :
    c₁ + 1 ≤ (buildArch m s f c₂).height r := by
  induction c₂ with
  | zero => simp [archLen] at h2; omega
  | succ c₂ ih =>
    rw [buildArch, GenDyckPath.height_cast]
    by_cases hr : r ≤ archLen s c₂
    · have : c₁ < c₂ := by by_contra hge; have := archLen_mono s (by omega : c₂ ≤ c₁); omega
      rw [GenDyckPath.height_append_of_le _ _ hr]; exact ih this.le hr
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : archLen s c₂ + 1 ≤ r)
      have hcc : c₁ ≤ c₂ := by
        by_contra hgt; obtain rfl : c₁ = c₂ + 1 := by omega
        rw [archLen_succ] at h1 h2; omega
      rw [show archLen s c₂ + 1 + d = archLen s c₂ + (1 + d) by omega,
        GenDyckPath.height_append_add]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [GenDyckPath.height_append_of_le _ _ le_rfl]; simp; omega
      · rw [GenDyckPath.height_append_add, GenDyckPath.height_cast, GenDyckPath.height_shiftUp]
        omega

private theorem isHeightBounded_buildArch (m h : ℕ) (s : ℕ → ℕ)
    (f : ∀ j : ℕ, GenDyckPath m (s j) 0 0) (hmh : m ≤ h)
    (hf : ∀ j < m, (f j).IsHeightBounded (h - (j + 1))) :
    ∀ c ≤ m, (buildArch m s f c).IsHeightBounded h
  | 0, _ => fun k hk ↦ by
    have hk0 : k = 0 := by simp [archLen] at hk; omega
    subst hk0; simp [buildArch]
  | c + 1, hc => fun k hk ↦ by
    rw [buildArch, GenDyckPath.height_cast]
    by_cases hk1 : k ≤ archLen s c
    · rw [GenDyckPath.height_append_of_le _ _ hk1]
      exact isHeightBounded_buildArch m h s f hmh hf c (by omega) k hk1
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : archLen s c + 1 ≤ k)
      rw [show archLen s c + 1 + d = archLen s c + (1 + d) by omega,
        GenDyckPath.height_append_add]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [GenDyckPath.height_append_of_le _ _ le_rfl]; simp; omega
      · rw [GenDyckPath.height_append_add, GenDyckPath.height_cast, GenDyckPath.height_shiftUp]
        have hfc := hf c (by omega) d (by rw [archLen_succ] at hk; omega); omega

private theorem steps_buildArch_eq_of_lt (m : ℕ) (s : ℕ → ℕ)
    (f : ∀ j : ℕ, GenDyckPath m (s j) 0 0) {c₁ c₂ r : ℕ} (hc : c₁ ≤ c₂)
    (hr : r < archLen s c₁) :
    (buildArch m s f c₂).steps ⟨r, hr.trans_le (archLen_mono s hc)⟩ =
      (buildArch m s f c₁).steps ⟨r, hr⟩ := by
  induction c₂ with
  | zero => obtain rfl : c₁ = 0 := Nat.le_zero.mp hc; rfl
  | succ c₂ ih =>
    rcases eq_or_lt_of_le hc with rfl | hlt
    · rfl
    · have hc' := Nat.lt_succ_iff.mp hlt
      rw [buildArch, GenDyckPath.steps_cast]
      have hcast : (⟨r, hr.trans_le (archLen_mono s hc)⟩ : Fin (archLen s (c₂ + 1))).cast
            (archLen_succ s c₂) = Fin.castAdd (1 + s c₂) ⟨r, hr.trans_le (archLen_mono s hc')⟩ :=
        Fin.ext rfl
      rw [hcast, GenDyckPath.steps_append_castAdd, ih hc']

private theorem steps_buildArch_at_archLen (m : ℕ) (s : ℕ → ℕ)
    (f : ∀ j : ℕ, GenDyckPath m (s j) 0 0) (c : ℕ) :
    (buildArch m s f (c + 1)).steps ⟨archLen s c, by rw [archLen_succ]; omega⟩ = .rise := by
  rw [buildArch, GenDyckPath.steps_cast]
  have hcast : (⟨archLen s c, by rw [archLen_succ]; omega⟩ : Fin (archLen s (c + 1))).cast
        (archLen_succ s c) = Fin.natAdd (archLen s c) (Fin.castAdd (s c) 0) := Fin.ext (by simp)
  rw [hcast, GenDyckPath.steps_append_natAdd, GenDyckPath.steps_append_castAdd,
    GenDyckPath.steps_singleRise]

private theorem steps_buildArch_segment (m : ℕ) (s : ℕ → ℕ)
    (f : ∀ j : ℕ, GenDyckPath m (s j) 0 0) (c : ℕ) (i : Fin (s c)) :
    (buildArch m s f (c + 1)).steps
        ⟨archLen s c + 1 + i.val, by rw [archLen_succ]; omega⟩ = (f c).steps i := by
  rw [buildArch, GenDyckPath.steps_cast]
  have hcast : (⟨archLen s c + 1 + i.val, by rw [archLen_succ]; omega⟩ :
        Fin (archLen s (c + 1))).cast (archLen_succ s c) =
      Fin.natAdd (archLen s c) (Fin.natAdd 1 i) := Fin.ext (by simp; omega)
  rw [hcast, GenDyckPath.steps_append_natAdd, GenDyckPath.steps_append_natAdd,
    GenDyckPath.steps_cast, GenDyckPath.steps_shiftUp]
  exact congrArg (f c).steps (Fin.ext rfl)

private theorem coeff_prod_fin_succ (m t : ℕ) (F : Fin (m + 1) → ℝ⟦X⟧) :
    PowerSeries.coeff t (∏ i : Fin (m + 1), F i) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) t,
        ∏ i : Fin (m + 1), PowerSeries.coeff (k i) (F i) := by
  rw [PowerSeries.coeff_prod]
  refine Finset.sum_bij (fun l _ ↦ (l : Fin (m + 1) → ℕ))
    (fun l hl ↦ Finset.mem_piAntidiag.mpr ⟨(Finset.mem_finsuppAntidiag.mp hl).1,
      fun i _ ↦ Finset.mem_univ i⟩)
    (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
    (fun k hk ↦ ⟨Finsupp.onFinset Finset.univ k fun _ _ ↦ Finset.mem_univ _,
      Finset.mem_finsuppAntidiag.mpr ⟨(Finset.mem_piAntidiag.mp hk).1,
        fun _ _ ↦ Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private def heightCap (m h : ℕ) (i : Fin (m + 1)) : ℕ := if i.val < m then h - (i.val + 1) else h

private theorem prod_heightSeries_eq (m h : ℕ) :
    (∏ j ∈ Finset.Icc 1 m, genDyckHeightSeries m (h - j)) * genDyckHeightSeries m h =
      ∏ i : Fin (m + 1), genDyckHeightSeries m (heightCap m h i) := by
  have hprod : (∏ j ∈ Finset.Icc 1 m, genDyckHeightSeries m (h - j)) =
      ∏ j : Fin m, genDyckHeightSeries m (heightCap m h j.castSucc) := by
    refine (Finset.prod_bij (fun (j : Fin m) _ ↦ j.val + 1)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j.val, j.isLt⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨j - 1, by
        have h1 := (Finset.mem_Icc.mp hj).1; have h2 := (Finset.mem_Icc.mp hj).2; omega⟩,
        Finset.mem_univ _, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
      (fun j _ ↦ by simp [heightCap, j.isLt])).symm
  rw [hprod, Fin.prod_univ_castSucc]; congr 1; simp [heightCap]

private noncomputable def decomposeCore (m t : ℕ) (hm : 1 ≤ m)
    (p : GenDyckPath m ((t + 1) * (m + 1)) 0 0) :
    Σ k : { k : Fin (m + 1) → ℕ //
        k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) t },
      Π i : Fin (m + 1), GenDyckPath m (k.val i * (m + 1)) 0 0 := by
  let s := (t + 1) * (m + 1)
  have hs : 0 < s := Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos m)
  let T := firstReturn p hs
  have hTs : T ≤ s := firstReturn_le p hs
  have hTm : m + 1 ≤ T := m_add_one_le_firstReturn p hs
  have hT0 : p.height T = 0 := height_firstReturn p hs
  let a : GenDyckPath m T 0 0 := (p.take T hTs).cast rfl rfl hT0
  let q : GenDyckPath m (s - T) 0 0 := (p.drop T hTs).cast rfl hT0 rfl
  have ha_prim : ∀ k, 1 ≤ k → k < T → 0 < a.height k := fun k hk1 hkT ↦ by
    rw [GenDyckPath.height_cast, GenDyckPath.height_take _ _ _ hkT.le]
    exact pos_height_of_lt_firstReturn p hs hk1 hkT
  let seg : ∀ j : Fin m, GenDyckPath m (lastVisit a hm hTm (j.val + 1) -
      (lastVisit a hm hTm j.val + 1)) 0 0 := fun j ↦ lastVisitSeg a hm hTm ha_prim j.val j.isLt
  let kFun : Fin (m + 1) → ℕ := Fin.lastCases q.fallCount (fun j : Fin m ↦ (seg j).fallCount)
  have hk_sum : ∑ i : Fin (m + 1), kFun i = t := by
    have hmul_sum : (∑ i : Fin (m + 1), kFun i) * (m + 1) =
        (∑ j : Fin m, (lastVisit a hm hTm (j.val + 1) - (lastVisit a hm hTm j.val + 1))) +
            (s - T) := by
      rw [Finset.sum_mul, Fin.sum_univ_castSucc]
      simp only [kFun, Fin.lastCases_castSucc, Fin.lastCases_last]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, (seg j).mul_add_one_fallCount_eq]
      · rw [mul_comm, q.mul_add_one_fallCount_eq]
    have htele : ∀ c ≤ m, (∑ j ∈ Finset.range c,
        (lastVisit a hm hTm (j + 1) - (lastVisit a hm hTm j + 1))) + c =
        lastVisit a hm hTm c := fun c hc ↦ by
      induction c with
      | zero => simp [lastVisit_zero]
      | succ c ih =>
        have := lastVisit_add_one_le_succ a hm hTm hc
        rw [Finset.sum_range_succ]; have := ih (by omega); omega
    have hseg_sum : (∑ j : Fin m, (lastVisit a hm hTm (j.val + 1) -
          (lastVisit a hm hTm j.val + 1))) + m = T - 1 := by
      have hm' := htele m le_rfl
      rw [← Fin.sum_univ_eq_sum_range
        (fun j ↦ lastVisit a hm hTm (j + 1) - (lastVisit a hm hTm j + 1))] at hm'
      rwa [lastVisit_self a hm hTm] at hm'
    have hT1 : 1 ≤ T := one_le_firstReturn p hs
    have hs_eq : s = t * (m + 1) + (m + 1) := Nat.add_one_mul t (m + 1)
    have hsum2 : (∑ i : Fin (m + 1), kFun i) * (m + 1) = t * (m + 1) := by
      rw [hmul_sum]; omega
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) hsum2
  refine ⟨⟨kFun, Finset.mem_piAntidiag.mpr ⟨hk_sum, fun i _ ↦ Finset.mem_univ i⟩⟩, fun i ↦ ?_⟩
  by_cases hi : i.val < m
  · let j : Fin m := ⟨i.val, hi⟩
    have hkj : kFun i = (seg j).fallCount := by
      rw [show i = j.castSucc from Fin.ext rfl]; simp [kFun]
    exact (seg j).cast (by
      change lastVisit a hm hTm (j.val + 1) - (lastVisit a hm hTm j.val + 1) = kFun i * (m + 1)
      rw [hkj, mul_comm, (seg j).mul_add_one_fallCount_eq]) rfl rfl
  · have him : i = Fin.last m := Fin.ext (by simp; have := i.isLt; omega)
    have hki : kFun i = q.fallCount := by rw [him]; simp [kFun]
    exact q.cast (by
      change s - T = kFun i * (m + 1); rw [hki, mul_comm, q.mul_add_one_fallCount_eq]) rfl rfl

private theorem isHeightBounded_decomposeCore {m h t : ℕ} (hm : 1 ≤ m)
    {p : GenDyckPath m ((t + 1) * (m + 1)) 0 0} (hp : p.IsHeightBounded h)
    (i : Fin (m + 1)) :
    ((decomposeCore m t hm p).2 i).IsHeightBounded (heightCap m h i) := by
  let s := (t + 1) * (m + 1)
  have hs : 0 < s := Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos m)
  let T := firstReturn p hs
  have hTs : T ≤ s := firstReturn_le p hs
  have hTm : m + 1 ≤ T := m_add_one_le_firstReturn p hs
  let a : GenDyckPath m T 0 0 := (p.take T hTs).cast rfl rfl (height_firstReturn p hs)
  intro r hr
  dsimp only [decomposeCore]; split_ifs with hi
  · let j : Fin m := ⟨i.val, hi⟩
    have hjm : j.val + 1 ≤ m := by omega
    have hu1 := lastVisit_add_one_le_succ a hm hTm j.isLt
    have hbd2 := (lastVisit_bounds a hm hTm (by omega) hjm).2
    have hlen : lastVisit a hm hTm (j.val + 1) - (lastVisit a hm hTm j.val + 1) =
        (decomposeCore m t hm p).1.val i * (m + 1) := by
      dsimp only [decomposeCore]
      rw [show i = j.castSucc from Fin.ext rfl, Fin.lastCases_castSucc, mul_comm,
        GenDyckPath.mul_add_one_fallCount_eq]
    have hlen' : r ≤ (decomposeCore m t hm p).1.val i * (m + 1) := hr
    have hlt2 : lastVisit a hm hTm j.val + 1 + r ≤ lastVisit a hm hTm (j.val + 1) := by omega
    rw [GenDyckPath.height_cast]; dsimp only [lastVisitSeg]
    rw [GenDyckPath.height_shiftDown, GenDyckPath.height_cast, GenDyckPath.height_drop,
      GenDyckPath.height_take _ _ _ hlt2, GenDyckPath.height_cast,
      GenDyckPath.height_take _ _ _ (by omega)]
    have hbp := hp (lastVisit a hm hTm j.val + 1 + r) (by omega)
    simp only [heightCap, hi, ↓reduceIte]; omega
  · have him : i = Fin.last m := Fin.ext (by simp; have := i.isLt; omega)
    have hlen : s - T = (decomposeCore m t hm p).1.val i * (m + 1) := by
      dsimp only [decomposeCore]; rw [him, Fin.lastCases_last, mul_comm,
        GenDyckPath.mul_add_one_fallCount_eq]
    have hlen' : r ≤ (decomposeCore m t hm p).1.val i * (m + 1) := hr
    have hr' : r ≤ s - T := hlen'.trans_eq hlen.symm
    rw [GenDyckPath.height_cast, GenDyckPath.height_cast, GenDyckPath.height_drop]
    dsimp only [s] at hr'
    simpa [heightCap, hi] using hp (T + r) (by omega)

private def recomposeCore (m t : ℕ) (k : Fin (m + 1) → ℕ)
    (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) t)
    (f : Π i : Fin (m + 1), GenDyckPath m (k i * (m + 1)) 0 0) :
    GenDyckPath m ((t + 1) * (m + 1)) 0 0 :=
  let sFun : ℕ → ℕ := fun j ↦ if hj : j < m then k ⟨j, by omega⟩ * (m + 1) else 0
  let fFun : ∀ j : ℕ, GenDyckPath m (sFun j) 0 0 := fun j ↦
    if hj : j < m then (f ⟨j, by omega⟩).cast (by simp [sFun, hj]) rfl rfl
    else (GenDyckPath.empty m 0).cast (by simp [sFun, hj]) rfl rfl
  let arch : GenDyckPath m (archLen sFun m + 1) 0 0 :=
    (buildArch m sFun fFun m).append
      ((GenDyckPath.singleFall m m le_rfl).cast rfl rfl (Nat.sub_self m))
  have htot : archLen sFun m + 1 + k (Fin.last m) * (m + 1) = (t + 1) * (m + 1) := by
    rw [archLen_sum_eq m k, ← (Finset.mem_piAntidiag.mp hk).1, Fin.sum_univ_castSucc k]; ring
  (arch.append (f (Fin.last m))).cast htot rfl rfl

private theorem isHeightBounded_recomposeCore {m h t : ℕ} (hh : m ≤ h)
    {k : Fin (m + 1) → ℕ} (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) t)
    {f : Π i : Fin (m + 1), GenDyckPath m (k i * (m + 1)) 0 0}
    (hf : ∀ i : Fin (m + 1), (f i).IsHeightBounded (heightCap m h i)) :
    (recomposeCore m t k hk f).IsHeightBounded h := by
  intro r hr
  dsimp only [recomposeCore]; rw [GenDyckPath.height_cast]
  have hsum : ∑ i : Fin (m + 1), k i = t := (Finset.mem_piAntidiag.mp hk).1
  have hlen_eq : archLen (fun j ↦ if hj : j < m then k ⟨j, by omega⟩ * (m + 1) else 0) m + 1 +
      k (Fin.last m) * (m + 1) = (t + 1) * (m + 1) := by
    rw [archLen_sum_eq m k, ← hsum, Fin.sum_univ_castSucc k]; ring
  refine (GenDyckPath.IsHeightBounded.append (GenDyckPath.IsHeightBounded.append ?_ ?_) ?_) r
    (hr.trans_eq hlen_eq.symm)
  · refine isHeightBounded_buildArch m h _ _ hh (fun j hj u hu ↦ ?_) m le_rfl
    split_ifs; rw [GenDyckPath.height_cast]
    simpa [heightCap, hj] using hf ⟨j, by omega⟩ u (by simpa [hj] using hu)
  · intro u _; rw [GenDyckPath.height_cast]
    exact ((GenDyckPath.isHeightBounded_repeatFall (m := m) (j := m) (r := 1) (h' := h)
      (by omega)).mpr hh) u (by omega)
  · intro u hu; simpa [heightCap] using hf (Fin.last m) u hu

private theorem heq_path {m s₁ s₂ : ℕ} (hs : s₁ = s₂)
    {p₁ : GenDyckPath m s₁ 0 0} {p₂ : GenDyckPath m s₂ 0 0}
    (hp : ∀ r (hr₁ : r < s₁), p₁.steps ⟨r, hr₁⟩ = p₂.steps ⟨r, hs ▸ hr₁⟩) :
    HEq p₁ p₂ := by
  subst hs; exact heq_of_eq (GenDyckPath.ext (funext fun r ↦ hp r.val r.isLt))

private theorem recomposeCore_decomposeCore (m t : ℕ) (hm : 1 ≤ m)
    (p : GenDyckPath m ((t + 1) * (m + 1)) 0 0) :
    recomposeCore m t (decomposeCore m t hm p).1.val (decomposeCore m t hm p).1.property
      (decomposeCore m t hm p).2 = p := by
  ext r
  let dec := decomposeCore m t hm p
  let s := (t + 1) * (m + 1)
  have hs : 0 < s := Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos m)
  let T := firstReturn p hs
  have hTs : T ≤ s := firstReturn_le p hs
  have hTm : m + 1 ≤ T := m_add_one_le_firstReturn p hs
  let a : GenDyckPath m T 0 0 := (p.take T hTs).cast rfl rfl (height_firstReturn p hs)
  let sFun : ℕ → ℕ := fun j ↦ if hj : j < m then dec.1.val ⟨j, by omega⟩ * (m + 1) else 0
  have hdec_sFun : ∀ j (hj : j < m),
      sFun j = lastVisit a hm hTm (j + 1) - (lastVisit a hm hTm j + 1) := fun j hj ↦ by
    dsimp only [sFun, dec, decomposeCore]; simp only [hj, ↓reduceDIte]
    rw [show (⟨j, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨j, hj⟩ from Fin.ext rfl,
      Fin.lastCases_castSucc, mul_comm, GenDyckPath.mul_add_one_fallCount_eq]
  have harchLen : ∀ c ≤ m, archLen sFun c = lastVisit a hm hTm c := fun c hc ↦ by
    induction c with
    | zero => simp [archLen, lastVisit_zero]
    | succ c ih =>
      have := lastVisit_add_one_le_succ a hm hTm hc
      rw [archLen_succ, ih (by omega), hdec_sFun c hc]; omega
  have harchLen_m : archLen sFun m = T - 1 := by rw [harchLen m le_rfl, lastVisit_self a hm hTm]
  let fFun : ∀ j : ℕ, GenDyckPath m (sFun j) 0 0 := fun j ↦
    if hj : j < m then (dec.2 ⟨j, by omega⟩).cast (by simp [sFun, hj]) rfl rfl
    else (GenDyckPath.empty m 0).cast (by simp [sFun, hj]) rfl rfl
  have hbuild : ∀ c (hc : c ≤ m), ∀ u (hu : u < archLen sFun c),
      (buildArch m sFun fFun c).steps ⟨u, hu⟩ =
        a.steps ⟨u, hu.trans_le (by
          rw [harchLen c hc]; rcases Nat.eq_zero_or_pos c with rfl | hcpos
          · rw [lastVisit_zero]; exact Nat.zero_le T
          · exact (lastVisit_bounds a hm hTm hcpos hc).2.trans (Nat.sub_le T 1))⟩ := by
    intro c hc; induction c with
    | zero => intro u hu; simp [archLen] at hu
    | succ c ih =>
      intro u hu
      rcases lt_trichotomy u (archLen sFun c) with hlt | heq | hgt
      · exact (steps_buildArch_eq_of_lt m sFun fFun (Nat.le_succ c) hlt).trans (ih (by omega) u hlt)
      · subst heq
        exact (steps_buildArch_at_archLen m sFun fFun c).trans
          ((step_lastVisit_eq_rise a hm hTm hc).symm.trans
            (congrArg a.steps (Fin.ext (harchLen c (by omega)).symm)))
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hgt : archLen sFun c + 1 ≤ u)
        have hd : d < sFun c := by rw [archLen_succ] at hu; omega
        rw [steps_buildArch_segment m sFun fFun c ⟨d, hd⟩]
        dsimp only [fFun]; split_ifs with hcm
        · have hsc : sFun c = dec.1.val ⟨c, by omega⟩ * (m + 1) := by
            dsimp only [sFun]; split_ifs; rfl
          have hd' : d < (decomposeCore m t hm p).1.val ⟨c, by omega⟩ * (m + 1) := by
            change d < dec.1.val ⟨c, by omega⟩ * (m + 1); rw [← hsc]; exact hd
          have hcast_d : (⟨d, hd⟩ : Fin (sFun c)).cast hsc = ⟨d, hd'⟩ := Fin.ext rfl
          rw [GenDyckPath.steps_cast, hcast_d]
          have hstep_dec : (dec.2 ⟨c, by omega⟩).steps ⟨d, hd'⟩ =
              a.steps ⟨lastVisit a hm hTm c + 1 + d, by
                have := hdec_sFun c hc
                have := (lastVisit_bounds a hm hTm (by omega) (by omega : c + 1 ≤ m)).2
                omega⟩ := by
            change ((decomposeCore m t hm p).2 ⟨c, by omega⟩).steps ⟨d, hd'⟩ = _
            dsimp only [decomposeCore]
            split_ifs
            rfl
          exact hstep_dec.trans (congrArg a.steps (Fin.ext (by simp [harchLen c (by omega)])))
        · exact absurd hc hcm
  dsimp only [recomposeCore]; rw [GenDyckPath.steps_cast]
  rcases lt_or_ge r.val T with hrT | hTr
  · have hr_arch : r.val < archLen sFun m + 1 := by omega
    rw [show r.cast _ = Fin.castAdd _ ⟨r.val, hr_arch⟩ from Fin.ext rfl,
      GenDyckPath.steps_append_castAdd]
    rcases lt_or_eq_of_le (by omega : r.val ≤ archLen sFun m) with hrlt | hreq
    · rw [show (⟨r.val, hr_arch⟩ : Fin (archLen sFun m + 1)) = Fin.castAdd 1 ⟨r.val, hrlt⟩ from
        Fin.ext rfl, GenDyckPath.steps_append_castAdd, hbuild m le_rfl r.val hrlt]
      simp [a, GenDyckPath.steps_cast, GenDyckPath.steps_take]
    · rw [show (⟨r.val, hr_arch⟩ : Fin (archLen sFun m + 1)) = Fin.natAdd (archLen sFun m) 0 from
        Fin.ext (by simp [hreq]), GenDyckPath.steps_append_natAdd, GenDyckPath.steps_cast,
        GenDyckPath.steps_singleFall]
      have hpred := steps_pred_of_closed (by omega : 2 ≤ T) a
      have ha_eq : a.steps ⟨T - 1, by omega⟩ = p.steps r := by
        dsimp only [a]; rw [GenDyckPath.steps_cast, GenDyckPath.steps_take]
        exact congrArg p.steps (Fin.ext (by simp; omega))
      exact hpred.symm.trans ha_eq
  · have hlen_last : dec.1.val (Fin.last m) * (m + 1) = s - T := by
      dsimp only [dec, decomposeCore]
      rw [Fin.lastCases_last, mul_comm, GenDyckPath.mul_add_one_fallCount_eq]
    have hr_lt := r.isLt
    have hr_sub : r.val - (archLen sFun m + 1) < dec.1.val (Fin.last m) * (m + 1) := by
      dsimp only [s] at hlen_last; omega
    rw [show r.cast _ = Fin.natAdd (archLen sFun m + 1) ⟨r.val - (archLen sFun m + 1), hr_sub⟩
        from Fin.ext (by simp; omega), GenDyckPath.steps_append_natAdd]
    dsimp only [dec, decomposeCore]
    have hnot : ¬ (Fin.last m : Fin (m + 1)).val < m := by simp
    simp only [hnot, ↓reduceDIte, GenDyckPath.steps_cast, GenDyckPath.steps_drop]
    exact congrArg p.steps (Fin.ext (by simp [harchLen_m]; omega))

private theorem decomposeCore_recomposeCore (m t : ℕ) (hm : 1 ≤ m)
    (k : Fin (m + 1) → ℕ)
    (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) t)
    (f : Π i : Fin (m + 1), GenDyckPath m (k i * (m + 1)) 0 0) :
    decomposeCore m t hm (recomposeCore m t k hk f) = ⟨⟨k, hk⟩, f⟩ := by
  let sFun : ℕ → ℕ := fun j ↦ if hj : j < m then k ⟨j, by omega⟩ * (m + 1) else 0
  let fFun : ∀ j : ℕ, GenDyckPath m (sFun j) 0 0 := fun j ↦
    if hj : j < m then (f ⟨j, by omega⟩).cast (by simp [sFun, hj]) rfl rfl
    else (GenDyckPath.empty m 0).cast (by simp [sFun, hj]) rfl rfl
  let arch : GenDyckPath m (archLen sFun m + 1) 0 0 :=
    (buildArch m sFun fFun m).append
      ((GenDyckPath.singleFall m m le_rfl).cast rfl rfl (Nat.sub_self m))
  let s := (t + 1) * (m + 1)
  have hs : 0 < s := Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos m)
  let p := recomposeCore m t k hk f
  have hsum : ∑ i : Fin (m + 1), k i = t := (Finset.mem_piAntidiag.mp hk).1
  have hsum' : ∑ j : Fin m, k j.castSucc + k (Fin.last m) = t := by
    rw [← Fin.sum_univ_castSucc]; exact hsum
  have htot : archLen sFun m + 1 + k (Fin.last m) * (m + 1) = s := by
    rw [archLen_sum_eq m k]; dsimp only [s]; nlinarith
  have hp_eq : p = (arch.append (f (Fin.last m))).cast htot rfl rfl := rfl
  let T_arch := archLen sFun m + 1
  have hp_height_le : ∀ r ≤ T_arch, p.height r = arch.height r := fun r hr ↦ by
    dsimp only [p, recomposeCore]
    rw [GenDyckPath.height_cast, GenDyckPath.height_append_of_le _ _ hr]
  have hp_T_arch : p.height T_arch = 0 := by
    rw [hp_height_le T_arch le_rfl, GenDyckPath.height_self]
  have hfirst : firstReturn p hs = T_arch := by
    refine le_antisymm (Finset.min'_le _ T_arch (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by dsimp only [T_arch]; omega⟩, hp_T_arch⟩)) ?_
    by_contra hlt
    have h1 := one_le_firstReturn p hs; have hle_m : firstReturn p hs ≤ archLen sFun m := by omega
    have hpos : 0 < p.height (firstReturn p hs) := by
      rw [hp_height_le _ (by dsimp only [T_arch]; omega)]
      dsimp only [arch]; rw [GenDyckPath.height_append_of_le _ _ hle_m]
      have := le_height_buildArch_of_archLen_lt m sFun fFun (Nat.zero_le m)
        (by rw [archLen, Finset.range_zero, Finset.sum_empty]; exact h1) hle_m
      omega
    have := height_firstReturn p hs; omega
  let T := firstReturn p hs
  have hTs : T ≤ s := firstReturn_le p hs
  have hTm : m + 1 ≤ T := m_add_one_le_firstReturn p hs
  let a : GenDyckPath m T 0 0 := (p.take T hTs).cast rfl rfl (height_firstReturn p hs)
  have ha_height : ∀ r ≤ archLen sFun m, a.height r = (buildArch m sFun fFun m).height r :=
    fun r hr ↦ by
      rw [GenDyckPath.height_cast, GenDyckPath.height_take _ _ _ (by omega),
        hp_height_le _ (by dsimp only [T_arch]; omega)]
      exact GenDyckPath.height_append_of_le _ _ hr
  have hlast : ∀ c ≤ m, lastVisit a hm hTm c = archLen sFun c := fun c hc ↦ by
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · rw [lastVisit_zero, archLen]; simp
    · refine le_antisymm ?_ ?_
      · by_contra hgt
        have hle_m : lastVisit a hm hTm c ≤ archLen sFun m := by
          have := (lastVisit_bounds a hm hTm hcpos hc).2; omega
        have hge := le_height_buildArch_of_archLen_lt m sFun fFun hc (by omega) hle_m
        rw [← ha_height _ hle_m] at hge
        have := (Finset.mem_filter.mp (lastVisit_mem a hm hTm hcpos hc)).2; omega
      · have h1_le : 1 ≤ archLen sFun c := by
          have := archLen_mono sFun hcpos; rw [archLen_succ, archLen] at this; simp at this; omega
        refine le_lastVisit_of_mem a hm hTm hcpos hc h1_le
          (by have := archLen_mono sFun hc; omega) ?_
        rw [ha_height _ (archLen_mono sFun hc), height_buildArch_archLen m sFun fFun hc]
  have hp_arch_step : ∀ u (hu : u < archLen sFun m),
      p.steps ⟨u, hu.trans_le (by omega)⟩ = (buildArch m sFun fFun m).steps ⟨u, hu⟩ := by
    intro u hu; dsimp only [p, recomposeCore]; rw [GenDyckPath.steps_cast]
    have h1 : Fin.cast (htot.symm) ⟨u, hu.trans_le (by omega)⟩ =
        Fin.castAdd (k (Fin.last m) * (m + 1)) ⟨u, by omega⟩ := Fin.ext rfl
    have h2 : (⟨u, by omega⟩ : Fin (archLen sFun m + 1)) = Fin.castAdd 1 ⟨u, hu⟩ := Fin.ext rfl
    change ((arch.append (f (Fin.last m))).steps (Fin.cast _ ⟨u, hu.trans_le (by omega)⟩)) = _
    rw [h1, GenDyckPath.steps_append_castAdd, h2]; exact GenDyckPath.steps_append_castAdd _ _ _
  have hseg_eq : ∀ j : Fin m, ∀ r (hr : r < sFun j.val),
      a.steps ⟨lastVisit a hm hTm j.val + 1 + r, by
        have := archLen_mono sFun (Nat.succ_le_of_lt j.isLt)
        rw [hlast j.val j.isLt.le, archLen_succ] at *; omega⟩ =
      (f j.castSucc).steps ⟨r, by
        dsimp only [sFun] at hr; split_ifs at hr with hj'
        · exact hr
        · exact absurd j.isLt hj'⟩ := by
    intro j r hr
    have h1 := hlast j.val j.isLt.le
    have hlt_j : archLen sFun j.val + 1 + r < archLen sFun (j.val + 1) := by
        rw [archLen_succ]; omega
    have hlt_m : archLen sFun j.val + 1 + r < archLen sFun m :=
      hlt_j.trans_le (archLen_mono sFun j.isLt)
    dsimp only [a]; rw [GenDyckPath.steps_cast, GenDyckPath.steps_take]
    rw [show Fin.castLE hTs (Fin.cast rfl ⟨lastVisit a hm hTm j.val + 1 + r, by rw [h1]; omega⟩) =
        ⟨archLen sFun j.val + 1 + r, hlt_m.trans_le (by omega)⟩ from Fin.ext (by simp [h1]),
      hp_arch_step _ hlt_m, steps_buildArch_eq_of_lt m sFun fFun j.isLt hlt_j,
      steps_buildArch_segment m sFun fFun j.val ⟨r, hr⟩]
    dsimp only [fFun]; split_ifs with hj'
    · rw [GenDyckPath.steps_cast]; rfl
    · exact absurd j.isLt hj'
  let dec := decomposeCore m t hm p
  have hk_eq : dec.1 = ⟨k, hk⟩ := by
    apply Subtype.ext; ext i
    rcases lt_or_ge i.val m with hi | him
    · let j : Fin m := ⟨i.val, hi⟩
      have hieq : i = j.castSucc := Fin.ext rfl
      have hlhs : dec.1.val i * (m + 1) =
          lastVisit a hm hTm (j.val + 1) - (lastVisit a hm hTm j.val + 1) := by
        dsimp only [dec, decomposeCore]
        rw [hieq, Fin.lastCases_castSucc, mul_comm, GenDyckPath.mul_add_one_fallCount_eq]
      have hrhs : lastVisit a hm hTm (j.val + 1) - (lastVisit a hm hTm j.val + 1) =
          k i * (m + 1) := by
        rw [hlast j.val hi.le, hlast (j.val + 1) hi, archLen_succ]
        have hsj : sFun j.val = k i * (m + 1) := by
          dsimp only [sFun]; split_ifs with hi'
          · rw [hieq]; rfl
          · exact absurd hi hi'
        omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) (hlhs.trans hrhs)
    · have him' : i = Fin.last m := Fin.ext (by simp; have := i.isLt; omega)
      have hlhs : dec.1.val i * (m + 1) = s - T := by
        dsimp only [dec, decomposeCore]
        rw [him', Fin.lastCases_last, mul_comm, GenDyckPath.mul_add_one_fallCount_eq]
      have hrhs : s - T = k i * (m + 1) := by
        have hT' : T = T_arch := hfirst
        rw [hT', ← htot, show T_arch = archLen sFun m + 1 from rfl, him']
        omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) (hlhs.trans hrhs)
  refine Sigma.ext hk_eq (Function.hfunext rfl fun i i' hii' ↦ ?_)
  subst hii'
  have hki : dec.1.val i = k i := congrFun (congrArg Subtype.val hk_eq) i
  refine heq_path (by rw [hki]) fun r hr ↦ ?_
  rcases lt_or_ge i.val m with hi | him
  · let j : Fin m := ⟨i.val, hi⟩
    have hsr : r < sFun j.val := by
      dsimp only [sFun]; split_ifs with hi'
      · have hhr : r < dec.1.val i * (m + 1) := hr
        rw [hki] at hhr; exact hhr
      · exact absurd hi hi'
    have hieq : i = j.castSucc := Fin.ext rfl
    have hstep_dec : (dec.2 i).steps ⟨r, hr⟩ = a.steps ⟨lastVisit a hm hTm j.val + 1 + r, by
        have := archLen_mono sFun (Nat.succ_le_of_lt j.isLt)
        rw [hlast j.val j.isLt.le, archLen_succ] at *; omega⟩ := by
      change ((decomposeCore m t hm p).2 i).steps ⟨r, hr⟩ = _
      dsimp only [decomposeCore]
      split_ifs with hi'
      · simp only [lastVisitSeg]; rfl
      · exact absurd hi hi'
    rw [hstep_dec, hseg_eq j r hsr]
    have hcongr : ∀ {x : Fin (m + 1)} (hx : j.castSucc = x)
        {r₁ : Fin (k j.castSucc * (m + 1))} {r₂ : Fin (k x * (m + 1))},
        r₁.val = r₂.val → (f j.castSucc).steps r₁ = (f x).steps r₂ := by
      intro x hx r₁ r₂ hrr; subst hx; cases Fin.ext hrr; rfl
    exact hcongr hieq.symm rfl
  · have him' : i = Fin.last m := Fin.ext (by simp; have := i.isLt; omega)
    have hhr : r < k (Fin.last m) * (m + 1) := by
      have hr' : r < dec.1.val i * (m + 1) := hr; rwa [hki, him'] at hr'
    have hTr : T + r < s := by
      have hT' : T = T_arch := hfirst; rw [hT', ← htot]; dsimp only [T_arch]; omega
    have hstep_dec : (dec.2 i).steps ⟨r, hr⟩ = p.steps ⟨T + r, hTr⟩ := by
      change ((decomposeCore m t hm p).2 i).steps ⟨r, hr⟩ = _
      dsimp only [decomposeCore]
      split_ifs with hi'
      · exact absurd hi' (by omega)
      · simp only [GenDyckPath.steps_cast, GenDyckPath.steps_drop]; rfl
    rw [hstep_dec]; dsimp only [p, recomposeCore]; rw [GenDyckPath.steps_cast]
    have hcast_r : (⟨T + r, hTr⟩ : Fin s).cast htot.symm =
        Fin.natAdd (archLen sFun m + 1) ⟨r, hhr⟩ := by
      ext; simp [T, hfirst, T_arch]
    change (arch.append (f (Fin.last m))).steps ((⟨T + r, hTr⟩ : Fin s).cast htot.symm) = _
    rw [hcast_r, GenDyckPath.steps_append_natAdd]
    subst him'; rfl

private theorem steps_eq_of_sigma_eq {m n : ℕ} {K : Type*} {L : K → Fin n → ℕ}
    {k₁ k₂ : K} {g₁ : Π i, GenDyckPath m (L k₁ i) 0 0} {g₂ : Π i, GenDyckPath m (L k₂ i) 0 0}
    (h : (⟨k₁, g₁⟩ : Σ k, Π i, GenDyckPath m (L k i) 0 0) = ⟨k₂, g₂⟩)
    (i : Fin n) (r : ℕ) (hr₁ : r < L k₁ i) (hr₂ : r < L k₂ i) :
    (g₁ i).steps ⟨r, hr₁⟩ = (g₂ i).steps ⟨r, hr₂⟩ := by
  rcases Sigma.ext_iff.mp h with ⟨h1, h2⟩; subst h1; obtain rfl := eq_of_heq h2; rfl

private theorem heq_path_subtype {m h₁ h₂ s₁ s₂ : ℕ} (hs : s₁ = s₂) (hh : h₁ = h₂)
    {p₁ : GenDyckPath m s₁ 0 0} {hp₁ : p₁.IsHeightBounded h₁}
    {p₂ : GenDyckPath m s₂ 0 0} {hp₂ : p₂.IsHeightBounded h₂}
    (hp : ∀ r (hr₁ : r < s₁), p₁.steps ⟨r, hr₁⟩ = p₂.steps ⟨r, hs ▸ hr₁⟩) :
    HEq (⟨p₁, hp₁⟩ : { p : GenDyckPath m s₁ 0 0 // p.IsHeightBounded h₁ })
      (⟨p₂, hp₂⟩ : { p : GenDyckPath m s₂ 0 0 // p.IsHeightBounded h₂ }) := by
  subst hs hh
  exact heq_of_eq (Subtype.ext (GenDyckPath.ext (funext fun r ↦ hp r.val r.isLt)))

/-- First-return generating function recurrence ( (a)). -/
theorem genDyckHeightSeries_recurrence {m h : ℕ} (hm : 1 ≤ m) (hh : m ≤ h) :
    genDyckHeightSeries m h =
      1 + PowerSeries.X *
        (∏ j ∈ Finset.Icc 1 m, genDyckHeightSeries m (h - j)) * genDyckHeightSeries m h := by
  ext n
  rcases n with _ | t
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_genDyckHeightSeries,
      map_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_one,
      mul_assoc, PowerSeries.coeff_zero_X_mul, add_zero]
  · rw [map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero t)),
      zero_add, mul_assoc, PowerSeries.coeff_succ_X_mul, prod_heightSeries_eq, coeff_prod_fin_succ]
    simp only [genDyckHeightSeries_def, PowerSeries.coeff_mk]
    let e : { p : GenDyckPath m ((t + 1) * (m + 1)) 0 0 // p.IsHeightBounded h } ≃
        Σ k : { k : Fin (m + 1) → ℕ //
            k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) t },
          Π i : Fin (m + 1),
            { p : GenDyckPath m (k.val i * (m + 1)) 0 0 //
              p.IsHeightBounded (heightCap m h i) } :=
      { toFun x := ⟨(decomposeCore m t hm x.val).1,
          fun i ↦ ⟨(decomposeCore m t hm x.val).2 i, isHeightBounded_decomposeCore hm x.property i⟩⟩
        invFun y := ⟨recomposeCore m t y.1.val y.1.property (fun i ↦ (y.2 i).val),
          isHeightBounded_recomposeCore hh y.1.property (fun i ↦ (y.2 i).property)⟩
        left_inv x := Subtype.ext (recomposeCore_decomposeCore m t hm x.val)
        right_inv y := by
          rcases y with ⟨⟨k, hk⟩, f⟩
          dsimp only
          have hcore := decomposeCore_recomposeCore m t hm k hk (fun i ↦ (f i).val)
          have hfst : (decomposeCore m t hm (recomposeCore m t k hk (fun i ↦ (f i).val))).1 =
              ⟨k, hk⟩ := congrArg Sigma.fst hcore
          refine Sigma.ext hfst (Function.hfunext rfl fun i i' hii' ↦ ?_)
          subst hii'
          have hk1 : (decomposeCore m t hm (recomposeCore m t k hk (fun i ↦ (f i).val))).1.val i *
              (m + 1) = k i * (m + 1) := by
            rw [congrFun (congrArg Subtype.val hfst) i]
          exact heq_path_subtype hk1 rfl fun r hr ↦
            steps_eq_of_sigma_eq (L := fun (z : { k : Fin (m + 1) → ℕ //
                k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) t }) i ↦
              z.val i * (m + 1)) hcore i r hr (by rwa [← hk1]) }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_sigma] at hcard
    have hcard_lhs : Fintype.card { p : GenDyckPath m ((t + 1) * (m + 1)) 0 0 //
        p.IsHeightBounded h } =
        (genDyckFinset m ((t + 1) * (m + 1)) 0 0 (some h) none).card := by
      rw [genDyckFinset_def, Fintype.card_subtype]; congr 1; ext p; simp
    have hcard_rhs : (∑ k : { k : Fin (m + 1) → ℕ //
          k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) t },
        Fintype.card (Π i : Fin (m + 1),
          { p : GenDyckPath m (k.val i * (m + 1)) 0 0 //
            p.IsHeightBounded (heightCap m h i) })) =
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) t,
          ∏ i : Fin (m + 1),
            (genDyckFinset m (k i * (m + 1)) 0 0 (some (heightCap m h i)) none).card := by
      have h1 : ∀ k : { k : Fin (m + 1) → ℕ //
            k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) t },
          Fintype.card (Π i : Fin (m + 1),
            { p : GenDyckPath m (k.val i * (m + 1)) 0 0 //
              p.IsHeightBounded (heightCap m h i) }) =
            ∏ i : Fin (m + 1),
              (genDyckFinset m (k.val i * (m + 1)) 0 0 (some (heightCap m h i)) none).card := by
        intro k; rw [Fintype.card_pi]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [genDyckFinset_def, Fintype.card_subtype]; congr 1; ext p; simp
      simp_rw [h1]
      exact Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) t)
        fun k ↦ ∏ i : Fin (m + 1),
          (genDyckFinset m (k i * (m + 1)) 0 0 (some (heightCap m h i)) none).card
    rw [hcard_lhs, hcard_rhs] at hcard
    exact_mod_cast hcard

/-- Rational polynomial ratio identity ( (b)):
`P_{m, h + 1}(X) * R_h(X) = P_{m, h}(X)` in `ℝ⟦X⟧` for all `m ≥ 1` and `h: ℕ`. -/
theorem genDyckCharPoly_mul_genDyckHeightSeries {m : ℕ} (hm : 1 ≤ m) (h : ℕ) :
    (genDyckCharPoly m (h + 1) : ℝ⟦X⟧) * genDyckHeightSeries m h =
      (genDyckCharPoly m h : ℝ⟦X⟧) := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rcases lt_or_ge h m with hlt | hle
    · rw [genDyckCharPoly_eq_one_of_le hlt, genDyckCharPoly_eq_one_of_le hlt.le,
        genDyckHeightSeries_eq_one_of_lt hm hlt, Polynomial.coe_one, one_mul]
    · have htele : ∀ k ≤ m,
          (genDyckCharPoly m h : ℝ⟦X⟧) *
            (∏ j ∈ Finset.Icc 1 k, genDyckHeightSeries m (h - j)) =
            (genDyckCharPoly m (h - k) : ℝ⟦X⟧) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.prod_insert hnot, mul_comm (genDyckHeightSeries m _), ← mul_assoc,
            ihk (by omega), show h - k = (h - (k + 1)) + 1 by omega]
          exact ih (h - (k + 1)) (by omega)
      have htele_m := htele m le_rfl
      have hrec := genDyckHeightSeries_recurrence hm hle
      have h1sub : (1 - PowerSeries.X * ∏ j ∈ Finset.Icc 1 m, genDyckHeightSeries m (h - j)) *
          genDyckHeightSeries m h = 1 := by
        rw [sub_mul, one_mul, mul_assoc]
        conv_lhs => lhs; rw [hrec]
        ring
      calc
        (genDyckCharPoly m (h + 1) : ℝ⟦X⟧) * genDyckHeightSeries m h
          = ((genDyckCharPoly m h : ℝ⟦X⟧) -
              PowerSeries.X * (genDyckCharPoly m (h - m) : ℝ⟦X⟧)) *
              genDyckHeightSeries m h := by rw [genDyckCharPoly_succ hm hle]; push_cast; rfl
        _ = ((genDyckCharPoly m h : ℝ⟦X⟧) -
              PowerSeries.X * ((genDyckCharPoly m h : ℝ⟦X⟧) *
                ∏ j ∈ Finset.Icc 1 m, genDyckHeightSeries m (h - j))) *
              genDyckHeightSeries m h := by rw [htele_m]
        _ = (genDyckCharPoly m h : ℝ⟦X⟧) *
              ((1 - PowerSeries.X * ∏ j ∈ Finset.Icc 1 m, genDyckHeightSeries m (h - j)) *
                genDyckHeightSeries m h) := by ring
        _ = (genDyckCharPoly m h : ℝ⟦X⟧) := by rw [h1sub, mul_one]

end Combinatorics
