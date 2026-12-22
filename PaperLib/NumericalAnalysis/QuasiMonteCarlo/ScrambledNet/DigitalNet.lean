module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalNet

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Base-`b` Elementary Interval Partitions, `(t, m, s)`-Net Bounds, and Radical-Inverse Nets

This module extends `QMC.elemInterval`, `QMC.IsTMSNet`, and `QMC.minQualityParam` (from
`PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalNet`) with refinement, disjointness,
and partition properties of elementary intervals, coarser/finer cell cardinality laws for
`(t, m, s)`-nets, quality-parameter utilities, and explicit `(0, m, s)`-net constructions via
the truncated radical inverse `QMC.radicalInverse`: the 1D van der Corput point set
`QMC.vanDerCorput1D` and the 2D Hammersley point set `QMC.hammersley2D`, together with a
negative witness `QMC.not_isTMSNet_constZero`.

## Main declarations

- `QMC.elemInterval_zero_level`, `QMC.elemInterval_subset_of_le`, `QMC.elemInterval_disjoint`,
  `QMC.iUnion_elemInterval_eq_halfOpenUnitCube`, `QMC.volume_elemInterval`: refinement,
  disjointness, finite partitions of `[0, 1)^s`, and `ENNReal` Lebesgue measure of base-`b`
  elementary intervals.
- `QMC.IsTMSNet.card_elemInterval_eq`, `QMC.IsTMSNet.card_elemInterval_eq_of_le`,
  `QMC.IsTMSNet.card_elemInterval_le`, `QMC.le_minQualityParam`, `QMC.minQualityParam_eq_zero`:
  exact counts for coarser intervals, upper bounds for finer intervals, and quality-parameter
  lemmas.
- `QMC.radicalInverse`, `QMC.vanDerCorput1D`, `QMC.isTMSNet_vanDerCorput1D`, `QMC.hammersley2D`,
  `QMC.isTMSNet_hammersley2D`, `QMC.minQualityParam_hammersley2D`, `QMC.not_isTMSNet_constZero`:
  van der Corput `(0, m, 1)`-nets, Hammersley `(0, m, 2)`-nets, and constant-point non-net witness.

## References

* Yang Liu, *Integrability of weak mixed first-order derivatives and convergence rates of
  scrambled digital nets*, arXiv:2502.02266 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace QMC

/-! ### Base-`b` elementary interval extensions -/

@[simp, grind =]
lemma elemInterval_zero_level (b s : ℕ) :
    elemInterval b s (0 : Fin s → ℕ) 0 = halfOpenUnitCube s := by
  ext x
  simp [halfOpenUnitCube_def]

/-- Refinement containment of base-`b` elementary intervals: if `0 < b`, `∀ j, d j ≤ d' j`, and
`∀ j, a j = a' j / b ^ (d' j - d j)`, then `E_{d', a'} ⊆ E_{d, a}`. -/
lemma elemInterval_subset_of_le {b s : ℕ} (hb : 0 < b) {a a' d d' : Fin s → ℕ}
    (hd : ∀ j, d j ≤ d' j) (ha : ∀ j, a j = a' j / b ^ (d' j - d j)) :
    elemInterval b s a' d' ⊆ elemInterval b s a d := by
  intro x hx
  rw [mem_elemInterval] at hx ⊢
  intro j
  set δ := d' j - d j
  have hpow_split : d' j = d j + δ := (Nat.add_sub_of_le (hd j)).symm
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbd_nat : 0 < b ^ δ := pow_pos hb δ
  have hbd : (0 : ℝ) < (b : ℝ) ^ δ := by positivity
  have hbl : (0 : ℝ) < (b : ℝ) ^ (d j) := by positivity
  have hbl' : (0 : ℝ) < (b : ℝ) ^ (d' j) := by positivity
  have hpowR : (b : ℝ) ^ (d' j) = (b : ℝ) ^ (d j) * (b : ℝ) ^ δ := by
    rw [hpow_split, pow_add]
  have hdiv_le : a j * b ^ δ ≤ a' j := by
    rw [ha j]
    exact Nat.div_mul_le_self (a' j) (b ^ δ)
  have hlt_succ : a' j + 1 ≤ (a j + 1) * b ^ δ := by
    rw [ha j, mul_comm]
    exact Nat.lt_mul_div_succ (a' j) hbd_nat
  constructor
  · have h1 : (a j : ℝ) / (b : ℝ) ^ (d j) = ((a j * b ^ δ : ℕ) : ℝ) / (b : ℝ) ^ (d' j) := by
      push_cast [hpowR]; field_simp
    have h2 : ((a j * b ^ δ : ℕ) : ℝ) / (b : ℝ) ^ (d' j) ≤ (a' j : ℝ) / (b : ℝ) ^ (d' j) := by
      gcongr
    exact h1.trans_le (h2.trans (hx j).1)
  · have h1 : (((a' j : ℝ) + 1) / (b : ℝ) ^ (d' j)) ≤
        (((a j + 1) * b ^ δ : ℕ) : ℝ) / (b : ℝ) ^ (d' j) := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      gcongr
    have h2 : (((a j + 1) * b ^ δ : ℕ) : ℝ) / (b : ℝ) ^ (d' j) =
        ((a j : ℝ) + 1) / (b : ℝ) ^ (d j) := by
      push_cast [hpowR]; field_simp
    exact (hx j).2.trans_le (h1.trans_eq h2)

/-- Distinct elementary intervals at the same precision vector `d` are disjoint (`0 < b`). -/
lemma elemInterval_disjoint {b s : ℕ} (hb : 0 < b) (d : Fin s → ℕ) {a₁ a₂ : Fin s → ℕ}
    (ha : a₁ ≠ a₂) :
    Disjoint (elemInterval b s a₁ d) (elemInterval b s a₂ d) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_elemInterval] at hx₁ hx₂
  have hex : ∃ j : Fin s, a₁ j ≠ a₂ j := by
    by_contra hall
    push Not at hall
    exact ha (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hbp : (0 : ℝ) < (b : ℝ) ^ (d j) := by positivity
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hle : ((a₁ j : ℝ) + 1) / (b : ℝ) ^ (d j) ≤ (a₂ j : ℝ) / (b : ℝ) ^ (d j) := by
      have hlt' : (a₁ j : ℝ) + 1 ≤ (a₂ j : ℝ) := by exact_mod_cast hlt
      gcongr
    linarith [(hx₁ j).2, (hx₂ j).1]
  · have hle : ((a₂ j : ℝ) + 1) / (b : ℝ) ^ (d j) ≤ (a₁ j : ℝ) / (b : ℝ) ^ (d j) := by
      have hgt' : (a₂ j : ℝ) + 1 ≤ (a₁ j : ℝ) := by exact_mod_cast hgt
      gcongr
    linarith [(hx₂ j).2, (hx₁ j).1]

/-- For `0 < b`, the elementary intervals at any precision vector `d` partition `[0, 1)^s`. -/
lemma iUnion_elemInterval_eq_halfOpenUnitCube {b s : ℕ} (hb : 0 < b) (d : Fin s → ℕ) :
    (⋃ a ∈ Fintype.piFinset (fun j : Fin s ↦ Finset.range (b ^ d j)),
      elemInterval b s a d) = halfOpenUnitCube s := by
  ext x
  simp only [Set.mem_iUnion, exists_prop, Fintype.mem_piFinset, Finset.mem_range,
    mem_elemInterval, Set.mem_Ico]
  constructor
  · rintro ⟨a, ha, hx⟩
    exact elemInterval_subset_halfOpenUnitCube hb ha (mem_elemInterval.2 hx)
  · intro hx
    rw [halfOpenUnitCube_def, Set.mem_pi] at hx
    refine ⟨fun j ↦ Nat.floor (x j * (b : ℝ) ^ (d j)), fun j ↦ ?_, fun j ↦ ?_⟩
    · have hxj := hx j (Set.mem_univ j)
      have hbp : (0 : ℝ) < (b : ℝ) ^ (d j) := by positivity
      have hnonneg : 0 ≤ x j * (b : ℝ) ^ (d j) := mul_nonneg hxj.1 hbp.le
      have hlt : x j * (b : ℝ) ^ (d j) < ((b ^ d j : ℕ) : ℝ) := by
        simpa using mul_lt_of_lt_one_left hbp hxj.2
      exact (Nat.floor_lt hnonneg).2 hlt
    · have hxj := hx j (Set.mem_univ j)
      have hbp : (0 : ℝ) < (b : ℝ) ^ (d j) := by positivity
      have hnonneg : 0 ≤ x j * (b : ℝ) ^ (d j) := mul_nonneg hxj.1 hbp.le
      exact ⟨(div_le_iff₀ hbp).2 (Nat.floor_le hnonneg),
        (lt_div_iff₀ hbp).2 (Nat.lt_floor_add_one _)⟩

/-- `ENNReal` Lebesgue measure of a base-`b` elementary interval (`0 < b`). -/
lemma volume_elemInterval {b s : ℕ} (hb : 0 < b) (a d : Fin s → ℕ) :
    (volume : Measure (Fin s → ℝ)) (elemInterval b s a d) =
      ((b : ℝ≥0∞) ^ (∑ j : Fin s, d j))⁻¹ := by
  rw [elemInterval_def, NumberTheory.Discrepancy.axisBox_def, volume_pi_pi]
  have hfac : ∀ j : Fin s,
      (volume : Measure ℝ)
          (Set.Ico ((a j : ℝ) / (b : ℝ) ^ (d j)) (((a j : ℝ) + 1) / (b : ℝ) ^ (d j))) =
        ((b : ℝ≥0∞) ^ (d j))⁻¹ := by
    intro j
    have hbp : (0 : ℝ) < (b : ℝ) ^ (d j) := by positivity
    rw [Real.volume_Ico]
    have hdiff : ((a j : ℝ) + 1) / (b : ℝ) ^ (d j) - (a j : ℝ) / (b : ℝ) ^ (d j) =
        ((b : ℝ) ^ (d j))⁻¹ := by
      field_simp; ring
    rw [hdiff, ENNReal.ofReal_inv_of_pos hbp]
    congr 1
    simp [ENNReal.ofReal_pow]
  simp_rw [hfac]
  have hprod : ∀ t : Finset (Fin s),
      (∏ j ∈ t, ((b : ℝ≥0∞) ^ (d j))⁻¹) = ((b : ℝ≥0∞) ^ (∑ j ∈ t, d j))⁻¹ := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hxt ih =>
      have hx0 : (b : ℝ≥0∞) ^ (d x) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hb.ne')
      rw [Finset.prod_insert hxt, Finset.sum_insert hxt, ih, pow_add,
        ENNReal.mul_inv (Or.inl hx0) (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top b)))]
  exact hprod Finset.univ

/-! ### `(t, m, s)`-net interval-count extensions and quality-parameter lemmas -/

/-- Exact filter-cardinality form of elementary-interval point count for a `(t, m, s)`-net. -/
lemma IsTMSNet.card_elemInterval_eq {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (h : IsTMSNet b t m s P) {a d : Fin s → ℕ} (ha : ∀ j, a j < b ^ d j)
    (hd : (∑ j, d j) = m - t) [DecidablePred fun i ↦ P i ∈ elemInterval b s a d] :
    Finset.card (Finset.univ.filter fun i ↦ P i ∈ elemInterval b s a d) = b ^ t := by
  rw [← NumberTheory.Discrepancy.pointCount_eq_card_filter]
  exact h.pointCount_elemInterval ha hd

/-- Every coarser elementary interval (`∑ j, d j ≤ m - t`) of a `(t, m, s)`-net (`0 < b`)
contains `b ^ (m - ∑ j, d j)` points. -/
theorem IsTMSNet.card_elemInterval_eq_of_le {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (h : IsTMSNet b t m s P) (hb : 0 < b) {a d : Fin s → ℕ} (ha : ∀ j, a j < b ^ d j)
    (hd : (∑ j, d j) ≤ m - t) [DecidablePred fun i ↦ P i ∈ elemInterval b s a d] :
    Finset.card (Finset.univ.filter fun i ↦ P i ∈ elemInterval b s a d) =
      b ^ (m - ∑ j, d j) := by
  classical
  let j₀ : Fin s := ⟨0, h.one_le_dim⟩
  let δ : ℕ := (m - t) - ∑ j, d j
  let d' : Fin s → ℕ := fun j ↦ if j = j₀ then d j₀ + δ else d j
  let ar : ℕ → Fin s → ℕ := fun r j ↦ if j = j₀ then a j₀ * b ^ δ + r else a j
  have hd'j₀ : d' j₀ = d j₀ + δ := by simp [d']
  have har_j₀ : ∀ r, ar r j₀ = a j₀ * b ^ δ + r := fun r ↦ by simp [ar]
  have hd'_sum : (∑ j, d' j) = m - t := by
    have hsplit : ∑ j : Fin s, d' j = (∑ j : Fin s, d j) + δ := by
      calc ∑ j : Fin s, d' j
          = ∑ j : Fin s, (d j + if j = j₀ then δ else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = j₀ <;> simp [d', hj]
        _ = (∑ j : Fin s, d j) + δ := by simp [Finset.sum_add_distrib]
    rw [hsplit]
    omega
  have har_lt : ∀ r < b ^ δ, ∀ j : Fin s, ar r j < b ^ d' j := by
    intro r hr j
    by_cases hj : j = j₀
    · rw [hj, har_j₀ r, hd'j₀]
      have hmul : (a j₀ + 1) * b ^ δ ≤ b ^ d j₀ * b ^ δ := Nat.mul_le_mul_right _ (ha j₀)
      rw [← pow_add, add_mul, one_mul] at hmul
      omega
    · simp only [ar, d', hj, ↓reduceIte]
      exact ha j
  have hunion : (Finset.univ.filter fun i : Fin (b ^ m) ↦ P i ∈ elemInterval b s a d) =
      (Finset.range (b ^ δ)).biUnion fun r ↦
        Finset.univ.filter fun i : Fin (b ^ m) ↦ P i ∈ elemInterval b s (ar r) d' := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · intro hi
      rw [mem_elemInterval] at hi
      have hij₀ := hi j₀
      have hbp : (0 : ℝ) < (b : ℝ) ^ (d j₀) := by positivity
      have hbl' : (0 : ℝ) < (b : ℝ) ^ (d' j₀) := by positivity
      have hpow_j₀ : (b : ℝ) ^ (d' j₀) = (b : ℝ) ^ (d j₀) * (b : ℝ) ^ δ := by
        rw [hd'j₀, pow_add]
      have hlo : ((a j₀ * b ^ δ : ℕ) : ℝ) ≤ P i j₀ * (b : ℝ) ^ (d' j₀) := by
        have hcast : ((a j₀ * b ^ δ : ℕ) : ℝ) =
            ((a j₀ : ℝ) / (b : ℝ) ^ (d j₀)) * (b : ℝ) ^ (d' j₀) := by
          rw [hpow_j₀, Nat.cast_mul, Nat.cast_pow]
          field_simp
        rw [hcast]
        exact mul_le_mul_of_nonneg_right hij₀.1 hbl'.le
      have hhi : P i j₀ * (b : ℝ) ^ (d' j₀) < (((a j₀ + 1) * b ^ δ : ℕ) : ℝ) := by
        have hcast : (((a j₀ + 1) * b ^ δ : ℕ) : ℝ) =
            (((a j₀ : ℝ) + 1) / (b : ℝ) ^ (d j₀)) * (b : ℝ) ^ (d' j₀) := by
          rw [hpow_j₀, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
          field_simp
        rw [hcast]
        exact mul_lt_mul_of_pos_right hij₀.2 hbl'
      set c := Nat.floor (P i j₀ * (b : ℝ) ^ (d' j₀))
      have hnonneg : 0 ≤ P i j₀ * (b : ℝ) ^ (d' j₀) := le_trans (by positivity) hlo
      have hc_lo : a j₀ * b ^ δ ≤ c := (Nat.le_floor_iff hnonneg).2 (by exact_mod_cast hlo)
      have hc_hi : c < (a j₀ + 1) * b ^ δ := (Nat.floor_lt hnonneg).2 (by exact_mod_cast hhi)
      rw [add_mul, one_mul] at hc_hi
      refine ⟨c - a j₀ * b ^ δ, by omega, ?_⟩
      rw [mem_elemInterval]
      intro j
      by_cases hj : j = j₀
      · rw [hj, har_j₀, Nat.add_sub_of_le hc_lo]
        exact ⟨(div_le_iff₀ hbl').2 (Nat.floor_le hnonneg),
          (lt_div_iff₀ hbl').2 (Nat.lt_floor_add_one _)⟩
      · simp only [ar, d', hj, ↓reduceIte]
        exact hi j
    · rintro ⟨r, hr, hi⟩
      refine elemInterval_subset_of_le hb (d := d) (d' := d') ?_ ?_ hi
      · intro j
        by_cases hj : j = j₀ <;> simp [d', hj]
      · intro j
        by_cases hj : j = j₀
        · rw [hj, har_j₀ r, show d' j₀ - d j₀ = δ by rw [hd'j₀]; omega,
            mul_comm (a j₀), Nat.mul_add_div (pow_pos hb δ), Nat.div_eq_of_lt hr, add_zero]
        · have hsub : d' j - d j = 0 := by simp [d', hj]
          simp [ar, hsub, hj]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (b ^ δ)) : Set ℕ) fun r ↦
      Finset.univ.filter fun i : Fin (b ^ m) ↦ P i ∈ elemInterval b s (ar r) d' := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [Finset.mem_filter] at hi₁ hi₂
    have hane : ar r₁ ≠ ar r₂ := by
      intro heq
      have h0 := congr_fun heq j₀
      rw [har_j₀ r₁, har_j₀ r₂] at h0
      exact hne (Nat.add_left_cancel h0)
    exact Set.disjoint_left.1 (elemInterval_disjoint hb d' hane) hi₁.2 hi₂.2
  rw [hunion, Finset.card_biUnion hdisj]
  have hterm : ∀ r ∈ Finset.range (b ^ δ),
      Finset.card (Finset.univ.filter fun i : Fin (b ^ m) ↦
        P i ∈ elemInterval b s (ar r) d') = b ^ t := fun r hr ↦
    h.card_elemInterval_eq (har_lt r (Finset.mem_range.1 hr)) hd'_sum
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, ← pow_add]
  congr 1
  have htm : t ≤ m := h.le
  omega

private lemma exists_le_sum_eq {s : ℕ} :
    ∀ (d : Fin s → ℕ) {M : ℕ}, M ≤ ∑ j, d j →
      ∃ d₀ : Fin s → ℕ, (∀ j, d₀ j ≤ d j) ∧ (∑ j, d₀ j) = M := by
  induction s with
  | zero =>
    intro d M hM
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at hM
    exact ⟨0, fun j ↦ j.elim0, by simp [hM]⟩
  | succ s ih =>
    intro d M hM
    rw [Fin.sum_univ_succ] at hM
    let a := min (d 0) M
    have hM' : M - a ≤ ∑ j : Fin s, d j.succ := by omega
    obtain ⟨d₀', hle', hsum'⟩ := ih (Fin.tail d) hM'
    refine ⟨Fin.cons a d₀', ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact Nat.min_le_left _ _
      · exact hle'
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hsum']
      omega

/-- Every finer elementary interval (`m - t ≤ ∑ j, d j`) of a `(t, m, s)`-net (`0 < b`) contains
at most `b ^ t` points. -/
theorem IsTMSNet.card_elemInterval_le {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (h : IsTMSNet b t m s P) (hb : 0 < b) {a d : Fin s → ℕ} (hd : m - t ≤ ∑ j, d j)
    [DecidablePred fun i ↦ P i ∈ elemInterval b s a d] :
    Finset.card (Finset.univ.filter fun i ↦ P i ∈ elemInterval b s a d) ≤ b ^ t := by
  classical
  by_cases ha : ∀ j, a j < b ^ d j
  · obtain ⟨d₀, hd₀_le, hd₀_sum⟩ := exists_le_sum_eq d hd
    let a₀ : Fin s → ℕ := fun j ↦ a j / b ^ (d j - d₀ j)
    have ha₀_lt : ∀ j, a₀ j < b ^ d₀ j := by
      intro j
      dsimp only [a₀]
      rw [Nat.div_lt_iff_lt_mul (pow_pos hb _), ← pow_add, Nat.add_sub_of_le (hd₀_le j)]
      exact ha j
    have hsub : (Finset.univ.filter fun i : Fin (b ^ m) ↦ P i ∈ elemInterval b s a d) ⊆
        Finset.univ.filter fun i : Fin (b ^ m) ↦ P i ∈ elemInterval b s a₀ d₀ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact elemInterval_subset_of_le hb hd₀_le (fun _ ↦ rfl) hi
    exact (Finset.card_le_card hsub).trans_eq (h.card_elemInterval_eq ha₀_lt hd₀_sum)
  · push Not at ha
    obtain ⟨j₀, hj₀⟩ := ha
    have hemp : (Finset.univ.filter fun i : Fin (b ^ m) ↦ P i ∈ elemInterval b s a d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      rw [mem_elemInterval] at hi
      have hmem := h.mem_halfOpenUnitCube i
      rw [halfOpenUnitCube_def, Set.mem_pi] at hmem
      have hxj₀ := hmem j₀ (Set.mem_univ j₀)
      have hbp : (0 : ℝ) < (b : ℝ) ^ (d j₀) := by positivity
      have hge1 : (1 : ℝ) ≤ (a j₀ : ℝ) / (b : ℝ) ^ (d j₀) := by
        rw [one_le_div hbp]
        exact_mod_cast hj₀
      linarith [(hi j₀).1, hxj₀.2]
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- Any lower bound on all valid `t` (provided at least one exists) lower-bounds
`minQualityParam`. -/
lemma le_minQualityParam {b m s k : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (hne : ∃ t, IsTMSNet b t m s P) (h : ∀ t, IsTMSNet b t m s P → k ≤ t) :
    k ≤ minQualityParam b m s P := by
  obtain ⟨t₀, ht₀⟩ := hne
  exact h _ (isTMSNet_minQualityParam ht₀.one_le_dim ht₀.mem_halfOpenUnitCube)

/-- Any `(0, m, s)`-net has minimum quality parameter `0`. -/
lemma minQualityParam_eq_zero {b m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (h : IsTMSNet b 0 m s P) :
    minQualityParam b m s P = 0 :=
  Nat.eq_zero_of_le_zero (minQualityParam_le h)

/-! ### Radical inverse, van der Corput `(0, m, 1)`-nets, and Hammersley `(0, m, 2)`-nets -/

/-- The `m`-digit truncated base-`b` radical inverse function
`Φ_{b, m}(i) = ∑ r < m, digit b i r / b ^ (r + 1)`. -/
noncomputable def radicalInverse (b m i : ℕ) : ℝ :=
  ∑ r ∈ Finset.range m, (digit b i r : ℝ) / (b : ℝ) ^ (r + 1)

lemma radicalInverse_def (b m i : ℕ) :
    radicalInverse b m i = ∑ r ∈ Finset.range m, (digit b i r : ℝ) / (b : ℝ) ^ (r + 1) := rfl

@[simp, grind =]
lemma radicalInverse_zero_len (b i : ℕ) : radicalInverse b 0 i = 0 := by
  simp [radicalInverse_def]

@[simp, grind =]
lemma radicalInverse_zero (b m : ℕ) : radicalInverse b m 0 = 0 := by
  simp [radicalInverse_def]

/-- For `1 < b`, every truncated radical inverse value lies in `[0, 1)`. -/
lemma radicalInverse_mem_Ico {b : ℕ} (hb : 1 < b) (m i : ℕ) :
    radicalInverse b m i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [radicalInverse_def]
  exact sum_b_adic_mem_Ico hb (fun r ↦ digit b i r) fun r _ ↦ digit_lt (by omega) i r

/-- Exact base-`b` fractional digits of `radicalInverse b m i` for `1 < b`. -/
lemma realDigit_radicalInverse {b : ℕ} (hb : 1 < b) (m i a : ℕ) :
    realDigit b (radicalInverse b m i) a = if a < m then digit b i a else 0 := by
  let ξ : ℕ → ℕ := fun r ↦ if r < m then digit b i r else 0
  have heq : radicalInverse b m i = ∑ r ∈ Finset.range m, (ξ r : ℝ) / (b : ℝ) ^ (r + 1) := by
    rw [radicalInverse_def]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp [ξ, Finset.mem_range.1 hr]
  rw [heq]
  exact realDigit_sum_b_adic hb ξ
    (fun r hr ↦ by simp only [ξ, hr, ↓reduceIte]; exact digit_lt (by omega) i r)
    (fun r hr ↦ by simp only [ξ, show ¬ r < m by omega, ↓reduceIte]) a

private lemma digit_mod_pow {b i ℓ a : ℕ} (hb : 0 < b) (ha : a < ℓ) :
    digit b (i % b ^ ℓ) a = digit b i a := by
  have hdiv : i = (i / b ^ ℓ) * b ^ ℓ + i % b ^ ℓ := by
    rw [mul_comm]; exact (Nat.div_add_mod i (b ^ ℓ)).symm
  conv_rhs => rw [hdiv]
  rw [digit_mul_pow_add (Nat.mod_lt i (pow_pos hb ℓ)), ite_eq_left_iff.2 (fun hn ↦ absurd ha hn)]

private lemma mem_cell_iff_realDigit_eq {b ℓ k : ℕ} (hb : 1 < b) (hk : k < b ^ ℓ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    x ∈ Set.Ico ((k : ℝ) / (b : ℝ) ^ ℓ) (((k + 1 : ℕ) : ℝ) / (b : ℝ) ^ ℓ) ↔
      ∀ a < ℓ, realDigit b x a = digit b k (ℓ - 1 - a) := by
  constructor
  · intro hcell a ha
    exact realDigit_of_mem_cell hb ha hcell.1 hcell.2
  · intro hdig
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hbp : (0 : ℝ) < (b : ℝ) ^ ℓ := by positivity
    have hnonneg : 0 ≤ x * (b : ℝ) ^ ℓ := mul_nonneg hx.1 hbp.le
    set c := Nat.floor (x * (b : ℝ) ^ ℓ)
    have hc_lt : c < b ^ ℓ := by
      refine (Nat.floor_lt hnonneg).2 ?_
      simpa using mul_lt_of_lt_one_left hbp hx.2
    have hxc1 : (c : ℝ) / (b : ℝ) ^ ℓ ≤ x := (div_le_iff₀ hbp).2 (Nat.floor_le hnonneg)
    have hxc2 : x < ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ ℓ := by
      rw [lt_div_iff₀ hbp]
      push_cast
      exact Nat.lt_floor_add_one _
    have hck : c = k := by
      refine nat_eq_of_digit_eq hb fun j ↦ ?_
      by_cases hj : j < ℓ
      · have hj' : ℓ - 1 - j < ℓ := by omega
        have hidx : ℓ - 1 - (ℓ - 1 - j) = j := by omega
        have hc_dig := realDigit_of_mem_cell hb hj' hxc1 hxc2
        rw [hdig (ℓ - 1 - j) hj', hidx] at hc_dig
        exact hc_dig.symm
      · push Not at hj
        have hbpow : b ^ ℓ ≤ b ^ j := Nat.pow_le_pow_right (by omega) hj
        rw [digit_eq_zero_of_lt (hc_lt.trans_le hbpow), digit_eq_zero_of_lt (hk.trans_le hbpow)]
    subst hck
    exact ⟨hxc1, hxc2⟩

/-- Digit characterization of `radicalInverse b m i ∈ [k / b ^ ℓ, (k + 1) / b ^ ℓ)` for
`ℓ ≤ m` and `k < b ^ ℓ`. -/
lemma radicalInverse_mem_cell_iff {b m ℓ k i : ℕ} (hb : 1 < b) (hℓ : ℓ ≤ m) (hk : k < b ^ ℓ) :
    radicalInverse b m i ∈ Set.Ico ((k : ℝ) / (b : ℝ) ^ ℓ) (((k + 1 : ℕ) : ℝ) / (b : ℝ) ^ ℓ) ↔
      ∀ a < ℓ, digit b i a = digit b k (ℓ - 1 - a) := by
  rw [mem_cell_iff_realDigit_eq hb hk (radicalInverse_mem_Ico hb m i)]
  refine forall₂_congr fun a ha ↦ ?_
  rw [realDigit_radicalInverse hb m i a, ite_eq_left_iff.2 (fun hn ↦ absurd (ha.trans_le hℓ) hn)]

/-- Modular integer characterization of `radicalInverse b m i ∈ [k / b ^ ℓ, (k + 1) / b ^ ℓ)`
for `ℓ ≤ m` and `k < b ^ ℓ`. -/
lemma radicalInverse_mem_cell_iff_mod {b m ℓ k i : ℕ} (hb : 1 < b) (hℓ : ℓ ≤ m) (hk : k < b ^ ℓ) :
    radicalInverse b m i ∈ Set.Ico ((k : ℝ) / (b : ℝ) ^ ℓ) (((k + 1 : ℕ) : ℝ) / (b : ℝ) ^ ℓ) ↔
      i % b ^ ℓ = ∑ a ∈ Finset.range ℓ, digit b k (ℓ - 1 - a) * b ^ a := by
  have hbpos : 0 < b := by omega
  let r₀ := ∑ a ∈ Finset.range ℓ, digit b k (ℓ - 1 - a) * b ^ a
  have hr₀_lt : r₀ < b ^ ℓ :=
    sum_lt_pow_of_digits_lt hbpos fun a _ ↦ digit_lt hbpos k _
  have hr₀_dig : ∀ a < ℓ, digit b r₀ a = digit b k (ℓ - 1 - a) := fun a ha ↦
    digit_sum_mul_pow hbpos (fun j _ ↦ digit_lt hbpos k _) ha
  rw [radicalInverse_mem_cell_iff hb hℓ hk]
  constructor
  · intro hdig
    refine nat_eq_of_digit_eq hb fun a ↦ ?_
    by_cases ha : a < ℓ
    · rw [digit_mod_pow hbpos ha, hdig a ha, hr₀_dig a ha]
    · push Not at ha
      have hbpow : b ^ ℓ ≤ b ^ a := Nat.pow_le_pow_right hbpos ha
      rw [digit_eq_zero_of_lt ((Nat.mod_lt i (pow_pos hbpos ℓ)).trans_le hbpow),
        digit_eq_zero_of_lt (hr₀_lt.trans_le hbpow)]
  · intro hmod a ha
    rw [← digit_mod_pow hbpos ha, hmod, hr₀_dig a ha]

/-- The 1D base-`b` van der Corput point set `P_i = (Φ_{b, m}(i))` for `i < b ^ m`. -/
noncomputable def vanDerCorput1D (b m : ℕ) : Fin (b ^ m) → Fin 1 → ℝ :=
  fun i _ ↦ radicalInverse b m i.val

lemma vanDerCorput1D_def (b m : ℕ) :
    vanDerCorput1D b m = fun i _ ↦ radicalInverse b m i.val := rfl

@[simp, grind =]
lemma vanDerCorput1D_apply (b m : ℕ) (i : Fin (b ^ m)) (j : Fin 1) :
    vanDerCorput1D b m i j = radicalInverse b m i.val := rfl

/-- The 1D van der Corput point set is a `(0, m, 1)`-net in any base `b > 1`. -/
theorem isTMSNet_vanDerCorput1D :
    ∀ {b : ℕ}, 1 < b → ∀ m : ℕ, IsTMSNet b 0 m 1 (vanDerCorput1D b m) := by
  intro b hb m
  classical
  rw [isTMSNet_iff]
  refine ⟨le_rfl, Nat.zero_le m, ?_, ?_⟩
  · intro i
    rw [halfOpenUnitCube_def, Set.mem_pi]
    intro j _
    exact radicalInverse_mem_Ico hb m i.val
  · intro k ℓ hk hℓ
    simp only [Fin.sum_univ_one, Nat.sub_zero] at hℓ
    have hℓ0 : ℓ 0 = m := hℓ
    have hk0 : k 0 < b ^ m := hℓ0 ▸ hk 0
    have hbpos : 0 < b := by omega
    let c := ∑ a ∈ Finset.range m, digit b (k 0) (m - 1 - a) * b ^ a
    have hc_lt : c < b ^ m :=
      sum_lt_pow_of_digits_lt hbpos fun a _ ↦ digit_lt hbpos (k 0) _
    have hfilt : (Finset.univ.filter fun i : Fin (b ^ m) ↦
        vanDerCorput1D b m i ∈ elemInterval b 1 k ℓ) = {⟨c, hc_lt⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        mem_elemInterval, Set.mem_Ico, Fin.forall_fin_one, vanDerCorput1D_apply, hℓ0, Fin.ext_iff]
      have hrw := radicalInverse_mem_cell_iff_mod hb le_rfl hk0 (i := i.val)
      push_cast at hrw
      rw [Set.mem_Ico] at hrw
      rw [hrw, Nat.mod_eq_of_lt i.isLt]
    rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilt, Finset.card_singleton, pow_zero]

/-- The 2D base-`b` Hammersley point set `P_i = (i / b ^ m, Φ_{b, m}(i))` for `i < b ^ m`. -/
noncomputable def hammersley2D (b m : ℕ) : Fin (b ^ m) → Fin 2 → ℝ :=
  fun i j ↦ if j = 0 then (i.val : ℝ) / (b : ℝ) ^ m else radicalInverse b m i.val

lemma hammersley2D_def (b m : ℕ) :
    hammersley2D b m =
      fun i j ↦ if j = 0 then (i.val : ℝ) / (b : ℝ) ^ m else radicalInverse b m i.val := rfl

@[simp, grind =]
lemma hammersley2D_apply_zero (b m : ℕ) (i : Fin (b ^ m)) :
    hammersley2D b m i 0 = (i.val : ℝ) / (b : ℝ) ^ m := rfl

@[simp, grind =]
lemma hammersley2D_apply_one (b m : ℕ) (i : Fin (b ^ m)) :
    hammersley2D b m i 1 = radicalInverse b m i.val := rfl

/-- The 2D Hammersley point set is a `(0, m, 2)`-net in any base `b > 1`. -/
theorem isTMSNet_hammersley2D :
    ∀ {b : ℕ}, 1 < b → ∀ m : ℕ, IsTMSNet b 0 m 2 (hammersley2D b m) := by
  intro b hb m
  classical
  have hbpos : 0 < b := by omega
  rw [isTMSNet_iff]
  refine ⟨by decide, Nat.zero_le m, ?_, ?_⟩
  · intro i
    rw [halfOpenUnitCube_def, Set.mem_pi]
    intro j _
    fin_cases j
    · change (i.val : ℝ) / (b : ℝ) ^ m ∈ Set.Ico 0 1
      have hbm : (0 : ℝ) < (b : ℝ) ^ m := by positivity
      exact ⟨by positivity, (div_lt_one hbm).2 (by exact_mod_cast i.isLt)⟩
    · change radicalInverse b m i.val ∈ Set.Ico 0 1
      exact radicalInverse_mem_Ico hb m i.val
  · intro k ℓ hk hℓ
    simp only [Fin.sum_univ_two, Nat.sub_zero] at hℓ
    have hℓ1_le : ℓ 1 ≤ m := by omega
    have hk0 : k 0 < b ^ ℓ 0 := hk 0
    have hk1 : k 1 < b ^ ℓ 1 := hk 1
    let r₀ := ∑ a ∈ Finset.range (ℓ 1), digit b (k 1) (ℓ 1 - 1 - a) * b ^ a
    have hr₀_lt : r₀ < b ^ ℓ 1 :=
      sum_lt_pow_of_digits_lt hbpos fun a _ ↦ digit_lt hbpos (k 1) _
    have hc_lt : k 0 * b ^ ℓ 1 + r₀ < b ^ m := by
      calc k 0 * b ^ ℓ 1 + r₀ < (k 0 + 1) * b ^ ℓ 1 := by nlinarith
        _ ≤ b ^ ℓ 0 * b ^ ℓ 1 := Nat.mul_le_mul_right _ hk0
        _ = b ^ m := by rw [← pow_add, hℓ]
    have hfilt : (Finset.univ.filter fun i : Fin (b ^ m) ↦
        hammersley2D b m i ∈ elemInterval b 2 k ℓ) = {⟨k 0 * b ^ ℓ 1 + r₀, hc_lt⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        mem_elemInterval, Set.mem_Ico, Fin.forall_fin_two, hammersley2D_apply_zero,
        hammersley2D_apply_one, Fin.ext_iff]
      have hfst : ((k 0 : ℝ) / (b : ℝ) ^ (ℓ 0) ≤ (i.val : ℝ) / (b : ℝ) ^ m ∧
          (i.val : ℝ) / (b : ℝ) ^ m < ((k 0 + 1 : ℕ) : ℝ) / (b : ℝ) ^ (ℓ 0)) ↔
            i.val / b ^ ℓ 1 = k 0 := by
        have hbm : (0 : ℝ) < (b : ℝ) ^ m := by positivity
        have hbl0 : (0 : ℝ) < (b : ℝ) ^ (ℓ 0) := by positivity
        have hpowR : (b : ℝ) ^ m = (b : ℝ) ^ (ℓ 0) * (b : ℝ) ^ (ℓ 1) := by
          rw [← hℓ, pow_add]
        have hle_iff : (k 0 : ℝ) / (b : ℝ) ^ (ℓ 0) ≤ (i.val : ℝ) / (b : ℝ) ^ m ↔
            k 0 * b ^ ℓ 1 ≤ i.val := by
          rw [div_le_div_iff₀ hbl0 hbm, hpowR]
          have h1 : (k 0 : ℝ) * ((b : ℝ) ^ (ℓ 0) * (b : ℝ) ^ (ℓ 1)) =
              ((k 0 * b ^ ℓ 1 : ℕ) : ℝ) * (b : ℝ) ^ (ℓ 0) := by push_cast; ring
          rw [h1, mul_le_mul_iff_left₀ hbl0]
          exact_mod_cast Iff.rfl
        have hlt_iff : (i.val : ℝ) / (b : ℝ) ^ m < ((k 0 + 1 : ℕ) : ℝ) / (b : ℝ) ^ (ℓ 0) ↔
            i.val < (k 0 + 1) * b ^ ℓ 1 := by
          rw [div_lt_div_iff₀ hbm hbl0, hpowR]
          have h1 : ((k 0 + 1 : ℕ) : ℝ) * ((b : ℝ) ^ (ℓ 0) * (b : ℝ) ^ (ℓ 1)) =
              (((k 0 + 1) * b ^ ℓ 1 : ℕ) : ℝ) * (b : ℝ) ^ (ℓ 0) := by push_cast; ring
          rw [h1, mul_lt_mul_iff_left₀ hbl0]
          exact_mod_cast Iff.rfl
        rw [hle_iff, hlt_iff]
        have hbl1 : 0 < b ^ ℓ 1 := pow_pos hbpos (ℓ 1)
        constructor
        · intro ⟨hlo, hhi⟩
          exact Nat.div_eq_of_lt_le hlo hhi
        · intro hdiv
          rw [← hdiv]
          exact ⟨Nat.div_mul_le_self i.val (b ^ ℓ 1),
            by simpa [mul_comm, Nat.succ_mul] using Nat.lt_mul_div_succ i.val hbl1⟩
      have hsnd : radicalInverse b m i.val ∈
          Set.Ico ((k 1 : ℝ) / (b : ℝ) ^ (ℓ 1)) (((k 1 + 1 : ℕ) : ℝ) / (b : ℝ) ^ (ℓ 1)) ↔
            i.val % b ^ ℓ 1 = r₀ :=
        radicalInverse_mem_cell_iff_mod hb hℓ1_le hk1
      change ((k 0 : ℝ) / (b : ℝ) ^ (ℓ 0) ≤ (i.val : ℝ) / (b : ℝ) ^ m ∧
          (i.val : ℝ) / (b : ℝ) ^ m < ((k 0 : ℝ) + 1) / (b : ℝ) ^ (ℓ 0)) ∧
          radicalInverse b m i.val ∈
            Set.Ico ((k 1 : ℝ) / (b : ℝ) ^ (ℓ 1)) (((k 1 : ℝ) + 1) / (b : ℝ) ^ (ℓ 1)) ↔
          i.val = k 0 * b ^ ℓ 1 + r₀
      push_cast at hfst hsnd
      rw [hfst, hsnd]
      constructor
      · intro ⟨hdiv, hmod⟩
        rw [← Nat.div_add_mod i.val (b ^ ℓ 1), hdiv, hmod, mul_comm]
      · intro hi
        rw [hi]
        have hbl1 : 0 < b ^ ℓ 1 := pow_pos hbpos (ℓ 1)
        constructor
        · rw [mul_comm (k 0), Nat.mul_add_div hbl1, Nat.div_eq_of_lt hr₀_lt, add_zero]
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₀_lt]
    rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilt, Finset.card_singleton, pow_zero]

/-- The minimum quality parameter of the 2D Hammersley point set is `0`. -/
lemma minQualityParam_hammersley2D {b : ℕ} (hb : 1 < b) (m : ℕ) :
    minQualityParam b m 2 (hammersley2D b m) = 0 :=
  minQualityParam_eq_zero (isTMSNet_hammersley2D hb m)

/-- Negative sharpness witness: for `1 < b`, `0 < s`, and `t < m`, the constant-zero point set is
not a `(t, m, s)`-net. -/
theorem not_isTMSNet_constZero {b t m s : ℕ} (hb : 1 < b) (hs : 0 < s) (htm : t < m) :
    ¬ IsTMSNet b t m s (fun (_ : Fin (b ^ m)) (_ : Fin s) ↦ (0 : ℝ)) := by
  classical
  intro h
  let j₀ : Fin s := ⟨0, hs⟩
  let ℓ : Fin s → ℕ := fun j ↦ if j = j₀ then m - t else 0
  let k : Fin s → ℕ := fun _ ↦ 0
  have hℓ : (∑ j, ℓ j) = m - t := by
    simp [ℓ]
  have hk : ∀ j, k j < b ^ ℓ j := fun j ↦ pow_pos (by omega) _
  have hfilt : (Finset.univ.filter fun i : Fin (b ^ m) ↦
      (fun _ : Fin s ↦ (0 : ℝ)) ∈ elemInterval b s k ℓ) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro i _
    rw [mem_elemInterval]
    intro j
    have hbp : (0 : ℝ) < (b : ℝ) ^ (ℓ j) := by
      have : 0 < b := by omega
      positivity
    simp [k, hbp]
  have hcard := h.card_elemInterval_eq hk hℓ
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hcard
  have hlt : b ^ t < b ^ m := Nat.pow_lt_pow_right hb htm
  omega

end QMC
