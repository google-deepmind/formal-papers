module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.PlanarDiscrepancy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Dimension and Weighted Faure--Kritzer Star Discrepancy Bounds

This module proves the explicit Faure--Kritzer (`FK13`) star discrepancy bounds for `(t, m, s)`-nets
in base `b`: the 1D bound `b^t` (`QMC.linfStarDiscrepancy_le_of_isTMSNet_one`), the general
`d`-dimensional bound (`QMC.linfStarDiscrepancy_le_fk13` and `QMC.linfStarDiscrepancy_le_fk13_le_m`)
for `2 ≤ d` by induction on `d` and `m - t`, the weighted star discrepancy corollaries
(`QMC.weightedStarDiscrepancy_le_fk13_proj` and `QMC.weightedStarDiscrepancy_le_fk13`), and a
concrete bound on `digitalNetZMod2WitnessMatrices`.

## Main declarations

- `QMC.linfStarDiscrepancy_le_of_isTMSNet_one`: 1D discrepancy bound `b^t`.
- `QMC.linfStarDiscrepancy_le_fk13`, `QMC.linfStarDiscrepancy_le_fk13_le_m`:
  general `d`-dimensional (`2 ≤ d`) Faure--Kritzer discrepancy bounds.
- `QMC.weightedStarDiscrepancy_le_fk13_proj`, `QMC.weightedStarDiscrepancy_le_fk13`:
  weighted star discrepancy bounds for `(t, m, s)`-nets and projected `t`-value families.
- `QMC.digitalNet_zmod2_linfStarDiscrepancy_le`: concrete discrepancy bound `≤ 19 / 6` on the
  `(0, 2, 2)`-net `digitalNetZMod2WitnessMatrices`.

## References

* Vishnupriya Anupindi, Peter Kritzer, *Reduced digital nets*, arXiv:2501.13659 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace QMC

/-! ### 1. One-dimensional discrepancy bound -/

/-- 1D Faure--Kritzer bound: any `(t, m, 1)`-net in base `b > 1` has unnormalized star
discrepancy at most `b^t`. -/
theorem linfStarDiscrepancy_le_of_isTMSNet_one {b t m : ℕ} {P : Fin (b ^ m) → Fin 1 → ℝ}
    (hb : 1 < b) (ht : t ≤ m) (hP : IsTMSNet b t m 1 P) :
    NumberTheory.Discrepancy.linfStarDiscrepancy P ≤ (b : ℝ) ^ t := by
  rw [NumberTheory.Discrepancy.linfStarDiscrepancy_def]
  have hne : (Set.Icc (0 : Fin 1 → ℝ) 1).Nonempty := ⟨1, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy0 : 0 ≤ y 0 := hy.1 0
  have hy1 : y 0 ≤ 1 := hy.2 0
  have hbpos : (0 : ℝ) < b := by positivity
  by_cases hfull : y 0 = 1
  · have hall : ∀ k : Fin (b ^ m), P k ∈ NumberTheory.Discrepancy.axisBox 0 y := by
      intro k
      rw [NumberTheory.Discrepancy.mem_axisBox]
      intro i
      rw [Fin.eq_zero i]
      have hk := hP.mem_halfOpenUnitCube k
      rw [halfOpenUnitCube_def, Set.mem_pi] at hk
      simpa [Pi.zero_apply, Set.mem_Ico, hfull] using hk 0 (Set.mem_univ _)
    have hpc : NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 y) =
        b ^ m := by
      classical
      rw [NumberTheory.Discrepancy.pointCount_eq_card_filter,
        Finset.filter_true_of_mem fun k _ ↦ hall k, Finset.card_fin]
    have hvol : MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 y) = 1 := by
      rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ hy.1 i), Fin.prod_univ_one,
        hfull]
    dsimp only
    rw [NumberTheory.Discrepancy.localDiscrepancy_def, hpc, hvol, mul_one, sub_self, abs_zero]
    positivity
  · have hylt : y 0 < 1 := lt_of_le_of_ne hy1 hfull
    let n := m - t
    have hbnpos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
    let a := Nat.floor (y 0 * (b : ℝ) ^ n)
    have ha_lt : a < b ^ n := by
      rw [Nat.floor_lt (mul_nonneg hy0 hbnpos.le)]
      exact_mod_cast (mul_lt_of_lt_one_left hbnpos hylt)
    have ha_le_y : (a : ℝ) / (b : ℝ) ^ n ≤ y 0 :=
      (div_le_iff₀ hbnpos).2 (Nat.floor_le (mul_nonneg hy0 hbnpos.le))
    have hy_lt_a1 : y 0 < ((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ n :=
      (lt_div_iff₀ hbnpos).2 (by push_cast; exact Nat.lt_floor_add_one _)
    let yL : Fin 1 → ℝ := Function.update (fun _ ↦ (1 : ℝ)) 0 ((a : ℝ) / (b : ℝ) ^ n)
    let yR : Fin 1 → ℝ := Function.update (fun _ ↦ (1 : ℝ)) 0 (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ n)
    have hsubL : NumberTheory.Discrepancy.axisBox 0 yL ⊆ NumberTheory.Discrepancy.axisBox 0 y := by
      intro z hz
      rw [NumberTheory.Discrepancy.mem_axisBox] at hz ⊢
      intro i
      rw [Fin.eq_zero i]
      have hzi := hz 0
      simp only [yL, Function.update_self, Pi.zero_apply, Set.mem_Ico] at hzi ⊢
      exact ⟨hzi.1, hzi.2.trans_le ha_le_y⟩
    have hsubR : NumberTheory.Discrepancy.axisBox 0 y ⊆ NumberTheory.Discrepancy.axisBox 0 yR := by
      intro z hz
      rw [NumberTheory.Discrepancy.mem_axisBox] at hz ⊢
      intro i
      rw [Fin.eq_zero i]
      have hzi := hz 0
      simp only [yR, Function.update_self, Pi.zero_apply, Set.mem_Ico] at hzi ⊢
      exact ⟨hzi.1, hzi.2.trans hy_lt_a1⟩
    have hpcL : NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 yL) =
        a * b ^ t := by
      have h := pointCount_axisBox_update_one hb hP 0 (le_rfl : m - t ≤ m - t) ha_lt.le
      rwa [show m - (m - t) = t by omega] at h
    have hpcR : NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 yR) =
        (a + 1) * b ^ t := by
      have h := pointCount_axisBox_update_one hb hP 0 (le_rfl : m - t ≤ m - t) ha_lt
      rwa [show m - (m - t) = t by omega] at h
    have hpc_ge : (a : ℝ) * (b : ℝ) ^ t ≤
        (NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 y) : ℝ) := by
      exact_mod_cast hpcL ▸ pointCount_mono P hsubL
    have hpc_le :
        (NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 y) : ℝ) ≤
          ((a : ℝ) + 1) * (b : ℝ) ^ t := by
      exact_mod_cast hpcR ▸ pointCount_mono P hsubR
    have hvol : MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 y) = y 0 := by
      rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ hy.1 i), Fin.prod_univ_one]
    have hbm : ((b ^ m : ℕ) : ℝ) = (b : ℝ) ^ t * (b : ℝ) ^ n := by
      push_cast; rw [← pow_add, show t + n = m by omega]
    have hvolL : (a : ℝ) * (b : ℝ) ^ t ≤ ((b ^ m : ℕ) : ℝ) * y 0 := by
      rw [hbm]
      calc (a : ℝ) * (b : ℝ) ^ t = (b : ℝ) ^ t * (b : ℝ) ^ n * ((a : ℝ) / (b : ℝ) ^ n) := by
            field_simp
        _ ≤ (b : ℝ) ^ t * (b : ℝ) ^ n * y 0 := by gcongr
    have hvolR : ((b ^ m : ℕ) : ℝ) * y 0 ≤ ((a : ℝ) + 1) * (b : ℝ) ^ t := by
      rw [hbm]
      calc (b : ℝ) ^ t * (b : ℝ) ^ n * y 0
          ≤ (b : ℝ) ^ t * (b : ℝ) ^ n * (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ n) := by gcongr
        _ = ((a : ℝ) + 1) * (b : ℝ) ^ t := by push_cast; field_simp
    dsimp only
    rw [NumberTheory.Discrepancy.localDiscrepancy_def, hvol]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### 2. Inductive Faure--Kritzer bound for arbitrary dimension `d ≥ 2` -/

private lemma isTMSNet_comp_succAbove {b t m d : ℕ} (hd : 1 ≤ d) {Q : Fin (b ^ m) → Fin (d + 1) → ℝ}
    (hQ : IsTMSNet b t m (d + 1) Q) (i₀ : Fin (d + 1)) :
    IsTMSNet b t m d (fun k i ↦ Q k (i₀.succAbove i)) := by
  classical
  have hmem : ∀ k, (fun i ↦ Q k (i₀.succAbove i)) ∈ halfOpenUnitCube d := fun k ↦ by
    rw [halfOpenUnitCube_def, Set.mem_pi]
    intro i _
    have hk := hQ.mem_halfOpenUnitCube k
    rw [halfOpenUnitCube_def, Set.mem_pi] at hk
    exact hk (i₀.succAbove i) (Set.mem_univ _)
  refine (isTMSNet_iff b t m d _).2 ⟨hd, hQ.le, hmem, fun a d' ha hd' ↦ ?_⟩
  let a' : Fin (d + 1) → ℕ := i₀.insertNth 0 a
  let d'' : Fin (d + 1) → ℕ := i₀.insertNth 0 d'
  have ha'' : ∀ j, a' j < b ^ d'' j :=
    (Fin.forall_iff_succAbove i₀).2 ⟨by simp [a', d''], fun j ↦ by simpa [a', d''] using ha j⟩
  have hd'' : ∑ j : Fin (d + 1), d'' j = m - t := by
    rw [Fin.sum_univ_succAbove _ i₀]
    simpa [d''] using hd'
  have hfilt :
      Finset.univ.filter (fun k : Fin (b ^ m) ↦
          (fun i ↦ Q k (i₀.succAbove i)) ∈ elemInterval b d a d') =
        Finset.univ.filter (fun k : Fin (b ^ m) ↦ Q k ∈ elemInterval b (d + 1) a' d'') := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_elemInterval, Set.mem_Ico]
    rw [Fin.forall_iff_succAbove i₀ (P := fun j ↦
      ↑(a' j) / ↑b ^ d'' j ≤ Q k j ∧ Q k j < (↑(a' j) + 1) / ↑b ^ d'' j)]
    have hki0 : ↑(a' i₀) / ↑b ^ d'' i₀ ≤ Q k i₀ ∧ Q k i₀ < (↑(a' i₀) + 1) / ↑b ^ d'' i₀ := by
      have hk := hQ.mem_halfOpenUnitCube k
      rw [halfOpenUnitCube_def, Set.mem_pi] at hk
      simpa [a', d''] using Set.mem_Ico.1 (hk i₀ (Set.mem_univ i₀))
    constructor
    · intro h
      exact ⟨hki0, fun j ↦ by simpa [a', d''] using h j⟩
    · intro h j
      simpa [a', d''] using h.2 j
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilt,
    ← NumberTheory.Discrepancy.pointCount_eq_card_filter]
  exact hQ.pointCount_elemInterval ha'' hd''

private lemma abs_localDiscrepancy_update_one_le {b t m d : ℕ} (hd : 2 ≤ d) (ht : t ≤ m)
    {Q : Fin (b ^ m) → Fin (d + 1) → ℝ} (hQ : IsTMSNet b t m (d + 1) Q) (i₀ : Fin (d + 1))
    (ih : ∀ {t' m' : ℕ} {R : Fin (b ^ m') → Fin d → ℝ}, t' ≤ m' → IsTMSNet b t' m' d R →
      NumberTheory.Discrepancy.linfStarDiscrepancy R ≤ (b : ℝ) ^ t' * fkBound b d (m' - t'))
    {y : Fin (d + 1) → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    |NumberTheory.Discrepancy.localDiscrepancy Q
        (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1))| ≤
      (b : ℝ) ^ t * fkBound b d (m - t) := by
  classical
  let R : Fin (b ^ m) → Fin d → ℝ := fun k i ↦ Q k (i₀.succAbove i)
  let y' : Fin d → ℝ := fun i ↦ y (i₀.succAbove i)
  have hy' : y' ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i ↦ (hy (i₀.succAbove i)).1, fun i ↦ (hy (i₀.succAbove i)).2⟩
  have hR : IsTMSNet b t m d R := isTMSNet_comp_succAbove (by omega : 1 ≤ d) hQ i₀
  have hfilt :
      Finset.univ.filter (fun k : Fin (b ^ m) ↦
          Q k ∈ NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) =
        Finset.univ.filter (fun k : Fin (b ^ m) ↦
          R k ∈ NumberTheory.Discrepancy.axisBox 0 y') := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, NumberTheory.Discrepancy.mem_axisBox,
      Pi.zero_apply, Set.mem_Ico]
    rw [Fin.forall_iff_succAbove i₀ (P := fun i ↦
      0 ≤ Q k i ∧ Q k i < Function.update y i₀ 1 i)]
    have hk := hQ.mem_halfOpenUnitCube k
    rw [halfOpenUnitCube_def, Set.mem_pi] at hk
    have hki0 : 0 ≤ Q k i₀ ∧ Q k i₀ < Function.update y i₀ 1 i₀ := by
      simpa using Set.mem_Ico.1 (hk i₀ (Set.mem_univ i₀))
    constructor
    · intro h j
      have hj := h.2 j
      rwa [Function.update_of_ne (Fin.succAbove_ne i₀ j)] at hj
    · intro h
      refine ⟨hki0, fun j ↦ ?_⟩
      rw [Function.update_of_ne (Fin.succAbove_ne i₀ j)]
      exact h j
  have hvol :
      MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) =
        MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 y') := by
    rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ by
        by_cases hi : i = i₀ <;> simp [hi, (hy i).1]),
      NumberTheory.Discrepancy.volume_real_axisBox_zero (fun j ↦ (hy _).1),
      Fin.prod_univ_succAbove _ i₀, Function.update_self, one_mul]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [Fin.succAbove_ne i₀ j]
  have hloc :
      NumberTheory.Discrepancy.localDiscrepancy Q
          (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) =
        NumberTheory.Discrepancy.localDiscrepancy R (NumberTheory.Discrepancy.axisBox 0 y') := by
    rw [NumberTheory.Discrepancy.localDiscrepancy_def,
      NumberTheory.Discrepancy.localDiscrepancy_def,
      NumberTheory.Discrepancy.pointCount_eq_card_filter,
      NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilt, hvol]
  rw [hloc]
  exact (NumberTheory.Discrepancy.abs_localDiscrepancy_le_linfStarDiscrepancy R hy').trans
    (ih ht hR)

private lemma localDiscrepancy_add_comp_le {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d)
    (ih : ∀ {t' m' : ℕ} {R : Fin (b ^ m') → Fin d → ℝ}, t' ≤ m' → IsTMSNet b t' m' d R →
      NumberTheory.Discrepancy.linfStarDiscrepancy R ≤ (b : ℝ) ^ t' * fkBound b d (m' - t'))
    (t : ℕ) (i₀ : Fin (d + 1)) :
    ∀ n m : ℕ, t ≤ m → m - t = n →
      ∀ (P : Fin (b ^ m) → Fin (d + 1) → ℝ), IsTMSNet b t m (d + 1) P →
        ∀ y : Fin (d + 1) → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → y i₀ < 1 →
          |NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y)| +
            |NumberTheory.Discrepancy.localDiscrepancy P
                (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) -
              NumberTheory.Discrepancy.localDiscrepancy P
                (NumberTheory.Discrepancy.axisBox 0 y)| ≤
            (b : ℝ) ^ t * (((b : ℝ) - 1) * (∑ u ∈ Finset.range n, fkBound b d u) + 2) := by
  intro n
  induction n with
  | zero =>
    intro m ht hmn P hP y hy _
    have htm_eq : t = m := by omega
    subst htm_eq
    have hsub : NumberTheory.Discrepancy.axisBox 0 y ⊆
        NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1) := by
      intro z hz
      rw [NumberTheory.Discrepancy.mem_axisBox] at hz ⊢
      intro i
      have hzi := hz i
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self, Pi.zero_apply, Set.mem_Ico] at hzi ⊢
        exact ⟨hzi.1, hzi.2.trans_le (hy i).2⟩
      · simpa [Function.update_of_ne hi] using hzi
    have hvol_y_le : MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 y) ≤ 1 := by
      rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ (hy i).1)]
      exact Finset.prod_le_one₀ (fun i _ ↦ (hy i).1) (fun i _ ↦ (hy i).2)
    have hD : |NumberTheory.Discrepancy.localDiscrepancy P
        (NumberTheory.Discrepancy.axisBox 0 y)| ≤ (b : ℝ) ^ t := by
      simpa using NumberTheory.Discrepancy.abs_localDiscrepancy_le P hvol_y_le
    have hpc_le :
        (NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 y) : ℝ) ≤
        (NumberTheory.Discrepancy.pointCount P
          (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) : ℝ) := by
      exact_mod_cast pointCount_mono P hsub
    have hpc_top : (NumberTheory.Discrepancy.pointCount P
        (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) : ℝ) ≤ (b : ℝ) ^ t := by
      exact_mod_cast NumberTheory.Discrepancy.pointCount_le P _
    have hvol_le :
        MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 y) ≤
          MeasureTheory.volume.real
            (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) := by
      rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ (hy i).1),
        NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ by
          by_cases hi : i = i₀ <;> simp [hi, (hy i).1])]
      have h0 : ∀ i ∈ Finset.univ, 0 ≤ y i := fun i _ ↦ (hy i).1
      have hle : ∀ i ∈ Finset.univ, y i ≤ Function.update y i₀ 1 i := fun i _ ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [(hy i).2]
        · simp [hi]
      have hprod_le : ∀ s : Finset (Fin (d + 1)),
          ∏ i ∈ s, y i ≤ ∏ i ∈ s, Function.update y i₀ 1 i := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hle a (Finset.mem_univ a)) ih
            (Finset.prod_nonneg fun i _ ↦ (hy i).1)
            (le_trans (hy a).1 (hle a (Finset.mem_univ a)))
      exact hprod_le Finset.univ
    have hvol_top :
        MeasureTheory.volume.real
            (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) ≤ 1 := by
      rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ by
          by_cases hi : i = i₀ <;> simp [hi, (hy i).1])]
      refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_) <;>
        · by_cases hi : i = i₀ <;> simp [hi, (hy i).1, (hy i).2]
    have hvol_nonneg : 0 ≤ MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 y) :=
      MeasureTheory.measureReal_nonneg
    have hbt_nonneg : (0 : ℝ) ≤ (b : ℝ) ^ t := by positivity
    have hbt_cast : ((b ^ t : ℕ) : ℝ) = (b : ℝ) ^ t := by push_cast; rfl
    have hR : |NumberTheory.Discrepancy.localDiscrepancy P
          (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) -
        NumberTheory.Discrepancy.localDiscrepancy P
          (NumberTheory.Discrepancy.axisBox 0 y)| ≤ (b : ℝ) ^ t := by
      rw [NumberTheory.Discrepancy.localDiscrepancy_def,
        NumberTheory.Discrepancy.localDiscrepancy_def, hbt_cast, abs_le]
      constructor <;> nlinarith only [hpc_le, hpc_top, hvol_le, hvol_top, hvol_nonneg, hbt_nonneg]
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
    linarith
  | succ n ihn =>
    intro m ht hmn P hP y hy hy0
    have htm : t < m := by omega
    have hb1 : 1 < b := by omega
    have hbpos : (0 : ℝ) < b := by positivity
    let u := Nat.floor (y i₀ * (b : ℝ))
    have hu_lt : u < b := by
      rw [Nat.floor_lt (mul_nonneg (hy i₀).1 hbpos.le)]
      exact_mod_cast mul_lt_of_lt_one_left hbpos hy0
    let yFull := Function.update y i₀ 1
    let yRem := Function.update y i₀ (y i₀ * (b : ℝ) - (u : ℝ))
    have hyRem : ∀ i, 0 ≤ yRem i ∧ yRem i ≤ 1 := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        simp only [yRem, Function.update_self]
        have hlo : (u : ℝ) ≤ y i * (b : ℝ) := Nat.floor_le (mul_nonneg (hy i).1 hbpos.le)
        have hhi : y i * (b : ℝ) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
        exact ⟨by linarith, by linarith⟩
      · simp [yRem, hi, hy i]
    have hyRem0 : yRem i₀ < 1 := by
      simp only [yRem, Function.update_self]
      have hhi : y i₀ * (b : ℝ) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hyRem_upd : Function.update yRem i₀ 1 = yFull := by
      ext i; by_cases hi : i = i₀ <;> simp [yRem, yFull, hi]
    have hdecomp := localDiscrepancy_strip_decomp hb1 htm hP i₀ hy hy0
    have hfull := localDiscrepancy_strip_full_decomp hb1 htm hP i₀
      (y := yFull) (Function.update_self i₀ 1 y)
    let f : ℕ → ℝ := fun r ↦ NumberTheory.Discrepancy.localDiscrepancy
      (stripNet hb1 htm hP i₀ r) (NumberTheory.Discrepancy.axisBox 0 yFull)
    have hsplit_b : ∑ r ∈ Finset.range b, f r =
        (∑ r ∈ Finset.range u, f r) + f u + ∑ r ∈ Finset.Ico (u + 1) b, f r := by
      have h1 : Finset.range b = Finset.range (u + 1) ∪ Finset.Ico (u + 1) b := by
        ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (u + 1)) (Finset.Ico (u + 1) b) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2
        omega
      rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
    have hR_eq :
        NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 yFull) -
        NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y) =
        (f u - NumberTheory.Discrepancy.localDiscrepancy (stripNet hb1 htm hP i₀ u)
          (NumberTheory.Discrepancy.axisBox 0 yRem)) + ∑ r ∈ Finset.Ico (u + 1) b, f r := by
      rw [hfull, hsplit_b]
      dsimp only [yFull, f] at hdecomp ⊢
      linarith [hdecomp]
    have hD_bound :
        |NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y)| ≤
          (∑ r ∈ Finset.range u, |f r|) +
            |NumberTheory.Discrepancy.localDiscrepancy (stripNet hb1 htm hP i₀ u)
              (NumberTheory.Discrepancy.axisBox 0 yRem)| := by
      have hdec :
          NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y) =
          (∑ r ∈ Finset.range u, f r) +
            NumberTheory.Discrepancy.localDiscrepancy (stripNet hb1 htm hP i₀ u)
              (NumberTheory.Discrepancy.axisBox 0 yRem) := hdecomp
      rw [hdec]
      exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    have hR_bound :
        |NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 yFull) -
            NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y)| ≤
          |f u - NumberTheory.Discrepancy.localDiscrepancy (stripNet hb1 htm hP i₀ u)
              (NumberTheory.Discrepancy.axisBox 0 yRem)| +
            ∑ r ∈ Finset.Ico (u + 1) b, |f r| := by
      rw [hR_eq]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    have hf_le : ∀ r < b, |f r| ≤ (b : ℝ) ^ t * fkBound b d n := fun r hr ↦ by
      have hnet := stripNet_isTMSNet hb1 htm hP i₀ hr
      have hbd := abs_localDiscrepancy_update_one_le hd (by omega : t ≤ m - 1) hnet i₀ ih hy
      rwa [show m - 1 - t = n by omega] at hbd
    have hsum1 : ∑ r ∈ Finset.range u, |f r| ≤ (u : ℝ) * ((b : ℝ) ^ t * fkBound b d n) := by
      calc ∑ r ∈ Finset.range u, |f r|
          ≤ ∑ _r ∈ Finset.range u, (b : ℝ) ^ t * fkBound b d n :=
            Finset.sum_le_sum fun r hr ↦ hf_le r ((Finset.mem_range.1 hr).trans hu_lt)
        _ = (u : ℝ) * ((b : ℝ) ^ t * fkBound b d n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum2 : ∑ r ∈ Finset.Ico (u + 1) b, |f r| ≤
        ((b - (u + 1) : ℕ) : ℝ) * ((b : ℝ) ^ t * fkBound b d n) := by
      calc ∑ r ∈ Finset.Ico (u + 1) b, |f r|
          ≤ ∑ _r ∈ Finset.Ico (u + 1) b, (b : ℝ) ^ t * fkBound b d n :=
            Finset.sum_le_sum fun r hr ↦ hf_le r (Finset.mem_Ico.1 hr).2
        _ = ((b - (u + 1) : ℕ) : ℝ) * ((b : ℝ) ^ t * fkBound b d n) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsums : (∑ r ∈ Finset.range u, |f r|) + (∑ r ∈ Finset.Ico (u + 1) b, |f r|) ≤
        (b : ℝ) ^ t * (((b : ℝ) - 1) * fkBound b d n) := by
      have hu_add : (u : ℝ) + ((b - (u + 1) : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : u + 1 ≤ b), Nat.cast_add, Nat.cast_one]
        ring
      calc (∑ r ∈ Finset.range u, |f r|) + (∑ r ∈ Finset.Ico (u + 1) b, |f r|)
          ≤ ((u : ℝ) + ((b - (u + 1) : ℕ) : ℝ)) * ((b : ℝ) ^ t * fkBound b d n) := by
            linarith [hsum1, hsum2]
        _ = (b : ℝ) ^ t * (((b : ℝ) - 1) * fkBound b d n) := by rw [hu_add]; ring
    have hmid := ihn (m - 1) (by omega) (by omega) (stripNet hb1 htm hP i₀ u)
      (stripNet_isTMSNet hb1 htm hP i₀ hu_lt) yRem hyRem hyRem0
    rw [hyRem_upd] at hmid
    rw [Finset.sum_range_succ, mul_add]
    have hfu_eq : f u = NumberTheory.Discrepancy.localDiscrepancy (stripNet hb1 htm hP i₀ u)
        (NumberTheory.Discrepancy.axisBox 0 yFull) := rfl
    rw [← hfu_eq] at hmid
    linarith [hD_bound, hR_bound, hsums, hmid]

/-- General Faure--Kritzer star discrepancy bound for `(t, m, d)`-nets (`d ≥ 2`, `b ≥ 2`):
`linfStarDiscrepancy P ≤ b^t * fkBound b d (m - t)`. -/
theorem linfStarDiscrepancy_le_fk13 {b t m d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) (ht : t ≤ m)
    {P : Fin (b ^ m) → Fin d → ℝ} (hP : IsTMSNet b t m d P) :
    NumberTheory.Discrepancy.linfStarDiscrepancy P ≤ (b : ℝ) ^ t * fkBound b d (m - t) := by
  induction d generalizing t m with
  | zero => omega
  | succ d ih_d =>
    rcases Nat.eq_or_lt_of_le hd with hd2 | hd2
    · have : d = 1 := by omega
      subst this
      exact linfStarDiscrepancy_le_fk13_two hb ht hP
    · have hd_ge : 2 ≤ d := by omega
      rw [NumberTheory.Discrepancy.linfStarDiscrepancy_def]
      have hne : (Set.Icc (0 : Fin (d + 1) → ℝ) 1).Nonempty :=
        ⟨1, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy_mem : ∀ i, 0 ≤ y i ∧ y i ≤ 1 := fun i ↦ ⟨hy.1 i, hy.2 i⟩
      let i₀ : Fin (d + 1) := 0
      have hih : ∀ {t' m' : ℕ} {R : Fin (b ^ m') → Fin d → ℝ}, t' ≤ m' →
          IsTMSNet b t' m' d R →
          NumberTheory.Discrepancy.linfStarDiscrepancy R ≤ (b : ℝ) ^ t' * fkBound b d (m' - t') :=
        fun ht' hR ↦ ih_d hd_ge ht' hR
      by_cases hy1 : y i₀ = 1
      · have hy_upd : Function.update y i₀ 1 = y := by
          ext i; by_cases hi : i = i₀ <;> simp [hi, hy1]
        have hproj := abs_localDiscrepancy_update_one_le hd_ge ht hP i₀ hih hy_mem
        rw [hy_upd] at hproj
        have hbt : (0 : ℝ) ≤ (b : ℝ) ^ t := by positivity
        exact hproj.trans (mul_le_mul_of_nonneg_left (fkBound_mono_dim hb hd_ge (m - t)) hbt)
      · have hy0 : y i₀ < 1 := lt_of_le_of_ne (hy_mem i₀).2 hy1
        have hpair := localDiscrepancy_add_comp_le hb hd_ge hih t i₀ (m - t) m ht rfl P hP y
          hy_mem hy0
        have hfull := abs_localDiscrepancy_update_one_le hd_ge ht hP i₀ hih hy_mem
        have htri : |NumberTheory.Discrepancy.localDiscrepancy P
              (NumberTheory.Discrepancy.axisBox 0 y)| ≤
            |NumberTheory.Discrepancy.localDiscrepancy P
                (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1))| +
              |NumberTheory.Discrepancy.localDiscrepancy P
                  (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) -
                NumberTheory.Discrepancy.localDiscrepancy P
                  (NumberTheory.Discrepancy.axisBox 0 y)| := by
          have hrew : NumberTheory.Discrepancy.localDiscrepancy P
                (NumberTheory.Discrepancy.axisBox 0 y) =
              NumberTheory.Discrepancy.localDiscrepancy P
                  (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) -
                (NumberTheory.Discrepancy.localDiscrepancy P
                    (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) -
                  NumberTheory.Discrepancy.localDiscrepancy P
                    (NumberTheory.Discrepancy.axisBox 0 y)) := by ring
          exact (congrArg abs hrew).trans_le (abs_sub _ _)
        have hfk0 : 0 ≤ fkBound b d 0 := fkBound_nonneg hb hd_ge 0
        have hstep := fkBound_step hb hd_ge (m - t)
        have hbt : (0 : ℝ) ≤ (b : ℝ) ^ t := by positivity
        have h2D : 2 * |NumberTheory.Discrepancy.localDiscrepancy P
              (NumberTheory.Discrepancy.axisBox 0 y)| ≤
            (b : ℝ) ^ t * (fkBound b d (m - t) + fkBound b d 0 +
              ((b : ℝ) - 1) * (∑ u ∈ Finset.range (m - t), fkBound b d u) + 2) := by
          nlinarith [hpair, hfull, htri, hfk0, hbt]
        have hcomb : (b : ℝ) ^ t * (fkBound b d (m - t) + fkBound b d 0 +
              ((b : ℝ) - 1) * (∑ u ∈ Finset.range (m - t), fkBound b d u) + 2) ≤
            2 * ((b : ℝ) ^ t * fkBound b (d + 1) (m - t)) := by
          linarith [mul_le_mul_of_nonneg_left hstep hbt]
        linarith

/-- Weakened Faure--Kritzer star discrepancy bound replacing `m - t` by `m`. -/
theorem linfStarDiscrepancy_le_fk13_le_m {b t m d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) (ht : t ≤ m)
    {P : Fin (b ^ m) → Fin d → ℝ} (hP : IsTMSNet b t m d P) :
    NumberTheory.Discrepancy.linfStarDiscrepancy P ≤ (b : ℝ) ^ t * fkBound b d m :=
  (linfStarDiscrepancy_le_fk13 hb hd ht hP).trans
    (mul_le_mul_of_nonneg_left (fkBound_mono_n hb hd (Nat.sub_le m t)) (by positivity))

/-! ### 3. Weighted star discrepancy corollaries and concrete witness -/

/-- Weighted star discrepancy bound for an arbitrary point set whose nonempty coordinate
projections `projPoints P u` satisfy `IsTMSNet b (tProj u) m u.card`. -/
theorem weightedStarDiscrepancy_le_fk13_proj {b m s : ℕ} (hb : 2 ≤ b) (hs : 1 ≤ s)
    {P : Fin (b ^ m) → Fin s → ℝ} (hP : ∀ k, P k ∈ halfOpenUnitCube s)
    {γ : Finset (Fin s) → ℝ} (hγ : ∀ u, u.Nonempty → 0 ≤ γ u)
    {tProj : Finset (Fin s) → ℕ}
    (htProj : ∀ u, u.Nonempty → IsTMSNet b (tProj u) m u.card (projPoints P u)) :
    weightedStarDiscrepancy γ P ≤
      ((Finset.univ : Finset (Fin s)).powerset.filter Finset.Nonempty).sup'
        ⟨{⟨0, hs⟩}, Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.singleton_nonempty _⟩⟩
        (fun u ↦ γ u * ((b : ℝ) ^ tProj u / (b : ℝ) ^ m *
          (if u.card = 1 then 1 else fkBound b u.card m))) := by
  classical
  have hbm : 0 < b ^ m := pow_pos (by omega) m
  rw [weightedStarDiscrepancy_eq_max_linfStarDiscrepancy hs hbm hγ hP]
  refine Finset.sup'_le _ _ fun u hu ↦ ?_
  have hu_ne : u.Nonempty := (Finset.mem_filter.1 hu).2
  have hnet := htProj u hu_ne
  have hγu : 0 ≤ γ u := hγ u hu_ne
  have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  have hcast : ((b ^ m : ℕ) : ℝ) = (b : ℝ) ^ m := by push_cast; rfl
  have hdisc : NumberTheory.Discrepancy.linfStarDiscrepancy (projPoints P u) ≤
      (b : ℝ) ^ tProj u * (if u.card = 1 then 1 else fkBound b u.card m) := by
    rcases Nat.lt_trichotomy u.card 1 with hc0 | hc1 | hc2
    · have := Finset.Nonempty.card_pos hu_ne; omega
    · simp only [hc1, ↓reduceIte, mul_one]
      let P1 : Fin (b ^ m) → Fin 1 → ℝ := fun k _ ↦ projPoints P u k ⟨0, by omega⟩
      have hP1 : IsTMSNet b (tProj u) m 1 P1 := by
        refine (isTMSNet_iff b (tProj u) m 1 P1).2 ⟨le_rfl, hnet.le, fun k ↦ ?_,
          fun a d ha hd ↦ ?_⟩
        · rw [halfOpenUnitCube_def, Set.mem_pi]
          intro i _
          have hk := hnet.mem_halfOpenUnitCube k
          rw [halfOpenUnitCube_def, Set.mem_pi] at hk
          exact hk ⟨0, by omega⟩ (Set.mem_univ _)
        · let a' : Fin u.card → ℕ := fun _ ↦ a ⟨0, by omega⟩
          let d' : Fin u.card → ℕ := fun _ ↦ d ⟨0, by omega⟩
          have ha' : ∀ i, a' i < b ^ d' i := fun _ ↦ ha ⟨0, by omega⟩
          have hd' : ∑ i : Fin u.card, d' i = m - tProj u := by
            have h1 : ∀ i : Fin u.card, i = ⟨0, by omega⟩ := fun i ↦ Fin.ext (by omega)
            rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi ↦ absurd (h1 i) hi)
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simpa [d'] using hd
          have hfilt :
              Finset.univ.filter (fun k : Fin (b ^ m) ↦ P1 k ∈ elemInterval b 1 a d) =
                Finset.univ.filter (fun k : Fin (b ^ m) ↦
                  projPoints P u k ∈ elemInterval b u.card a' d') := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_elemInterval]
            constructor
            · intro h i
              have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
              rw [hi0]
              exact h 0
            · intro h i
              rw [Fin.eq_zero i]
              exact h ⟨0, by omega⟩
          rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilt,
            ← NumberTheory.Discrepancy.pointCount_eq_card_filter]
          exact hnet.pointCount_elemInterval ha' hd'
      have hdisc1 := linfStarDiscrepancy_le_of_isTMSNet_one (by omega : 1 < b) hnet.le hP1
      have hlinf_eq : NumberTheory.Discrepancy.linfStarDiscrepancy (projPoints P u) =
          NumberTheory.Discrepancy.linfStarDiscrepancy P1 := by
        have hbox : ∀ y : Fin 1 → ℝ,
            NumberTheory.Discrepancy.localDiscrepancy P1 (NumberTheory.Discrepancy.axisBox 0 y) =
              NumberTheory.Discrepancy.localDiscrepancy (projPoints P u)
                (NumberTheory.Discrepancy.axisBox 0 fun _ ↦ y 0) := by
          intro y
          have hfilt :
              Finset.univ.filter (fun k : Fin (b ^ m) ↦
                  P1 k ∈ NumberTheory.Discrepancy.axisBox 0 y) =
                Finset.univ.filter (fun k : Fin (b ^ m) ↦
                  projPoints P u k ∈ NumberTheory.Discrepancy.axisBox 0 fun _ ↦ y 0) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              NumberTheory.Discrepancy.mem_axisBox, Pi.zero_apply, Set.mem_Ico]
            constructor
            · intro h i
              have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
              rw [hi0]
              exact h 0
            · intro h i
              rw [Fin.eq_zero i]
              exact h ⟨0, by omega⟩
          have hvol :
              MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox (0 : Fin 1 → ℝ) y) =
                MeasureTheory.volume.real
                  (NumberTheory.Discrepancy.axisBox (0 : Fin u.card → ℝ) fun _ ↦ y 0) := by
            rcases le_or_gt 0 (y 0) with hy0 | hy0
            · have hv1 : MeasureTheory.volume.real
                  (NumberTheory.Discrepancy.axisBox (0 : Fin 1 → ℝ) y) = y 0 := by
                rw [NumberTheory.Discrepancy.volume_real_axisBox_zero
                    (fun i ↦ by rw [Fin.eq_zero i]; exact hy0),
                  Fin.prod_univ_one]
              have hv2 : MeasureTheory.volume.real
                  (NumberTheory.Discrepancy.axisBox (0 : Fin u.card → ℝ) fun _ ↦ y 0) = y 0 := by
                rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun _ ↦ hy0),
                  Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc1, pow_one]
              rw [hv1, hv2]
            · have he1 : NumberTheory.Discrepancy.axisBox (0 : Fin 1 → ℝ) y = ∅ := by
                ext z; simp only [NumberTheory.Discrepancy.mem_axisBox, Pi.zero_apply, Set.mem_Ico,
                  Set.mem_empty_iff_false, iff_false]
                intro h; linarith [(h 0).1, (h 0).2, hy0]
              have he2 :
                  NumberTheory.Discrepancy.axisBox (0 : Fin u.card → ℝ) (fun _ ↦ y 0) = ∅ := by
                ext z; simp only [NumberTheory.Discrepancy.mem_axisBox, Pi.zero_apply, Set.mem_Ico,
                  Set.mem_empty_iff_false, iff_false]
                intro h; linarith [(h ⟨0, by omega⟩).1, (h ⟨0, by omega⟩).2, hy0]
              simp only [he1, he2, MeasureTheory.measureReal_empty]
          rw [NumberTheory.Discrepancy.localDiscrepancy_def,
            NumberTheory.Discrepancy.localDiscrepancy_def,
            NumberTheory.Discrepancy.pointCount_eq_card_filter,
            NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilt, hvol]
        rw [NumberTheory.Discrepancy.linfStarDiscrepancy_def,
          NumberTheory.Discrepancy.linfStarDiscrepancy_def]
        congr 1
        ext r
        simp only [Set.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨fun _ ↦ x ⟨0, by omega⟩,
            ⟨fun _ ↦ hx.1 ⟨0, by omega⟩, fun _ ↦ hx.2 ⟨0, by omega⟩⟩, ?_⟩
          rw [hbox]
          congr 3
          funext j
          have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
          rw [hj0]
        · rintro ⟨y, hy, rfl⟩
          refine ⟨fun _ ↦ y 0, ⟨fun _ ↦ hy.1 0, fun _ ↦ hy.2 0⟩, (hbox y).symm ▸ rfl⟩
      rwa [hlinf_eq]
    · simp only [show u.card ≠ 1 by omega, ↓reduceIte]
      exact linfStarDiscrepancy_le_fk13_le_m hb hc2 hnet.le hnet
  have hle :
      γ u * NumberTheory.Discrepancy.linfStarDiscrepancy (projPoints P u) / ((b ^ m : ℕ) : ℝ) ≤
      γ u * ((b : ℝ) ^ tProj u / (b : ℝ) ^ m * (if u.card = 1 then 1 else fkBound b u.card m)) := by
    rw [hcast]
    have hmul := mul_le_mul_of_nonneg_left hdisc hγu
    calc γ u * NumberTheory.Discrepancy.linfStarDiscrepancy (projPoints P u) / (b : ℝ) ^ m
        ≤ γ u * ((b : ℝ) ^ tProj u * (if u.card = 1 then 1 else fkBound b u.card m)) /
            (b : ℝ) ^ m := div_le_div_of_nonneg_right hmul hbm_pos.le
      _ = γ u * ((b : ℝ) ^ tProj u / (b : ℝ) ^ m *
            (if u.card = 1 then 1 else fkBound b u.card m)) := by ring
  exact hle.trans (Finset.le_sup' (fun v ↦ γ v * ((b : ℝ) ^ tProj v / (b : ℝ) ^ m *
    (if v.card = 1 then 1 else fkBound b v.card m))) hu)

/-- Weighted star discrepancy bound for any `(t, m, s)`-net via `FK13` and Pillichshammer's
interchange identity. -/
theorem weightedStarDiscrepancy_le_fk13 {b t m s : ℕ} (hb : 2 ≤ b) {P : Fin (b ^ m) → Fin s → ℝ}
    (hP : IsTMSNet b t m s P) {γ : Finset (Fin s) → ℝ} (hγ : ∀ u, u.Nonempty → 0 ≤ γ u) :
    weightedStarDiscrepancy γ P ≤
      ((Finset.univ : Finset (Fin s)).powerset.filter Finset.Nonempty).sup'
        ⟨{⟨0, hP.one_le_dim⟩}, Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.singleton_nonempty _⟩⟩
        (fun u ↦ γ u * ((b : ℝ) ^ t / (b : ℝ) ^ m *
          (if u.card = 1 then 1 else fkBound b u.card m))) :=
  weightedStarDiscrepancy_le_fk13_proj hb hP.one_le_dim hP.mem_halfOpenUnitCube hγ
    fun _ hu ↦ hP.projPoints hu

/-- Concrete discrepancy bound for the canonical 2D digital `(0, 2, 2)`-net over `ZMod 2`:
`linfStarDiscrepancy ≤ fkBound 2 2 2 = 19 / 6`. -/
theorem digitalNet_zmod2_linfStarDiscrepancy_le :
    NumberTheory.Discrepancy.linfStarDiscrepancy
        (digitalNetPoint 2 2 2 digitalNetZMod2WitnessMatrices) ≤ 19 / 6 := by
  have hnet := digitalNet_zmod2_strictWitness.1.1
  have hfk := linfStarDiscrepancy_le_fk13 (by omega : 2 ≤ 2) (by omega : 2 ≤ 2) (by omega : 0 ≤ 2)
    hnet
  have heval : (2 : ℝ) ^ 0 * fkBound 2 2 (2 - 0) = 19 / 6 := by
    rw [pow_zero, one_mul, Nat.sub_zero, fkBound_two, fkA0_even (by decide),
      fkA1_even (by decide)]
    norm_num
  linarith

end QMC
