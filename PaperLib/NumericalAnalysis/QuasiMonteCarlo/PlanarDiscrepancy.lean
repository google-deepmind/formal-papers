module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.NetStrip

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
# Two-Dimensional Faure--Kritzer Discrepancy Bound

This module establishes the sharp two-dimensional Faure--Kritzer (`FK13`) bound
`QMC.linfStarDiscrepancy_le_fk13_two` for `(t, m, 2)`-nets in base `b ≥ 2` by induction on
`n = m - t` using the piecewise-linear Bellman function `fkBellman`.

## Main declarations

- `QMC.linfStarDiscrepancy_le_fk13_two`: 2D Faure--Kritzer unnormalized star discrepancy bound
  `linfStarDiscrepancy P ≤ b^t * fkBound b 2 (m - t)`.

## References

* Vishnupriya Anupindi, Peter Kritzer, *Reduced digital nets*, arXiv:2501.13659 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace QMC

private noncomputable def fkBellman (b : ℕ) (d : ℝ) : ℝ :=
  if Even b then
    max ((b : ℝ) / (2 * ((b : ℝ) + 1)) * d) (((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * d)
  else
    max (-1 / 4 : ℝ) (max (d / 2) (d - 1 / 4))

private lemma fkBellman_mono (b : ℕ) {d₁ d₂ : ℝ} (h : d₁ ≤ d₂) :
    fkBellman b d₁ ≤ fkBellman b d₂ := by
  dsimp only [fkBellman]
  split_ifs
  · exact max_le_max (mul_le_mul_of_nonneg_left h (by positivity))
      (mul_le_mul_of_nonneg_left h (by positivity))
  · exact max_le_max le_rfl (max_le_max (by linarith) (by linarith))

private lemma fkBellman_symm (b : ℕ) (d : ℝ) : fkBellman b (-d) = fkBellman b d - d := by
  dsimp only [fkBellman]
  split_ifs
  · have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
    have h1 : (b : ℝ) / (2 * ((b : ℝ) + 1)) * (-d) =
        ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * d - d := by field_simp; ring
    have h2 : ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (-d) =
        (b : ℝ) / (2 * ((b : ℝ) + 1)) * d - d := by field_simp; ring
    rw [h1, h2, max_comm, ← max_sub_sub_right]
  · rcases le_or_gt d (-1 / 2) with h1 | h1 <;>
      rcases le_or_gt d (1 / 2) with h2 | h2 <;>
      simp only [max_def] <;> split_ifs <;> linarith

private lemma fkBellman_le_three_fourths {b : ℕ} (hb : 2 ≤ b) {d : ℝ} (hd : d ≤ 1) :
    fkBellman b d ≤ 3 / 4 := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  dsimp only [fkBellman]
  split_ifs
  · have hlam1 : (b : ℝ) / (2 * ((b : ℝ) + 1)) ≤ 3 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hlam2 : ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) ≤ 3 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact max_le
      ((mul_le_mul_of_nonneg_left hd (by positivity)).trans (by linarith))
      ((mul_le_mul_of_nonneg_left hd (by positivity)).trans (by linarith))
  · exact max_le (by linarith) (max_le (by linarith) (by linarith))

private lemma one_le_fkA0_sub_three_fourths_add_fkBellman {b : ℕ} (hb : 2 ≤ b) {d : ℝ}
    (hd : -1 ≤ d) :
    1 ≤ fkA0 b - 3 / 4 + fkBellman b d := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  rw [fkA0_def]
  dsimp only [fkBellman]
  split_ifs with hev
  · have hlam2 : ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (-1) ≤
        ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * d :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    have hlow : -(2 / 3 : ℝ) ≤ ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (-1) := by
      have : ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) ≤ 2 / 3 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hmax : -(2 / 3 : ℝ) ≤
        max ((b : ℝ) / (2 * ((b : ℝ) + 1)) * d) (((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * d) :=
      le_max_of_le_right (hlow.trans hlam2)
    linarith
  · have hmax : (-1 / 4 : ℝ) ≤ max (-1 / 4 : ℝ) (max (d / 2) (d - 1 / 4)) := le_max_left _ _
    linarith

private lemma fkBellman_add_le {b : ℕ} (hb : 2 ≤ b) {A B x₁ x₂ : ℝ} (hAB : A ≤ B)
    (hsum : A + x₁ ≤ B + x₂) :
    A + fkBellman b x₁ ≤ B + fkBellman b x₂ := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  dsimp only [fkBellman]
  split_ifs
  · have h1 : (b : ℝ) / (2 * ((b : ℝ) + 1)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2 : ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h01 : 0 ≤ (b : ℝ) / (2 * ((b : ℝ) + 1)) := by positivity
    have h02 : 0 ≤ ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) := by positivity
    rw [← le_sub_iff_add_le']
    refine max_le ?_ ?_
    · have hml : (b : ℝ) / (2 * ((b : ℝ) + 1)) * x₂ ≤
          max ((b : ℝ) / (2 * ((b : ℝ) + 1)) * x₂)
            (((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * x₂) := le_max_left _ _
      nlinarith only [hAB, hsum, h01, h1, hml]
    · have hmr : ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * x₂ ≤
          max ((b : ℝ) / (2 * ((b : ℝ) + 1)) * x₂)
            (((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * x₂) := le_max_right _ _
      nlinarith only [hAB, hsum, h02, h2, hmr]
  · have hm1 : (-1 / 4 : ℝ) ≤ max (-1 / 4 : ℝ) (max (x₂ / 2) (x₂ - 1 / 4)) := le_max_left _ _
    have hm2 : x₂ / 2 ≤ max (-1 / 4 : ℝ) (max (x₂ / 2) (x₂ - 1 / 4)) :=
      le_max_of_le_right (le_max_left _ _)
    have hm3 : x₂ - 1 / 4 ≤ max (-1 / 4 : ℝ) (max (x₂ / 2) (x₂ - 1 / 4)) :=
      le_max_of_le_right (le_max_right _ _)
    rw [← le_sub_iff_add_le']
    refine max_le ?_ (max_le ?_ ?_)
    · linarith only [hAB, hm1]
    · linarith only [hAB, hsum, hm2]
    · linarith only [hAB, hsum, hm3]

private lemma fkBellman_even_ineq_11 {m : ℕ} (hm : 1 ≤ m) {k : ℤ} (_hkl : -(m : ℤ) ≤ k)
    (_hkr : k ≤ (m : ℤ) - 1) {θ d : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hd0 : -1 ≤ d)
    (hd1 : d ≤ 0) :
    0 ≤ (4 * (m : ℝ) ^ 3 - 2 * (2 * (m : ℝ) + 1) * ((m : ℝ) + k) * ((m : ℝ) - k - θ + d) -
      2 * (m : ℝ) * ((2 * (m : ℝ) - 1) * θ - (m : ℝ) - k + d) + 4 * (m : ℝ) ^ 2 * d) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hid :
      4 * (m : ℝ) ^ 3 - 2 * (2 * (m : ℝ) + 1) * ((m : ℝ) + k) * ((m : ℝ) - k - θ + d) -
        2 * (m : ℝ) * ((2 * (m : ℝ) - 1) * θ - (m : ℝ) - k + d) + 4 * (m : ℝ) ^ 2 * d =
      2 * (2 * (m : ℝ) + 1) * (k : ℝ) ^ 2 + 2 * (m : ℝ) * (k : ℝ) +
        (4 * (m : ℝ) + 2 * (2 * (m : ℝ) + 1) * (k : ℝ)) * (θ - d) := by ring
  rw [hid]
  rcases le_or_gt k (-1) with hkneg | hkpos
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast hkneg
    have hquad : 0 ≤ ((k : ℝ) + 1) * (2 * (2 * (m : ℝ) + 1) * ((k : ℝ) + 1) + 2 * (m : ℝ)) := by
      have hk2 : (k : ℝ) + 1 ≤ 0 := by linarith
      rcases eq_or_lt_of_le hk2 with h0 | hlt
      · rw [h0, zero_mul]
      · have hne : k ≠ -1 := fun h ↦ by simp [h] at hlt
        have hk2' : (k : ℝ) + 1 ≤ -1 := by exact_mod_cast show (k : ℤ) + 1 ≤ -1 by omega
        have hfac2 : 2 * (2 * (m : ℝ) + 1) * ((k : ℝ) + 1) + 2 * (m : ℝ) ≤ 0 := by
          nlinarith only [hk2', hm1]
        exact mul_nonneg_of_nonpos_of_nonpos hk2 hfac2
    have hcneg : 4 * (m : ℝ) + 2 * (2 * (m : ℝ) + 1) * (k : ℝ) ≤ 0 := by nlinarith only [hk1, hm1]
    have htd : θ - d ≤ 2 := by linarith
    have hid2 : 2 * (2 * (m : ℝ) + 1) * (k : ℝ) ^ 2 + 2 * (m : ℝ) * (k : ℝ) +
        (4 * (m : ℝ) + 2 * (2 * (m : ℝ) + 1) * (k : ℝ)) * (θ - d) =
        ((k : ℝ) + 1) * (2 * (2 * (m : ℝ) + 1) * ((k : ℝ) + 1) + 2 * (m : ℝ)) +
          (4 * (m : ℝ) + 2 * (2 * (m : ℝ) + 1) * (k : ℝ)) * (θ - d - 2) +
          (2 * (m : ℝ) - 2) := by ring
    rw [hid2]
    have hrem1 : 0 ≤ (4 * (m : ℝ) + 2 * (2 * (m : ℝ) + 1) * (k : ℝ)) * (θ - d - 2) := by
      nlinarith only [hcneg, htd]
    linarith only [hquad, hrem1, hm1]
  · have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast show (0 : ℤ) ≤ k by omega
    have htd : 0 ≤ θ - d := by linarith
    have hcpos : 0 ≤ 4 * (m : ℝ) + 2 * (2 * (m : ℝ) + 1) * (k : ℝ) := by nlinarith only [hk0, hm1]
    have hprod : 0 ≤ (4 * (m : ℝ) + 2 * (2 * (m : ℝ) + 1) * (k : ℝ)) * (θ - d) :=
      mul_nonneg hcpos htd
    nlinarith only [hk0, hm1, hprod]

private lemma fkBellman_even_ineq_12 {m : ℕ} (hm : 1 ≤ m) {k : ℤ} (_hkl : -(m : ℤ) ≤ k)
    (_hkr : k ≤ (m : ℤ) - 1) {θ d : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) :
    0 ≤ (4 * (m : ℝ) ^ 3 - 2 * (2 * (m : ℝ) + 1) * ((m : ℝ) + k) * ((m : ℝ) - k - θ + d) -
      2 * (m : ℝ) * ((2 * (m : ℝ) - 1) * θ - (m : ℝ) - k + d) +
      (4 * (m : ℝ) ^ 2 + 4 * (m : ℝ)) * d) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hid :
      4 * (m : ℝ) ^ 3 - 2 * (2 * (m : ℝ) + 1) * ((m : ℝ) + k) * ((m : ℝ) - k - θ + d) -
        2 * (m : ℝ) * ((2 * (m : ℝ) - 1) * θ - (m : ℝ) - k + d) +
        (4 * (m : ℝ) ^ 2 + 4 * (m : ℝ)) * d =
      2 * (2 * (m : ℝ) + 1) * (k : ℝ) ^ 2 + 2 * (m : ℝ) * (k : ℝ) +
        (4 * (m : ℝ) + 2 * (2 * (m : ℝ) + 1) * (k : ℝ)) * θ -
        2 * (2 * (m : ℝ) + 1) * (k : ℝ) * d := by ring
  rw [hid]
  rcases le_or_gt k (-1) with hkneg | hkpos
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast hkneg
    have hquad : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) := by
      have : (k : ℝ) + 1 ≤ 0 := by linarith
      nlinarith only [hk1, this]
    have hcth : 4 * (m : ℝ) + 2 * (2 * (m : ℝ) + 1) * (k : ℝ) ≤ 0 := by nlinarith only [hk1, hm1]
    have hkd : 0 ≤ -2 * (2 * (m : ℝ) + 1) * (k : ℝ) * d :=
      mul_nonneg (by nlinarith only [hk1, hm1]) hd0
    have hid2 : 2 * (2 * (m : ℝ) + 1) * (k : ℝ) ^ 2 + 2 * (m : ℝ) * (k : ℝ) +
        (4 * (m : ℝ) + 2 * (2 * (m : ℝ) + 1) * (k : ℝ)) * θ -
        2 * (2 * (m : ℝ) + 1) * (k : ℝ) * d =
        2 * (2 * (m : ℝ) + 1) * ((k : ℝ) * ((k : ℝ) + 1)) -
          (2 * (m : ℝ) + 2) * (k : ℝ) +
          (4 * (m : ℝ) + 2 * (2 * (m : ℝ) + 1) * (k : ℝ)) * θ -
          2 * (2 * (m : ℝ) + 1) * (k : ℝ) * d := by ring
    rw [hid2]
    nlinarith only [hm1, hk1, hquad, hcth, hkd, hθ1]
  · have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast show (0 : ℤ) ≤ k by omega
    have hquad : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rcases eq_or_lt_of_le hk0 with hk0' | hk1'
      · rw [← hk0', zero_mul]
      · have hne : k ≠ 0 := fun h ↦ by simp [h] at hk1'
        have : (1 : ℝ) ≤ k := by exact_mod_cast show (1 : ℤ) ≤ k by omega
        nlinarith only [this]
    have hcth : 0 ≤ (4 * (m : ℝ) + 2 * (2 * (m : ℝ) + 1) * (k : ℝ)) * θ :=
      mul_nonneg (by nlinarith only [hk0, hm1]) hθ0
    have hkd : 2 * (2 * (m : ℝ) + 1) * (k : ℝ) * d ≤ 2 * (2 * (m : ℝ) + 1) * (k : ℝ) :=
      mul_le_of_le_one_right (by nlinarith only [hk0, hm1]) hd1
    nlinarith only [hm1, hk0, hquad, hcth, hkd]

private lemma fkBellman_odd_piece0 {m b u' : ℕ} (hm : 1 ≤ m) (hb : b = 2 * m + 1) (hu' : u' < b)
    {θ' α' d' : ℝ} (hθ0' : 0 ≤ θ') (hd' : d' = (u' : ℝ) + θ' - (b : ℝ) * α') (hd'lo : -1 ≤ d')
    (_hd'hi : d' ≤ 1) :
    (u' : ℝ) * (1 - α') + (-1 / 4 : ℝ) ≤
      ((b : ℝ) - 1) / 4 + max (-1 / 4 : ℝ) (max (d' / 2) (d' - 1 / 4)) := by
  let ku : ℤ := (u' : ℤ) - (m : ℤ)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkul : -(m : ℝ) ≤ ku := by exact_mod_cast (by omega : -(m : ℤ) ≤ ku)
  have hkur : (ku : ℝ) ≤ m := by exact_mod_cast (by omega : ku ≤ (m : ℤ))
  have hu'c : (u' : ℝ) = (m : ℝ) + ku := by dsimp only [ku]; push_cast; ring
  have hbc : (b : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by rw [hbc]; positivity
  have hqku : 0 ≤ (ku : ℝ) * ((ku : ℝ) - 1) := by
    rcases le_or_gt ku 0 with hk | hk
    · have : (ku : ℝ) ≤ 0 := by exact_mod_cast hk
      nlinarith only [this]
    · have : (1 : ℝ) ≤ ku := by exact_mod_cast hk
      nlinarith only [this]
  have hα'eq : α' = ((u' : ℝ) + θ' - d') / (b : ℝ) := by rw [hd']; field_simp; ring
  have hden : (0 : ℝ) < 4 * (b : ℝ) := by positivity
  rcases le_or_gt d' (-1 / 2) with hdA | hdBC
  · refine le_trans ?_ (add_le_add_right (le_max_left _ _) _)
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hden]
    have heq : 4 * (b : ℝ) * (((b : ℝ) - 1) / 4 + (-1 / 4 : ℝ) -
        ((u' : ℝ) * (1 - α') + (-1 / 4 : ℝ))) =
        4 * (ku : ℝ) ^ 2 - 4 * ku - 2 * (m : ℝ) +
          4 * ((m : ℝ) + ku) * θ' - 4 * ((m : ℝ) + ku) * d' := by
      rw [hα'eq, hu'c, hbc]; field_simp; ring
    rw [heq]; nlinarith only [hqku, hkul, hkur, hm1, hθ0', hdA, hd'lo]
  · rcases le_or_gt d' (1 / 2) with hdB | hdC
    · refine le_trans ?_ (add_le_add_right (le_max_of_le_right (le_max_left _ _)) _)
      rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hden]
      have heq : 4 * (b : ℝ) * (((b : ℝ) - 1) / 4 + d' / 2 -
          ((u' : ℝ) * (1 - α') + (-1 / 4 : ℝ))) =
          4 * (ku : ℝ) ^ 2 - 4 * ku + 1 + 4 * ((m : ℝ) + ku) * θ' +
            (2 - 4 * ku) * d' := by
        rw [hα'eq, hu'c, hbc]; field_simp; ring
      rw [heq]
      rcases le_or_gt ku 0 with hk | hk
      · have : (ku : ℝ) ≤ 0 := by exact_mod_cast hk
        nlinarith only [this, hm1, hkul, hθ0', hdBC]
      · have : (1 : ℝ) ≤ ku := by exact_mod_cast hk
        nlinarith only [this, hm1, hkur, hθ0', hdB]
    · refine le_trans ?_ (add_le_add_right (le_max_of_le_right (le_max_right _ _)) _)
      rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hden]
      have heq : 4 * (b : ℝ) * (((b : ℝ) - 1) / 4 + (d' - 1 / 4) -
          ((u' : ℝ) * (1 - α') + (-1 / 4 : ℝ))) =
          2 * ((ku : ℝ) - 1) * (2 * ku - 1) + 4 * ((m : ℝ) + ku) * θ' +
            4 * ((m : ℝ) + 1 - ku) * (d' - 1 / 2) := by
        rw [hα'eq, hu'c, hbc]; field_simp; ring
      rw [heq]
      have hquad2 : 0 ≤ 2 * ((ku : ℝ) - 1) * (2 * ku - 1) := by
        rcases le_or_gt ku 0 with hk | hk
        · have : (ku : ℝ) ≤ 0 := by exact_mod_cast hk
          nlinarith only [this]
        · have : (1 : ℝ) ≤ ku := by exact_mod_cast hk
          nlinarith only [this]
      have hrem1 : 0 ≤ 4 * ((m : ℝ) + ku) * θ' := by nlinarith only [hm1, hkul, hθ0']
      have hrem2 : 0 ≤ 4 * ((m : ℝ) + 1 - ku) * (d' - 1 / 2) := by nlinarith only [hkur, hdC]
      linarith

private lemma fkBellman_eq_step {b u : ℕ} (hb : 2 ≤ b) (hu : u < b) {θ α : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1)
    (hdef : (u : ℝ) + θ - (b : ℝ) * α ∈ Set.Icc (-1 : ℝ) 1) :
    (u : ℝ) * (1 - α) + fkBellman b (θ - α) ≤
      fkA1 b + fkBellman b ((u : ℝ) + θ - (b : ℝ) * α) := by
  set d : ℝ := (u : ℝ) + θ - (b : ℝ) * α
  have hd_lo : -1 ≤ d := hdef.1
  have hd_hi : d ≤ 1 := hdef.2
  have hbpos : (0 : ℝ) < b := by positivity
  have hα_eq : α = ((u : ℝ) + θ - d) / (b : ℝ) := by dsimp only [d]; field_simp; ring
  rw [fkA1_def]
  dsimp only [fkBellman]
  split_ifs with hev
  · rcases hev with ⟨m, hm_eq⟩
    have hm_pos : 1 ≤ m := by omega
    have hb_eq : b = 2 * m := by omega
    let k : ℤ := (u : ℤ) - (m : ℤ)
    have hkl : -(m : ℤ) ≤ k := by omega
    have hkr : k ≤ (m : ℤ) - 1 := by omega
    have hu_cast : (u : ℝ) = (m : ℝ) + (k : ℝ) := by dsimp only [k]; push_cast; ring
    have hb_cast : (b : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hb_eq
    have hden : (0 : ℝ) < 2 * (b : ℝ) * ((b : ℝ) + 1) := by positivity
    rcases le_or_gt d 0 with hdneg | hdpos
    · have hp1 : 0 ≤ 2 * (b : ℝ) * ((b : ℝ) + 1) *
          ((b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + (b : ℝ) / (2 * ((b : ℝ) + 1)) * d -
            ((u : ℝ) * (1 - α) + (b : ℝ) / (2 * ((b : ℝ) + 1)) * (θ - α))) := by
        have hpoly := fkBellman_even_ineq_11 hm_pos hkl hkr hθ0 hθ1 hd_lo hdneg
        have heq : 2 * (b : ℝ) * ((b : ℝ) + 1) *
            ((b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + (b : ℝ) / (2 * ((b : ℝ) + 1)) * d -
              ((u : ℝ) * (1 - α) + (b : ℝ) / (2 * ((b : ℝ) + 1)) * (θ - α))) =
            4 * (m : ℝ) ^ 3 - 2 * (2 * (m : ℝ) + 1) * ((m : ℝ) + k) * ((m : ℝ) - k - θ + d) -
              2 * (m : ℝ) * ((2 * (m : ℝ) - 1) * θ - (m : ℝ) - k + d) + 4 * (m : ℝ) ^ 2 * d := by
          rw [hα_eq, hu_cast, hb_cast]; field_simp; ring
        linarith
      have hp2 : 0 ≤ 2 * (b : ℝ) * ((b : ℝ) + 1) *
          ((b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + (b : ℝ) / (2 * ((b : ℝ) + 1)) * d -
            ((u : ℝ) * (1 - α) + ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (θ - α))) := by
        let k' : ℤ := -1 - k
        have hkl' : -(m : ℤ) ≤ k' := by omega
        have hkr' : k' ≤ (m : ℤ) - 1 := by omega
        have hpoly := fkBellman_even_ineq_12 hm_pos hkl' hkr'
          (by linarith : 0 ≤ 1 - θ) (by linarith : 1 - θ ≤ 1)
          (by linarith : 0 ≤ -d) (by linarith : -d ≤ 1)
        have heq : 2 * (b : ℝ) * ((b : ℝ) + 1) *
            ((b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + (b : ℝ) / (2 * ((b : ℝ) + 1)) * d -
              ((u : ℝ) * (1 - α) + ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (θ - α))) =
            4 * (m : ℝ) ^ 3 -
              2 * (2 * (m : ℝ) + 1) * ((m : ℝ) + k') * ((m : ℝ) - k' - (1 - θ) + (-d)) -
              2 * (m : ℝ) * ((2 * (m : ℝ) - 1) * (1 - θ) - (m : ℝ) - k' + (-d)) +
              (4 * (m : ℝ) ^ 2 + 4 * (m : ℝ)) * (-d) := by
          have hk'c : (k' : ℝ) = -1 - (k : ℝ) := by dsimp only [k']; push_cast; ring
          rw [hα_eq, hu_cast, hb_cast, hk'c]; field_simp; ring
        linarith
      have hmax_lhs :
          max ((b : ℝ) / (2 * ((b : ℝ) + 1)) * (θ - α))
              (((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (θ - α)) ≤
            (b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + (b : ℝ) / (2 * ((b : ℝ) + 1)) * d -
              (u : ℝ) * (1 - α) := by
        refine max_le ?_ ?_
        · linarith [(mul_nonneg_iff_of_pos_left hden).1 hp1]
        · linarith [(mul_nonneg_iff_of_pos_left hden).1 hp2]
      exact (add_le_of_le_sub_left hmax_lhs).trans (add_le_add_right (le_max_left _ _) _)
    · have hd0 : 0 ≤ d := hdpos.le
      have hp1 : 0 ≤ 2 * (b : ℝ) * ((b : ℝ) + 1) *
          ((b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * d -
            ((u : ℝ) * (1 - α) + (b : ℝ) / (2 * ((b : ℝ) + 1)) * (θ - α))) := by
        have hpoly := fkBellman_even_ineq_12 hm_pos hkl hkr hθ0 hθ1 hd0 hd_hi
        have heq : 2 * (b : ℝ) * ((b : ℝ) + 1) *
            ((b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * d -
              ((u : ℝ) * (1 - α) + (b : ℝ) / (2 * ((b : ℝ) + 1)) * (θ - α))) =
            4 * (m : ℝ) ^ 3 - 2 * (2 * (m : ℝ) + 1) * ((m : ℝ) + k) * ((m : ℝ) - k - θ + d) -
              2 * (m : ℝ) * ((2 * (m : ℝ) - 1) * θ - (m : ℝ) - k + d) +
              (4 * (m : ℝ) ^ 2 + 4 * (m : ℝ)) * d := by
          rw [hα_eq, hu_cast, hb_cast]; field_simp; ring
        linarith
      have hp2 : 0 ≤ 2 * (b : ℝ) * ((b : ℝ) + 1) *
          ((b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * d -
            ((u : ℝ) * (1 - α) + ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (θ - α))) := by
        let k' : ℤ := -1 - k
        have hkl' : -(m : ℤ) ≤ k' := by omega
        have hkr' : k' ≤ (m : ℤ) - 1 := by omega
        have hpoly := fkBellman_even_ineq_11 hm_pos hkl' hkr'
          (by linarith : 0 ≤ 1 - θ) (by linarith : 1 - θ ≤ 1)
          (by linarith : -1 ≤ -d) (by linarith : -d ≤ 0)
        have heq : 2 * (b : ℝ) * ((b : ℝ) + 1) *
            ((b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * d -
              ((u : ℝ) * (1 - α) + ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (θ - α))) =
            4 * (m : ℝ) ^ 3 -
              2 * (2 * (m : ℝ) + 1) * ((m : ℝ) + k') * ((m : ℝ) - k' - (1 - θ) + (-d)) -
              2 * (m : ℝ) * ((2 * (m : ℝ) - 1) * (1 - θ) - (m : ℝ) - k' + (-d)) +
              4 * (m : ℝ) ^ 2 * (-d) := by
          have hk'c : (k' : ℝ) = -1 - (k : ℝ) := by dsimp only [k']; push_cast; ring
          rw [hα_eq, hu_cast, hb_cast, hk'c]; field_simp; ring
        linarith
      have hmax_lhs :
          max ((b : ℝ) / (2 * ((b : ℝ) + 1)) * (θ - α))
              (((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (θ - α)) ≤
            (b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * d -
              (u : ℝ) * (1 - α) := by
        refine max_le ?_ ?_
        · linarith [(mul_nonneg_iff_of_pos_left hden).1 hp1]
        · linarith [(mul_nonneg_iff_of_pos_left hden).1 hp2]
      exact (add_le_of_le_sub_left hmax_lhs).trans (add_le_add_right (le_max_right _ _) _)
  · have hm_odd : ∃ m : ℕ, 1 ≤ m ∧ b = 2 * m + 1 := by
      refine ⟨b / 2, by omega, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exfalso; exact hev (Nat.even_iff.2 h0)
      · omega
    rcases hm_odd with ⟨m, hm_pos, hb_eq⟩
    let k : ℤ := (u : ℤ) - (m : ℤ)
    have hkl : -(m : ℤ) ≤ k := by omega
    have hkr : k ≤ (m : ℤ) := by omega
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have hkl' : -(m : ℝ) ≤ k := by exact_mod_cast hkl
    have hkr' : (k : ℝ) ≤ m := by exact_mod_cast hkr
    have hu_cast : (u : ℝ) = (m : ℝ) + (k : ℝ) := by dsimp only [k]; push_cast; ring
    have hb_cast : (b : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hb_eq
    have hden : (0 : ℝ) < 4 * (b : ℝ) := by positivity
    have hp0 := fkBellman_odd_piece0 hm_pos hb_eq hu hθ0 rfl hd_lo hd_hi
    have hpiece1 :
        (u : ℝ) * (1 - α) + (θ - α) / 2 ≤
          ((b : ℝ) - 1) / 4 + max (-1 / 4 : ℝ) (max (d / 2) (d - 1 / 4)) := by
      rcases le_or_gt d (-1 / 2) with hdA | hdBC
      · refine le_trans ?_ (add_le_add_right (le_max_left _ _) _)
        rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hden]
        have heq : 4 * (b : ℝ) * (((b : ℝ) - 1) / 4 + (-1 / 4 : ℝ) -
            ((u : ℝ) * (1 - α) + (θ - α) / 2)) =
            4 * (k : ℝ) ^ 2 + 4 * k * θ + (4 * (m : ℝ) + 4 * k + 2) * (-d - 1 / 2) := by
          rw [hα_eq, hu_cast, hb_cast]; field_simp; ring
        rw [heq]
        have hcoeff : 0 ≤ 4 * (m : ℝ) + 4 * (k : ℝ) + 2 := by linarith
        have hrem : 0 ≤ (4 * (m : ℝ) + 4 * k + 2) * (-d - 1 / 2) :=
          mul_nonneg hcoeff (by linarith)
        rcases le_or_gt k (-1) with hk | hk
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast hk
          have hquad : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith only [hk1]
          have hkt : 4 * (k : ℝ) ^ 2 + 4 * k * θ =
              4 * ((k : ℝ) * ((k : ℝ) + 1)) - 4 * k * (1 - θ) := by ring
          rw [hkt]
          nlinarith only [hk1, hquad, hθ1, hrem]
        · have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast show (0 : ℤ) ≤ k by omega
          nlinarith only [hk0, hθ0, hrem]
      · rcases le_or_gt d (1 / 2) with hdB | hdC
        · refine le_trans ?_ (add_le_add_right (le_max_of_le_right (le_max_left _ _)) _)
          rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hden]
          have heq : 4 * (b : ℝ) * (((b : ℝ) - 1) / 4 + d / 2 -
              ((u : ℝ) * (1 - α) + (θ - α) / 2)) =
              4 * (k : ℝ) ^ 2 + 4 * k * (θ - d) - 2 * k := by
            rw [hα_eq, hu_cast, hb_cast]; field_simp; ring
          rw [heq]
          rcases le_or_gt k (-1) with hk | hk
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk
            have : θ - d ≤ 3 / 2 := by linarith
            nlinarith only [‹(k : ℝ) ≤ -1›, this]
          · rcases eq_or_lt_of_le (show (0 : ℤ) ≤ k by omega) with hk0 | hkpos
            · have : (k : ℝ) = 0 := by exact_mod_cast hk0.symm
              rw [this]; ring_nf; exact le_rfl
            · have : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
              have : -1 / 2 ≤ θ - d := by linarith
              nlinarith only [‹(1 : ℝ) ≤ k›, this]
        · refine le_trans ?_ (add_le_add_right (le_max_of_le_right (le_max_right _ _)) _)
          rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hden]
          have heq : 4 * (b : ℝ) * (((b : ℝ) - 1) / 4 + (d - 1 / 4) -
              ((u : ℝ) * (1 - α) + (θ - α) / 2)) =
              4 * (k : ℝ) ^ 2 + 4 * k * (θ - 1) + 2 * (m : ℝ) * (2 * d - 1) +
                (2 - 4 * k) * (d - 1 / 2) := by
            rw [hα_eq, hu_cast, hb_cast]; field_simp; ring
          rw [heq]
          rcases le_or_gt k 0 with hk | hk
          · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast hk
            have hd_mul : 0 ≤ (2 - 4 * (k : ℝ)) * (d - 1 / 2) :=
              mul_nonneg (by linarith) (by linarith)
            nlinarith only [hk0, hm1, hθ1, hdC, hd_mul]
          · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
            have hrem : 2 * (k : ℝ) * (2 * d - 1) ≤ 2 * (m : ℝ) * (2 * d - 1) := by
              nlinarith only [hkr', hdC]
            have hid : 4 * (k : ℝ) ^ 2 + 4 * k * (θ - 1) + 2 * (k : ℝ) * (2 * d - 1) +
                (2 - 4 * k) * (d - 1 / 2) =
                4 * ((k : ℝ) * ((k : ℝ) - 1)) + 4 * k * θ + (2 * d - 1) := by ring
            have hquad : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith only [hk1]
            nlinarith only [hk1, hquad, hθ0, hdC, hrem, hid]
    have hpiece2 :
        (u : ℝ) * (1 - α) + (θ - α - 1 / 4) ≤
          ((b : ℝ) - 1) / 4 + max (-1 / 4 : ℝ) (max (d / 2) (d - 1 / 4)) := by
      have hb_sub : ((b - 1 - u : ℕ) : ℝ) = (b : ℝ) - 1 - (u : ℝ) := by
        rw [Nat.cast_sub (by omega : u ≤ b - 1), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      have hd_neg : -d = ((b - 1 - u : ℕ) : ℝ) + (1 - θ) - (b : ℝ) * (1 - α) := by
        rw [hb_sub]; dsimp only [d]; ring
      have hsym := fkBellman_odd_piece0 hm_pos hb_eq (by omega : b - 1 - u < b)
        (by linarith : 0 ≤ 1 - θ) hd_neg (by linarith) (by linarith)
      have hmax_sym : max (-1 / 4 : ℝ) (max ((-d) / 2) (-d - 1 / 4)) =
          max (-1 / 4 : ℝ) (max (d / 2) (d - 1 / 4)) - d := by
        rcases le_or_gt d (-1 / 2) with h1 | h1
        · have hmL : max (-1 / 4 : ℝ) (max ((-d) / 2) (-d - 1 / 4)) = -d - 1 / 4 :=
            le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith)))
              (le_max_of_le_right (le_max_right _ _))
          have hmR : max (-1 / 4 : ℝ) (max (d / 2) (d - 1 / 4)) = -1 / 4 :=
            le_antisymm (max_le le_rfl (max_le (by linarith) (by linarith))) (le_max_left _ _)
          linarith
        · rcases le_or_gt d (1 / 2) with h2 | h2
          · have hmL : max (-1 / 4 : ℝ) (max ((-d) / 2) (-d - 1 / 4)) = (-d) / 2 :=
              le_antisymm (max_le (by linarith) (max_le le_rfl (by linarith)))
                (le_max_of_le_right (le_max_left _ _))
            have hmR : max (-1 / 4 : ℝ) (max (d / 2) (d - 1 / 4)) = d / 2 :=
              le_antisymm (max_le (by linarith) (max_le le_rfl (by linarith)))
                (le_max_of_le_right (le_max_left _ _))
            linarith
          · have hmL : max (-1 / 4 : ℝ) (max ((-d) / 2) (-d - 1 / 4)) = -1 / 4 :=
              le_antisymm (max_le le_rfl (max_le (by linarith) (by linarith))) (le_max_left _ _)
            have hmR : max (-1 / 4 : ℝ) (max (d / 2) (d - 1 / 4)) = d - 1 / 4 :=
              le_antisymm (max_le (by linarith) (max_le (by linarith) le_rfl))
                (le_max_of_le_right (le_max_right _ _))
            linarith
      rw [hmax_sym, hb_sub] at hsym
      have hdiff : (u : ℝ) * (1 - α) + (θ - α - 1 / 4) =
          ((b : ℝ) - 1 - (u : ℝ)) * (1 - (1 - α)) + (-1 / 4 : ℝ) + d := by
        dsimp only [d]; ring
      linarith
    have hmax_lhs :
        max (-1 / 4 : ℝ) (max ((θ - α) / 2) (θ - α - 1 / 4)) ≤
          ((b : ℝ) - 1) / 4 + max (-1 / 4 : ℝ) (max (d / 2) (d - 1 / 4)) -
            (u : ℝ) * (1 - α) := by
      refine max_le ?_ (max_le ?_ ?_)
      · linarith
      · linarith
      · linarith
    exact add_le_of_le_sub_left hmax_lhs

private lemma fkBellman_ineq_A {b u' : ℕ} (hb : 2 ≤ b) (hu1 : 1 ≤ u') (hu' : u' < b) {θ' : ℝ}
    (hθ0 : 0 ≤ θ') (hθ1 : θ' ≤ 1) :
    let α := ((u' : ℝ) + θ') / (b : ℝ)
    ((u' : ℝ) - 1) * (1 - α) + fkBellman b (1 - α) ≤ fkA1 b + fkBellman b (-θ') := by
  intro α
  have hbpos : (0 : ℝ) < b := by positivity
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp only [α]; rw [div_le_one hbpos]
    have : (u' : ℝ) + 1 ≤ b := by exact_mod_cast hu'
    linarith
  rw [fkA1_def]
  dsimp only [fkBellman]
  split_ifs with hev
  · rcases hev with ⟨m, hm_eq⟩
    have hm_pos : 1 ≤ m := by omega
    have hb_eq : b = 2 * m := by omega
    let k : ℤ := (u' : ℤ) - (m : ℤ)
    have hkl : 1 - (m : ℤ) ≤ k := by omega
    have hkr : k ≤ (m : ℤ) - 1 := by omega
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have hu_cast : (u' : ℝ) = (m : ℝ) + (k : ℝ) := by dsimp only [k]; push_cast; ring
    have hb_cast : (b : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hb_eq
    have hlam1_le : (b : ℝ) / (2 * ((b : ℝ) + 1)) * (1 - α) ≤
        ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (1 - α) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hmax1 : max ((b : ℝ) / (2 * ((b : ℝ) + 1)) * (1 - α))
        (((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (1 - α)) =
        ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (1 - α) := max_eq_right hlam1_le
    have hden : (0 : ℝ) < 2 * (b : ℝ) * ((b : ℝ) + 1) := by positivity
    have hpoly : 0 ≤ 2 * (b : ℝ) * ((b : ℝ) + 1) *
        ((b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + (b : ℝ) / (2 * ((b : ℝ) + 1)) * (-θ') -
          (((u' : ℝ) - 1) * (1 - α) + ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (1 - α))) := by
      have heq : 2 * (b : ℝ) * ((b : ℝ) + 1) *
          ((b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + (b : ℝ) / (2 * ((b : ℝ) + 1)) * (-θ') -
            (((u' : ℝ) - 1) * (1 - α) + ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (1 - α))) =
          2 * (2 * (m : ℝ) + 1) * (k : ℝ) ^ 2 - 2 * (m : ℝ) * (k : ℝ) +
            (4 * (m : ℝ) + 2) * (k : ℝ) * θ' := by
        dsimp only [α]; rw [hu_cast, hb_cast]; field_simp; ring
      rw [heq]
      rcases le_or_gt k (-1) with hk | hk
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast hk
        have hquad : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) := by
          have : (k : ℝ) + 1 ≤ 0 := by linarith
          nlinarith only [hk1, this]
        have hid2 : 2 * (2 * (m : ℝ) + 1) * (k : ℝ) ^ 2 - 2 * (m : ℝ) * (k : ℝ) +
            (4 * (m : ℝ) + 2) * (k : ℝ) * θ' =
            2 * (2 * (m : ℝ) + 1) * ((k : ℝ) * ((k : ℝ) + 1)) - 2 * (m : ℝ) * (k : ℝ) -
              (4 * (m : ℝ) + 2) * (k : ℝ) * (1 - θ') := by ring
        rw [hid2]
        have h3 : 0 ≤ (4 * (m : ℝ) + 2) * (-(k : ℝ)) * (1 - θ') := by
          have : 0 ≤ -(k : ℝ) := by linarith
          positivity
        nlinarith only [hm1, hk1, hquad, h3]
      · rcases eq_or_lt_of_le (show (0 : ℤ) ≤ k by omega) with hk0 | hkpos
        · have : (k : ℝ) = 0 := by exact_mod_cast hk0.symm
          rw [this]; ring_nf; exact le_rfl
        · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
          have hquad : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith only [hk1]
          have h3 : 0 ≤ (4 * (m : ℝ) + 2) * (k : ℝ) * θ' := by positivity
          nlinarith only [hm1, hk1, hquad, h3]
    have hle : ((u' : ℝ) - 1) * (1 - α) + ((b : ℝ) + 2) / (2 * ((b : ℝ) + 1)) * (1 - α) ≤
        (b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) + (b : ℝ) / (2 * ((b : ℝ) + 1)) * (-θ') := by
      linarith [(mul_nonneg_iff_of_pos_left hden).1 hpoly]
    rw [hmax1]
    exact hle.trans (add_le_add_right (le_max_left _ _) _)
  · have hm_odd : ∃ m : ℕ, 1 ≤ m ∧ b = 2 * m + 1 := by
      refine ⟨b / 2, by omega, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exfalso; exact hev (Nat.even_iff.2 h0)
      · omega
    rcases hm_odd with ⟨m, hm_pos, hb_eq⟩
    let k : ℤ := (u' : ℤ) - (m : ℤ)
    have hkl : 1 - (m : ℤ) ≤ k := by omega
    have hkr : k ≤ (m : ℤ) := by omega
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have hkl' : 1 - (m : ℝ) ≤ k := by exact_mod_cast hkl
    have hkr' : (k : ℝ) ≤ m := by exact_mod_cast hkr
    have hu_cast : (u' : ℝ) = (m : ℝ) + (k : ℝ) := by dsimp only [k]; push_cast; ring
    have hb_cast : (b : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hb_eq
    have hden : (0 : ℝ) < 4 * (b : ℝ) := by positivity
    have hp_b : ((u' : ℝ) - 1) * (1 - α) + (1 - α) / 2 ≤
        ((b : ℝ) - 1) / 4 + max (-1 / 4 : ℝ) (max ((-θ') / 2) (-θ' - 1 / 4)) := by
      rcases le_or_gt θ' (1 / 2) with hθA | hθB
      · refine le_trans ?_ (add_le_add_right (le_max_of_le_right (le_max_left _ _)) _)
        rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hden]
        have heq : 4 * (b : ℝ) * (((b : ℝ) - 1) / 4 + (-θ') / 2 -
            (((u' : ℝ) - 1) * (1 - α) + (1 - α) / 2)) =
            4 * (k : ℝ) ^ 2 + 4 * k * θ' - 6 * k - 4 * θ' + 2 := by
          dsimp only [α]; rw [hu_cast, hb_cast]; field_simp; ring
        rw [heq]
        rcases le_or_gt k (-1) with hk | hk
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast hk
          have hquad : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith only [hk1]
          nlinarith only [hk1, hquad, hθ0, hθA]
        · rcases eq_or_lt_of_le (show (0 : ℤ) ≤ k by omega) with hk0 | hkpos
          · have : (k : ℝ) = 0 := by exact_mod_cast hk0.symm
            rw [this]; ring_nf; linarith
          · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
            have hquad : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith only [hk1]
            nlinarith only [hk1, hquad, hθ0, hθA]
      · refine le_trans ?_ (add_le_add_right (le_max_left _ _) _)
        rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hden]
        have heq : 4 * (b : ℝ) * (((b : ℝ) - 1) / 4 + (-1 / 4 : ℝ) -
            (((u' : ℝ) - 1) * (1 - α) + (1 - α) / 2)) =
            4 * (k : ℝ) ^ 2 - 2 * (m : ℝ) + 4 * (m : ℝ) * θ' + (4 * k - 2) * θ' - 6 * k + 1 := by
          dsimp only [α]; rw [hu_cast, hb_cast]; field_simp; ring
        rw [heq]
        rcases le_or_gt k (-1) with hk | hk
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast hk
          have hquad : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith only [hk1]
          have hid2 : 4 * (k : ℝ) ^ 2 - 2 * (m : ℝ) + 4 * (m : ℝ) * θ' +
              (4 * k - 2) * θ' - 6 * k + 1 =
              4 * ((k : ℝ) * ((k : ℝ) + 1)) + 2 * (m : ℝ) * (2 * θ' - 1) +
                (2 - 4 * k) * (1 - θ') - 6 * k - 1 := by ring
          rw [hid2]
          nlinarith only [hk1, hquad, hm1, hθB, hθ1]
        · rcases eq_or_lt_of_le (show (0 : ℤ) ≤ k by omega) with hk0 | hkpos
          · have : (k : ℝ) = 0 := by exact_mod_cast hk0.symm
            rw [this]; ring_nf; nlinarith only [hm1, hθB]
          · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
            have hquad : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith only [hk1]
            nlinarith only [hk1, hquad, hm1, hθB]
    have hp_c : ((u' : ℝ) - 1) * (1 - α) + ((1 - α) - 1 / 4) ≤
        ((b : ℝ) - 1) / 4 + max (-1 / 4 : ℝ) (max ((-θ') / 2) (-θ' - 1 / 4)) := by
      rcases le_or_gt θ' (1 / 2) with hθA | hθB
      · refine le_trans ?_ (add_le_add_right (le_max_of_le_right (le_max_left _ _)) _)
        rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hden]
        have heq : 4 * (b : ℝ) * (((b : ℝ) - 1) / 4 + (-θ') / 2 -
            (((u' : ℝ) - 1) * (1 - α) + ((1 - α) - 1 / 4))) =
            4 * (k : ℝ) ^ 2 - 4 * k + 4 * k * θ' - 2 * θ' + 1 := by
          dsimp only [α]; rw [hu_cast, hb_cast]; field_simp; ring
        rw [heq]
        rcases le_or_gt k 0 with hk | hk
        · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
          nlinarith only [this, hθ0, hθA]
        · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          have hquad : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith only [hk1]
          nlinarith only [hk1, hquad, hθ0, hθA]
      · refine le_trans ?_ (add_le_add_right (le_max_left _ _) _)
        rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hden]
        have heq : 4 * (b : ℝ) * (((b : ℝ) - 1) / 4 + (-1 / 4 : ℝ) -
            (((u' : ℝ) - 1) * (1 - α) + ((1 - α) - 1 / 4))) =
            4 * (k : ℝ) ^ 2 - 4 * k + 4 * k * θ' + 4 * (m : ℝ) * θ' - 2 * (m : ℝ) := by
          dsimp only [α]; rw [hu_cast, hb_cast]; field_simp; ring
        rw [heq]
        rcases le_or_gt k 0 with hk | hk
        · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast hk
          nlinarith only [hk0, hm1, hθB, hθ1]
        · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          have hquad : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith only [hk1]
          nlinarith only [hk1, hquad, hm1, hθB]
    have hmax_lhs :
        max (-1 / 4 : ℝ) (max ((1 - α) / 2) ((1 - α) - 1 / 4)) ≤
          ((b : ℝ) - 1) / 4 + max (-1 / 4 : ℝ) (max ((-θ') / 2) (-θ' - 1 / 4)) -
            ((u' : ℝ) - 1) * (1 - α) := by
      refine max_le ?_ (max_le ?_ ?_)
      · linarith
      · linarith
      · linarith
    exact add_le_of_le_sub_left hmax_lhs

private lemma fkBellman_sum_step {b u u' : ℕ} (hb : 2 ≤ b) (hu : u < b) (hu' : u' < b)
    {θ' x' S₁ x : ℝ} (hθ0 : 0 ≤ θ') (hθ1 : θ' ≤ 1) (hx'0 : 0 ≤ x') (hx'1 : x' ≤ 1)
    (_hS₁0 : 0 ≤ S₁) (hS₁u : S₁ ≤ u) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hsum : S₁ + x ≤ (u' : ℝ) + x') :
    let α := ((u' : ℝ) + θ') / (b : ℝ)
    S₁ - (u : ℝ) * α + fkBellman b (x - α) ≤ fkA1 b + fkBellman b (x' - θ') := by
  intro α
  have hbpos : (0 : ℝ) < b := by positivity
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp only [α]; rw [div_le_one hbpos]
    have : (u' : ℝ) + 1 ≤ b := by exact_mod_cast hu'
    linarith
  rcases lt_trichotomy u u' with hlt | rfl | hgt
  · have hu'1 : 1 ≤ u' := by omega
    have hfk_up : S₁ - (u : ℝ) * α + fkBellman b (x - α) ≤
        ((u' : ℝ) - 1) * (1 - α) + fkBellman b (1 - α) := by
      have h1 : S₁ - (u : ℝ) * α ≤ ((u' : ℝ) - 1) * (1 - α) := by
        have : (u : ℝ) ≤ (u' : ℝ) - 1 := by exact_mod_cast show u ≤ u' - 1 by omega
        nlinarith
      exact add_le_add h1 (fkBellman_mono b (by linarith))
    have hineq := fkBellman_ineq_A hb hu'1 hu' hθ0 hθ1
    dsimp only at hineq
    exact hfk_up.trans (hineq.trans
      (add_le_add_right (fkBellman_mono b (by linarith : -θ' ≤ x' - θ')) _))
  · have hstep := fkBellman_eq_step hb hu' hx'0 hx'1 hα0 hα1
      (by
        have heq : (u : ℝ) + x' - (b : ℝ) * α = x' - θ' := by
          dsimp only [α]; field_simp; ring
        rw [heq]; exact ⟨by linarith, by linarith⟩)
    have heq : (u : ℝ) + x' - (b : ℝ) * α = x' - θ' := by
      dsimp only [α]; field_simp; ring
    rw [heq] at hstep
    have hle : S₁ - (u : ℝ) * α + fkBellman b (x - α) ≤
        (u : ℝ) * (1 - α) + fkBellman b (x' - α) :=
      fkBellman_add_le hb (by nlinarith) (by linarith)
    exact hle.trans hstep
  · have hu_ge : (u' : ℝ) + 1 ≤ u := by exact_mod_cast hgt
    let u'' := b - 1 - u'
    have hu''1 : 1 ≤ u'' := by omega
    have hu''lt : u'' < b := by omega
    have hα_neg : 1 - α = ((u'' : ℝ) + (1 - θ')) / (b : ℝ) := by
      dsimp only [α, u'']
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      field_simp; ring
    have hsym_x : S₁ - (u : ℝ) * α + fkBellman b (x - α) ≤
        (u' : ℝ) + x' - ((u' : ℝ) + 1) * α + fkBellman b (-α) :=
      fkBellman_add_le hb (by nlinarith) (by nlinarith)
    have hid : (u' : ℝ) + x' - ((u' : ℝ) + 1) * α + fkBellman b (-α) =
        ((u'' : ℝ) - 1) * (1 - (1 - α)) + fkBellman b (1 - (1 - α)) + ((1 - θ') - (1 - x')) := by
      rw [fkBellman_symm, show (u'' : ℝ) = (b : ℝ) - 1 - (u' : ℝ) by
        dsimp only [u'']; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]]
      have hba : (b : ℝ) * α = (u' : ℝ) + θ' := by dsimp only [α]; field_simp
      rw [show 1 - (1 - α) = α by ring]
      linarith
    have hineq := fkBellman_ineq_A hb hu''1 hu''lt
      (by linarith : 0 ≤ 1 - θ') (by linarith : 1 - θ' ≤ 1)
    dsimp only at hineq
    rw [← hα_neg] at hineq
    have hsym_th : fkBellman b (-(1 - θ')) + (1 - θ') = fkBellman b (1 - θ') := by
      rw [fkBellman_symm]; ring
    have hslope : fkBellman b (1 - θ') - (1 - x') ≤ fkBellman b (x' - θ') := by
      have := fkBellman_add_le hb (A := -(1 - x')) (B := 0) (x₁ := 1 - θ')
        (x₂ := x' - θ') (by linarith) (by linarith)
      linarith
    linarith [hsym_x, hid, hineq, hsym_th, hslope]

private noncomputable def twoRes {b m : ℕ} (t : ℕ) (P : Fin (b ^ m) → Fin 2 → ℝ) (n : ℕ)
    (y0 : ℝ) : ℝ :=
  (NumberTheory.Discrepancy.pointCount P
      (NumberTheory.Discrepancy.axisBox 0 (Function.update (fun _ ↦ (1 : ℝ)) 0 y0)) : ℝ) /
    (b : ℝ) ^ t - (Nat.floor (y0 * (b : ℝ) ^ n) : ℝ)

private lemma twoRes_bounds {b t m n : ℕ} {P : Fin (b ^ m) → Fin 2 → ℝ} (hb : 2 ≤ b)
    (ht : t ≤ m) (hmn : m - t = n) (hP : IsTMSNet b t m 2 P) {y0 : ℝ} (hy0 : 0 ≤ y0)
    (hy1 : y0 ≤ 1) :
    0 ≤ twoRes t P n y0 ∧ twoRes t P n y0 ≤ 1 ∧
      NumberTheory.Discrepancy.localDiscrepancy P
          (NumberTheory.Discrepancy.axisBox 0 (Function.update (fun _ ↦ (1 : ℝ)) 0 y0)) =
        (b : ℝ) ^ t *
          (twoRes t P n y0 - (y0 * (b : ℝ) ^ n - (Nat.floor (y0 * (b : ℝ) ^ n) : ℝ))) := by
  have hbpos : (0 : ℝ) < b := by positivity
  have hbtpos : (0 : ℝ) < (b : ℝ) ^ t := by positivity
  have hbnpos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  by_cases hfull : y0 = 1
  · subst hfull
    have hall : ∀ k : Fin (b ^ m), P k ∈ NumberTheory.Discrepancy.axisBox 0
        (Function.update (fun _ ↦ (1 : ℝ)) 0 1) := by
      intro k
      rw [NumberTheory.Discrepancy.mem_axisBox]
      intro i
      have hpk := hP.mem_halfOpenUnitCube k
      rw [halfOpenUnitCube_def, Set.mem_pi] at hpk
      fin_cases i <;> simp [hpk 0 (Set.mem_univ _), hpk 1 (Set.mem_univ _)]
    have hpc : NumberTheory.Discrepancy.pointCount P
        (NumberTheory.Discrepancy.axisBox 0 (Function.update (fun _ ↦ (1 : ℝ)) 0 1)) = b ^ m := by
      classical
      rw [NumberTheory.Discrepancy.pointCount_eq_card_filter,
        Finset.filter_true_of_mem fun k _ ↦ hall k, Finset.card_fin]
    have hfl : Nat.floor ((1 : ℝ) * (b : ℝ) ^ n) = b ^ n := by
      rw [one_mul]; exact_mod_cast Nat.floor_natCast (b ^ n)
    have hres0 : twoRes t P n 1 = 0 := by
      dsimp only [twoRes]
      rw [hpc, hfl, show m = t + n by omega, pow_add]
      push_cast; field_simp; ring
    have hvol : MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0
        (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 1)) = 1 := by
      rw [NumberTheory.Discrepancy.volume_real_axisBox_zero
        (fun i : Fin 2 ↦ by fin_cases i <;> simp)]
      simp
    rw [hres0]
    refine ⟨le_rfl, zero_le_one, ?_⟩
    rw [NumberTheory.Discrepancy.localDiscrepancy_def, hpc, hvol, hfl]
    push_cast
    ring
  · have hylt : y0 < 1 := lt_of_le_of_ne hy1 hfull
    let a := Nat.floor (y0 * (b : ℝ) ^ n)
    have ha_lt : a < b ^ n := by
      rw [Nat.floor_lt (mul_nonneg hy0 hbnpos.le)]
      exact_mod_cast mul_lt_of_lt_one_left hbnpos hylt
    have ha_le_y : (a : ℝ) / (b : ℝ) ^ n ≤ y0 :=
      (div_le_iff₀ hbnpos).2 (Nat.floor_le (mul_nonneg hy0 hbnpos.le))
    have hy_lt_a1 : y0 < ((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ n :=
      (lt_div_iff₀ hbnpos).2 (by push_cast; exact Nat.lt_floor_add_one _)
    let yL : Fin 2 → ℝ := Function.update (fun _ ↦ (1 : ℝ)) 0 ((a : ℝ) / (b : ℝ) ^ n)
    let yM : Fin 2 → ℝ := Function.update (fun _ ↦ (1 : ℝ)) 0 y0
    let yR : Fin 2 → ℝ := Function.update (fun _ ↦ (1 : ℝ)) 0 (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ n)
    have hsubL : NumberTheory.Discrepancy.axisBox 0 yL ⊆ NumberTheory.Discrepancy.axisBox 0 yM := by
      intro z hz; rw [NumberTheory.Discrepancy.mem_axisBox] at hz ⊢; intro i
      have hzi := hz i
      by_cases hi : i = 0
      · subst hi; simp only [yL, yM, Function.update_self, Pi.zero_apply, Set.mem_Ico] at hzi ⊢
        exact ⟨hzi.1, hzi.2.trans_le ha_le_y⟩
      · simpa only [yL, yM, Function.update_of_ne hi] using hzi
    have hsubR : NumberTheory.Discrepancy.axisBox 0 yM ⊆ NumberTheory.Discrepancy.axisBox 0 yR := by
      intro z hz; rw [NumberTheory.Discrepancy.mem_axisBox] at hz ⊢; intro i
      have hzi := hz i
      by_cases hi : i = 0
      · subst hi; simp only [yM, yR, Function.update_self, Pi.zero_apply, Set.mem_Ico] at hzi ⊢
        exact ⟨hzi.1, hzi.2.trans hy_lt_a1⟩
      · simpa only [yM, yR, Function.update_of_ne hi] using hzi
    have hpcL : NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 yL) =
        a * b ^ t := by
      have h := pointCount_axisBox_update_one (by omega : 1 < b) hP 0
        (by omega : n ≤ m - t) ha_lt.le
      rwa [show m - n = t by omega] at h
    have hpcR : NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 yR) =
        (a + 1) * b ^ t := by
      have h := pointCount_axisBox_update_one (by omega : 1 < b) hP 0 (by omega : n ≤ m - t) ha_lt
      rwa [show m - n = t by omega] at h
    have hpc_ge : (a : ℝ) * (b : ℝ) ^ t ≤
        (NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 yM) : ℝ) := by
      exact_mod_cast hpcL ▸ pointCount_mono P hsubL
    have hpc_le :
        (NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 yM) : ℝ) ≤
          ((a : ℝ) + 1) * (b : ℝ) ^ t := by
      exact_mod_cast hpcR ▸ pointCount_mono P hsubR
    have hres_lo : 0 ≤ twoRes t P n y0 := by
      dsimp only [twoRes]; rw [sub_nonneg, le_div_iff₀ hbtpos]; exact hpc_ge
    have hres_hi : twoRes t P n y0 ≤ 1 := by
      dsimp only [twoRes]; rw [sub_le_iff_le_add, div_le_iff₀ hbtpos]; linarith
    have hvol : MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 yM) = y0 := by
      rw [NumberTheory.Discrepancy.volume_real_axisBox_zero
        (fun i ↦ by by_cases hi : i = 0 <;> simp [yM, hi, hy0])]
      simp [yM, Fin.prod_univ_two]
    have hbm : ((b ^ m : ℕ) : ℝ) = (b : ℝ) ^ t * (b : ℝ) ^ n := by
      push_cast; rw [← pow_add, show t + n = m by omega]
    refine ⟨hres_lo, hres_hi, ?_⟩
    dsimp only [twoRes] at *
    rw [NumberTheory.Discrepancy.localDiscrepancy_def, hvol, hbm]
    field_simp; ring

private lemma localDiscrepancy_two_bellman {b : ℕ} (hb : 2 ≤ b) :
    ∀ n t m : ℕ, t ≤ m → m - t = n →
      ∀ (P : Fin (b ^ m) → Fin 2 → ℝ), IsTMSNet b t m 2 P →
        ∀ y : Fin 2 → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) →
          let d := twoRes t P n (y 0) - (y 0 * (b : ℝ) ^ n - (Nat.floor (y 0 * (b : ℝ) ^ n) : ℝ))
          NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y) ≤
            (b : ℝ) ^ t * (fkBound b 2 n - 3 / 4 + fkBellman b d) ∧
          -NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y) ≤
            (b : ℝ) ^ t * (fkBound b 2 n - 3 / 4 + fkBellman b (-d)) := by
  intro n
  induction n with
  | zero =>
    intro t m ht hmn P hP y hy d
    have hmt : m = t := by omega
    have hbt : (0 : ℝ) ≤ (b : ℝ) ^ t := by positivity
    have hres := twoRes_bounds hb ht hmn hP (hy 0).1 (hy 0).2
    have hα0 : 0 ≤ y 0 * (b : ℝ) ^ 0 - (Nat.floor (y 0 * (b : ℝ) ^ 0) : ℝ) := by
      rw [sub_nonneg]; exact Nat.floor_le (mul_nonneg (hy 0).1 (by positivity))
    have hα1 : y 0 * (b : ℝ) ^ 0 - (Nat.floor (y 0 * (b : ℝ) ^ 0) : ℝ) ≤ 1 := by
      have := Nat.lt_floor_add_one (y 0 * (b : ℝ) ^ 0); linarith
    have hd_lo : -1 ≤ d := by dsimp only [d]; linarith [hres.1, hα1]
    have hd_hi : d ≤ 1 := by dsimp only [d]; linarith [hres.2.1, hα0]
    have hvol_le : MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 y) ≤ 1 := by
      rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ (hy i).1)]
      exact Finset.prod_le_one₀ (fun i _ ↦ (hy i).1) (fun i _ ↦ (hy i).2)
    have habs :
        |NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y)| ≤
          (b : ℝ) ^ t := by
      have h0 := NumberTheory.Discrepancy.abs_localDiscrepancy_le P hvol_le
      simpa using h0.trans_eq (by exact_mod_cast congrArg (b ^ ·) hmt)
    have h1 : 1 ≤ fkBound b 2 0 - 3 / 4 + fkBellman b d := by
      rw [fkBound_two]; simp only [Nat.cast_zero, mul_zero, add_zero]
      exact one_le_fkA0_sub_three_fourths_add_fkBellman hb hd_lo
    have h2 : 1 ≤ fkBound b 2 0 - 3 / 4 + fkBellman b (-d) := by
      rw [fkBound_two]; simp only [Nat.cast_zero, mul_zero, add_zero]
      exact one_le_fkA0_sub_three_fourths_add_fkBellman hb (by linarith)
    constructor
    · exact (le_abs_self _).trans (habs.trans (by nlinarith only [h1, hbt]))
    · exact (neg_le_abs _).trans (habs.trans (by nlinarith only [h2, hbt]))
  | succ n ih =>
    intro t m ht hmn P hP y hy d
    have htm : t < m := by omega
    have hres_next := twoRes_bounds hb ht hmn hP (hy 0).1 (hy 0).2
    have hα_next0 : 0 ≤ y 0 * (b : ℝ) ^ (n + 1) - (Nat.floor (y 0 * (b : ℝ) ^ (n + 1)) : ℝ) := by
      rw [sub_nonneg]; exact Nat.floor_le (mul_nonneg (hy 0).1 (by positivity))
    have hα_next1 : y 0 * (b : ℝ) ^ (n + 1) - (Nat.floor (y 0 * (b : ℝ) ^ (n + 1)) : ℝ) ≤ 1 := by
      have := Nat.lt_floor_add_one (y 0 * (b : ℝ) ^ (n + 1)); linarith
    have hd_lo : -1 ≤ d := by dsimp only [d]; linarith [hres_next.1, hα_next1]
    have hd_hi : d ≤ 1 := by dsimp only [d]; linarith [hres_next.2.1, hα_next0]
    have hbt : (0 : ℝ) ≤ (b : ℝ) ^ t := by positivity
    by_cases hy1_full : y 1 = 1
    · have hy_eq : y = Function.update (fun _ ↦ (1 : ℝ)) 0 (y 0) := by
        ext i; fin_cases i <;> simp [hy1_full]
      rw [hy_eq, hres_next.2.2]
      have hd_eq : twoRes t P (n + 1) (y 0) -
          (y 0 * (b : ℝ) ^ (n + 1) - (Nat.floor (y 0 * (b : ℝ) ^ (n + 1)) : ℝ)) = d := rfl
      rw [hd_eq]
      have hfk_ge : fkBound b 2 0 ≤ fkBound b 2 (n + 1) :=
        fkBound_mono_n hb (by omega) (Nat.zero_le _)
      have h1 : d ≤ fkBound b 2 (n + 1) - 3 / 4 + fkBellman b d := by
        have := one_le_fkA0_sub_three_fourths_add_fkBellman hb hd_lo
        rw [fkBound_two] at hfk_ge; simp only [Nat.cast_zero, mul_zero, add_zero] at hfk_ge
        linarith
      have h2 : -d ≤ fkBound b 2 (n + 1) - 3 / 4 + fkBellman b (-d) := by
        have := one_le_fkA0_sub_three_fourths_add_fkBellman hb (by linarith : -1 ≤ -d)
        rw [fkBound_two] at hfk_ge; simp only [Nat.cast_zero, mul_zero, add_zero] at hfk_ge
        linarith
      exact ⟨mul_le_mul_of_nonneg_left h1 hbt,
        by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left h2 hbt⟩
    · have hy1_lt : y 1 < 1 := lt_of_le_of_ne (hy 1).2 hy1_full
      have hdecomp := localDiscrepancy_strip_decomp (by omega : 1 < b) htm hP 1 hy hy1_lt
      let u := Nat.floor (y 1 * (b : ℝ))
      have hu_lt : u < b := by
        rw [Nat.floor_lt (mul_nonneg (hy 1).1 (by positivity))]
        exact_mod_cast mul_lt_of_lt_one_left (by positivity : (0 : ℝ) < b) hy1_lt
      let θ := y 1 * (b : ℝ) - (u : ℝ)
      have hθ0 : 0 ≤ θ := by
        dsimp only [θ]; rw [sub_nonneg]; exact Nat.floor_le (mul_nonneg (hy 1).1 (by positivity))
      have hθ1 : θ ≤ 1 := by
        dsimp only [θ]; have := Nat.lt_floor_add_one (y 1 * (b : ℝ)); linarith
      let yFull := Function.update y 1 1
      let yRem := Function.update y 1 θ
      have hyRem : ∀ i, 0 ≤ yRem i ∧ yRem i ≤ 1 := fun i ↦ by
        by_cases hi : i = 1
        · subst hi; simp [yRem, hθ0, hθ1]
        · simp [yRem, hi, hy i]
      have hy0_eq : yFull = Function.update (fun _ ↦ (1 : ℝ)) 0 (y 0) := by
        ext i; fin_cases i <;> simp [yFull]
      have hyRem0 : yRem 0 = y 0 := by simp [yRem]
      have hstrip_net : ∀ r < b, IsTMSNet b t (m - 1) 2 (stripNet (by omega : 1 < b) htm hP 1 r) :=
        fun r hr ↦ stripNet_isTMSNet (by omega : 1 < b) htm hP 1 hr
      let a := Nat.floor (y 0 * (b : ℝ) ^ n)
      let α := y 0 * (b : ℝ) ^ n - (a : ℝ)
      have hα0 : 0 ≤ α := by
        dsimp only [α]; rw [sub_nonneg]; exact Nat.floor_le (mul_nonneg (hy 0).1 (by positivity))
      have hα1 : α < 1 := by
        dsimp only [α]; have := Nat.lt_floor_add_one (y 0 * (b : ℝ) ^ n); linarith
      let ε : ℕ → ℝ := fun r ↦ twoRes t (stripNet (by omega : 1 < b) htm hP 1 r) n (y 0)
      have hε_bounds : ∀ r < b, 0 ≤ ε r ∧ ε r ≤ 1 ∧
          NumberTheory.Discrepancy.localDiscrepancy
              (stripNet (by omega : 1 < b) htm hP 1 r) (NumberTheory.Discrepancy.axisBox 0 yFull) =
            (b : ℝ) ^ t * (ε r - α) := by
        intro r hr
        rw [hy0_eq]
        exact twoRes_bounds hb (by omega) (by omega) (hstrip_net r hr) (hy 0).1 (hy 0).2
      have hrem_ih := ih t (m - 1) (by omega) (by omega)
        (stripNet (by omega : 1 < b) htm hP 1 u) (hstrip_net u hu_lt) yRem hyRem
      rw [hyRem0] at hrem_ih
      have hfull_decomp := localDiscrepancy_strip_full_decomp (by omega : 1 < b) htm hP 1
        (y := Function.update (fun _ ↦ (1 : ℝ)) 0 (y 0)) rfl
      have hsum_full :
          ∑ r ∈ Finset.range b, (ε r - α) =
            twoRes t P (n + 1) (y 0) -
              (y 0 * (b : ℝ) ^ (n + 1) - (Nat.floor (y 0 * (b : ℝ) ^ (n + 1)) : ℝ)) := by
        have hbt0 : (b : ℝ) ^ t ≠ 0 := by positivity
        rw [← mul_right_inj' hbt0, Finset.mul_sum]
        calc ∑ r ∈ Finset.range b, (b : ℝ) ^ t * (ε r - α)
            = ∑ r ∈ Finset.range b, NumberTheory.Discrepancy.localDiscrepancy
                (stripNet (by omega : 1 < b) htm hP 1 r)
                (NumberTheory.Discrepancy.axisBox 0
                  (Function.update (fun _ ↦ (1 : ℝ)) 0 (y 0))) := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have := (hε_bounds r (Finset.mem_range.1 hr)).2.2
              rw [hy0_eq] at this; exact this.symm
          _ = NumberTheory.Discrepancy.localDiscrepancy P
                (NumberTheory.Discrepancy.axisBox 0
                  (Function.update (fun _ ↦ (1 : ℝ)) 0 (y 0))) :=
              hfull_decomp.symm
          _ = (b : ℝ) ^ t * (twoRes t P (n + 1) (y 0) -
                (y 0 * (b : ℝ) ^ (n + 1) - (Nat.floor (y 0 * (b : ℝ) ^ (n + 1)) : ℝ))) :=
              hres_next.2.2
      let u' := Nat.floor (α * (b : ℝ))
      have hu'_lt : u' < b := by
        rw [Nat.floor_lt (mul_nonneg hα0 (by positivity))]
        exact mul_lt_of_lt_one_left (by positivity : (0 : ℝ) < b) hα1
      let θ' := α * (b : ℝ) - (u' : ℝ)
      have hθ'0 : 0 ≤ θ' := by
        dsimp only [θ']; rw [sub_nonneg]; exact Nat.floor_le (mul_nonneg hα0 (by positivity))
      have hθ'1 : θ' ≤ 1 := by
        dsimp only [θ']; have := Nat.lt_floor_add_one (α * (b : ℝ)); linarith
      have hfl_rel : Nat.floor (y 0 * (b : ℝ) ^ (n + 1)) = a * b + u' := by
        have hmul_eq : y 0 * (b : ℝ) ^ (n + 1) = (a : ℝ) * (b : ℝ) + α * (b : ℝ) := by
          dsimp only [α]; rw [pow_succ]; ring
        rw [hmul_eq, show (a : ℝ) * (b : ℝ) + α * (b : ℝ) = α * (b : ℝ) + ((a * b : ℕ) : ℝ) by
          push_cast; ring, Nat.floor_add_natCast (mul_nonneg hα0 (by positivity)), add_comm]
      have hα_rel : α = ((u' : ℝ) + θ') / (b : ℝ) := by
        dsimp only [θ']; field_simp; ring
      have hd_eq' : d = twoRes t P (n + 1) (y 0) - θ' := by
        dsimp only [d, θ']
        rw [hfl_rel]; push_cast
        have hpow : (b : ℝ) ^ (n + 1) = (b : ℝ) ^ n * (b : ℝ) := by rw [pow_succ]
        dsimp only [α]; rw [hpow]; ring
      have hsum_eps : ∑ r ∈ Finset.range b, ε r = (u' : ℝ) + twoRes t P (n + 1) (y 0) := by
        have h1 : ∑ r ∈ Finset.range b, (ε r - α) = (∑ r ∈ Finset.range b, ε r) - (b : ℝ) * α := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hba : (b : ℝ) * α = (u' : ℝ) + θ' := by dsimp only [α, θ']; field_simp; ring
        linarith [hsum_full, h1, hba, hd_eq']
      have hS₁_le_u : ∑ r ∈ Finset.range u, ε r ≤ (u : ℝ) := by
        calc ∑ r ∈ Finset.range u, ε r
            ≤ ∑ _r ∈ Finset.range u, (1 : ℝ) := Finset.sum_le_sum fun r hr ↦
              (hε_bounds r ((Finset.mem_range.1 hr).trans hu_lt)).2.1
          _ = (u : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hS₁_nonneg : 0 ≤ ∑ r ∈ Finset.range u, ε r :=
        Finset.sum_nonneg fun r hr ↦ (hε_bounds r ((Finset.mem_range.1 hr).trans hu_lt)).1
      have hS₁x_le : (∑ r ∈ Finset.range u, ε r) + ε u ≤ (u' : ℝ) + twoRes t P (n + 1) (y 0) := by
        rw [← hsum_eps, ← Finset.sum_range_succ]
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : u + 1 ≤ b)) fun r hr _ ↦ ?_
        exact (hε_bounds r (Finset.mem_range.1 hr)).1
      have hpos_step := fkBellman_sum_step hb hu_lt hu'_lt hθ'0 hθ'1 hres_next.1 hres_next.2.1
        hS₁_nonneg hS₁_le_u (hε_bounds u hu_lt).1 (hε_bounds u hu_lt).2.1 hS₁x_le
      rw [← hα_rel, ← hd_eq'] at hpos_step
      have hsum_pos_eq :
          (∑ r ∈ Finset.range u, NumberTheory.Discrepancy.localDiscrepancy
            (stripNet (by omega : 1 < b) htm hP 1 r) (NumberTheory.Discrepancy.axisBox 0 yFull)) =
          (b : ℝ) ^ t * ((∑ r ∈ Finset.range u, ε r) - (u : ℝ) * α) := by
        calc ∑ r ∈ Finset.range u, NumberTheory.Discrepancy.localDiscrepancy
                (stripNet (by omega : 1 < b) htm hP 1 r) (NumberTheory.Discrepancy.axisBox 0 yFull)
            = ∑ r ∈ Finset.range u, (b : ℝ) ^ t * (ε r - α) :=
              Finset.sum_congr rfl fun r hr ↦
                (hε_bounds r ((Finset.mem_range.1 hr).trans hu_lt)).2.2
          _ = (b : ℝ) ^ t * ∑ r ∈ Finset.range u, (ε r - α) := (Finset.mul_sum _ _ _).symm
          _ = (b : ℝ) ^ t * ((∑ r ∈ Finset.range u, ε r) - (u : ℝ) * α) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hfk_step_two : fkBound b 2 n + fkA1 b = fkBound b 2 (n + 1) := by
        rw [fkBound_two, fkBound_two]; push_cast; ring
      have hpos_bound :
          NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y) ≤
            (b : ℝ) ^ t * (fkBound b 2 (n + 1) - 3 / 4 + fkBellman b d) := by
        calc NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y)
            = (∑ r ∈ Finset.range u, NumberTheory.Discrepancy.localDiscrepancy
                  (stripNet (by omega : 1 < b) htm hP 1 r)
                  (NumberTheory.Discrepancy.axisBox 0 yFull)) +
                NumberTheory.Discrepancy.localDiscrepancy
                  (stripNet (by omega : 1 < b) htm hP 1 u)
                  (NumberTheory.Discrepancy.axisBox 0 yRem) :=
              hdecomp
          _ ≤ (b : ℝ) ^ t * ((∑ r ∈ Finset.range u, ε r) - (u : ℝ) * α) +
                (b : ℝ) ^ t * (fkBound b 2 n - 3 / 4 + fkBellman b (ε u - α)) :=
              add_le_add hsum_pos_eq.le hrem_ih.1
          _ = (b : ℝ) ^ t * (fkBound b 2 n - 3 / 4 +
                ((∑ r ∈ Finset.range u, ε r) - (u : ℝ) * α + fkBellman b (ε u - α))) := by ring
          _ ≤ (b : ℝ) ^ t * (fkBound b 2 n - 3 / 4 + (fkA1 b + fkBellman b d)) :=
              mul_le_mul_of_nonneg_left (add_le_add_right hpos_step _) hbt
          _ = (b : ℝ) ^ t * (fkBound b 2 (n + 1) - 3 / 4 + fkBellman b d) := by
              rw [← hfk_step_two]; ring
      let u'' := b - 1 - u'
      have hu''_lt : u'' < b := by omega
      let θ'' := 1 - θ'
      let x'' := 1 - twoRes t P (n + 1) (y 0)
      let S₁' := (u : ℝ) - ∑ r ∈ Finset.range u, ε r
      let x_neg := 1 - ε u
      have hS₁'_nonneg : 0 ≤ S₁' := by dsimp only [S₁']; linarith
      have hS₁'_le_u : S₁' ≤ u := by dsimp only [S₁']; linarith
      have hx_neg0 : 0 ≤ x_neg := by dsimp only [x_neg]; linarith [(hε_bounds u hu_lt).2.1]
      have hx_neg1 : x_neg ≤ 1 := by dsimp only [x_neg]; linarith [(hε_bounds u hu_lt).1]
      have hS₁'x_le : S₁' + x_neg ≤ (u'' : ℝ) + x'' := by
        dsimp only [S₁', x_neg, u'', x'']
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        have hsum_rem : (u' : ℝ) + twoRes t P (n + 1) (y 0) -
            ((∑ r ∈ Finset.range u, ε r) + ε u) ≤ (b : ℝ) - ((u : ℝ) + 1) := by
          rw [← hsum_eps, ← Finset.sum_range_succ]
          have hsub : Finset.range (u + 1) ⊆ Finset.range b := Finset.range_mono (by omega)
          have hsdiff :
              (∑ r ∈ Finset.range b, ε r) - (∑ r ∈ Finset.range (u + 1), ε r) =
                ∑ r ∈ Finset.range b \ Finset.range (u + 1), ε r := by
            rw [← Finset.sum_sdiff hsub]; ring
          rw [hsdiff]
          calc ∑ r ∈ Finset.range b \ Finset.range (u + 1), ε r
              ≤ ∑ _r ∈ Finset.range b \ Finset.range (u + 1), (1 : ℝ) := by
                refine Finset.sum_le_sum fun r hr ↦ ?_
                exact (hε_bounds r (Finset.mem_range.1 (Finset.mem_sdiff.1 hr).1)).2.1
            _ = ((Finset.range b \ Finset.range (u + 1)).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ = (b : ℝ) - ((u : ℝ) + 1) := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub,
                  Finset.card_range, Finset.card_range, Nat.cast_sub (by omega)]
                push_cast; ring
        linarith
      have hneg_step := fkBellman_sum_step hb hu_lt hu''_lt (by linarith : 0 ≤ θ'')
        (by linarith : θ'' ≤ 1) (by linarith : 0 ≤ x'') (by linarith : x'' ≤ 1)
        hS₁'_nonneg hS₁'_le_u hx_neg0 hx_neg1 hS₁'x_le
      have hα_neg_eq : 1 - α = ((u'' : ℝ) + θ'') / (b : ℝ) := by
        dsimp only [u'', θ']
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, hα_rel]
        field_simp; ring
      have hd_neg_eq : x'' - θ'' = -d := by
        dsimp only [x'', θ']; rw [hd_eq']; ring
      have hneg_eq1 : (∑ r ∈ Finset.range u, (α - ε r)) = S₁' - (u : ℝ) * (1 - α) := by
        dsimp only [S₁']
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      have hneg_eq2 : α - ε u = x_neg - (1 - α) := by dsimp only [x_neg]; ring
      rw [← hα_neg_eq, hd_neg_eq] at hneg_step
      have hneg_bound :
          -NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y) ≤
            (b : ℝ) ^ t * (fkBound b 2 (n + 1) - 3 / 4 + fkBellman b (-d)) := by
        calc -NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y)
            = -(∑ r ∈ Finset.range u, NumberTheory.Discrepancy.localDiscrepancy
                  (stripNet (by omega : 1 < b) htm hP 1 r)
                  (NumberTheory.Discrepancy.axisBox 0 yFull)) +
                -NumberTheory.Discrepancy.localDiscrepancy
                  (stripNet (by omega : 1 < b) htm hP 1 u)
                  (NumberTheory.Discrepancy.axisBox 0 yRem) := by
              rw [hdecomp]; ring
          _ = (b : ℝ) ^ t * (S₁' - (u : ℝ) * (1 - α)) +
                -NumberTheory.Discrepancy.localDiscrepancy
                  (stripNet (by omega : 1 < b) htm hP 1 u)
                  (NumberTheory.Discrepancy.axisBox 0 yRem) := by
              rw [hsum_pos_eq, show -((b : ℝ) ^ t * ((∑ r ∈ Finset.range u, ε r) - (u : ℝ) * α)) =
                (b : ℝ) ^ t * (S₁' - (u : ℝ) * (1 - α)) by dsimp only [S₁']; ring]
          _ ≤ (b : ℝ) ^ t * (S₁' - (u : ℝ) * (1 - α)) +
                (b : ℝ) ^ t * (fkBound b 2 n - 3 / 4 + fkBellman b (-(ε u - α))) :=
              add_le_add le_rfl hrem_ih.2
          _ = (b : ℝ) ^ t * (fkBound b 2 n - 3 / 4 +
                (S₁' - (u : ℝ) * (1 - α) + fkBellman b (x_neg - (1 - α)))) := by
              rw [show -(ε u - α) = x_neg - (1 - α) by dsimp only [x_neg]; ring]; ring
          _ ≤ (b : ℝ) ^ t * (fkBound b 2 n - 3 / 4 + (fkA1 b + fkBellman b (-d))) :=
              mul_le_mul_of_nonneg_left (add_le_add_right hneg_step _) hbt
          _ = (b : ℝ) ^ t * (fkBound b 2 (n + 1) - 3 / 4 + fkBellman b (-d)) := by
              rw [← hfk_step_two]; ring
      exact ⟨hpos_bound, hneg_bound⟩

/-- 2D Faure--Kritzer bound: any `(t, m, 2)`-net in base `b ≥ 2` satisfies
`linfStarDiscrepancy P ≤ b^t * fkBound b 2 (m - t) = b^t * (fkA0 b + fkA1 b * (m - t))`. -/
theorem linfStarDiscrepancy_le_fk13_two {b t m : ℕ} {P : Fin (b ^ m) → Fin 2 → ℝ}
    (hb : 2 ≤ b) (ht : t ≤ m) (hP : IsTMSNet b t m 2 P) :
    NumberTheory.Discrepancy.linfStarDiscrepancy P ≤ (b : ℝ) ^ t * fkBound b 2 (m - t) := by
  rw [NumberTheory.Discrepancy.linfStarDiscrepancy_def]
  have hne : (Set.Icc (0 : Fin 2 → ℝ) 1).Nonempty := ⟨1, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy_mem : ∀ i, 0 ≤ y i ∧ y i ≤ 1 := fun i ↦ ⟨hy.1 i, hy.2 i⟩
  have hbell := localDiscrepancy_two_bellman hb (m - t) t m ht rfl P hP y hy_mem
  have hres := twoRes_bounds hb ht rfl hP (hy_mem 0).1 (hy_mem 0).2
  have hα0 : 0 ≤ y 0 * (b : ℝ) ^ (m - t) - (Nat.floor (y 0 * (b : ℝ) ^ (m - t)) : ℝ) := by
    rw [sub_nonneg]; exact Nat.floor_le (mul_nonneg (hy_mem 0).1 (by positivity))
  have hα1 : y 0 * (b : ℝ) ^ (m - t) - (Nat.floor (y 0 * (b : ℝ) ^ (m - t)) : ℝ) ≤ 1 := by
    have := Nat.lt_floor_add_one (y 0 * (b : ℝ) ^ (m - t)); linarith
  set d := twoRes t P (m - t) (y 0) -
    (y 0 * (b : ℝ) ^ (m - t) - (Nat.floor (y 0 * (b : ℝ) ^ (m - t)) : ℝ))
  have hd_le : d ≤ 1 := by dsimp only [d]; linarith [hres.2.1, hα0]
  have hnd_le : -d ≤ 1 := by dsimp only [d]; linarith [hres.1, hα1]
  have hbell1 : fkBellman b d ≤ 3 / 4 := fkBellman_le_three_fourths hb hd_le
  have hbell2 : fkBellman b (-d) ≤ 3 / 4 := fkBellman_le_three_fourths hb hnd_le
  have hbt : (0 : ℝ) ≤ (b : ℝ) ^ t := by positivity
  dsimp only
  refine abs_le.2 ⟨?_, ?_⟩
  · have := hbell.2
    nlinarith
  · have := hbell.1
    nlinarith

end QMC
