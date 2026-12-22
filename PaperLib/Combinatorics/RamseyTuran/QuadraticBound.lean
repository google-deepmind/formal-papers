module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Basic
public import PaperLib.Combinatorics.RamseyTuran.Defs

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Andrásfai Quadratic Bounds, Blow-Up Lower Bounds, and the Ramsey–Turán Conjecture

Finite quadratic pieces `g_k(n, s)`, the piecewise Andrásfai extremal function `g(n, s)`,
balanced blow-up lower bounds on `ex_3(n, s)` via `andrasfaiGraph k` (`Γ_k`), exact critical-point
densities `f_3(k / (3k - 1)) = k / (3k - 1)`, outside-interval dominance of the trivial bound
`ns / 2` together with the pointwise minimum representation `g(n, s) = min_{k ≥ 2} g_k(n, s)`, and
the finite and asymptotic Andrásfai–Łuczak–Polcyn–Reiher Ramsey–Turán conjectures (`1962`, `2021`)
with their conditional asymptotic consequences.

## Main declarations

* `SimpleGraph.andrasfaiQuad`, `SimpleGraph.two_mul_andrasfaiQuad`,
  `SimpleGraph.two_mul_andrasfaiQuad_eq_add_mul`, `SimpleGraph.andrasfaiQuad_nonneg`,
  `SimpleGraph.andrasfaiQuad_pos`, `SimpleGraph.andrasfaiExtremalBound`:
  the quadratic family `g_k(n, s)`, its factored identity, nonnegativity/positivity, and `g(n, s)`.
* `SimpleGraph.andrasfaiQuad_le_ramseyTuranNumber_three`,
  `SimpleGraph.andrasfaiExtremalBound_le_ramseyTuranNumber_three`,
  `SimpleGraph.exists_cliqueFree_three_indepNum_le_of_lt_three_mul`,
  `SimpleGraph.tendsto_ramseyTuranNumber_three_critical`,
  `SimpleGraph.ramseyTuranDensity_three_critical`:
  blow-up lower bounds on `ex_3(n, s)`, `(K_3, s)`-admissibility for `n < 3s`, and exact critical
  densities `f_3(k / (3k - 1)) = k / (3k - 1)`.
* `SimpleGraph.ramseyTuranNumber_three_le_andrasfaiQuad_of_notMem_Ioo`,
  `SimpleGraph.eq_or_eq_of_ramseyTuranNumber_three_eq_andrasfaiQuad`,
  `SimpleGraph.isLeast_andrasfaiQuad_Ici_two`, `SimpleGraph.sInf_andrasfaiQuad_Ici_two`:
  unconditional upper bound outside `(k / (3k - 1) * n, (k - 1) / (3k - 4) * n)` and minimum
  characterization `g(n, s) = min_{k ≥ 2} g_k(n, s)`.
* `SimpleGraph.AndrasfaiRamseyTuranConjecture`, `SimpleGraph.andrasfaiDensityPiece`,
  `SimpleGraph.andrasfaiDensityPiece_eq_add_mul`, `SimpleGraph.andrasfaiDensity`,
  `SimpleGraph.AndrasfaiRamseyTuranDensityConjecture`,
  `SimpleGraph.AndrasfaiRamseyTuranConjecture.ramseyTuranNumber_three_eq`,
  `SimpleGraph.AndrasfaiRamseyTuranConjecture.ramseyTuranDensity_le`,
  `SimpleGraph.AndrasfaiRamseyTuranConjecture.ramseyTuranDensity_eq`,
  `SimpleGraph.AndrasfaiRamseyTuranConjecture.tendsto_andrasfaiDensity`,
  `SimpleGraph.ramseyTuranNumber_three_five_two`:
  open Ramsey–Turán conjectures, conditional density consequences, and `ex_3(5, 2) = 5`.

## References

* Tomasz Łuczak, Joanna Polcyn, Christian Reiher, *On the Ramsey-Turán density of triangles*,
  arXiv:2001.11474 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Fintype
open scoped Topology

namespace SimpleGraph

private lemma tendsto_nat_div_pred :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simp only [sub_zero] at h1
  have h2 := h1.inv₀ one_ne_zero; simp only [inv_one] at h2
  refine h2.congr' ?_; filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma tendsto_floor_div_nat (α : ℝ) (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ ↦ (⌊α * n⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 α) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ α - (n : ℝ)⁻¹) (h := fun _ : ℕ ↦ α) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    rw [show α - (n : ℝ)⁻¹ = (α * n - 1) / n by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (α * n)]) hn_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos]; exact Nat.floor_le (by positivity)

/-! ### 1. Andrásfai Quadratic Functions `g_k(n, s)` and Piecewise Bound `g(n, s)` -/

section AndrasfaiBound

/-- The Andrásfai quadratic function `g_k(n, s)` over `ℤ`:
`g_k(n, s) = (k(k - 1)n² - 2k(3k - 4)ns + (3k - 4)(3k - 1)s²) / 2`. -/
def andrasfaiQuad (k n s : ℕ) : ℤ :=
  ((k : ℤ) * ((k : ℤ) - 1) * (n : ℤ) ^ 2 -
      2 * (k : ℤ) * (3 * (k : ℤ) - 4) * (n : ℤ) * (s : ℤ) +
      (3 * (k : ℤ) - 4) * (3 * (k : ℤ) - 1) * (s : ℤ) ^ 2) / 2

/-- Definitional unfolding of `SimpleGraph.andrasfaiQuad`. -/
theorem andrasfaiQuad_def (k n s : ℕ) :
    andrasfaiQuad k n s =
      ((k : ℤ) * ((k : ℤ) - 1) * (n : ℤ) ^ 2 -
          2 * (k : ℤ) * (3 * (k : ℤ) - 4) * (n : ℤ) * (s : ℤ) +
          (3 * (k : ℤ) - 4) * (3 * (k : ℤ) - 1) * (s : ℤ) ^ 2) / 2 := rfl

private lemma even_andrasfaiQuad_num (k n s : ℕ) :
    2 ∣ ((k : ℤ) * ((k : ℤ) - 1) * (n : ℤ) ^ 2 -
        2 * (k : ℤ) * (3 * (k : ℤ) - 4) * (n : ℤ) * (s : ℤ) +
        (3 * (k : ℤ) - 4) * (3 * (k : ℤ) - 1) * (s : ℤ) ^ 2) := by
  rcases Int.even_mul_pred_self (k : ℤ) with ⟨a, ha⟩
  rcases Int.even_or_odd (s : ℤ) with ⟨b, hb⟩ | ⟨b, hb⟩
  · refine ⟨a * (n : ℤ) ^ 2 - (k : ℤ) * (3 * (k : ℤ) - 4) * (n : ℤ) * (2 * b) +
      2 * (3 * (k : ℤ) - 4) * (3 * (k : ℤ) - 1) * b ^ 2, ?_⟩
    rw [ha, hb]; ring
  · refine ⟨a * (n : ℤ) ^ 2 - (k : ℤ) * (3 * (k : ℤ) - 4) * (n : ℤ) * (2 * b + 1) +
      ((3 * (k : ℤ) - 4) * (3 * (k : ℤ) - 1) * (2 * b ^ 2 + 2 * b) +
        (9 * a - 3 * (k : ℤ) + 2)), ?_⟩
    have h9 : (3 * (k : ℤ) - 4) * (3 * (k : ℤ) - 1) =
        9 * ((k : ℤ) * ((k : ℤ) - 1)) - 6 * (k : ℤ) + 4 := by ring
    calc (k : ℤ) * ((k : ℤ) - 1) * (n : ℤ) ^ 2 -
          2 * (k : ℤ) * (3 * (k : ℤ) - 4) * (n : ℤ) * (s : ℤ) +
          (3 * (k : ℤ) - 4) * (3 * (k : ℤ) - 1) * (s : ℤ) ^ 2
        = ((k : ℤ) * ((k : ℤ) - 1)) * (n : ℤ) ^ 2 -
            2 * (k : ℤ) * (3 * (k : ℤ) - 4) * (n : ℤ) * (2 * b + 1) +
            (3 * (k : ℤ) - 4) * (3 * (k : ℤ) - 1) * (4 * b ^ 2 + 4 * b) +
            (9 * ((k : ℤ) * ((k : ℤ) - 1)) - 6 * (k : ℤ) + 4) := by
          rw [hb, show (2 * b + 1) ^ 2 = (4 * b ^ 2 + 4 * b) + 1 by ring, mul_add, mul_one, h9]
          ring
      _ = 2 * (a * (n : ℤ) ^ 2 - (k : ℤ) * (3 * (k : ℤ) - 4) * (n : ℤ) * (2 * b + 1) +
            ((3 * (k : ℤ) - 4) * (3 * (k : ℤ) - 1) * (2 * b ^ 2 + 2 * b) +
              (9 * a - 3 * (k : ℤ) + 2))) := by rw [ha]; ring

/-- Exact numerator identity `2 * g_k(n, s) = k(k - 1)n² - 2k(3k - 4)ns + (3k - 4)(3k - 1)s²`. -/
theorem two_mul_andrasfaiQuad (k n s : ℕ) :
    2 * andrasfaiQuad k n s =
      (k : ℤ) * ((k : ℤ) - 1) * (n : ℤ) ^ 2 -
        2 * (k : ℤ) * (3 * (k : ℤ) - 4) * (n : ℤ) * (s : ℤ) +
        (3 * (k : ℤ) - 4) * (3 * (k : ℤ) - 1) * (s : ℤ) ^ 2 :=
  Int.mul_ediv_cancel' (even_andrasfaiQuad_num k n s)

/-- Factored identity
`2 * g_k(n, s) = n * s + (k * n - (3k - 1) * s) * ((k - 1) * n - (3k - 4) * s)`. -/
theorem two_mul_andrasfaiQuad_eq_add_mul (k n s : ℕ) :
    2 * andrasfaiQuad k n s =
      (n : ℤ) * (s : ℤ) +
        ((k : ℤ) * (n : ℤ) - (3 * (k : ℤ) - 1) * (s : ℤ)) *
          (((k : ℤ) - 1) * (n : ℤ) - (3 * (k : ℤ) - 4) * (s : ℤ)) := by
  rw [two_mul_andrasfaiQuad]; ring

/-- For `2 ≤ k`, `0 ≤ andrasfaiQuad k n s` for all `n, s : ℕ`. -/
theorem andrasfaiQuad_nonneg {k : ℕ} (hk : 2 ≤ k) (n s : ℕ) :
    0 ≤ andrasfaiQuad k n s := by
  have hkZ : (2 : ℤ) ≤ k := mod_cast hk
  have hid : (k : ℤ) * ((k : ℤ) - 1) * (2 * andrasfaiQuad k n s) =
      ((k : ℤ) * ((k : ℤ) - 1) * n - (k : ℤ) * (3 * k - 4) * s) ^ 2 +
        (k : ℤ) * (3 * k - 4) * (s : ℤ) ^ 2 := by rw [two_mul_andrasfaiQuad]; ring
  have hkk : 0 < (k : ℤ) * ((k : ℤ) - 1) := by nlinarith
  have hrhs : 0 ≤ (k : ℤ) * ((k : ℤ) - 1) * (2 * andrasfaiQuad k n s) := by
    rw [hid]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith) (sq_nonneg _))
  nlinarith

/-- For `2 ≤ k` and `1 ≤ s`, `0 < andrasfaiQuad k n s` for all `n : ℕ`. -/
theorem andrasfaiQuad_pos {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    0 < andrasfaiQuad k n s := by
  have hkZ : (2 : ℤ) ≤ k := mod_cast hk
  have hsZ : (1 : ℤ) ≤ s := mod_cast hs
  have hid : (k : ℤ) * ((k : ℤ) - 1) * (2 * andrasfaiQuad k n s) =
      ((k : ℤ) * ((k : ℤ) - 1) * n - (k : ℤ) * (3 * k - 4) * s) ^ 2 +
        (k : ℤ) * (3 * k - 4) * (s : ℤ) ^ 2 := by rw [two_mul_andrasfaiQuad]; ring
  have hkk : 0 < (k : ℤ) * ((k : ℤ) - 1) := by nlinarith
  have hrhs : 0 < (k : ℤ) * ((k : ℤ) - 1) * (2 * andrasfaiQuad k n s) := by
    rw [hid]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by nlinarith) (by positivity))
  nlinarith

/-- Real cast formula for `SimpleGraph.andrasfaiQuad`. -/
theorem cast_andrasfaiQuad (k n s : ℕ) :
    (andrasfaiQuad k n s : ℝ) =
      ((k : ℝ) * (k - 1) * (n : ℝ) ^ 2 - 2 * k * (3 * k - 4) * n * s +
        (3 * k - 4) * (3 * k - 1) * (s : ℝ) ^ 2) / 2 := by
  have h := congrArg (Int.cast (R := ℝ)) (two_mul_andrasfaiQuad k n s)
  push_cast at h; linarith

/-- Pentagon (`C_5`, Andrásfai (1962)) piece `g_2(n, s) = n² - 4ns + 5s²`. -/
@[simp] theorem andrasfaiQuad_two (n s : ℕ) :
    andrasfaiQuad 2 n s = (n : ℤ) ^ 2 - 4 * n * s + 5 * (s : ℤ) ^ 2 := by
  have h := two_mul_andrasfaiQuad 2 n s; push_cast at h; linarith

/-- Wagner-type (`Γ_3`, Łuczak–Polcyn–Reiher (2021)) piece `g_3(n, s) = 3n² - 15ns + 20s²`. -/
@[simp] theorem andrasfaiQuad_three (n s : ℕ) :
    andrasfaiQuad 3 n s = 3 * (n : ℤ) ^ 2 - 15 * n * s + 20 * (s : ℤ) ^ 2 := by
  have h := two_mul_andrasfaiQuad 3 n s; push_cast at h; linarith

/-- The piecewise Andrásfai extremal upper-bound function `g(n, s) : ℝ`:
* `n * s / 2` for `s ≤ n / 3`,
* `g_k(n, s)` for `k / (3k - 1) * n ≤ s < (k - 1) / (3k - 4) * n` (`k ≥ 2`),
* `⌊n² / 4⌋` for `s ≥ n / 2`. -/
noncomputable def andrasfaiExtremalBound (n s : ℕ) : ℝ :=
  if 3 * s ≤ n then (n : ℝ) * s / 2
  else if n ≤ 2 * s then ((n ^ 2 / 4 : ℕ) : ℝ)
  else (andrasfaiQuad ((s - 1) / (3 * s - n) + 1) n s : ℝ)

/-- Definitional unfolding of `SimpleGraph.andrasfaiExtremalBound`. -/
theorem andrasfaiExtremalBound_def (n s : ℕ) :
    andrasfaiExtremalBound n s =
      if 3 * s ≤ n then (n : ℝ) * s / 2
      else if n ≤ 2 * s then ((n ^ 2 / 4 : ℕ) : ℝ)
      else (andrasfaiQuad ((s - 1) / (3 * s - n) + 1) n s : ℝ) := rfl

/-- Evaluation of `andrasfaiExtremalBound n s` in the small-independence regime `s ≤ n / 3`. -/
theorem andrasfaiExtremalBound_of_le_third {n s : ℕ} (hs : (s : ℝ) ≤ (1 / 3 : ℝ) * n) :
    andrasfaiExtremalBound n s = (n : ℝ) * s / 2 := by
  have h3s : 3 * s ≤ n := by exact_mod_cast (by linarith : 3 * (s : ℝ) ≤ n)
  rw [andrasfaiExtremalBound_def]; split_ifs; rfl

/-- Evaluation of `andrasfaiExtremalBound n s` on `[k / (3k - 1) * n, (k - 1) / (3k - 4) * n)`. -/
theorem andrasfaiExtremalBound_of_mem_Ico {k n s : ℕ} (hk : 2 ≤ k)
    (hlo : (k : ℝ) / (3 * k - 1 : ℝ) * n ≤ s)
    (hhi : (s : ℝ) < ((k : ℝ) - 1) / (3 * k - 4 : ℝ) * n) :
    andrasfaiExtremalBound n s = (andrasfaiQuad k n s : ℝ) := by
  have h3k1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk]
  have h3k4 : (0 : ℝ) < 3 * (k : ℝ) - 4 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk]
  have hlo' : (k : ℝ) * n ≤ (3 * (k : ℝ) - 1) * s := by
    rwa [div_mul_eq_mul_div, div_le_iff₀ h3k1, mul_comm (s : ℝ)] at hlo
  have hhi' : (3 * (k : ℝ) - 4) * s < ((k : ℝ) - 1) * n := by
    rwa [div_mul_eq_mul_div, lt_div_iff₀ h3k4, mul_comm (s : ℝ)] at hhi
  have hlo_Z : (k : ℤ) * n ≤ (3 * (k : ℤ) - 1) * s := by exact_mod_cast hlo'
  have hhi_Z : (3 * (k : ℤ) - 4) * s < ((k : ℤ) - 1) * n := by exact_mod_cast hhi'
  have hkZ : (2 : ℤ) ≤ k := mod_cast hk
  have hn3s : n < 3 * s := by exact_mod_cast (by nlinarith : (n : ℤ) < 3 * s)
  have h2sn : 2 * s < n := by exact_mod_cast (by nlinarith : 2 * (s : ℤ) < n)
  rw [andrasfaiExtremalBound_def]; split_ifs with h1c h2c
  · omega
  · omega
  · have hd : 0 < 3 * s - n := by omega
    have h1 : (k - 1) * (3 * s - n) ≤ s - 1 := by
      zify [(show 1 ≤ k by omega), (show n ≤ 3 * s by omega), (show 1 ≤ s by omega)]; nlinarith
    have h2 : s - 1 < k * (3 * s - n) := by
      zify [(show n ≤ 3 * s by omega), (show 1 ≤ s by omega)]; nlinarith
    have hk_eq : (s - 1) / (3 * s - n) = k - 1 :=
      le_antisymm (Nat.le_pred_of_lt ((Nat.div_lt_iff_lt_mul hd).mpr h2))
        ((Nat.le_div_iff_mul_le hd).mpr h1)
    rw [show (s - 1) / (3 * s - n) + 1 = k by omega]

/-- Evaluation of `andrasfaiExtremalBound n s` in the Mantel–Turán regime `s ≥ n / 2`. -/
theorem andrasfaiExtremalBound_of_half_le {n s : ℕ} (hs : (1 / 2 : ℝ) * n ≤ s) :
    andrasfaiExtremalBound n s = ((n ^ 2 / 4 : ℕ) : ℝ) := by
  have h2s : n ≤ 2 * s := by exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * s)
  rw [andrasfaiExtremalBound_def]
  split_ifs with h3s
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ s = 0 := ⟨by omega, by omega⟩; norm_num
  · rfl

private lemma index_bounds_of_between {n s : ℕ} (hn3s : n < 3 * s) (h2sn : 2 * s < n) :
    let k := (s - 1) / (3 * s - n) + 1
    2 ≤ k ∧ (k : ℝ) / (3 * k - 1 : ℝ) * n ≤ s ∧
      (s : ℝ) < ((k : ℝ) - 1) / (3 * k - 4 : ℝ) * n := by
  dsimp only
  set k := (s - 1) / (3 * s - n) + 1
  have hd : 0 < 3 * s - n := by omega
  have hge1 : 1 ≤ (s - 1) / (3 * s - n) :=
    (Nat.le_div_iff_mul_le hd).mpr (by omega : 1 * (3 * s - n) ≤ s - 1)
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hmul_lo : (k - 1) * (3 * s - n) ≤ s - 1 := by
    rw [show k - 1 = (s - 1) / (3 * s - n) by omega]
    exact Nat.div_mul_le_self (s - 1) (3 * s - n)
  have hmul_hi : s - 1 < k * (3 * s - n) := by
    dsimp [k]; exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hlo_Z : (k : ℤ) * n ≤ (3 * (k : ℤ) - 1) * s := by
    zify [(show n ≤ 3 * s by omega), (show 1 ≤ s by omega)] at hmul_hi
    linarith
  have hhi_Z : (3 * (k : ℤ) - 4) * s < ((k : ℤ) - 1) * n := by
    zify [(show 1 ≤ k by omega), (show n ≤ 3 * s by omega), (show 1 ≤ s by omega)] at hmul_lo
    linarith
  have h3k1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk2]
  have h3k4 : (0 : ℝ) < 3 * (k : ℝ) - 4 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk2]
  refine ⟨hk2, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ h3k1, mul_comm (s : ℝ)]; exact_mod_cast hlo_Z
  · rw [div_mul_eq_mul_div, lt_div_iff₀ h3k4, mul_comm (s : ℝ)]; exact_mod_cast hhi_Z

end AndrasfaiBound

/-! ### 2. Balanced Blow-Up Lower Bound and Critical Densities -/

section BlowupLowerBound

/-- **Balanced blow-up lower bound (Andrásfai (1962); Łuczak–Polcyn–Reiher (2021))**: for every
`2 ≤ k` and all `n, s : ℕ` with `k / (3k - 1) * n ≤ s ≤ (k - 1) / (3k - 4) * n`, a balanced
blow-up of `andrasfaiGraph k` (`Γ_k`) witnesses `g_k(n, s) ≤ ex_3(n, s)`. -/
theorem andrasfaiQuad_le_ramseyTuranNumber_three {k n s : ℕ} (hk : 2 ≤ k)
    (hlo : (k : ℝ) / (3 * k - 1 : ℝ) * n ≤ s)
    (hhi : (s : ℝ) ≤ ((k : ℝ) - 1) / (3 * k - 4 : ℝ) * n) :
    andrasfaiQuad k n s ≤ (ramseyTuranNumber 3 n s : ℤ) := by
  classical
  have h3k1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk]
  have h3k4 : (0 : ℝ) < 3 * (k : ℝ) - 4 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk]
  have hlo' : (k : ℝ) * n ≤ (3 * (k : ℝ) - 1) * s := by
    rwa [div_mul_eq_mul_div, div_le_iff₀ h3k1, mul_comm (s : ℝ)] at hlo
  have hhi' : (3 * (k : ℝ) - 4) * s ≤ ((k : ℝ) - 1) * n := by
    rwa [div_mul_eq_mul_div, le_div_iff₀ h3k4, mul_comm (s : ℝ)] at hhi
  have hlo_Z : (k : ℤ) * n ≤ (3 * (k : ℤ) - 1) * s := by exact_mod_cast hlo'
  have hhi_Z : (3 * (k : ℤ) - 4) * s ≤ ((k : ℤ) - 1) * n := by exact_mod_cast hhi'
  have hkZ : (2 : ℤ) ≤ k := mod_cast hk
  have h3sn : n ≤ 3 * s := by exact_mod_cast (by nlinarith : (n : ℤ) ≤ 3 * s)
  set a_Z : ℤ := ((k : ℤ) - 1) * n - (3 * (k : ℤ) - 4) * s
  have ha_nn : 0 ≤ a_Z := by dsimp [a_Z]; linarith
  set a : ℕ := a_Z.toNat
  have ha_eq : (a : ℤ) = a_Z := Int.toNat_of_nonneg ha_nn
  set b : ℕ := 3 * s - n
  have hb_eq : (b : ℤ) = 3 * (s : ℤ) - n := by dsimp [b]; omega
  have hab : a ≤ b := by
    have : (a : ℤ) ≤ (b : ℤ) := by rw [ha_eq, hb_eq]; dsimp [a_Z]; linarith
    exact_mod_cast this
  set N : ℕ := 3 * k - 1
  let v₀ : Fin N := ⟨0, by dsimp [N]; omega⟩
  let v₁ : Fin N := ⟨k - 1, by dsimp [N]; omega⟩
  let v₂ : Fin N := ⟨2 * k - 1, by dsimp [N]; omega⟩
  let S₀ : Finset (Fin N) := {v₀, v₁, v₂}
  have hv01 : v₀ ≠ v₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀, v₁] at this; omega
  have hv02 : v₀ ≠ v₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀, v₂] at this; omega
  have hv12 : v₁ ≠ v₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [v₁, v₂] at this; omega
  have hcard_S₀ : #S₀ = 3 := by
    dsimp [S₀]
    rw [Finset.card_insert_of_notMem (by simp [hv01, hv02]), Finset.card_pair hv12]
  have hc_in : #{u : Fin N | u ∈ S₀} = 3 := by
    rw [show ({u : Fin N | u ∈ S₀} : Finset (Fin N)) = S₀ by ext u; simp, hcard_S₀]
  have hcard_S₀c : #(Finset.univ.filter fun u : Fin N ↦ u ∉ S₀) = 3 * k - 4 := by
    rw [show (Finset.univ.filter fun u : Fin N ↦ u ∉ S₀) = S₀ᶜ by ext u; simp,
      Finset.card_compl, Fintype.card_fin, hcard_S₀]
    dsimp [N]; omega
  let w : Fin N → ℕ := fun u ↦ if u ∈ S₀ then a else b
  let B := (PaperLib.SimpleGraph.andrasfaiGraph k).comap
    (Sigma.fst : (Σ u : Fin N, Fin (w u)) → Fin N)
  have hcard_B : Fintype.card (Σ u : Fin N, Fin (w u)) = n := by
    have hsum : ∑ u : Fin N, w u = 3 * a + (3 * k - 4) * b := by
      dsimp [w]; rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hc_in, hcard_S₀c]
      simp
    have hZ : ((3 * a + (3 * k - 4) * b : ℕ) : ℤ) = n := by
      push_cast; rw [Nat.cast_sub (by omega : 4 ≤ 3 * k), ha_eq, hb_eq]; dsimp [a_Z]; ring
    simp only [Fintype.card_sigma, Fintype.card_fin, hsum]; exact_mod_cast hZ
  have hcf_B : B.CliqueFree 3 :=
    cliqueFree_comap _ (PaperLib.SimpleGraph.cliqueFree_three_andrasfaiGraph k)
  have hind_B : B.indepNum ≤ s := by
    refine indepNum_comap_sigma_fst_le (PaperLib.SimpleGraph.andrasfaiGraph k) w fun J hJ ↦ ?_
    obtain ⟨x, hx⟩ :=
      PaperLib.SimpleGraph.exists_subset_andrasfaiInterval_of_isIndepSet (by omega : 1 ≤ k) hJ
    set I : Finset (Fin N) := (PaperLib.SimpleGraph.andrasfaiInterval k x).toFinset
    have hsub : J ⊆ I := fun u hu ↦ Set.mem_toFinset.mpr (hx hu)
    have hI_card : #I = k :=
      PaperLib.SimpleGraph.card_toFinset_andrasfaiInterval (by omega : 1 ≤ k) x
    have hmeet : ∃ u₀ ∈ I, u₀ ∈ S₀ := by
      have hx_lt := x.isLt
      rcases eq_or_ne x.val 0 with hx0 | hx0
      · refine ⟨v₀, Set.mem_toFinset.mpr
            (PaperLib.SimpleGraph.mem_andrasfaiInterval_iff.mpr ?_), by simp [S₀]⟩
        dsimp [v₀]; rw [hx0, Nat.sub_zero, Nat.zero_add, Nat.mod_self]; omega
      · rcases le_or_gt x.val (k - 1) with hx1 | hx1
        · refine ⟨v₁, Set.mem_toFinset.mpr
              (PaperLib.SimpleGraph.mem_andrasfaiInterval_iff.mpr ?_), by simp [S₀]⟩
          dsimp [v₁]
          rw [show k - 1 + (3 * k - 1) - x.val = (3 * k - 1) + (k - 1 - x.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        · rcases le_or_gt x.val (2 * k - 1) with hx2 | hx2
          · refine ⟨v₂, Set.mem_toFinset.mpr
                (PaperLib.SimpleGraph.mem_andrasfaiInterval_iff.mpr ?_), by simp [S₀]⟩
            dsimp [v₂]
            rw [show 2 * k - 1 + (3 * k - 1) - x.val = (3 * k - 1) + (2 * k - 1 - x.val) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
          · refine ⟨v₀, Set.mem_toFinset.mpr
                (PaperLib.SimpleGraph.mem_andrasfaiInterval_iff.mpr ?_), by simp [S₀]⟩
            dsimp [v₀]; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨u₀, hu₀I, hu₀S⟩ := hmeet
    have hsum_I : ∑ u ∈ I, w u ≤ a + (k - 1) * b := by
      rw [← Finset.add_sum_erase I w hu₀I]
      have hw0 : w u₀ = a := by dsimp [w]; split_ifs; rfl
      have hle_b : ∀ u ∈ I.erase u₀, w u ≤ b := fun u _ ↦ by dsimp [w]; split_ifs <;> omega
      have her_card : #(I.erase u₀) = k - 1 := by rw [Finset.card_erase_of_mem hu₀I, hI_card]
      calc w u₀ + ∑ u ∈ I.erase u₀, w u
          ≤ a + ∑ _u ∈ I.erase u₀, b := by
              rw [hw0]; exact Nat.add_le_add_left (Finset.sum_le_sum hle_b) a
        _ = a + (k - 1) * b := by rw [Finset.sum_const, her_card, smul_eq_mul]
    have hab_s : a + (k - 1) * b = s := by
      have hZ : ((a + (k - 1) * b : ℕ) : ℤ) = s := by
        push_cast; rw [Nat.cast_sub (by omega : 1 ≤ k), ha_eq, hb_eq]; dsimp [a_Z]; ring
      exact_mod_cast hZ
    exact (Finset.sum_le_sum_of_subset hsub).trans (hsum_I.trans_eq hab_s)
  have hedges_B : andrasfaiQuad k n s ≤ (#B.edgeFinset : ℤ) := by
    suffices 2 * andrasfaiQuad k n s = ((2 * #B.edgeFinset : ℕ) : ℤ) by push_cast at this; linarith
    rw [two_mul_card_edgeFinset_comap_sigma_fst (PaperLib.SimpleGraph.andrasfaiGraph k) w]
    push_cast
    set cZ : ℤ := (b : ℤ) - a
    let δ : Fin N → ℤ := fun u ↦ if u ∈ S₀ then 1 else 0
    have hwZ : ∀ u : Fin N, (w u : ℤ) = (b : ℤ) - cZ * δ u := fun u ↦ by
      dsimp [w, δ, cZ]; split_ifs <;> ring
    have hterm : ∀ u v : Fin N,
        (if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then
            (w u : ℤ) * (w v : ℤ) else 0) =
          (b : ℤ) ^ 2 * (if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then 1 else 0) -
            (b : ℤ) * cZ *
              (δ u * if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then 1 else 0) -
            (b : ℤ) * cZ *
              (δ v * if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then 1 else 0) +
            cZ ^ 2 *
              (if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then δ u * δ v else 0) :=
      fun u v ↦ by rw [hwZ u, hwZ v]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hdeg_one : ∀ u : Fin N,
        (∑ v : Fin N,
          if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then (1 : ℤ) else 0) = k :=
      fun u ↦ by
      have hd := PaperLib.SimpleGraph.degree_andrasfaiGraph (by omega : 1 ≤ k) u
      rw [← card_neighborFinset_eq_degree] at hd
      rw [Finset.sum_boole]
      have hflt : (Finset.univ.filter fun v : Fin N ↦
          (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v) =
          (PaperLib.SimpleGraph.andrasfaiGraph k).neighborFinset u := by
        ext v; simp [mem_neighborFinset]
      rw [hflt, hd]
    have hsum1 : (∑ u : Fin N, ∑ v : Fin N,
        (b : ℤ) ^ 2 * if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then 1 else 0) =
          (k : ℤ) * (3 * (k : ℤ) - 1) * (b : ℤ) ^ 2 := by
      simp_rw [← Finset.mul_sum, hdeg_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; dsimp [N]; rw [Nat.cast_sub (by omega : 1 ≤ 3 * k)]; push_cast; ring
    have hsum_δ : ∑ u : Fin N, δ u = 3 := by
      dsimp [δ]; rw [Finset.sum_boole, hc_in]; rfl
    have hsum2 : (∑ u : Fin N, ∑ v : Fin N,
        (b : ℤ) * cZ * (δ u * if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then 1 else 0)) =
          3 * (k : ℤ) * (b : ℤ) * cZ := by
      have hinner : ∀ u : Fin N,
          (∑ v : Fin N, (b : ℤ) * cZ *
              (δ u * if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then 1 else 0)) =
            ((b : ℤ) * cZ * k) * δ u := fun u ↦ by
        simp_rw [← mul_assoc, ← Finset.mul_sum, hdeg_one]; ring
      simp_rw [hinner, ← Finset.mul_sum, hsum_δ]; ring
    have hsum3 : (∑ u : Fin N, ∑ v : Fin N,
        (b : ℤ) * cZ * (δ v * if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then 1 else 0)) =
          3 * (k : ℤ) * (b : ℤ) * cZ := by
      rw [Finset.sum_comm]
      have hsym : ∀ v u : Fin N,
          (if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then (1 : ℤ) else 0) =
            if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj v u then 1 else 0 := fun v u ↦ by
        by_cases h : (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v
        · have h' : (PaperLib.SimpleGraph.andrasfaiGraph k).Adj v u :=
            (PaperLib.SimpleGraph.andrasfaiGraph k).adj_symm h
          split_ifs; rfl
        · have h' : ¬ (PaperLib.SimpleGraph.andrasfaiGraph k).Adj v u :=
            fun hv ↦ h ((PaperLib.SimpleGraph.andrasfaiGraph k).adj_symm hv)
          split_ifs; rfl
      simp_rw [hsym]; exact hsum2
    have hadj01 : ¬ (PaperLib.SimpleGraph.andrasfaiGraph k).Adj v₀ v₁ := by
      rw [PaperLib.SimpleGraph.andrasfaiGraph_adj]; dsimp [v₀, v₁]; omega
    have hadj02 : (PaperLib.SimpleGraph.andrasfaiGraph k).Adj v₀ v₂ := by
      rw [PaperLib.SimpleGraph.andrasfaiGraph_adj]; dsimp [v₀, v₂]; omega
    have hadj12 : (PaperLib.SimpleGraph.andrasfaiGraph k).Adj v₁ v₂ := by
      rw [PaperLib.SimpleGraph.andrasfaiGraph_adj]; dsimp [v₁, v₂]; omega
    have hsum4 : (∑ u : Fin N, ∑ v : Fin N,
        cZ ^ 2 * if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then δ u * δ v else 0) =
          4 * cZ ^ 2 := by
      simp_rw [← Finset.mul_sum]
      suffices (∑ u : Fin N, ∑ v : Fin N,
          if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then δ u * δ v else 0) = 4 by
        rw [this]; ring
      have hS_outer : (∑ u : Fin N, ∑ v : Fin N,
          if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then δ u * δ v else 0) =
          ∑ u ∈ S₀, ∑ v ∈ S₀,
            if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then (1 : ℤ) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S₀)]
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [← Finset.sum_subset (Finset.subset_univ S₀)]
          · refine Finset.sum_congr rfl fun v hv ↦ ?_
            dsimp [δ]; split_ifs <;> tauto
          · intro v _ hv; dsimp [δ]; split_ifs <;> ring
        · intro u _ hu; refine Finset.sum_eq_zero fun v _ ↦ ?_
          dsimp [δ]; split_ifs <;> ring
      let e : Fin N → Fin N → ℤ := fun u v ↦
        if (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v then 1 else 0
      change (∑ u : Fin N, ∑ v : Fin N, _) = 4
      rw [hS_outer]; change ∑ u ∈ S₀, ∑ v ∈ S₀, e u v = 4; dsimp [S₀]
      have hpair_sum : ∀ f : Fin N → ℤ,
          ∑ x ∈ ({v₀, v₁, v₂} : Finset (Fin N)), f x = f v₀ + f v₁ + f v₂ := fun f ↦ by
        rw [Finset.sum_insert (by simp [hv01, hv02]), Finset.sum_pair hv12]; ring
      rw [hpair_sum, hpair_sum, hpair_sum, hpair_sum]
      have he0 : ∀ {u v : Fin N}, ¬ (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v → e u v = 0 :=
        fun hn ↦ by dsimp [e]; split_ifs; rfl
      have he1 : ∀ {u v : Fin N}, (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u v → e u v = 1 :=
        fun hp ↦ by dsimp [e]; split_ifs; rfl
      have hloop : ∀ u : Fin N, ¬ (PaperLib.SimpleGraph.andrasfaiGraph k).Adj u u :=
        fun u h ↦ h.ne rfl
      rw [he0 (hloop v₀), he0 (hloop v₁), he0 (hloop v₂), he0 hadj01,
        he0 fun h ↦ hadj01 ((PaperLib.SimpleGraph.andrasfaiGraph k).adj_symm h),
        he1 hadj02, he1 ((PaperLib.SimpleGraph.andrasfaiGraph k).adj_symm hadj02),
        he1 hadj12, he1 ((PaperLib.SimpleGraph.andrasfaiGraph k).adj_symm hadj12)]
      norm_num
    rw [hsum1, hsum2, hsum3, hsum4, two_mul_andrasfaiQuad]
    dsimp [cZ]; rw [ha_eq, hb_eq]; dsimp [a_Z]; ring
  exact hedges_B.trans
    (Int.ofNat_le.mpr (hcard_B ▸ card_edgeFinset_le_ramseyTuranNumber hcf_B hind_B))

/-- Global lower bound `g(n, s) ≤ ex_3(n, s)` for all `n, s` with `n / 3 < s`
(Andrásfai (1962); Łuczak–Polcyn–Reiher (2021)). -/
theorem andrasfaiExtremalBound_le_ramseyTuranNumber_three {n s : ℕ}
    (hs : (1 / 3 : ℝ) * n < s) :
    andrasfaiExtremalBound n s ≤ (ramseyTuranNumber 3 n s : ℝ) := by
  have hn_lt_3s : n < 3 * s := by exact_mod_cast (by linarith : (n : ℝ) < 3 * s)
  rw [andrasfaiExtremalBound_def]; split_ifs with h3s h2s
  · omega
  · rw [ramseyTuranNumber_three_eq_of_le_two_mul h2s]
  · push Not at h2s
    rcases index_bounds_of_between hn_lt_3s h2s with ⟨hk2, hlo, hhi⟩
    exact_mod_cast andrasfaiQuad_le_ramseyTuranNumber_three hk2 hlo hhi.le

/-- For any finite vertex type `V` with `Fintype.card V < 3 * s` (or `Fintype.card V = 0`), there
exists a triangle-free simple graph on `V` whose independence number is at most `s`. -/
theorem exists_cliqueFree_three_indepNum_le_of_lt_three_mul {V : Type*} [Fintype V] {s : ℕ}
    (h : Fintype.card V < 3 * s ∨ Fintype.card V = 0) :
    ∃ G : SimpleGraph V, G.CliqueFree 3 ∧ G.indepNum ≤ s := by
  rcases le_or_gt (Fintype.card V) (2 * s) with hle | hgt
  · exact exists_cliqueFree_three_indepNum_le_of_le_two_mul hle
  · have hn3s : Fintype.card V < 3 * s := by rcases h with h1 | h0 <;> omega
    rcases index_bounds_of_between hn3s hgt with ⟨hk2, hlo, hhi⟩
    have hpos_Z : (0 : ℤ) < (ramseyTuranNumber 3 (Fintype.card V) s : ℤ) :=
      (andrasfaiQuad_pos hk2 (Fintype.card V) (by omega)).trans_le
        (andrasfaiQuad_le_ramseyTuranNumber_three hk2 hlo hhi.le)
    obtain ⟨G, _, hcf, hind, -⟩ := lt_ramseyTuranNumber_iff.mp (by exact_mod_cast hpos_Z)
    exact ⟨G, hcf, hind⟩

/-- Exact Ramsey–Turán density at every critical Andrásfai point `α = k / (3k - 1)` (`k ≥ 1`):
`f_3(k / (3k - 1)) = k / (3k - 1)`. -/
theorem ramseyTuranDensity_three_critical {k : ℕ} (hk : 1 ≤ k) :
    ramseyTuranDensity 3 ((k : ℝ) / (3 * k - 1 : ℝ)) = (k : ℝ) / (3 * k - 1 : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · norm_num; exact ramseyTuranDensity_three_eq_half_of_half_le le_rfl
  · set α : ℝ := (k : ℝ) / (3 * k - 1 : ℝ)
    have h3k1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk2]
    have hα_nn : 0 ≤ α := by dsimp [α]; positivity
    refine le_antisymm (ramseyTuranDensity_three_le hα_nn) ?_
    set N : ℕ := 3 * k - 1
    have hN_pos : 0 < N := by dsimp [N]; omega
    have hN_real : (N : ℝ) = 3 * (k : ℝ) - 1 := by
      dsimp [N]; rw [Nat.cast_sub (by omega : 1 ≤ 3 * k)]; push_cast; rfl
    let f : ℕ → ℕ := fun m ↦ m * N
    have hf_top : Tendsto f atTop atTop :=
      tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_right m hN_pos) tendsto_id
    have hsubseq := (tendsto_ramseyTuranDensity 3 α).comp hf_top
    have hlo_lim : Tendsto (fun m : ℕ ↦ α * ((f m : ℝ) / ((f m : ℝ) - 1))) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.mul (tendsto_nat_div_pred.comp hf_top)
    refine le_of_tendsto_of_tendsto hlo_lim hsubseq ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hfl_eq : ⌊α * (f m : ℝ)⌋₊ = m * k := by
      have hmul : α * (f m : ℝ) = ((m * k : ℕ) : ℝ) := by
        dsimp [α, f]; rw [← hN_real]; push_cast
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [hmul, Nat.floor_natCast]
    dsimp only [Function.comp_def]; rw [hfl_eq]
    have h3k4 : (0 : ℝ) < 3 * (k : ℝ) - 4 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk2]
    have h1 : (k : ℝ) / (3 * k - 1 : ℝ) * (f m : ℝ) ≤ ((m * k : ℕ) : ℝ) := by
      dsimp [f]; rw [← hN_real]; push_cast
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact le_of_eq (by field_simp)
    have h2 : ((m * k : ℕ) : ℝ) ≤ ((k : ℝ) - 1) / (3 * k - 4 : ℝ) * (f m : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h3k4]; dsimp [f]; push_cast
      rw [hN_real]; nlinarith [show (0 : ℝ) ≤ m by positivity]
    have hgk : (andrasfaiQuad k (f m) (m * k) : ℝ) ≤
        (ramseyTuranNumber 3 (f m) (m * k) : ℝ) :=
      mod_cast andrasfaiQuad_le_ramseyTuranNumber_three hk2 h1 h2
    have hgk_eq : (andrasfaiQuad k (f m) (m * k) : ℝ) =
        ((f m : ℝ) * ((m * k : ℕ) : ℝ)) / 2 := by
      have hZ := congrArg (Int.cast (R := ℝ)) (two_mul_andrasfaiQuad_eq_add_mul k (f m) (m * k))
      push_cast at hZ ⊢
      have hzero : (k : ℝ) * (f m : ℝ) - (3 * (k : ℝ) - 1) * ((m : ℝ) * k) = 0 := by
        dsimp [f]; push_cast; rw [hN_real]; ring
      rw [hzero, zero_mul, add_zero] at hZ; linarith
    have hfm2 : 2 ≤ f m := by dsimp [f, N]; nlinarith
    have hc2_pos : (0 : ℝ) < ((f m).choose 2 : ℝ) := mod_cast Nat.choose_pos hfm2
    calc α * ((f m : ℝ) / ((f m : ℝ) - 1))
        = (andrasfaiQuad k (f m) (m * k) : ℝ) / ((f m).choose 2 : ℝ) := by
            rw [hgk_eq, Nat.cast_choose_two]; dsimp [α, f]; rw [← hN_real]; push_cast
            have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hfm1 : (m : ℝ) * (N : ℝ) - 1 ≠ 0 := by
              linarith [show (2 : ℝ) ≤ (m : ℝ) * (N : ℝ) from mod_cast hfm2]
            field_simp
      _ ≤ (ramseyTuranNumber 3 (f m) (m * k) : ℝ) / ((f m).choose 2 : ℝ) :=
            div_le_div_of_nonneg_right hgk hc2_pos.le

/-- Asymptotic convergence at critical Andrásfai thresholds `α = k / (3k - 1)` (`k ≥ 1`):
`ex_3(n, ⌊k / (3k - 1) * n⌋) / n.choose 2 → k / (3k - 1)` as `n → ∞`. -/
theorem tendsto_ramseyTuranNumber_three_critical {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ ↦
        (ramseyTuranNumber 3 n ⌊((k : ℝ) / (3 * k - 1 : ℝ)) * n⌋₊ : ℝ) / (n.choose 2 : ℝ))
      atTop (𝓝 ((k : ℝ) / (3 * k - 1 : ℝ))) := by
  convert tendsto_ramseyTuranDensity 3 ((k : ℝ) / (3 * k - 1 : ℝ)) using 2
  exact (ramseyTuranDensity_three_critical hk).symm

end BlowupLowerBound

/-! ### 3. Unconditional Bound Outside Critical Intervals and Minimum Representation -/

section OutsideInterval

private lemma mul_factors_nonneg_of_notMem_Ioo {k n s : ℕ} (hk : 2 ≤ k)
    (hs : (s : ℝ) ∉ Set.Ioo ((k : ℝ) / (3 * k - 1 : ℝ) * n)
      (((k : ℝ) - 1) / (3 * k - 4 : ℝ) * n)) :
    0 ≤ ((k : ℤ) * n - (3 * (k : ℤ) - 1) * s) * (((k : ℤ) - 1) * n - (3 * (k : ℤ) - 4) * s) := by
  have h3k1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk]
  have h3k4 : (0 : ℝ) < 3 * (k : ℝ) - 4 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk]
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hs
  rcases hs with hle | hge
  · have h1 : (3 * (k : ℝ) - 1) * s ≤ (k : ℝ) * n := by
      rwa [div_mul_eq_mul_div, le_div_iff₀ h3k1, mul_comm (s : ℝ)] at hle
    have hf1 : 0 ≤ (k : ℤ) * n - (3 * (k : ℤ) - 1) * s := by
      linarith [show (3 * (k : ℤ) - 1) * s ≤ (k : ℤ) * n from mod_cast h1]
    have hf2 : 0 ≤ ((k : ℤ) - 1) * n - (3 * (k : ℤ) - 4) * s := by
      have hkZ : (2 : ℤ) ≤ k := mod_cast hk
      nlinarith [show (0 : ℤ) ≤ n by positivity, show (0 : ℤ) ≤ s by positivity]
    exact mul_nonneg hf1 hf2
  · have h2 : ((k : ℝ) - 1) * n ≤ (3 * (k : ℝ) - 4) * s := by
      rwa [div_mul_eq_mul_div, div_le_iff₀ h3k4, mul_comm (s : ℝ)] at hge
    have hf2 : ((k : ℤ) - 1) * n - (3 * (k : ℤ) - 4) * s ≤ 0 := by
      linarith [show ((k : ℤ) - 1) * n ≤ (3 * (k : ℤ) - 4) * s from mod_cast h2]
    have hf1 : (k : ℤ) * n - (3 * (k : ℤ) - 1) * s ≤ 0 := by
      have hkZ : (2 : ℤ) ≤ k := mod_cast hk
      nlinarith [show (0 : ℤ) ≤ n by positivity, show (0 : ℤ) ≤ s by positivity]
    exact mul_nonneg_of_nonpos_of_nonpos hf1 hf2

/-- Outside the open interval `(k / (3k - 1) * n, (k - 1) / (3k - 4) * n)`, the quadratic bound
`ex_3(n, s) ≤ g_k(n, s)` holds unconditionally (`2 ≤ k`). -/
theorem ramseyTuranNumber_three_le_andrasfaiQuad_of_notMem_Ioo {k n s : ℕ} (hk : 2 ≤ k)
    (hs : (s : ℝ) ∉ Set.Ioo ((k : ℝ) / (3 * k - 1 : ℝ) * n)
      (((k : ℝ) - 1) / (3 * k - 4 : ℝ) * n)) :
    (ramseyTuranNumber 3 n s : ℤ) ≤ andrasfaiQuad k n s := by
  have htriv : 2 * (ramseyTuranNumber 3 n s : ℤ) ≤ (n : ℤ) * s :=
    mod_cast two_mul_ramseyTuranNumber_three_le n s
  linarith [two_mul_andrasfaiQuad_eq_add_mul k n s, mul_factors_nonneg_of_notMem_Ioo hk hs]

/-- If `s ∉ (k / (3k - 1) * n, (k - 1) / (3k - 4) * n)` (`2 ≤ k`), equality
`ex_3(n, s) = g_k(n, s)` can hold only at the endpoints `s = k / (3k - 1) * n` or
`s = (k - 1) / (3k - 4) * n`. -/
theorem eq_or_eq_of_ramseyTuranNumber_three_eq_andrasfaiQuad {k n s : ℕ} (hk : 2 ≤ k)
    (hs : (s : ℝ) ∉ Set.Ioo ((k : ℝ) / (3 * k - 1 : ℝ) * n)
      (((k : ℝ) - 1) / (3 * k - 4 : ℝ) * n))
    (heq : (ramseyTuranNumber 3 n s : ℤ) = andrasfaiQuad k n s) :
    (s : ℝ) = (k : ℝ) / (3 * k - 1 : ℝ) * n ∨
      (s : ℝ) = ((k : ℝ) - 1) / (3 * k - 4 : ℝ) * n := by
  have htriv : 2 * (ramseyTuranNumber 3 n s : ℤ) ≤ (n : ℤ) * s :=
    mod_cast two_mul_ramseyTuranNumber_three_le n s
  have hprod_zero :
      ((k : ℤ) * n - (3 * (k : ℤ) - 1) * s) * (((k : ℤ) - 1) * n - (3 * (k : ℤ) - 4) * s) = 0 := by
    linarith [two_mul_andrasfaiQuad_eq_add_mul k n s, mul_factors_nonneg_of_notMem_Ioo hk hs]
  have h3k1 : (3 * (k : ℝ) - 1) ≠ 0 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk]
  have h3k4 : (3 * (k : ℝ) - 4) ≠ 0 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk]
  rcases mul_eq_zero.mp hprod_zero with hf1 | hf2
  · left
    have hR : (k : ℝ) * n = (3 * (k : ℝ) - 1) * s :=
      mod_cast (sub_eq_zero.mp hf1)
    rw [div_mul_eq_mul_div, eq_div_iff h3k1]; linarith
  · right
    have hR : ((k : ℝ) - 1) * n = (3 * (k : ℝ) - 4) * s :=
      mod_cast (sub_eq_zero.mp hf2)
    rw [div_mul_eq_mul_div, eq_div_iff h3k4]; linarith

/-- For `n / 3 < s < n / 2`, `andrasfaiExtremalBound n s` is the least element of
`{(andrasfaiQuad k n s : ℝ) | 2 ≤ k}`. -/
theorem isLeast_andrasfaiQuad_Ici_two {n s : ℕ}
    (hlo : (1 / 3 : ℝ) * n < s) (hhi : (s : ℝ) < (1 / 2 : ℝ) * n) :
    IsLeast ((fun k : ℕ ↦ (andrasfaiQuad k n s : ℝ)) '' Set.Ici 2)
      (andrasfaiExtremalBound n s) := by
  have hn3s : n < 3 * s := by exact_mod_cast (by linarith : (n : ℝ) < 3 * s)
  have h2sn : 2 * s < n := by exact_mod_cast (by linarith : 2 * (s : ℝ) < n)
  set k₀ : ℕ := (s - 1) / (3 * s - n) + 1
  rcases index_bounds_of_between hn3s h2sn with ⟨hk₀2, hk₀_lo, hk₀_hi⟩
  have hval : andrasfaiExtremalBound n s = (andrasfaiQuad k₀ n s : ℝ) :=
    andrasfaiExtremalBound_of_mem_Ico hk₀2 hk₀_lo hk₀_hi
  refine ⟨⟨k₀, hk₀2, hval.symm⟩, ?_⟩
  rintro _ ⟨k, hk2, rfl⟩
  dsimp only; rw [hval]; norm_cast
  rcases eq_or_ne k k₀ with rfl | hne
  · exact le_rfl
  · have hnotMem : (s : ℝ) ∉ Set.Ioo ((k : ℝ) / (3 * k - 1 : ℝ) * n)
        (((k : ℝ) - 1) / (3 * k - 4 : ℝ) * n) := by
      intro ⟨hs1, hs2⟩
      rcases lt_trichotomy k k₀ with hlt | rfl | hgt
      · have hk1 : k + 1 ≤ k₀ := hlt
        have hmono : (k : ℝ) / (3 * k - 1 : ℝ) * n ≥ ((k₀ : ℝ) - 1) / (3 * k₀ - 4 : ℝ) * n := by
          have h3k1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk2]
          have h3k04 : (0 : ℝ) < 3 * (k₀ : ℝ) - 4 := by
            linarith [show (2 : ℝ) ≤ k₀ from mod_cast hk₀2]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
          rw [div_le_div_iff₀ h3k04 h3k1]
          have hk1R : (k : ℝ) + 1 ≤ k₀ := mod_cast hk1
          nlinarith
        linarith
      · exact hne rfl
      · have hk1 : k₀ + 1 ≤ k := hgt
        have hmono : ((k : ℝ) - 1) / (3 * k - 4 : ℝ) * n ≤ (k₀ : ℝ) / (3 * k₀ - 1 : ℝ) * n := by
          have h3k4 : (0 : ℝ) < 3 * (k : ℝ) - 4 := by linarith [show (2 : ℝ) ≤ k from mod_cast hk2]
          have h3k01 : (0 : ℝ) < 3 * (k₀ : ℝ) - 1 := by
            linarith [show (2 : ℝ) ≤ k₀ from mod_cast hk₀2]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
          rw [div_le_div_iff₀ h3k4 h3k01]
          have hk1R : (k₀ : ℝ) + 1 ≤ k := mod_cast hk1
          nlinarith
        linarith
    exact (andrasfaiQuad_le_ramseyTuranNumber_three hk₀2 hk₀_lo hk₀_hi.le).trans
      (ramseyTuranNumber_three_le_andrasfaiQuad_of_notMem_Ioo hk2 hnotMem)

/-- Pointwise minimum representation `g(n, s) = inf_{k ≥ 2} g_k(n, s)` for `n / 3 < s < n / 2`. -/
theorem sInf_andrasfaiQuad_Ici_two {n s : ℕ}
    (hlo : (1 / 3 : ℝ) * n < s) (hhi : (s : ℝ) < (1 / 2 : ℝ) * n) :
    sInf ((fun k : ℕ ↦ (andrasfaiQuad k n s : ℝ)) '' Set.Ici 2) =
      andrasfaiExtremalBound n s :=
  (isLeast_andrasfaiQuad_Ici_two hlo hhi).csInf_eq

end OutsideInterval

/-! ### 4. The Andrásfai–Łuczak–Polcyn–Reiher Conjectures and Conditional Density -/

section Conjecture

/-- **Andrásfai–Łuczak–Polcyn–Reiher finite Ramsey–Turán conjecture**: for all `0 ≤ s ≤ n`,
`ex_3(n, s) ≤ g(n, s)`. -/
def AndrasfaiRamseyTuranConjecture : Prop :=
  ∀ n s : ℕ, s ≤ n → (ramseyTuranNumber 3 n s : ℝ) ≤ andrasfaiExtremalBound n s

/-- Definitional unfolding of `SimpleGraph.AndrasfaiRamseyTuranConjecture`. -/
theorem andrasfaiRamseyTuranConjecture_def :
    AndrasfaiRamseyTuranConjecture =
      (∀ n s : ℕ, s ≤ n → (ramseyTuranNumber 3 n s : ℝ) ≤ andrasfaiExtremalBound n s) := rfl

/-- Normalized asymptotic Andrásfai density piece
`f_k(α) = k(k - 1) - 2k(3k - 4)α + (3k - 4)(3k - 1)α²`. -/
def andrasfaiDensityPiece (k : ℕ) (α : ℝ) : ℝ :=
  (k : ℝ) * (k - 1) - 2 * k * (3 * k - 4) * α + (3 * k - 4) * (3 * k - 1) * α ^ 2

/-- Definitional unfolding of `SimpleGraph.andrasfaiDensityPiece`. -/
theorem andrasfaiDensityPiece_def (k : ℕ) (α : ℝ) :
    andrasfaiDensityPiece k α =
      (k : ℝ) * (k - 1) - 2 * k * (3 * k - 4) * α + (3 * k - 4) * (3 * k - 1) * α ^ 2 := rfl

/-- Factored identity `f_k(α) = α + (k - (3k - 1)α)((k - 1) - (3k - 4)α)`. -/
theorem andrasfaiDensityPiece_eq_add_mul (k : ℕ) (α : ℝ) :
    andrasfaiDensityPiece k α =
      α + ((k : ℝ) - (3 * k - 1) * α) * (((k : ℝ) - 1) - (3 * k - 4) * α) := by
  rw [andrasfaiDensityPiece_def]; ring

/-- Pentagon (`C_5`) asymptotic density piece `f_2(α) = 2 - 8α + 10α²`. -/
@[simp] theorem andrasfaiDensityPiece_two (α : ℝ) :
    andrasfaiDensityPiece 2 α = 2 - 8 * α + 10 * α ^ 2 := by
  rw [andrasfaiDensityPiece_def]; ring

/-- Wagner-type (`Γ_3`) asymptotic density piece `f_3(α) = 6 - 30α + 40α²`. -/
@[simp] theorem andrasfaiDensityPiece_three (α : ℝ) :
    andrasfaiDensityPiece 3 α = 6 - 30 * α + 40 * α ^ 2 := by
  rw [andrasfaiDensityPiece_def]; ring

private lemma continuous_andrasfaiDensityPiece (k : ℕ) :
    Continuous (andrasfaiDensityPiece k) := by
  unfold andrasfaiDensityPiece; fun_prop

/-- The conjectured triangle-free Ramsey–Turán density function `f*(α)` on `(0, 1]`:
* `α` for `α ≤ 1 / 3`,
* `f_k(α)` for `α ∈ [k / (3k - 1), (k - 1) / (3k - 4))` (`k ≥ 2`),
* `1 / 2` for `α ≥ 1 / 2`. -/
noncomputable def andrasfaiDensity (α : ℝ) : ℝ :=
  if α ≤ 1 / 3 then α
  else if 1 / 2 ≤ α then 1 / 2
  else andrasfaiDensityPiece (⌈α / (3 * α - 1)⌉₊) α

/-- Definitional unfolding of `SimpleGraph.andrasfaiDensity`. -/
theorem andrasfaiDensity_def (α : ℝ) :
    andrasfaiDensity α =
      if α ≤ 1 / 3 then α
      else if 1 / 2 ≤ α then 1 / 2
      else andrasfaiDensityPiece (⌈α / (3 * α - 1)⌉₊) α := rfl

/-- Evaluation of `andrasfaiDensity α` for `α ≤ 1 / 3`. -/
theorem andrasfaiDensity_of_le_third {α : ℝ} (hα : α ≤ 1 / 3) :
    andrasfaiDensity α = α := by rw [andrasfaiDensity_def]; split_ifs; rfl

/-- Evaluation of `andrasfaiDensity α` for `1 / 2 ≤ α`. -/
theorem andrasfaiDensity_of_half_le {α : ℝ} (hα : 1 / 2 ≤ α) :
    andrasfaiDensity α = 1 / 2 := by
  rw [andrasfaiDensity_def]; split_ifs <;> linarith

/-- Evaluation of `andrasfaiDensity α` on `[k / (3k - 1), (k - 1) / (3k - 4))` (`k ≥ 2`). -/
theorem andrasfaiDensity_of_mem_Ico {k : ℕ} {α : ℝ} (hk : 2 ≤ k)
    (hlo : (k : ℝ) / (3 * k - 1 : ℝ) ≤ α)
    (hhi : α < ((k : ℝ) - 1) / (3 * k - 4 : ℝ)) :
    andrasfaiDensity α = andrasfaiDensityPiece k α := by
  have hkR : (2 : ℝ) ≤ k := mod_cast hk
  have h3k1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith
  have h3k4 : (0 : ℝ) < 3 * (k : ℝ) - 4 := by linarith
  have hlo' : (k : ℝ) ≤ (3 * (k : ℝ) - 1) * α := by rwa [div_le_iff₀ h3k1, mul_comm α] at hlo
  have hhi' : (3 * (k : ℝ) - 4) * α < (k : ℝ) - 1 := by rwa [lt_div_iff₀ h3k4, mul_comm α] at hhi
  have hα_gt : 1 / 3 < α := by nlinarith
  have hα_lt : α < 1 / 2 := by nlinarith
  have hd : 0 < 3 * α - 1 := by linarith
  have hceil : ⌈α / (3 * α - 1)⌉₊ = k := by
    refine le_antisymm (Nat.ceil_le.mpr ?_) ?_
    · rw [div_le_iff₀ hd]; linarith
    · have hgt : ((k - 1 : ℕ) : ℝ) < α / (3 * α - 1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, lt_div_iff₀ hd]; linarith
      have hsucc := Nat.succ_le_of_lt (Nat.lt_ceil.mpr hgt); omega
  rw [andrasfaiDensity_def]; split_ifs
  · linarith
  · linarith
  · rw [hceil]

/-- **Andrásfai–Łuczak–Polcyn–Reiher asymptotic Ramsey–Turán density conjecture**: for every
`α ∈ (0, 1]`, `ramseyTuranDensity 3 α = andrasfaiDensity α`. -/
def AndrasfaiRamseyTuranDensityConjecture : Prop :=
  ∀ α : ℝ, α ∈ Set.Ioc 0 1 → ramseyTuranDensity 3 α = andrasfaiDensity α

/-- Definitional unfolding of `SimpleGraph.AndrasfaiRamseyTuranDensityConjecture`. -/
theorem andrasfaiRamseyTuranDensityConjecture_def :
    AndrasfaiRamseyTuranDensityConjecture =
      (∀ α : ℝ, α ∈ Set.Ioc 0 1 → ramseyTuranDensity 3 α = andrasfaiDensity α) := rfl

/-- Unconditional lower bound `f_k(α) ≤ f_3(α)` on `[k / (3k - 1), (k - 1) / (3k - 4)]` (`k ≥ 2`)
from balanced blow-ups of `andrasfaiGraph k` (`Γ_k`). -/
theorem andrasfaiDensityPiece_le_ramseyTuranDensity_three {k : ℕ} {α : ℝ} (hk : 2 ≤ k)
    (hlo : (k : ℝ) / (3 * k - 1 : ℝ) ≤ α)
    (hhi : α ≤ ((k : ℝ) - 1) / (3 * k - 4 : ℝ)) :
    andrasfaiDensityPiece k α ≤ ramseyTuranDensity 3 α := by
  have hkR : (2 : ℝ) ≤ k := mod_cast hk
  have h3k1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith
  have h3k4 : (0 : ℝ) < 3 * (k : ℝ) - 4 := by linarith
  rcases eq_or_lt_of_le hlo with rfl | hlo_strict
  · rw [ramseyTuranDensity_three_critical (by omega : 1 ≤ k), andrasfaiDensityPiece_eq_add_mul]
    rw [mul_div_cancel₀ _ h3k1.ne', sub_self, zero_mul, add_zero]
  · rcases eq_or_lt_of_le hhi with rfl | hhi_strict
    · rcases eq_or_lt_of_le hk with rfl | hk3
      · norm_num [andrasfaiDensityPiece]
        rw [ramseyTuranDensity_three_eq_half_of_half_le (by norm_num)]
      · set k' : ℕ := k - 1
        have heq_α : ((k : ℝ) - 1) / (3 * k - 4 : ℝ) = (k' : ℝ) / (3 * k' - 1 : ℝ) := by
          dsimp [k']; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
        rw [heq_α, ramseyTuranDensity_three_critical (by dsimp [k']; omega),
          ← heq_α, andrasfaiDensityPiece_eq_add_mul]
        rw [mul_div_cancel₀ _ h3k4.ne', sub_self, mul_zero, add_zero]
    · have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hlo
      have hconv_fn : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - 1)) *
          andrasfaiDensityPiece k ((⌊α * n⌋₊ : ℝ) / n))
          atTop (𝓝 (andrasfaiDensityPiece k α)) := by
        simpa using tendsto_nat_div_pred.mul
          (((continuous_andrasfaiDensityPiece k).tendsto α).comp
            (tendsto_floor_div_nat α hα_pos.le))
      refine le_of_tendsto_of_tendsto hconv_fn (tendsto_ramseyTuranDensity 3 α) ?_
      have hev1 := (tendsto_floor_div_nat α hα_pos.le).eventually (eventually_gt_nhds hlo_strict)
      have hev2 := (tendsto_floor_div_nat α hα_pos.le).eventually (eventually_lt_nhds hhi_strict)
      filter_upwards [eventually_ge_atTop 2, hev1, hev2] with n hn h1 h2
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h1' : (k : ℝ) / (3 * k - 1 : ℝ) * n ≤ ⌊α * n⌋₊ := ((lt_div_iff₀ hn_pos).mp h1).le
      have h2' : (⌊α * n⌋₊ : ℝ) ≤ ((k : ℝ) - 1) / (3 * k - 4 : ℝ) * n :=
        ((div_lt_iff₀ hn_pos).mp h2).le
      have hgk : (andrasfaiQuad k n ⌊α * n⌋₊ : ℝ) ≤ (ramseyTuranNumber 3 n ⌊α * n⌋₊ : ℝ) :=
        mod_cast andrasfaiQuad_le_ramseyTuranNumber_three hk h1' h2'
      have hc2_pos : (0 : ℝ) < (n.choose 2 : ℝ) := mod_cast Nat.choose_pos hn
      calc ((n : ℝ) / ((n : ℝ) - 1)) * andrasfaiDensityPiece k ((⌊α * n⌋₊ : ℝ) / n)
          = (andrasfaiQuad k n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ) := by
              rw [cast_andrasfaiQuad, andrasfaiDensityPiece_def, Nat.cast_choose_two]
              have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
              have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from mod_cast hn]
              field_simp
        _ ≤ (ramseyTuranNumber 3 n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ) :=
              div_le_div_of_nonneg_right hgk hc2_pos.le

/-- If `ex_3(n, ⌊α n⌋) ≤ g_k(n, ⌊α n⌋)` holds eventually on `[k / (3k - 1), (k - 1) / (3k - 4)]`
(`k ≥ 2`), then `ramseyTuranDensity 3 α = andrasfaiDensityPiece k α`. -/
theorem ramseyTuranDensity_three_eq_andrasfaiDensityPiece_of_le {k : ℕ} {α : ℝ} (hk : 2 ≤ k)
    (hlo : (k : ℝ) / (3 * k - 1 : ℝ) ≤ α)
    (hhi : α ≤ ((k : ℝ) - 1) / (3 * k - 4 : ℝ))
    (hub : ∀ᶠ n : ℕ in atTop,
      (ramseyTuranNumber 3 n ⌊α * n⌋₊ : ℝ) ≤ (andrasfaiQuad k n ⌊α * n⌋₊ : ℝ)) :
    ramseyTuranDensity 3 α = andrasfaiDensityPiece k α := by
  refine le_antisymm ?_ (andrasfaiDensityPiece_le_ramseyTuranDensity_three hk hlo hhi)
  have hkR : (2 : ℝ) ≤ k := mod_cast hk
  have h3k1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hlo
  have hconv_fn : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - 1)) *
      andrasfaiDensityPiece k ((⌊α * n⌋₊ : ℝ) / n))
      atTop (𝓝 (andrasfaiDensityPiece k α)) := by
    simpa using tendsto_nat_div_pred.mul
      (((continuous_andrasfaiDensityPiece k).tendsto α).comp
        (tendsto_floor_div_nat α hα_pos.le))
  refine le_of_tendsto_of_tendsto (tendsto_ramseyTuranDensity 3 α) hconv_fn ?_
  filter_upwards [eventually_ge_atTop 2, hub] with n hn hle
  have hc2_pos : (0 : ℝ) < (n.choose 2 : ℝ) := mod_cast Nat.choose_pos hn
  calc (ramseyTuranNumber 3 n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ)
      ≤ (andrasfaiQuad k n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ) :=
          div_le_div_of_nonneg_right hle hc2_pos.le
    _ = ((n : ℝ) / ((n : ℝ) - 1)) * andrasfaiDensityPiece k ((⌊α * n⌋₊ : ℝ) / n) := by
          rw [cast_andrasfaiQuad, andrasfaiDensityPiece_def, Nat.cast_choose_two]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from mod_cast hn]
          field_simp

/-- Under `AndrasfaiRamseyTuranConjecture`, `ex_3(n, s) = g(n, s)` for all `n / 3 < s ≤ n`. -/
theorem AndrasfaiRamseyTuranConjecture.ramseyTuranNumber_three_eq
    (hconj : AndrasfaiRamseyTuranConjecture) {n s : ℕ}
    (hlo : (1 / 3 : ℝ) * n < s) (hhi : s ≤ n) :
    (ramseyTuranNumber 3 n s : ℝ) = andrasfaiExtremalBound n s :=
  le_antisymm (hconj n s hhi) (andrasfaiExtremalBound_le_ramseyTuranNumber_three hlo)

/-- Under `AndrasfaiRamseyTuranConjecture`, `f_3(α) = f*(α)` for every `α ∈ (1 / 3, 1]`. -/
theorem AndrasfaiRamseyTuranConjecture.ramseyTuranDensity_eq
    (hconj : AndrasfaiRamseyTuranConjecture) {α : ℝ} (hα : α ∈ Set.Ioc (1 / 3) 1) :
    ramseyTuranDensity 3 α = andrasfaiDensity α := by
  rcases hα with ⟨hα3, hα1⟩
  rcases le_or_gt (1 / 2) α with hα2 | hα2
  · rw [ramseyTuranDensity_three_eq_half_of_half_le hα2, andrasfaiDensity_of_half_le hα2]
  · set k := ⌈α / (3 * α - 1)⌉₊
    have hk2 : 2 ≤ k := Nat.succ_le_of_lt (Nat.lt_ceil.mpr
      (show ((1 : ℕ) : ℝ) < α / (3 * α - 1) by push_cast; rw [one_lt_div (by linarith)]; linarith))
    have hkR : (2 : ℝ) ≤ k := mod_cast hk2
    have h3k1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith
    have h3k4 : (0 : ℝ) < 3 * (k : ℝ) - 4 := by linarith
    have hlo_α : (k : ℝ) / (3 * k - 1 : ℝ) ≤ α := by
      rw [div_le_iff₀ h3k1]
      have hc : α / (3 * α - 1) ≤ k := Nat.le_ceil _
      rw [div_le_iff₀ (by linarith : 0 < 3 * α - 1)] at hc; linarith
    have hhi_α : α < ((k : ℝ) - 1) / (3 * k - 4 : ℝ) := by
      rw [lt_div_iff₀ h3k4]
      have hc : ((k - 1 : ℕ) : ℝ) < α / (3 * α - 1) :=
        Nat.lt_ceil.mp (show k - 1 < k by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
        lt_div_iff₀ (by linarith : 0 < 3 * α - 1)] at hc; linarith
    rw [andrasfaiDensity_of_mem_Ico hk2 hlo_α hhi_α]
    rcases eq_or_lt_of_le hlo_α with heq_α | hlo_strict
    · rw [← heq_α, ramseyTuranDensity_three_critical (by omega : 1 ≤ k),
        andrasfaiDensityPiece_eq_add_mul, mul_div_cancel₀ _ h3k1.ne', sub_self, zero_mul, add_zero]
    · refine ramseyTuranDensity_three_eq_andrasfaiDensityPiece_of_le hk2 hlo_α hhi_α.le ?_
      have hα_nn : 0 ≤ α := by linarith
      have hev1 := (tendsto_floor_div_nat α hα_nn).eventually (eventually_gt_nhds hlo_strict)
      have hev2 := (tendsto_floor_div_nat α hα_nn).eventually (eventually_lt_nhds hhi_α)
      filter_upwards [eventually_ge_atTop 1, hev1, hev2] with n hn h1 h2
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hfl_le : ⌊α * n⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
      have h1' : (k : ℝ) / (3 * k - 1 : ℝ) * n ≤ ⌊α * n⌋₊ := ((lt_div_iff₀ hn_pos).mp h1).le
      have h2' : (⌊α * n⌋₊ : ℝ) < ((k : ℝ) - 1) / (3 * k - 4 : ℝ) * n :=
        (div_lt_iff₀ hn_pos).mp h2
      exact (hconj n ⌊α * n⌋₊ hfl_le).trans_eq (andrasfaiExtremalBound_of_mem_Ico hk2 h1' h2')

/-- Under `AndrasfaiRamseyTuranConjecture`, `f_3(α) ≤ f*(α)` for every `α ∈ (0, 1]`. -/
theorem AndrasfaiRamseyTuranConjecture.ramseyTuranDensity_le
    (hconj : AndrasfaiRamseyTuranConjecture) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    ramseyTuranDensity 3 α ≤ andrasfaiDensity α := by
  rcases le_or_gt α (1 / 3) with hle | hgt
  · rw [andrasfaiDensity_of_le_third hle]; exact ramseyTuranDensity_three_le hα.1.le
  · exact (hconj.ramseyTuranDensity_eq ⟨hgt, hα.2⟩).le

/-- Under `AndrasfaiRamseyTuranConjecture`, `ex_3(n, ⌊α n⌋) / n.choose 2 → f*(α)` for every
`α ∈ (1 / 3, 1]`. -/
theorem AndrasfaiRamseyTuranConjecture.tendsto_andrasfaiDensity
    (hconj : AndrasfaiRamseyTuranConjecture) {α : ℝ} (hα : α ∈ Set.Ioc (1 / 3) 1) :
    Tendsto (fun n : ℕ ↦ (ramseyTuranNumber 3 n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ))
      atTop (𝓝 (andrasfaiDensity α)) := by
  rw [← hconj.ramseyTuranDensity_eq hα]
  exact tendsto_ramseyTuranDensity 3 α

/-- Exact non-vacuity evaluation `ex_3(5, 2) = 5` (`C_5`, Andrásfai `k = 2`). -/
theorem ramseyTuranNumber_three_five_two : ramseyTuranNumber 3 5 2 = 5 := by
  have hlo := andrasfaiQuad_le_ramseyTuranNumber_three (k := 2) (n := 5) (s := 2)
    (by omega) (by norm_num) (by norm_num)
  norm_num at hlo
  have hhi := two_mul_ramseyTuranNumber_three_le 5 2
  omega

end Conjecture

end SimpleGraph
