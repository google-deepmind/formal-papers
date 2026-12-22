/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssExterior
public import PaperLib.NumberTheory.DiophantineApproximation.EssHeightRegimes

import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PaperLib.NumberTheory.DiophantineApproximation.EssAuxPoly
import TauCeti.NumberTheory.Height.NumberField

/-!
# Large-height subspace covering via the absolute subspace theorem

Combines the Plücker dual-gap reduction (`EssExterior`), the auxiliary-polynomial contradiction
for lacunary negative-sum height cubes (`EssAuxPoly`), and the dyadic medium-height cover
(`EssHeightRegimes`) to cover all large-height points in a small-twisted-height cell by a
uniformly bounded number of proper subspaces.
-/

public noncomputable section

open Finset Function Matrix Module NumberField TauCeti TauCeti.GlobalNumberFields

namespace TauCeti

/-! ### Part 1: Explicit Parameter Definitions -/

section Parameters

/-- Error budget denominator `K_err = W_tot + N * B_box + 1`. -/
def essAuxPolyKerr (N : ℕ) (W_tot B_box : ℝ) : ℝ := W_tot + (N : ℝ) * B_box + 1

/-- Cube tolerance `δ_cube = ε_gap / (8 * N)`. -/
def essAuxPolyDeltaCube (N : ℕ) (ε_gap : ℝ) : ℝ := ε_gap / (8 * (N : ℝ))

/-- Hoeffding deviation parameter `η = ε_gap / (2 * N * K_err)`. -/
def essAuxPolyEta (N : ℕ) (W_tot B_box ε_gap : ℝ) : ℝ :=
  ε_gap / (2 * (N : ℝ) * essAuxPolyKerr N W_tot B_box)

/-- Index threshold parameter `ε_0 = min 1 (ε_gap / (16 * N * K_err))`. -/
def essAuxPolyEps0 (N : ℕ) (W_tot B_box ε_gap : ℝ) : ℝ :=
  min 1 (ε_gap / (16 * (N : ℝ) * essAuxPolyKerr N W_tot B_box))

/-- Number of same-permutation blocks `m` required for the Hoeffding tail bound. -/
def essAuxPolyM (N T₀ : ℕ) (W_tot B_box ε_gap : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.log (4 * (T₀ : ℝ) * (N.factorial : ℝ) * (N : ℝ)) /
    (2 * (essAuxPolyEta N W_tot B_box ε_gap) ^ 2)))

/-- Total number of blocks `m' = N! * (m - 1) + 1` before `N!`-pigeonhole on permutations. -/
def essAuxPolyTotalM (N T₀ : ℕ) (W_tot B_box ε_gap : ℝ) : ℕ :=
  N.factorial * (essAuxPolyM N T₀ W_tot B_box ε_gap - 1) + 1

/-- Lacunarity contraction parameter `σ = min (1/2) ((ε_0 / 4) ^ (2 ^ (m - 1)))`. -/
def essAuxPolySigma (N T₀ : ℕ) (W_tot B_box ε_gap : ℝ) : ℝ :=
  min (1 / 2)
    ((essAuxPolyEps0 N W_tot B_box ε_gap / 4) ^ (2 ^ (essAuxPolyM N T₀ W_tot B_box ε_gap - 1)))

/-- Combined global tail constant entering the lower bound on `log Q`. -/
def essAuxPolyTailConst (N H₀ : ℕ) (W_tot B_box ε_gap : ℝ) : ℝ :=
  (2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) *
    ((N : ℝ) ^ 2 / essAuxPolyEps0 N W_tot B_box ε_gap) * ((10 * N : ℕ) : ℝ) ^ (N ^ 2)

/-- Lower bound `log Q₀` ensuring both Roth's lemma and the tail-constant absorption hold. -/
def essAuxPolyLogQ0 (N T₀ H₀ : ℕ) (W_tot B_box ε_gap c_lo : ℝ) : ℝ :=
  max 1 (max ((2 * (N : ℝ) / (essAuxPolySigma N T₀ W_tot B_box ε_gap * c_lo)) *
      (2 * Real.log ((2 : ℝ) ^ N * (N : ℝ) * (H₀ : ℝ)) +
        4 * (essAuxPolyM N T₀ W_tot B_box ε_gap : ℝ)))
    ((16 * (N : ℝ) / ((essAuxPolyM N T₀ W_tot B_box ε_gap : ℝ) * ε_gap)) *
      Real.log (essAuxPolyTailConst N H₀ W_tot B_box ε_gap)))

theorem essAuxPolyKerr_def (N : ℕ) (W_tot B_box : ℝ) :
    essAuxPolyKerr N W_tot B_box = W_tot + (N : ℝ) * B_box + 1 := by rfl

theorem essAuxPolyDeltaCube_def (N : ℕ) (ε_gap : ℝ) :
    essAuxPolyDeltaCube N ε_gap = ε_gap / (8 * (N : ℝ)) := by rfl

theorem essAuxPolyEta_def (N : ℕ) (W_tot B_box ε_gap : ℝ) :
    essAuxPolyEta N W_tot B_box ε_gap =
      ε_gap / (2 * (N : ℝ) * essAuxPolyKerr N W_tot B_box) := by rfl

theorem essAuxPolyEps0_def (N : ℕ) (W_tot B_box ε_gap : ℝ) :
    essAuxPolyEps0 N W_tot B_box ε_gap =
      min 1 (ε_gap / (16 * (N : ℝ) * essAuxPolyKerr N W_tot B_box)) := by rfl

theorem essAuxPolyM_def (N T₀ : ℕ) (W_tot B_box ε_gap : ℝ) :
    essAuxPolyM N T₀ W_tot B_box ε_gap = max 1 (Nat.ceil (Real.log
      (4 * (T₀ : ℝ) * (N.factorial : ℝ) * (N : ℝ)) /
        (2 * (essAuxPolyEta N W_tot B_box ε_gap) ^ 2))) := by rfl

theorem essAuxPolyTotalM_def (N T₀ : ℕ) (W_tot B_box ε_gap : ℝ) :
    essAuxPolyTotalM N T₀ W_tot B_box ε_gap =
      N.factorial * (essAuxPolyM N T₀ W_tot B_box ε_gap - 1) + 1 := by rfl

theorem essAuxPolySigma_def (N T₀ : ℕ) (W_tot B_box ε_gap : ℝ) :
    essAuxPolySigma N T₀ W_tot B_box ε_gap = min (1 / 2)
      ((essAuxPolyEps0 N W_tot B_box ε_gap / 4) ^
        (2 ^ (essAuxPolyM N T₀ W_tot B_box ε_gap - 1))) := by
  rfl

theorem essAuxPolyTailConst_def (N H₀ : ℕ) (W_tot B_box ε_gap : ℝ) :
    essAuxPolyTailConst N H₀ W_tot B_box ε_gap = (2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) *
      ((N : ℝ) ^ 2 / essAuxPolyEps0 N W_tot B_box ε_gap) * ((10 * N : ℕ) : ℝ) ^ (N ^ 2) := by rfl

theorem essAuxPolyLogQ0_def (N T₀ H₀ : ℕ) (W_tot B_box ε_gap c_lo : ℝ) :
    essAuxPolyLogQ0 N T₀ H₀ W_tot B_box ε_gap c_lo = max 1 (max
      ((2 * (N : ℝ) / (essAuxPolySigma N T₀ W_tot B_box ε_gap * c_lo)) *
        (2 * Real.log ((2 : ℝ) ^ N * (N : ℝ) * (H₀ : ℝ)) +
          4 * (essAuxPolyM N T₀ W_tot B_box ε_gap : ℝ)))
      ((16 * (N : ℝ) / ((essAuxPolyM N T₀ W_tot B_box ε_gap : ℝ) * ε_gap)) *
        Real.log (essAuxPolyTailConst N H₀ W_tot B_box ε_gap))) := by rfl

theorem one_le_essAuxPolyKerr (N : ℕ) {W_tot B_box : ℝ} (hW : 0 ≤ W_tot) (hB : 0 ≤ B_box) :
    1 ≤ essAuxPolyKerr N W_tot B_box := by
  rw [essAuxPolyKerr_def]; linarith [show 0 ≤ (N : ℝ) * B_box by positivity]

theorem essAuxPolyKerr_pos (N : ℕ) {W_tot B_box : ℝ} (hW : 0 ≤ W_tot) (hB : 0 ≤ B_box) :
    0 < essAuxPolyKerr N W_tot B_box := lt_of_lt_of_le zero_lt_one (one_le_essAuxPolyKerr N hW hB)

theorem essAuxPolyDeltaCube_pos {N : ℕ} (hN : 0 < N) {ε_gap : ℝ} (hε : 0 < ε_gap) :
    0 < essAuxPolyDeltaCube N ε_gap := by rw [essAuxPolyDeltaCube_def]; positivity

theorem essAuxPolyEta_pos {N : ℕ} (hN : 0 < N) {W_tot B_box ε_gap : ℝ}
    (hW : 0 ≤ W_tot) (hB : 0 ≤ B_box) (hε : 0 < ε_gap) :
    0 < essAuxPolyEta N W_tot B_box ε_gap := by
  rw [essAuxPolyEta_def]; have := essAuxPolyKerr_pos N hW hB; positivity

theorem essAuxPolyEps0_pos {N : ℕ} (hN : 0 < N) {W_tot B_box ε_gap : ℝ}
    (hW : 0 ≤ W_tot) (hB : 0 ≤ B_box) (hε : 0 < ε_gap) :
    0 < essAuxPolyEps0 N W_tot B_box ε_gap := by
  rw [essAuxPolyEps0_def]; have := essAuxPolyKerr_pos N hW hB
  exact lt_min zero_lt_one (by positivity)

@[simp] theorem essAuxPolyEps0_le_one (N : ℕ) (W_tot B_box ε_gap : ℝ) :
    essAuxPolyEps0 N W_tot B_box ε_gap ≤ 1 := by rw [essAuxPolyEps0_def]; exact min_le_left _ _

@[simp] theorem essAuxPolyM_pos (N T₀ : ℕ) (W_tot B_box ε_gap : ℝ) :
    0 < essAuxPolyM N T₀ W_tot B_box ε_gap := by
  rw [essAuxPolyM_def]; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

@[simp] theorem essAuxPolyTotalM_pos (N T₀ : ℕ) (W_tot B_box ε_gap : ℝ) :
    0 < essAuxPolyTotalM N T₀ W_tot B_box ε_gap := by
  rw [essAuxPolyTotalM_def]; exact Nat.succ_pos _

theorem essAuxPolySigma_pos {N T₀ : ℕ} (hN : 0 < N) {W_tot B_box ε_gap : ℝ}
    (hW : 0 ≤ W_tot) (hB : 0 ≤ B_box) (hε : 0 < ε_gap) :
    0 < essAuxPolySigma N T₀ W_tot B_box ε_gap := by
  rw [essAuxPolySigma_def]; have := essAuxPolyEps0_pos hN hW hB hε
  exact lt_min (by norm_num) (by positivity)

theorem essAuxPolySigma_le_half (N T₀ : ℕ) (W_tot B_box ε_gap : ℝ) :
    essAuxPolySigma N T₀ W_tot B_box ε_gap ≤ 1 / 2 := by
  rw [essAuxPolySigma_def]; exact min_le_left _ _

@[simp] theorem one_le_essAuxPolyLogQ0 (N T₀ H₀ : ℕ) (W_tot B_box ε_gap c_lo : ℝ) :
    1 ≤ essAuxPolyLogQ0 N T₀ H₀ W_tot B_box ε_gap c_lo := by
  rw [essAuxPolyLogQ0_def]; exact le_max_left _ _

theorem one_le_essAuxPolyTailConst {N H₀ : ℕ} (hN : 2 ≤ N) (hH₀ : 1 ≤ H₀)
    {W_tot B_box ε_gap : ℝ} (hW : 0 ≤ W_tot) (hB : 0 ≤ B_box) (hε : 0 < ε_gap) :
    1 ≤ essAuxPolyTailConst N H₀ W_tot B_box ε_gap := by
  rw [essAuxPolyTailConst_def]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have h1 : (1 : ℝ) ≤ 2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (by norm_num))) (one_le_pow₀ hN1))
      (one_le_pow₀ (by exact_mod_cast hH₀))
  have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 / essAuxPolyEps0 N W_tot B_box ε_gap :=
    (one_le_div (essAuxPolyEps0_pos (by omega : 0 < N) hW hB hε)).mpr
      ((essAuxPolyEps0_le_one N W_tot B_box ε_gap).trans (one_le_pow₀ hN1))
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ 10 * N by omega)))

/-- Dual negative-sum gap `ε_gap = 1 / (2 * (n - 1) ^ 2)`. -/
def essSubEpsGap (n : ℕ) : ℝ :=
  1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2)

/-- Plücker height lower-bound slope `c_lo = 1 / (2 * (n - 1) ^ 2 * ((n + 1) * C(n, p)))`. -/
def essSubCLo (n p : ℕ) : ℝ :=
  1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * (((n + 1) * n.choose p : ℕ) : ℝ))

/-- Same-permutation block count `m` from `EssAuxPoly` for exterior degree `p`. -/
def essSubM (n p : ℕ) : ℕ :=
  essAuxPolyM (n.choose p) (n + 1) ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
    ((n : ℝ) + 1) (essSubEpsGap n)

/-- Total lacunary block count `m'` before permutation pigeonhole for exterior degree `p`. -/
def essSubTotalM (n p : ℕ) : ℕ :=
  essAuxPolyTotalM (n.choose p) (n + 1) ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
    ((n : ℝ) + 1) (essSubEpsGap n)

/-- Lacunarity contraction parameter `σ` for exterior degree `p`. -/
def essSubSigma (n p : ℕ) : ℝ :=
  essAuxPolySigma (n.choose p) (n + 1) ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
    ((n : ℝ) + 1) (essSubEpsGap n)

/-- Auxiliary-polynomial log-height threshold `log Q₀` for exterior degree `p`. -/
def essSubLogQ0 (n p : ℕ) : ℝ :=
  essAuxPolyLogQ0 (n.choose p) (n + 1) 1 ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
    ((n : ℝ) + 1) (essSubEpsGap n) (essSubCLo n p)

/-- Number of grid bins per coordinate for bucketing the normalized dual-height vector. -/
def essSubGridBins (n p : ℕ) : ℕ :=
  Nat.floor (2 * ((n : ℝ) + 1) / essAuxPolyDeltaCube (n.choose p) (essSubEpsGap n)) + 1

/-- Number of dyadic shells needed to cover one lacunary interval `[H, (2/σ) H)`. -/
def essSubShells (n p : ℕ) : ℕ :=
  Nat.ceil (Real.log (8 * (n : ℝ) / essSubSigma n p) / Real.log 2) + 1

/-- Large-height threshold `R₁(n)` for the absolute subspace covering theorem. -/
def essLargeR1 (n : ℕ) : ℝ :=
  essExtThreshold n + 2 * (n : ℝ) ^ 3 + ∑ p ∈ Finset.Ico 1 n, essSubLogQ0 n p

/-- Uniform upper bound on the number of proper subspaces covering large-height cell points. -/
def essLargeCellCard (n r : ℕ) : ℝ :=
  ∑ p ∈ Finset.Ico 1 n,
    ((2 : ℝ) ^ ((n + 1) * n.choose p) +
      (essSubGridBins n p : ℝ) ^ (n.choose p - 1) * (essSubTotalM n p : ℝ) *
        (essSubShells n p : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r)

theorem essSubEpsGap_def (n : ℕ) :
    essSubEpsGap n = 1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2) := by rfl

theorem essSubCLo_def (n p : ℕ) :
    essSubCLo n p = 1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * (((n + 1) * n.choose p : ℕ) : ℝ)) := by rfl

theorem essSubM_def (n p : ℕ) :
    essSubM n p = essAuxPolyM (n.choose p) (n + 1) ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
      ((n : ℝ) + 1) (essSubEpsGap n) := by rfl

theorem essSubTotalM_def (n p : ℕ) :
    essSubTotalM n p = essAuxPolyTotalM (n.choose p) (n + 1) ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
      ((n : ℝ) + 1) (essSubEpsGap n) := by rfl

theorem essSubSigma_def (n p : ℕ) :
    essSubSigma n p = essAuxPolySigma (n.choose p) (n + 1) ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
      ((n : ℝ) + 1) (essSubEpsGap n) := by rfl

theorem essSubLogQ0_def (n p : ℕ) :
    essSubLogQ0 n p = essAuxPolyLogQ0 (n.choose p) (n + 1) 1 ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
      ((n : ℝ) + 1) (essSubEpsGap n) (essSubCLo n p) := by rfl

theorem essSubGridBins_def (n p : ℕ) :
    essSubGridBins n p =
      Nat.floor (2 * ((n : ℝ) + 1) / essAuxPolyDeltaCube (n.choose p) (essSubEpsGap n)) + 1 := by
  rfl

theorem essSubShells_def (n p : ℕ) :
    essSubShells n p = Nat.ceil (Real.log (8 * (n : ℝ) / essSubSigma n p) / Real.log 2) + 1 := by
  rfl

theorem essLargeR1_def (n : ℕ) :
    essLargeR1 n = essExtThreshold n + 2 * (n : ℝ) ^ 3 + ∑ p ∈ Finset.Ico 1 n, essSubLogQ0 n p := by
  rfl

theorem essLargeCellCard_def (n r : ℕ) :
    essLargeCellCard n r = ∑ p ∈ Finset.Ico 1 n,
      ((2 : ℝ) ^ ((n + 1) * n.choose p) +
        (essSubGridBins n p : ℝ) ^ (n.choose p - 1) * (essSubTotalM n p : ℝ) *
          (essSubShells n p : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r) := by rfl

theorem essSubEpsGap_pos {n : ℕ} (hn : 2 ≤ n) : 0 < essSubEpsGap n := by
  rw [essSubEpsGap_def]
  have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem essSubCLo_pos {n p : ℕ} (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : p < n) :
    0 < essSubCLo n p := by
  rw [essSubCLo_def]
  have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : 0 < n.choose p := lt_of_lt_of_le Nat.zero_lt_two (two_le_choose hp1 hpn)
  have h3 : (0 : ℝ) < (((n + 1) * n.choose p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos n) h2)
  positivity

@[simp] theorem essSubM_pos (n p : ℕ) : 0 < essSubM n p := by
  rw [essSubM_def]; exact essAuxPolyM_pos _ _ _ _ _

@[simp] theorem essSubTotalM_pos (n p : ℕ) : 0 < essSubTotalM n p := by
  rw [essSubTotalM_def]; exact essAuxPolyTotalM_pos _ _ _ _ _

theorem essSubSigma_pos {n p : ℕ} (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : p < n) :
    0 < essSubSigma n p := by
  rw [essSubSigma_def]
  exact essAuxPolySigma_pos (lt_of_lt_of_le Nat.zero_lt_two (two_le_choose hp1 hpn))
    (by positivity) (by positivity) (essSubEpsGap_pos hn)

theorem essSubSigma_le_half (n p : ℕ) : essSubSigma n p ≤ 1 / 2 := by
  rw [essSubSigma_def]; exact essAuxPolySigma_le_half _ _ _ _ _

@[simp] theorem one_le_essSubLogQ0 (n p : ℕ) : 1 ≤ essSubLogQ0 n p := by
  rw [essSubLogQ0_def]; exact one_le_essAuxPolyLogQ0 _ _ _ _ _ _ _

theorem essExtThreshold_le_essLargeR1 (n : ℕ) : essExtThreshold n ≤ essLargeR1 n := by
  rw [essLargeR1_def]
  have h1 : 0 ≤ 2 * (n : ℝ) ^ 3 := by positivity
  have h2 : 0 ≤ ∑ p ∈ Finset.Ico 1 n, essSubLogQ0 n p :=
    Finset.sum_nonneg fun p _ ↦ zero_le_one.trans (one_le_essSubLogQ0 n p)
  linarith

theorem two_mul_cube_le_essLargeR1 (n : ℕ) : 2 * (n : ℝ) ^ 3 ≤ essLargeR1 n := by
  rw [essLargeR1_def]
  have h1 : 0 ≤ essExtThreshold n := by rw [essExtThreshold_def]; positivity
  have h2 : 0 ≤ ∑ p ∈ Finset.Ico 1 n, essSubLogQ0 n p :=
    Finset.sum_nonneg fun p _ ↦ zero_le_one.trans (one_le_essSubLogQ0 n p)
  linarith

theorem essSubLogQ0_le_essLargeR1 {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n) :
    essSubLogQ0 n p ≤ essLargeR1 n := by
  rw [essLargeR1_def]
  have h1 : 0 ≤ essExtThreshold n := by rw [essExtThreshold_def]; positivity
  have h2 : 0 ≤ 2 * (n : ℝ) ^ 3 := by positivity
  have h3 : essSubLogQ0 n p ≤ ∑ q ∈ Finset.Ico 1 n, essSubLogQ0 n q :=
    Finset.single_le_sum (fun q _ ↦ zero_le_one.trans (one_le_essSubLogQ0 n q))
      (Finset.mem_Ico.mpr ⟨hp1, hpn⟩)
  linarith

theorem one_le_essLargeR1 {n : ℕ} (hn : 2 ≤ n) : 1 ≤ essLargeR1 n := by
  have h1 : (1 : ℝ) ≤ essSubLogQ0 n 1 := one_le_essSubLogQ0 n 1
  exact h1.trans (essSubLogQ0_le_essLargeR1 le_rfl (by omega))

theorem essLargeCellCard_nonneg (n r : ℕ) : 0 ≤ essLargeCellCard n r := by
  rw [essLargeCellCard_def]
  exact Finset.sum_nonneg fun p _ ↦ by positivity

end Parameters

/-! ### Part 2: Combinatorial & Field-Extension Helpers -/

section Helpers

private lemma exists_lacunary_interval_cover {α : Type*} {B : Finset α} {f : α → ℝ}
    (hf : ∀ y ∈ B, 0 < f y) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ (k : ℕ) (g : Fin k → α), (∀ i, g i ∈ B) ∧
      (∀ i : Fin (k - 1), Λ * f (g ⟨i.val, by omega⟩) ≤ f (g ⟨i.val + 1, by omega⟩)) ∧
      (∀ y ∈ B, ∃ i : Fin k, f (g i) ≤ f y ∧ f y < Λ * f (g i)) := by
  classical
  induction hm : B.card using Nat.strong_induction_on generalizing B with
  | ind m ih =>
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
    · obtain ⟨y₀, hy₀B, hy₀_min⟩ := B.exists_min_image f hBne
      let B' := B.filter fun y ↦ Λ * f y₀ ≤ f y
      have hy₀_not : y₀ ∉ B' := fun h ↦ by
        have hle : Λ * f y₀ ≤ f y₀ := (Finset.mem_filter.mp h).2
        linarith [lt_mul_of_one_lt_left (hf y₀ hy₀B) hΛ]
      have hcard_lt : B'.card < m := by
        rw [← hm]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ B, fun heq ↦ hy₀_not (heq ▸ hy₀B)⟩)
      obtain ⟨k', g', hg'mem, hg'lac, hg'cov⟩ :=
        ih B'.card hcard_lt (fun y hy ↦ hf y (Finset.mem_of_mem_filter y hy)) rfl
      let g : Fin (k' + 1) → α := fun i ↦ if h0 : i.val = 0 then y₀ else g' ⟨i.val - 1, by omega⟩
      refine ⟨k' + 1, g, ?_, ?_, ?_⟩
      · intro i
        by_cases h0 : i.val = 0
        · simp only [g, h0, ↓reduceDIte]; exact hy₀B
        · simp only [g, h0, ↓reduceDIte]
          exact Finset.mem_of_mem_filter _ (hg'mem _)
      · intro i
        rcases i with ⟨i, hi⟩
        cases i with
        | zero =>
          simp only [g, Nat.zero_add, ↓reduceDIte, Nat.one_ne_zero, Nat.sub_self]
          exact (Finset.mem_filter.mp (hg'mem ⟨0, by omega⟩)).2
        | succ j =>
          simp only [g, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          exact hg'lac ⟨j, by omega⟩
      · intro y hyB
        by_cases hlt : f y < Λ * f y₀
        · exact ⟨⟨0, Nat.succ_pos k'⟩, by simpa [g] using hy₀_min y hyB, by simpa [g] using hlt⟩
        · push Not at hlt
          obtain ⟨j, hj1, hj2⟩ := hg'cov y (Finset.mem_filter.mpr ⟨hyB, hlt⟩)
          exact ⟨⟨j.val + 1, by omega⟩, by simpa [g] using hj1, by simpa [g] using hj2⟩

private lemma linearIndependent_map_ringHom {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (φ : F₁ →+* F₂) {ι : Type*} {n : ℕ} {v : ι → Fin n → F₁} (hv : LinearIndependent F₁ v) :
    LinearIndependent F₂ (fun a j ↦ φ (v a j)) := by
  let _ : Algebra F₁ F₂ := φ.toAlgebra
  rw [linearIndependent_iff']
  intro s c hc j hj
  by_contra hcj
  let b := Module.Basis.ofVectorSpace F₁ F₂
  have hrepr : b.repr (c j) ≠ 0 := fun h0 ↦ hcj (b.repr.injective (by simpa using h0))
  obtain ⟨ι₀, hι₀⟩ : ∃ ι₀, b.repr (c j) ι₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hrepr (Finsupp.ext hall)
  let f : F₂ →ₗ[F₁] F₁ := b.coord ι₀
  have hsum : ∑ k ∈ s, f (c k) • v k = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hmul : ∀ k ∈ s, f (c k) * v k i = f (c k * φ (v k i)) := fun k _ ↦ by
      rw [mul_comm (c k), show φ (v k i) * c k = v k i • c k from rfl,
        map_smul, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hmul, ← map_sum]
    have hci : ∑ k ∈ s, c k * φ (v k i) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc i
    rw [hci, map_zero]
  exact hι₀ (linearIndependent_iff'.mp hv s (fun k ↦ f (c k)) hsum j hj)

private lemma exists_essExtDualMatrix_pullback {K E : Type*} [Field K] [NumberField K]
    [Field E] [Algebra K E] {n : ℕ} (hn : 2 ≤ n) (p : ℕ)
    {L : Place K → Fin n → Fin n → K}
    (hL_cell : ∀ v, L v = coordForms K n v ∨
      ∃ idx : Fin n, L v = essFormMatrix (by omega) idx)
    (hL_li : ∀ v, LinearIndependent K (L v)) (u : Place E) :
    ∃ τ : Fin (n + 1), Matrix.of (pullbackForms K E (extDualForms L p) u) =
      (essExtDualMatrix (by omega) p τ).map (Int.castRingHom E) := by
  have hn0 : 0 < n := by omega
  obtain ⟨τ, hτ⟩ := exists_essFixedMatrix_of_cell hn0 (hL_cell (placeComap K E u))
  refine ⟨τ, ?_⟩
  rw [pullbackForms_extDualForms hL_li p]
  have hLE_eq : Matrix.of (pullbackForms K E L u) =
      (essFixedMatrix hn0 τ).map (Int.castRingHom E) := by
    ext i j
    have hij := congrFun (congrFun hτ i) j
    simp only [Matrix.of_apply, pullbackForms_def, Matrix.map_apply] at hij ⊢
    rw [hij]; simp only [Int.coe_castRingHom, map_intCast]
  have hinvE : (Matrix.of (pullbackForms K E L u))⁻¹ =
      (essFixedMatrix hn0 τ)⁻¹.map (Int.castRingHom E) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hLE_eq, show (essFixedMatrix hn0 τ).map (Int.castRingHom E) *
        (essFixedMatrix hn0 τ)⁻¹.map (Int.castRingHom E) =
        (essFixedMatrix hn0 τ * (essFixedMatrix hn0 τ)⁻¹).map (Int.castRingHom E) from
        ((Int.castRingHom E).mapMatrix.map_mul _ _).symm,
      Matrix.mul_nonsing_inv _ (isUnit_det_essFixedMatrix hn0 τ)]
    exact (Int.castRingHom E).mapMatrix.map_one
  ext i j
  simp only [Matrix.of_apply, extDualForms_def, essExtDualMatrix_def, Matrix.map_apply,
    Matrix.transpose_apply]
  rw [hinvE, extPowMatrix_map, Matrix.map_apply]

private lemma linearIndependent_of_cell {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {L : Place K → Fin n → Fin n → K}
    (hL_cell : ∀ v, L v = coordForms K n v ∨
      ∃ idx : Fin n, L v = essFormMatrix (by omega) idx) (v : Place K) :
    LinearIndependent K (L v) := by
  rcases hL_cell v with h0 | ⟨idx, hidx⟩
  · rw [h0]
    refine Matrix.linearIndependent_row_iff_isUnit.mpr ?_
    change IsUnit (Matrix.of (coordForms K n v))
    rw [coordForms_eq_one]; exact isUnit_one
  · rw [hidx]; exact linearIndependent_essFormMatrix (by omega) idx

private lemma finite_range_of_cell {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {L : Place K → Fin n → Fin n → K}
    (hL_cell : ∀ v, L v = coordForms K n v ∨
      ∃ idx : Fin n, L v = essFormMatrix (by omega) idx) :
    (Set.range L).Finite := by
  have hn0 : 0 < n := by omega
  refine ((Set.finite_univ (α := Fin (n + 1))).image
    (fun k : Fin (n + 1) ↦ fun i j ↦ ((essFixedMatrix hn0 k i j : ℤ) : K))).subset ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨k, hk⟩ := exists_essFixedMatrix_of_cell hn0 (hL_cell v)
  exact ⟨k, Set.mem_univ k, by funext i j; simpa using (congrFun (congrFun hk i) j).symm⟩

private def HasDualGap {K : Type*} [Field K] [NumberField K] {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (L : Place K → Fin n → Fin n → K) (w : Place K → Fin n → ℝ)
    (y : Fin n → Kˣ) (v : Fin (n.choose p - 1) → ℝ) : Prop :=
  ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
    let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
    let N := n.choose p
    have hN : 2 ≤ N := two_le_choose hp1 hpn
    ∃ (z : Fin N → E) (ξ : Fin (N - 1) → Fin N → E),
      z ≠ 0 ∧ LinearIndependent E ξ ∧ (∀ a : Fin (N - 1), ξ a ⬝ᵥ z = 0) ∧
      Monotone (fun a : Fin (N - 1) ↦
        twistedHeight (pullbackForms K E (extDualForms L p))
          (pullbackWeights K E (fun u l ↦ -extWeights w p u l)) (affMulH y) (ξ a)) ∧
      (∀ a : Fin (N - 1),
        Real.log (twistedHeight (pullbackForms K E (extDualForms L p))
          (pullbackWeights K E (fun u l ↦ -extWeights w p u l)) (affMulH y) (ξ a)) /
          affLogH y = v a) ∧
      (∀ a : Fin (N - 1), |v a| ≤ (n : ℝ) + 1) ∧
      (∑ k : Fin N, v ⟨min k.val (N - 2), by omega⟩ ≤ -essSubEpsGap n) ∧
      essSubCLo n p * affLogH y ≤ Height.logHeight z / (Module.finrank ℚ E : ℝ)

private lemma lacunary_block_count_lt {K : Type*} [Field K] [NumberField K]
    {n p : ℕ} (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : p < n)
    {L : Place K → Fin n → Fin n → K}
    (hL_cell : ∀ v, L v = coordForms K n v ∨
      ∃ idx : Fin n, L v = essFormMatrix (by omega) idx)
    {w : Place K → Fin n → ℝ} (hw_fin : HasFiniteSupport w)
    (hw_sum : ∑ᶠ v : Place K, ∑ i : Fin n, w v i = 0)
    (hw_l1 : ∑ᶠ v : Place K, ∑ i : Fin n, |w v i| ≤ 2 * (n : ℝ) + 1)
    {a_cube : Fin (n.choose p - 1) → ℝ}
    (ha_box : ∀ a, |a_cube a| ≤ (n : ℝ) + 1)
    (ha_sum : ∑ k : Fin (n.choose p), a_cube ⟨min k.val (n.choose p - 2), by
      have := two_le_choose hp1 hpn; omega⟩ ≤ -essSubEpsGap n)
    {k : ℕ} (g : Fin k → Fin n → Kˣ)
    (hg_R1 : ∀ i, essLargeR1 n ≤ affLogH (g i))
    (hg_lac : ∀ i : Fin (k - 1),
      (2 / essSubSigma n p) * affLogH (g ⟨i.val, by omega⟩) ≤ affLogH (g ⟨i.val + 1, by omega⟩))
    (hg_data : ∀ i : Fin k, ∃ v : Fin (n.choose p - 1) → ℝ,
      HasDualGap hp1 hpn L w (g i) v ∧
      ∀ a, |v a - a_cube a| ≤ essAuxPolyDeltaCube (n.choose p) (essSubEpsGap n)) :
    k < essSubTotalM n p := by
  classical
  by_contra hge; push Not at hge
  set m' := essSubTotalM n p
  set N := n.choose p
  have hm'_eq : m' = essAuxPolyTotalM N (n + 1) ((N : ℝ) * (2 * (n : ℝ) + 1))
      ((n : ℝ) + 1) (essSubEpsGap n) := essSubTotalM_def n p
  have hN : 2 ≤ N := two_le_choose hp1 hpn
  have hn0 : 0 < n := by omega
  let idx : Fin m' → Fin k := fun h ↦ ⟨h.val, by omega⟩
  choose vh hgap_h hv_cube using fun h : Fin m' ↦ hg_data (idx h)
  choose Eh hfinEh zh ξh hzh_ne hξh_li hξz hξ_mono hξ_eq _ _ hzh_ht using hgap_h
  let E_tot : IntermediateField K (AlgebraicClosure K) := ⨆ h : Fin m', Eh h
  have hfinTot : FiniteDimensional K E_tot := compositum_finiteDimensional Eh hfinEh
  let _ : NumberField E_tot := numberField_of_finiteDimensional (K := K) (E := E_tot)
  let incl : ∀ h : Fin m', Eh h →ₐ[K] E_tot := fun h ↦ IntermediateField.inclusion (le_iSup Eh h)
  have hL_li := linearIndependent_of_cell hn hL_cell
  have hL_fin := finite_range_of_cell hn hL_cell
  let L_K := extDualForms L p
  let c_K : Place K → Fin N → ℝ := fun v l ↦ -extWeights w p v l
  have hc_K_fin : HasFiniteSupport c_K :=
    (hasFiniteSupport_extWeights hw_fin p).subset fun v hv h0 ↦
      hv (by funext l; simp [c_K, congrFun h0 l])
  let L_E := pullbackForms K E_tot L_K
  let c_E := pullbackWeights K E_tot c_K
  have hc_E_fin : HasFiniteSupport c_E := hasFiniteSupport_pullbackWeights K E_tot hc_K_fin
  have hc_E_sum : ∑ᶠ u : Place E_tot, ∑ l : Fin N, c_E u l = 0 := by
    rw [finsum_pullbackWeights K E_tot hc_K_fin]
    have hneg : (∑ᶠ v : Place K, ∑ l : Fin N, c_K v l) =
        -(∑ᶠ v : Place K, ∑ l : Fin N, extWeights w p v l) := by
      rw [show (fun v : Place K ↦ ∑ l : Fin N, c_K v l) =
          fun v : Place K ↦ (-1 : ℝ) * (∑ l : Fin N, extWeights w p v l) from
        funext fun v ↦ by simp [c_K, Finset.sum_neg_distrib]]
      rw [← mul_finsum (fun v : Place K ↦ ∑ l : Fin N, extWeights w p v l) (-1 : ℝ)]
      ring
    rw [hneg, finsum_extWeights hp1 hw_fin, hw_sum, mul_zero, neg_zero]
  have hc_E_abs : ∑ᶠ u : Place E_tot, ∑ l : Fin N, |c_E u l| ≤
      (N : ℝ) * (2 * (n : ℝ) + 1) := by
    rw [finsum_abs_pullbackWeights K E_tot hc_K_fin]
    have habs : (∑ᶠ v : Place K, ∑ l : Fin N, |c_K v l|) =
        ∑ᶠ v : Place K, ∑ l : Fin N, |extWeights w p v l| := by simp [c_K]
    rw [habs]
    exact (finsum_abs_extWeights_le hp1 (by omega) hw_fin).trans
      (mul_le_mul_of_nonneg_left hw_l1 (Nat.cast_nonneg _))
  let yE : Fin m' → Fin (N - 1) → Fin N → E_tot := fun h a j ↦ incl h (ξh h a j)
  let zE : Fin m' → Fin N → E_tot := fun h j ↦ incl h (zh h j)
  have htw_eq (h : Fin m') (a : Fin (N - 1)) :
      let _ := hfinEh h
      let _ : NumberField (Eh h) := numberField_of_finiteDimensional (K := K) (E := Eh h)
      twistedHeight L_E c_E (affMulH (g (idx h))) (yE h a) =
        twistedHeight (pullbackForms K (Eh h) L_K) (pullbackWeights K (Eh h) c_K)
          (affMulH (g (idx h))) (ξh h a) := by
    have _ := hfinEh h
    let _ : NumberField (Eh h) := numberField_of_finiteDimensional (K := K) (E := Eh h)
    let _ : Algebra (Eh h) E_tot := (incl h).toRingHom.toAlgebra
    have _ : IsScalarTower K (Eh h) E_tot :=
      IsScalarTower.of_algebraMap_eq fun x ↦ ((incl h).commutes x).symm
    have hL_eq : L_E = pullbackForms (Eh h) E_tot (pullbackForms K (Eh h) L_K) :=
      (pullbackForms_trans K (Eh h) E_tot L_K).symm
    have hc_eq : c_E = pullbackWeights (Eh h) E_tot (pullbackWeights K (Eh h) c_K) :=
      (pullbackWeights_trans K (Eh h) E_tot c_K).symm
    rw [hL_eq, hc_eq]
    exact twistedHeight_pullback (Eh h) E_tot
      (linearIndependent_pullbackForms K (Eh h) (linearIndependent_extDualForms hL_li p))
      (finite_range_pullbackForms K (Eh h) (finite_range_extDualForms hL_fin p))
      (hasFiniteSupport_pullbackWeights K (Eh h) hc_K_fin)
      (affMulH_pos (g (idx h))) (ξh h a)
  have hzE_ht (h : Fin m') : essSubCLo n p * Real.log (affMulH (g (idx h))) ≤
      Height.logHeight (zE h) / (Module.finrank ℚ E_tot : ℝ) := by
    have _ := hfinEh h
    let _ : NumberField (Eh h) := numberField_of_finiteDimensional (K := K) (E := Eh h)
    let _ : Algebra (Eh h) E_tot := (incl h).toRingHom.toAlgebra
    have _ : IsScalarTower K (Eh h) E_tot :=
      IsScalarTower.of_algebraMap_eq fun x ↦ ((incl h).commutes x).symm
    have _ : IsScalarTower ℚ (Eh h) E_tot :=
      IsScalarTower.of_algebraMap_eq fun q ↦ by rw [eq_ratCast, eq_ratCast, map_ratCast]
    have _ : FiniteDimensional (Eh h) E_tot :=
      Module.Finite.of_restrictScalars_finite K (Eh h) E_tot
    have hdeg_mul : (Module.finrank ℚ E_tot : ℝ) =
        (Module.finrank ℚ (Eh h) : ℝ) * (Module.finrank (Eh h) E_tot : ℝ) := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ (Eh h) E_tot).symm
    have hFE_pos : (0 : ℝ) < (Module.finrank (Eh h) E_tot : ℝ) :=
      Nat.cast_pos.mpr Module.finrank_pos
    rw [log_affMulH, show Height.logHeight (zE h) / (Module.finrank ℚ E_tot : ℝ) =
        Height.logHeight (zh h) / (Module.finrank ℚ (Eh h) : ℝ) by
      change Height.logHeight (algebraMap (Eh h) E_tot ∘ zh h) / _ = _
      rw [NumberField.logHeight_algebraMap, hdeg_mul, mul_comm (Module.finrank (Eh h) E_tot : ℝ),
        mul_div_mul_right _ _ hFE_pos.ne']]
    exact hzh_ht h
  set W_tot : ℝ := (N : ℝ) * (2 * (n : ℝ) + 1)
  set B_box : ℝ := (n : ℝ) + 1
  set ε_gap : ℝ := essSubEpsGap n
  set c_lo : ℝ := essSubCLo n p
  set m : ℕ := essSubM n p
  set K_err : ℝ := essAuxPolyKerr N W_tot B_box
  set δ_cube : ℝ := essAuxPolyDeltaCube N ε_gap
  set η : ℝ := essAuxPolyEta N W_tot B_box ε_gap
  set η_d : ℝ := ε_gap / (16 * (N : ℝ) * K_err)
  set ε₀ : ℝ := essAuxPolyEps0 N W_tot B_box ε_gap
  set σ : ℝ := essSubSigma n p
  set q₀ : ℝ := essSubLogQ0 n p
  have hNpos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hm_pos : 0 < m := essSubM_pos n p
  have hm' : N.factorial * (m - 1) < m' := by
    change N.factorial * (m - 1) < N.factorial * (m - 1) + 1; omega
  have hW_nn : 0 ≤ W_tot := by positivity
  have hB_nn : 0 ≤ B_box := by positivity
  have hε_gap : 0 < ε_gap := essSubEpsGap_pos hn
  have hc_lo : 0 < c_lo := essSubCLo_pos hn hp1 hpn
  have hKerr_pos : 0 < K_err := essAuxPolyKerr_pos N hW_nn hB_nn
  have hδ_nn : 0 ≤ δ_cube := (essAuxPolyDeltaCube_pos hNpos hε_gap).le
  have hδ_le : δ_cube ≤ ε_gap / (8 * (N : ℝ)) := by
    rw [show δ_cube = _ from essAuxPolyDeltaCube_def N ε_gap]
  have hη_pos : 0 < η := essAuxPolyEta_pos hNpos hW_nn hB_nn hε_gap
  have hηd_pos : 0 < η_d := by dsimp only [η_d]; positivity
  have hε_le_Kerr : ε_gap ≤ K_err := by
    have h1 := (neg_le_neg ha_sum).trans <| (neg_le_abs _).trans <|
      (Finset.abs_sum_le_sum_abs _ Finset.univ).trans <|
      Finset.sum_le_sum fun k _ ↦ ha_box ⟨min k.val (n.choose p - 2), by
        have := two_le_choose hp1 hpn; omega⟩
    simp only [neg_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have hK : K_err = W_tot + (N : ℝ) * B_box + 1 := essAuxPolyKerr_def N W_tot B_box
    linarith [show (n.choose p : ℝ) * B_box = (N : ℝ) * B_box by rfl]
  have hηd_half : η_d < 1 / 2 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : ε_gap / (16 * (N : ℝ) * K_err) ≤ K_err / (16 * (N : ℝ) * K_err) := by gcongr
    have h2 : K_err / (16 * (N : ℝ) * K_err) = 1 / (16 * (N : ℝ)) := by
      field_simp [hKerr_pos.ne']
    exact (h1.trans_eq h2).trans_lt
      ((one_div_lt_one_div (by positivity) zero_lt_two).mpr (by linarith))
  have hε₀_pos : 0 < ε₀ := essAuxPolyEps0_pos hNpos hW_nn hB_nn hε_gap
  have hε₀_le1 : ε₀ ≤ 1 := essAuxPolyEps0_le_one N W_tot B_box ε_gap
  have hε₀_le_ηd : ε₀ ≤ η_d := by
    rw [show ε₀ = _ from essAuxPolyEps0_def N W_tot B_box ε_gap]; exact min_le_right _ _
  have herr_le : (η_d + 2 * ε₀ + η) * (W_tot + (N : ℝ) * B_box) ≤
      (11 / 16) * (ε_gap / (N : ℝ)) :=
    (mul_le_mul (show η_d + 2 * ε₀ + η ≤ (11 / 16) * (ε_gap / ((N : ℝ) * K_err)) by
      have hη_eq : η = ε_gap / (2 * (N : ℝ) * K_err) := essAuxPolyEta_def N W_tot B_box ε_gap
      have hcalc : ε_gap / (16 * (N : ℝ) * K_err) + 2 * (ε_gap / (16 * (N : ℝ) * K_err)) +
          ε_gap / (2 * (N : ℝ) * K_err) = (11 / 16) * (ε_gap / ((N : ℝ) * K_err)) := by ring
      linarith)
      (show W_tot + (N : ℝ) * B_box ≤ K_err by
        rw [show K_err = _ from essAuxPolyKerr_def N W_tot B_box]; linarith)
      (by positivity) (by positivity)).trans_eq (by field_simp [hKerr_pos.ne', hNR_pos.ne'])
  have hprob : 2 * (((n + 1) * N.factorial : ℕ) : ℝ) * (N : ℝ) *
      Real.exp (-2 * (m : ℝ) * η ^ 2) ≤ 1 / 2 := by
    have h4pos : (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) * (N.factorial : ℝ) * (N : ℝ) := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
      positivity
    have hlog_le : Real.log (4 * ((n + 1 : ℕ) : ℝ) * (N.factorial : ℝ) * (N : ℝ)) ≤
        2 * (m : ℝ) * η ^ 2 := by
      have hm_ge := (Nat.le_ceil _).trans (Nat.cast_le.mpr (show _ ≤ m by
        rw [show m = _ from essSubM_def n p, essAuxPolyM_def]; exact le_max_right 1 _))
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * η ^ 2)).mp hm_ge]
    have hprod_le1 := mul_le_mul_of_nonneg_right
      ((Real.exp_log h4pos).symm.trans_le (Real.exp_le_exp.mpr hlog_le))
      (Real.exp_pos (-2 * (m : ℝ) * η ^ 2)).le
    rw [← Real.exp_add, show 2 * (m : ℝ) * η ^ 2 + -2 * (m : ℝ) * η ^ 2 = 0 by ring,
      Real.exp_zero] at hprod_le1
    rw [Nat.cast_mul]; linarith
  have hσ_pos : 0 < σ := essSubSigma_pos hn hp1 hpn
  have hσ_half : σ ≤ 1 / 2 := essSubSigma_le_half n p
  have hσ_eps : σ ≤ (ε₀ / 4) ^ (2 ^ (m - 1)) := by
    rw [show σ = _ from essSubSigma_def n p, essAuxPolySigma_def]; exact min_le_right _ _
  have hq₀_ge1 : 1 ≤ q₀ := one_le_essSubLogQ0 n p
  have hq₀_roth : (2 * (N : ℝ) / (σ * c_lo)) *
      (2 * Real.log ((2 : ℝ) ^ N * (N : ℝ) * ((1 : ℕ) : ℝ)) + 4 * (m : ℝ)) ≤ q₀ := by
    rw [show q₀ = _ from essSubLogQ0_def n p, essAuxPolyLogQ0_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hq₀_tail : (16 * (N : ℝ) / ((m : ℝ) * ε_gap)) *
      Real.log ((2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) *
        ((N : ℝ) ^ 2 / ε₀) * ((10 * N : ℕ) : ℝ) ^ (N ^ 2)) ≤ q₀ := by
    rw [show q₀ = _ from essSubLogQ0_def n p, essAuxPolyLogQ0_def, ← essAuxPolyTailConst_def]
    exact (le_max_right _ _).trans (le_max_right _ _)
  exact PaperLib.NumberTheory.DiophantineApproximation.not_exists_lacunary_topGap
    (K := E_tot) (m := m) (m' := m') (N := N) (T₀ := n + 1) (H₀ := 1)
    hm_pos hm' hN (Nat.succ_pos n) le_rfl
    hB_nn hε_gap hc_lo hδ_nn hδ_le hη_pos hηd_pos hηd_half hε₀_pos hε₀_le1
    herr_le hprob hσ_pos hσ_half hσ_eps hq₀_ge1 hq₀_roth hq₀_tail
    (essExtDualMatrix hn0 p) (isUnit_det_essExtDualMatrix hn0 p)
    (fun τ i j ↦ by simpa using abs_essExtDualMatrix_inv_le_one hn0 p τ i j)
    (exists_essExtDualMatrix_pullback hn p hL_cell hL_li)
    hc_E_fin hc_E_sum hc_E_abs ha_box ha_sum
    (fun h ↦ affMulH (g (idx h))) yE zE
    (fun h ↦ affMulH_pos (g (idx h)))
    (fun h ↦ by
      rw [log_affMulH]
      exact (essSubLogQ0_le_essLargeR1 hp1 hpn).trans (hg_R1 (idx h)))
    (fun h ↦ by
      rw [log_affMulH, log_affMulH]
      exact hg_lac ⟨h.val, by omega⟩)
    (fun h ↦ linearIndependent_map_ringHom (incl h).toRingHom (hξh_li h))
    (fun h a b hab ↦ by
      have _ := hfinEh h
      let _ : NumberField (Eh h) := numberField_of_finiteDimensional (K := K) (E := Eh h)
      change twistedHeight L_E c_E (affMulH (g (idx h))) (yE h a) ≤
        twistedHeight L_E c_E (affMulH (g (idx h))) (yE h b)
      rw [htw_eq h a, htw_eq h b]
      exact hξ_mono h hab)
    (fun h h0 ↦ hzh_ne h <| funext fun j ↦ (incl h).injective (by simpa [zE] using congrFun h0 j))
    (fun h a ↦ by
      have hdot : yE h a ⬝ᵥ zE h = incl h (ξh h a ⬝ᵥ zh h) := by
        simp only [yE, zE, dotProduct, map_sum, map_mul]; rfl
      rw [hdot, hξz h a, map_zero])
    hzE_ht
    (fun h a ↦ by
      have _ := hfinEh h
      let _ : NumberField (Eh h) := numberField_of_finiteDimensional (K := K) (E := Eh h)
      rw [show pullbackForms K E_tot (extDualForms L p) = L_E from rfl,
        htw_eq h a, log_affMulH, hξ_eq h a]
      exact hv_cube h a)

private lemma two_mul_sq_log_le_half_R1 {n : ℕ} (hn : 2 ≤ n) :
    2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ essLargeR1 n / 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hnR]
  have h1 : 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by
    calc 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ)
        ≤ 2 * (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2 * (n : ℝ) ^ 3 := by ring
  have h2 : 4 * (n : ℝ) ^ 3 ≤ essExtThreshold n := by
    rw [essExtThreshold_def]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
    have hpow2 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hprod : (1 : ℝ) ≤ (n : ℝ) ^ 3 * (4 : ℝ) ^ n := one_le_mul_of_one_le_of_one_le hpow1 hpow2
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity]
  linarith [essExtThreshold_le_essLargeR1 n]

private lemma eight_mul_div_sigma_le_two_pow_shells {n p : ℕ} (hn : 2 ≤ n)
    (hp1 : 1 ≤ p) (hpn : p < n) :
    8 * (n : ℝ) / essSubSigma n p ≤ (2 : ℝ) ^ essSubShells n p := by
  have hσ := essSubSigma_pos hn hp1 hpn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set X : ℝ := 8 * (n : ℝ) / essSubSigma n p
  have hX_pos : 0 < X := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hceil : Real.log X / Real.log 2 ≤ (essSubShells n p : ℝ) := by
    rw [essSubShells_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (Real.log X / Real.log 2)]
  have hlog_le : Real.log X ≤ Real.log ((2 : ℝ) ^ essSubShells n p) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2).mp hceil
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log hX_pos, Real.exp_log (by positivity)] at hexp

private lemma cover_bucket {K : Type*} [Field K] [NumberField K]
    {n r p : ℕ} (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : p < n)
    {S : Finset (Fin n → Kˣ)} (hS : S.card ≤ r)
    {T : Finset (Fin n → Kˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Kˣ)))
    (hTsum : ∀ x ∈ T, ∑ i : Fin n, (x i : K) = 1)
    {L : Place K → Fin n → Fin n → K}
    (hL_cell : ∀ v, L v = coordForms K n v ∨
      ∃ idx : Fin n, L v = essFormMatrix (by omega) idx)
    {w : Place K → Fin n → ℝ} (hw_fin : HasFiniteSupport w)
    (hw_sum : ∑ᶠ v : Place K, ∑ i : Fin n, w v i = 0)
    (hw_l1 : ∑ᶠ v : Place K, ∑ i : Fin n, |w v i| ≤ 2 * (n : ℝ) + 1)
    {B : Finset (Fin n → Kˣ)} (hBT : B ⊆ T) (hBR1 : ∀ y ∈ B, essLargeR1 n ≤ affLogH y)
    {a_cube : Fin (n.choose p - 1) → ℝ}
    (ha_box : ∀ a, |a_cube a| ≤ (n : ℝ) + 1)
    (ha_sum : ∑ k : Fin (n.choose p), a_cube ⟨min k.val (n.choose p - 2), by
      have := two_le_choose hp1 hpn; omega⟩ ≤ -essSubEpsGap n)
    (hB_gap : ∀ y ∈ B, ∃ v : Fin (n.choose p - 1) → ℝ,
      HasDualGap hp1 hpn L w y v ∧
      ∀ a, |v a - a_cube a| ≤ essAuxPolyDeltaCube (n.choose p) (essSubEpsGap n)) :
    ∃ 𝒱b : Finset (Submodule K (Fin n → K)),
      (𝒱b.card : ℝ) ≤ (essSubTotalM n p : ℝ) * (essSubShells n p : ℝ) *
        (1 + 8 * (n : ℝ) ^ 2) ^ r ∧
      (∀ V ∈ 𝒱b, V < ⊤) ∧
      ∀ y ∈ B, ∃ V ∈ 𝒱b, (fun i ↦ (y i : K)) ∈ V := by
  classical
  have hn0 : 0 < n := by omega
  have hΛ : 1 < 2 / essSubSigma n p :=
    (one_lt_div (essSubSigma_pos hn hp1 hpn)).mpr (by linarith [essSubSigma_le_half n p])
  have hf_pos (y : Fin n → Kˣ) (hyB : y ∈ B) : 0 < affLogH y :=
    lt_of_lt_of_le zero_lt_one ((one_le_essLargeR1 hn).trans (hBR1 y hyB))
  obtain ⟨k, g, hg_mem, hg_lac, hg_cov⟩ := exists_lacunary_interval_cover hf_pos hΛ
  have hk_lt : k < essSubTotalM n p :=
    lacunary_block_count_lt hn hp1 hpn hL_cell hw_fin hw_sum hw_l1 ha_box ha_sum g
      (fun i ↦ hBR1 (g i) (hg_mem i)) hg_lac (fun i ↦ hB_gap (g i) (hg_mem i))
  have hshell (i : Fin k) :
      ∃ 𝒱i : Finset (Submodule K (Fin n → K)),
        (𝒱i.card : ℝ) ≤ (essSubShells n p : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r ∧
        (∀ V ∈ 𝒱i, V < ⊤) ∧
        ∀ y ∈ B, affLogH (g i) ≤ affLogH y →
          affLogH y < (2 / essSubSigma n p) * affLogH (g i) →
          ∃ V ∈ 𝒱i, (fun j ↦ (y j : K)) ∈ V := by
    have hgi_R1 : essLargeR1 n ≤ affLogH (g i) := hBR1 (g i) (hg_mem i)
    set R_i : ℝ := affLogH (g i) / 2 with hRi_eq
    have hRi_pos : 0 < R_i := half_pos (hf_pos (g i) (hg_mem i))
    have hRi_lb : 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ R_i :=
      (two_mul_sq_log_le_half_R1 hn).trans (by linarith [hRi_eq])
    obtain ⟨𝒱i, hVi_card, hVi_lt, hVi_cov⟩ :=
      exists_proper_subspaces_medium_height hn0 hS hTrank hTsum hRi_pos hRi_lb (essSubShells n p)
    refine ⟨𝒱i, hVi_card, hVi_lt, fun y hyB hy_lo hy_hi ↦ hVi_cov y (hBT hyB) ?_ ?_⟩
    · have hgi_pos := hf_pos (g i) (hg_mem i)
      linarith [hRi_eq, affLogH_le_symLogH y]
    · have hσ_pos := essSubSigma_pos hn hp1 hpn
      have h1 : symLogH y ≤ (n : ℝ) * affLogH y := symLogH_le_mul_affLogH y
      have h2 : (n : ℝ) * affLogH y ≤ (n : ℝ) * ((2 / essSubSigma n p) * affLogH (g i)) :=
        mul_le_mul_of_nonneg_left hy_hi.le (Nat.cast_nonneg n)
      have h3 : (n : ℝ) * ((2 / essSubSigma n p) * affLogH (g i)) ≤
          (8 * (n : ℝ) / essSubSigma n p) * R_i := by
        have h4 : (4 * (n : ℝ) / essSubSigma n p) * R_i ≤
            (8 * (n : ℝ) / essSubSigma n p) * R_i :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
              hσ_pos.le) hRi_pos.le
        linarith [show (n : ℝ) * ((2 / essSubSigma n p) * affLogH (g i)) =
          (4 * (n : ℝ) / essSubSigma n p) * R_i by rw [hRi_eq]; ring]
      exact (h1.trans (h2.trans h3)).trans
        (mul_le_mul_of_nonneg_right (eight_mul_div_sigma_le_two_pow_shells hn hp1 hpn) hRi_pos.le)
  choose 𝒱i hVi_card hVi_lt hVi_cov using hshell
  refine ⟨Finset.univ.biUnion 𝒱i, ?_, ?_, ?_⟩
  · calc ((Finset.univ.biUnion 𝒱i).card : ℝ)
        ≤ ∑ i : Fin k, ((𝒱i i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, ((essSubShells n p : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r) :=
          Finset.sum_le_sum fun i _ ↦ hVi_card i
      _ = (k : ℝ) * ((essSubShells n p : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r) := by simp
      _ ≤ (essSubTotalM n p : ℝ) * (essSubShells n p : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lt.le) (by positivity)
  · intro V hV; obtain ⟨i, _, hVi⟩ := Finset.mem_biUnion.mp hV; exact hVi_lt i V hVi
  · intro y hyB
    obtain ⟨i, hlo, hhi⟩ := hg_cov y hyB
    obtain ⟨V, hVi, hyV⟩ := hVi_cov i y hyB hlo hhi
    exact ⟨V, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hVi⟩, hyV⟩

private lemma cover_fixed_p {K : Type*} [Field K] [NumberField K]
    {n r p : ℕ} (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : p < n)
    {S : Finset (Fin n → Kˣ)} (hS : S.card ≤ r)
    {T : Finset (Fin n → Kˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Kˣ)))
    (hTsum : ∀ x ∈ T, ∑ i : Fin n, (x i : K) = 1)
    {L : Place K → Fin n → Fin n → K}
    (hL_cell : ∀ v, L v = coordForms K n v ∨
      ∃ idx : Fin n, L v = essFormMatrix (by omega) idx)
    {w : Place K → Fin n → ℝ} (hw_fin : HasFiniteSupport w)
    (hw_sum : ∑ᶠ v : Place K, ∑ i : Fin n, w v i = 0)
    (hw_l1 : ∑ᶠ v : Place K, ∑ i : Fin n, |w v i| ≤ 2 * (n : ℝ) + 1)
    {T_good : Finset (Fin n → Kˣ)} (hTgT : T_good ⊆ T)
    (hTgR1 : ∀ y ∈ T_good, essLargeR1 n ≤ affLogH y) :
    ∃ 𝒱p : Finset (Submodule K (Fin n → K)),
      (𝒱p.card : ℝ) ≤ (2 : ℝ) ^ ((n + 1) * n.choose p) +
        (essSubGridBins n p : ℝ) ^ (n.choose p - 1) * (essSubTotalM n p : ℝ) *
          (essSubShells n p : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r ∧
      (∀ V ∈ 𝒱p, V < ⊤) ∧
      ∀ y ∈ T_good,
        ((∃ Z : Finset (Fin ((n + 1) * n.choose p)),
            essZeroLineSubspace K (by omega) p Z < ⊤ ∧
            (fun i ↦ (y i : K)) ∈ essZeroLineSubspace K (by omega) p Z) ∨
          ∃ v : Fin (n.choose p - 1) → ℝ, HasDualGap hp1 hpn L w y v) →
        ∃ V ∈ 𝒱p, (fun i ↦ (y i : K)) ∈ V := by
  classical
  have hn0 : 0 < n := by omega
  set N := n.choose p
  have hN : 2 ≤ N := two_le_choose hp1 hpn
  have hNpos : 0 < N := by omega
  set δ := essAuxPolyDeltaCube N (essSubEpsGap n)
  have hδ_pos : 0 < δ := essAuxPolyDeltaCube_pos hNpos (essSubEpsGap_pos hn)
  set M_grid := essSubGridBins n p
  let 𝒱_zero : Finset (Submodule K (Fin n → K)) :=
    ((Finset.univ : Finset (Finset (Fin ((n + 1) * N)))).image
      (essZeroLineSubspace K hn0 p)).filter (· < ⊤)
  have hVzero_card : (𝒱_zero.card : ℝ) ≤ (2 : ℝ) ^ ((n + 1) * N) := by
    have h1 : 𝒱_zero.card ≤ (Finset.univ : Finset (Finset (Fin ((n + 1) * N)))).card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    have h2 : (Finset.univ : Finset (Finset (Fin ((n + 1) * N)))).card = 2 ^ ((n + 1) * N) := by
      simp [Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast h1.trans_eq h2
  let P_inr (y : Fin n → Kˣ) : Prop := ∃ v : Fin (N - 1) → ℝ, HasDualGap hp1 hpn L w y v
  let T_inr := T_good.filter P_inr
  let vVec (y : Fin n → Kˣ) : Fin (N - 1) → ℝ := if hy : P_inr y then hy.choose else 0
  have hvVec_gap (y : Fin n → Kˣ) (hy : P_inr y) : HasDualGap hp1 hpn L w y (vVec y) := by
    simpa only [vVec, hy, ↓reduceDIte] using hy.choose_spec
  have hvVec_box (y : Fin n → Kˣ) (hy : P_inr y) (a : Fin (N - 1)) : |vVec y a| ≤ (n : ℝ) + 1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hbox, _, _⟩ := hvVec_gap y hy
    exact hbox a
  have hvVec_sum (y : Fin n → Kˣ) (hy : P_inr y) :
      ∑ k : Fin N, vVec y ⟨min k.val (N - 2), by omega⟩ ≤ -essSubEpsGap n := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hsum, _⟩ := hvVec_gap y hy
    exact hsum
  let grid (y : Fin n → Kˣ) (a : Fin (N - 1)) : Fin M_grid :=
    if hy : P_inr y then
      ⟨Nat.floor ((vVec y a + ((n : ℝ) + 1)) / δ), by
        have hbox := (abs_le.mp (hvVec_box y hy a)).2
        have hle : (vVec y a + ((n : ℝ) + 1)) / δ ≤ 2 * ((n : ℝ) + 1) / δ :=
          div_le_div_of_nonneg_right (by linarith) hδ_pos.le
        exact Nat.lt_succ_of_le (Nat.floor_mono hle)⟩
    else ⟨0, Nat.succ_pos _⟩
  have hbucket (b : Fin (N - 1) → Fin M_grid) :
      ∃ 𝒱b : Finset (Submodule K (Fin n → K)),
        (𝒱b.card : ℝ) ≤ (essSubTotalM n p : ℝ) * (essSubShells n p : ℝ) *
          (1 + 8 * (n : ℝ) ^ 2) ^ r ∧
        (∀ V ∈ 𝒱b, V < ⊤) ∧
        ∀ y ∈ T_inr.filter (fun y ↦ grid y = b), ∃ V ∈ 𝒱b, (fun i ↦ (y i : K)) ∈ V := by
    let B := T_inr.filter fun y ↦ grid y = b
    rcases B.eq_empty_or_nonempty with hBempty | ⟨y₀, hy₀B⟩
    · exact ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
        by simp, fun y hy ↦ by simp [B, hBempty] at hy⟩
    · have hy₀_inr : P_inr y₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₀B).1).2
      have hB_cube (y : Fin n → Kˣ) (hyB : y ∈ B) (a : Fin (N - 1)) :
          |vVec y a - vVec y₀ a| ≤ δ := by
        have hy_inr : P_inr y := (Finset.mem_filter.mp (Finset.mem_filter.mp hyB).1).2
        have hgrid_eq : grid y a = grid y₀ a := by
          rw [(Finset.mem_filter.mp hyB).2, (Finset.mem_filter.mp hy₀B).2]
        have hfl_eq : Nat.floor ((vVec y a + ((n : ℝ) + 1)) / δ) =
            Nat.floor ((vVec y₀ a + ((n : ℝ) + 1)) / δ) := by
          simpa [grid, hy_inr, hy₀_inr] using congrArg Fin.val hgrid_eq
        set m := Nat.floor ((vVec y₀ a + ((n : ℝ) + 1)) / δ)
        have hnn1 : 0 ≤ (vVec y a + ((n : ℝ) + 1)) / δ :=
          div_nonneg (by linarith [(abs_le.mp (hvVec_box y hy_inr a)).1]) hδ_pos.le
        have hnn2 : 0 ≤ (vVec y₀ a + ((n : ℝ) + 1)) / δ :=
          div_nonneg (by linarith [(abs_le.mp (hvVec_box y₀ hy₀_inr a)).1]) hδ_pos.le
        have h1lo : (m : ℝ) ≤ (vVec y a + ((n : ℝ) + 1)) / δ := hfl_eq ▸ Nat.floor_le hnn1
        have h1hi : (vVec y a + ((n : ℝ) + 1)) / δ < (m : ℝ) + 1 :=
          hfl_eq ▸ Nat.lt_floor_add_one _
        have h2lo : (m : ℝ) ≤ (vVec y₀ a + ((n : ℝ) + 1)) / δ := Nat.floor_le hnn2
        have h2hi : (vVec y₀ a + ((n : ℝ) + 1)) / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        have hdiv : |(vVec y a - vVec y₀ a) / δ| ≤ 1 := by
          rw [show (vVec y a - vVec y₀ a) / δ =
            (vVec y a + ((n : ℝ) + 1)) / δ - (vVec y₀ a + ((n : ℝ) + 1)) / δ by ring]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        rwa [abs_div, abs_of_pos hδ_pos, div_le_one hδ_pos] at hdiv
      exact cover_bucket hn hp1 hpn hS hTrank hTsum hL_cell hw_fin hw_sum hw_l1
        (fun y hy ↦ hTgT (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)
        (fun y hy ↦ hTgR1 y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)
        (hvVec_box y₀ hy₀_inr) (hvVec_sum y₀ hy₀_inr)
        (fun y hy ↦ ⟨vVec y, hvVec_gap y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2,
          hB_cube y hy⟩)
  choose 𝒱b hVb_card hVb_lt hVb_cov using hbucket
  let 𝒱_inr : Finset (Submodule K (Fin n → K)) := Finset.univ.biUnion 𝒱b
  have hVinr_card : (𝒱_inr.card : ℝ) ≤ (M_grid : ℝ) ^ (N - 1) * (essSubTotalM n p : ℝ) *
      (essSubShells n p : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r := by
    calc (𝒱_inr.card : ℝ)
        ≤ ∑ b : Fin (N - 1) → Fin M_grid, ((𝒱b b).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _b : Fin (N - 1) → Fin M_grid,
            ((essSubTotalM n p : ℝ) * (essSubShells n p : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r) :=
          Finset.sum_le_sum fun b _ ↦ hVb_card b
      _ = (M_grid : ℝ) ^ (N - 1) * (essSubTotalM n p : ℝ) *
            (essSubShells n p : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r := by
          simp [Fintype.card_fin]; ring
  refine ⟨𝒱_zero ∪ 𝒱_inr, ?_, ?_, ?_⟩
  · calc ((𝒱_zero ∪ 𝒱_inr).card : ℝ)
        ≤ (𝒱_zero.card : ℝ) + (𝒱_inr.card : ℝ) := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ (2 : ℝ) ^ ((n + 1) * N) + (M_grid : ℝ) ^ (N - 1) * (essSubTotalM n p : ℝ) *
            (essSubShells n p : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r :=
          add_le_add hVzero_card hVinr_card
  · intro V hV
    rcases Finset.mem_union.mp hV with h | h
    · exact (Finset.mem_filter.mp h).2
    · obtain ⟨b, _, hVb⟩ := Finset.mem_biUnion.mp h
      exact hVb_lt b V hVb
  · intro y hyGood hor
    rcases hor with ⟨Z, hZlt, hyZ⟩ | hinr
    · refine ⟨essZeroLineSubspace K hn0 p Z, Finset.mem_union_left _ ?_, hyZ⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ Z), hZlt⟩
    · have hyInr : y ∈ T_inr := Finset.mem_filter.mpr ⟨hyGood, hinr⟩
      obtain ⟨V, hVb, hyV⟩ := hVb_cov (grid y) y (Finset.mem_filter.mpr ⟨hyInr, rfl⟩)
      exact ⟨V, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨grid y, Finset.mem_univ _, hVb⟩),
        hyV⟩

end Helpers

/-! ### Part 3: Main Large-Height Cell Covering Theorem -/

section MainTheorem

/-- **Large-height subspace covering for a single cell**: every large-height point `y ∈ T`
(`essLargeR1 n ≤ affLogH y`) lying in a small-twisted-height cell
(`twistedHeight L w (affMulH y) y ≤ (affMulH y) ^ (-7 / (8 * n))`) belongs to one of at most
`essLargeCellCard n r` proper subspaces of `K ^ n`. -/
theorem exists_proper_subspaces_large_cell {K : Type*} [Field K] [NumberField K]
    {n r : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n → Kˣ)} (hS : S.card ≤ r)
    {T : Finset (Fin n → Kˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Kˣ)))
    (hTsum : ∀ x ∈ T, ∑ i : Fin n, (x i : K) = 1)
    {L : Place K → Fin n → Fin n → K}
    (hL_cell : ∀ v, L v = coordForms K n v ∨
      ∃ idx : Fin n, L v = essFormMatrix (by omega) idx)
    {w : Place K → Fin n → ℝ} (hw_fin : HasFiniteSupport w)
    (hw_sum : ∑ᶠ v : Place K, ∑ i : Fin n, w v i = 0)
    (hw_l1 : ∑ᶠ v : Place K, ∑ i : Fin n, |w v i| ≤ 2 * (n : ℝ) + 1) :
    ∃ 𝒱 : Finset (Submodule K (Fin n → K)),
      (𝒱.card : ℝ) ≤ essLargeCellCard n r ∧
      (∀ V ∈ 𝒱, V < ⊤) ∧
      ∀ y ∈ T, essLargeR1 n ≤ affLogH y →
        twistedHeight L w (affMulH y) (fun i ↦ (y i : K)) ≤
          (affMulH y) ^ (-(7 : ℝ) / (8 * (n : ℝ))) →
        ∃ V ∈ 𝒱, (fun i ↦ (y i : K)) ∈ V := by
  classical
  let T_good := T.filter fun y ↦ essLargeR1 n ≤ affLogH y ∧
    twistedHeight L w (affMulH y) (fun i ↦ (y i : K)) ≤
      (affMulH y) ^ (-(7 : ℝ) / (8 * (n : ℝ)))
  have hcover_p (p : ℕ) (hp : p ∈ Finset.Ico 1 n) :=
    cover_fixed_p hn (Finset.mem_Ico.mp hp).1 (Finset.mem_Ico.mp hp).2
      hS hTrank hTsum hL_cell hw_fin hw_sum hw_l1
      (Finset.filter_subset _ T) (fun y (hy : y ∈ T_good) ↦ (Finset.mem_filter.mp hy).2.1)
  choose 𝒱p hVp_card hVp_lt hVp_cov using hcover_p
  refine ⟨(Finset.Ico 1 n).attach.biUnion fun p ↦ 𝒱p p.val p.property, ?_, ?_, ?_⟩
  · calc (((Finset.Ico 1 n).attach.biUnion fun p ↦ 𝒱p p.val p.property).card : ℝ)
        ≤ ∑ p ∈ (Finset.Ico 1 n).attach, ((𝒱p p.val p.property).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ p ∈ (Finset.Ico 1 n).attach,
            ((2 : ℝ) ^ ((n + 1) * n.choose p.val) +
              (essSubGridBins n p.val : ℝ) ^ (n.choose p.val - 1) * (essSubTotalM n p.val : ℝ) *
                (essSubShells n p.val : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r) :=
          Finset.sum_le_sum fun p _ ↦ hVp_card p.val p.property
      _ = essLargeCellCard n r := by
          rw [essLargeCellCard_def, Finset.sum_attach (Finset.Ico 1 n) (fun p ↦
            (2 : ℝ) ^ ((n + 1) * n.choose p) +
              (essSubGridBins n p : ℝ) ^ (n.choose p - 1) * (essSubTotalM n p : ℝ) *
                (essSubShells n p : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r)]
  · intro V hV
    obtain ⟨p, _, hVp⟩ := Finset.mem_biUnion.mp hV
    exact hVp_lt p.val p.property V hVp
  · intro y hyT hyR1 hysmall
    have hyGood : y ∈ T_good := Finset.mem_filter.mpr ⟨hyT, hyR1, hysmall⟩
    obtain ⟨p, hp1, hpn, hor⟩ := exists_plucker_dual_gap hn hL_cell hw_fin hw_sum hw_l1
      ((essExtThreshold_le_essLargeR1 n).trans hyR1) hysmall
    have hp : p ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hp1, hpn⟩
    have hor' : (∃ Z : Finset (Fin ((n + 1) * n.choose p)),
          essZeroLineSubspace K (by omega) p Z < ⊤ ∧
          (fun i ↦ (y i : K)) ∈ essZeroLineSubspace K (by omega) p Z) ∨
        ∃ v : Fin (n.choose p - 1) → ℝ, HasDualGap hp1 hpn L w y v := by
      rcases hor with hzero | ⟨E, hfinE, z, ξ, hz_ne, hξ_li, hξz, _, _, hξ_mono, hbox, hsum, hht⟩
      · exact Or.inl hzero
      · let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
        refine Or.inr ⟨fun a ↦ Real.log (twistedHeight (pullbackForms K E (extDualForms L p))
            (pullbackWeights K E (fun u l ↦ -extWeights w p u l)) (affMulH y) (ξ a)) /
            affLogH y, E, hfinE, z, ξ, hz_ne, hξ_li, hξz, hξ_mono, fun _ ↦ rfl, hbox, ?_, ?_⟩
        · rw [essSubEpsGap_def, ← neg_div]; exact hsum
        · rw [essSubCLo_def]; exact hht
    obtain ⟨V, hVp, hyV⟩ := hVp_cov p hp y hyGood hor'
    exact ⟨V, Finset.mem_biUnion.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, hVp⟩, hyV⟩

end MainTheorem

end TauCeti
