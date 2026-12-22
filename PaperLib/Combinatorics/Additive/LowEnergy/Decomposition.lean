/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

import PaperLib.Combinatorics.Additive.DyadicPigeonhole
import PaperLib.Combinatorics.Additive.EnergySubadditivity
import PaperLib.Combinatorics.Additive.LowEnergy.CollinearEnergy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dyadic Sum-Shell Extraction and the $71 / 26$ Low-Energy Partition over $\mathbb{R}$

This module proves an unconditional low-energy set partition over `ℝ` at exponent `30 / 11 + o(1)`
(strictly below Shakan's exponent `71 / 26`, since `71 / 26 - 30 / 11 = 1 / 286 > 0`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), combining
`PaperLib.Finset.pow_four_mul_mulEnergy_le_of_degree_bounds` with iterated dyadic pigeonholing and
fourth-root subadditivity of multiplicative energy:

1. **Single-step extraction (`PaperLib.Finset.exists_subset_mulEnergy_le_of_addEnergy_gt`)**:
   if `R ⊆ A₀ ⊆ ℝ \ {0}` satisfies `(#A₀ : ℝ) ^ (30 / 11) < (E[R] : ℝ)`, dyadic pigeonholing on
   sumset multiplicities in `R + R` followed by dyadic pigeonholing on vertex degrees in `R`
   extracts a nonempty subset `Q ⊆ R` satisfying
   `(Eₘ[Q] : ℝ) ≤ 10 ^ 14 * (Real.log (2 * #A₀)) ^ 8 * (#A₀ : ℝ) ^ (-14 / 11) * (#Q : ℝ) ^ 4`.
2. **Zero-free partition
   (`PaperLib.Finset.exists_partition_energy_thirty_elevenths_of_notMem_zero`)**: greedy strong
   induction on `#R` combined with fourth-root subadditivity over `ℝˣ`
   (`Finset.mulEnergy_biUnion_le_sum_rpow_pow_four`) partitions every `A₀ ⊆ ℝ \ {0}` into disjoint
   `B, C'` with `(E[B] : ℝ) ≤ (#A₀ : ℝ) ^ (30 / 11)` and
   `(Eₘ[C'] : ℝ) ≤ 10 ^ 14 * (Real.log (2 * #A₀)) ^ 8 * (#A₀ : ℝ) ^ (30 / 11)`.
3. **Full `71 / 26` partition
   (`PaperLib.Finset.exists_partition_addEnergy_and_mulEnergy_le_rpow`)**:
   absorbs `(Real.log (2 * #A)) ^ 8` into `(#A : ℝ) ^ (1 / 286)` via `Real.log_le_rpow_div` and
   re-inserts `0` via `Finset.addEnergy_union_le_eight_mul_add`, partitioning any `A : Finset ℝ`
   into disjoint `B, C'` with both `(E[B] : ℝ)` and `(Eₘ[C'] : ℝ)` bounded by
   `C * (#A : ℝ) ^ (71 / 26)`.

## Main declarations

* `PaperLib.Finset.exists_subset_mulEnergy_le_of_addEnergy_gt`: single-step dyadic subset
  extraction from high additive energy to low fourth-root multiplicative energy density.
* `PaperLib.Finset.exists_partition_energy_thirty_elevenths_of_notMem_zero`: greedy energy
  partition at exponent `30 / 11` with polylogarithmic factor for zero-free finite real sets.
* `PaperLib.Finset.exists_partition_addEnergy_and_mulEnergy_le_rpow`: unconditional low-energy
  partition of arbitrary finite subsets `A ⊆ ℝ` at exponent `71 / 26`.

## References

* Oliver Roche-Newton, Audie Warren, *Additive and multiplicative Sidon sets*, arXiv:2103.13066
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Pointwise Combinatorics.Additive

namespace PaperLib.Finset

/-! ### 1. Sumset Representation Counts and Logarithmic Estimates -/

section Preliminaries

private theorem card_filter_add_eq_le_card_left (R : Finset ℝ) (a : ℝ) :
    #((R ×ˢ R).filter fun p ↦ p.1 + p.2 = a) ≤ #R := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hfst
    dsimp only at hfst
    have h1 : x₁ + y₁ = a := (mem_filter.mp (mem_coe.mp hp₁)).2
    have h2 : x₂ + y₂ = a := (mem_filter.mp (mem_coe.mp hp₂)).2
    exact Prod.ext hfst (by linarith)

private theorem sum_card_filter_add_eq_on_subset (R S : Finset ℝ) :
    ∑ s ∈ S, #((R ×ˢ R).filter fun p ↦ p.1 + p.2 = s) =
      ∑ q ∈ R, #(R.filter fun y ↦ q + y ∈ S) := by
  rw [sum_card_fiberwise_eq_card_filter]
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [← sum_product R R (fun p ↦ if p.1 + p.2 ∈ S then (1 : ℕ) else 0)]

private theorem addEnergy_le_card_cube_real (R : Finset ℝ) :
    E[R] ≤ #R ^ 3 := by
  rw [addEnergy_eq_sum_sq' R R]
  calc ∑ a ∈ R + R, #((R ×ˢ R).filter fun p ↦ p.1 + p.2 = a) ^ 2
      ≤ ∑ a ∈ R + R, #R * #((R ×ˢ R).filter fun p ↦ p.1 + p.2 = a) := by
        refine sum_le_sum fun a _ ↦ ?_
        rw [sq]
        exact Nat.mul_le_mul_right _ (card_filter_add_eq_le_card_left R a)
    _ = #R * ∑ a ∈ R + R, #((R ×ˢ R).filter fun p ↦ p.1 + p.2 = a) := (mul_sum ..).symm
    _ = #R * #((R ×ˢ R).filter fun p ↦ p.1 + p.2 ∈ R + R) := by
        rw [sum_card_fiberwise_eq_card_filter]
    _ = #R ^ 3 := by
        rw [filter_eq_self.mpr, card_product]
        · ring
        · intro p hp
          exact add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2

private theorem log_two_mul_bounds {s : ℕ} {N : ℝ} (hs : 1 ≤ s) (hN : 2 ≤ N)
    (hsN : (s : ℝ) ≤ N ^ 2) :
    1 ≤ Real.log (2 * N) ∧
      Real.log N ≤ Real.log (2 * N) ∧
      ((Nat.log 2 s + 1 : ℕ) : ℝ) ≤ 3 * Real.log (2 * N) := by
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have _hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hlog4_le : Real.log 4 ≤ Real.log (2 * N) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hL_ge1 : 1 ≤ Real.log (2 * N) := by linarith
  have hlogN_le : Real.log N ≤ Real.log (2 * N) :=
    Real.log_le_log (by linarith) (by linarith)
  have hpow_nat : 2 ^ (Nat.log 2 s + 1) ≤ 2 * s := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hpow_real : (2 : ℝ) ^ (Nat.log 2 s + 1) ≤ (2 * N) ^ (2 : ℕ) := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 s + 1) ≤ 2 * (s : ℝ) := by exact_mod_cast hpow_nat
    calc (2 : ℝ) ^ (Nat.log 2 s + 1) ≤ 2 * (s : ℝ) := h1
      _ ≤ 2 * N ^ 2 := by linarith
      _ ≤ 4 * N ^ 2 := by nlinarith
      _ = (2 * N) ^ (2 : ℕ) := by ring
  have hlog_pow := Real.log_le_log (by positivity) hpow_real
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  have hcast_nonneg : 0 ≤ ((Nat.log 2 s + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul_gt : (2 / 3 : ℝ) * ((Nat.log 2 s + 1 : ℕ) : ℝ) ≤
      ((Nat.log 2 s + 1 : ℕ) : ℝ) * Real.log 2 := by nlinarith
  have h2_cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2_cast] at hlog_pow
  exact ⟨hL_ge1, hlogN_le, by linarith⟩

end Preliminaries

/-! ### 2. Single-Step Extraction at Exponent $30 / 11$ -/

section SingleStep

private theorem monomial_collapse_real {N Rc Sc L τ σ Qc W₁ natLogS EmQ : ℝ}
    (hN_ge2 : 2 ≤ N) (hRc_ge2 : 2 ≤ Rc) (hRc_le_N : Rc ≤ N)
    (hSc_nonneg : 0 ≤ Sc) (hQc_nonneg : 0 ≤ Qc) (hQc_le_N : Qc ≤ N)
    (hL_ge1 : 1 ≤ L) (hnatLogS_le : natLogS ≤ 3 * L)
    (hτ_pos : 0 < τ) (hτ_le_N : τ ≤ N)
    (hσ_pos : 0 < σ) (hσ_le_N : σ ≤ N)
    (hW₁_le_N2 : W₁ ≤ N ^ 2) (hτS_le_W₁ : τ * Sc ≤ W₁)
    (hW₁_le_U : W₁ ≤ 12 * L * (σ * Qc))
    (hA1 : N ^ ((30 : ℝ) / 11) ≤ 24 * L * (τ ^ 2 * Sc))
    (hEm_raw : σ ^ 4 * EmQ ≤
      65796 * natLogS * Rc ^ 2 *
        ((σ * Qc) ^ 2 + σ * Qc * Sc ^ 2 +
          Rc ^ (4 / 3 : ℝ) * Sc ^ (8 / 3 : ℝ) + Rc ^ 2 * Sc ^ 2)) :
    EmQ ≤ (10 : ℝ) ^ 14 * L ^ 8 * N ^ (-(14 : ℝ) / 11) * Qc ^ 4 := by
  have hN_pos : 0 < N := by linarith
  have hN_ge1 : 1 ≤ N := by linarith
  have hRc_pos : 0 < Rc := by linarith
  have _hL_pos : 0 < L := by linarith
  set U : ℝ := σ * Qc
  have hU_nn : 0 ≤ U := mul_nonneg hσ_pos.le hQc_nonneg
  have hU_le_N2 : U ≤ N ^ 2 := by
    calc U = σ * Qc := rfl
      _ ≤ N * N := mul_le_mul hσ_le_N hQc_le_N hQc_nonneg hN_pos.le
      _ = N ^ 2 := (sq N).symm
  have hτS_le_U : τ * Sc ≤ 12 * L * U := hτS_le_W₁.trans hW₁_le_U
  have hU_lo : N ^ ((19 : ℝ) / 11) ≤ 288 * L ^ 2 * U := by
    refine le_of_mul_le_mul_right ?_ hN_pos
    have hN_split : N ^ ((19 : ℝ) / 11) * N = N ^ ((30 : ℝ) / 11) := by
      nth_rw 2 [← Real.rpow_one N]
      rw [← Real.rpow_add hN_pos]
      norm_num
    rw [hN_split]
    calc N ^ ((30 : ℝ) / 11) ≤ 24 * L * (τ ^ 2 * Sc) := hA1
      _ = 24 * L * τ * (τ * Sc) := by ring
      _ ≤ 24 * L * N * (12 * L * U) := by
          refine mul_le_mul ?_ hτS_le_U (mul_nonneg hτ_pos.le hSc_nonneg) (by positivity)
          exact mul_le_mul_of_nonneg_left hτ_le_N (by positivity)
      _ = (288 * L ^ 2 * U) * N := by ring
  have hN_rpow_mono : N ^ (-(16 : ℝ) / 11) ≤ N ^ (-(14 : ℝ) / 11) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
  have hterm1 : Rc ^ 2 * U ^ 2 ≤ 82944 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4 := by
    have hsq_U : N ^ ((38 : ℝ) / 11) ≤ 82944 * L ^ 4 * U ^ 2 := by
      have hexp : (N ^ ((19 : ℝ) / 11)) ^ (2 : ℕ) = N ^ ((38 : ℝ) / 11) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        norm_num
      calc N ^ ((38 : ℝ) / 11) = (N ^ ((19 : ℝ) / 11)) ^ (2 : ℕ) := hexp.symm
        _ ≤ (288 * L ^ 2 * U) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hU_lo 2
        _ = 82944 * L ^ 4 * U ^ 2 := by ring
    have hN2 : N ^ 2 ≤ 82944 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 2 := by
      have hsplit : N ^ 2 = N ^ ((38 : ℝ) / 11) * N ^ (-(16 : ℝ) / 11) := by
        rw [← Real.rpow_add hN_pos]
        norm_num
      have hL47 : L ^ 4 ≤ L ^ 7 := pow_le_pow_right₀ hL_ge1 (by norm_num)
      calc N ^ 2 = N ^ ((38 : ℝ) / 11) * N ^ (-(16 : ℝ) / 11) := hsplit
        _ ≤ (82944 * L ^ 4 * U ^ 2) * N ^ (-(16 : ℝ) / 11) :=
            mul_le_mul_of_nonneg_right hsq_U (by positivity)
        _ = 82944 * U ^ 2 * (L ^ 4 * N ^ (-(16 : ℝ) / 11)) := by ring
        _ ≤ 82944 * U ^ 2 * (L ^ 7 * N ^ (-(14 : ℝ) / 11)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hL47 hN_rpow_mono (by positivity) (by positivity)
        _ = 82944 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 2 := by ring
    calc Rc ^ 2 * U ^ 2 ≤ N ^ 2 * U ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRc_pos.le hRc_le_N 2) (sq_nonneg U)
      _ ≤ (82944 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 2) * U ^ 2 :=
          mul_le_mul_of_nonneg_right hN2 (sq_nonneg U)
      _ = 82944 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4 := by ring
  have hN4S2 : N ^ 4 * Sc ^ 2 ≤ 11943936 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4 := by
    have hSN : Sc * N ^ ((30 : ℝ) / 11) ≤ 3456 * L ^ 3 * U ^ 2 := by
      calc Sc * N ^ ((30 : ℝ) / 11)
          ≤ Sc * (24 * L * (τ ^ 2 * Sc)) := mul_le_mul_of_nonneg_left hA1 hSc_nonneg
        _ = 24 * L * (τ * Sc) ^ 2 := by ring
        _ ≤ 24 * L * (12 * L * U) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (mul_nonneg hτ_pos.le hSc_nonneg) hτS_le_U 2) (by positivity)
        _ = 3456 * L ^ 3 * U ^ 2 := by ring
    have hS2N60 : Sc ^ 2 * N ^ ((60 : ℝ) / 11) ≤ 11943936 * L ^ 6 * U ^ 4 := by
      have hexp : (N ^ ((30 : ℝ) / 11)) ^ (2 : ℕ) = N ^ ((60 : ℝ) / 11) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        norm_num
      calc Sc ^ 2 * N ^ ((60 : ℝ) / 11)
          = (Sc * N ^ ((30 : ℝ) / 11)) ^ (2 : ℕ) := by rw [mul_pow, hexp]
        _ ≤ (3456 * L ^ 3 * U ^ 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hSN 2
        _ = 11943936 * L ^ 6 * U ^ 4 := by ring
    have hsplit4 : N ^ 4 = N ^ ((60 : ℝ) / 11) * N ^ (-(16 : ℝ) / 11) := by
      rw [← Real.rpow_add hN_pos]
      norm_num
    have hL67 : L ^ 6 ≤ L ^ 7 := pow_le_pow_right₀ hL_ge1 (by norm_num)
    calc N ^ 4 * Sc ^ 2 = (Sc ^ 2 * N ^ ((60 : ℝ) / 11)) * N ^ (-(16 : ℝ) / 11) := by
          rw [hsplit4]
          ring
      _ ≤ (11943936 * L ^ 6 * U ^ 4) * N ^ (-(16 : ℝ) / 11) :=
          mul_le_mul_of_nonneg_right hS2N60 (by positivity)
      _ = 11943936 * U ^ 4 * (L ^ 6 * N ^ (-(16 : ℝ) / 11)) := by ring
      _ ≤ 11943936 * U ^ 4 * (L ^ 7 * N ^ (-(14 : ℝ) / 11)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hL67 hN_rpow_mono (by positivity) (by positivity)
      _ = 11943936 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4 := by ring
  have hRc2 : Rc ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hRc_pos.le hRc_le_N 2
  have hterm2 : Rc ^ 2 * (U * Sc ^ 2) ≤ 11943936 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4 := by
    have hle : Rc ^ 2 * (U * Sc ^ 2) ≤ N ^ 4 * Sc ^ 2 := by
      calc Rc ^ 2 * (U * Sc ^ 2) = (Rc ^ 2 * U) * Sc ^ 2 := by ring
        _ ≤ (N ^ 2 * N ^ 2) * Sc ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hRc2 hU_le_N2 hU_nn (sq_nonneg N)) (sq_nonneg Sc)
        _ = N ^ 4 * Sc ^ 2 := by ring
    exact hle.trans hN4S2
  have hterm4 : Rc ^ 2 * (Rc ^ 2 * Sc ^ 2) ≤
      11943936 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4 := by
    have hle : Rc ^ 2 * (Rc ^ 2 * Sc ^ 2) ≤ N ^ 4 * Sc ^ 2 := by
      calc Rc ^ 2 * (Rc ^ 2 * Sc ^ 2) = (Rc ^ 2 * Rc ^ 2) * Sc ^ 2 := by ring
        _ ≤ (N ^ 2 * N ^ 2) * Sc ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hRc2 hRc2 (sq_nonneg Rc) (sq_nonneg N)) (sq_nonneg Sc)
        _ = N ^ 4 * Sc ^ 2 := by ring
    exact hle.trans hN4S2
  have hterm3 : Rc ^ 2 * (Rc ^ (4 / 3 : ℝ) * Sc ^ (8 / 3 : ℝ)) ≤
      286654464 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4 := by
    have hS8N240 : Sc ^ 8 * N ^ ((240 : ℝ) / 11) ≤
        (24 : ℝ) ^ 8 * (12 : ℝ) ^ 12 * L ^ 20 * U ^ 12 * N ^ 8 := by
      have hexp : (N ^ ((30 : ℝ) / 11)) ^ (8 : ℕ) = N ^ ((240 : ℝ) / 11) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        norm_num
      have hτS_4 : (τ * Sc) ^ 4 ≤ (N ^ 2) ^ 4 :=
        pow_le_pow_left₀ (mul_nonneg hτ_pos.le hSc_nonneg) (hτS_le_W₁.trans hW₁_le_N2) 4
      have hτS_12 : (τ * Sc) ^ 12 ≤ (12 * L * U) ^ 12 :=
        pow_le_pow_left₀ (mul_nonneg hτ_pos.le hSc_nonneg) hτS_le_U 12
      calc Sc ^ 8 * N ^ ((240 : ℝ) / 11)
          = Sc ^ 8 * (N ^ ((30 : ℝ) / 11)) ^ (8 : ℕ) := by rw [hexp]
        _ ≤ Sc ^ 8 * (24 * L * (τ ^ 2 * Sc)) ^ (8 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hA1 8) (by positivity)
        _ = (24 : ℝ) ^ 8 * L ^ 8 * ((τ * Sc) ^ 12 * (τ * Sc) ^ 4) := by ring
        _ ≤ (24 : ℝ) ^ 8 * L ^ 8 * ((12 * L * U) ^ 12 * (N ^ 2) ^ 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hτS_12 hτS_4 (by positivity) (by positivity)
        _ = (24 : ℝ) ^ 8 * (12 : ℝ) ^ 12 * L ^ 20 * U ^ 12 * N ^ 8 := by ring
    have hcube_le : Rc ^ (10 : ℕ) * Sc ^ (8 : ℕ) ≤
        (286654464 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4) ^ (3 : ℕ) := by
      have hsplit10 : N ^ (10 : ℕ) = N ^ ((240 : ℝ) / 11) * N ^ (-(130 : ℝ) / 11) := by
        rw [← Real.rpow_add hN_pos]
        norm_num
      have hsplit8 : N ^ (8 : ℕ) * N ^ (-(130 : ℝ) / 11) = N ^ (-(42 : ℝ) / 11) := by
        rw [← Real.rpow_natCast N 8, ← Real.rpow_add hN_pos]
        norm_num
      have hN42 : (N ^ (-(14 : ℝ) / 11)) ^ (3 : ℕ) = N ^ (-(42 : ℝ) / 11) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        norm_num
      have hL20_21 : L ^ 20 ≤ L ^ 21 := pow_le_pow_right₀ hL_ge1 (by norm_num)
      have hc_le : (24 : ℝ) ^ 8 * (12 : ℝ) ^ 12 ≤ (286654464 : ℝ) ^ 3 := by norm_num
      calc Rc ^ (10 : ℕ) * Sc ^ (8 : ℕ)
          ≤ N ^ (10 : ℕ) * Sc ^ (8 : ℕ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRc_pos.le hRc_le_N 10) (by positivity)
        _ = (Sc ^ 8 * N ^ ((240 : ℝ) / 11)) * N ^ (-(130 : ℝ) / 11) := by
            rw [hsplit10]
            ring
        _ ≤ ((24 : ℝ) ^ 8 * (12 : ℝ) ^ 12 * L ^ 20 * U ^ 12 * N ^ 8) *
              N ^ (-(130 : ℝ) / 11) :=
            mul_le_mul_of_nonneg_right hS8N240 (by positivity)
        _ = ((24 : ℝ) ^ 8 * (12 : ℝ) ^ 12 * L ^ 20) * (N ^ 8 * N ^ (-(130 : ℝ) / 11)) *
              U ^ 12 := by ring
        _ = ((24 : ℝ) ^ 8 * (12 : ℝ) ^ 12 * L ^ 20) * N ^ (-(42 : ℝ) / 11) * U ^ 12 := by
            rw [hsplit8]
        _ ≤ ((286654464 : ℝ) ^ 3 * L ^ 21) * N ^ (-(42 : ℝ) / 11) * U ^ 12 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul hc_le hL20_21 (by positivity) (by positivity)
        _ = (286654464 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4) ^ (3 : ℕ) := by
            rw [← hN42]
            ring
    have hlhs_rpow : (Rc ^ (10 : ℕ) * Sc ^ (8 : ℕ)) ^ (1 / 3 : ℝ) =
        Rc ^ 2 * (Rc ^ (4 / 3 : ℝ) * Sc ^ (8 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have hR10 : (Rc ^ (10 : ℕ)) ^ (1 / 3 : ℝ) = Rc ^ 2 * Rc ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast Rc 10, ← Real.rpow_mul hRc_pos.le]
        have hadd : ((10 : ℕ) : ℝ) * (1 / 3 : ℝ) = (2 : ℝ) + 4 / 3 := by norm_num
        rw [hadd, Real.rpow_add hRc_pos, Real.rpow_two]
      have hS8 : (Sc ^ (8 : ℕ)) ^ (1 / 3 : ℝ) = Sc ^ (8 / 3 : ℝ) := by
        rw [← Real.rpow_natCast Sc 8, ← Real.rpow_mul hSc_nonneg]
        norm_num
      rw [hR10, hS8, mul_assoc]
    have hrhs_rpow :
        ((286654464 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) =
          286654464 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← hlhs_rpow, ← hrhs_rpow]
    exact Real.rpow_le_rpow (by positivity) hcube_le (by norm_num)
  have hinner4 :
      Rc ^ 2 * (U ^ 2 + U * Sc ^ 2 + Rc ^ (4 / 3 : ℝ) * Sc ^ (8 / 3 : ℝ) + Rc ^ 2 * Sc ^ 2) ≤
        310625280 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4 := by
    have hexpand :
        Rc ^ 2 * (U ^ 2 + U * Sc ^ 2 + Rc ^ (4 / 3 : ℝ) * Sc ^ (8 / 3 : ℝ) + Rc ^ 2 * Sc ^ 2) =
          Rc ^ 2 * U ^ 2 + Rc ^ 2 * (U * Sc ^ 2) +
            Rc ^ 2 * (Rc ^ (4 / 3 : ℝ) * Sc ^ (8 / 3 : ℝ)) +
            Rc ^ 2 * (Rc ^ 2 * Sc ^ 2) := by ring
    rw [hexpand]
    linarith
  have hσ4_EmQ : EmQ * σ ^ 4 ≤
      ((10 : ℝ) ^ 14 * L ^ 8 * N ^ (-(14 : ℝ) / 11) * Qc ^ 4) * σ ^ 4 := by
    have hcoeff : 65796 * (3 * L) * (310625280 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4) ≤
        ((10 : ℝ) ^ 14 * L ^ 8 * N ^ (-(14 : ℝ) / 11) * Qc ^ 4) * σ ^ 4 := by
      have hU4 : U ^ 4 = σ ^ 4 * Qc ^ 4 := by
        dsimp only [U]
        ring
      rw [hU4]
      have hnn : 0 ≤ L ^ 8 * N ^ (-(14 : ℝ) / 11) * Qc ^ 4 * σ ^ 4 := by positivity
      have hc : (65796 : ℝ) * 3 * 310625280 ≤ (10 : ℝ) ^ 14 := by norm_num
      calc 65796 * (3 * L) * (310625280 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * (σ ^ 4 * Qc ^ 4))
          = ((65796 : ℝ) * 3 * 310625280) *
              (L ^ 8 * N ^ (-(14 : ℝ) / 11) * Qc ^ 4 * σ ^ 4) := by ring
        _ ≤ (10 : ℝ) ^ 14 * (L ^ 8 * N ^ (-(14 : ℝ) / 11) * Qc ^ 4 * σ ^ 4) :=
            mul_le_mul_of_nonneg_right hc hnn
        _ = ((10 : ℝ) ^ 14 * L ^ 8 * N ^ (-(14 : ℝ) / 11) * Qc ^ 4) * σ ^ 4 := by ring
    have hinner_nn :
        0 ≤ Rc ^ 2 *
          (U ^ 2 + U * Sc ^ 2 + Rc ^ (4 / 3 : ℝ) * Sc ^ (8 / 3 : ℝ) + Rc ^ 2 * Sc ^ 2) := by
      positivity
    calc EmQ * σ ^ 4 = σ ^ 4 * EmQ := mul_comm _ _
      _ ≤ 65796 * natLogS * Rc ^ 2 *
            (U ^ 2 + U * Sc ^ 2 + Rc ^ (4 / 3 : ℝ) * Sc ^ (8 / 3 : ℝ) + Rc ^ 2 * Sc ^ 2) :=
          hEm_raw
      _ = 65796 * natLogS *
            (Rc ^ 2 * (U ^ 2 + U * Sc ^ 2 + Rc ^ (4 / 3 : ℝ) * Sc ^ (8 / 3 : ℝ) +
              Rc ^ 2 * Sc ^ 2)) := by ring
      _ ≤ 65796 * (3 * L) * (310625280 * L ^ 7 * N ^ (-(14 : ℝ) / 11) * U ^ 4) := by
          refine mul_le_mul ?_ hinner4 hinner_nn (by positivity)
          exact mul_le_mul_of_nonneg_left hnatLogS_le (by norm_num)
      _ ≤ ((10 : ℝ) ^ 14 * L ^ 8 * N ^ (-(14 : ℝ) / 11) * Qc ^ 4) * σ ^ 4 := hcoeff
  exact le_of_mul_le_mul_right hσ4_EmQ (by positivity : 0 < σ ^ 4)

/-- **Single-step low-multiplicative-energy extraction**: if `A₀ ⊆ ℝ \ {0}` and `R ⊆ A₀` satisfies
`(#A₀ : ℝ) ^ (30 / 11) < (E[R] : ℝ)`, then `R` contains a nonempty subset `Q ⊆ R` satisfying
`(Eₘ[Q] : ℝ) ≤ 10 ^ 14 * (Real.log (2 * (#A₀ : ℝ))) ^ 8 * (#A₀ : ℝ) ^ (-14 / 11) * (#Q : ℝ) ^ 4`.
-/
theorem exists_subset_mulEnergy_le_of_addEnergy_gt {A₀ R : Finset ℝ}
    (hA₀ : (0 : ℝ) ∉ A₀) (hRA₀ : R ⊆ A₀)
    (hER : (#A₀ : ℝ) ^ ((30 : ℝ) / 11) < (E[R] : ℝ)) :
    ∃ Q ⊆ R, Q.Nonempty ∧
      (Eₘ[Q] : ℝ) ≤
        (10 : ℝ) ^ 14 * (Real.log (2 * (#A₀ : ℝ))) ^ 8 *
          (#A₀ : ℝ) ^ (-(14 : ℝ) / 11) * (#Q : ℝ) ^ 4 := by
  classical
  set N : ℝ := (#A₀ : ℝ)
  have hR_le_A₀ : #R ≤ #A₀ := card_le_card hRA₀
  have hR_ge2 : 2 ≤ #R := by
    by_contra hlt
    have hR_le1 : #R ≤ 1 := by omega
    have hcube : E[R] ≤ 1 := (addEnergy_le_card_cube_real R).trans (by
      calc #R ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left hR_le1 3
        _ = 1 := by norm_num)
    rcases Nat.eq_zero_or_pos #R with h0 | hpos
    · have hemp : R = ∅ := card_eq_zero.mp h0
      rw [hemp, addEnergy_empty_left, Nat.cast_zero] at hER
      have hnn : 0 ≤ N ^ ((30 : ℝ) / 11) := by positivity
      linarith
    · have hA₀_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (hpos.trans_le hR_le_A₀)
      have hN_ge1 : (1 : ℝ) ≤ N ^ ((30 : ℝ) / 11) := by
        calc (1 : ℝ) = (1 : ℝ) ^ ((30 : ℝ) / 11) := (Real.one_rpow _).symm
          _ ≤ N ^ ((30 : ℝ) / 11) := Real.rpow_le_rpow zero_le_one hA₀_ge1 (by norm_num)
      have hER_le1 : (E[R] : ℝ) ≤ 1 := by exact_mod_cast hcube
      linarith
  have hN_ge2 : 2 ≤ N := Nat.ofNat_le_cast.mpr (hR_ge2.trans hR_le_A₀)
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  let rNat : ℝ → ℕ := fun a ↦ #((R ×ˢ R).filter fun p ↦ p.1 + p.2 = a)
  let r : ℝ → ℝ := fun a ↦ (rNat a : ℝ)
  have hr_nonneg : ∀ a ∈ R + R, 0 ≤ r a := fun _ _ ↦ Nat.cast_nonneg _
  have hr_le_N : ∀ a ∈ R + R, r a ≤ N := fun a _ ↦
    Nat.cast_le.mpr ((card_filter_add_eq_le_card_left R a).trans hR_le_A₀)
  have hr_one : ∀ a ∈ R + R, 0 < r a * r a → 1 ≤ r a := fun a _ hpos ↦ by
    have hne : rNat a ≠ 0 := fun h0 ↦ by
      dsimp only [r] at hpos
      rw [h0, Nat.cast_zero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hne)
  have hsum_r_sq : ∑ a ∈ R + R, r a * r a = (E[R] : ℝ) := by
    have hnat : ∑ a ∈ R + R, rNat a ^ 2 = E[R] := (addEnergy_eq_sum_sq' R R).symm
    have hcast : ∑ a ∈ R + R, (rNat a : ℝ) ^ 2 = (E[R] : ℝ) := by exact_mod_cast hnat
    simpa only [r, sq] using hcast
  have hsum_r_total : ∑ a ∈ R + R, r a = (#R : ℝ) ^ 2 := by
    have hnat : ∑ a ∈ R + R, rNat a = #R ^ 2 := by
      dsimp only [rNat]
      rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr, card_product, sq]
      intro p hp
      exact add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2
    dsimp only [r]
    exact_mod_cast hnat
  obtain ⟨τ, hS_ne, hτ_max, hτ_le_N, hS_reg, _, hS_mass, hS_mid, hS_W⟩ :=
    exists_dyadicShell_sum_mul_ge_log_of_one_le hN_ge2 hr_nonneg hr_le_N hr_one
      (by positivity : 0 < N ^ ((30 : ℝ) / 11)) (hsum_r_sq ▸ hER.le)
  let S := dyadicShell (R + R) r τ
  have hτ_ge1 : 1 ≤ τ := (le_max_left _ _).trans hτ_max
  have hτ_pos : 0 < τ := by linarith
  let W₁ : ℝ := ∑ a ∈ S, r a
  have hW₁_le_R2 : W₁ ≤ (#R : ℝ) ^ 2 := by
    rw [hsum_r_total] at hS_W
    exact le_of_mul_le_mul_left hS_W (by positivity : 0 < 2 * τ)
  have hR_real_le_N : (#R : ℝ) ≤ N := Nat.cast_le.mpr hR_le_A₀
  have hW₁_le_N2 : W₁ ≤ N ^ 2 :=
    hW₁_le_R2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_real_le_N 2)
  have hτS_le_W₁ : τ * (#S : ℝ) ≤ W₁ := by
    calc τ * (#S : ℝ) = ∑ _a ∈ S, τ := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ S, r a := sum_le_sum fun a ha ↦ (hS_reg a ha).1
  have hS_ge1 : 1 ≤ #S := hS_ne.card_pos
  have hS_le_N2 : (#S : ℝ) ≤ N ^ 2 := by
    have h1 : (#S : ℝ) ≤ τ * (#S : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hτ_ge1
    exact (h1.trans hτS_le_W₁).trans hW₁_le_N2
  let L : ℝ := Real.log (2 * N)
  obtain ⟨hL_ge1, hlogN_le_L, hnatLogS_le⟩ := log_two_mul_bounds hS_ge1 hN_ge2 hS_le_N2
  have h2τW₁_le_4 : 2 * τ * W₁ ≤ 4 * τ ^ 2 * (#S : ℝ) :=
    two_mul_tau_sum_le_four_mul_sq_card_dyadicShell_of_le fun _ _ _ ↦ le_rfl
  have hA1 : N ^ ((30 : ℝ) / 11) ≤ 24 * L * (τ ^ 2 * (#S : ℝ)) := by
    have hdiv : N ^ ((30 : ℝ) / 11) / (6 * Real.log N) ≤ 4 * τ ^ 2 * (#S : ℝ) :=
      (hS_mass.trans hS_mid).trans h2τW₁_le_4
    have hmul := (div_le_iff₀ (by positivity : 0 < 6 * Real.log N)).mp hdiv
    calc N ^ ((30 : ℝ) / 11) ≤ 4 * τ ^ 2 * (#S : ℝ) * (6 * Real.log N) := hmul
      _ ≤ 4 * τ ^ 2 * (#S : ℝ) * (6 * L) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) (Nat.cast_nonneg _))
      _ = 24 * L * (τ ^ 2 * (#S : ℝ)) := by ring
  let deg : ℝ → ℕ := fun q ↦ #(R.filter fun y ↦ q + y ∈ S)
  have hdeg_le_N : ∀ q ∈ R, (deg q : ℝ) ≤ N := fun q _ ↦
    Nat.cast_le.mpr ((card_filter_le _ _).trans hR_le_A₀)
  have hW₁_pos : 0 < W₁ := by
    have hS_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hS_ge1
    exact lt_of_lt_of_le (mul_pos hτ_pos hS_pos) hτS_le_W₁
  have hW₁_eq_deg : W₁ = ∑ q ∈ R, (deg q : ℝ) := by
    dsimp only [W₁, r, rNat, deg]
    exact_mod_cast sum_card_filter_add_eq_on_subset R S
  obtain ⟨σ, hQ_ne, hσ_ge1, hσ_le_N, hQ_reg, _, hQ_mass⟩ :=
    exists_dyadicShell_natCast_sum_ge hN_ge2 hdeg_le_N hW₁_pos hW₁_eq_deg.le
  let Q := dyadicShell R (fun q ↦ (deg q : ℝ)) σ
  have hQR : Q ⊆ R := dyadicShell_subset
  have hQ0 : (0 : ℝ) ∉ Q := fun h0 ↦ hA₀ (hRA₀ (hQR h0))
  have hσ_pos : 0 < σ := by linarith
  have hQ_le_N : (#Q : ℝ) ≤ N := (Nat.cast_le.mpr (card_le_card hQR)).trans hR_real_le_N
  have hW₁_le_U : W₁ ≤ 12 * L * (σ * (#Q : ℝ)) := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 12 * Real.log N)).mp hQ_mass
    calc W₁ ≤ (σ * (#Q : ℝ)) * (12 * Real.log N) := hmul
      _ ≤ (σ * (#Q : ℝ)) * (12 * L) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hσ_pos.le (Nat.cast_nonneg _))
      _ = 12 * L * (σ * (#Q : ℝ)) := by ring
  have hEm_raw := pow_four_mul_mulEnergy_le_of_degree_bounds hQ0 hσ_pos.le
    (fun q hq ↦ (hQ_reg q hq).1) (fun q hq ↦ (hQ_reg q hq).2.le)
  have hRc_ge2 : (2 : ℝ) ≤ (#R : ℝ) := by exact_mod_cast hR_ge2
  refine ⟨Q, hQR, hQ_ne, ?_⟩
  exact monomial_collapse_real hN_ge2 hRc_ge2 hR_real_le_N (Nat.cast_nonneg #S)
    (Nat.cast_nonneg #Q) hQ_le_N hL_ge1 hnatLogS_le hτ_pos hτ_le_N hσ_pos hσ_le_N
    hW₁_le_N2 hτS_le_W₁ hW₁_le_U hA1 hEm_raw

end SingleStep

/-! ### 3. Greedy Partition and Logarithm Absorption to Exponent $71 / 26$ -/

section GreedyPartition

private theorem mulEnergy_image_units_val_real (U : Finset ℝˣ) :
    Eₘ[U.image (Units.val : ℝˣ → ℝ)] = Eₘ[U] := by
  classical
  rw [mulEnergy, mulEnergy]
  symm
  refine card_bij
    (fun (x : (ℝˣ × ℝˣ) × ℝˣ × ℝˣ) _ ↦
      ((Units.val x.1.1, Units.val x.1.2), (Units.val x.2.1, Units.val x.2.2)))
    ?_ ?_ ?_
  · rintro ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩ hx
    simp only [mem_filter, mem_product, mem_image] at hx ⊢
    refine ⟨⟨⟨⟨u₁, hx.1.1.1, rfl⟩, ⟨u₂, hx.1.1.2, rfl⟩⟩,
      ⟨v₁, hx.1.2.1, rfl⟩, ⟨v₂, hx.1.2.2, rfl⟩⟩, ?_⟩
    exact_mod_cast congrArg (Units.val : ℝˣ → ℝ) hx.2
  · rintro ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩ _ ⟨⟨u₁', u₂'⟩, ⟨v₁', v₂'⟩⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (Units.ext h.1.1) (Units.ext h.1.2))
      (Prod.ext (Units.ext h.2.1) (Units.ext h.2.2))
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hx
    simp only [mem_filter, mem_product, mem_image] at hx
    obtain ⟨⟨⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, rfl⟩⟩, ⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩, heq⟩ := hx
    refine ⟨((u₁, u₂), (v₁, v₂)), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    refine ⟨⟨⟨hu₁, hu₂⟩, hv₁, hv₂⟩, Units.ext ?_⟩
    simpa [Units.val_mul] using heq

private theorem greedy_zero_free_pieces {A₀ : Finset ℝ} (hA₀ : (0 : ℝ) ∉ A₀) :
    ∀ n : ℕ, ∀ R : Finset ℝ, #R ≤ n → R ⊆ A₀ →
      ∃ (B : Finset ℝ) (m : ℕ) (P : Fin m → Finset ℝ),
        (E[B] : ℝ) ≤ (#A₀ : ℝ) ^ ((30 : ℝ) / 11) ∧
        ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint P ∧
        Disjoint B (univ.biUnion P) ∧
        B ∪ univ.biUnion P = R ∧
        ∀ i : Fin m,
          (Eₘ[P i] : ℝ) ≤
            (10 : ℝ) ^ 14 * (Real.log (2 * (#A₀ : ℝ))) ^ 8 *
              (#A₀ : ℝ) ^ (-(14 : ℝ) / 11) * (#(P i) : ℝ) ^ 4 := by
  classical
  intro n
  induction n with
  | zero =>
    intro R hR_card _
    have hR0 : R = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hR_card)
    subst hR0
    refine ⟨∅, 0, Fin.elim0, ?_, fun i _ ↦ i.elim0, by simp, by simp, fun i ↦ i.elim0⟩
    simp only [addEnergy_empty_left, Nat.cast_zero]
    positivity
  | succ n ih =>
    intro R hR_card hRA₀
    by_cases hlow : (E[R] : ℝ) ≤ (#A₀ : ℝ) ^ ((30 : ℝ) / 11)
    · exact ⟨R, 0, Fin.elim0, hlow, fun i _ ↦ i.elim0, by simp, by simp, fun i ↦ i.elim0⟩
    · push Not at hlow
      obtain ⟨Q, hQR, hQ_ne, hQ_mulE⟩ :=
        exists_subset_mulEnergy_le_of_addEnergy_gt hA₀ hRA₀ hlow
      have hsdiff_card : #(R \ Q) ≤ n := by
        have hposQ : 0 < #Q := hQ_ne.card_pos
        have heq := card_sdiff_add_card_eq_card hQR
        omega
      obtain ⟨B, m, P, hEB, hP_disj, hBP_disj, hBP_union, hP_mulE⟩ :=
        ih (R \ Q) hsdiff_card (sdiff_subset.trans hRA₀)
      let P' : Fin (m + 1) → Finset ℝ := Fin.cons Q P
      have hB_sub : B ⊆ R \ Q := hBP_union ▸ subset_union_left
      have hP_sub : univ.biUnion P ⊆ R \ Q := hBP_union ▸ subset_union_right
      have hQ_disj_sdiff : Disjoint Q (R \ Q) := disjoint_sdiff_self_right
      have hB_disj_Q : Disjoint B Q := Disjoint.mono hB_sub Subset.rfl hQ_disj_sdiff.symm
      have hP_disj_Q : ∀ i : Fin m, Disjoint (P i) Q := fun i ↦
        Disjoint.mono ((subset_biUnion_of_mem P (mem_univ i)).trans hP_sub)
          Subset.rfl hQ_disj_sdiff.symm
      have hP'_disj : ((univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint P' := by
        intro i _ j _
        refine Fin.cases (motive := fun i ↦ ∀ j : Fin (m + 1), i ≠ j → Disjoint (P' i) (P' j))
          ?_ ?_ i j
        · intro j
          refine Fin.cases (motive := fun j ↦ (0 : Fin (m + 1)) ≠ j → Disjoint (P' 0) (P' j))
            (fun hij ↦ (hij rfl).elim)
            (fun j' _ ↦ by simpa only [P', Fin.cons_zero, Fin.cons_succ] using (hP_disj_Q j').symm)
            j
        · intro i' j
          refine Fin.cases (motive := fun j ↦ i'.succ ≠ j → Disjoint (P' i'.succ) (P' j))
            (fun _ ↦ by simpa only [P', Fin.cons_zero, Fin.cons_succ] using hP_disj_Q i')
            (fun j' hij ↦ by
              have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
              simpa only [P', Fin.cons_succ] using
                hP_disj (mem_coe.mpr (mem_univ i')) (mem_coe.mpr (mem_univ j')) hij')
            j
      have hbiUnion_P' : univ.biUnion P' = Q ∪ univ.biUnion P := by
        ext x
        simp only [mem_biUnion, mem_univ, true_and, mem_union, Fin.exists_fin_succ, P',
          Fin.cons_zero, Fin.cons_succ]
      refine ⟨B, m + 1, P', hEB, hP'_disj, ?_, ?_, ?_⟩
      · rw [hbiUnion_P', disjoint_union_right]
        exact ⟨hB_disj_Q, hBP_disj⟩
      · rw [hbiUnion_P', ← union_assoc, union_comm B Q, union_assoc, hBP_union,
          union_sdiff_of_subset hQR]
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa only [P', Fin.cons_zero] using hQ_mulE
        · intro i'
          simpa only [P', Fin.cons_succ] using hP_mulE i'

/-- **Zero-free low-energy partition at exponent `30 / 11`**: every finite subset
`A₀ ⊆ ℝ \ {0}` partitions into disjoint subsets `B` and `C'` satisfying `B ∪ C' = A₀`,
`(E[B] : ℝ) ≤ (#A₀ : ℝ) ^ (30 / 11)`, and
`(Eₘ[C'] : ℝ) ≤ 10 ^ 14 * (Real.log (2 * (#A₀ : ℝ))) ^ 8 * (#A₀ : ℝ) ^ (30 / 11)`. -/
theorem exists_partition_energy_thirty_elevenths_of_notMem_zero {A₀ : Finset ℝ}
    (hA₀ : (0 : ℝ) ∉ A₀) :
    ∃ B C' : Finset ℝ,
      Disjoint B C' ∧ B ∪ C' = A₀ ∧
        (E[B] : ℝ) ≤ (#A₀ : ℝ) ^ ((30 : ℝ) / 11) ∧
        (Eₘ[C'] : ℝ) ≤
          (10 : ℝ) ^ 14 * (Real.log (2 * (#A₀ : ℝ))) ^ 8 * (#A₀ : ℝ) ^ ((30 : ℝ) / 11) := by
  classical
  obtain ⟨B, m, P, hEB, hP_disj, hBP_disj, hBP_union, hP_mulE⟩ :=
    greedy_zero_free_pieces hA₀ #A₀ A₀ le_rfl Subset.rfl
  set C' := univ.biUnion P
  refine ⟨B, C', hBP_disj, hBP_union, hEB, ?_⟩
  have hlog8_nonneg : 0 ≤ (Real.log (2 * (#A₀ : ℝ))) ^ 8 := by
    have hsq : (Real.log (2 * (#A₀ : ℝ))) ^ 8 = ((Real.log (2 * (#A₀ : ℝ))) ^ 4) ^ 2 := by ring
    rw [hsq]
    exact sq_nonneg _
  by_cases hC'_ne : C'.Nonempty
  · have hC'_sub : C' ⊆ A₀ := hBP_union ▸ subset_union_right
    have hA₀_ne : A₀.Nonempty := hC'_ne.mono hC'_sub
    have hA₀_pos : (0 : ℝ) < (#A₀ : ℝ) := Nat.cast_pos.mpr hA₀_ne.card_pos
    have hPi_sub : ∀ i : Fin m, P i ⊆ A₀ := fun i ↦
      (subset_biUnion_of_mem P (mem_univ i)).trans hC'_sub
    have hPi_0 : ∀ i : Fin m, (0 : ℝ) ∉ P i := fun i h0 ↦ hA₀ (hPi_sub i h0)
    let U : Fin m → Finset ℝˣ := fun i ↦
      (P i).attach.image fun x ↦ Units.mk0 x.val (fun h ↦ hPi_0 i (h ▸ x.property))
    have hU_val : ∀ i : Fin m, (U i).image (Units.val : ℝˣ → ℝ) = P i := fun i ↦ by
      ext x
      simp only [U, mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ha
      · intro hx
        exact ⟨Units.mk0 x (fun h ↦ hPi_0 i (h ▸ hx)), ⟨x, hx, rfl⟩, rfl⟩
    have hbiUnion_val : (univ.biUnion U).image (Units.val : ℝˣ → ℝ) = C' := by
      rw [biUnion_image]
      dsimp only [C']
      congr 1
      funext i
      exact hU_val i
    have hsubadd : (Eₘ[C'] : ℝ) ≤ (∑ i : Fin m, (Eₘ[P i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      have hEC' : Eₘ[C'] = Eₘ[univ.biUnion U] := by
        rw [← hbiUnion_val, mulEnergy_image_units_val_real]
      have hEU : ∀ i : Fin m, Eₘ[U i] = Eₘ[P i] := fun i ↦ by
        rw [← hU_val i, mulEnergy_image_units_val_real]
      rw [hEC']
      simpa only [hEU] using mulEnergy_biUnion_le_sum_rpow_pow_four univ U
    set M : ℝ := (10 : ℝ) ^ 14 * (Real.log (2 * (#A₀ : ℝ))) ^ 8 *
      (#A₀ : ℝ) ^ (-(14 : ℝ) / 11)
    have hM_nonneg : 0 ≤ M := by positivity
    have hpiece_rpow : ∀ i : Fin m,
        (Eₘ[P i] : ℝ) ^ (1 / 4 : ℝ) ≤ M ^ (1 / 4 : ℝ) * (#(P i) : ℝ) := fun i ↦ by
      have hPi_4 : (((#(P i) : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ)) = (#(P i) : ℝ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      calc (Eₘ[P i] : ℝ) ^ (1 / 4 : ℝ)
          ≤ (M * (#(P i) : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (hP_mulE i) (by norm_num)
        _ = M ^ (1 / 4 : ℝ) * (#(P i) : ℝ) := by
            rw [Real.mul_rpow hM_nonneg (by positivity), hPi_4]
    have hcard_C' : (#C' : ℝ) = ∑ i : Fin m, (#(P i) : ℝ) := by
      have hnat : #C' = ∑ i : Fin m, #(P i) := card_biUnion hP_disj
      exact_mod_cast hnat
    have hC'_le_A₀ : (#C' : ℝ) ≤ (#A₀ : ℝ) := by exact_mod_cast card_le_card hC'_sub
    have hsum_rpow : ∑ i : Fin m, (Eₘ[P i] : ℝ) ^ (1 / 4 : ℝ) ≤
        M ^ (1 / 4 : ℝ) * (#A₀ : ℝ) := by
      calc ∑ i : Fin m, (Eₘ[P i] : ℝ) ^ (1 / 4 : ℝ)
          ≤ ∑ i : Fin m, M ^ (1 / 4 : ℝ) * (#(P i) : ℝ) := sum_le_sum fun i _ ↦ hpiece_rpow i
        _ = M ^ (1 / 4 : ℝ) * (#C' : ℝ) := by rw [← mul_sum, ← hcard_C']
        _ ≤ M ^ (1 / 4 : ℝ) * (#A₀ : ℝ) := mul_le_mul_of_nonneg_left hC'_le_A₀ (by positivity)
    have hM_four : (M ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = M := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hM_nonneg]
      norm_num
    have hA₀_exp : (#A₀ : ℝ) ^ (-(14 : ℝ) / 11) * (#A₀ : ℝ) ^ (4 : ℕ) =
        (#A₀ : ℝ) ^ ((30 : ℝ) / 11) := by
      rw [← Real.rpow_natCast (#A₀ : ℝ) 4, ← Real.rpow_add hA₀_pos]
      norm_num
    calc (Eₘ[C'] : ℝ)
        ≤ (∑ i : Fin m, (Eₘ[P i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := hsubadd
      _ ≤ (M ^ (1 / 4 : ℝ) * (#A₀ : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hsum_rpow 4
      _ = M * (#A₀ : ℝ) ^ 4 := by rw [mul_pow, hM_four]
      _ = (10 : ℝ) ^ 14 * (Real.log (2 * (#A₀ : ℝ))) ^ 8 *
            ((#A₀ : ℝ) ^ (-(14 : ℝ) / 11) * (#A₀ : ℝ) ^ (4 : ℕ)) := by
          dsimp only [M]
          ring
      _ = (10 : ℝ) ^ 14 * (Real.log (2 * (#A₀ : ℝ))) ^ 8 * (#A₀ : ℝ) ^ ((30 : ℝ) / 11) := by
          rw [hA₀_exp]
  · rw [not_nonempty_iff_eq_empty.mp hC'_ne, mulEnergy_empty_left, Nat.cast_zero]
    positivity

/-- **Unconditional `71 / 26` low-energy partition over `ℝ`**: there exists an explicit constant
`C > 0` such that every finite subset `A ⊆ ℝ` partitions into disjoint subsets `B` and `C'` with
`B ∪ C' = A`, `(E[B] : ℝ) ≤ C * (#A : ℝ) ^ (71 / 26)`, and
`(Eₘ[C'] : ℝ) ≤ C * (#A : ℝ) ^ (71 / 26)`. -/
theorem exists_partition_addEnergy_and_mulEnergy_le_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, ∃ B C' : Finset ℝ,
      Disjoint B C' ∧ B ∪ C' = A ∧
        (E[B] : ℝ) ≤ C * (#A : ℝ) ^ ((71 : ℝ) / 26) ∧
        (Eₘ[C'] : ℝ) ≤ C * (#A : ℝ) ^ ((71 : ℝ) / 26) := by
  classical
  set C : ℝ := (10 : ℝ) ^ 14 * (4576 : ℝ) ^ 8 + 16
  refine ⟨C, by positivity, fun A ↦ ?_⟩
  by_cases hA_ne : A.Nonempty
  · have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
    have hA_ge1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA_ne.card_pos
    set A₀ := A.erase 0
    have h0_A₀ : (0 : ℝ) ∉ A₀ := notMem_erase 0 A
    have hA₀_sub : A₀ ⊆ A := erase_subset 0 A
    have hA₀_le_A : (#A₀ : ℝ) ≤ (#A : ℝ) := by exact_mod_cast card_le_card hA₀_sub
    obtain ⟨B₀, C', hdisj₀, hunion₀, hEB₀, hEC'⟩ :=
      exists_partition_energy_thirty_elevenths_of_notMem_zero h0_A₀
    have hEB₀_A : (E[B₀] : ℝ) ≤ (#A : ℝ) ^ ((71 : ℝ) / 26) := by
      calc (E[B₀] : ℝ) ≤ (#A₀ : ℝ) ^ ((30 : ℝ) / 11) := hEB₀
        _ ≤ (#A : ℝ) ^ ((30 : ℝ) / 11) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hA₀_le_A (by norm_num)
        _ ≤ (#A : ℝ) ^ ((71 : ℝ) / 26) :=
            Real.rpow_le_rpow_of_exponent_le hA_ge1 (by norm_num)
    have hEC'_A : (Eₘ[C'] : ℝ) ≤ C * (#A : ℝ) ^ ((71 : ℝ) / 26) := by
      by_cases hA₀_ne : A₀.Nonempty
      · have hA₀_ge1 : (1 : ℝ) ≤ (#A₀ : ℝ) := by exact_mod_cast hA₀_ne.card_pos
        have hlog_nonneg : 0 ≤ Real.log (2 * (#A₀ : ℝ)) := Real.log_nonneg (by linarith)
        have hlog_mono : Real.log (2 * (#A₀ : ℝ)) ≤ Real.log (2 * (#A : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
        have hlog_rpow : Real.log (2 * (#A : ℝ)) ≤ 4576 * (#A : ℝ) ^ ((1 : ℝ) / 2288) := by
          have h1 := Real.log_le_rpow_div (by positivity : 0 ≤ 2 * (#A : ℝ))
            (by norm_num : (0 : ℝ) < 1 / 2288)
          have hmul : (2 * (#A : ℝ)) ^ ((1 : ℝ) / 2288) =
              (2 : ℝ) ^ ((1 : ℝ) / 2288) * (#A : ℝ) ^ ((1 : ℝ) / 2288) :=
            Real.mul_rpow (by norm_num) hA_pos.le
          have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 2288) ≤ 2 := by
            calc (2 : ℝ) ^ ((1 : ℝ) / 2288) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
              _ = 2 := Real.rpow_one 2
          rw [hmul] at h1
          have hA_rpow_nn : 0 ≤ (#A : ℝ) ^ ((1 : ℝ) / 2288) := by positivity
          nlinarith
        have hlog8 : (Real.log (2 * (#A₀ : ℝ))) ^ 8 ≤
            (4576 : ℝ) ^ 8 * (#A : ℝ) ^ ((1 : ℝ) / 286) := by
          have hexp : ((#A : ℝ) ^ ((1 : ℝ) / 2288)) ^ (8 : ℕ) =
              (#A : ℝ) ^ ((1 : ℝ) / 286) := by
            rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hA_pos.le]
            norm_num
          calc (Real.log (2 * (#A₀ : ℝ))) ^ 8
              ≤ (4576 * (#A : ℝ) ^ ((1 : ℝ) / 2288)) ^ 8 :=
                pow_le_pow_left₀ hlog_nonneg (hlog_mono.trans hlog_rpow) 8
            _ = (4576 : ℝ) ^ 8 * (#A : ℝ) ^ ((1 : ℝ) / 286) := by rw [mul_pow, hexp]
        have hA₀_30 : (#A₀ : ℝ) ^ ((30 : ℝ) / 11) ≤ (#A : ℝ) ^ ((30 : ℝ) / 11) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hA₀_le_A (by norm_num)
        have hcomb : (#A : ℝ) ^ ((1 : ℝ) / 286) * (#A : ℝ) ^ ((30 : ℝ) / 11) =
            (#A : ℝ) ^ ((71 : ℝ) / 26) := by
          rw [← Real.rpow_add hA_pos]
          norm_num
        calc (Eₘ[C'] : ℝ)
            ≤ (10 : ℝ) ^ 14 * (Real.log (2 * (#A₀ : ℝ))) ^ 8 * (#A₀ : ℝ) ^ ((30 : ℝ) / 11) :=
              hEC'
          _ ≤ (10 : ℝ) ^ 14 * ((4576 : ℝ) ^ 8 * (#A : ℝ) ^ ((1 : ℝ) / 286)) *
                (#A : ℝ) ^ ((30 : ℝ) / 11) := by
              refine mul_le_mul ?_ hA₀_30 (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left hlog8 (by positivity)
          _ = ((10 : ℝ) ^ 14 * (4576 : ℝ) ^ 8) * (#A : ℝ) ^ ((71 : ℝ) / 26) := by
              rw [← hcomb]
              ring
          _ ≤ C * (#A : ℝ) ^ ((71 : ℝ) / 26) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp only [C]
              linarith
      · have hA₀_emp : A₀ = ∅ := not_nonempty_iff_eq_empty.mp hA₀_ne
        have hC'_emp : C' = ∅ := subset_empty.mp ((hunion₀ ▸ subset_union_right).trans hA₀_emp.le)
        rw [hC'_emp, mulEnergy_empty_left, Nat.cast_zero]
        positivity
    by_cases h0A : (0 : ℝ) ∈ A
    · have h0C' : (0 : ℝ) ∉ C' := fun h0 ↦ h0_A₀ ((hunion₀ ▸ subset_union_right) h0)
      refine ⟨insert 0 B₀, C', disjoint_insert_left.mpr ⟨h0C', hdisj₀⟩, ?_, ?_, hEC'_A⟩
      · rw [insert_union, hunion₀]
        exact insert_erase h0A
      · have hins_eq : insert (0 : ℝ) B₀ = ({0} : Finset ℝ) ∪ B₀ := by
          ext x
          simp
        have hE0 : E[({0} : Finset ℝ)] ≤ 1 := by
          simpa using addEnergy_le_card_cube_real ({0} : Finset ℝ)
        have hEins_nat : E[insert (0 : ℝ) B₀] ≤ 8 * (1 + E[B₀]) := by
          rw [hins_eq]
          exact (addEnergy_union_le_eight_mul_add ({0} : Finset ℝ) B₀).trans
            (Nat.mul_le_mul_left 8 (Nat.add_le_add_right hE0 _))
        have hEins_real : (E[insert (0 : ℝ) B₀] : ℝ) ≤ 8 * (1 + (E[B₀] : ℝ)) := by
          exact_mod_cast hEins_nat
        have h1_le_rpow : (1 : ℝ) ≤ (#A : ℝ) ^ ((71 : ℝ) / 26) := by
          calc (1 : ℝ) = (1 : ℝ) ^ ((71 : ℝ) / 26) := (Real.one_rpow _).symm
            _ ≤ (#A : ℝ) ^ ((71 : ℝ) / 26) :=
                Real.rpow_le_rpow zero_le_one hA_ge1 (by norm_num)
        have h16_le_C : (16 : ℝ) ≤ C := by
          dsimp only [C]
          norm_num
        calc (E[insert (0 : ℝ) B₀] : ℝ)
            ≤ 8 * (1 + (E[B₀] : ℝ)) := hEins_real
          _ ≤ 16 * (#A : ℝ) ^ ((71 : ℝ) / 26) := by linarith
          _ ≤ C * (#A : ℝ) ^ ((71 : ℝ) / 26) :=
              mul_le_mul_of_nonneg_right h16_le_C (by positivity)
    · have hA₀_eq : A₀ = A := erase_eq_of_notMem h0A
      refine ⟨B₀, C', hdisj₀, hunion₀.trans hA₀_eq, ?_, hEC'_A⟩
      have h1_le_C : (1 : ℝ) ≤ C := by
        dsimp only [C]
        norm_num
      exact hEB₀_A.trans (le_mul_of_one_le_left (by positivity) h1_le_C)
  · rw [not_nonempty_iff_eq_empty.mp hA_ne]
    refine ⟨∅, ∅, disjoint_empty_left _, empty_union _, ?_, ?_⟩
    · simp only [addEnergy_empty_left, card_empty, Nat.cast_zero]
      rw [Real.zero_rpow (by norm_num), mul_zero]
    · simp only [mulEnergy_empty_left, card_empty, Nat.cast_zero]
      rw [Real.zero_rpow (by norm_num), mul_zero]

end GreedyPartition

end PaperLib.Finset
