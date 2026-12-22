/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Fourth-Moment Bounds and Discrete Fourier Selection on Cyclic Groups

This module provides reusable fourth-moment concentration lemmas for subsets, permutations, and
random sign assignments, together with the 1-dimensional discrete Fourier kernel `SimpleGraph.zExp`
on `ZMod R`, Plancherel's identity, and the deterministic fourth-moment selection theorem
`SimpleGraph.exists_perm_and_signs_fourier_bound` used to couple Gabber–Galil permutations over
odd cyclic groups `ZMod (2 * (k * s) + 1)`.

## Main declarations

* `SimpleGraph.zExp`, `SimpleGraph.zExp_zero`, `SimpleGraph.zExp_intCast`,
  `SimpleGraph.zExp_natCast`, `SimpleGraph.zExp_add`, `SimpleGraph.zExp_neg`,
  `SimpleGraph.zExp_sub`: complex exponential character on `ZMod R`.
* `SimpleGraph.sum_zExp_eq_zero`, `SimpleGraph.zExp_plancherel`: character orthogonality and
  Plancherel's identity on `ZMod R`.
* `SimpleGraph.exists_perm_and_signs_fourier_bound`: deterministic existence of a permutation `σ`
  and sign map `η` whose block exponential sums are bounded by `ε * s` at every nonzero frequency.
* `SimpleGraph.zExp_witness_mod_three`: concrete `[Nontrivial]` non-vacuity witness on `ZMod 3`.

## References

* Kunal Marwaha, Stuart Hadfield, *Bounds on approximating Max $k$XOR with quantum and classical
  local algorithms*, arXiv:2109.10833 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Hypergeometric Fourth-Moment Bounds for Subset Sums -/

section SubsetFourthMoment

private lemma card_powersetCard_filter_subset {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) {s : ℕ} (hs : #A ≤ s) :
    #((Finset.univ.powersetCard s).filter fun S : Finset α ↦ A ⊆ S) =
      (Fintype.card α - #A).choose (s - #A) := by
  have hbij : #((Finset.univ.powersetCard s).filter fun S : Finset α ↦ A ⊆ S) =
      #((Finset.univ \ A).powersetCard (s - #A)) := by
    refine Finset.card_bij (fun S _ ↦ S \ A) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      refine ⟨T ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.subset_union_right⟩, ?_⟩
      · have hdisj : Disjoint T A := Disjoint.mono_left hT.1 disjoint_sdiff_self_left
        rw [Finset.card_union_of_disjoint hdisj, hT.2]
        omega
      · have hdisj : Disjoint T A := Disjoint.mono_left hT.1 disjoint_sdiff_self_left
        exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ]

private lemma choose_sub_div_choose_le {M s m : ℕ} (hm : m ≤ s) (hsM : s ≤ M) :
    (((M - m).choose (s - m) : ℝ) / (M.choose s : ℝ)) ≤ ((s : ℝ) / (M : ℝ)) ^ m := by
  induction m with
  | zero =>
    rw [Nat.sub_zero, Nat.sub_zero, pow_zero]
    exact div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)
  | succ m ih =>
    have hms : m ≤ s := Nat.le_of_succ_le hm
    have hmM : m < M := lt_of_lt_of_le hm hsM
    have hs_pos : 0 < s := lt_of_lt_of_le (Nat.succ_pos m) hm
    have hM_pos : 0 < M := lt_of_lt_of_le hs_pos hsM
    have habs : (M - m) * (M - m - 1).choose (s - m - 1) =
        (M - m).choose (s - m) * (s - m) := by
      have h := Nat.add_one_mul_choose_eq (M - m - 1) (s - m - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ M - m),
        Nat.sub_add_cancel (by omega : 1 ≤ s - m)] at h
    have hsub1 : M - (m + 1) = M - m - 1 := by omega
    have hsub2 : s - (m + 1) = s - m - 1 := by omega
    have hstep_real : (((M - (m + 1)).choose (s - (m + 1)) : ℝ)) =
        (((s - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) * (((M - m).choose (s - m) : ℝ)) := by
      have hMm_pos : (0 : ℝ) < ((M - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmM)
      rw [hsub1, hsub2]
      field_simp [hMm_pos.ne']
      rw [mul_comm (M - m), mul_comm ((M - m).choose (s - m))] at habs
      exact_mod_cast habs
    have hratio : ((s - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ) ≤ (s : ℝ) / (M : ℝ) := by
      have hMm_pos : (0 : ℝ) < ((M - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmM)
      have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      rw [div_le_div_iff₀ hMm_pos hM_r]
      have hnat : (s - m) * M ≤ s * (M - m) := by
        nlinarith [Nat.sub_add_cancel hms, Nat.sub_add_cancel hmM.le]
      exact_mod_cast hnat
    have hih := ih hms
    have hnonneg : 0 ≤ (((M - m).choose (s - m) : ℝ) / (M.choose s : ℝ)) := by positivity
    calc (((M - (m + 1)).choose (s - (m + 1)) : ℝ) / (M.choose s : ℝ))
        = (((s - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) *
            (((M - m).choose (s - m) : ℝ) / (M.choose s : ℝ)) := by rw [hstep_real]; ring
      _ ≤ ((s : ℝ) / (M : ℝ)) * ((s : ℝ) / (M : ℝ)) ^ m :=
            mul_le_mul hratio hih hnonneg (by positivity)
      _ = ((s : ℝ) / (M : ℝ)) ^ (m + 1) := by ring

private lemma distinct_four_identities {α : Type*} [DecidableEq α]
    (f : α → ℝ) (S : Finset α) :
    let T₁ := ∑ x ∈ S, f x
    let T₂ := ∑ x ∈ S, f x ^ 2
    let T₃ := ∑ x ∈ S, f x ^ 3
    let T₄ := ∑ x ∈ S, f x ^ 4
    (∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 3 * f y = T₃ * T₁ - T₄) ∧
    (∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 2 * f y ^ 2 = T₂ ^ 2 - T₄) ∧
    (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x ^ 2 * f y * f z =
      T₁ ^ 2 * T₂ - 2 * T₁ * T₃ - T₂ ^ 2 + 2 * T₄) ∧
    (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
        ∑ w ∈ ((S.erase x).erase y).erase z, f x * f y * f z * f w =
      T₁ ^ 4 - 6 * T₁ ^ 2 * T₂ + 8 * T₁ * T₃ + 3 * T₂ ^ 2 - 6 * T₄) := by
  intro T₁ T₂ T₃ T₄
  have h1 : ∀ (x : α), x ∈ S → ∑ y ∈ S.erase x, f y = T₁ - f x := fun x hx ↦ by
    have hsum := Finset.sum_erase_add S f hx; linarith
  have h2 : ∀ (x : α), x ∈ S → ∑ y ∈ S.erase x, f y ^ 2 = T₂ - f x ^ 2 := fun x hx ↦ by
    have hsum := Finset.sum_erase_add S (fun y ↦ f y ^ 2) hx; linarith
  have h3 : ∀ (x : α), x ∈ S → ∑ y ∈ S.erase x, f y ^ 3 = T₃ - f x ^ 3 := fun x hx ↦ by
    have hsum := Finset.sum_erase_add S (fun y ↦ f y ^ 3) hx; linarith
  have h1_xy : ∀ (x : α), x ∈ S → ∀ y ∈ S.erase x,
      ∑ z ∈ (S.erase x).erase y, f z = T₁ - f x - f y := fun x hx y hy ↦ by
    have hsub := Finset.sum_erase_add (S.erase x) f hy
    rw [h1 x hx] at hsub; linarith
  have h2_xy : ∀ (x : α), x ∈ S → ∀ y ∈ S.erase x,
      ∑ z ∈ (S.erase x).erase y, f z ^ 2 = T₂ - f x ^ 2 - f y ^ 2 := fun x hx y hy ↦ by
    have hsub := Finset.sum_erase_add (S.erase x) (fun z ↦ f z ^ 2) hy
    rw [h2 x hx] at hsub; linarith
  have h1_xyz : ∀ (x : α), x ∈ S → ∀ y ∈ S.erase x, ∀ z ∈ (S.erase x).erase y,
      ∑ w ∈ ((S.erase x).erase y).erase z, f w = T₁ - f x - f y - f z :=
    fun x hx y hy z hz ↦ by
      have hsub := Finset.sum_erase_add ((S.erase x).erase y) f hz
      rw [h1_xy x hx y hy] at hsub; linarith
  have hP₂ : ∑ x ∈ S, ∑ y ∈ S.erase x, f x * f y = T₁ ^ 2 - T₂ := by
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, f x * f y
        = ∑ x ∈ S, f x * ∑ y ∈ S.erase x, f y :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ x ∈ S, f x * (T₁ - f x) :=
            Finset.sum_congr rfl fun x hx ↦ by rw [h1 x hx]
      _ = T₁ ^ 2 - T₂ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← sq]; ring
  have hQ₂₁ : ∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 3 * f y = T₃ * T₁ - T₄ := by
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 3 * f y
        = ∑ x ∈ S, f x ^ 3 * ∑ y ∈ S.erase x, f y :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ x ∈ S, f x ^ 3 * (T₁ - f x) :=
            Finset.sum_congr rfl fun x hx ↦ by rw [h1 x hx]
      _ = T₃ * T₁ - T₄ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            have hp : ∀ x : α, f x ^ 3 * f x = f x ^ 4 := fun x ↦ by ring
            simp_rw [hp]; rfl
  have hQ₂₂ : ∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 2 * f y ^ 2 = T₂ ^ 2 - T₄ := by
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 2 * f y ^ 2
        = ∑ x ∈ S, f x ^ 2 * ∑ y ∈ S.erase x, f y ^ 2 :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ x ∈ S, f x ^ 2 * (T₂ - f x ^ 2) :=
            Finset.sum_congr rfl fun x hx ↦ by rw [h2 x hx]
      _ = T₂ ^ 2 - T₄ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            have hp : ∀ x : α, f x ^ 2 * f x ^ 2 = f x ^ 4 := fun x ↦ by ring
            simp_rw [hp]; ring
  have hQ₂₁_swap : ∑ x ∈ S, ∑ y ∈ S.erase x, f x * f y ^ 3 = T₁ * T₃ - T₄ := by
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, f x * f y ^ 3
        = ∑ x ∈ S, f x * ∑ y ∈ S.erase x, f y ^ 3 :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ x ∈ S, f x * (T₃ - f x ^ 3) :=
            Finset.sum_congr rfl fun x hx ↦ by rw [h3 x hx]
      _ = T₁ * T₃ - T₄ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            have hp : ∀ x : α, f x * f x ^ 3 = f x ^ 4 := fun x ↦ by ring
            simp_rw [hp]; rfl
  have hQ₁₂ : ∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 2 * f y = T₂ * T₁ - T₃ := by
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 2 * f y
        = ∑ x ∈ S, f x ^ 2 * ∑ y ∈ S.erase x, f y :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ x ∈ S, f x ^ 2 * (T₁ - f x) :=
            Finset.sum_congr rfl fun x hx ↦ by rw [h1 x hx]
      _ = T₂ * T₁ - T₃ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            have hp : ∀ x : α, f x ^ 2 * f x = f x ^ 3 := fun x ↦ by ring
            simp_rw [hp]; rfl
  have hQ₂₀ : ∑ x ∈ S, ∑ y ∈ S.erase x, f x * f y ^ 2 = T₁ * T₂ - T₃ := by
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, f x * f y ^ 2
        = ∑ x ∈ S, f x * ∑ y ∈ S.erase x, f y ^ 2 :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ x ∈ S, f x * (T₂ - f x ^ 2) :=
            Finset.sum_congr rfl fun x hx ↦ by rw [h2 x hx]
      _ = T₁ * T₂ - T₃ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            have hp : ∀ x : α, f x * f x ^ 2 = f x ^ 3 := fun x ↦ by ring
            simp_rw [hp]; rfl
  have hP₃ : ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x * f y * f z =
      T₁ ^ 3 - 3 * T₁ * T₂ + 2 * T₃ := by
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x * f y * f z
        = ∑ x ∈ S, ∑ y ∈ S.erase x, (f x * f y) * ∑ z ∈ (S.erase x).erase y, f z :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
              (Finset.mul_sum _ _ _).symm
      _ = ∑ x ∈ S, ∑ y ∈ S.erase x, (f x * f y) * (T₁ - f x - f y) :=
            Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by rw [h1_xy x hx y hy]
      _ = T₁ * (∑ x ∈ S, ∑ y ∈ S.erase x, f x * f y) -
            (∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 2 * f y) -
            (∑ x ∈ S, ∑ y ∈ S.erase x, f x * f y ^ 2) := by
            have hd : ∀ x y : α, (f x * f y) * (T₁ - f x - f y) =
                T₁ * (f x * f y) - f x ^ 2 * f y - f x * f y ^ 2 := fun x y ↦ by ring
            simp_rw [hd, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = T₁ ^ 3 - 3 * T₁ * T₂ + 2 * T₃ := by rw [hP₂, hQ₁₂, hQ₂₀]; ring
  have hQ₃ : ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x ^ 2 * f y * f z =
      T₁ ^ 2 * T₂ - 2 * T₁ * T₃ - T₂ ^ 2 + 2 * T₄ := by
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x ^ 2 * f y * f z
        = ∑ x ∈ S, ∑ y ∈ S.erase x, (f x ^ 2 * f y) * ∑ z ∈ (S.erase x).erase y, f z :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
              (Finset.mul_sum _ _ _).symm
      _ = ∑ x ∈ S, ∑ y ∈ S.erase x, (f x ^ 2 * f y) * (T₁ - f x - f y) :=
            Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by rw [h1_xy x hx y hy]
      _ = T₁ * (∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 2 * f y) -
            (∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 3 * f y) -
            (∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 2 * f y ^ 2) := by
            have hd : ∀ x y : α, (f x ^ 2 * f y) * (T₁ - f x - f y) =
                T₁ * (f x ^ 2 * f y) - f x ^ 3 * f y - f x ^ 2 * f y ^ 2 := fun x y ↦ by ring
            simp_rw [hd, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = T₁ ^ 2 * T₂ - 2 * T₁ * T₃ - T₂ ^ 2 + 2 * T₄ := by rw [hQ₁₂, hQ₂₁, hQ₂₂]; ring
  have hQ₃_mid : ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x * f y ^ 2 * f z =
      T₁ ^ 2 * T₂ - 2 * T₁ * T₃ - T₂ ^ 2 + 2 * T₄ := by
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x * f y ^ 2 * f z
        = ∑ x ∈ S, ∑ y ∈ S.erase x, (f x * f y ^ 2) * ∑ z ∈ (S.erase x).erase y, f z :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
              (Finset.mul_sum _ _ _).symm
      _ = ∑ x ∈ S, ∑ y ∈ S.erase x, (f x * f y ^ 2) * (T₁ - f x - f y) :=
            Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by rw [h1_xy x hx y hy]
      _ = T₁ * (∑ x ∈ S, ∑ y ∈ S.erase x, f x * f y ^ 2) -
            (∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 2 * f y ^ 2) -
            (∑ x ∈ S, ∑ y ∈ S.erase x, f x * f y ^ 3) := by
            have hd : ∀ x y : α, (f x * f y ^ 2) * (T₁ - f x - f y) =
                T₁ * (f x * f y ^ 2) - f x ^ 2 * f y ^ 2 - f x * f y ^ 3 := fun x y ↦ by ring
            simp_rw [hd, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = T₁ ^ 2 * T₂ - 2 * T₁ * T₃ - T₂ ^ 2 + 2 * T₄ := by
            rw [hQ₂₀, hQ₂₂, hQ₂₁_swap]; ring
  have hQ₃_right : ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x * f y * f z ^ 2 =
      T₁ ^ 2 * T₂ - 2 * T₁ * T₃ - T₂ ^ 2 + 2 * T₄ := by
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x * f y * f z ^ 2
        = ∑ x ∈ S, ∑ y ∈ S.erase x, (f x * f y) * ∑ z ∈ (S.erase x).erase y, f z ^ 2 :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
              (Finset.mul_sum _ _ _).symm
      _ = ∑ x ∈ S, ∑ y ∈ S.erase x, (f x * f y) * (T₂ - f x ^ 2 - f y ^ 2) :=
            Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by rw [h2_xy x hx y hy]
      _ = T₂ * (∑ x ∈ S, ∑ y ∈ S.erase x, f x * f y) -
            (∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 3 * f y) -
            (∑ x ∈ S, ∑ y ∈ S.erase x, f x * f y ^ 3) := by
            have hd : ∀ x y : α, (f x * f y) * (T₂ - f x ^ 2 - f y ^ 2) =
                T₂ * (f x * f y) - f x ^ 3 * f y - f x * f y ^ 3 := fun x y ↦ by ring
            simp_rw [hd, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = T₁ ^ 2 * T₂ - 2 * T₁ * T₃ - T₂ ^ 2 + 2 * T₄ := by
            rw [hP₂, hQ₂₁, hQ₂₁_swap]; ring
  have hP₄ : ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
      ∑ w ∈ ((S.erase x).erase y).erase z, f x * f y * f z * f w =
      T₁ ^ 4 - 6 * T₁ ^ 2 * T₂ + 8 * T₁ * T₃ + 3 * T₂ ^ 2 - 6 * T₄ := by
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
          ∑ w ∈ ((S.erase x).erase y).erase z, f x * f y * f z * f w
        = ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
            (f x * f y * f z) * ∑ w ∈ ((S.erase x).erase y).erase z, f w :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
              Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
            (f x * f y * f z) * (T₁ - f x - f y - f z) :=
            Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
              Finset.sum_congr rfl fun z hz ↦ by rw [h1_xyz x hx y hy z hz]
      _ = T₁ * (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x * f y * f z) -
            (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x ^ 2 * f y * f z) -
            (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x * f y ^ 2 * f z) -
            (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x * f y * f z ^ 2) := by
            have hd : ∀ x y z : α, (f x * f y * f z) * (T₁ - f x - f y - f z) =
                T₁ * (f x * f y * f z) - f x ^ 2 * f y * f z -
                  f x * f y ^ 2 * f z - f x * f y * f z ^ 2 := fun x y z ↦ by ring
            simp_rw [hd, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = T₁ ^ 4 - 6 * T₁ ^ 2 * T₂ + 8 * T₁ * T₃ + 3 * T₂ ^ 2 - 6 * T₄ := by
            rw [hP₃, hQ₃, hQ₃_mid, hQ₃_right]; ring
  exact ⟨hQ₂₁, hQ₂₂, hQ₃, hP₄⟩

private lemma sum_powersetCard_filter_eq {α : Type*} [Fintype α] [DecidableEq α]
    {s k : ℕ} (hk : k ≤ s) (T : Finset α) (hT : #T = k) (v : ℝ) :
    (∑ S ∈ (Finset.univ : Finset α).powersetCard s, if T ⊆ S then v else 0) =
      ((Fintype.card α - k).choose (s - k) : ℝ) * v := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_powersetCard_filter_subset T (hT.symm ▸ hk), hT]

private lemma sum_powersetCard_one {α : Type*} [Fintype α]
    {s : ℕ} (hs : 1 ≤ s) (g : α → ℝ) :
    ∑ S ∈ (Finset.univ : Finset α).powersetCard s, ∑ x ∈ S, g x =
      ((Fintype.card α - 1).choose (s - 1) : ℝ) * ∑ x : α, g x := by
  classical
  have hrw : ∀ S ∈ (Finset.univ : Finset α).powersetCard s,
      ∑ x ∈ S, g x = ∑ x : α, if ({x} : Finset α) ⊆ S then g x else 0 := fun S _ ↦ by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp [Finset.singleton_subset_iff]
  rw [Finset.sum_congr rfl hrw, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦
    sum_powersetCard_filter_eq hs ({x} : Finset α) (Finset.card_singleton x) (g x)

private lemma sum_powersetCard_two {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} (hs : 2 ≤ s) (g : α → α → ℝ) :
    ∑ S ∈ (Finset.univ : Finset α).powersetCard s, ∑ x ∈ S, ∑ y ∈ S.erase x, g x y =
      ((Fintype.card α - 2).choose (s - 2) : ℝ) *
        ∑ x : α, ∑ y ∈ Finset.univ.erase x, g x y := by
  have hrw : ∀ S ∈ (Finset.univ : Finset α).powersetCard s,
      ∑ x ∈ S, ∑ y ∈ S.erase x, g x y =
        ∑ x : α, ∑ y ∈ Finset.univ.erase x, if ({x, y} : Finset α) ⊆ S then g x y else 0 := by
    intro S _
    have hx_sub : ∑ x ∈ S, ∑ y ∈ S.erase x, g x y =
        ∑ x : α, if x ∈ S then ∑ y ∈ S.erase x, g x y else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext x; simp
    rw [hx_sub]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxS : x ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxS h]
      have hy_sub : ∑ y ∈ S.erase x, g x y =
          ∑ y ∈ Finset.univ.erase x, if y ∈ S.erase x then g x y else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext y; simp [Finset.mem_erase]
      rw [hy_sub]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      simp [Finset.insert_subset_iff, hxS, Finset.mem_erase, hyx]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxS]
      symm
      exact Finset.sum_eq_zero fun y _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h (Finset.mem_insert_self x _)) hxS
  rw [Finset.sum_congr rfl hrw, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy ↦
    sum_powersetCard_filter_eq hs {x, y} (Finset.card_pair (Finset.mem_erase.mp hy).1.symm) _

private lemma sum_powersetCard_three {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} (hs : 3 ≤ s) (g : α → α → α → ℝ) :
    ∑ S ∈ (Finset.univ : Finset α).powersetCard s,
        ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g x y z =
      ((Fintype.card α - 3).choose (s - 3) : ℝ) *
        ∑ x : α, ∑ y ∈ Finset.univ.erase x, ∑ z ∈ (Finset.univ.erase x).erase y, g x y z := by
  have hrw : ∀ S ∈ (Finset.univ : Finset α).powersetCard s,
      ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g x y z =
        ∑ x : α, ∑ y ∈ Finset.univ.erase x, ∑ z ∈ (Finset.univ.erase x).erase y,
          if ({x, y, z} : Finset α) ⊆ S then g x y z else 0 := by
    intro S _
    have hx_sub : ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g x y z =
        ∑ x : α, if x ∈ S then ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g x y z else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext x; simp
    rw [hx_sub]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxS : x ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxS h]
      have hy_sub : ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g x y z =
          ∑ y ∈ Finset.univ.erase x,
            if y ∈ S.erase x then ∑ z ∈ (S.erase x).erase y, g x y z else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext y; simp [Finset.mem_erase]
      rw [hy_sub]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      by_cases hyS : y ∈ S
      · have hy_er : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hyx, hyS⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_er h]
        have hz_sub : ∑ z ∈ (S.erase x).erase y, g x y z =
            ∑ z ∈ (Finset.univ.erase x).erase y,
              if z ∈ (S.erase x).erase y then g x y z else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext z; simp [Finset.mem_erase]; tauto
        rw [hz_sub]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        simp [Finset.insert_subset_iff, hxS, hyS, Finset.mem_erase, hzy, hzx]
      · have hy_not : y ∉ S.erase x := fun h ↦ hyS (Finset.mem_erase.mp h).2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_not]
        symm
        exact Finset.sum_eq_zero fun z _ ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (h (Finset.mem_insert_of_mem (Finset.mem_insert_self y _))) hyS
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxS]
      symm
      refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h (Finset.mem_insert_self x _)) hxS
  rw [Finset.sum_congr rfl hrw, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have hcard : #({x, y, z} : Finset α) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]), Finset.card_pair hzy.symm]
  exact sum_powersetCard_filter_eq hs {x, y, z} hcard _

private lemma sum_powersetCard_four {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} (hs : 4 ≤ s) (g : α → α → α → α → ℝ) :
    ∑ S ∈ (Finset.univ : Finset α).powersetCard s,
        ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
          ∑ w ∈ ((S.erase x).erase y).erase z, g x y z w =
      ((Fintype.card α - 4).choose (s - 4) : ℝ) *
        ∑ x : α, ∑ y ∈ Finset.univ.erase x, ∑ z ∈ (Finset.univ.erase x).erase y,
          ∑ w ∈ ((Finset.univ.erase x).erase y).erase z, g x y z w := by
  have hrw : ∀ S ∈ (Finset.univ : Finset α).powersetCard s,
      ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
        ∑ w ∈ ((S.erase x).erase y).erase z, g x y z w =
      ∑ x : α, ∑ y ∈ Finset.univ.erase x, ∑ z ∈ (Finset.univ.erase x).erase y,
        ∑ w ∈ ((Finset.univ.erase x).erase y).erase z,
          if ({x, y, z, w} : Finset α) ⊆ S then g x y z w else 0 := by
    intro S _
    have hx_sub : ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
          ∑ w ∈ ((S.erase x).erase y).erase z, g x y z w =
        ∑ x : α, if x ∈ S then ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
          ∑ w ∈ ((S.erase x).erase y).erase z, g x y z w else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext x; simp
    rw [hx_sub]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxS : x ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxS h]
      have hy_sub : ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
            ∑ w ∈ ((S.erase x).erase y).erase z, g x y z w =
          ∑ y ∈ Finset.univ.erase x, if y ∈ S.erase x then ∑ z ∈ (S.erase x).erase y,
            ∑ w ∈ ((S.erase x).erase y).erase z, g x y z w else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext y; simp [Finset.mem_erase]
      rw [hy_sub]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      by_cases hyS : y ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_erase.mpr ⟨hyx, hyS⟩) h]
        have hz_sub : ∑ z ∈ (S.erase x).erase y,
              ∑ w ∈ ((S.erase x).erase y).erase z, g x y z w =
            ∑ z ∈ (Finset.univ.erase x).erase y, if z ∈ (S.erase x).erase y then
              ∑ w ∈ ((S.erase x).erase y).erase z, g x y z w else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext z; simp [Finset.mem_erase]; tauto
        rw [hz_sub]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        by_cases hzS : z ∈ S
        · rw [ite_eq_left_iff.mpr fun h ↦
            absurd (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzS⟩⟩) h]
          have hw_sub : ∑ w ∈ ((S.erase x).erase y).erase z, g x y z w =
              ∑ w ∈ ((Finset.univ.erase x).erase y).erase z,
                if w ∈ ((S.erase x).erase y).erase z then g x y z w else 0 := by
            rw [← Finset.sum_filter]; congr 1; ext w; simp [Finset.mem_erase]; tauto
          rw [hw_sub]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
          have hwy : w ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          have hwx : w ≠ x :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2).1
          simp [Finset.insert_subset_iff, hxS, hyS, hzS, Finset.mem_erase, hwz, hwy, hwx]
        · rw [ite_eq_right_iff.mpr fun h ↦
            absurd (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2 hzS]
          symm
          exact Finset.sum_eq_zero fun w _ ↦ ite_eq_right_iff.mpr fun h ↦
            absurd (h (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_self z _)))) hzS
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_erase.mp h).2 hyS]
        symm
        refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun w _ ↦
          ite_eq_right_iff.mpr fun h ↦ ?_
        exact absurd (h (Finset.mem_insert_of_mem (Finset.mem_insert_self y _))) hyS
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxS]
      symm
      refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦
        Finset.sum_eq_zero fun w _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (h (Finset.mem_insert_self x _)) hxS
  rw [Finset.sum_congr rfl hrw, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
  have hwy : w ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
  have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2).1
  have hcard : #({x, y, z, w} : Finset α) = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm, hwx.symm]),
      Finset.card_insert_of_notMem (by simp [hzy.symm, hwy.symm]),
      Finset.card_pair hwz.symm]
  exact sum_powersetCard_filter_eq hs {x, y, z, w} hcard _

private lemma four_moment_poly_bounds {M T₁ T₂ T₃ T₄ : ℝ} (hM1 : 1 ≤ M) (hT1 : |T₁| ≤ 1)
    (hT2_nn : 0 ≤ T₂) (hT2 : T₂ ≤ M) (hT3 : |T₃| ≤ M) (hT4_nn : 0 ≤ T₄) (hT4 : T₄ ≤ M) :
    |T₁ ^ 4 - 6 * T₁ ^ 2 * T₂ + 8 * T₁ * T₃ + 3 * T₂ ^ 2 - 6 * T₄| ≤ 24 * M ^ 2 ∧
    |T₁ ^ 2 * T₂ - 2 * T₁ * T₃ - T₂ ^ 2 + 2 * T₄| ≤ 6 * M ^ 2 ∧
    |T₂ ^ 2 - T₄| ≤ M ^ 2 ∧
    |T₃ * T₁ - T₄| ≤ 2 * M ^ 2 := by
  have h1 : T₁ ^ 4 ≤ 1 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ T₁ ^ 4), abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hT1
  have h2 : T₁ ^ 2 ≤ 1 := by
    rw [← sq_abs T₁]; exact pow_le_one₀ (abs_nonneg _) hT1
  have h3 : |T₁ * T₃| ≤ M := by
    rw [abs_mul]; exact (mul_le_mul hT1 hT3 (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
  have h3' : -M ≤ T₁ * T₃ ∧ T₁ * T₃ ≤ M := abs_le.mp h3
  have hT31 : -M ≤ T₃ * T₁ ∧ T₃ * T₁ ≤ M := by simpa [mul_comm] using h3'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (M - 1), sq_nonneg T₁, sq_nonneg T₂]

private lemma sum_powersetCard_pow_four_le {M s : ℕ} (hs4 : 4 ≤ s) (hsM : s ≤ M)
    (f : Fin M → ℝ) (hf_abs : ∀ x, |f x| ≤ 1) (hf_sum : |∑ x : Fin M, f x| ≤ 1) :
    ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard s, (∑ x ∈ S, f x) ^ 4 ≤
      ((M.choose s : ℝ)) * (72 * (s : ℝ) ^ 2) := by
  have hS_eq : ∀ S : Finset (Fin M), (∑ x ∈ S, f x) ^ 4 =
      (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
        ∑ w ∈ ((S.erase x).erase y).erase z, f x * f y * f z * f w) +
      6 * (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, f x ^ 2 * f y * f z) +
      3 * (∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 2 * f y ^ 2) +
      4 * (∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 3 * f y) +
      ∑ x ∈ S, f x ^ 4 := fun S ↦ by
    obtain ⟨hQ₂₁, hQ₂₂, hQ₃, hP₄⟩ := distinct_four_identities f S
    rw [hQ₂₁, hQ₂₂, hQ₃, hP₄]
    ring
  have hsplit : ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard s, (∑ x ∈ S, f x) ^ 4 =
      (∑ S ∈ Finset.univ.powersetCard s, ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
        ∑ w ∈ ((S.erase x).erase y).erase z, f x * f y * f z * f w) +
      6 * (∑ S ∈ Finset.univ.powersetCard s, ∑ x ∈ S, ∑ y ∈ S.erase x,
        ∑ z ∈ (S.erase x).erase y, f x ^ 2 * f y * f z) +
      3 * (∑ S ∈ Finset.univ.powersetCard s, ∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 2 * f y ^ 2) +
      4 * (∑ S ∈ Finset.univ.powersetCard s, ∑ x ∈ S, ∑ y ∈ S.erase x, f x ^ 3 * f y) +
      ∑ S ∈ Finset.univ.powersetCard s, ∑ x ∈ S, f x ^ 4 := by
    rw [Finset.sum_congr rfl fun S _ ↦ hS_eq S]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit, sum_powersetCard_four hs4, sum_powersetCard_three (by omega),
    sum_powersetCard_two (by omega), sum_powersetCard_two (by omega),
    sum_powersetCard_one (by omega)]
  simp_rw [Fintype.card_fin]
  obtain ⟨hQ₂₁, hQ₂₂, hQ₃, hP₄⟩ := distinct_four_identities f Finset.univ
  rw [hQ₂₁, hQ₂₂, hQ₃, hP₄]
  set T₁ := ∑ x : Fin M, f x
  set T₂ := ∑ x : Fin M, f x ^ 2
  set T₃ := ∑ x : Fin M, f x ^ 3
  set T₄ := ∑ x : Fin M, f x ^ 4
  have hT1 : |T₁| ≤ 1 := hf_sum
  have hT2_nn : 0 ≤ T₂ := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hT2 : T₂ ≤ M := by
    calc T₂ ≤ ∑ _x : Fin M, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf_abs x)
      _ = M := by simp
  have hT3 : |T₃| ≤ M := by
    calc |T₃| ≤ ∑ x : Fin M, |f x ^ 3| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : Fin M, |f x| ^ 3 := Finset.sum_congr rfl fun x _ ↦ abs_pow _ 3
      _ ≤ ∑ _x : Fin M, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ pow_le_one₀ (abs_nonneg _) (hf_abs x)
      _ = M := by simp
  have hT4_nn : 0 ≤ T₄ := Finset.sum_nonneg fun x _ ↦ by positivity
  have hT4 : T₄ ≤ M := by
    calc T₄ ≤ ∑ _x : Fin M, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by
          rw [← abs_of_nonneg (by positivity : 0 ≤ f x ^ 4), abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (hf_abs x)
      _ = M := by simp
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hs_le_M : (s : ℝ) ≤ M := by exact_mod_cast hsM
  obtain ⟨hP4_bound, hQ3_bound, hQ22_bound, hQ21_bound⟩ :=
    four_moment_poly_bounds hM1 hT1 hT2_nn hT2 hT3 hT4_nn hT4
  have hc_pos : (0 : ℝ) < (M.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsM)
  rw [← div_le_iff₀' hc_pos]
  have hr4 := choose_sub_div_choose_le (by omega : 4 ≤ s) hsM
  have hr3 := choose_sub_div_choose_le (by omega : 3 ≤ s) hsM
  have hr2 := choose_sub_div_choose_le (by omega : 2 ≤ s) hsM
  have hr1 := choose_sub_div_choose_le (by omega : 1 ≤ s) hsM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have ht4 : (((M - 4).choose (s - 4) : ℝ) / (M.choose s : ℝ)) *
      (T₁ ^ 4 - 6 * T₁ ^ 2 * T₂ + 8 * T₁ * T₃ + 3 * T₂ ^ 2 - 6 * T₄) ≤ 24 * (s : ℝ) ^ 2 := by
    calc _ ≤ (((M - 4).choose (s - 4) : ℝ) / (M.choose s : ℝ)) * (24 * (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hP4_bound) (by positivity)
      _ ≤ ((s : ℝ) / (M : ℝ)) ^ 4 * (24 * (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hr4 (by positivity)
      _ = 24 * (s : ℝ) ^ 2 * ((s : ℝ) / (M : ℝ)) ^ 2 := by field_simp [hM_pos.ne']
      _ ≤ 24 * (s : ℝ) ^ 2 * 1 := by
          gcongr; exact pow_le_one₀ (by positivity) ((div_le_one hM_pos).mpr hs_le_M)
      _ = 24 * (s : ℝ) ^ 2 := by ring
  have ht3 : 6 * ((((M - 3).choose (s - 3) : ℝ) / (M.choose s : ℝ)) *
      (T₁ ^ 2 * T₂ - 2 * T₁ * T₃ - T₂ ^ 2 + 2 * T₄)) ≤ 36 * (s : ℝ) ^ 2 := by
    calc _ ≤ 6 * ((((M - 3).choose (s - 3) : ℝ) / (M.choose s : ℝ)) * (6 * (M : ℝ) ^ 2)) := by
          gcongr; exact le_trans (le_abs_self _) hQ3_bound
      _ ≤ 6 * (((s : ℝ) / (M : ℝ)) ^ 3 * (6 * (M : ℝ) ^ 2)) := by gcongr
      _ = 36 * (s : ℝ) ^ 2 * ((s : ℝ) / (M : ℝ)) := by field_simp [hM_pos.ne']; ring
      _ ≤ 36 * (s : ℝ) ^ 2 * 1 := by gcongr; exact (div_le_one hM_pos).mpr hs_le_M
      _ = 36 * (s : ℝ) ^ 2 := by ring
  have ht22 : 3 * ((((M - 2).choose (s - 2) : ℝ) / (M.choose s : ℝ)) *
      (T₂ ^ 2 - T₄)) ≤ 3 * (s : ℝ) ^ 2 := by
    calc _ ≤ 3 * ((((M - 2).choose (s - 2) : ℝ) / (M.choose s : ℝ)) * (M : ℝ) ^ 2) := by
          gcongr; exact le_trans (le_abs_self _) hQ22_bound
      _ ≤ 3 * (((s : ℝ) / (M : ℝ)) ^ 2 * (M : ℝ) ^ 2) := by gcongr
      _ = 3 * (s : ℝ) ^ 2 := by field_simp [hM_pos.ne']
  have ht21 : 4 * ((((M - 2).choose (s - 2) : ℝ) / (M.choose s : ℝ)) *
      (T₃ * T₁ - T₄)) ≤ 8 * (s : ℝ) ^ 2 := by
    calc _ ≤ 4 * ((((M - 2).choose (s - 2) : ℝ) / (M.choose s : ℝ)) * (2 * (M : ℝ) ^ 2)) := by
          gcongr; exact le_trans (le_abs_self _) hQ21_bound
      _ ≤ 4 * (((s : ℝ) / (M : ℝ)) ^ 2 * (2 * (M : ℝ) ^ 2)) := by gcongr
      _ = 8 * (s : ℝ) ^ 2 := by field_simp [hM_pos.ne']; ring
  have ht1 : (((M - 1).choose (s - 1) : ℝ) / (M.choose s : ℝ)) * T₄ ≤ (s : ℝ) ^ 2 := by
    calc _ ≤ (((M - 1).choose (s - 1) : ℝ) / (M.choose s : ℝ)) * (M : ℝ) := by gcongr
      _ ≤ ((s : ℝ) / (M : ℝ)) ^ 1 * (M : ℝ) := by gcongr
      _ = (s : ℝ) := by field_simp [hM_pos.ne']
      _ ≤ (s : ℝ) ^ 2 := by nlinarith
  have hsum_add : ((((M - 4).choose (s - 4) : ℝ) *
        (T₁ ^ 4 - 6 * T₁ ^ 2 * T₂ + 8 * T₁ * T₃ + 3 * T₂ ^ 2 - 6 * T₄) +
      6 * (((M - 3).choose (s - 3) : ℝ) *
        (T₁ ^ 2 * T₂ - 2 * T₁ * T₃ - T₂ ^ 2 + 2 * T₄)) +
      3 * (((M - 2).choose (s - 2) : ℝ) * (T₂ ^ 2 - T₄)) +
      4 * (((M - 2).choose (s - 2) : ℝ) * (T₃ * T₁ - T₄)) +
      ((M - 1).choose (s - 1) : ℝ) * T₄) / (M.choose s : ℝ)) =
      (((M - 4).choose (s - 4) : ℝ) / (M.choose s : ℝ)) *
        (T₁ ^ 4 - 6 * T₁ ^ 2 * T₂ + 8 * T₁ * T₃ + 3 * T₂ ^ 2 - 6 * T₄) +
      6 * ((((M - 3).choose (s - 3) : ℝ) / (M.choose s : ℝ)) *
        (T₁ ^ 2 * T₂ - 2 * T₁ * T₃ - T₂ ^ 2 + 2 * T₄)) +
      3 * ((((M - 2).choose (s - 2) : ℝ) / (M.choose s : ℝ)) * (T₂ ^ 2 - T₄)) +
      4 * ((((M - 2).choose (s - 2) : ℝ) / (M.choose s : ℝ)) * (T₃ * T₁ - T₄)) +
      (((M - 1).choose (s - 1) : ℝ) / (M.choose s : ℝ)) * T₄ := by
    ring
  rw [hsum_add]
  linarith

end SubsetFourthMoment

/-! ### 2. Sign and Permutation Fourth-Moment Concentration -/

section SignAndPermConcentration

private lemma sum_bool_sign_moments (n : ℕ) (a : Fin n → ℝ) :
    (∑ η : Fin n → Bool, (∑ i : Fin n, (if η i then (1 : ℝ) else -1) * a i) = 0) ∧
    (∑ η : Fin n → Bool, (∑ i : Fin n, (if η i then (1 : ℝ) else -1) * a i) ^ 2 =
      (2 : ℝ) ^ n * ∑ i : Fin n, a i ^ 2) ∧
    (∑ η : Fin n → Bool, (∑ i : Fin n, (if η i then (1 : ℝ) else -1) * a i) ^ 3 = 0) ∧
    (∑ η : Fin n → Bool, (∑ i : Fin n, (if η i then (1 : ℝ) else -1) * a i) ^ 4 ≤
      3 * (2 : ℝ) ^ n * (∑ i : Fin n, a i ^ 2) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (fun i ↦ a i.succ)
      let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun η ↦ (η 0, Fin.tail η)
          left_inv := fun ⟨b, η⟩ ↦ Prod.ext rfl (by ext i; simp [Fin.tail])
          right_inv := fun η ↦ Fin.cons_self_tail η }
      let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
      let X : (Fin n → Bool) → ℝ := fun η ↦ ∑ i : Fin n, sgn (η i) * a i.succ
      have hX_split : ∀ (b : Bool) (η : Fin n → Bool),
          (∑ i : Fin (n + 1), sgn (e (b, η) i) * a i) = sgn b * a 0 + X η := fun b η ↦ by
        rw [Fin.sum_univ_succ]; rfl
      have hX_true : ∀ η : Fin n → Bool,
          (∑ i : Fin (n + 1), sgn (e (true, η) i) * a i) = a 0 + X η := fun η ↦ by
        rw [hX_split]; simp [sgn]
      have hX_false : ∀ η : Fin n → Bool,
          (∑ i : Fin (n + 1), sgn (e (false, η) i) * a i) = -a 0 + X η := fun η ↦ by
        rw [hX_split]; simp [sgn]
      have hsum_step : ∀ g : (Fin (n + 1) → Bool) → ℝ,
          (∑ η : Fin (n + 1) → Bool, g η) =
            ∑ η : Fin n → Bool, (g (e (true, η)) + g (e (false, η))) := fun g ↦ by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.sum_congr rfl fun η _ ↦ by rw [Fintype.sum_bool]
      have h1 : (∑ η : Fin (n + 1) → Bool,
          ∑ i : Fin (n + 1), sgn (η i) * a i) = 0 := by
        rw [hsum_step]
        simp_rw [hX_true, hX_false]
        have heq : ∀ η : Fin n → Bool, (a 0 + X η) + (-a 0 + X η) = 2 * X η := fun _ ↦ by ring
        simp_rw [heq, ← Finset.mul_sum]
        rw [ih1, mul_zero]
      have h2 : (∑ η : Fin (n + 1) → Bool,
          (∑ i : Fin (n + 1), sgn (η i) * a i) ^ 2) =
            (2 : ℝ) ^ (n + 1) * ∑ i : Fin (n + 1), a i ^ 2 := by
        rw [hsum_step]
        simp_rw [hX_true, hX_false]
        have heq : ∀ η : Fin n → Bool,
            (a 0 + X η) ^ 2 + (-a 0 + X η) ^ 2 = 2 * a 0 ^ 2 + 2 * X η ^ 2 := fun _ ↦ by ring
        simp_rw [heq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [ih2, Fin.sum_univ_succ]
        push_cast
        ring
      have h3 : (∑ η : Fin (n + 1) → Bool,
          (∑ i : Fin (n + 1), sgn (η i) * a i) ^ 3) = 0 := by
        rw [hsum_step]
        simp_rw [hX_true, hX_false]
        have heq : ∀ η : Fin n → Bool,
            (a 0 + X η) ^ 3 + (-a 0 + X η) ^ 3 = 6 * a 0 ^ 2 * X η + 2 * X η ^ 3 :=
          fun _ ↦ by ring
        simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [ih1, ih3]
        ring
      have h4 : (∑ η : Fin (n + 1) → Bool,
          (∑ i : Fin (n + 1), sgn (η i) * a i) ^ 4) ≤
            3 * (2 : ℝ) ^ (n + 1) * (∑ i : Fin (n + 1), a i ^ 2) ^ 2 := by
        rw [hsum_step]
        simp_rw [hX_true, hX_false]
        have heq : ∀ η : Fin n → Bool,
            (a 0 + X η) ^ 4 + (-a 0 + X η) ^ 4 =
              2 * a 0 ^ 4 + 12 * a 0 ^ 2 * X η ^ 2 + 2 * X η ^ 4 := fun _ ↦ by ring
        simp_rw [heq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [ih2, Fin.sum_univ_succ]
        push_cast
        have hpos : 0 ≤ (2 : ℝ) ^ n * a 0 ^ 4 := by positivity
        have hcalc1 : (2 : ℝ) * (2 : ℝ) ^ n * a 0 ^ 4 +
              12 * a 0 ^ 2 * ((2 : ℝ) ^ n * ∑ i : Fin n, a i.succ ^ 2) +
              2 * ∑ η : Fin n → Bool, X η ^ 4 ≤
            (2 : ℝ) * (2 : ℝ) ^ n * a 0 ^ 4 +
              12 * a 0 ^ 2 * ((2 : ℝ) ^ n * ∑ i : Fin n, a i.succ ^ 2) +
              2 * (3 * (2 : ℝ) ^ n * (∑ i : Fin n, a i.succ ^ 2) ^ 2) := by
          linarith [ih4]
        have hcalc2 : (2 : ℝ) * (2 : ℝ) ^ n * a 0 ^ 4 +
              12 * a 0 ^ 2 * ((2 : ℝ) ^ n * ∑ i : Fin n, a i.succ ^ 2) +
              2 * (3 * (2 : ℝ) ^ n * (∑ i : Fin n, a i.succ ^ 2) ^ 2) ≤
            3 * (2 : ℝ) ^ (n + 1) * (a 0 ^ 2 + ∑ i : Fin n, a i.succ ^ 2) ^ 2 := by
          have hid : 3 * (2 : ℝ) ^ (n + 1) * (a 0 ^ 2 + ∑ i : Fin n, a i.succ ^ 2) ^ 2 =
              (2 : ℝ) * (2 : ℝ) ^ n * a 0 ^ 4 +
                12 * a 0 ^ 2 * ((2 : ℝ) ^ n * ∑ i : Fin n, a i.succ ^ 2) +
                2 * (3 * (2 : ℝ) ^ n * (∑ i : Fin n, a i.succ ^ 2) ^ 2) +
                4 * ((2 : ℝ) ^ n * a 0 ^ 4) := by
            rw [pow_succ]; ring
          linarith [hid, hpos]
        have hres := hcalc1.trans hcalc2
        linarith [hres]
      exact ⟨h1, h2, h3, h4⟩

private lemma sum_bool_sign_subset_pow_four_le {M s : ℕ} (hsM : s ≤ M)
    (S : Finset (Fin M)) (hS : #S = s) (a : Fin M → ℝ) (ha : ∀ x, |a x| ≤ 1) :
    (∑ η : Fin M → Bool,
      (∑ x ∈ S, (if η x then (1 : ℝ) else -1) * a x) ^ 4) ≤
        (Fintype.card (Fin M → Bool) : ℝ) * (3 * (s : ℝ) ^ 2) := by
  let eS : Fin s ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa)).symm
  let splitEquiv : (Fin M → Bool) ≃ ((Fin s → Bool) × (↥(Sᶜ) → Bool)) :=
    { toFun := fun η ↦ (fun i ↦ η (eS i).val, fun y ↦ η y.val)
      invFun := fun p x ↦ if hx : x ∈ S then p.1 (eS.symm ⟨x, hx⟩) else p.2 ⟨x, by simp [hx]⟩
      left_inv := fun η ↦ by
        ext x
        by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun p ↦ Prod.ext
        (funext fun i ↦ by simp [(eS i).property])
        (funext fun y ↦ by
          have hy : y.val ∉ S := Finset.mem_compl.mp y.property
          simp [hy]) }
  have hterm : ∀ η : Fin M → Bool,
      (∑ x ∈ S, (if η x then (1 : ℝ) else -1) * a x) =
        ∑ i : Fin s, (if (splitEquiv η).1 i then (1 : ℝ) else -1) * a (eS i).val := fun η ↦ by
    rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
    rfl
  rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
  have hinner : ∀ η' : ↥(Sᶜ) → Bool,
      (∑ ηS : Fin s → Bool,
        (∑ x ∈ S, (if (splitEquiv.symm (ηS, η')) x then (1 : ℝ) else -1) * a x) ^ 4) ≤
          3 * (2 : ℝ) ^ s * (s : ℝ) ^ 2 := fun η' ↦ by
    have hrew : (∑ ηS : Fin s → Bool,
        (∑ x ∈ S, (if (splitEquiv.symm (ηS, η')) x then (1 : ℝ) else -1) * a x) ^ 4) =
        ∑ ηS : Fin s → Bool, (∑ i : Fin s, (if ηS i then (1 : ℝ) else -1) * a (eS i).val) ^ 4 := by
      refine Finset.sum_congr rfl fun ηS _ ↦ ?_
      rw [hterm, splitEquiv.apply_symm_apply]
    rw [hrew]
    have hm := (sum_bool_sign_moments s (fun i ↦ a (eS i).val)).2.2.2
    have hsq : (∑ i : Fin s, a (eS i).val ^ 2) ≤ (s : ℝ) := by
      calc ∑ i : Fin s, a (eS i).val ^ 2
          ≤ ∑ _i : Fin s, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha (eS i).val) 2
        _ = (s : ℝ) := by simp
    have hsq_nn : 0 ≤ ∑ i : Fin s, a (eS i).val ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsq_nn hsq 2) (by positivity))
  have hcomp_card : Fintype.card (↥(Sᶜ)) = M - s := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hS]
  have hcard_bool_pow : (Fintype.card (↥(Sᶜ) → Bool) : ℝ) = (2 : ℝ) ^ (M - s) := by
    rw [Fintype.card_fun, Fintype.card_bool, hcomp_card]
    push_cast; rfl
  have hcard_full : (Fintype.card (Fin M → Bool) : ℝ) = (2 : ℝ) ^ M := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rfl
  calc ∑ p₁ : Fin s → Bool, ∑ p₂ : ↥(Sᶜ) → Bool,
        (∑ x ∈ S, (if (splitEquiv.symm (p₁, p₂)) x then (1 : ℝ) else -1) * a x) ^ 4
      = ∑ p₂ : ↥(Sᶜ) → Bool, ∑ p₁ : Fin s → Bool,
          (∑ x ∈ S, (if (splitEquiv.symm (p₁, p₂)) x then (1 : ℝ) else -1) * a x) ^ 4 :=
          Finset.sum_comm
    _ ≤ ∑ _p₂ : ↥(Sᶜ) → Bool, (3 * (2 : ℝ) ^ s * (s : ℝ) ^ 2) :=
          Finset.sum_le_sum fun η' _ ↦ hinner η'
    _ = (2 : ℝ) ^ (M - s) * (3 * (2 : ℝ) ^ s * (s : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_bool_pow]
    _ = (2 : ℝ) ^ M * (3 * (s : ℝ) ^ 2) := by
          have hpow : (2 : ℝ) ^ (M - s) * (2 : ℝ) ^ s = (2 : ℝ) ^ M := by
            rw [← pow_add, Nat.sub_add_cancel hsM]
          nlinarith [hpow]
    _ = (Fintype.card (Fin M → Bool) : ℝ) * (3 * (s : ℝ) ^ 2) := by rw [hcard_full]

private lemma sum_perm_image_pow_four_le {k s : ℕ} (hk : 1 ≤ k) (hs4 : 4 ≤ s)
    (f : Fin (k * s) → ℝ) (hf_abs : ∀ x, |f x| ≤ 1) (hf_sum : |∑ x, f x| ≤ 1)
    (j : Fin k) :
    (∑ σ : Equiv.Perm (Fin (k * s)),
      (∑ i : Fin s, f (σ (finProdFinEquiv (j, i)))) ^ 4) ≤
        (Fintype.card (Equiv.Perm (Fin (k * s))) : ℝ) * (72 * (s : ℝ) ^ 2) := by
  let M : ℕ := k * s
  have hsM : s ≤ M := by
    have : 1 * s ≤ k * s := Nat.mul_le_mul_right s hk
    omega
  let injJ : Fin s ↪ Fin M :=
    ⟨fun i ↦ finProdFinEquiv (j, i), fun i₁ i₂ h ↦
      congrArg Prod.snd (finProdFinEquiv.injective h)⟩
  let S₀ : Finset (Fin M) := Finset.univ.map injJ
  have hS₀ : #S₀ = s := by simp [S₀]
  let Φ : Equiv.Perm (Fin M) → Finset (Fin M) := fun σ ↦ S₀.map σ.toEmbedding
  have hΦ_mem : ∀ σ : Equiv.Perm (Fin M), Φ σ ∈ Finset.powersetCard s Finset.univ := fun σ ↦ by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simp [Φ, hS₀]⟩
  have hfiber_eq : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin M)),
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ Φ σ = S) =
        #(Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ Φ σ = S₀) := by
    intro S hS
    have hS_card : #S = s := (Finset.mem_powersetCard.mp hS).2
    let e₁ : ↥S₀ ≃ ↥S := Fintype.equivOfCardEq (by simp [hS₀, hS_card])
    let e₂ : ↥(S₀ᶜ) ≃ ↥(Sᶜ) := Fintype.equivOfCardEq (by
      simp [Fintype.card_coe, Fintype.card_fin, hS₀, hS_card])
    let τFun : Fin M → Fin M := fun x ↦
      if hx : x ∈ S₀ then (e₁ ⟨x, hx⟩).val else (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).val
    have hτ_inj : Function.Injective τFun := by
      intro x₁ x₂ h
      by_cases hx₁ : x₁ ∈ S₀ <;> by_cases hx₂ : x₂ ∈ S₀
      · simp only [τFun, hx₁, hx₂, ↓reduceDIte] at h
        exact congrArg Subtype.val (e₁.injective (Subtype.ext h))
      · simp only [τFun, hx₁, hx₂, ↓reduceDIte] at h
        have h1 : (e₁ ⟨x₁, hx₁⟩).val ∈ S := (e₁ ⟨x₁, hx₁⟩).property
        have h2 : (e₂ ⟨x₂, Finset.mem_compl.mpr hx₂⟩).val ∉ S :=
          Finset.mem_compl.mp (e₂ ⟨x₂, Finset.mem_compl.mpr hx₂⟩).property
        exact absurd (h ▸ h1) h2
      · simp only [τFun, hx₁, hx₂, ↓reduceDIte] at h
        have h1 : (e₂ ⟨x₁, Finset.mem_compl.mpr hx₁⟩).val ∉ S :=
          Finset.mem_compl.mp (e₂ ⟨x₁, Finset.mem_compl.mpr hx₁⟩).property
        have h2 : (e₁ ⟨x₂, hx₂⟩).val ∈ S := (e₁ ⟨x₂, hx₂⟩).property
        exact absurd (h.symm ▸ h2) h1
      · simp only [τFun, hx₁, hx₂, ↓reduceDIte] at h
        exact congrArg Subtype.val (e₂.injective (Subtype.ext h))
    let τ : Equiv.Perm (Fin M) :=
      Equiv.ofBijective τFun ((Finite.injective_iff_bijective).mp hτ_inj)
    have hτS₀ : S₀.map τ.toEmbedding = S := by
      ext y
      constructor
      · intro hy
        rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
        simp [τ, τFun, hx]
      · intro hy
        refine Finset.mem_map.mpr ⟨(e₁.symm ⟨y, hy⟩).val, (e₁.symm ⟨y, hy⟩).property, ?_⟩
        simp [τ, τFun, (e₁.symm ⟨y, hy⟩).property]
    refine Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change S₀.map (τ⁻¹ * σ).toEmbedding = S₀
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hmemS : σ x ∈ S := by
          rw [← hσ.2]
          exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
        rw [← hτS₀] at hmemS
        rcases Finset.mem_map.mp hmemS with ⟨x', hx', hx'_eq⟩
        change τ⁻¹ (σ x) ∈ S₀
        have : τ⁻¹ (σ x) = x' := by rw [← hx'_eq]; simp
        rwa [this]
      · intro hy
        have hmemS : τ y ∈ S := by
          rw [← hτS₀]
          exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
        rw [← hσ.2] at hmemS
        rcases Finset.mem_map.mp hmemS with ⟨x, hx, hx_eq⟩
        refine ⟨x, hx, ?_⟩
        change τ⁻¹ (σ x) = y
        have hx_eq' : σ x = τ y := hx_eq
        rw [hx_eq']; simp
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      change S₀.map (τ * σ).toEmbedding = S
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hmemS₀ : σ x ∈ S₀ := by
          rw [← hσ.2]
          exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
        rw [← hτS₀]
        exact Finset.mem_map.mpr ⟨σ x, hmemS₀, rfl⟩
      · intro hy
        rw [← hτS₀] at hy
        rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
        rw [← hσ.2] at hz
        rcases Finset.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
  let c : ℕ := #(Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ Φ σ = S₀)
  have hc_eq : (c : ℝ) * (M.choose s : ℝ) = (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := by
    have hsum_nat : ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin M)),
        #(Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ Φ σ = S) =
          Fintype.card (Equiv.Perm (Fin M)) := by
      have := Finset.card_eq_sum_card_fiberwise (f := Φ)
        (s := (Finset.univ : Finset (Equiv.Perm (Fin M))))
        (t := Finset.powersetCard s (Finset.univ : Finset (Fin M))) (fun σ _ ↦ hΦ_mem σ)
      simpa [Finset.card_univ] using this.symm
    have hconst : ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin M)),
        #(Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ Φ σ = S) =
          c * M.choose s := by
      rw [Finset.sum_congr rfl fun S hS ↦ hfiber_eq S hS, Finset.sum_const,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      rfl
    exact_mod_cast hconst.symm.trans hsum_nat
  have hterm : ∀ σ : Equiv.Perm (Fin M),
      (∑ i : Fin s, f (σ (finProdFinEquiv (j, i)))) ^ 4 = (∑ x ∈ Φ σ, f x) ^ 4 := fun σ ↦ by
    congr 1
    simp only [Φ, S₀, Finset.sum_map, Function.Embedding.coeFn_mk, injJ]
    rfl
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm (Fin M))))
    (t := Finset.powersetCard s (Finset.univ : Finset (Fin M)))
    (fun σ _ ↦ hΦ_mem σ) (fun σ ↦ (∑ x ∈ Φ σ, f x) ^ 4)
  rw [← hfib]
  have hcongr : ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin M)),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin M) ↦ Φ σ = S),
          (∑ x ∈ Φ σ, f x) ^ 4 =
      ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin M)),
        (c : ℝ) * (∑ x ∈ S, f x) ^ 4 := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hconst_in : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin M) ↦ Φ σ = S),
        (∑ x ∈ Φ σ, f x) ^ 4 =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin M) ↦ Φ σ = S),
          (∑ x ∈ S, f x) ^ 4 :=
      Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    rw [hconst_in, Finset.sum_const, nsmul_eq_mul, hfiber_eq S hS]
  rw [hcongr, ← Finset.mul_sum]
  have hmom := sum_powersetCard_pow_four_le hs4 hsM f hf_abs hf_sum
  calc (c : ℝ) * ∑ S ∈ Finset.powersetCard s Finset.univ, (∑ x ∈ S, f x) ^ 4
      ≤ (c : ℝ) * ((M.choose s : ℝ) * (72 * (s : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hmom (Nat.cast_nonneg _)
    _ = ((c : ℝ) * (M.choose s : ℝ)) * (72 * (s : ℝ) ^ 2) := by ring
    _ = (Fintype.card (Equiv.Perm (Fin M)) : ℝ) * (72 * (s : ℝ) ^ 2) := by rw [hc_eq]

end SignAndPermConcentration

/-! ### 3. Discrete Fourier Kernel and Selection on `ZMod R` -/

section DiscreteFourierSelection

/-- The canonical additive character `z ↦ exp(2π i · z.val / R)` on `ZMod R`. -/
noncomputable def zExp (R : ℕ) (z : ZMod R) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / (R : ℂ))

/-- Definitional unfolding of `SimpleGraph.zExp`. -/
lemma zExp_def (R : ℕ) (z : ZMod R) :
    zExp R z = Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / (R : ℂ)) := rfl

/-- `SimpleGraph.zExp R 0 = 1`. -/
@[simp, grind =]
theorem zExp_zero (R : ℕ) : zExp R 0 = 1 := by
  simp [zExp]

/-- Evaluation of `SimpleGraph.zExp` on integer casts modulo `R`. -/
theorem zExp_intCast (R : ℕ) [NeZero R] (n : ℤ) :
    zExp R (n : ZMod R) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (R : ℂ)) := by
  have hR0 : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne R)
  have hval : (((n : ZMod R).val : ℤ)) = n % (R : ℤ) := ZMod.val_intCast n
  have hdiv : n = (R : ℤ) * (n / (R : ℤ)) + n % (R : ℤ) := (Int.mul_ediv_add_emod n R).symm
  have hdecomp : 2 * Real.pi * Complex.I * (n : ℂ) / (R : ℂ) =
      ((n / (R : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * (((n : ZMod R).val : ℕ) : ℂ) / (R : ℂ) := by
    have hc : (n : ℂ) = (R : ℂ) * ((n / (R : ℤ) : ℤ) : ℂ) + (((n : ZMod R).val : ℕ) : ℂ) := by
      have hz : n = (R : ℤ) * (n / (R : ℤ)) + (((n : ZMod R).val : ℕ) : ℤ) := by
        rw [hval]; exact hdiv
      exact_mod_cast hz
    rw [hc]
    field_simp [hR0]
  rw [zExp, hdecomp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Evaluation of `SimpleGraph.zExp` on natural-number casts modulo `R`. -/
theorem zExp_natCast (R : ℕ) [NeZero R] (n : ℕ) :
    zExp R (n : ZMod R) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (R : ℂ)) := by
  simpa using zExp_intCast R (n : ℤ)

/-- Multiplicativity of `SimpleGraph.zExp` under addition in `ZMod R`. -/
@[simp]
theorem zExp_add (R : ℕ) [NeZero R] (a b : ZMod R) :
    zExp R (a + b) = zExp R a * zExp R b := by
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add,
    zExp_natCast, zExp_natCast, zExp_natCast, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Negation in `ZMod R` corresponds to complex conjugation under `SimpleGraph.zExp`. -/
@[simp]
theorem zExp_neg (R : ℕ) [NeZero R] (a : ZMod R) :
    zExp R (-a) = star (zExp R a) := by
  have h1 : zExp R (-a) * zExp R a = 1 := by
    rw [← zExp_add, neg_add_cancel, zExp_zero]
  have h2 : star (zExp R a) * zExp R a = 1 := by
    dsimp [zExp]
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (a.val : ℂ) / (R : ℂ)) =
        -(2 * Real.pi * Complex.I * (a.val : ℂ) / (R : ℂ)) := by
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast, map_ofNat]
      ring
    rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc zExp R (-a) = zExp R (-a) * 1 := (mul_one _).symm
    _ = zExp R (-a) * (zExp R a * star (zExp R a)) := by rw [mul_comm (zExp R a), h2]
    _ = (zExp R (-a) * zExp R a) * star (zExp R a) := by ring
    _ = star (zExp R a) := by rw [h1, one_mul]

/-- Subtraction formula for `SimpleGraph.zExp`. -/
theorem zExp_sub (R : ℕ) [NeZero R] (a b : ZMod R) :
    zExp R (a - b) = zExp R a * star (zExp R b) := by
  rw [sub_eq_add_neg, zExp_add, zExp_neg]

private lemma sum_zmod_eq_sum_range (R : ℕ) [NeZero R] (F : ZMod R → ℂ) :
    ∑ z : ZMod R, F z = ∑ n ∈ Finset.range R, F (n : ZMod R) := by
  symm
  refine Finset.sum_bij (fun n _ ↦ (n : ZMod R)) (fun _ _ ↦ Finset.mem_univ _)
    (fun n₁ hn₁ n₂ hn₂ h ↦ ?_) (fun z _ ↦ ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z),
      ZMod.natCast_zmod_val z⟩) (fun _ _ ↦ rfl)
  have h1 := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (Finset.mem_range.mp hn₁),
    Nat.mod_eq_of_lt (Finset.mem_range.mp hn₂)] at h1
  exact h1

/-- Orthogonality of `SimpleGraph.zExp` at any nonzero frequency `ξ : ZMod R`. -/
theorem sum_zExp_eq_zero {R : ℕ} [NeZero R] {ξ : ZMod R} (hξ : ξ ≠ 0) :
    ∑ z : ZMod R, zExp R (ξ * z) = 0 := by
  have hR_pos : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hval_pos : 0 < ξ.val := Nat.pos_of_ne_zero fun h ↦ hξ (by
    rw [← ZMod.natCast_zmod_val ξ, h, Nat.cast_zero])
  have hval_lt : ξ.val < R := ZMod.val_lt ξ
  let ζ : ℂ := zExp R ξ
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    let θ : ℝ := 2 * Real.pi * (ξ.val : ℝ) / (R : ℝ)
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt : θ < 2 * Real.pi := by
      have hlt : (ξ.val : ℝ) < (R : ℝ) := Nat.cast_lt.mpr hval_lt
      have hR_pos_r : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
      calc θ = 2 * Real.pi * ((ξ.val : ℝ) / (R : ℝ)) := by dsimp [θ]; ring
        _ < 2 * Real.pi * 1 := by gcongr; exact (div_lt_one hR_pos_r).mpr hlt
        _ = 2 * Real.pi := mul_one _
    have hcos_eq : Real.cos θ = 1 := by
      have harg : 2 * Real.pi * Complex.I * (ξ.val : ℂ) / (R : ℂ) = (θ : ℂ) * Complex.I := by
        dsimp [θ]; push_cast; ring
      dsimp [ζ, zExp] at h1
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, Complex.one_re] at hre
      linarith
    have hcos_lt : Real.cos θ < 1 := by
      rcases le_or_gt θ Real.pi with hle | hgt
      · simpa using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ_pos.le, hle⟩ hθ_pos
      · have h1' : 0 < 2 * Real.pi - θ := by linarith
        have h2' : 2 * Real.pi - θ ≤ Real.pi := by linarith
        have hlt := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h1'.le, h2'⟩ h1'
        rw [Real.cos_two_pi_sub] at hlt
        simpa using hlt
    linarith
  have hζ_pow : ζ ^ R = 1 := by
    have hpow : ∀ n : ℕ, ζ ^ n = zExp R (ξ * (n : ZMod R)) := fun n ↦ by
      induction n with
      | zero => simp [zExp_zero]
      | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, zExp_add]
    rw [hpow R, ZMod.natCast_self, mul_zero, zExp_zero]
  have hpow_val : ∀ n : ℕ, zExp R (ξ * (n : ZMod R)) = ζ ^ n := fun n ↦ by
    induction n with
    | zero => simp [zExp_zero]
    | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, zExp_add, ih, pow_succ]
  have hsum_range : ∑ z : ZMod R, zExp R (ξ * z) = ∑ n ∈ Finset.range R, ζ ^ n := by
    rw [sum_zmod_eq_sum_range]
    exact Finset.sum_congr rfl fun n _ ↦ hpow_val n
  rw [hsum_range]
  have hgeom := mul_geom_sum (ζ : ℂ) R
  rw [hζ_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

/-- One-dimensional discrete Plancherel identity on `ZMod R` for `SimpleGraph.zExp`. -/
theorem zExp_plancherel (R : ℕ) [NeZero R] (f : ZMod R → ℂ) :
    ∑ ξ : ZMod R, ‖∑ z : ZMod R, f z * star (zExp R (ξ * z))‖ ^ 2 =
      (R : ℝ) * ∑ z : ZMod R, ‖f z‖ ^ 2 := by
  have hterm : ∀ ξ : ZMod R,
      ((‖∑ z : ZMod R, f z * star (zExp R (ξ * z))‖ ^ 2 : ℝ) : ℂ) =
        ∑ z₁ : ZMod R, ∑ z₂ : ZMod R, f z₁ * star (f z₂) * zExp R (ξ * (z₂ - z₁)) := by
    intro ξ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [map_sum, map_mul]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦ ?_
    have hexp : star (zExp R (ξ * z₁)) * zExp R (ξ * z₂) = zExp R (ξ * (z₂ - z₁)) := by
      rw [mul_sub, zExp_sub, mul_comm]
    have hst : starRingEnd ℂ (star (zExp R (ξ * z₂))) = zExp R (ξ * z₂) := by
      change star (star (zExp R (ξ * z₂))) = zExp R (ξ * z₂)
      exact star_star _
    rw [hst]
    calc starRingEnd ℂ (f z₂) * zExp R (ξ * z₂) * (f z₁ * star (zExp R (ξ * z₁)))
        = f z₁ * star (f z₂) * (star (zExp R (ξ * z₁)) * zExp R (ξ * z₂)) := by
            change star (f z₂) * zExp R (ξ * z₂) * (f z₁ * star (zExp R (ξ * z₁))) = _
            ring
      _ = f z₁ * star (f z₂) * zExp R (ξ * (z₂ - z₁)) := by rw [hexp]
  have hsumC : ((∑ ξ : ZMod R, ‖∑ z : ZMod R, f z * star (zExp R (ξ * z))‖ ^ 2 : ℝ) : ℂ) =
      ((R : ℝ) * ∑ z : ZMod R, ‖f z‖ ^ 2 : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hdiag : ∀ z₁ z₂ : ZMod R,
        (∑ ξ : ZMod R, f z₁ * star (f z₂) * zExp R (ξ * (z₂ - z₁))) =
          if z₁ = z₂ then (R : ℂ) * ((‖f z₁‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro z₁ z₂
      rw [← Finset.mul_sum]
      by_cases h : z₁ = z₂
      · subst h
        simp only [sub_self, mul_zero, zExp_zero, Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul, ↓reduceIte]
        have hnsq : f z₁ * star (f z₁) = ((‖f z₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm]
          change starRingEnd ℂ (f z₁) * f z₁ = ((‖f z₁‖ ^ 2 : ℝ) : ℂ)
          rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        rw [hnsq]; ring
      · have hne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        have hzero : ∑ ξ : ZMod R, zExp R (ξ * (z₂ - z₁)) = 0 := by
          simp_rw [mul_comm _ (z₂ - z₁)]
          exact sum_zExp_eq_zero hne
        simp [h, hzero]
    calc ∑ z₁ : ZMod R, ∑ ξ : ZMod R, ∑ z₂ : ZMod R,
          f z₁ * star (f z₂) * zExp R (ξ * (z₂ - z₁))
        = ∑ z₁ : ZMod R, ∑ z₂ : ZMod R, ∑ ξ : ZMod R,
            f z₁ * star (f z₂) * zExp R (ξ * (z₂ - z₁)) := by
          refine Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_comm
      _ = ∑ z₁ : ZMod R, ∑ z₂ : ZMod R,
            if z₁ = z₂ then (R : ℂ) * ((‖f z₁‖ ^ 2 : ℝ) : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_congr rfl fun z₂ _ ↦ hdiag z₁ z₂
      _ = ∑ z₁ : ZMod R, (R : ℂ) * ((‖f z₁‖ ^ 2 : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun z₁ _ ↦ by simp
      _ = (R : ℂ) * ∑ z₁ : ZMod R, ((‖f z₁‖ ^ 2 : ℝ) : ℂ) := by rw [Finset.mul_sum]
      _ = ((R : ℝ) * ∑ z : ZMod R, ‖f z‖ ^ 2 : ℂ) := by push_cast; rfl
  exact_mod_cast hsumC

private lemma sum_cos_fin_half {M : ℕ} {ξ : ZMod (2 * M + 1)} (hξ : ξ ≠ 0) :
    |∑ x : Fin M,
      Real.cos (2 * Real.pi * (ξ.val : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ))| ≤
        1 := by
  let R : ℕ := 2 * M + 1
  have : NeZero R := ⟨by omega⟩
  have hsum0 := sum_zExp_eq_zero hξ
  have hsum_nat : ∑ n ∈ Finset.range (2 * M + 1), zExp R (ξ * (n : ZMod R)) = 0 := by
    rw [← sum_zmod_eq_sum_range R (fun z ↦ zExp R (ξ * z))]
    exact hsum0
  have hsplit1 : Finset.range (2 * M + 1) =
      insert 0 (Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M)) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj1 : (0 : ℕ) ∉ Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M) := by simp
  have hdisj2 : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * M)) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_Icc] at ha1 ha2; omega
  rw [hsplit1, Finset.sum_insert hdisj1, Finset.sum_union hdisj2] at hsum_nat
  have hpair : ∑ n ∈ Finset.Icc (M + 1) (2 * M), zExp R (ξ * (n : ZMod R)) =
      ∑ x ∈ Finset.Icc 1 M, star (zExp R (ξ * (x : ZMod R))) := by
    refine Finset.sum_bij (fun n _ ↦ R - n) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro x hx
      refine ⟨R - x, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at hx ⊢; omega
      · simp only [Finset.mem_Icc] at hx; omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      have hmod : ((R - n : ℕ) : ZMod R) = -(n : ZMod R) := by
        rw [Nat.cast_sub (by omega : n ≤ R), ZMod.natCast_self, zero_sub]
      rw [hmod, mul_neg, zExp_neg, star_star]
  rw [hpair, ← Finset.sum_add_distrib] at hsum_nat
  have hre := congrArg Complex.re hsum_nat
  simp only [Nat.cast_zero, mul_zero, zExp_zero, Complex.add_re, Complex.one_re,
    Complex.re_sum, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
  have hre_two : 1 + 2 * ∑ x ∈ Finset.Icc 1 M, (zExp R (ξ * (x : ZMod R))).re = 0 := by
    have h2 : ∑ x ∈ Finset.Icc 1 M, ((zExp R (ξ * (x : ZMod R))).re +
        (zExp R (ξ * (x : ZMod R))).re) =
        2 * ∑ x ∈ Finset.Icc 1 M, (zExp R (ξ * (x : ZMod R))).re := by
      simp_rw [← two_mul, ← Finset.mul_sum]
    linarith [hre, h2]
  have hcos_eq : ∀ x : Fin M,
      Real.cos (2 * Real.pi * (ξ.val : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) =
        (zExp R (ξ * ((x.val + 1 : ℕ) : ZMod R))).re := fun x ↦ by
    have harg : zExp R (ξ * ((x.val + 1 : ℕ) : ZMod R)) =
        Complex.exp (((2 * Real.pi * (ξ.val : ℝ) * ((x.val + 1 : ℕ) : ℝ) /
          ((2 * M + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
      have hx_cast : ξ * ((x.val + 1 : ℕ) : ZMod R) = (((ξ.val * (x.val + 1) : ℕ) : ZMod R)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hx_cast, zExp_natCast]
      congr 1
      dsimp [R]
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hsum_icc : ∑ x ∈ Finset.Icc 1 M, (zExp R (ξ * (x : ZMod R))).re =
      ∑ x : Fin M, (zExp R (ξ * ((x.val + 1 : ℕ) : ZMod R))).re := by
    refine Finset.sum_bij (fun x hx ↦ ⟨x - 1, by
        simp only [Finset.mem_Icc] at hx; omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        simp only [Finset.mem_Icc] at hx₁ hx₂
        have := congrArg Fin.val h
        dsimp at this; omega)
      (fun y _ ↦ ⟨y.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩)
      (fun x hx ↦ by
        simp only [Finset.mem_Icc] at hx
        dsimp; rw [Nat.sub_add_cancel hx.1])
  have hval_half : ∑ x : Fin M,
      Real.cos (2 * Real.pi * (ξ.val : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) =
        -1 / 2 := by
    simp_rw [hcos_eq]
    rw [← hsum_icc]
    linarith [hre_two]
  rw [hval_half]
  norm_num

/-- Deterministic fourth-moment selection theorem: for any `k ≥ 1` and `ε > 0`, there exist `s ≥ 4`,
a permutation `σ` of `Fin (k * s)`, and signs `η : Fin (k * s) → Bool` such that every block sum
of `zExp (2 * (k * s) + 1)` over `Fin s` has norm `< ε * s` at every nonzero frequency `ξ`. -/
theorem exists_perm_and_signs_fourier_bound {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ≥ 4, ∃ (σ : Equiv.Perm (Fin (k * s))) (η : Fin (k * s) → Bool),
      ∀ (j : Fin k) (ξ : ZMod (2 * (k * s) + 1)), ξ ≠ 0 →
        ‖∑ i : Fin s, zExp (2 * (k * s) + 1)
          (ξ * ((if η (finProdFinEquiv (j, i)) then (1 : ZMod (2 * (k * s) + 1)) else -1) *
            (((σ (finProdFinEquiv (j, i))).val + 1 : ℕ) : ZMod (2 * (k * s) + 1))))‖ < ε * s := by
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt ((144 : ℝ) * (k : ℝ) ^ 2 / ((ε / 2) ^ 4))
  let s : ℕ := max 4 s₀
  have hs4 : 4 ≤ s := le_max_left 4 s₀
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hs_gt : (144 : ℝ) * (k : ℝ) ^ 2 / ((ε / 2) ^ 4) < (s : ℝ) :=
    lt_of_lt_of_le hs₀ (Nat.cast_le.mpr (le_max_right 4 s₀))
  have hbudget : (2 * (k : ℝ) ^ 2 * (s : ℝ)) * (72 * (s : ℝ) ^ 2) < (ε * (s : ℝ) / 2) ^ 4 := by
    have hpow : (ε / 2) ^ 4 > 0 := by positivity
    have h1 : 144 * (k : ℝ) ^ 2 < (ε / 2) ^ 4 * (s : ℝ) := by
      have := (div_lt_iff₀ hpow).mp hs_gt
      linarith
    calc (2 * (k : ℝ) ^ 2 * (s : ℝ)) * (72 * (s : ℝ) ^ 2)
        = (144 * (k : ℝ) ^ 2) * (s : ℝ) ^ 3 := by ring
      _ < ((ε / 2) ^ 4 * (s : ℝ)) * (s : ℝ) ^ 3 :=
          mul_lt_mul_of_pos_right h1 (by positivity)
      _ = (ε * (s : ℝ) / 2) ^ 4 := by ring
  let M : ℕ := k * s
  let R : ℕ := 2 * M + 1
  have : NeZero R := ⟨by omega⟩
  have hsM : s ≤ M := by
    have : 1 * s ≤ k * s := Nat.mul_le_mul_right s hk
    omega
  let nzFreqs : Finset (ZMod R) := Finset.univ.erase (0 : ZMod R)
  have hnz_card : #nzFreqs = 2 * k * s := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    dsimp [R, M]; ring
  let θ : ZMod R → Fin M → ℝ := fun ξ x ↦
    2 * Real.pi * (ξ.val : ℝ) * ((x.val + 1 : ℕ) : ℝ) / (R : ℝ)
  have hperm_avg : ∑ σ : Equiv.Perm (Fin M),
      ∑ p ∈ (Finset.univ : Finset (Fin k)) ×ˢ nzFreqs,
        (∑ i : Fin s, Real.cos (θ p.2 (σ (finProdFinEquiv (p.1, i))))) ^ 4 <
          ∑ _σ : Equiv.Perm (Fin M), (ε * (s : ℝ) / 2) ^ 4 := by
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc ∑ p ∈ (Finset.univ : Finset (Fin k)) ×ˢ nzFreqs, ∑ σ : Equiv.Perm (Fin M),
          (∑ i : Fin s, Real.cos (θ p.2 (σ (finProdFinEquiv (p.1, i))))) ^ 4
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin k)) ×ˢ nzFreqs,
            (Fintype.card (Equiv.Perm (Fin M)) : ℝ) * (72 * (s : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hξ : p.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
          exact sum_perm_image_pow_four_le hk hs4 (fun x ↦ Real.cos (θ p.2 x))
            (fun x ↦ Real.abs_cos_le_one _) (sum_cos_fin_half hξ) p.1
      _ = (2 * (k : ℝ) ^ 2 * (s : ℝ)) *
            ((Fintype.card (Equiv.Perm (Fin M)) : ℝ) * (72 * (s : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            hnz_card, nsmul_eq_mul]
          push_cast; ring
      _ = (Fintype.card (Equiv.Perm (Fin M)) : ℝ) *
            ((2 * (k : ℝ) ^ 2 * (s : ℝ)) * (72 * (s : ℝ) ^ 2)) := by ring
      _ < (Fintype.card (Equiv.Perm (Fin M)) : ℝ) * (ε * (s : ℝ) / 2) ^ 4 :=
          mul_lt_mul_of_pos_left hbudget (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨σ, _, hσ_lt⟩ := Finset.exists_lt_of_sum_lt hperm_avg
  have hcos_pt : ∀ (j : Fin k) (ξ : ZMod R), ξ ≠ 0 →
      |∑ i : Fin s, Real.cos (θ ξ (σ (finProdFinEquiv (j, i))))| < ε * (s : ℝ) / 2 := by
    intro j ξ hξ
    have hmem : (j, ξ) ∈ (Finset.univ : Finset (Fin k)) ×ˢ nzFreqs :=
      Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_erase.mpr ⟨hξ, Finset.mem_univ ξ⟩⟩
    have hle := Finset.single_le_sum
      (f := fun p : Fin k × ZMod R ↦
        (∑ i : Fin s, Real.cos (θ p.2 (σ (finProdFinEquiv (p.1, i))))) ^ 4)
      (fun p _ ↦ by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
        exact sq_nonneg _) hmem
    have h4 : |∑ i : Fin s, Real.cos (θ ξ (σ (finProdFinEquiv (j, i))))| ^ 4 <
        (ε * (s : ℝ) / 2) ^ 4 := by
      have habs4 : ∀ y : ℝ, |y| ^ 4 = y ^ 4 := fun y ↦ by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [habs4]
      exact lt_of_le_of_lt hle hσ_lt
    by_contra hge
    have hp := pow_le_pow_left₀ (by positivity) (not_lt.mp hge) 4
    linarith
  have hsign_avg : ∑ η : Fin M → Bool,
      ∑ p ∈ (Finset.univ : Finset (Fin k)) ×ˢ nzFreqs,
        (∑ i : Fin s, (if η (finProdFinEquiv (p.1, i)) then (1 : ℝ) else -1) *
          Real.sin (θ p.2 (σ (finProdFinEquiv (p.1, i))))) ^ 4 <
          ∑ _η : Fin M → Bool, (ε * (s : ℝ) / 2) ^ 4 := by
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hstep_sign : ∀ p : Fin k × ZMod R,
        (∑ η : Fin M → Bool,
          (∑ i : Fin s, (if η (finProdFinEquiv (p.1, i)) then (1 : ℝ) else -1) *
            Real.sin (θ p.2 (σ (finProdFinEquiv (p.1, i))))) ^ 4) ≤
          (Fintype.card (Fin M → Bool) : ℝ) * (3 * (s : ℝ) ^ 2) := fun p ↦ by
      let emb : Fin s ↪ Fin M :=
        ⟨fun i ↦ finProdFinEquiv (p.1, i), fun i₁ i₂ h ↦
          congrArg Prod.snd (finProdFinEquiv.injective h)⟩
      let S : Finset (Fin M) := Finset.univ.map emb
      have hS : #S = s := by simp [S]
      have hrew : ∀ η : Fin M → Bool,
          (∑ i : Fin s, (if η (finProdFinEquiv (p.1, i)) then (1 : ℝ) else -1) *
            Real.sin (θ p.2 (σ (finProdFinEquiv (p.1, i))))) =
            ∑ x ∈ S, (if η x then (1 : ℝ) else -1) * Real.sin (θ p.2 (σ x)) := fun η ↦ by
        rw [Finset.sum_map]; rfl
      simp_rw [hrew]
      exact sum_bool_sign_subset_pow_four_le hsM S hS (fun x ↦ Real.sin (θ p.2 (σ x)))
        (fun x ↦ Real.abs_sin_le_one _)
    calc ∑ p ∈ (Finset.univ : Finset (Fin k)) ×ˢ nzFreqs,
          ∑ η : Fin M → Bool,
            (∑ i : Fin s, (if η (finProdFinEquiv (p.1, i)) then (1 : ℝ) else -1) *
              Real.sin (θ p.2 (σ (finProdFinEquiv (p.1, i))))) ^ 4
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin k)) ×ˢ nzFreqs,
            (Fintype.card (Fin M → Bool) : ℝ) * (3 * (s : ℝ) ^ 2) :=
          Finset.sum_le_sum fun p _ ↦ hstep_sign p
      _ = (Fintype.card (Fin M → Bool) : ℝ) *
            ((2 * (k : ℝ) ^ 2 * (s : ℝ)) * (3 * (s : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            hnz_card, nsmul_eq_mul]
          push_cast; ring
      _ ≤ (Fintype.card (Fin M → Bool) : ℝ) *
            ((2 * (k : ℝ) ^ 2 * (s : ℝ)) * (72 * (s : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          nlinarith [show (0 : ℝ) ≤ (2 * (k : ℝ) ^ 2 * (s : ℝ)) * (s : ℝ) ^ 2 by positivity]
      _ < (Fintype.card (Fin M → Bool) : ℝ) * (ε * (s : ℝ) / 2) ^ 4 :=
          mul_lt_mul_of_pos_left hbudget (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨η, _, hη_lt⟩ := Finset.exists_lt_of_sum_lt hsign_avg
  have hsin_pt : ∀ (j : Fin k) (ξ : ZMod R), ξ ≠ 0 →
      |∑ i : Fin s, (if η (finProdFinEquiv (j, i)) then (1 : ℝ) else -1) *
        Real.sin (θ ξ (σ (finProdFinEquiv (j, i))))| < ε * (s : ℝ) / 2 := by
    intro j ξ hξ
    have hmem : (j, ξ) ∈ (Finset.univ : Finset (Fin k)) ×ˢ nzFreqs :=
      Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_erase.mpr ⟨hξ, Finset.mem_univ ξ⟩⟩
    have hle := Finset.single_le_sum
      (f := fun p : Fin k × ZMod R ↦
        (∑ i : Fin s, (if η (finProdFinEquiv (p.1, i)) then (1 : ℝ) else -1) *
          Real.sin (θ p.2 (σ (finProdFinEquiv (p.1, i))))) ^ 4)
      (fun p _ ↦ by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
        exact sq_nonneg _) hmem
    have h4 : |∑ i : Fin s, (if η (finProdFinEquiv (j, i)) then (1 : ℝ) else -1) *
        Real.sin (θ ξ (σ (finProdFinEquiv (j, i))))| ^ 4 < (ε * (s : ℝ) / 2) ^ 4 := by
      have habs4 : ∀ y : ℝ, |y| ^ 4 = y ^ 4 := fun y ↦ by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [habs4]
      exact lt_of_le_of_lt hle hη_lt
    by_contra hge
    have hp := pow_le_pow_left₀ (by positivity) (not_lt.mp hge) 4
    linarith
  refine ⟨s, hs4, σ, η, fun j ξ hξ ↦ ?_⟩
  have hterm_eq : ∀ i : Fin s,
      zExp R (ξ * ((if η (finProdFinEquiv (j, i)) then (1 : ZMod R) else -1) *
        (((σ (finProdFinEquiv (j, i))).val + 1 : ℕ) : ZMod R))) =
      ((Real.cos (θ ξ (σ (finProdFinEquiv (j, i)))) : ℂ) +
        Complex.I * (((if η (finProdFinEquiv (j, i)) then (1 : ℝ) else -1) *
          Real.sin (θ ξ (σ (finProdFinEquiv (j, i)))) : ℝ) : ℂ)) := fun i ↦ by
    let idx := finProdFinEquiv (j, i)
    let angle : ℝ := θ ξ (σ idx)
    cases hη : η idx
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      have hneg : ξ * (-(((σ idx).val + 1 : ℕ) : ZMod R)) =
          ((-((ξ.val * ((σ idx).val + 1) : ℕ) : ℤ) : ℤ) : ZMod R) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [hneg, zExp_intCast]
      have harg : (2 * Real.pi * Complex.I *
            (((-((ξ.val * ((σ idx).val + 1) : ℕ) : ℤ) : ℤ) : ℂ)) / (R : ℂ)) =
          ((-angle : ℝ) : ℂ) * Complex.I := by
        dsimp [angle, θ, R]
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    · simp only [↓reduceIte, one_mul]
      have hpos : ξ * (((σ idx).val + 1 : ℕ) : ZMod R) =
          (((ξ.val * ((σ idx).val + 1) : ℕ) : ZMod R)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hpos, zExp_natCast]
      have harg : (2 * Real.pi * Complex.I * (((ξ.val * ((σ idx).val + 1) : ℕ) : ℂ)) / (R : ℂ)) =
          (angle : ℂ) * Complex.I := by
        dsimp [angle, θ, R]
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin]
      ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm_eq i, Finset.sum_add_distrib, ← Finset.mul_sum]
  let reSum : ℝ := ∑ i : Fin s, Real.cos (θ ξ (σ (finProdFinEquiv (j, i))))
  let imSum : ℝ := ∑ i : Fin s, (if η (finProdFinEquiv (j, i)) then (1 : ℝ) else -1) *
    Real.sin (θ ξ (σ (finProdFinEquiv (j, i))))
  have hrew : (∑ i : Fin s, ((Real.cos (θ ξ (σ (finProdFinEquiv (j, i)))) : ℂ))) +
      Complex.I * ∑ i : Fin s,
        (((if η (finProdFinEquiv (j, i)) then (1 : ℝ) else -1) *
          Real.sin (θ ξ (σ (finProdFinEquiv (j, i)))) : ℝ) : ℂ) =
      (reSum : ℂ) + (imSum : ℂ) * Complex.I := by
    dsimp [reSum, imSum]; push_cast; ring
  rw [hrew]
  have hre_lt : |reSum| < ε * (s : ℝ) / 2 := hcos_pt j ξ hξ
  have him_lt : |imSum| < ε * (s : ℝ) / 2 := hsin_pt j ξ hξ
  have hnsq : ‖(reSum : ℂ) + (imSum : ℂ) * Complex.I‖ ^ 2 < (ε * (s : ℝ)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have h1 : reSum ^ 2 < (ε * (s : ℝ) / 2) ^ 2 := by
      rw [← sq_abs reSum]
      exact pow_lt_pow_left₀ hre_lt (abs_nonneg _) (by decide)
    have h2 : imSum ^ 2 < (ε * (s : ℝ) / 2) ^ 2 := by
      rw [← sq_abs imSum]
      exact pow_lt_pow_left₀ him_lt (abs_nonneg _) (by decide)
    have hεs : 0 < (ε * (s : ℝ)) ^ 2 := by positivity
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hnsq

end DiscreteFourierSelection

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity and orthogonality/Plancherel witness on `ZMod 3`. -/
theorem zExp_witness_mod_three :
    (∑ z : ZMod 3, zExp 3 ((1 : ZMod 3) * z) = 0) ∧
    (∑ ξ : ZMod 3, ‖∑ z : ZMod 3, (if z = 0 then (1 : ℂ) else 0) * star (zExp 3 (ξ * z))‖ ^ 2 =
      3) := by
  have h1 : ∑ z : ZMod 3, zExp 3 ((1 : ZMod 3) * z) = 0 := sum_zExp_eq_zero (by decide)
  have h2 := zExp_plancherel 3 (fun z ↦ if z = 0 then (1 : ℂ) else 0)
  have hrhs : (3 : ℝ) * ∑ z : ZMod 3, ‖if z = 0 then (1 : ℂ) else 0‖ ^ 2 = 3 := by
    have hsum3 : (∑ z : ZMod 3, ‖if z = 0 then (1 : ℂ) else 0‖ ^ 2) = 1 := by
      change (∑ z : Fin 3, ‖if z = 0 then (1 : ℂ) else 0‖ ^ 2) = 1
      rw [Fin.sum_univ_three]
      simp
    rw [hsum3, mul_one]
  exact ⟨h1, h2.trans hrhs⟩

end Witnesses

end SimpleGraph
