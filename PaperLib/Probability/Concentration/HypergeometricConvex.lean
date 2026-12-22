/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hoeffding Convex Domination and Concentration for Sampling Without Replacement

This module proves W. Hoeffding's convex-order domination theorem comparing finite-population
sampling without replacement against independent and identically distributed sampling with
replacement, together with Bernoulli moment-generating function bounds and hypergeometric tail
inequalities, all strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `PaperLib.ProbabilityTheory.sum_perm_convex_le_sum_pi`: for any finite population `Fin n`,
  real-valued score `v : Fin n → ℝ`, sample size `k ≤ n`, and convex function `φ : ℝ → ℝ` on
  `Set.univ`, the uniform average of `φ (∑ j : Fin k, v (π (Fin.castLE hk j)))` over
  `π : Equiv.Perm (Fin n)` is at most the uniform average of `φ (∑ r : Fin k, v (u r))` over
  `u : Fin k → Fin n`.
- `PaperLib.ProbabilityTheory.expect_powersetCard_inter_convex_le`: for any `J : Finset (Fin n)`,
  subset size `w ≤ n`, and convex function `φ : ℝ → ℝ` on `Set.univ`, the uniform average of
  `φ ((J ∩ I).card : ℝ)` over `I ∈ Finset.univ.powersetCard w` is at most the corresponding
  `Binomial(|J|, w / n)` expectation.
- `PaperLib.ProbabilityTheory.bernoulli_centered_mgf_le`: Hoeffding's centered moment-generating
  function inequality `(1 - p) * exp (t * p) + p * exp (-t * (1 - p)) ≤ exp (t ^ 2 / 8)` for
  `p ∈ [0, 1]` and `t : ℝ`.
- `PaperLib.ProbabilityTheory.card_powersetCard_inter_le_sub_le_exp`: Hoeffding's additive lower
  tail bound for hypergeometric intersection sizes, yielding
  `Pr[|J ∩ I| ≤ (w / n) |J| - ε |J|] ≤ exp (-2 ε ^ 2 |J|)`.
- `PaperLib.ProbabilityTheory.card_powersetCard_inter_lt_half_mean_le_exp`: corollary bounding
  `Pr[|J ∩ I| < (w / n) |J| / 2] ≤ exp (-(w / n) ^ 2 |J| / 2)`.

## References

- W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association **58** (1963), no. 301, 13–30,
  doi:10.1080/01621459.1963.10500830.
* Prashanth Amireddy, Srikanth Srinivasan, Madhu Sudan, *Low-Degree Testing Over Grids*,
  arXiv:2305.04983 (2023) (source licensed under CC BY 4.0).

## Tags

hypergeometric distribution, sampling without replacement, Hoeffding inequality, convex order
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### 1. Permutation Extensions and Coordinate Symmetry -/

private def liftPerm {n k : ℕ} (hk : k ≤ n) (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) where
  toFun x := if h : x.val < k then Fin.castLE hk (τ ⟨x.val, h⟩) else x
  invFun x := if h : x.val < k then Fin.castLE hk (τ.symm ⟨x.val, h⟩) else x
  left_inv x := by
    dsimp only
    by_cases h : x.val < k
    · have h' : (Fin.castLE hk (τ ⟨x.val, h⟩)).val < k := (τ ⟨x.val, h⟩).isLt
      simp only [h, ↓reduceDIte, h']
      have h_eta : (⟨(Fin.castLE hk (τ ⟨x.val, h⟩)).val, h'⟩ : Fin k) = τ ⟨x.val, h⟩ :=
        Fin.ext rfl
      rw [h_eta, Equiv.symm_apply_apply]
      exact Fin.ext rfl
    · simp only [h, ↓reduceDIte]
  right_inv x := by
    dsimp only
    by_cases h : x.val < k
    · have h' : (Fin.castLE hk (τ.symm ⟨x.val, h⟩)).val < k := (τ.symm ⟨x.val, h⟩).isLt
      simp only [h, ↓reduceDIte, h']
      have h_eta : (⟨(Fin.castLE hk (τ.symm ⟨x.val, h⟩)).val, h'⟩ : Fin k) = τ.symm ⟨x.val, h⟩ :=
        Fin.ext rfl
      rw [h_eta, Equiv.apply_symm_apply]
      exact Fin.ext rfl
    · simp only [h, ↓reduceDIte]

private lemma liftPerm_castLE {n k : ℕ} (hk : k ≤ n) (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    liftPerm hk τ (Fin.castLE hk j) = Fin.castLE hk (τ j) := by
  simp [liftPerm, j.isLt]

private lemma exists_perm_finset_eq {n w : ℕ} {A B : Finset (Fin n)}
    (hA : A.card = w) (hB : B.card = w) :
    ∃ σ : Equiv.Perm (Fin n), Finset.image σ A = B := by
  have hAc : Aᶜ.card = Bᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hA, hB]
  let e₁ : {x // x ∈ A} ≃ {x // x ∈ B} := Finset.equivOfCardEq (hA.trans hB.symm)
  let e₂ : {x // x ∉ A} ≃ {x // x ∉ B} := by
    have h₁ : {x : Fin n // x ∉ A} ≃ {x : Fin n // x ∈ Aᶜ} :=
      Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm
    have h₂ : {x : Fin n // x ∈ Bᶜ} ≃ {x : Fin n // x ∉ B} :=
      Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl
    exact h₁.trans ((Finset.equivOfCardEq hAc).trans h₂)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl (A : Set (Fin n))).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (B : Set (Fin n))))
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ (A : Set (Fin n)) := hx
    have hσ : σ x = (e₁ ⟨x, hx⟩).val := by
      simp only [σ, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hx',
        Equiv.sumCongr_apply, Sum.map_inl]
      rfl
    rw [hσ]
    exact (e₁ ⟨x, hx⟩).property
  · intro hy
    let xsub := e₁.symm ⟨y, hy⟩
    refine ⟨xsub.val, xsub.property, ?_⟩
    have hx' : xsub.val ∈ (A : Set (Fin n)) := xsub.property
    simp only [σ, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hx',
      Equiv.sumCongr_apply, Sum.map_inl]
    have heta : (⟨xsub.val, hx'⟩ : {x // x ∈ A}) = xsub := rfl
    rw [heta]
    dsimp only [xsub]
    rw [Equiv.apply_symm_apply]
    rfl

private lemma exists_perm_sending_into_prefix {n k : ℕ} (hk : k ≤ n) (u : Fin k → Fin n) :
    ∃ (σ : Equiv.Perm (Fin n)) (idx : Fin k → Fin k),
      ∀ r : Fin k, σ (u r) = Fin.castLE hk (idx r) := by
  let S : Finset (Fin n) := Finset.image u Finset.univ
  have hS : S.card ≤ k := Finset.card_image_le.trans (by simp)
  obtain ⟨A, hSA, hAk⟩ := Finset.exists_superset_card_eq hS (by simpa using hk)
  let B : Finset (Fin n) := Finset.image (Fin.castLE hk) Finset.univ
  have hBk : B.card = k := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]
  obtain ⟨σ, hσAB⟩ := exists_perm_finset_eq hAk hBk
  have hlt : ∀ r : Fin k, (σ (u r)).val < k := by
    intro r
    have hmemA : u r ∈ A := hSA (Finset.mem_image_of_mem u (Finset.mem_univ r))
    have hmemB : σ (u r) ∈ B := by
      rw [← hσAB]
      exact Finset.mem_image_of_mem σ hmemA
    rcases Finset.mem_image.mp hmemB with ⟨j, _, hj⟩
    rw [← hj]
    exact j.isLt
  refine ⟨σ, fun r ↦ ⟨(σ (u r)).val, hlt r⟩, fun r ↦ ?_⟩
  ext
  rfl

private lemma sum_perm_apply_eq {k : ℕ} (g : Fin k → ℝ) (i : Fin k) :
    (k : ℝ) * (∑ τ : Equiv.Perm (Fin k), g (τ i)) =
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * ∑ j : Fin k, g j := by
  have hswap : ∀ j : Fin k,
      ∑ τ : Equiv.Perm (Fin k), g (τ i) = ∑ τ : Equiv.Perm (Fin k), g (τ j) := by
    intro j
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun τ ↦ ?_
    simp [Equiv.Perm.mul_apply]
  calc (k : ℝ) * (∑ τ : Equiv.Perm (Fin k), g (τ i))
    _ = ∑ j : Fin k, ∑ τ : Equiv.Perm (Fin k), g (τ i) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = ∑ j : Fin k, ∑ τ : Equiv.Perm (Fin k), g (τ j) :=
        Finset.sum_congr rfl fun j _ ↦ hswap j
    _ = ∑ τ : Equiv.Perm (Fin k), ∑ j : Fin k, g (τ j) := Finset.sum_comm
    _ = ∑ _τ : Equiv.Perm (Fin k), ∑ j : Fin k, g j :=
        Finset.sum_congr rfl fun τ _ ↦ Equiv.sum_comp τ g
    _ = (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * ∑ j : Fin k, g j := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### 2. Hoeffding's Convex Domination Theorem -/

/-- **Hoeffding's convex domination theorem** (Hoeffding 1963, Theorem 4): for any finite
population `Fin n`, real score `v : Fin n → ℝ`, sample size `k ≤ n`, and convex function
`φ : ℝ → ℝ` on `Set.univ`, the uniform average of `φ` on sums of `k` draws without replacement is
at most the uniform average of `φ` on sums of `k` independent draws with replacement. -/
theorem sum_perm_convex_le_sum_pi {n k : ℕ} (hk : k ≤ n) (v : Fin n → ℝ)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin n), φ (∑ j : Fin k, v (π (Fin.castLE hk j))) ≤
      (1 / ((n : ℝ) ^ k)) *
        ∑ u : Fin k → Fin n, φ (∑ r : Fin k, v (u r)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hPn_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [univ_eq_empty, sum_empty, sum_const, card_univ, nsmul_eq_mul, pow_zero, div_one,
      one_mul, Finset.univ_unique, Finset.card_singleton]
    rw [← mul_assoc, one_div_mul_cancel hPn_ne, one_mul]
    simp only [Nat.cast_one, one_mul, le_rfl]
  · have hn_pos : 0 < n := lt_of_lt_of_le hk_pos hk
    let P_n : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
    let P_k : ℝ := (Fintype.card (Equiv.Perm (Fin k)) : ℝ)
    have hPn_pos : 0 < P_n := by
      dsimp [P_n]; exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
    have hPk_pos : 0 < P_k := by
      dsimp [P_k]; exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin k))
    have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (by exact_mod_cast hn_pos) k
    have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    -- Step 1: For each `u : Fin k → Fin n` and `π : Perm (Fin n)`, apply Jensen over
    -- `τ : Perm (Fin k)`.
    have hpoint : ∀ (u : Fin k → Fin n),
        (∑ π : Equiv.Perm (Fin n), φ (∑ j : Fin k, v (π (Fin.castLE hk j)))) ≤
          (1 / P_k) * ∑ τ : Equiv.Perm (Fin k),
            ∑ π : Equiv.Perm (Fin n), φ (∑ r : Fin k, v (π (u r))) := by
      intro u
      obtain ⟨σ, idx, hσ⟩ := exists_perm_sending_into_prefix hk u
      have hjensen : ∀ π : Equiv.Perm (Fin n),
          φ (∑ j : Fin k, v (π (Fin.castLE hk j))) ≤
            ∑ τ : Equiv.Perm (Fin k),
              (1 / P_k) * φ (∑ r : Fin k, v ((π * liftPerm hk τ * σ) (u r))) := by
        intro π
        have hmean : ∑ τ : Equiv.Perm (Fin k),
            (1 / P_k) • (∑ r : Fin k, v ((π * liftPerm hk τ * σ) (u r))) =
              ∑ j : Fin k, v (π (Fin.castLE hk j)) := by
          simp only [smul_eq_mul, ← Finset.mul_sum]
          have hinner : ∑ τ : Equiv.Perm (Fin k),
              ∑ r : Fin k, v ((π * liftPerm hk τ * σ) (u r)) =
                P_k * ∑ j : Fin k, v (π (Fin.castLE hk j)) := by
            rw [Finset.sum_comm]
            have hr : ∀ r : Fin k,
                ∑ τ : Equiv.Perm (Fin k), v ((π * liftPerm hk τ * σ) (u r)) =
                  (P_k / (k : ℝ)) * ∑ j : Fin k, v (π (Fin.castLE hk j)) := by
              intro r
              have hrew : ∀ τ : Equiv.Perm (Fin k),
                  v ((π * liftPerm hk τ * σ) (u r)) = v (π (Fin.castLE hk (τ (idx r)))) := by
                intro τ
                simp only [Equiv.Perm.mul_apply, hσ r, liftPerm_castLE]
              simp_rw [hrew]
              have hsum := sum_perm_apply_eq (fun j ↦ v (π (Fin.castLE hk j))) (idx r)
              apply mul_left_cancel₀ hk_real_pos.ne'
              rw [hsum]
              dsimp [P_k]
              field_simp
            rw [Finset.sum_congr rfl fun r _ ↦ hr r, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
            field_simp
          rw [hinner]
          field_simp
        have hw0 : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), (0 : ℝ) ≤ 1 / P_k :=
          fun _ _ ↦ by positivity
        have hw1 : ∑ _τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), (1 / P_k) = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp [P_k]
          field_simp
        have hj := hφ.map_sum_le hw0 hw1 (fun _ _ ↦ Set.mem_univ _)
          (p := fun τ ↦ ∑ r : Fin k, v ((π * liftPerm hk τ * σ) (u r)))
        rw [hmean] at hj
        simpa only [smul_eq_mul] using hj
      calc ∑ π : Equiv.Perm (Fin n), φ (∑ j : Fin k, v (π (Fin.castLE hk j)))
        _ ≤ ∑ π : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin k),
              (1 / P_k) * φ (∑ r : Fin k, v ((π * liftPerm hk τ * σ) (u r))) :=
            Finset.sum_le_sum fun π _ ↦ hjensen π
        _ = (1 / P_k) * ∑ τ : Equiv.Perm (Fin k), ∑ π : Equiv.Perm (Fin n),
              φ (∑ r : Fin k, v ((π * liftPerm hk τ * σ) (u r))) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [Finset.mul_sum]
        _ = (1 / P_k) * ∑ τ : Equiv.Perm (Fin k), ∑ π : Equiv.Perm (Fin n),
              φ (∑ r : Fin k, v (π (u r))) := by
            congr 1
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            let ρ : Equiv.Perm (Fin n) := liftPerm hk τ * σ
            refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun π ↦ ?_
            simp [ρ, mul_assoc]
    -- Step 2: Average `hpoint u` over all `u : Fin k → Fin n`.
    have hsum_u : ((n : ℝ) ^ k) *
        (∑ π : Equiv.Perm (Fin n), φ (∑ j : Fin k, v (π (Fin.castLE hk j)))) ≤
          P_n * ∑ u : Fin k → Fin n, φ (∑ r : Fin k, v (u r)) := by
      have hcard_u : (Fintype.card (Fin k → Fin n) : ℝ) = (n : ℝ) ^ k := by
        simp [Fintype.card_fin]
      calc ((n : ℝ) ^ k) * (∑ π : Equiv.Perm (Fin n), φ (∑ j : Fin k, v (π (Fin.castLE hk j))))
        _ = ∑ _u : Fin k → Fin n,
              ∑ π : Equiv.Perm (Fin n), φ (∑ j : Fin k, v (π (Fin.castLE hk j))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_u]
        _ ≤ ∑ u : Fin k → Fin n, (1 / P_k) * ∑ _τ : Equiv.Perm (Fin k),
              ∑ π : Equiv.Perm (Fin n), φ (∑ r : Fin k, v (π (u r))) :=
            Finset.sum_le_sum fun u _ ↦ hpoint u
        _ = ∑ u : Fin k → Fin n, ∑ π : Equiv.Perm (Fin n), φ (∑ r : Fin k, v (π (u r))) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            dsimp [P_k]
            field_simp
        _ = ∑ π : Equiv.Perm (Fin n), ∑ u : Fin k → Fin n, φ (∑ r : Fin k, v (π (u r))) :=
            Finset.sum_comm
        _ = ∑ _π : Equiv.Perm (Fin n), ∑ u : Fin k → Fin n, φ (∑ r : Fin k, v (u r)) := by
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin k)) π) _ _ fun u ↦ ?_
            rfl
        _ = P_n * ∑ u : Fin k → Fin n, φ (∑ r : Fin k, v (u r)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
      div_le_div_iff₀ hPn_pos hnk_pos]
    linarith

private lemma sum_perm_image_powersetCard {n w : ℕ} (hw : w ≤ n)
    (g : Finset (Fin n) → ℝ) :
    let I₀ : Finset (Fin n) := Finset.image (Fin.castLE hw) Finset.univ
    (1 / (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ)) *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard w, g I =
      (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin n), g (Finset.image π I₀) := by
  intro I₀
  let PW := (Finset.univ : Finset (Fin n)).powersetCard w
  have hI₀_card : I₀.card = w := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hw), Finset.card_fin]
  have hI₀_mem : I₀ ∈ PW := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀_card⟩
  have hPW_pos : (0 : ℝ) < (PW.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨I₀, hI₀_mem⟩
  let fib (I : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ Finset.image π I₀ = I
  have hfib_eq : ∀ I ∈ PW, (fib I).card = (fib I₀).card := by
    intro I hI
    have hIc : I.card = w := (Finset.mem_powersetCard.mp hI).2
    obtain ⟨σ, hσ⟩ := exists_perm_finset_eq hI₀_card hIc
    refine Finset.card_bij (fun π _ ↦ σ⁻¹ * π) (fun π hπ ↦ ?_) (fun π₁ _ π₂ _ h ↦ ?_)
      (fun π hπ ↦ ?_)
    · simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have himg : Finset.image (⇑(σ⁻¹ * π)) I₀ = Finset.image (⇑(σ⁻¹)) (Finset.image (⇑π) I₀) := by
        ext x; simp
      rw [himg, hπ, ← hσ]
      ext x; simp
    · exact mul_left_cancel h
    · refine ⟨σ * π, ?_, by simp⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have himg : Finset.image (⇑(σ * π)) I₀ = Finset.image (⇑σ) (Finset.image (⇑π) I₀) := by
        ext x; simp
      rw [himg, hπ, hσ]
  have hpart_sum : ∑ π : Equiv.Perm (Fin n), g (Finset.image π I₀) =
      ((fib I₀).card : ℝ) * ∑ I ∈ PW, g I := by
    have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), Finset.image π I₀ ∈ PW := by
      intro π _
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ π.injective, hI₀_card]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hc : ∑ x ∈ fib I, g (Finset.image x I₀) = ∑ _x ∈ fib I, g I :=
      Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, hfib_eq I hI]
  have hpart_card : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      ((fib I₀).card : ℝ) * (PW.card : ℝ) := by
    have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), Finset.image π I₀ ∈ PW := by
      intro π _
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ π.injective, hI₀_card]
    have hcard_nat : Fintype.card (Equiv.Perm (Fin n)) = ∑ I ∈ PW, (fib I).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
    rw [hcard_nat]
    push_cast
    have hconst : ∑ I ∈ PW, ((fib I).card : ℝ) = ∑ _I ∈ PW, ((fib I₀).card : ℝ) :=
      Finset.sum_congr rfl fun I hI ↦ by exact_mod_cast hfib_eq I hI
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfib_pos : (0 : ℝ) < ((fib I₀).card : ℝ) := by
    have hid : (1 : Equiv.Perm (Fin n)) ∈ fib I₀ := by
      simp [fib]
    exact_mod_cast Finset.card_pos.mpr ⟨1, hid⟩
  change (1 / (PW.card : ℝ)) * ∑ I ∈ PW, g I = _
  rw [hpart_sum, hpart_card]
  field_simp

/-- **Hypergeometric vs. binomial convex expectation bound**: for any subset `J : Finset (Fin n)`,
sample size `w ≤ n`, and convex function `φ : ℝ → ℝ` on `Set.univ`, the uniform average of
`φ ((J ∩ I).card : ℝ)` over `I ∈ Finset.univ.powersetCard w` is at most the expectation of `φ` on
the sum of `J.card` independent `Bernoulli(w / n)` indicators. -/
theorem expect_powersetCard_inter_convex_le {n w : ℕ} (hw : w ≤ n) (J : Finset (Fin n))
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    (1 / (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ)) *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard w, φ ((J ∩ I).card : ℝ) ≤
      (1 / ((n : ℝ) ^ J.card)) *
        ∑ u : Fin J.card → Fin n,
          φ (∑ r : Fin J.card, if (u r).val < w then (1 : ℝ) else 0) := by
  let k := J.card
  have hk : k ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ J
  let I₀ : Finset (Fin n) := Finset.image (Fin.castLE hw) Finset.univ
  have hmem_I₀ : ∀ x : Fin n, x ∈ I₀ ↔ x.val < w := by
    intro x
    simp only [I₀, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact j.isLt
    · intro hx; exact ⟨⟨x.val, hx⟩, by ext; rfl⟩
  let v₀ : Fin n → ℝ := fun x ↦ if x.val < w then 1 else 0
  let J₀ : Finset (Fin n) := Finset.image (Fin.castLE hk) Finset.univ
  have hJ₀_card : J₀.card = k := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]
  obtain ⟨σJ, hσJ⟩ := exists_perm_finset_eq hJ₀_card (rfl : J.card = k)
  rw [sum_perm_image_powersetCard hw (fun I ↦ φ ((J ∩ I).card : ℝ))]
  have hperm_eq : ∑ π : Equiv.Perm (Fin n), φ ((J ∩ Finset.image π I₀).card : ℝ) =
      ∑ π' : Equiv.Perm (Fin n), φ (∑ j : Fin k, v₀ (π' (Fin.castLE hk j))) := by
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun π ↦ π⁻¹ * σJ
        invFun := fun π' ↦ σJ * π'⁻¹
        left_inv := fun π ↦ by simp [mul_inv_rev, ← mul_assoc]
        right_inv := fun π' ↦ by simp [mul_inv_rev, mul_assoc] }
    refine Fintype.sum_equiv e _ _ fun π ↦ ?_
    congr 1
    have hcard : ((J ∩ Finset.image π I₀).card : ℝ) =
        ∑ j : Fin k, if σJ (Fin.castLE hk j) ∈ Finset.image π I₀ then (1 : ℝ) else 0 := by
      rw [← hσJ]
      have hinj : Function.Injective (fun j : Fin k ↦ σJ (Fin.castLE hk j)) :=
        σJ.injective.comp (Fin.castLE_injective hk)
      have himg : Finset.image σJ J₀ =
          Finset.image (fun j : Fin k ↦ σJ (Fin.castLE hk j)) Finset.univ := by
        simp [J₀, Finset.image_image, Function.comp_def]
      have h1 : ((Finset.image (fun j : Fin k ↦ σJ (Fin.castLE hk j)) Finset.univ ∩
          Finset.image π I₀).card : ℝ) =
          ((Finset.univ.filter fun j : Fin k ↦
            σJ (Fin.castLE hk j) ∈ Finset.image π I₀).card : ℝ) := by
        congr 1
        refine Finset.card_bij (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
          (fun j hj ↦ ?_)
        · exact (Finset.mem_image.mp (Finset.mem_inter.mp hx).1).choose
        · obtain ⟨h1x, h2x⟩ := Finset.mem_inter.mp hx
          have hspec := (Finset.mem_image.mp h1x).choose_spec
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hspec.2.symm ▸ h2x⟩
        · have hs₁ := (Finset.mem_image.mp (Finset.mem_inter.mp hx₁).1).choose_spec.2
          have hs₂ := (Finset.mem_image.mp (Finset.mem_inter.mp hx₂).1).choose_spec.2
          rw [← hs₁, ← hs₂, h]
        · rw [Finset.mem_filter] at hj
          refine ⟨σJ (Fin.castLE hk j), Finset.mem_inter.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj.2⟩, ?_⟩
          apply hinj
          exact (Finset.mem_image.mp (Finset.mem_image_of_mem
            (fun i : Fin k ↦ σJ (Fin.castLE hk i)) (Finset.mem_univ j))).choose_spec.2
      rw [himg, h1, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hcard]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : σJ (Fin.castLE hk j) ∈ Finset.image π I₀ ↔
        ((e π) (Fin.castLE hk j)).val < w := by
      have he_app : (e π) (Fin.castLE hk j) = π⁻¹ (σJ (Fin.castLE hk j)) := rfl
      rw [← hmem_I₀, he_app, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, hy_eq⟩
        have h : π⁻¹ (σJ (Fin.castLE hk j)) = y := by rw [← hy_eq]; simp
        rwa [h]
      · intro h
        exact ⟨π⁻¹ (σJ (Fin.castLE hk j)), h, by simp⟩
    by_cases h : σJ (Fin.castLE hk j) ∈ Finset.image π I₀
    · have h' := hiff.mp h
      simp [v₀, h, h']
    · have h' : ¬ ((e π) (Fin.castLE hk j)).val < w := fun hc ↦ h (hiff.mpr hc)
      simp [v₀, h, h']
  rw [hperm_eq]
  exact sum_perm_convex_le_sum_pi hk v₀ hφ

/-! ### 3. Hoeffding's Lemma and Hypergeometric Lower-Tail Concentration -/

private lemma bernoulli_centered_mgf_le_of_nonneg {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : 0 ≤ t) :
    (1 - p) * Real.exp (t * p) + p * Real.exp (-t * (1 - p)) ≤ Real.exp (t ^ 2 / 8) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp [Real.one_le_exp (by positivity : (0 : ℝ) ≤ t ^ 2 / 8)]
  rcases hp1.eq_or_lt with rfl | hp_lt
  · simp [Real.one_le_exp (by positivity : (0 : ℝ) ≤ t ^ 2 / 8)]
  -- Write LHS as `exp (t * p) * ((1 - p) + p * exp (-t))`.
  have hlhs_eq : (1 - p) * Real.exp (t * p) + p * Real.exp (-t * (1 - p)) =
      Real.exp (t * p) * ((1 - p) + p * Real.exp (-t)) := by
    have hexp : Real.exp (-t * (1 - p)) = Real.exp (t * p) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]; ring
  rw [hlhs_eq]
  let g : ℝ → ℝ := fun s ↦ (1 - p) + p * Real.exp (-s)
  have hg_pos : ∀ s : ℝ, 0 < g s := fun s ↦ by
    dsimp [g]; positivity
  let q : ℝ → ℝ := fun s ↦ p * Real.exp (-s) / g s
  have hq_bounds : ∀ s : ℝ, q s * (1 - q s) ≤ 1 / 4 := fun s ↦ by
    nlinarith [sq_nonneg (q s - 1 / 2)]
  -- Show `ψ(s) = s^2 / 8 - s * p - log (g s)` has `ψ'(s) = s / 4 - p + q s ≥ 0` on `[0, ∞)`.
  let φ' : ℝ → ℝ := fun s ↦ s / 4 - p + q s
  have hderiv_g : ∀ s : ℝ, HasDerivAt g (-p * Real.exp (-s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) s := (hasDerivAt_id s).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-s) * (-1)) s := h1.exp
    have h3 : HasDerivAt (fun x : ℝ ↦ (1 - p) + p * Real.exp (-x))
        (0 + p * (Real.exp (-s) * (-1))) s := (hasDerivAt_const s (1 - p)).add (h2.const_mul p)
    convert h3 using 1
    ring
  have hderiv_q : ∀ s : ℝ, HasDerivAt q (-(q s * (1 - q s))) s := fun s ↦ by
    have hnum : HasDerivAt (fun x : ℝ ↦ p * Real.exp (-x)) (-p * Real.exp (-s)) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) s := (hasDerivAt_id s).neg
      convert (h1.exp).const_mul p using 1
      ring
    have hdiv := hnum.div (hderiv_g s) (hg_pos s).ne'
    convert hdiv using 1
    dsimp [q, g]
    have hne : ((1 - p) + p * Real.exp (-s)) ≠ 0 := (hg_pos s).ne'
    field_simp
    ring
  have hderiv_φ' : ∀ s : ℝ, HasDerivAt φ' (1 / 4 - q s * (1 - q s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 4 - p) (1 / 4 - 0) s :=
      ((hasDerivAt_id s).div_const 4).sub (hasDerivAt_const s p)
    convert h1.add (hderiv_q s) using 1
    ring
  have hmono_φ' : MonotoneOn φ' (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ ↦ (hderiv_φ' s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv_φ' s).hasDerivWithinAt)
      (fun s _ ↦ by linarith [hq_bounds s])
  have hφ'_nonneg : ∀ s ≥ 0, 0 ≤ φ' s := fun s hs ↦ by
    have h0 : φ' 0 = 0 := by
      dsimp [φ', q, g]
      simp only [neg_zero, Real.exp_zero, mul_one]
      field_simp
      ring
    rw [← h0]
    exact hmono_φ' (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs
  let ψ : ℝ → ℝ := fun s ↦ s ^ 2 / 8 - s * p - Real.log (g s)
  have hderiv_ψ : ∀ s : ℝ, HasDerivAt ψ (φ' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 8) (2 * s ^ (2 - 1) / 8) s :=
      (hasDerivAt_pow 2 s).div_const 8
    have h2 : HasDerivAt (fun x : ℝ ↦ x * p) (1 * p) s := (hasDerivAt_id s).mul_const p
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.log (g x)) ((-p * Real.exp (-s)) / g s) s :=
      (hderiv_g s).log (hg_pos s).ne'
    convert (h1.sub h2).sub h3 using 1
    dsimp [φ', q]
    ring
  have hmono_ψ : MonotoneOn ψ (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ ↦ (hderiv_ψ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv_ψ s).hasDerivWithinAt)
      (fun s hs ↦ hφ'_nonneg s (interior_Ici (a := (0 : ℝ)) ▸ hs).le)
  have hψ_nonneg : 0 ≤ ψ t := by
    have h0 : ψ 0 = 0 := by
      dsimp [ψ, g]; simp
    rw [← h0]
    exact hmono_ψ (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  dsimp [ψ] at hψ_nonneg
  have hexp_le : Real.exp (t * p + Real.log (g t)) ≤ Real.exp (t ^ 2 / 8) :=
    Real.exp_le_exp.mpr (by linarith)
  rwa [Real.exp_add, Real.exp_log (hg_pos t)] at hexp_le

/-- **Hoeffding's Bernoulli centered moment-generating function bound**: for `p ∈ [0, 1]` and
`t : ℝ`, `(1 - p) * exp (t * p) + p * exp (-t * (1 - p)) ≤ exp (t ^ 2 / 8)`. -/
theorem bernoulli_centered_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    (1 - p) * Real.exp (t * p) + p * Real.exp (-t * (1 - p)) ≤ Real.exp (t ^ 2 / 8) := by
  rcases le_total 0 t with ht | ht
  · exact bernoulli_centered_mgf_le_of_nonneg hp0 hp1 ht
  · have h := bernoulli_centered_mgf_le_of_nonneg (p := 1 - p) (t := -t)
      (by linarith) (by linarith) (by linarith)
    convert h using 1
    · ring_nf
    · congr 1; ring

/-- **Hoeffding's additive lower-tail inequality for hypergeometric sampling without replacement**:
for any subset `J : Finset (Fin n)`, subset size `w ≤ n` (`0 < n`), and `ε ≥ 0`, writing
`ν = (w : ℝ) / n`, the fraction of `w`-subsets `I ⊆ Fin n` satisfying
`|J ∩ I| ≤ (ν - ε) |J|` is at most `exp (-2 ε ^ 2 |J|)`. -/
theorem card_powersetCard_inter_le_sub_le_exp {n w : ℕ} (hn : 0 < n) (hw : w ≤ n)
    (J : Finset (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    ((((Finset.univ : Finset (Fin n)).powersetCard w).filter
      fun I ↦ ((J ∩ I).card : ℝ) ≤ ((w : ℝ) / n - ε) * (J.card : ℝ)).card : ℝ) /
      (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ) ≤
        Real.exp (-2 * ε ^ 2 * (J.card : ℝ)) := by
  let PW := (Finset.univ : Finset (Fin n)).powersetCard w
  let k := J.card
  let ν : ℝ := (w : ℝ) / n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hν0 : 0 ≤ ν := div_nonneg (Nat.cast_nonneg w) hn_pos.le
  have hν1 : ν ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hw)
  have hPW_pos : (0 : ℝ) < (PW.card : ℝ) := by
    have hI₀ : Finset.image (Fin.castLE hw) Finset.univ ∈ PW := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hw), Finset.card_fin]
    exact_mod_cast Finset.card_pos.mpr ⟨_, hI₀⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hk0' : J.card = 0 := hk0
    change ((PW.filter fun I ↦ ((J ∩ I).card : ℝ) ≤
      ((w : ℝ) / n - ε) * (J.card : ℝ)).card : ℝ) / (PW.card : ℝ) ≤ _
    simp only [hk0', Nat.cast_zero, mul_zero, Real.exp_zero]
    have hle : ((PW.filter fun I ↦ ((J ∩ I).card : ℝ) ≤ 0).card : ℝ) ≤ (PW.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    exact (div_le_one hPW_pos).mpr hle
  · let t : ℝ := 4 * ε
    let φ : ℝ → ℝ := fun z ↦ Real.exp (-t * (z - ν * (k : ℝ)))
    have hφ : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp [φ]
      have hlin : -t * (a * x + b * y - ν * (k : ℝ)) =
          a * (-t * (x - ν * (k : ℝ))) + b * (-t * (y - ν * (k : ℝ))) := by
        calc -t * (a * x + b * y - ν * (k : ℝ))
          _ = -t * (a * x + b * y - (a + b) * (ν * (k : ℝ))) := by rw [hab, one_mul]
          _ = a * (-t * (x - ν * (k : ℝ))) + b * (-t * (y - ν * (k : ℝ))) := by ring
      have hexp := convexOn_exp.2 (Set.mem_univ (-t * (x - ν * (k : ℝ))))
        (Set.mem_univ (-t * (y - ν * (k : ℝ)))) ha hb hab
      simp only [smul_eq_mul] at hexp ⊢
      rwa [hlin]
    have hdom := expect_powersetCard_inter_convex_le hw J hφ
    -- Factor the i.i.d. sum on the RHS.
    have hiid : (1 / ((n : ℝ) ^ k)) *
        ∑ u : Fin k → Fin n, φ (∑ r : Fin k, if (u r).val < w then (1 : ℝ) else 0) =
          ((1 - ν) * Real.exp (t * ν) + ν * Real.exp (-t * (1 - ν))) ^ k := by
      have hprod : ∀ u : Fin k → Fin n,
          φ (∑ r : Fin k, if (u r).val < w then (1 : ℝ) else 0) =
            ∏ r : Fin k, Real.exp (-t * ((if (u r).val < w then (1 : ℝ) else 0) - ν)) := by
        intro u
        dsimp [φ]
        rw [← Real.exp_sum]
        congr 1
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      simp_rw [hprod]
      have hfintype_prod : ∑ u : Fin k → Fin n,
          ∏ r : Fin k, Real.exp (-t * ((if (u r).val < w then (1 : ℝ) else 0) - ν)) =
            (∑ x : Fin n, Real.exp (-t * ((if x.val < w then (1 : ℝ) else 0) - ν))) ^ k := by
        rw [← Fintype.prod_sum (fun (_ : Fin k) (x : Fin n) ↦
          Real.exp (-t * ((if x.val < w then (1 : ℝ) else 0) - ν)))]
        simp
      rw [hfintype_prod, one_div, inv_mul_eq_div, ← div_pow]
      congr 1
      have hcard_lt : ((Finset.univ.filter fun x : Fin n ↦ x.val < w).card : ℝ) = (w : ℝ) := by
        have heq : (Finset.univ.filter fun x : Fin n ↦ x.val < w) =
            Finset.image (Fin.castLE hw) Finset.univ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, by ext; rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
        rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hw), Finset.card_fin]
      have hcard_ge : ((Finset.univ.filter fun x : Fin n ↦ ¬ x.val < w).card : ℝ) =
          (n : ℝ) - (w : ℝ) := by
        have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun x : Fin n ↦ x.val < w)
        have hcomp_real : ((Finset.univ.filter fun x : Fin n ↦ x.val < w).card : ℝ) +
            ((Finset.univ.filter fun x : Fin n ↦ ¬ x.val < w).card : ℝ) = (n : ℝ) := by
          simpa using congrArg (Nat.cast (R := ℝ)) hcomp
        linarith
      have hsum_x : ∑ x : Fin n, Real.exp (-t * ((if x.val < w then (1 : ℝ) else 0) - ν)) =
          ((n : ℝ) - (w : ℝ)) * Real.exp (t * ν) + (w : ℝ) * Real.exp (-t * (1 - ν)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n ↦ x.val < w)]
        have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ x.val < w),
            Real.exp (-t * ((if x.val < w then (1 : ℝ) else 0) - ν)) =
              (w : ℝ) * Real.exp (-t * (1 - ν)) := by
          trans (∑ _x ∈ Finset.univ.filter (fun x : Fin n ↦ x.val < w), Real.exp (-t * (1 - ν)))
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp [(Finset.mem_filter.mp hx).2]
          · rw [Finset.sum_const, nsmul_eq_mul, hcard_lt]
        have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x.val < w),
            Real.exp (-t * ((if x.val < w then (1 : ℝ) else 0) - ν)) =
              ((n : ℝ) - (w : ℝ)) * Real.exp (t * ν) := by
          trans (∑ _x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x.val < w), Real.exp (t * ν))
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hnx := (Finset.mem_filter.mp hx).2
            simp only [hnx, ↓reduceIte]
            congr 1
            ring
          · rw [Finset.sum_const, nsmul_eq_mul, hcard_ge]
        rw [h1, h2]
        ring
      rw [hsum_x]
      dsimp [ν]
      field_simp
    -- Apply Markov's inequality on the filtered set.
    have hmarkov : (((PW.filter fun I ↦ ((J ∩ I).card : ℝ) ≤ (ν - ε) * (k : ℝ)).card : ℝ) /
        (PW.card : ℝ)) * Real.exp (t * ε * (k : ℝ)) ≤
          (1 / (PW.card : ℝ)) * ∑ I ∈ PW, φ ((J ∩ I).card : ℝ) := by
      have hsub : ∑ I ∈ PW.filter (fun I ↦ ((J ∩ I).card : ℝ) ≤ (ν - ε) * (k : ℝ)),
          Real.exp (t * ε * (k : ℝ)) ≤ ∑ I ∈ PW, φ ((J ∩ I).card : ℝ) := by
        calc ∑ _I ∈ PW.filter (fun I ↦ ((J ∩ I).card : ℝ) ≤ (ν - ε) * (k : ℝ)),
              Real.exp (t * ε * (k : ℝ))
          _ ≤ ∑ I ∈ PW.filter (fun I ↦ ((J ∩ I).card : ℝ) ≤ (ν - ε) * (k : ℝ)),
                φ ((J ∩ I).card : ℝ) := by
              refine Finset.sum_le_sum fun I hI ↦ ?_
              have hle := (Finset.mem_filter.mp hI).2
              dsimp [φ]
              apply Real.exp_le_exp.mpr
              have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
              nlinarith
          _ ≤ ∑ I ∈ PW, φ ((J ∩ I).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun I _ _ ↦ by dsimp [φ]; positivity)
      rw [Finset.sum_const, nsmul_eq_mul] at hsub
      calc (((PW.filter fun I ↦ ((J ∩ I).card : ℝ) ≤ (ν - ε) * (k : ℝ)).card : ℝ) /
            (PW.card : ℝ)) * Real.exp (t * ε * (k : ℝ))
        _ = (1 / (PW.card : ℝ)) *
              (((PW.filter fun I ↦ ((J ∩ I).card : ℝ) ≤ (ν - ε) * (k : ℝ)).card : ℝ) *
                Real.exp (t * ε * (k : ℝ))) := by ring
        _ ≤ (1 / (PW.card : ℝ)) * ∑ I ∈ PW, φ ((J ∩ I).card : ℝ) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
    have hmgf_bound : ((1 - ν) * Real.exp (t * ν) + ν * Real.exp (-t * (1 - ν))) ^ k ≤
        Real.exp ((k : ℝ) * t ^ 2 / 8) := by
      calc ((1 - ν) * Real.exp (t * ν) + ν * Real.exp (-t * (1 - ν))) ^ k
        _ ≤ (Real.exp (t ^ 2 / 8)) ^ k :=
            pow_le_pow_left₀ (by positivity) (bernoulli_centered_mgf_le hν0 hν1 t) k
        _ = Real.exp ((k : ℝ) * t ^ 2 / 8) := by
            rw [← Real.exp_natCast_mul]
            congr 1
            ring
    have hcomb : (((PW.filter fun I ↦ ((J ∩ I).card : ℝ) ≤ (ν - ε) * (k : ℝ)).card : ℝ) /
        (PW.card : ℝ)) * Real.exp (t * ε * (k : ℝ)) ≤ Real.exp ((k : ℝ) * t ^ 2 / 8) :=
      hmarkov.trans (hdom.trans (hiid.symm ▸ hmgf_bound))
    have hexp_pos : 0 < Real.exp (t * ε * (k : ℝ)) := Real.exp_pos _
    rw [← mul_le_mul_iff_left₀ hexp_pos]
    refine hcomb.trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    dsimp [t]
    ring

/-- **Hypergeometric half-mean lower-tail bound**: for any `J : Finset (Fin n)` and `w ≤ n`,
writing `ν = (w : ℝ) / n`, the probability over a uniformly random `w`-subset `I ⊆ Fin n` that
`|J ∩ I| < ν |J| / 2` is at most `exp (-ν ^ 2 |J| / 2)`. -/
theorem card_powersetCard_inter_lt_half_mean_le_exp {n w : ℕ} (hw : w ≤ n)
    (J : Finset (Fin n)) :
    ((((Finset.univ : Finset (Fin n)).powersetCard w).filter
      fun I ↦ ((J ∩ I).card : ℝ) < ((w : ℝ) / n) * (J.card : ℝ) / 2).card : ℝ) /
      (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ) ≤
        Real.exp (-(((w : ℝ) / n) ^ 2 * (J.card : ℝ)) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hJ : J = ∅ := Finset.eq_empty_of_isEmpty J
    subst hJ
    simp
  · let ν : ℝ := (w : ℝ) / n
    have hν0 : 0 ≤ ν / 2 := by
      dsimp [ν]; positivity
    have hsub : ((Finset.univ : Finset (Fin n)).powersetCard w).filter
        (fun I ↦ ((J ∩ I).card : ℝ) < ν * (J.card : ℝ) / 2) ⊆
        ((Finset.univ : Finset (Fin n)).powersetCard w).filter
        (fun I ↦ ((J ∩ I).card : ℝ) ≤ (ν - ν / 2) * (J.card : ℝ)) := by
      intro I hI
      rw [Finset.mem_filter] at hI ⊢
      exact ⟨hI.1, by linarith⟩
    have hcard_le : ((((Finset.univ : Finset (Fin n)).powersetCard w).filter
        fun I ↦ ((J ∩ I).card : ℝ) < ν * (J.card : ℝ) / 2).card : ℝ) ≤
        ((((Finset.univ : Finset (Fin n)).powersetCard w).filter
        fun I ↦ ((J ∩ I).card : ℝ) ≤ (ν - ν / 2) * (J.card : ℝ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hdiv_le : ((((Finset.univ : Finset (Fin n)).powersetCard w).filter
        fun I ↦ ((J ∩ I).card : ℝ) < ν * (J.card : ℝ) / 2).card : ℝ) /
        (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ) ≤
        ((((Finset.univ : Finset (Fin n)).powersetCard w).filter
        fun I ↦ ((J ∩ I).card : ℝ) ≤ (ν - ν / 2) * (J.card : ℝ)).card : ℝ) /
        (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ) :=
      div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)
    refine hdiv_le.trans ((card_powersetCard_inter_le_sub_le_exp hn hw J hν0).trans_eq ?_)
    congr 1
    dsimp [ν]
    ring

-- Concrete sanity witness: for n = 4, w = 2, J = {0, 1}, the bound is non-vacuous and finite.
example :
    let J₀ : Finset (Fin 4) := {0, 1}
    ((((Finset.univ : Finset (Fin 4)).powersetCard 2).filter
      fun I ↦ ((J₀ ∩ I).card : ℝ) < ((2 : ℝ) / 4) * (J₀.card : ℝ) / 2).card : ℝ) /
      (((Finset.univ : Finset (Fin 4)).powersetCard 2).card : ℝ) ≤
        Real.exp (-(((2 : ℝ) / 4) ^ 2 * (J₀.card : ℝ)) / 2) :=
  card_powersetCard_inter_lt_half_mean_le_exp (n := 4) (w := 2) (by omega) {0, 1}

end PaperLib.ProbabilityTheory
