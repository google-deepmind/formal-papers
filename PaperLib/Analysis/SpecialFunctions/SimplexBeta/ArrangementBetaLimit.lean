/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SimplexBeta.ArrangementBetaDeriv

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Limit and Real Determinant Formula for Arrangement Beta Integrals

Using configuration constancy from `ArrangementBetaDeriv`, this module evaluates the normalized
$(n - 1) \times (n - 1)$ real chamber Beta determinant
$\det(B^{\mathbb{R}}(z, a)) / \Pi(z, a)$ for all $n \ge 2$, strictly increasing real
configurations $z_0 < \dots < z_{n-1}$, and exponents $a_k > 2$ under standard Lean axioms.
The proof proceeds by induction on $n$: freezing $z_0, \dots, z_{n-2}$ at $0, 1, \dots, n - 2$ and
sending $z_{n-1} = N + n \to \infty$ decouples the upper $(n - 2) \times (n - 2)$ block after
eliminating the $(n - 1)$-th column via the Stokes row-sum identity, while the final row reduces to
Euler's Beta integral via dominated convergence.

## Main declarations

* `Real.det_arrangementBetaEntry_div_pairProd_eq_gamma`: closed-form Gamma evaluation of
  $\det(B^{\mathbb{R}}(z, a)) / \Pi(z, a)$ for $n \ge 2$, `StrictMono z`, and $a_k > 2$.
* `Real.det_arrangementBetaEntry_eq`: unconditional evaluation of
  $\det(B^{\mathbb{R}}(z, a))$ for $n \ge 2$, `StrictMono z`, and $a_k > 2$.

## References

* Alexander Varchenko, *Determinant of $\mathbb F_p$-hypergeometric solutions under ample
  reduction*, arXiv:2010.11275 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory Set

namespace Real

/-! ### 1. Real Beta Integral and Base Case $n = 2$ -/

private lemma real_betaIntegral_eq_gamma {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ u in (0 : ℝ)..1, u ^ (p - 1) * (1 - u) ^ (q - 1) =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
  let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ ((p : ℂ) - 1) * (1 - (u : ℂ)) ^ ((q : ℂ) - 1)
  have hp_c : 0 < (p : ℂ).re := by simpa using hp
  have hq_c : 0 < (q : ℂ).re := by simpa using hq
  have hF_int : IntervalIntegrable F volume 0 1 := Complex.betaIntegral_convergent hp_c hq_c
  have hre_eq : ∫ u in (0 : ℝ)..1, (F u).re =
      ∫ u in (0 : ℝ)..1, u ^ (p - 1) * (1 - u) ^ (q - 1) := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu ↦ ?_
    dsimp only [F]
    simp only [← Complex.ofReal_one, ← Complex.ofReal_sub]
    rw [← Complex.ofReal_cpow hu.1.le, ← Complex.ofReal_cpow (sub_pos.mpr hu.2).le,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcomm : ∫ u in (0 : ℝ)..1, (F u).re = (∫ u in (0 : ℝ)..1, F u).re := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hF_int
  have hbeta : ∫ u in (0 : ℝ)..1, F u = Complex.betaIntegral (p : ℂ) (q : ℂ) := rfl
  have hgamma := Complex.betaIntegral_eq_Gamma_mul_div (p : ℂ) (q : ℂ) hp_c hq_c
  have hcast : Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ) / Complex.Gamma ((p : ℂ) + (q : ℂ)) =
      ((Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [← hre_eq, hcomm, hbeta, hgamma, hcast, Complex.ofReal_re]

private lemma det_arrangementBetaEntry_div_pairProd_two {z : Fin 2 → ℝ} (hz : StrictMono z)
    {a : Fin 2 → ℝ} (ha : ∀ k, 2 < a k) :
    (Matrix.of fun j l : Fin 1 ↦
        arrangementBetaEntry z a j ⟨l.val, by omega⟩).det / arrangementPairProd z a =
      (∏ k : Fin 2, Real.Gamma (a k + 1)) / Real.Gamma ((∑ k : Fin 2, a k) + 1) := by
  have ha1 : ∀ k, 1 < a k := fun k ↦ by linarith [ha k]
  have hα : ∀ k : Fin 2, -1 < ((a k : ℂ)).re := fun k ↦ by
    simp only [Complex.ofReal_re]
    linarith [ha k]
  have hdet_c := Complex.det_regArrangementBetaEntry_two hz hα 1 1
  simp only [Pi.one_apply] at hdet_c
  have hmat : (Matrix.of fun j l : Fin 1 ↦
        Complex.regArrangementBetaEntry z (fun k ↦ (a k : ℂ)) 1 1 j l.castSucc).det =
      ((Matrix.of fun j l : Fin 1 ↦
        arrangementBetaEntry z a j ⟨l.val, by omega⟩).det : ℂ) := by
    simp only [Matrix.det_unique, Matrix.of_apply, Fin.default_eq_zero, Fin.castSucc_zero]
    exact Complex.regArrangementBetaEntry_ofReal_eq hz ha1 0 0
  have hsum_pos : 0 < (∑ k : Fin 2, a k) + 1 := by
    rw [Fin.sum_univ_two]
    linarith [ha 0, ha 1]
  have hsum_re : 0 < ((∑ k : Fin 2, (a k : ℂ)) + 1).re := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re]
    exact hsum_pos
  have hsum_gam : Complex.reciprocalGamma ((∑ k : Fin 2, (a k : ℂ)) + 1) =
      ((Real.Gamma ((∑ k : Fin 2, a k) + 1) : ℝ) : ℂ)⁻¹ := by
    rw [Complex.reciprocalGamma_of_re_pos hsum_re, ← Complex.ofReal_sum, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.Gamma_ofReal]
  have hrhs_c : (∏ k : Fin 2, Complex.Gamma ((a k : ℂ) + 1)) *
        Complex.reciprocalGamma ((∑ k : Fin 2, (a k : ℂ)) + 1) *
        (∏ j : Fin 2, ∏ l ∈ Finset.univ.erase j,
          Complex.rayPowerBranch (a l : ℂ) 1 1 (z j - z l)) =
      (((∏ k : Fin 2, Real.Gamma (a k + 1)) / Real.Gamma ((∑ k : Fin 2, a k) + 1) *
        arrangementPairProd z a : ℝ) : ℂ) := by
    have hprod_c : (∏ k : Fin 2, Complex.Gamma ((a k : ℂ) + 1)) =
        ((∏ k : Fin 2, Real.Gamma (a k + 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal]
    rw [Complex.arrangementPairProd_ofReal_eq hz a, hsum_gam, hprod_c]
    push_cast
    ring
  rw [hmat, hrhs_c] at hdet_c
  have hdet_r := Complex.ofReal_injective hdet_c
  have hpair_ne : arrangementPairProd z a ≠ 0 := (arrangementPairProd_pos hz a).ne'
  rw [hdet_r, mul_div_cancel_right₀ _ hpair_ne]

/-! ### 2. Asymptotics for the Degeneration $z_{n-1} \to \infty$ -/

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {u : ℝ} (hu : 0 < u)
    (f : ι → ℝ) : (∏ k ∈ s, u ^ f k) = u ^ (∑ k ∈ s, f k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, Real.rpow_add hu]

private lemma tendsto_one_sub_div_rpow (c m : ℝ) (p : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ (1 - c / ((N : ℝ) + m + 3)) ^ p) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun N : ℕ ↦ c / ((N : ℝ) + m + 3)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
  have hsub : Filter.Tendsto (fun N : ℕ ↦ 1 - c / ((N : ℝ) + m + 3)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hsub
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ p) 1 :=
    Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)
  simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hsub

private lemma strictMono_snoc_nat_add (m N : ℕ) :
    StrictMono (Fin.snoc (fun k : Fin (m + 2) ↦ (k : ℝ)) ((N : ℝ) + m + 3)) := by
  let L : Fin (m + 2) → ℝ := fun k ↦ (k : ℝ)
  let R : ℝ := (N : ℝ) + m + 3
  intro j k hjk
  induction k using Fin.lastCases with
  | last =>
    obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hjk.ne
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hj_le : (j₀ : ℝ) ≤ m + 1 := by
      have : j₀.val ≤ m + 1 := by omega
      exact_mod_cast this
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  | cast k₀ =>
    have hjk_lt : j < k₀.castSucc := hjk
    have hj_ne : j ≠ Fin.last (m + 2) := (hjk_lt.trans (Fin.castSucc_lt_last k₀)).ne
    obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hj_ne
    simp only [Fin.snoc_castSucc]
    exact Nat.cast_lt.mpr (Fin.castSucc_lt_castSucc_iff.mp hjk_lt)

private lemma arrangementPairProd_snoc_eq (m : ℕ) (L : Fin (m + 2) → ℝ) {r : ℝ}
    (hr : ∀ k : Fin (m + 2), L k < r) (a : Fin (m + 3) → ℝ) :
    let a₀ : Fin (m + 2) → ℝ := fun k ↦ a k.castSucc
    let aLast : ℝ := a (Fin.last (m + 2))
    arrangementPairProd (Fin.snoc L r) a =
      arrangementPairProd L a₀ *
        (∏ j₀ : Fin (m + 2), (r - L j₀) ^ aLast) *
        (∏ l₀ : Fin (m + 2), (r - L l₀) ^ a₀ l₀) := by
  intro a₀ aLast
  let z : Fin (m + 3) → ℝ := Fin.snoc L r
  have hsnoc_cast : ∀ k : Fin (m + 2), z k.castSucc = L k :=
    Fin.snoc_castSucc (α := fun _ ↦ ℝ) r L
  have hsnoc_last : z (Fin.last (m + 2)) = r :=
    Fin.snoc_last (α := fun _ ↦ ℝ) r L
  change arrangementPairProd z a = _
  rw [arrangementPairProd_def, Fin.prod_univ_castSucc]
  have hcast : (∏ j₀ : Fin (m + 2), ∏ l ∈ Finset.univ.erase j₀.castSucc,
        |z j₀.castSucc - z l| ^ a l) =
      arrangementPairProd L a₀ * ∏ j₀ : Fin (m + 2), (r - L j₀) ^ aLast := by
    rw [arrangementPairProd_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j₀ _ ↦ ?_
    have hmem : Fin.last (m + 2) ∈ Finset.univ.erase j₀.castSucc :=
      Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last j₀).ne', Finset.mem_univ _⟩
    rw [← Finset.prod_erase_mul _ _ hmem, hsnoc_cast j₀, hsnoc_last,
      abs_of_neg (sub_neg.mpr (hr j₀)), neg_sub]
    congr 1
    refine (Finset.prod_bij (fun l _ ↦ l.castSucc)
      (fun l hl ↦ Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last l).ne,
        Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hl (Fin.castSucc_injective _ h),
          Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
      (fun l hl ↦ ?_) (fun l _ ↦ by simp only [hsnoc_cast, a₀])).symm
    rw [Finset.mem_erase, Finset.mem_erase] at hl
    obtain ⟨l₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hl.1
    exact ⟨l₀, Finset.mem_erase.mpr ⟨fun h ↦ hl.2.1 (congrArg Fin.castSucc h), Finset.mem_univ _⟩,
      rfl⟩
  have hlast : (∏ l ∈ Finset.univ.erase (Fin.last (m + 2)),
        |z (Fin.last (m + 2)) - z l| ^ a l) =
      ∏ l₀ : Fin (m + 2), (r - L l₀) ^ a₀ l₀ := by
    refine (Finset.prod_bij (fun l₀ _ ↦ l₀.castSucc)
      (fun l₀ _ ↦ Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last l₀).ne, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
      (fun l hl ↦ ?_) (fun l₀ _ ↦ ?_)).symm
    · obtain ⟨l₀, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase hl)
      exact ⟨l₀, Finset.mem_univ _, rfl⟩
    · simp only [hsnoc_last, hsnoc_cast, a₀]
      rw [abs_of_pos (sub_pos.mpr (hr l₀))]
  rw [hcast, hlast]

private lemma tendsto_pairProd_snoc_div (m : ℕ) (a : Fin (m + 3) → ℝ) :
    let L : Fin (m + 2) → ℝ := fun k ↦ (k : ℝ)
    let a₀ : Fin (m + 2) → ℝ := fun k ↦ a k.castSucc
    let aLast : ℝ := a (Fin.last (m + 2))
    let S : ℝ := ∑ k : Fin (m + 2), a₀ k
    let R : ℕ → ℝ := fun N ↦ (N : ℝ) + m + 3
    Filter.Tendsto
      (fun N : ℕ ↦ arrangementPairProd (Fin.snoc L (R N)) a /
        (R N) ^ ((m + 2 : ℝ) * aLast + S))
      Filter.atTop (nhds (arrangementPairProd L a₀)) := by
  intro L a₀ aLast S R
  have heq : ∀ N : ℕ,
      arrangementPairProd (Fin.snoc L (R N)) a / (R N) ^ ((m + 2 : ℝ) * aLast + S) =
        arrangementPairProd L a₀ *
          (∏ j₀ : Fin (m + 2), (1 - L j₀ / R N) ^ aLast) *
          (∏ l₀ : Fin (m + 2), (1 - L l₀ / R N) ^ a₀ l₀) := by
    intro N
    have hR_pos : 0 < R N := by
      dsimp only [R]
      positivity
    have hr : ∀ k : Fin (m + 2), L k < R N := fun k ↦ by
      have hk : (k : ℝ) ≤ m + 1 := by
        have : k.val ≤ m + 1 := by omega
        exact_mod_cast this
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      dsimp only [L, R]
      linarith
    have hsub_eq : ∀ (k : Fin (m + 2)) (p : ℝ),
        (R N - L k) ^ p = R N ^ p * (1 - L k / R N) ^ p := fun k p ↦ by
      have h1 : R N - L k = R N * (1 - L k / R N) := by field_simp [hR_pos.ne']
      have hnonneg : 0 ≤ 1 - L k / R N := by
        rw [sub_nonneg, div_le_one hR_pos]
        exact (hr k).le
      rw [h1, Real.mul_rpow hR_pos.le hnonneg]
    rw [arrangementPairProd_snoc_eq m L hr a]
    dsimp only
    simp_rw [hsub_eq, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hpow1 : (R N ^ aLast) ^ (m + 2) = R N ^ ((m + 2 : ℝ) * aLast) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
      congr 1
      norm_cast
      ring
    have hpow2 : (∏ l₀ : Fin (m + 2), R N ^ a₀ l₀) = R N ^ S :=
      prod_rpow_eq_rpow_sum Finset.univ hR_pos a₀
    rw [hpow1, hpow2]
    have hR_sum : R N ^ ((m + 2 : ℝ) * aLast + S) =
        R N ^ ((m + 2 : ℝ) * aLast) * R N ^ S := Real.rpow_add hR_pos _ _
    have hpow_ne : R N ^ ((m + 2 : ℝ) * aLast + S) ≠ 0 :=
      (Real.rpow_pos_of_pos hR_pos _).ne'
    rw [hR_sum] at hpow_ne ⊢
    field_simp [hpow_ne]
    dsimp only [a₀, aLast]
  simp_rw [heq]
  have hp1 : Filter.Tendsto (fun N : ℕ ↦ ∏ j₀ : Fin (m + 2), (1 - L j₀ / R N) ^ aLast)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_finsetProd Finset.univ fun j₀ _ ↦
      tendsto_one_sub_div_rpow (L j₀) (m : ℝ) aLast
  have hp2 : Filter.Tendsto (fun N : ℕ ↦ ∏ l₀ : Fin (m + 2), (1 - L l₀ / R N) ^ a₀ l₀)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_finsetProd Finset.univ fun l₀ _ ↦
      tendsto_one_sub_div_rpow (L l₀) (m : ℝ) (a₀ l₀)
  simpa using (tendsto_const_nhds.mul hp1).mul hp2

private lemma tendsto_row_castSucc_entry (m : ℕ) {a : Fin (m + 3) → ℝ} (ha : ∀ k, 2 < a k)
    (j₀ : Fin (m + 1)) (l₀ : Fin (m + 2)) :
    let L : Fin (m + 2) → ℝ := fun k ↦ (k : ℝ)
    let a₀ : Fin (m + 2) → ℝ := fun k ↦ a k.castSucc
    let aLast : ℝ := a (Fin.last (m + 2))
    let R : ℕ → ℝ := fun N ↦ (N : ℝ) + m + 3
    Filter.Tendsto
      (fun N : ℕ ↦ (R N)⁻¹ ^ aLast *
        arrangementBetaEntry (Fin.snoc L (R N)) a j₀.castSucc l₀.castSucc)
      Filter.atTop (nhds (arrangementBetaEntry L a₀ j₀ l₀)) := by
  intro L a₀ aLast R
  let zR : ℕ → Fin (m + 3) → ℝ := fun N ↦ Fin.snoc L (R N)
  let jL : Fin (m + 2) := ⟨j₀.val, by omega⟩
  let jR : Fin (m + 2) := ⟨j₀.val + 1, by omega⟩
  have ha0 : ∀ k, 0 < a k := fun k ↦ by linarith [ha k]
  have ha₀1 : ∀ k, 1 < a₀ k := fun k ↦ by linarith [ha k.castSucc]
  have hjLR : L jL ≤ L jR := by
    dsimp only [L, jL, jR]
    exact_mod_cast Nat.le_succ j₀.val
  have hrew : ∀ N : ℕ, (R N)⁻¹ ^ aLast *
        arrangementBetaEntry (zR N) a j₀.castSucc l₀.castSucc =
      a₀ l₀ * ∫ t in L jL..L jR,
        (arrangementMasterFn L a₀ t / (t - L l₀)) * (1 - t / R N) ^ aLast := by
    intro N
    have hR_pos : 0 < R N := by dsimp only [R]; positivity
    rw [arrangementBetaEntry_apply]
    have hsnoc_cast : ∀ k : Fin (m + 2), zR N k.castSucc = L k :=
      fun k ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) (R N) L k
    have hsnoc_last : zR N (Fin.last (m + 2)) = R N :=
      Fin.snoc_last (α := fun _ ↦ ℝ) (R N) L
    have hlim0 : zR N ⟨j₀.val, by omega⟩ = L jL := hsnoc_cast jL
    have hlim1 : zR N ⟨j₀.val + 1, by omega⟩ = L jR := hsnoc_cast jR
    have hl_eq : zR N l₀.castSucc = L l₀ := hsnoc_cast l₀
    change (R N)⁻¹ ^ aLast * (a₀ l₀ * ∫ t in zR N ⟨j₀.val, by omega⟩..zR N ⟨j₀.val + 1, by omega⟩,
      arrangementMasterFn (zR N) a t / (t - zR N l₀.castSucc)) = _
    rw [hlim0, hlim1, hl_eq, mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr_Ioo_of_le hjLR fun t ht ↦ ?_
    have ht_le : t ≤ m + 1 := by
      have hR_le : L jR ≤ m + 1 := by
        dsimp only [L, jR]; exact_mod_cast show j₀.val + 1 ≤ m + 1 by omega
      linarith [ht.2]
    have ht_lt_R : t < R N := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      dsimp only [R]; linarith
    rw [arrangementMasterFn_apply, Fin.prod_univ_castSucc, hsnoc_last]
    have hprod_L : (∏ k : Fin (m + 2), |t - zR N k.castSucc| ^ a k.castSucc) =
        arrangementMasterFn L a₀ t := by
      rw [arrangementMasterFn_apply]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [hsnoc_cast k]
    have hlast_fac : |t - R N| ^ aLast = (R N - t) ^ aLast := by
      rw [abs_of_neg (sub_neg.mpr ht_lt_R), neg_sub]
    have hscale : (R N)⁻¹ ^ aLast * (R N - t) ^ aLast = (1 - t / R N) ^ aLast := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hR_pos.le) (sub_pos.mpr ht_lt_R).le]
      congr 1
      field_simp [hR_pos.ne']
    rw [hprod_L, hlast_fac]
    calc
      (R N)⁻¹ ^ aLast * (arrangementMasterFn L a₀ t * (R N - t) ^ aLast / (t - L l₀))
        = (arrangementMasterFn L a₀ t / (t - L l₀)) * ((R N)⁻¹ ^ aLast * (R N - t) ^ aLast) := by
          ring
      _ = _ := by rw [hscale]
  dsimp only [zR] at hrew
  simp_rw [hrew]
  rw [arrangementBetaEntry_apply]
  change Filter.Tendsto _ Filter.atTop (nhds (a₀ l₀ * ∫ t in L jL..L jR,
    arrangementMasterFn L a₀ t / (t - L l₀)))
  refine Filter.Tendsto.const_mul (a₀ l₀) ?_
  let μ : Measure ℝ := volume.restrict (Set.Ioc (L jL) (L jR))
  let F : ℕ → ℝ → ℝ := fun N t ↦
    (arrangementMasterFn L a₀ t / (t - L l₀)) * (1 - t / R N) ^ aLast
  let f : ℝ → ℝ := fun t ↦ arrangementMasterFn L a₀ t / (t - L l₀)
  let bound : ℝ → ℝ := fun t ↦ ‖f t‖
  have hF_int_eq : ∀ N : ℕ, (∫ t in L jL..L jR, F N t) = ∫ t, F N t ∂μ := fun N ↦
    intervalIntegral.integral_of_le hjLR
  have hf_int_eq : (∫ t in L jL..L jR, f t) = ∫ t, f t ∂μ :=
    intervalIntegral.integral_of_le hjLR
  dsimp only [F, f] at hF_int_eq hf_int_eq
  simp_rw [hF_int_eq, hf_int_eq]
  have hf_cont : Continuous f := continuous_arrangementMasterFn_div L ha₀1 l₀
  have hbound_int : Integrable bound μ := hf_cont.continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self |>.norm
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F N) μ := fun N ↦ by
    have hcont : Continuous (F N) :=
      hf_cont.mul ((continuous_const.sub (continuous_id.div_const (R N))).rpow_const
        fun _ ↦ Or.inr (ha0 _).le)
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ N : ℕ, ∀ᵐ t ∂μ, ‖F N t‖ ≤ bound t := fun N ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_nonneg : 0 ≤ t := by
      have h0 : 0 ≤ L jL := by dsimp only [L]; positivity
      linarith [ht.1]
    have ht_le : t ≤ m + 1 := by
      have hR_le : L jR ≤ m + 1 := by
        dsimp only [L, jR]; exact_mod_cast show j₀.val + 1 ≤ m + 1 by omega
      linarith [ht.2]
    have hR_pos : 0 < R N := by dsimp only [R]; positivity
    have h1t_nonneg : 0 ≤ 1 - t / R N := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      rw [sub_nonneg, div_le_one hR_pos]
      dsimp only [R]; linarith
    have h1t_le : 1 - t / R N ≤ 1 := by
      have : 0 ≤ t / R N := div_nonneg ht_nonneg hR_pos.le
      linarith
    have hrpow_le : ‖(1 - t / R N) ^ aLast‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h1t_nonneg _)]
      exact Real.rpow_le_one h1t_nonneg h1t_le (ha0 _).le
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hrpow_le
  have h_lim : ∀ᵐ t ∂μ, Filter.Tendsto (fun N ↦ F N t) Filter.atTop (nhds (f t)) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hlim := tendsto_one_sub_div_rpow t (m : ℝ) aLast
    simpa only [mul_one] using tendsto_const_nhds.mul hlim
  exact MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas hbound_int
    h_bound h_lim

private lemma tendsto_row_last_entry (m : ℕ) {a : Fin (m + 3) → ℝ} (ha : ∀ k, 2 < a k)
    (l₀ : Fin (m + 2)) :
    let L : Fin (m + 2) → ℝ := fun k ↦ (k : ℝ)
    let a₀ : Fin (m + 2) → ℝ := fun k ↦ a k.castSucc
    let aLast : ℝ := a (Fin.last (m + 2))
    let S : ℝ := ∑ k : Fin (m + 2), a₀ k
    let R : ℕ → ℝ := fun N ↦ (N : ℝ) + m + 3
    Filter.Tendsto
      (fun N : ℕ ↦ (R N)⁻¹ ^ (S + aLast) *
        arrangementBetaEntry (Fin.snoc L (R N)) a (Fin.last (m + 1)) l₀.castSucc)
      Filter.atTop
      (nhds (a₀ l₀ * (Real.Gamma S * Real.Gamma (aLast + 1) / Real.Gamma (S + aLast + 1)))) := by
  intro L a₀ aLast S R
  let b : ℝ := L (Fin.last (m + 1))
  let c : ℕ → ℝ := fun N ↦ R N - b
  have hb_eq : b = (m : ℝ) + 1 := by
    dsimp only [b, L, Fin.last]
    push_cast
    ring
  have hc_ge : ∀ N : ℕ, 2 ≤ c N := fun N ↦ by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    dsimp only [c, R]; rw [hb_eq]; linarith
  have hc_pos : ∀ N : ℕ, 0 < c N := fun N ↦ by linarith [hc_ge N]
  have haLast0 : 0 < aLast := by linarith [ha (Fin.last (m + 2))]
  have ha0 : ∀ k : Fin (m + 2), 0 < a₀ k := fun k ↦ by linarith [ha k.castSucc]
  have ha1 : ∀ k : Fin (m + 2), 1 < a₀ k := fun k ↦ by linarith [ha k.castSucc]
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ ha0 k) ⟨0, Finset.mem_univ _⟩
  let g : ℕ → ℝ → ℝ := fun N u ↦
    (1 - u) ^ aLast * (u + (b - L l₀) / c N) ^ (a₀ l₀ - 1) *
      ∏ k₀ ∈ Finset.univ.erase l₀, (u + (b - L k₀) / c N) ^ a₀ k₀
  have hrew : ∀ N : ℕ,
      (R N)⁻¹ ^ (S + aLast) *
          arrangementBetaEntry (Fin.snoc L (R N)) a (Fin.last (m + 1)) l₀.castSucc =
        (c N / R N) ^ (S + aLast) * (a₀ l₀ * ∫ u in (0 : ℝ)..1, g N u) := by
    intro N
    have hR_pos : 0 < R N := by dsimp only [R]; positivity
    have hcN_pos : 0 < c N := hc_pos N
    rw [arrangementBetaEntry_apply]
    let z : Fin (m + 3) → ℝ := Fin.snoc L (R N)
    have hsnoc_cast : ∀ k : Fin (m + 2), z k.castSucc = L k :=
      Fin.snoc_castSucc (α := fun _ ↦ ℝ) (R N) L
    have hsnoc_last : z (Fin.last (m + 2)) = R N :=
      Fin.snoc_last (α := fun _ ↦ ℝ) (R N) L
    have hlim0 : z ⟨(Fin.last (m + 1)).val, by omega⟩ = L (Fin.last (m + 1)) :=
      hsnoc_cast (Fin.last (m + 1))
    have hlim1 : z ⟨(Fin.last (m + 1)).val + 1, by omega⟩ = R N := hsnoc_last
    have hl_eq : z l₀.castSucc = L l₀ := hsnoc_cast l₀
    change (R N)⁻¹ ^ (S + aLast) * (a₀ l₀ * ∫ t in z ⟨(Fin.last (m + 1)).val, by omega⟩..
        z ⟨(Fin.last (m + 1)).val + 1, by omega⟩,
      arrangementMasterFn z a t / (t - z l₀.castSucc)) = _
    rw [hlim0, hlim1, hl_eq]
    have hcomp := intervalIntegral.smul_integral_comp_add_mul
      (fun t : ℝ ↦ arrangementMasterFn (Fin.snoc L (R N)) a t / (t - L l₀))
      (c N) b (a := 0) (b := 1)
    have h0 : b + c N * 0 = b := by ring
    have h1 : b + c N * 1 = R N := by dsimp only [c]; ring
    rw [h0, h1, smul_eq_mul] at hcomp
    rw [← hcomp]
    have hint_eq : c N * ∫ u in (0 : ℝ)..1,
          arrangementMasterFn (Fin.snoc L (R N)) a (b + c N * u) / (b + c N * u - L l₀) =
        c N ^ (S + aLast) * ∫ u in (0 : ℝ)..1, g N u := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu ↦ ?_
      have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
      have hb_ge : ∀ k₀ : Fin (m + 2), 0 ≤ b - L k₀ := fun k₀ ↦ by
        dsimp only [b, L]; exact sub_nonneg.mpr (Nat.cast_le.mpr (Fin.is_le k₀))
      have hfac_pos : ∀ k₀ : Fin (m + 2), 0 < u + (b - L k₀) / c N := fun k₀ ↦ by
        have : 0 ≤ (b - L k₀) / c N := div_nonneg (hb_ge k₀) hcN_pos.le
        linarith [hu.1]
      have hfac_eq : ∀ k₀ : Fin (m + 2),
          b + c N * u - L k₀ = c N * (u + (b - L k₀) / c N) := fun k₀ ↦ by
        field_simp [hcN_pos.ne']; ring
      have hmaster : arrangementMasterFn z a (b + c N * u) =
          c N ^ (S + aLast) * (1 - u) ^ aLast *
            ∏ k₀ : Fin (m + 2), (u + (b - L k₀) / c N) ^ a₀ k₀ := by
        rw [arrangementMasterFn_apply, Fin.prod_univ_castSucc, hsnoc_last]
        have hprod_k : (∏ k₀ : Fin (m + 2),
              |b + c N * u - z k₀.castSucc| ^ a k₀.castSucc) =
            c N ^ S * ∏ k₀ : Fin (m + 2), (u + (b - L k₀) / c N) ^ a₀ k₀ := by
          have hterm : ∀ k₀ : Fin (m + 2),
              |b + c N * u - z k₀.castSucc| ^ a k₀.castSucc =
                c N ^ a₀ k₀ * (u + (b - L k₀) / c N) ^ a₀ k₀ := fun k₀ ↦ by
            rw [hsnoc_cast k₀, hfac_eq k₀, abs_of_pos (mul_pos hcN_pos (hfac_pos k₀)),
              Real.mul_rpow hcN_pos.le (hfac_pos k₀).le]
          simp_rw [hterm, Finset.prod_mul_distrib, prod_rpow_eq_rpow_sum Finset.univ hcN_pos a₀]
          rfl
        have hlast_fac : |b + c N * u - R N| ^ aLast = c N ^ aLast * (1 - u) ^ aLast := by
          have hsub : b + c N * u - R N = -(c N * (1 - u)) := by dsimp only [c]; ring
          rw [hsub, abs_neg, abs_of_pos (mul_pos hcN_pos h1u_pos),
            Real.mul_rpow hcN_pos.le h1u_pos.le]
        rw [hprod_k, hlast_fac, Real.rpow_add hcN_pos]
        ring
      have hpow_l : (u + (b - L l₀) / c N) ^ a₀ l₀ =
          (u + (b - L l₀) / c N) ^ (a₀ l₀ - 1) * (u + (b - L l₀) / c N) := by
        conv_lhs =>
          rw [show a₀ l₀ = (a₀ l₀ - 1) + 1 by ring, Real.rpow_add (hfac_pos l₀), Real.rpow_one]
      have hden_ne : u + (b - L l₀) / c N ≠ 0 := (hfac_pos l₀).ne'
      change c N * (arrangementMasterFn z a (b + c N * u) / (b + c N * u - L l₀)) = _
      rw [hmaster, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀), hfac_eq l₀,
        hpow_l]
      dsimp only [g]
      calc
        c N * (c N ^ (S + aLast) * (1 - u) ^ aLast *
            ((u + (b - L l₀) / c N) ^ (a₀ l₀ - 1) * (u + (b - L l₀) / c N) *
              ∏ x ∈ Finset.univ.erase l₀, (u + (b - L x) / c N) ^ a₀ x) /
            (c N * (u + (b - L l₀) / c N)))
          = (c N * (u + (b - L l₀) / c N)) *
              (c N ^ (S + aLast) * ((1 - u) ^ aLast * (u + (b - L l₀) / c N) ^ (a₀ l₀ - 1) *
                ∏ x ∈ Finset.univ.erase l₀, (u + (b - L x) / c N) ^ a₀ x)) /
              (c N * (u + (b - L l₀) / c N)) := by ring
        _ = c N ^ (S + aLast) * ((1 - u) ^ aLast * (u + (b - L l₀) / c N) ^ (a₀ l₀ - 1) *
              ∏ x ∈ Finset.univ.erase l₀, (u + (b - L x) / c N) ^ a₀ x) :=
            mul_div_cancel_left₀ _ (mul_ne_zero hcN_pos.ne' hden_ne)
    rw [hint_eq]
    have hinv : (R N)⁻¹ ^ (S + aLast) * c N ^ (S + aLast) = (c N / R N) ^ (S + aLast) := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hR_pos.le) hcN_pos.le, inv_mul_eq_div]
    calc
      (R N)⁻¹ ^ (S + aLast) * (a₀ l₀ * (c N ^ (S + aLast) * ∫ u in (0 : ℝ)..1, g N u))
        = ((R N)⁻¹ ^ (S + aLast) * c N ^ (S + aLast)) * (a₀ l₀ * ∫ u in (0 : ℝ)..1, g N u) := by
          ring
      _ = _ := by rw [hinv]
  simp_rw [hrew]
  have hcR_lim : Filter.Tendsto (fun N : ℕ ↦ (c N / R N) ^ (S + aLast)) Filter.atTop (nhds 1) := by
    have heq_cR : ∀ N : ℕ, (c N / R N) ^ (S + aLast) = (1 - b / R N) ^ (S + aLast) := by
      intro N
      have hR_pos : 0 < R N := by dsimp only [R]; positivity
      dsimp only [c]
      rw [sub_div, div_self hR_pos.ne']
    simp_rw [heq_cR]
    exact tendsto_one_sub_div_rpow b (m : ℝ) (S + aLast)
  have hint_lim : Filter.Tendsto (fun N : ℕ ↦ ∫ u in (0 : ℝ)..1, g N u) Filter.atTop
      (nhds (Real.Gamma S * Real.Gamma (aLast + 1) / Real.Gamma (S + aLast + 1))) := by
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    let f : ℝ → ℝ := fun u ↦ u ^ (S - 1) * (1 - u) ^ ((aLast + 1) - 1)
    let B : ℝ := (1 + ((m : ℝ) + 1) / 2) ^ (a₀ l₀ - 1) *
      ∏ k₀ ∈ Finset.univ.erase l₀, (1 + ((m : ℝ) + 1) / 2) ^ a₀ k₀
    have hg_eq : ∀ N : ℕ, (∫ u in (0 : ℝ)..1, g N u) = ∫ u, g N u ∂μ := fun N ↦
      intervalIntegral.integral_of_le zero_le_one
    have hf_eq : (∫ u in (0 : ℝ)..1, f u) =
        Real.Gamma S * Real.Gamma (aLast + 1) / Real.Gamma (S + aLast + 1) := by
      rw [add_assoc S aLast 1]
      simpa only [f] using real_betaIntegral_eq_gamma (p := S) (q := aLast + 1) hS_pos (by linarith)
    simp_rw [hg_eq, ← hf_eq, intervalIntegral.integral_of_le zero_le_one]
    have hg_meas : ∀ N : ℕ, AEStronglyMeasurable (g N) μ := fun N ↦ by
      have hcont : Continuous (g N) := by
        refine (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr haLast0.le).mul
          ((continuous_id.add continuous_const).rpow_const
            fun _ ↦ Or.inr (by linarith [ha1 l₀]))).mul ?_
        refine continuous_finsetProd _ fun k₀ _ ↦ ?_
        exact (continuous_id.add continuous_const).rpow_const fun _ ↦ Or.inr (ha0 k₀).le
      exact hcont.aestronglyMeasurable
    have hbound_int : Integrable (fun _ : ℝ ↦ B) μ :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have h_bound : ∀ N : ℕ, ∀ᵐ u ∂μ, ‖g N u‖ ≤ B := fun N ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h1u_nonneg : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      have h1u_le : 1 - u ≤ 1 := by linarith [hu.1]
      have hfac_bounds : ∀ k₀ : Fin (m + 2),
          0 ≤ u + (b - L k₀) / c N ∧ u + (b - L k₀) / c N ≤ 1 + ((m : ℝ) + 1) / 2 := by
        intro k₀
        have hb0 : 0 ≤ b - L k₀ := by
          dsimp only [b, L]; exact sub_nonneg.mpr (Nat.cast_le.mpr (Fin.is_le k₀))
        have hbm : b - L k₀ ≤ (m : ℝ) + 1 := by
          have : 0 ≤ L k₀ := by dsimp only [L]; positivity
          linarith [hb_eq]
        have hdiv_le : (b - L k₀) / c N ≤ ((m : ℝ) + 1) / 2 :=
          div_le_div₀ (by positivity) hbm (by norm_num) (hc_ge N)
        exact ⟨by linarith [hu.1, div_nonneg hb0 (hc_pos N).le], by linarith [hu.2]⟩
      have hg_nonneg : 0 ≤ g N u := by
        refine mul_nonneg (mul_nonneg (Real.rpow_nonneg h1u_nonneg _)
          (Real.rpow_nonneg (hfac_bounds l₀).1 _))
          (Finset.prod_nonneg fun k₀ _ ↦ Real.rpow_nonneg (hfac_bounds k₀).1 _)
      rw [Real.norm_of_nonneg hg_nonneg]
      dsimp only [g, B]
      have h1_le : (1 - u) ^ aLast ≤ 1 := Real.rpow_le_one h1u_nonneg h1u_le haLast0.le
      have hl_le : (u + (b - L l₀) / c N) ^ (a₀ l₀ - 1) ≤
          (1 + ((m : ℝ) + 1) / 2) ^ (a₀ l₀ - 1) :=
        Real.rpow_le_rpow (hfac_bounds l₀).1 (hfac_bounds l₀).2 (by linarith [ha1 l₀])
      have hp_le : (∏ k₀ ∈ Finset.univ.erase l₀, (u + (b - L k₀) / c N) ^ a₀ k₀) ≤
          ∏ k₀ ∈ Finset.univ.erase l₀, (1 + ((m : ℝ) + 1) / 2) ^ a₀ k₀ :=
        Finset.prod_le_prod₀ (fun k₀ _ ↦ Real.rpow_nonneg (hfac_bounds k₀).1 _) fun k₀ _ ↦
          Real.rpow_le_rpow (hfac_bounds k₀).1 (hfac_bounds k₀).2 (ha0 k₀).le
      calc
        (1 - u) ^ aLast * (u + (b - L l₀) / c N) ^ (a₀ l₀ - 1) *
            ∏ k₀ ∈ Finset.univ.erase l₀, (u + (b - L k₀) / c N) ^ a₀ k₀
          ≤ 1 * (1 + ((m : ℝ) + 1) / 2) ^ (a₀ l₀ - 1) *
              ∏ k₀ ∈ Finset.univ.erase l₀, (1 + ((m : ℝ) + 1) / 2) ^ a₀ k₀ :=
            mul_le_mul (mul_le_mul h1_le hl_le (Real.rpow_nonneg (hfac_bounds l₀).1 _) zero_le_one)
              hp_le (Finset.prod_nonneg fun k₀ _ ↦ Real.rpow_nonneg (hfac_bounds k₀).1 _)
              (mul_nonneg zero_le_one (by positivity))
        _ = B := by ring
    have h_lim : ∀ᵐ u ∂μ, Filter.Tendsto (fun N ↦ g N u) Filter.atTop (nhds (f u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_pos : 0 < u := hu.1
      have hfac_lim : ∀ (k₀ : Fin (m + 2)) (p : ℝ),
          Filter.Tendsto (fun N : ℕ ↦ (u + (b - L k₀) / c N) ^ p)
            Filter.atTop (nhds (u ^ p)) := by
        intro k₀ p
        have hdiv : Filter.Tendsto (fun N : ℕ ↦ (b - L k₀) / ((N : ℝ) + (2 : ℝ)))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hc_simp : ∀ N : ℕ, c N = (N : ℝ) + 2 := fun N ↦ by
          dsimp only [c, R]; rw [hb_eq]; ring
        simp_rw [hc_simp]
        have hadd := tendsto_const_nhds (x := u) |>.add hdiv
        rw [add_zero] at hadd
        exact (Real.continuousAt_rpow_const u p (Or.inl hu_pos.ne')).tendsto.comp hadd
      have hlim_g : Filter.Tendsto (fun N : ℕ ↦ g N u) Filter.atTop
          (nhds ((1 - u) ^ aLast * u ^ (a₀ l₀ - 1) *
            ∏ k₀ ∈ Finset.univ.erase l₀, u ^ a₀ k₀)) :=
        (tendsto_const_nhds.mul (hfac_lim l₀ (a₀ l₀ - 1))).mul
          (tendsto_finsetProd _ fun k₀ _ ↦ hfac_lim k₀ (a₀ k₀))
      have hf_eq_u : (1 - u) ^ aLast * u ^ (a₀ l₀ - 1) *
            ∏ k₀ ∈ Finset.univ.erase l₀, u ^ a₀ k₀ = f u := by
        rw [prod_rpow_eq_rpow_sum _ hu_pos a₀, mul_assoc, ← Real.rpow_add hu_pos]
        have hexp : (a₀ l₀ - 1) + ∑ k₀ ∈ Finset.univ.erase l₀, a₀ k₀ = S - 1 := by
          have hsum := Finset.add_sum_erase Finset.univ a₀ (Finset.mem_univ l₀)
          dsimp only [S]; linarith
        rw [hexp]
        dsimp only [f]
        rw [show (aLast + 1) - 1 = aLast by ring]
        ring
      rwa [hf_eq_u] at hlim_g
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B) hg_meas
      hbound_int h_bound h_lim
  simpa using hcR_lim.mul (hint_lim.const_mul (a₀ l₀))

/-! ### 3. Inductive Determinant Evaluation Under Standard Lean Axioms -/

private lemma det_updateCol_add_erase {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (M.updateCol (Fin.last m) (fun j ↦ ∑ l : Fin (m + 1), M j l)).det = M.det := by
  have hsplit : (fun j : Fin (m + 1) ↦ ∑ l : Fin (m + 1), M j l) =
      (fun j : Fin (m + 1) ↦ M j (Fin.last m)) +
        fun j : Fin (m + 1) ↦ ∑ l : Fin m, M j l.castSucc := by
    ext j
    rw [Fin.sum_univ_castSucc, add_comm]
    rfl
  rw [hsplit, Matrix.det_updateCol_add, Matrix.updateCol_eq_self]
  have hzero : (M.updateCol (Fin.last m) (fun j ↦ ∑ l : Fin m, M j l.castSucc)).det = 0 := by
    let coeff : Fin (m + 1) → ℝ := fun l ↦ if l = Fin.last m then 0 else 1
    have hsum : (fun j : Fin (m + 1) ↦ ∑ l : Fin m, M j l.castSucc) =
        fun j : Fin (m + 1) ↦ ∑ l : Fin (m + 1), coeff l • M j l := by
      ext j
      rw [Fin.sum_univ_castSucc]
      simp [coeff, Fin.castSucc_lt_last _ |>.ne]
    rw [hsum, Matrix.det_updateCol_sum]
    simp [coeff]
  rw [hzero, add_zero]

private lemma det_arrangementBetaEntry_div_pairProd_aux (m : ℕ) :
    ∀ {z : Fin (m + 2) → ℝ}, StrictMono z → ∀ {a : Fin (m + 2) → ℝ}, (∀ k, 2 < a k) →
      (Matrix.of fun j l : Fin (m + 1) ↦
          arrangementBetaEntry z a j ⟨l.val, by omega⟩).det / arrangementPairProd z a =
        (∏ k : Fin (m + 2), Real.Gamma (a k + 1)) / Real.Gamma ((∑ k : Fin (m + 2), a k) + 1) := by
  induction m with
  | zero =>
    intro z hz a ha
    exact det_arrangementBetaEntry_div_pairProd_two hz ha
  | succ m ih =>
    intro z hz a ha
    let L : Fin (m + 2) → ℝ := fun k ↦ (k : ℝ)
    let a₀ : Fin (m + 2) → ℝ := fun k ↦ a k.castSucc
    let aLast : ℝ := a (Fin.last (m + 2))
    let S : ℝ := ∑ k : Fin (m + 2), a₀ k
    let R : ℕ → ℝ := fun N ↦ (N : ℝ) + m + 3
    let zR : ℕ → Fin (m + 3) → ℝ := fun N ↦ Fin.snoc L (R N)
    have hL_mono : StrictMono L := fun i j hij ↦ Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    have ha₀ : ∀ k : Fin (m + 2), 2 < a₀ k := fun k ↦ ha k.castSucc
    have haLast0 : 0 < aLast := by linarith [ha (Fin.last (m + 2))]
    have ha₀1 : ∀ k : Fin (m + 2), 1 < a₀ k := fun k ↦ by linarith [ha₀ k]
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun k _ ↦ by linarith [ha₀ k]) ⟨0, Finset.mem_univ _⟩
    have hzR_mono : ∀ N : ℕ, StrictMono (zR N) := fun N ↦ strictMono_snoc_nat_add m N
    let Q : ℝ := (Matrix.of fun j l : Fin (m + 2) ↦
        arrangementBetaEntry z a j ⟨l.val, by omega⟩).det / arrangementPairProd z a
    have hQ_eq : ∀ N : ℕ,
        (Matrix.of fun j l : Fin (m + 2) ↦
            arrangementBetaEntry (zR N) a j ⟨l.val, by omega⟩).det /
            arrangementPairProd (zR N) a = Q := fun N ↦
      det_arrangementBetaEntry_div_pairProd_eq (hzR_mono N) hz ha
    let rowScale : ℕ → Fin (m + 2) → ℝ := fun N j ↦
      if j = Fin.last (m + 1) then (R N)⁻¹ ^ (S + aLast) else (R N)⁻¹ ^ aLast
    let M_scaled : ℕ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := fun N ↦
      Matrix.of fun j l ↦ rowScale N j * arrangementBetaEntry (zR N) a j l.castSucc
    have hM_det : ∀ N : ℕ, (M_scaled N).det =
        Q * (arrangementPairProd (zR N) a / (R N) ^ ((m + 2 : ℝ) * aLast + S)) := by
      intro N
      have hR_pos : 0 < R N := by dsimp only [R]; positivity
      let M₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
        Matrix.of fun j l ↦ arrangementBetaEntry (zR N) a j l.castSucc
      have hdiag : M_scaled N = Matrix.diagonal (rowScale N) * M₀ := by
        ext j l
        simp [M_scaled, M₀, Matrix.diagonal_mul]
      have hprod_row : (∏ j : Fin (m + 2), rowScale N j) =
          ((R N) ^ ((m + 2 : ℝ) * aLast + S))⁻¹ := by
        rw [Fin.prod_univ_castSucc]
        have hcast_part : (∏ j₀ : Fin (m + 1), rowScale N j₀.castSucc) =
            (R N)⁻¹ ^ ((m + 1 : ℝ) * aLast) := by
          have hterm : ∀ j₀ : Fin (m + 1), rowScale N j₀.castSucc = (R N)⁻¹ ^ aLast :=
            fun j₀ ↦ ite_eq_right (Fin.castSucc_lt_last j₀).ne
          simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hR_pos.le)]
          congr 1
          norm_cast
          ring
        have hlast_part : rowScale N (Fin.last (m + 1)) = (R N)⁻¹ ^ (S + aLast) := by
          simp [rowScale]
        rw [hcast_part, hlast_part, ← Real.rpow_add (inv_pos.mpr hR_pos), Real.inv_rpow hR_pos.le]
        congr 2
        ring
      rw [hdiag, Matrix.det_mul, Matrix.det_diagonal, hprod_row, ← hQ_eq N]
      have hpair_ne : arrangementPairProd (zR N) a ≠ 0 :=
        (arrangementPairProd_pos (hzR_mono N) a).ne'
      change _ * M₀.det = _
      have hM0_eq : M₀.det = (Matrix.of fun j l : Fin (m + 2) ↦
          arrangementBetaEntry (zR N) a j ⟨l.val, by omega⟩).det := rfl
      rw [hM0_eq]
      field_simp [hpair_ne]
    let beta_lim : ℝ := Real.Gamma S * Real.Gamma (aLast + 1) / Real.Gamma (S + aLast + 1)
    let L_mat : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
      Matrix.of fun j l ↦
        if h : j = Fin.last (m + 1) then a₀ l * beta_lim
        else arrangementBetaEntry L a₀
          ⟨j.val, by have := j.isLt; have : j.val ≠ m + 1 := fun e ↦ h (Fin.ext e); omega⟩ l
    have hlim_entries : ∀ j l : Fin (m + 2),
        Filter.Tendsto (fun N : ℕ ↦ M_scaled N j l) Filter.atTop (nhds (L_mat j l)) := by
      intro j l
      by_cases hj : j = Fin.last (m + 1)
      · subst hj
        simpa [M_scaled, rowScale, L_mat] using tendsto_row_last_entry m ha l
      · have hj_lt : j.val < m + 1 := by
          have := j.isLt; have : j.val ≠ m + 1 := fun e ↦ hj (Fin.ext e); omega
        let j₀ : Fin (m + 1) := ⟨j.val, hj_lt⟩
        have hj₀_eq : j = j₀.castSucc := Fin.ext rfl
        have hgoal : (fun N : ℕ ↦ M_scaled N j l) =
            fun N : ℕ ↦ (R N)⁻¹ ^ aLast *
              arrangementBetaEntry (Fin.snoc L (R N)) a j₀.castSucc l.castSucc := by
          funext N
          dsimp only [M_scaled, Matrix.of_apply, rowScale, zR]
          rw [ite_eq_right hj, ← hj₀_eq]
        have hlim_eq : L_mat j l = arrangementBetaEntry L a₀ j₀ l := by
          dsimp only [L_mat, Matrix.of_apply]
          split_ifs
          exact congrArg (fun x ↦ arrangementBetaEntry L a₀ x l) (Fin.ext rfl)
        rw [hgoal, hlim_eq]
        exact tendsto_row_castSucc_entry m ha j₀ l
    have hlim_M : Filter.Tendsto (fun N : ℕ ↦ (M_scaled N).det) Filter.atTop (nhds L_mat.det) := by
      simp_rw [Matrix.det_apply']
      refine tendsto_finsetSum Finset.univ fun σ _ ↦ ?_
      refine tendsto_const_nhds.mul (tendsto_finsetProd Finset.univ fun l _ ↦ ?_)
      exact hlim_entries (σ l) l
    have hlim_Q : Filter.Tendsto (fun N : ℕ ↦ (M_scaled N).det) Filter.atTop
        (nhds (Q * arrangementPairProd L a₀)) := by
      simp_rw [hM_det]
      exact tendsto_const_nhds.mul (tendsto_pairProd_snoc_div m a)
    have hdet_eq : Q * arrangementPairProd L a₀ = L_mat.det :=
      tendsto_nhds_unique hlim_Q hlim_M
    let L_mat' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
      L_mat.updateCol (Fin.last (m + 1)) (fun j ↦ ∑ l : Fin (m + 2), L_mat j l)
    have hL'_eq : L_mat.det = L_mat'.det := (det_updateCol_add_erase L_mat).symm
    have hL'_exp : L_mat'.det =
        (-1 : ℝ) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) *
          L_mat' (Fin.last (m + 1)) (Fin.last (m + 1)) *
          (L_mat'.submatrix Fin.castSucc Fin.castSucc).det := by
      rw [Matrix.det_succ_column L_mat' (Fin.last (m + 1)), Fin.sum_univ_castSucc]
      have htop : ∑ j₀ : Fin (m + 1),
          (-1 : ℝ) ^ ((j₀.castSucc : ℕ) + (Fin.last (m + 1) : ℕ)) *
            L_mat' j₀.castSucc (Fin.last (m + 1)) *
            (L_mat'.submatrix j₀.castSucc.succAbove (Fin.last (m + 1)).succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
        have hcol0 : L_mat' j₀.castSucc (Fin.last (m + 1)) = 0 := by
          have hj_ne : j₀.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last j₀).ne
          simp only [L_mat', Matrix.updateCol_self]
          have hzero : (∑ l : Fin (m + 2), L_mat j₀.castSucc l) =
              ∑ l : Fin (m + 2), arrangementBetaEntry L a₀ j₀ l := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            dsimp only [L_mat, Matrix.of_apply]
            split_ifs with h
            · exact absurd h hj_ne
            · exact congrArg (fun x ↦ arrangementBetaEntry L a₀ x l) (Fin.ext rfl)
          rw [hzero]
          exact sum_arrangementBetaEntry_eq_zero hL_mono ha₀1 j₀
        rw [hcol0, mul_zero, zero_mul]
      rw [htop, zero_add, Fin.succAbove_last]
    have hcorner : L_mat' (Fin.last (m + 1)) (Fin.last (m + 1)) =
        Real.Gamma (S + 1) * Real.Gamma (aLast + 1) / Real.Gamma (S + aLast + 1) := by
      simp only [L_mat', Matrix.updateCol_self, L_mat, Matrix.of_apply, dite_true,
        ← Finset.sum_mul]
      have hS_eq : (∑ x : Fin (m + 2), a₀ x) = S := rfl
      rw [hS_eq]
      dsimp only [beta_lim]
      have hgam_S : S * Real.Gamma S = Real.Gamma (S + 1) := (Real.Gamma_add_one hS_pos.ne').symm
      calc
        S * (Real.Gamma S * Real.Gamma (aLast + 1) / Real.Gamma (S + aLast + 1))
          = (S * Real.Gamma S) * Real.Gamma (aLast + 1) / Real.Gamma (S + aLast + 1) := by ring
        _ = Real.Gamma (S + 1) * Real.Gamma (aLast + 1) / Real.Gamma (S + aLast + 1) := by
            rw [hgam_S]
    have hminor : (L_mat'.submatrix Fin.castSucc Fin.castSucc).det =
        ((∏ k : Fin (m + 2), Real.Gamma (a₀ k + 1)) / Real.Gamma (S + 1)) *
          arrangementPairProd L a₀ := by
      have hsub : L_mat'.submatrix Fin.castSucc Fin.castSucc =
          Matrix.of fun j l : Fin (m + 1) ↦ arrangementBetaEntry L a₀ j ⟨l.val, by omega⟩ := by
        ext j l
        have hj_ne : j.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last j).ne
        have hl_ne : l.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last l).ne
        dsimp only [Matrix.submatrix_apply, L_mat', L_mat]
        rw [Matrix.updateCol_ne hl_ne]
        dsimp only [Matrix.of_apply]
        split_ifs with h
        · exact absurd h hj_ne
        · exact congrArg (fun x ↦ arrangementBetaEntry L a₀ x ⟨l.val, by omega⟩) (Fin.ext rfl)
      rw [hsub]
      have hih := ih hL_mono ha₀
      have hpair_ne : arrangementPairProd L a₀ ≠ 0 := (arrangementPairProd_pos hL_mono a₀).ne'
      rw [← hih]
      field_simp [hpair_ne]
    have hsign : (-1 : ℝ) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hL'_eq, hL'_exp, hsign, one_mul, hcorner, hminor] at hdet_eq
    have hgamS_ne : Real.Gamma (S + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpair_ne : arrangementPairProd L a₀ ≠ 0 := (arrangementPairProd_pos hL_mono a₀).ne'
    have hprod_gamma : (∏ k : Fin (m + 3), Real.Gamma (a k + 1)) =
        (∏ k : Fin (m + 2), Real.Gamma (a₀ k + 1)) * Real.Gamma (aLast + 1) := by
      rw [Fin.prod_univ_castSucc]
    have hsum_gamma : (∑ k : Fin (m + 3), a k) + 1 = S + aLast + 1 := by
      rw [Fin.sum_univ_castSucc]
    rw [hprod_gamma, hsum_gamma]
    have hcalc : Q * arrangementPairProd L a₀ =
        ((∏ k : Fin (m + 2), Real.Gamma (a₀ k + 1)) * Real.Gamma (aLast + 1) /
          Real.Gamma (S + aLast + 1)) * arrangementPairProd L a₀ := by
      rw [hdet_eq]
      field_simp [hgamS_ne]
    exact mul_right_cancel₀ hpair_ne hcalc

/-- **Normalized real arrangement Beta determinant formula**: for $n \ge 2$, any strictly
increasing configuration $z_0 < \dots < z_{n-1}$, and real exponents $a_k > 2$,
$\det(B^{\mathbb{R}}(z, a)) / \Pi(z, a) =
\left(\prod_{k=0}^{n-1} \Gamma(a_k + 1)\right) / \Gamma(\sum_{k=0}^{n-1} a_k + 1)$. -/
theorem det_arrangementBetaEntry_div_pairProd_eq_gamma {n : ℕ} (hn : 2 ≤ n)
    {z : Fin n → ℝ} (hz : StrictMono z) {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) :
    (Matrix.of fun j l : Fin (n - 1) ↦
        arrangementBetaEntry z a j ⟨l.val, by omega⟩).det /
        arrangementPairProd z a =
      (∏ k : Fin n, Real.Gamma (a k + 1)) / Real.Gamma ((∑ k : Fin n, a k) + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact det_arrangementBetaEntry_div_pairProd_aux m hz ha

/-- **Real arrangement Beta determinant formula**: for $n \ge 2$, any strictly increasing
configuration $z_0 < \dots < z_{n-1}$, and real exponents $a_k > 2$,
$\det(B^{\mathbb{R}}(z, a)) =
\frac{\prod_{k=0}^{n-1} \Gamma(a_k + 1)}{\Gamma(\sum_{k=0}^{n-1} a_k + 1)} \Pi(z, a)$. -/
theorem det_arrangementBetaEntry_eq {n : ℕ} (hn : 2 ≤ n)
    {z : Fin n → ℝ} (hz : StrictMono z) {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) :
    (Matrix.of fun j l : Fin (n - 1) ↦
        arrangementBetaEntry z a j ⟨l.val, by omega⟩).det =
      ((∏ k : Fin n, Real.Gamma (a k + 1)) / Real.Gamma ((∑ k : Fin n, a k) + 1)) *
        arrangementPairProd z a := by
  have hdiv := det_arrangementBetaEntry_div_pairProd_eq_gamma hn hz ha
  have hpair_ne : arrangementPairProd z a ≠ 0 := (arrangementPairProd_pos hz a).ne'
  exact (div_eq_iff hpair_ne).mp hdiv

end Real
end
