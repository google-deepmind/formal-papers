/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import Mathlib.Analysis.Complex.ExponentialBounds

import TauCeti.Probability.Moments.Azuma

/-!
# Finite-Horizon Markov Path Weights, Stopped Harmonics, and Maximal Hoeffding Tails

This module develops finite-horizon path weights, expectations, and probabilities for real
row-stochastic matrices on a finite state space `V`, together with truncated exit times,
stopped harmonic identities, geometric hitting-avoidance bounds, and maximal Azuma--Hoeffding
tail inequalities for stopped Markov observables.

## Main declarations

- `ProbabilityTheory.finitePathWeight`, `ProbabilityTheory.finitePathExpect`,
  `ProbabilityTheory.finitePathProb`: finite-horizon Markov path weights, expectations, and event
  probabilities, with nonnegativity, monotonicity, constant expectation, total mass, union bound,
  Markov's inequality (`ProbabilityTheory.finitePathProb_markov`), and initial/terminal one-step
  decompositions (`ProbabilityTheory.finitePathExpect_succ_cons`,
  `ProbabilityTheory.finitePathExpect_succ_snoc`).
- `ProbabilityTheory.stoppedPathIndex`, `ProbabilityTheory.prefixPath`,
  `ProbabilityTheory.stoppedValue`: truncated first exit index from a finite set `D`, prefix
  restriction, and stopped path observable.
- `ProbabilityTheory.finitePathExpect_stopped_of_isHarmonic`: optional-stopping expectation
  identity for functions harmonic on `D`.
- `ProbabilityTheory.finitePathProb_stay_in_sdiff_le`,
  `ProbabilityTheory.finitePathProb_stopped_sdiff_mem_le`,
  `ProbabilityTheory.finitePathProb_stopped_mem_le_of_disjoint`: geometric hitting-avoidance and
  stopped-exit bounds under a uniform step-hitting lower bound into `Γ`.
- `ProbabilityTheory.finitePathProb_exists_stopped_sub_ge_le`,
  `ProbabilityTheory.finitePathProb_exists_abs_stopped_sub_ge_le`: one-sided and two-sided maximal
  Azuma--Hoeffding tail bounds for stopped observables with bounded steps and bounded drift on `D`.
- Witnesses: `ProbabilityTheory.walk3Matrix`, `ProbabilityTheory.isStochasticMatrix_walk3Matrix`,
  `ProbabilityTheory.finitePathExpect_stopped_walk3Matrix`,
  `ProbabilityTheory.finitePathProb_stay_in_sdiff_walk3Matrix_le`,
  `ProbabilityTheory.finitePathProb_exists_abs_stopped_sub_ge_walk3Matrix_le`,
  `ProbabilityTheory.absorbingMidMatrix`, `ProbabilityTheory.absorbingMidMatrix_stay_in_sdiff_gt`,
  `ProbabilityTheory.flip2Matrix`, `ProbabilityTheory.flip2Matrix_stopped_mem_gt`.

## References

* Matthew Thorpe, Bao Wang, *Robust Certification for Laplace Learning on Geometric Graphs*,
  arXiv:2104.10837 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

private def snocEquiv (n : ℕ) (V : Type*) : (Fin n → V) × V ≃ (Fin (n + 1) → V) where
  toFun p := Fin.snoc p.1 p.2
  invFun q := (Fin.init q, q (Fin.last n))
  left_inv p := by ext <;> simp
  right_inv q := Fin.snoc_init_self q

/-! ### 1. Finite-horizon path weights, expectations, and probabilities -/

section FinitePath

variable {V : Type*}

/-- Row-stochasticity characterization on a finite state space via `Finset.univ` row sums. -/
theorem isStochasticMatrix_iff_finite [Fintype V] {P : V → V → ℝ} :
    Kernel.IsStochasticMatrix P ↔ (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y : V, P x y = 1 := by
  refine ⟨fun hP ↦ ⟨hP.nonneg, fun x ↦ ?_⟩, fun ⟨hnn, hsum⟩ ↦ ⟨hnn, fun x ↦ ?_⟩⟩
  · have h := hP.tsum_eq_one x
    rwa [tsum_fintype] at h
  · exact ⟨(hasSum_fintype _).summable, by rw [tsum_fintype]; exact hsum x⟩

/-- Path weight of a `(K + 1)`-tuple `ω` under matrix `P` started at `x₀`. -/
noncomputable def finitePathWeight [DecidableEq V] (P : V → V → ℝ) (K : ℕ) (x₀ : V)
    (ω : Fin (K + 1) → V) : ℝ :=
  (if ω 0 = x₀ then 1 else 0) * ∏ t : Fin K, P (ω t.castSucc) (ω t.succ)

theorem finitePathWeight_def [DecidableEq V] (P : V → V → ℝ) (K : ℕ) (x₀ : V) :
    finitePathWeight P K x₀ = fun ω ↦
      (if ω 0 = x₀ then 1 else 0) * ∏ t : Fin K, P (ω t.castSucc) (ω t.succ) := rfl

theorem finitePathWeight_apply [DecidableEq V] (P : V → V → ℝ) (K : ℕ) (x₀ : V)
    (ω : Fin (K + 1) → V) :
    finitePathWeight P K x₀ ω =
      (if ω 0 = x₀ then 1 else 0) * ∏ t : Fin K, P (ω t.castSucc) (ω t.succ) := rfl

@[simp, grind =]
theorem finitePathWeight_zero [DecidableEq V] (P : V → V → ℝ) (x₀ : V) (ω : Fin 1 → V) :
    finitePathWeight P 0 x₀ ω = if ω 0 = x₀ then 1 else 0 := by
  simp [finitePathWeight_apply]

/-- Path weights are nonnegative when all transition entries of `P` are nonnegative. -/
theorem finitePathWeight_nonneg [DecidableEq V] {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (K : ℕ) (x₀ : V) (ω : Fin (K + 1) → V) : 0 ≤ finitePathWeight P K x₀ ω := by
  rw [finitePathWeight_apply]
  refine mul_nonneg ?_ (Finset.prod_nonneg fun t _ ↦ hP _ _)
  split_ifs <;> norm_num

/-- Finite-horizon path expectation of `f` under transition matrix `P` started at `x₀`. -/
noncomputable def finitePathExpect [Fintype V] [DecidableEq V] (P : V → V → ℝ) (K : ℕ)
    (x₀ : V) (f : (Fin (K + 1) → V) → ℝ) : ℝ :=
  ∑ ω : Fin (K + 1) → V, finitePathWeight P K x₀ ω * f ω

theorem finitePathExpect_def [Fintype V] [DecidableEq V] (P : V → V → ℝ) (K : ℕ) (x₀ : V) :
    finitePathExpect P K x₀ = fun f ↦
      ∑ ω : Fin (K + 1) → V, finitePathWeight P K x₀ ω * f ω := rfl

theorem finitePathExpect_apply [Fintype V] [DecidableEq V] (P : V → V → ℝ) (K : ℕ) (x₀ : V)
    (f : (Fin (K + 1) → V) → ℝ) :
    finitePathExpect P K x₀ f =
      ∑ ω : Fin (K + 1) → V, finitePathWeight P K x₀ ω * f ω := rfl

/-- Finite-horizon path probability of an event `S` under transition matrix `P` started at `x₀`. -/
noncomputable def finitePathProb [Fintype V] [DecidableEq V] (P : V → V → ℝ) (K : ℕ) (x₀ : V)
    (S : Set (Fin (K + 1) → V)) : ℝ :=
  finitePathExpect P K x₀ (fun ω ↦ by classical exact if ω ∈ S then 1 else 0)

theorem finitePathProb_def [Fintype V] [DecidableEq V] (P : V → V → ℝ) (K : ℕ) (x₀ : V) :
    finitePathProb P K x₀ = fun S ↦
      finitePathExpect P K x₀ (fun ω ↦ by classical exact if ω ∈ S then 1 else 0) := rfl

theorem finitePathProb_apply [Fintype V] [DecidableEq V] (P : V → V → ℝ) (K : ℕ) (x₀ : V)
    (S : Set (Fin (K + 1) → V)) :
    finitePathProb P K x₀ S =
      finitePathExpect P K x₀ (fun ω ↦ by classical exact if ω ∈ S then 1 else 0) := rfl

section FiniteExpectAPI

variable [Fintype V] [DecidableEq V]

theorem finitePathExpect_congr {P : V → V → ℝ} {K : ℕ} {x₀ : V}
    {f g : (Fin (K + 1) → V) → ℝ} (h : ∀ ω, f ω = g ω) :
    finitePathExpect P K x₀ f = finitePathExpect P K x₀ g :=
  Finset.sum_congr rfl fun ω _ ↦ by rw [h ω]

theorem finitePathExpect_add (P : V → V → ℝ) (K : ℕ) (x₀ : V)
    (f g : (Fin (K + 1) → V) → ℝ) :
    finitePathExpect P K x₀ (fun ω ↦ f ω + g ω) =
      finitePathExpect P K x₀ f + finitePathExpect P K x₀ g := by
  simp [finitePathExpect_apply, mul_add, Finset.sum_add_distrib]

theorem finitePathExpect_sub (P : V → V → ℝ) (K : ℕ) (x₀ : V)
    (f g : (Fin (K + 1) → V) → ℝ) :
    finitePathExpect P K x₀ (fun ω ↦ f ω - g ω) =
      finitePathExpect P K x₀ f - finitePathExpect P K x₀ g := by
  simp [finitePathExpect_apply, mul_sub, Finset.sum_sub_distrib]

theorem finitePathExpect_const_mul (P : V → V → ℝ) (K : ℕ) (x₀ : V) (c : ℝ)
    (f : (Fin (K + 1) → V) → ℝ) :
    finitePathExpect P K x₀ (fun ω ↦ c * f ω) = c * finitePathExpect P K x₀ f := by
  simp only [finitePathExpect_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

@[simp]
theorem finitePathExpect_zero_horizon (P : V → V → ℝ) (x₀ : V) (f : (Fin 1 → V) → ℝ) :
    finitePathExpect P 0 x₀ f = f (fun _ ↦ x₀) := by
  rw [finitePathExpect_apply]
  rw [Finset.sum_eq_single (fun _ ↦ x₀)]
  · simp
  · intro ω _ hne
    have h0 : ω 0 ≠ x₀ := fun h ↦ hne (funext fun i ↦ by rw [Fin.eq_zero i, h])
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Finite-horizon expectations preserve nonnegativity. -/
theorem finitePathExpect_nonneg {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) (x₀ : V)
    {f : (Fin (K + 1) → V) → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ finitePathExpect P K x₀ f :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg (finitePathWeight_nonneg hP K x₀ ω) (hf ω)

/-- Finite-horizon expectations are monotone. -/
theorem finitePathExpect_mono {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) (x₀ : V)
    {f g : (Fin (K + 1) → V) → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    finitePathExpect P K x₀ f ≤ finitePathExpect P K x₀ g :=
  Finset.sum_le_sum fun ω _ ↦
    mul_le_mul_of_nonneg_left (hfg ω) (finitePathWeight_nonneg hP K x₀ ω)

/-- Initial-step (`Fin.cons`) decomposition of finite-horizon path expectations. -/
theorem finitePathExpect_succ_cons (P : V → V → ℝ) (K : ℕ) (x₀ : V)
    (f : (Fin (K + 2) → V) → ℝ) :
    finitePathExpect P (K + 1) x₀ f =
      ∑ x₁ : V, P x₀ x₁ * finitePathExpect P K x₁ (fun ω' ↦ f (Fin.cons x₀ ω')) := by
  rw [finitePathExpect_apply]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (K + 2) ↦ V))
    (fun p ↦ finitePathWeight P (K + 1) x₀ (Fin.cons p.1 p.2) * f (Fin.cons p.1 p.2))
    (fun ω ↦ finitePathWeight P (K + 1) x₀ ω * f ω)
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  have h0 : ∀ y₀ : V,
      ∑ ω' : Fin (K + 1) → V,
        finitePathWeight P (K + 1) x₀ (Fin.cons y₀ ω') * f (Fin.cons y₀ ω') =
      if y₀ = x₀ then
        ∑ ω' : Fin (K + 1) → V,
          P x₀ (ω' 0) * (∏ t : Fin K, P (ω' t.castSucc) (ω' t.succ)) * f (Fin.cons x₀ ω')
      else 0 := by
    intro y₀
    split_ifs with hy
    · subst hy
      refine Finset.sum_congr rfl fun ω' _ ↦ ?_
      rw [finitePathWeight_apply, Fin.cons_zero]
      simp [Fin.prod_univ_succ, Fin.cons_succ]
    · refine Finset.sum_eq_zero fun ω' _ ↦ ?_
      rw [finitePathWeight_apply, Fin.cons_zero]
      simp [hy]
  simp only [h0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [finitePathExpect_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  have hsingle :
      ∑ x₁ : V, P x₀ x₁ * (finitePathWeight P K x₁ ω' * f (Fin.cons x₀ ω')) =
        P x₀ (ω' 0) * (∏ t : Fin K, P (ω' t.castSucc) (ω' t.succ)) * f (Fin.cons x₀ ω') := by
    rw [Finset.sum_eq_single (ω' 0)]
    · rw [finitePathWeight_apply]; simp; ring
    · intro x₁ _ hx₁
      rw [finitePathWeight_apply]; simp [Ne.symm hx₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hsingle.symm

/-- Terminal-step (`Fin.snoc`) decomposition of finite-horizon path expectations. -/
theorem finitePathExpect_succ_snoc (P : V → V → ℝ) (K : ℕ) (x₀ : V)
    (f : (Fin (K + 2) → V) → ℝ) :
    finitePathExpect P (K + 1) x₀ f =
      ∑ ω' : Fin (K + 1) → V, finitePathWeight P K x₀ ω' *
        (∑ y : V, P (ω' (Fin.last K)) y * f (Fin.snoc ω' y)) := by
  rw [finitePathExpect_apply]
  rw [← Fintype.sum_equiv (snocEquiv (K + 1) V)
    (fun p ↦ finitePathWeight P (K + 1) x₀ (Fin.snoc p.1 p.2) * f (Fin.snoc p.1 p.2))
    (fun ω ↦ finitePathWeight P (K + 1) x₀ ω * f ω)
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hw : finitePathWeight P (K + 1) x₀ (Fin.snoc ω' y) =
      finitePathWeight P K x₀ ω' * P (ω' (Fin.last K)) y := by
    rw [finitePathWeight_apply, finitePathWeight_apply, Fin.snoc_apply_zero,
      Fin.prod_univ_castSucc]
    have hprod :
        ∏ x : Fin K, P (Fin.snoc (α := fun _ ↦ V) ω' y x.castSucc.castSucc)
          (Fin.snoc (α := fun _ ↦ V) ω' y x.castSucc.succ) =
          ∏ t : Fin K, P (ω' t.castSucc) (ω' t.succ) := by
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
    rw [hprod, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    ring
  rw [hw]; ring

/-- Constant observables have expectation equal to the constant under row sums `1`. -/
theorem finitePathExpect_const_of_row_sum {P : V → V → ℝ} (hsum : ∀ x, ∑ y : V, P x y = 1)
    (K : ℕ) (x₀ : V) (c : ℝ) : finitePathExpect P K x₀ (fun _ ↦ c) = c := by
  induction K generalizing x₀ with
  | zero => simp
  | succ K ih =>
    rw [finitePathExpect_succ_snoc]
    have hinner : ∀ ω' : Fin (K + 1) → V, ∑ y : V, P (ω' (Fin.last K)) y * c = c := fun ω' ↦ by
      rw [← Finset.sum_mul, hsum, one_mul]
    simp_rw [hinner]
    exact ih x₀

/-- Total path weight equals `1` whenever every row of `P` sums to `1`. -/
theorem sum_finitePathWeight_eq_one_of_row_sum {P : V → V → ℝ}
    (hsum : ∀ x, ∑ y : V, P x y = 1) (K : ℕ) (x₀ : V) :
    ∑ ω : Fin (K + 1) → V, finitePathWeight P K x₀ ω = 1 := by
  have hexp : ∑ ω : Fin (K + 1) → V, finitePathWeight P K x₀ ω =
      finitePathExpect P K x₀ (fun _ ↦ 1) := by
    simp [finitePathExpect_apply]
  rw [hexp]
  exact finitePathExpect_const_of_row_sum hsum K x₀ 1

/-- Total path weight equals `1` for any row-stochastic matrix in `Kernel.IsStochasticMatrix`. -/
theorem sum_finitePathWeight_eq_one {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (K : ℕ) (x₀ : V) :
    ∑ ω : Fin (K + 1) → V, finitePathWeight P K x₀ ω = 1 :=
  sum_finitePathWeight_eq_one_of_row_sum (isStochasticMatrix_iff_finite.mp hP).2 K x₀

/-- Total path weight equals `1` under standalone finite row-stochasticity. -/
theorem sum_finitePathWeight_eq_one_of_stochastic {P : V → V → ℝ}
    (hP : (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y : V, P x y = 1) (K : ℕ) (x₀ : V) :
    ∑ ω : Fin (K + 1) → V, finitePathWeight P K x₀ ω = 1 :=
  sum_finitePathWeight_eq_one_of_row_sum hP.2 K x₀

/-- Constant observables have expectation equal to the constant under
`Kernel.IsStochasticMatrix`. -/
theorem finitePathExpect_const {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P) (K : ℕ)
    (x₀ : V) (c : ℝ) : finitePathExpect P K x₀ (fun _ ↦ c) = c :=
  finitePathExpect_const_of_row_sum (isStochasticMatrix_iff_finite.mp hP).2 K x₀ c

theorem finitePathProb_eq_expect_ite (P : V → V → ℝ) (K : ℕ) (x₀ : V)
    (p : (Fin (K + 1) → V) → Prop) [DecidablePred p] :
    finitePathProb P K x₀ {ω | p ω} =
      finitePathExpect P K x₀ (fun ω ↦ if p ω then 1 else 0) := by
  rw [finitePathProb_apply]
  refine finitePathExpect_congr fun ω ↦ ?_
  by_cases h : p ω <;> simp [h]

/-- Finite-horizon path probabilities are nonnegative. -/
theorem finitePathProb_nonneg {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) (x₀ : V)
    (S : Set (Fin (K + 1) → V)) : 0 ≤ finitePathProb P K x₀ S :=
  finitePathExpect_nonneg hP K x₀ fun _ ↦ by split_ifs <;> norm_num

/-- Finite-horizon path probabilities are at most `1` for row-stochastic matrices. -/
theorem finitePathProb_le_one {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P) (K : ℕ)
    (x₀ : V) (S : Set (Fin (K + 1) → V)) : finitePathProb P K x₀ S ≤ 1 := by
  rw [finitePathProb_apply]
  calc finitePathExpect P K x₀ (fun ω ↦ by classical exact if ω ∈ S then 1 else 0)
      ≤ finitePathExpect P K x₀ (fun _ ↦ 1) :=
        finitePathExpect_mono hP.nonneg K x₀ fun _ ↦ by split_ifs <;> norm_num
    _ = 1 := finitePathExpect_const hP K x₀ 1

/-- Finite-horizon path probabilities are monotone under event inclusion. -/
theorem finitePathProb_mono {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) (x₀ : V)
    {S T : Set (Fin (K + 1) → V)} (hST : S ⊆ T) :
    finitePathProb P K x₀ S ≤ finitePathProb P K x₀ T := by
  rw [finitePathProb_apply, finitePathProb_apply]
  refine finitePathExpect_mono hP K x₀ fun ω ↦ ?_
  by_cases hS : ω ∈ S
  · have hT : ω ∈ T := hST hS
    simp [hS, hT]
  · simp only [hS, ↓reduceIte]
    split_ifs <;> norm_num

/-- Finite-horizon union bound. -/
theorem finitePathProb_union_le {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) (x₀ : V)
    (S T : Set (Fin (K + 1) → V)) :
    finitePathProb P K x₀ (S ∪ T) ≤ finitePathProb P K x₀ S + finitePathProb P K x₀ T := by
  rw [finitePathProb_apply, finitePathProb_apply, finitePathProb_apply, ← finitePathExpect_add]
  refine finitePathExpect_mono hP K x₀ fun ω ↦ ?_
  by_cases hS : ω ∈ S <;> by_cases hT : ω ∈ T <;> simp [hS, hT]

/-- Finite-horizon Markov's inequality for nonnegative observables `f`. -/
theorem finitePathProb_markov {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) (x₀ : V)
    {f : (Fin (K + 1) → V) → ℝ} (hf : ∀ ω, 0 ≤ f ω) (δ : ℝ) :
    δ * finitePathProb P K x₀ {ω | δ ≤ f ω} ≤ finitePathExpect P K x₀ f := by
  rw [finitePathProb_apply, ← finitePathExpect_const_mul]
  refine finitePathExpect_mono hP K x₀ fun ω ↦ ?_
  by_cases h : δ ≤ f ω
  · simp [h]
  · simp [h, hf ω]

theorem finitePathProb_eq_zero_of_zero_ne {P : V → V → ℝ} (K : ℕ) (x₀ : V)
    {S : Set (Fin (K + 1) → V)} (hS : ∀ ω ∈ S, ω 0 ≠ x₀) :
    finitePathProb P K x₀ S = 0 := by
  rw [finitePathProb_apply, finitePathExpect_apply]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  by_cases hω : ω ∈ S
  · simp [finitePathWeight_apply, hS ω hω]
  · simp [hω]

end FiniteExpectAPI

end FinitePath

/-! ### 2. Stopped path index, prefix restriction, and harmonic stopped identity -/

section StoppedHarmonic

variable {V : Type*}

/-- First time index at which a `(K + 1)`-step path exits `D`, truncated at `Fin.last K`. -/
def stoppedPathIndex [DecidableEq V] (D : Finset V) :
    ∀ {K : ℕ}, (Fin (K + 1) → V) → Fin (K + 1)
  | 0, _ => 0
  | _ + 1, ω => if ω 0 ∈ D then (stoppedPathIndex D (fun t ↦ ω t.succ)).succ else 0

@[simp, grind =]
theorem stoppedPathIndex_zero [DecidableEq V] (D : Finset V) (ω : Fin 1 → V) :
    stoppedPathIndex D ω = 0 := rfl

@[simp, grind =]
theorem stoppedPathIndex_succ [DecidableEq V] (D : Finset V) {K : ℕ} (ω : Fin (K + 2) → V) :
    stoppedPathIndex D ω =
      if ω 0 ∈ D then (stoppedPathIndex D (fun t ↦ ω t.succ)).succ else 0 := rfl

/-- Evaluation of `stoppedPathIndex` on a `Fin.cons` path. -/
theorem stoppedPathIndex_cons [DecidableEq V] (D : Finset V) {K : ℕ} (x : V)
    (ω : Fin (K + 1) → V) :
    stoppedPathIndex D (Fin.cons x ω) =
      if x ∈ D then (stoppedPathIndex D ω).succ else 0 := by
  rw [stoppedPathIndex_succ, Fin.cons_zero]
  simp_rw [Fin.cons_succ]

/-- Every coordinate strictly before `stoppedPathIndex D ω` lies in `D`. -/
theorem stoppedPathIndex_lt_mem [DecidableEq V] (D : Finset V) {K : ℕ} (ω : Fin (K + 1) → V)
    {s : Fin (K + 1)} (hs : s < stoppedPathIndex D ω) : ω s ∈ D := by
  induction K with
  | zero => exact absurd hs (Fin.not_lt_zero _)
  | succ K ih =>
    rw [stoppedPathIndex_succ] at hs
    split_ifs at hs with h0
    · cases s using Fin.cases with
      | zero => exact h0
      | succ t =>
        exact ih (fun i ↦ ω i.succ) (Fin.succ_lt_succ_iff.mp hs)
    · exact absurd hs (Fin.not_lt_zero _)

/-- Either `stoppedPathIndex D ω = Fin.last K` or the stopped state lies outside `D`. -/
theorem stoppedPathIndex_eq_last_or_notMem [DecidableEq V] (D : Finset V) {K : ℕ}
    (ω : Fin (K + 1) → V) :
    stoppedPathIndex D ω = Fin.last K ∨ ω (stoppedPathIndex D ω) ∉ D := by
  induction K with
  | zero =>
    left
    exact Fin.ext (by simp [Fin.eq_zero])
  | succ K ih =>
    rw [stoppedPathIndex_succ]
    by_cases h0 : ω 0 ∈ D
    · simp only [h0, ↓reduceIte]
      rcases ih (fun t ↦ ω t.succ) with hlast | hnot
      · left; rw [hlast, Fin.succ_last]
      · right; exact hnot
    · right; simp [h0]

/-- If the path leaves `D` at some time, then its state at `stoppedPathIndex D ω` lies
outside `D`. -/
theorem stoppedPathIndex_notMem [DecidableEq V] (D : Finset V) {K : ℕ} (ω : Fin (K + 1) → V)
    (h : ∃ t : Fin (K + 1), ω t ∉ D) : ω (stoppedPathIndex D ω) ∉ D := by
  rcases stoppedPathIndex_eq_last_or_notMem D ω with hlast | hnot
  · obtain ⟨t, ht⟩ := h
    rcases lt_or_eq_of_le (Fin.le_last t) with hlt | heq
    · exact absurd (stoppedPathIndex_lt_mem D ω (hlast ▸ hlt)) ht
    · rwa [hlast, ← heq]
  · exact hnot

/-- `stoppedPathIndex D ω` precedes any index `t` where `ω t ∉ D`. -/
theorem stoppedPathIndex_le_of_notMem [DecidableEq V] (D : Finset V) {K : ℕ}
    (ω : Fin (K + 1) → V) {t : Fin (K + 1)} (ht : ω t ∉ D) : stoppedPathIndex D ω ≤ t := by
  by_contra hlt
  exact ht (stoppedPathIndex_lt_mem D ω (not_le.mp hlt))

/-- `stoppedPathIndex D ω = Fin.last K` iff all coordinates strictly before `K` belong to `D`. -/
theorem stoppedPathIndex_eq_last_iff [DecidableEq V] (D : Finset V) {K : ℕ}
    (ω : Fin (K + 1) → V) :
    stoppedPathIndex D ω = Fin.last K ↔ ∀ s : Fin K, ω s.castSucc ∈ D := by
  refine ⟨fun hlast s ↦ stoppedPathIndex_lt_mem D ω (hlast ▸ Fin.castSucc_lt_last s), fun h ↦ ?_⟩
  by_contra hne
  have hnot : ω (stoppedPathIndex D ω) ∉ D :=
    (stoppedPathIndex_eq_last_or_notMem D ω).resolve_left hne
  let s : Fin K := ⟨(stoppedPathIndex D ω).val, Fin.val_lt_last hne⟩
  have hs : s.castSucc = stoppedPathIndex D ω := Fin.ext rfl
  exact hnot (hs ▸ h s)

theorem stoppedPathIndex_snoc_of_notMem [DecidableEq V] (D : Finset V) {K : ℕ}
    (ω : Fin (K + 1) → V) (y : V) (hnot : ω (stoppedPathIndex D ω) ∉ D) :
    stoppedPathIndex D (Fin.snoc ω y) = (stoppedPathIndex D ω).castSucc := by
  let τ : Fin (K + 1) := stoppedPathIndex D ω
  let τ' : Fin (K + 2) := stoppedPathIndex D (Fin.snoc ω y)
  have hsnoc_not : (Fin.snoc (α := fun _ ↦ V) ω y) τ.castSucc ∉ D := by
    rw [Fin.snoc_castSucc]; exact hnot
  have hle : τ' ≤ τ.castSucc := stoppedPathIndex_le_of_notMem D (Fin.snoc ω y) hsnoc_not
  refine le_antisymm hle ?_
  by_contra hlt
  have hlt' : τ' < τ.castSucc := not_le.mp hlt
  have hne : τ' ≠ Fin.last (K + 1) := ne_of_lt (lt_of_lt_of_le hlt' (Fin.le_last _))
  have hτ'not : (Fin.snoc (α := fun _ ↦ V) ω y) τ' ∉ D :=
    (stoppedPathIndex_eq_last_or_notMem D (Fin.snoc ω y)).resolve_left hne
  let s : Fin (K + 1) := ⟨τ'.val, by omega⟩
  have hs_cast : s.castSucc = τ' := Fin.ext rfl
  have hs_lt : s < τ := hlt'
  rw [← hs_cast, Fin.snoc_castSucc] at hτ'not
  exact hτ'not (stoppedPathIndex_lt_mem D ω hs_lt)

theorem stoppedPathIndex_snoc_of_mem [DecidableEq V] (D : Finset V) {K : ℕ}
    (ω : Fin (K + 1) → V) (y : V) (hmem : ω (stoppedPathIndex D ω) ∈ D) :
    stoppedPathIndex D ω = Fin.last K ∧
      stoppedPathIndex D (Fin.snoc ω y) = Fin.last (K + 1) := by
  have hlast : stoppedPathIndex D ω = Fin.last K :=
    (stoppedPathIndex_eq_last_or_notMem D ω).resolve_right (not_not.mpr hmem)
  refine ⟨hlast, (stoppedPathIndex_eq_last_iff D (Fin.snoc ω y)).mpr fun s ↦ ?_⟩
  rw [Fin.snoc_castSucc]
  rcases lt_or_eq_of_le (Fin.le_last s) with hlt | heq
  · exact stoppedPathIndex_lt_mem D ω (hlast ▸ hlt)
  · rwa [heq, ← hlast]

/-- Prefix restriction of a `(K + 1)`-step path `ω` to time `t : Fin (K + 1)`. -/
def prefixPath {K : ℕ} (t : Fin (K + 1)) (ω : Fin (K + 1) → V) : Fin (t.val + 1) → V :=
  fun s ↦ ω ⟨s.val, by omega⟩

theorem prefixPath_def {K : ℕ} (t : Fin (K + 1)) (ω : Fin (K + 1) → V) :
    prefixPath t ω = fun s ↦ ω ⟨s.val, by omega⟩ := rfl

@[simp, grind =]
theorem prefixPath_apply {K : ℕ} (t : Fin (K + 1)) (ω : Fin (K + 1) → V) (s : Fin (t.val + 1)) :
    prefixPath t ω s = ω ⟨s.val, by omega⟩ := rfl

@[simp, grind =]
theorem prefixPath_last {K : ℕ} (ω : Fin (K + 1) → V) :
    prefixPath (Fin.last K) ω = ω :=
  funext fun _ ↦ rfl

/-- Observable `φ` evaluated at the path stopped upon exiting `D`, truncated at time `t`. -/
def stoppedValue [DecidableEq V] (D : Finset V) {K : ℕ} (t : Fin (K + 1))
    (ω : Fin (K + 1) → V) (φ : V → ℝ) : ℝ :=
  φ (prefixPath t ω (stoppedPathIndex D (prefixPath t ω)))

theorem stoppedValue_def [DecidableEq V] (D : Finset V) {K : ℕ} (t : Fin (K + 1))
    (ω : Fin (K + 1) → V) (φ : V → ℝ) :
    stoppedValue D t ω φ = φ (prefixPath t ω (stoppedPathIndex D (prefixPath t ω))) := rfl

@[simp, grind =]
theorem stoppedValue_zero [DecidableEq V] (D : Finset V) {K : ℕ} (ω : Fin (K + 1) → V)
    (φ : V → ℝ) :
    stoppedValue D (0 : Fin (K + 1)) ω φ = φ (ω 0) := rfl

@[simp, grind =]
theorem stoppedValue_last [DecidableEq V] (D : Finset V) {K : ℕ} (ω : Fin (K + 1) → V)
    (φ : V → ℝ) :
    stoppedValue D (Fin.last K) ω φ = φ (ω (stoppedPathIndex D ω)) := by
  simp [stoppedValue_def]

section StoppedExpect

variable [Fintype V] [DecidableEq V]

/-- Optional stopping identity for functions harmonic on `D`. -/
theorem finitePathExpect_stopped_of_isHarmonic {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) (D : Finset V) (u : V → ℝ)
    (hu : ∀ x ∈ D, ∑ y : V, P x y * u y = u x) (K : ℕ) (x₀ : V) :
    finitePathExpect P K x₀ (fun ω ↦ u (ω (stoppedPathIndex D ω))) = u x₀ := by
  induction K generalizing x₀ with
  | zero => simp
  | succ K ih =>
    rw [finitePathExpect_succ_cons]
    by_cases hx₀ : x₀ ∈ D
    · have heq : ∀ x₁ : V,
          finitePathExpect P K x₁ (fun ω' ↦
            u ((Fin.cons (α := fun _ ↦ V) x₀ ω')
              (stoppedPathIndex D (Fin.cons (α := fun _ ↦ V) x₀ ω')))) =
          finitePathExpect P K x₁ (fun ω' ↦ u (ω' (stoppedPathIndex D ω'))) := by
        intro x₁
        refine finitePathExpect_congr fun ω' ↦ ?_
        have hidx : stoppedPathIndex D (Fin.cons (α := fun _ ↦ V) x₀ ω') =
            (stoppedPathIndex D ω').succ := by
          rw [stoppedPathIndex_cons]; simp [hx₀]
        rw [hidx, Fin.cons_succ]
      simp_rw [heq, ih]
      exact hu x₀ hx₀
    · have heq : ∀ x₁ : V,
          finitePathExpect P K x₁ (fun ω' ↦
            u ((Fin.cons (α := fun _ ↦ V) x₀ ω')
              (stoppedPathIndex D (Fin.cons (α := fun _ ↦ V) x₀ ω')))) =
          u x₀ := by
        intro x₁
        calc finitePathExpect P K x₁ (fun ω' ↦
              u ((Fin.cons (α := fun _ ↦ V) x₀ ω')
                (stoppedPathIndex D (Fin.cons (α := fun _ ↦ V) x₀ ω'))))
            = finitePathExpect P K x₁ (fun _ ↦ u x₀) := by
              refine finitePathExpect_congr fun ω' ↦ ?_
              have hidx : stoppedPathIndex D (Fin.cons (α := fun _ ↦ V) x₀ ω') = 0 := by
                rw [stoppedPathIndex_cons]; simp [hx₀]
              rw [hidx, Fin.cons_zero]
          _ = u x₀ := finitePathExpect_const hP K x₁ (u x₀)
      simp_rw [heq, ← Finset.sum_mul, (isStochasticMatrix_iff_finite.mp hP).2 x₀, one_mul]

/-- Geometric hitting bound: paths staying in `D \ Γ` for `K` steps have probability at most
`(1 - p₀) ^ K` whenever every state in `D \ Γ` transitions into `Γ` with probability `≥ p₀`. -/
theorem finitePathProb_stay_in_sdiff_le {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (D Γ : Finset V) {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ x ∈ D, x ∉ Γ → p₀ ≤ ∑ y ∈ Γ, P x y) (K : ℕ) (x₀ : V) :
    finitePathProb P K x₀ {ω : Fin (K + 1) → V | ∀ t : Fin (K + 1), ω t ∈ D ∧ ω t ∉ Γ} ≤
      (1 - p₀) ^ K := by
  have hp1 : 0 ≤ 1 - p₀ := sub_nonneg.mpr hp₀.2
  induction K generalizing x₀ with
  | zero =>
    rw [pow_zero]
    exact finitePathProb_le_one hP 0 x₀ _
  | succ K ih =>
    by_cases hx₀ : x₀ ∈ D ∧ x₀ ∉ Γ
    · rw [finitePathProb_eq_expect_ite, finitePathExpect_succ_cons]
      have hterm : ∀ x₁ : V,
          P x₀ x₁ * finitePathExpect P K x₁ (fun ω' ↦
            if ∀ t : Fin (K + 2),
              (Fin.cons (α := fun _ ↦ V) x₀ ω' t ∈ D ∧
                Fin.cons (α := fun _ ↦ V) x₀ ω' t ∉ Γ)
            then 1 else 0) ≤
          P x₀ x₁ * ((if x₁ ∉ Γ then (1 : ℝ) else 0) * (1 - p₀) ^ K) := by
        intro x₁
        refine mul_le_mul_of_nonneg_left ?_ (hP.nonneg x₀ x₁)
        by_cases hx₁ : x₁ ∉ Γ
        · have hite : (if x₁ ∉ Γ then (1 : ℝ) else 0) = 1 := by simp [hx₁]
          rw [hite, one_mul]
          calc finitePathExpect P K x₁ (fun ω' ↦
                if ∀ t : Fin (K + 2),
                  (Fin.cons (α := fun _ ↦ V) x₀ ω' t ∈ D ∧
                    Fin.cons (α := fun _ ↦ V) x₀ ω' t ∉ Γ)
                then 1 else 0)
              ≤ finitePathExpect P K x₁ (fun ω' ↦
                if ∀ t : Fin (K + 1), ω' t ∈ D ∧ ω' t ∉ Γ then 1 else 0) := by
                refine finitePathExpect_mono hP.nonneg K x₁ fun ω' ↦ ?_
                by_cases h : ∀ t : Fin (K + 2),
                    Fin.cons (α := fun _ ↦ V) x₀ ω' t ∈ D ∧
                    Fin.cons (α := fun _ ↦ V) x₀ ω' t ∉ Γ
                · have h' : ∀ t : Fin (K + 1), ω' t ∈ D ∧ ω' t ∉ Γ := fun t ↦ by
                    simpa [Fin.cons_succ] using h t.succ
                  simp [h, h']
                · simp only [h, ↓reduceIte]
                  split_ifs <;> norm_num
            _ = finitePathProb P K x₁
                  {ω' : Fin (K + 1) → V | ∀ t : Fin (K + 1), ω' t ∈ D ∧ ω' t ∉ Γ} :=
                (finitePathProb_eq_expect_ite P K x₁ _).symm
            _ ≤ (1 - p₀) ^ K := ih x₁
        · have hite : (if x₁ ∉ Γ then (1 : ℝ) else 0) = 0 := by simp [hx₁]
          rw [hite, zero_mul]
          have hexp : finitePathExpect P K x₁ (fun ω' ↦
              if ∀ t : Fin (K + 2),
                (Fin.cons (α := fun _ ↦ V) x₀ ω' t ∈ D ∧
                  Fin.cons (α := fun _ ↦ V) x₀ ω' t ∉ Γ)
              then 1 else 0) = 0 := by
            rw [finitePathExpect_apply]
            refine Finset.sum_eq_zero fun ω' _ ↦ ?_
            by_cases h0 : ω' 0 = x₁
            · have hnot : ¬ (∀ t : Fin (K + 2),
                  Fin.cons (α := fun _ ↦ V) x₀ ω' t ∈ D ∧
                  Fin.cons (α := fun _ ↦ V) x₀ ω' t ∉ Γ) := fun h ↦
                hx₁ (by simpa [h0] using (h 1).2)
              simp [hnot]
            · simp [finitePathWeight_apply, h0]
          exact hexp.le
      calc ∑ x₁ : V, P x₀ x₁ * finitePathExpect P K x₁ (fun ω' ↦
            if ∀ t : Fin (K + 2),
              (Fin.cons (α := fun _ ↦ V) x₀ ω' t ∈ D ∧
                Fin.cons (α := fun _ ↦ V) x₀ ω' t ∉ Γ)
            then 1 else 0)
          ≤ ∑ x₁ : V, P x₀ x₁ * ((if x₁ ∉ Γ then (1 : ℝ) else 0) * (1 - p₀) ^ K) :=
            Finset.sum_le_sum fun x₁ _ ↦ hterm x₁
        _ = (∑ x₁ : V, (if x₁ ∉ Γ then P x₀ x₁ else 0)) * (1 - p₀) ^ K := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            split_ifs <;> ring
        _ = (1 - ∑ y ∈ Γ, P x₀ y) * (1 - p₀) ^ K := by
            congr 1
            have htot : ∑ x₁ : V, P x₀ x₁ = 1 := (isStochasticMatrix_iff_finite.mp hP).2 x₀
            have hsplit : (∑ x₁ : V, if x₁ ∈ Γ then P x₀ x₁ else 0) +
                (∑ x₁ : V, if x₁ ∉ Γ then P x₀ x₁ else 0) = ∑ x₁ : V, P x₀ x₁ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
              split_ifs <;> ring
            have hΓ : (∑ x₁ : V, if x₁ ∈ Γ then P x₀ x₁ else 0) = ∑ y ∈ Γ, P x₀ y := by
              simp [Finset.sum_ite_mem]
            linarith
        _ ≤ (1 - p₀) * (1 - p₀) ^ K :=
            mul_le_mul_of_nonneg_right (sub_le_sub_left (hstep x₀ hx₀.1 hx₀.2) 1)
              (pow_nonneg hp1 K)
        _ = (1 - p₀) ^ (K + 1) := by ring
    · have hz : finitePathProb P (K + 1) x₀
          {ω : Fin (K + 2) → V | ∀ t : Fin (K + 2), ω t ∈ D ∧ ω t ∉ Γ} = 0 :=
        finitePathProb_eq_zero_of_zero_ne (K + 1) x₀ fun ω hω h0 ↦ hx₀ (h0 ▸ hω 0)
      rw [hz]
      exact pow_nonneg hp1 (K + 1)

/-- Stopped-time geometric hitting bound on the exit time from `D \ Γ` (no disjointness needed). -/
theorem finitePathProb_stopped_sdiff_mem_le {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) (D Γ : Finset V) {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ x ∈ D, x ∉ Γ → p₀ ≤ ∑ y ∈ Γ, P x y) (K : ℕ) (x₀ : V) :
    finitePathProb P K x₀
      {ω : Fin (K + 1) → V |
        ω (stoppedPathIndex (D \ Γ) ω) ∈ D ∧ ω (stoppedPathIndex (D \ Γ) ω) ∉ Γ} ≤
      (1 - p₀) ^ K := by
  refine (finitePathProb_mono hP.nonneg K x₀ ?_).trans
    (finitePathProb_stay_in_sdiff_le hP D Γ hp₀ hstep K x₀)
  intro ω hω
  have hmem : ω (stoppedPathIndex (D \ Γ) ω) ∈ D \ Γ := Finset.mem_sdiff.mpr hω
  have hlast : stoppedPathIndex (D \ Γ) ω = Fin.last K :=
    (stoppedPathIndex_eq_last_or_notMem (D \ Γ) ω).resolve_right (not_not.mpr hmem)
  intro t
  rcases lt_or_eq_of_le (Fin.le_last t) with hlt | heq
  · exact Finset.mem_sdiff.mp (stoppedPathIndex_lt_mem (D \ Γ) ω (hlast ▸ hlt))
  · rwa [heq, ← hlast]

/-- Stopped-time geometric hitting bound on `stoppedPathIndex D` when `D` and `Γ` are disjoint. -/
theorem finitePathProb_stopped_mem_le_of_disjoint {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) {D Γ : Finset V} (hdisj : Disjoint D Γ) {p₀ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hstep : ∀ x ∈ D, x ∉ Γ → p₀ ≤ ∑ y ∈ Γ, P x y)
    (K : ℕ) (x₀ : V) :
    finitePathProb P K x₀
      {ω : Fin (K + 1) → V | ω (stoppedPathIndex D ω) ∈ D ∧ ω (stoppedPathIndex D ω) ∉ Γ} ≤
      (1 - p₀) ^ K := by
  have hsdiff : D \ Γ = D := hdisj.sdiff_eq_left
  simpa [hsdiff] using finitePathProb_stopped_sdiff_mem_le hP D Γ hp₀ hstep K x₀

end StoppedExpect

end StoppedHarmonic

/-! ### 3. Maximal Azuma--Hoeffding tail bounds -/

section MaximalHoeffding

variable {V : Type*}

private lemma oneStepExp_le [Fintype V] {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (φ : V → ℝ) {R b θ : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ) (x : V)
    (hstep : ∀ y : V, 0 < P x y → |φ y - φ x| ≤ R)
    (hdrift : ∑ y : V, P x y * (φ y - φ x) ≤ b) :
    ∑ y : V, P x y * Real.exp (θ * (φ y - φ x - b) - θ ^ 2 * R ^ 2 / 2) ≤ 1 := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let ν : Measure V := Measure.sum fun y : V ↦ ENNReal.ofReal (P x y) • Measure.dirac y
  have hν1 : ν Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ] using
      hP.tsum_ofReal_eq_one x
  have _ : IsProbabilityMeasure ν := ⟨hν1⟩
  have hsing : ∀ y : V, ν {y} = ENNReal.ofReal (P x y) := by
    intro y
    rw [Measure.sum_apply _ (measurableSet_singleton y), tsum_eq_single y]
    · simp
    · intro w hw
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y),
        Set.indicator_of_notMem hw, mul_zero]
  have hint : ∀ g : V → ℝ, ∫ y, g y ∂ν = ∑ y : V, P x y * g y := by
    intro g
    rw [MeasureTheory.integral_fintype (μ := ν) (f := g) Integrable.of_finite]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Measure.real_def, hsing y, ENNReal.toReal_ofReal (hP.nonneg x y), smul_eq_mul]
  let X : V → ℝ := fun y ↦ if 0 < P x y then φ y - φ x else 0
  have hX_abs : ∀ y : V, |X y| ≤ R := by
    intro y
    by_cases hy : 0 < P x y
    · simp only [X, hy, ↓reduceIte]; exact hstep y hy
    · simp only [X, hy, ↓reduceIte, abs_zero]; exact hR
  have hosc : ∀ a a' : V, |X a - X a'| ≤ 2 * R := fun a a' ↦
    (abs_sub _ _).trans (by linarith [hX_abs a, hX_abs a'])
  have hmean : ∫ y, X y ∂ν = ∑ y : V, P x y * (φ y - φ x) := by
    rw [hint]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : 0 < P x y
    · simp [X, hy]
    · have hy0 : P x y = 0 := le_antisymm (not_lt.mp hy) (hP.nonneg x y)
      simp [hy0]
  have hazuma := MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le
    ν measurable_from_top.aemeasurable hosc θ
  rw [hint, hmean] at hazuma
  have hsum_eq :
      ∑ y : V, P x y * Real.exp (θ * (X y - ∑ y', P x y' * (φ y' - φ x))) =
      ∑ y : V, P x y * Real.exp (θ * (φ y - φ x - ∑ y', P x y' * (φ y' - φ x))) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : 0 < P x y
    · simp [X, hy]
    · have hy0 : P x y = 0 := le_antisymm (not_lt.mp hy) (hP.nonneg x y)
      simp [hy0]
  rw [hsum_eq] at hazuma
  have hexp_le :
      ∑ y : V, P x y * Real.exp (θ * (φ y - φ x - b)) ≤ Real.exp (θ ^ 2 * R ^ 2 / 2) := by
    calc ∑ y : V, P x y * Real.exp (θ * (φ y - φ x - b))
        ≤ ∑ y : V, P x y * Real.exp (θ * (φ y - φ x - ∑ y', P x y' * (φ y' - φ x))) := by
          refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (hP.nonneg x y)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hdrift _) hθ)
      _ ≤ Real.exp ((2 * R / 2) ^ 2 * θ ^ 2 / 2) := hazuma
      _ = Real.exp (θ ^ 2 * R ^ 2 / 2) := by ring_nf
  calc ∑ y : V, P x y * Real.exp (θ * (φ y - φ x - b) - θ ^ 2 * R ^ 2 / 2)
      = (∑ y : V, P x y * Real.exp (θ * (φ y - φ x - b))) * Real.exp (-(θ ^ 2 * R ^ 2 / 2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp (θ ^ 2 * R ^ 2 / 2) * Real.exp (-(θ ^ 2 * R ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private noncomputable def stoppedVal [DecidableEq V] (D : Finset V) (φ : V → ℝ) :
    ∀ {k : ℕ}, (Fin (k + 1) → V) → ℝ
  | _, ω => φ (ω (stoppedPathIndex D ω))

private def hitUp [DecidableEq V] (D : Finset V) (φ : V → ℝ) (b lam : ℝ) (x₀ : V) :
    ∀ {k : ℕ}, (Fin (k + 1) → V) → Prop
  | k, ω => ∃ t : Fin (k + 1), lam ≤ stoppedValue D t ω φ - φ x₀ - (t.val : ℝ) * b

private noncomputable def stepFactor [DecidableEq V] (D : Finset V) (φ : V → ℝ)
    (R b lam θ : ℝ) (x₀ : V) (k : ℕ) (ω : Fin (k + 2) → V) : ℝ :=
  by classical
  exact if hitUp D φ b lam x₀ (Fin.init ω) then 1
  else Real.exp (θ * (stoppedVal D φ ω - stoppedVal D φ (Fin.init ω) - b) -
    θ ^ 2 * R ^ 2 / 2)

private noncomputable def stoppedSupermartingale [DecidableEq V] (D : Finset V) (φ : V → ℝ)
    (R b lam θ : ℝ) (x₀ : V) : ∀ k : ℕ, (Fin (k + 1) → V) → ℝ
  | 0, _ => 1
  | k + 1, ω =>
    stoppedSupermartingale D φ R b lam θ x₀ k (Fin.init ω) *
      stepFactor D φ R b lam θ x₀ k ω

private lemma stoppedSupermartingale_nonneg [DecidableEq V] (D : Finset V) (φ : V → ℝ)
    (R b lam θ : ℝ) (x₀ : V) :
    ∀ (k : ℕ) (ω : Fin (k + 1) → V), 0 ≤ stoppedSupermartingale D φ R b lam θ x₀ k ω
  | 0, _ => by simp [stoppedSupermartingale]
  | k + 1, ω => by
    refine mul_nonneg (stoppedSupermartingale_nonneg D φ R b lam θ x₀ k (Fin.init ω)) ?_
    unfold stepFactor
    split_ifs
    · exact zero_le_one
    · exact (Real.exp_pos _).le

private lemma finitePathExpect_stoppedSupermartingale_le_one [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P) (D : Finset V) (φ : V → ℝ)
    {R b lam θ : ℝ} (hR : 0 ≤ R) (hb0 : 0 ≤ b) (hθ : 0 ≤ θ) (x₀ : V)
    (hstep : ∀ x ∈ D, ∀ y : V, 0 < P x y → |φ y - φ x| ≤ R)
    (hdrift : ∀ x ∈ D, ∑ y : V, P x y * (φ y - φ x) ≤ b) :
    ∀ k : ℕ, finitePathExpect P k x₀ (stoppedSupermartingale D φ R b lam θ x₀ k) ≤ 1
  | 0 => by
    simp only [stoppedSupermartingale]
    exact (finitePathExpect_const hP 0 x₀ 1).le
  | k + 1 => by
    rw [finitePathExpect_succ_snoc]
    have hinner : ∀ ω' : Fin (k + 1) → V,
        ∑ y : V, P (ω' (Fin.last k)) y *
          stoppedSupermartingale D φ R b lam θ x₀ (k + 1) (Fin.snoc ω' y) ≤
        stoppedSupermartingale D φ R b lam θ x₀ k ω' := by
      intro ω'
      have hfac :
          ∑ y : V, P (ω' (Fin.last k)) y *
            stoppedSupermartingale D φ R b lam θ x₀ (k + 1) (Fin.snoc ω' y) =
          stoppedSupermartingale D φ R b lam θ x₀ k ω' *
            ∑ y : V, P (ω' (Fin.last k)) y * stepFactor D φ R b lam θ x₀ k (Fin.snoc ω' y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [stoppedSupermartingale, Fin.init_snoc]
        ring
      rw [hfac]
      refine mul_le_of_le_one_right (stoppedSupermartingale_nonneg D φ R b lam θ x₀ k ω') ?_
      classical
      by_cases hhit : hitUp D φ b lam x₀ ω'
      · have heq : ∀ y : V, stepFactor D φ R b lam θ x₀ k (Fin.snoc ω' y) = 1 := fun y ↦ by
          unfold stepFactor
          simp [Fin.init_snoc, hhit]
        simp_rw [heq, mul_one]
        exact (isStochasticMatrix_iff_finite.mp hP).2 (ω' (Fin.last k)) |>.le
      · by_cases hmem : ω' (stoppedPathIndex D ω') ∈ D
        · have hlast : stoppedPathIndex D ω' = Fin.last k :=
            (stoppedPathIndex_snoc_of_mem D ω' (ω' (Fin.last k)) hmem).1
          have hsnoc : ∀ y : V, stoppedPathIndex D (Fin.snoc ω' y) = Fin.last (k + 1) :=
            fun y ↦ (stoppedPathIndex_snoc_of_mem D ω' y hmem).2
          have heq : ∀ y : V,
              stepFactor D φ R b lam θ x₀ k (Fin.snoc ω' y) =
                Real.exp (θ * (φ y - φ (ω' (Fin.last k)) - b) - θ ^ 2 * R ^ 2 / 2) := by
            intro y
            unfold stepFactor
            simp only [Fin.init_snoc, hhit, ↓reduceIte, stoppedVal]
            rw [hsnoc y, hlast, Fin.snoc_last]
          simp_rw [heq]
          have hlast_mem : ω' (Fin.last k) ∈ D := hlast ▸ hmem
          exact oneStepExp_le hP φ hR hθ (ω' (Fin.last k))
            (hstep _ hlast_mem) (hdrift _ hlast_mem)
        · have heq : ∀ y : V, stepFactor D φ R b lam θ x₀ k (Fin.snoc ω' y) ≤ 1 := by
            intro y
            unfold stepFactor
            simp only [Fin.init_snoc, hhit, ↓reduceIte, stoppedVal]
            rw [stoppedPathIndex_snoc_of_notMem D ω' y hmem, Fin.snoc_castSucc, sub_self,
              zero_sub, Real.exp_le_one_iff]
            nlinarith [sq_nonneg θ, sq_nonneg R]
          calc ∑ y : V, P (ω' (Fin.last k)) y * stepFactor D φ R b lam θ x₀ k (Fin.snoc ω' y)
              ≤ ∑ y : V, P (ω' (Fin.last k)) y * 1 :=
                Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (heq y) (hP.nonneg _ _)
            _ = 1 := by simp [(isStochasticMatrix_iff_finite.mp hP).2 (ω' (Fin.last k))]
    calc ∑ ω' : Fin (k + 1) → V, finitePathWeight P k x₀ ω' *
          ∑ y : V, P (ω' (Fin.last k)) y *
            stoppedSupermartingale D φ R b lam θ x₀ (k + 1) (Fin.snoc ω' y)
        ≤ ∑ ω' : Fin (k + 1) → V, finitePathWeight P k x₀ ω' *
            stoppedSupermartingale D φ R b lam θ x₀ k ω' :=
          Finset.sum_le_sum fun ω' _ ↦
            mul_le_mul_of_nonneg_left (hinner ω') (finitePathWeight_nonneg hP.nonneg k x₀ ω')
      _ ≤ 1 := finitePathExpect_stoppedSupermartingale_le_one
          hP D φ hR hb0 hθ x₀ hstep hdrift k

private lemma prefixPath_init {K k : ℕ} (hk : k + 1 ≤ K) (ω : Fin (K + 1) → V) :
    Fin.init (prefixPath ⟨k + 1, Nat.lt_succ_of_le hk⟩ ω) =
      prefixPath ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ ω :=
  funext fun _ ↦ rfl

private lemma stoppedSupermartingale_prefix_eq_exp_of_not_hitUp [DecidableEq V] (D : Finset V)
    (φ : V → ℝ) (R b lam θ : ℝ) (x₀ : V) {K : ℕ} (ω : Fin (K + 1) → V) :
    ∀ (k : ℕ) (hk : k ≤ K),
      (∀ i < k, ∀ hi : i ≤ K, ¬ hitUp D φ b lam x₀ (prefixPath ⟨i, Nat.lt_succ_of_le hi⟩ ω)) →
      stoppedSupermartingale D φ R b lam θ x₀ k (prefixPath ⟨k, Nat.lt_succ_of_le hk⟩ ω) =
        Real.exp (θ * (stoppedVal D φ (prefixPath ⟨k, Nat.lt_succ_of_le hk⟩ ω) - φ (ω 0) -
          (k : ℝ) * b) - (k : ℝ) * (θ ^ 2 * R ^ 2 / 2))
  | 0, hk, _ => by
    simp only [stoppedSupermartingale, Nat.cast_zero, zero_mul, sub_zero]
    rw [show stoppedVal D φ (prefixPath ⟨0, Nat.lt_succ_of_le hk⟩ ω) = φ (ω 0) from rfl]
    simp
  | k + 1, hk, hno => by
    have hprev := stoppedSupermartingale_prefix_eq_exp_of_not_hitUp D φ R b lam θ x₀ ω k
      (Nat.le_of_succ_le hk) (fun i hi hle ↦ hno i (Nat.lt_succ_of_lt hi) hle)
    have hnot : ¬ hitUp D φ b lam x₀
        (prefixPath ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ ω) :=
      hno k (Nat.lt_succ_self k) (Nat.le_of_succ_le hk)
    rw [stoppedSupermartingale, prefixPath_init hk ω, hprev]
    have hstep_fac :
        stepFactor D φ R b lam θ x₀ k (prefixPath ⟨k + 1, Nat.lt_succ_of_le hk⟩ ω) =
          Real.exp (θ * (stoppedVal D φ (prefixPath ⟨k + 1, Nat.lt_succ_of_le hk⟩ ω) -
            stoppedVal D φ (prefixPath ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ ω) - b) -
            θ ^ 2 * R ^ 2 / 2) := by
      unfold stepFactor
      rw [prefixPath_init hk ω]
      classical
      split_ifs with h
      · exact absurd h hnot
      · rfl
    rw [hstep_fac, ← Real.exp_add]
    congr 1
    push_cast
    ring

private lemma stoppedSupermartingale_prefix_eq_of_hitUp [DecidableEq V] (D : Finset V)
    (φ : V → ℝ) (R b lam θ : ℝ) (x₀ : V) {K j : ℕ} (hj : j ≤ K) (ω : Fin (K + 1) → V)
    (hhit : hitUp D φ b lam x₀ (prefixPath ⟨j, Nat.lt_succ_of_le hj⟩ ω)) :
    ∀ (k : ℕ) (_ : j ≤ k) (hk : k ≤ K),
      stoppedSupermartingale D φ R b lam θ x₀ k (prefixPath ⟨k, Nat.lt_succ_of_le hk⟩ ω) =
        stoppedSupermartingale D φ R b lam θ x₀ j (prefixPath ⟨j, Nat.lt_succ_of_le hj⟩ ω)
  | 0, hjk, _hk => by
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0; rfl
  | k + 1, hjk, hk => by
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hlt
      have hk' : k ≤ K := Nat.le_of_succ_le hk
      have ih := stoppedSupermartingale_prefix_eq_of_hitUp D φ R b lam θ x₀ hj ω hhit k hjk' hk'
      have hhit_k : hitUp D φ b lam x₀ (prefixPath ⟨k, Nat.lt_succ_of_le hk'⟩ ω) := by
        obtain ⟨t, ht⟩ := hhit
        exact ⟨⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.succ_le_succ hjk')⟩, ht⟩
      have hfac :
          stepFactor D φ R b lam θ x₀ k (prefixPath ⟨k + 1, Nat.lt_succ_of_le hk⟩ ω) = 1 := by
        unfold stepFactor
        rw [prefixPath_init hk ω]
        classical
        split_ifs with h
        · rfl
        · exact absurd hhit_k h
      rw [stoppedSupermartingale, prefixPath_init hk ω, hfac, mul_one, ih]

private lemma stoppedSupermartingale_ge_exp_of_hitUp [DecidableEq V] (D : Finset V) (φ : V → ℝ)
    (R b lam θ : ℝ) (x₀ : V) {K : ℕ} (ω : Fin (K + 1) → V)
    (h0 : ω 0 = x₀) (hθ : 0 ≤ θ) (hhit : hitUp D φ b lam x₀ ω) :
    Real.exp (θ * lam - (K : ℝ) * (θ ^ 2 * R ^ 2 / 2)) ≤
      stoppedSupermartingale D φ R b lam θ x₀ K ω := by
  classical
  have hex : ∃ j : ℕ, ∃ hj : j ≤ K,
      lam ≤ stoppedValue D ⟨j, Nat.lt_succ_of_le hj⟩ ω φ - φ x₀ - (j : ℝ) * b := by
    obtain ⟨t, ht⟩ := hhit
    exact ⟨t.val, Fin.is_le t, ht⟩
  let jstar := Nat.find hex
  have hspec := Nat.find_spec hex
  have hjstar : jstar ≤ K := hspec.1
  have hval : lam ≤ stoppedValue D ⟨jstar, Nat.lt_succ_of_le hjstar⟩ ω φ - φ x₀ -
      (jstar : ℝ) * b := hspec.2
  have hno : ∀ i < jstar, ∀ hi : i ≤ K,
      ¬ hitUp D φ b lam x₀ (prefixPath ⟨i, Nat.lt_succ_of_le hi⟩ ω) := by
    intro i hi hle ⟨t, ht⟩
    have ht_lt : t.val < jstar := Nat.lt_of_lt_of_le t.isLt hi
    exact Nat.find_min hex ht_lt ⟨le_trans (Fin.is_le t) hle, ht⟩
  have hhit_j : hitUp D φ b lam x₀ (prefixPath ⟨jstar, Nat.lt_succ_of_le hjstar⟩ ω) :=
    ⟨Fin.last jstar, hval⟩
  have hfreeze := stoppedSupermartingale_prefix_eq_of_hitUp D φ R b lam θ x₀ hjstar ω hhit_j
    K hjstar (le_refl K)
  have hexp := stoppedSupermartingale_prefix_eq_exp_of_not_hitUp D φ R b lam θ x₀ ω jstar
    hjstar hno
  have hlast : prefixPath ⟨K, Nat.lt_succ_self K⟩ ω = ω := funext fun _ ↦ rfl
  rw [hlast] at hfreeze
  rw [hfreeze, hexp, h0]
  refine Real.exp_le_exp.mpr ?_
  have hdrift_le : lam ≤ stoppedVal D φ (prefixPath ⟨jstar, Nat.lt_succ_of_le hjstar⟩ ω) -
      φ x₀ - (jstar : ℝ) * b := hval
  have h1 : θ * lam ≤ θ * (stoppedVal D φ (prefixPath ⟨jstar, Nat.lt_succ_of_le hjstar⟩ ω) -
      φ x₀ - (jstar : ℝ) * b) := mul_le_mul_of_nonneg_left hdrift_le hθ
  have h2 : (jstar : ℝ) * (θ ^ 2 * R ^ 2 / 2) ≤ (K : ℝ) * (θ ^ 2 * R ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjstar) (by positivity)
  linarith

section MaximalTheorems

variable [Fintype V] [DecidableEq V]

/-- One-sided maximal Azuma--Hoeffding tail bound for stopped Markov observables. -/
theorem finitePathProb_exists_stopped_sub_ge_le {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) (D : Finset V) (φ : V → ℝ) {R b : ℝ}
    (hR : 0 < R) (hb0 : 0 ≤ b) {K : ℕ} (hK : 0 < K) (x₀ : V) {δ : ℝ}
    (hδ : (K : ℝ) * b ≤ δ)
    (hstep : ∀ x ∈ D, ∀ y : V, 0 < P x y → |φ y - φ x| ≤ R)
    (hdrift : ∀ x ∈ D, ∑ y : V, P x y * (φ y - φ x) ≤ b) :
    finitePathProb P K x₀ {ω : Fin (K + 1) → V |
      ∃ t : Fin (K + 1), δ ≤ stoppedValue D t ω φ - φ x₀} ≤
      Real.exp (-(δ - (K : ℝ) * b) ^ 2 / (2 * (K : ℝ) * R ^ 2)) := by
  let lam : ℝ := δ - (K : ℝ) * b
  have hlam : 0 ≤ lam := sub_nonneg.mpr hδ
  let θ : ℝ := lam / ((K : ℝ) * R ^ 2)
  have hKR : 0 < (K : ℝ) * R ^ 2 := mul_pos (Nat.cast_pos.mpr hK) (sq_pos_of_pos hR)
  have hθ : 0 ≤ θ := div_nonneg hlam hKR.le
  let E : Set (Fin (K + 1) → V) := {ω | ω 0 = x₀ ∧ hitUp D φ b lam x₀ ω}
  have hsub1 : {ω : Fin (K + 1) → V |
      ∃ t : Fin (K + 1), δ ≤ stoppedValue D t ω φ - φ x₀} ⊆
      {ω : Fin (K + 1) → V | hitUp D φ b lam x₀ ω} := by
    rintro ω ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have htb : (t.val : ℝ) * b ≤ (K : ℝ) * b :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.is_le t)) hb0
    linarith
  have hprob_eq : finitePathProb P K x₀ {ω : Fin (K + 1) → V | hitUp D φ b lam x₀ ω} =
      finitePathProb P K x₀ E := by
    have hdiff : ∀ ω ∈ {ω : Fin (K + 1) → V | hitUp D φ b lam x₀ ω} \ E, ω 0 ≠ x₀ := by
      rintro ω ⟨h1, h2⟩ h0
      exact h2 ⟨h0, h1⟩
    have hzero : finitePathProb P K x₀ ({ω | hitUp D φ b lam x₀ ω} \ E) = 0 :=
      finitePathProb_eq_zero_of_zero_ne K x₀ hdiff
    have hunion : {ω : Fin (K + 1) → V | hitUp D φ b lam x₀ ω} ⊆
        E ∪ ({ω | hitUp D φ b lam x₀ ω} \ E) := fun ω hω ↦ by
      by_cases hE : ω ∈ E
      · exact Or.inl hE
      · exact Or.inr ⟨hω, hE⟩
    refine le_antisymm ?_ (finitePathProb_mono hP.nonneg K x₀ fun _ h ↦ h.2)
    calc finitePathProb P K x₀ {ω | hitUp D φ b lam x₀ ω}
        ≤ finitePathProb P K x₀ (E ∪ ({ω | hitUp D φ b lam x₀ ω} \ E)) :=
          finitePathProb_mono hP.nonneg K x₀ hunion
      _ ≤ finitePathProb P K x₀ E + finitePathProb P K x₀ ({ω | hitUp D φ b lam x₀ ω} \ E) :=
          finitePathProb_union_le hP.nonneg K x₀ _ _
      _ = finitePathProb P K x₀ E := by rw [hzero, add_zero]
  let c : ℝ := Real.exp (θ * lam - (K : ℝ) * (θ ^ 2 * R ^ 2 / 2))
  have hc_pos : 0 < c := Real.exp_pos _
  have hsub2 : E ⊆ {ω | c ≤ stoppedSupermartingale D φ R b lam θ x₀ K ω} :=
    fun ω ⟨h0, hhit⟩ ↦ stoppedSupermartingale_ge_exp_of_hitUp D φ R b lam θ x₀ ω h0 hθ hhit
  have hmarkov : c * finitePathProb P K x₀
      {ω | c ≤ stoppedSupermartingale D φ R b lam θ x₀ K ω} ≤ 1 := by
    calc c * finitePathProb P K x₀ {ω | c ≤ stoppedSupermartingale D φ R b lam θ x₀ K ω}
        ≤ finitePathExpect P K x₀ (stoppedSupermartingale D φ R b lam θ x₀ K) :=
          finitePathProb_markov hP.nonneg K x₀
            (stoppedSupermartingale_nonneg D φ R b lam θ x₀ K) c
      _ ≤ 1 := finitePathExpect_stoppedSupermartingale_le_one hP D φ hR.le hb0 hθ x₀ hstep hdrift K
  have hprobE :
      finitePathProb P K x₀ E ≤ Real.exp (-(θ * lam - (K : ℝ) * (θ ^ 2 * R ^ 2 / 2))) := by
    have hmul : c * finitePathProb P K x₀ E ≤ 1 :=
      (mul_le_mul_of_nonneg_left (finitePathProb_mono hP.nonneg K x₀ hsub2) hc_pos.le).trans
        hmarkov
    rw [Real.exp_neg]
    exact ((le_div_iff₀' hc_pos).mpr hmul).trans_eq (one_div c)
  have halg : -(θ * lam - (K : ℝ) * (θ ^ 2 * R ^ 2 / 2)) =
      -(δ - (K : ℝ) * b) ^ 2 / (2 * (K : ℝ) * R ^ 2) := by
    have hK0 : (K : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hK)
    have hR0 : R ≠ 0 := ne_of_gt hR
    dsimp [θ, lam]
    field_simp
    ring
  calc finitePathProb P K x₀ {ω : Fin (K + 1) → V |
        ∃ t : Fin (K + 1), δ ≤ stoppedValue D t ω φ - φ x₀}
      ≤ finitePathProb P K x₀ {ω : Fin (K + 1) → V | hitUp D φ b lam x₀ ω} :=
        finitePathProb_mono hP.nonneg K x₀ hsub1
    _ = finitePathProb P K x₀ E := hprob_eq
    _ ≤ Real.exp (-(θ * lam - (K : ℝ) * (θ ^ 2 * R ^ 2 / 2))) := hprobE
    _ = Real.exp (-(δ - (K : ℝ) * b) ^ 2 / (2 * (K : ℝ) * R ^ 2)) := by rw [halg]

/-- Maximal two-sided Azuma--Hoeffding tail bound for stopped Markov observables on
`Fin (K + 1) → V`. If transitions from `D` have step deviation at most `R` and conditional drift
at most `b`, then the finite-horizon running maximum of `|stoppedValue D t ω φ - φ x₀|` exceeds
`δ ≥ K * b` with probability at most `2 * Real.exp (-(δ - K * b) ^ 2 / (2 * K * R ^ 2))`. -/
theorem finitePathProb_exists_abs_stopped_sub_ge_le {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) (D : Finset V) (φ : V → ℝ) {R b : ℝ}
    (hR : 0 < R) (hb0 : 0 ≤ b) {K : ℕ} (hK : 0 < K) (x₀ : V) {δ : ℝ}
    (hδ : (K : ℝ) * b ≤ δ)
    (hstep : ∀ x ∈ D, ∀ y : V, 0 < P x y → |φ y - φ x| ≤ R)
    (hdrift : ∀ x ∈ D, |∑ y : V, P x y * (φ y - φ x)| ≤ b) :
    finitePathProb P K x₀ {ω : Fin (K + 1) → V |
      ∃ t : Fin (K + 1), δ ≤ |stoppedValue D t ω φ - φ x₀|} ≤
      2 * Real.exp (-(δ - (K : ℝ) * b) ^ 2 / (2 * (K : ℝ) * R ^ 2)) := by
  have hpos := finitePathProb_exists_stopped_sub_ge_le hP D φ hR hb0 hK x₀ hδ hstep
    fun x hx ↦ (abs_le.mp (hdrift x hx)).2
  have hstep_neg : ∀ x ∈ D, ∀ y : V, 0 < P x y → |(-φ) y - (-φ) x| ≤ R := by
    intro x hx y hy
    have h := hstep x hx y hy
    rwa [show (-φ) y - (-φ) x = -(φ y - φ x) by simp only [Pi.neg_apply]; ring, abs_neg]
  have hdrift_neg : ∀ x ∈ D, ∑ y : V, P x y * ((-φ) y - (-φ) x) ≤ b := by
    intro x hx
    have hsum : ∑ y : V, P x y * ((-φ) y - (-φ) x) = -(∑ y : V, P x y * (φ y - φ x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by simp only [Pi.neg_apply]; ring
    rw [hsum]
    linarith [(abs_le.mp (hdrift x hx)).1]
  have hneg := finitePathProb_exists_stopped_sub_ge_le hP D (-φ) hR hb0 hK x₀ hδ hstep_neg
    hdrift_neg
  have hsub : {ω : Fin (K + 1) → V |
      ∃ t : Fin (K + 1), δ ≤ |stoppedValue D t ω φ - φ x₀|} ⊆
      {ω | ∃ t : Fin (K + 1), δ ≤ stoppedValue D t ω φ - φ x₀} ∪
      {ω | ∃ t : Fin (K + 1), δ ≤ stoppedValue D t ω (-φ) - (-φ) x₀} := by
    rintro ω ⟨t, ht⟩
    rcases le_total 0 (stoppedValue D t ω φ - φ x₀) with hge | hle
    · left; refine ⟨t, ?_⟩; rwa [abs_of_nonneg hge] at ht
    · right; refine ⟨t, ?_⟩
      have hneg_val : stoppedValue D t ω (-φ) - (-φ) x₀ = -(stoppedValue D t ω φ - φ x₀) := by
        simp [stoppedValue_def]; ring
      rw [hneg_val]
      rwa [abs_of_nonpos hle] at ht
  calc finitePathProb P K x₀ {ω : Fin (K + 1) → V |
        ∃ t : Fin (K + 1), δ ≤ |stoppedValue D t ω φ - φ x₀|}
      ≤ finitePathProb P K x₀
          ({ω | ∃ t : Fin (K + 1), δ ≤ stoppedValue D t ω φ - φ x₀} ∪
            {ω | ∃ t : Fin (K + 1), δ ≤ stoppedValue D t ω (-φ) - (-φ) x₀}) :=
        finitePathProb_mono hP.nonneg K x₀ hsub
    _ ≤ finitePathProb P K x₀ {ω | ∃ t : Fin (K + 1), δ ≤ stoppedValue D t ω φ - φ x₀} +
          finitePathProb P K x₀ {ω | ∃ t : Fin (K + 1), δ ≤ stoppedValue D t ω (-φ) - (-φ) x₀} :=
        finitePathProb_union_le hP.nonneg K x₀ _ _
    _ ≤ Real.exp (-(δ - (K : ℝ) * b) ^ 2 / (2 * (K : ℝ) * R ^ 2)) +
          Real.exp (-(δ - (K : ℝ) * b) ^ 2 / (2 * (K : ℝ) * R ^ 2)) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (-(δ - (K : ℝ) * b) ^ 2 / (2 * (K : ℝ) * R ^ 2)) := by ring

end MaximalTheorems

end MaximalHoeffding

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Three-state lazy random walk absorbed at the boundary `{0, 2}`:
`P 1 = (1/4, 1/2, 1/4)`, `P 0 = (1, 0, 0)`, `P 2 = (0, 0, 1)`. -/
noncomputable def walk3Matrix (x y : Fin 3) : ℝ :=
  if x = 1 then
    if y = 1 then (1 / 2 : ℝ) else (1 / 4 : ℝ)
  else if x = y then 1 else 0

/-- `walk3Matrix` is row-stochastic. -/
theorem isStochasticMatrix_walk3Matrix : Kernel.IsStochasticMatrix walk3Matrix := by
  rw [isStochasticMatrix_iff_finite]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · unfold walk3Matrix; split_ifs <;> norm_num
  · fin_cases x <;> simp [walk3Matrix, Fin.sum_univ_three]; norm_num

/-- Non-constant function `i ↦ (i : ℝ)` is harmonic on `D = {1}` for `walk3Matrix`, so its
stopped expectation started at `1` equals `1`. -/
theorem finitePathExpect_stopped_walk3Matrix (K : ℕ) :
    finitePathExpect walk3Matrix K 1 (fun ω ↦ ((ω (stoppedPathIndex {1} ω)).val : ℝ)) = 1 := by
  have hu := finitePathExpect_stopped_of_isHarmonic isStochasticMatrix_walk3Matrix {1}
    (fun i : Fin 3 ↦ (i.val : ℝ)) (fun x hx ↦ ?_) K 1
  · simpa using hu
  · rw [Finset.mem_singleton] at hx
    subst hx
    simp [walk3Matrix, Fin.sum_univ_three]
    norm_num

/-- Geometric hitting bound on `walk3Matrix` with `D = {1}`, `Γ = {0, 2}`, and `p₀ = 1 / 2`. -/
theorem finitePathProb_stay_in_sdiff_walk3Matrix_le (K : ℕ) :
    finitePathProb walk3Matrix K 1
      {ω : Fin (K + 1) → Fin 3 | ∀ t : Fin (K + 1), ω t ∈ ({1} : Finset (Fin 3)) ∧
        ω t ∉ ({0, 2} : Finset (Fin 3))} ≤ (1 / 2 : ℝ) ^ K := by
  have h := finitePathProb_stay_in_sdiff_le isStochasticMatrix_walk3Matrix
    ({1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) (p₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
    (fun x hx _ ↦ by
      rw [Finset.mem_singleton] at hx
      subst hx
      simp [walk3Matrix]
      norm_num)
    K 1
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  exact h

/-- Maximal Azuma--Hoeffding bound on `walk3Matrix` for `φ i = (i : ℝ)` (`b = 0`, `R = 1`). -/
theorem finitePathProb_exists_abs_stopped_sub_ge_walk3Matrix_le {K : ℕ} (hK : 0 < K)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    finitePathProb walk3Matrix K 1 {ω : Fin (K + 1) → Fin 3 |
      ∃ t : Fin (K + 1), δ ≤ |stoppedValue {1} t ω (fun i ↦ (i.val : ℝ)) - 1|} ≤
      2 * Real.exp (-δ ^ 2 / (2 * (K : ℝ))) := by
  have h := finitePathProb_exists_abs_stopped_sub_ge_le isStochasticMatrix_walk3Matrix
    ({1} : Finset (Fin 3)) (fun i : Fin 3 ↦ (i.val : ℝ)) (R := 1) (b := 0)
    zero_lt_one le_rfl hK 1 (by simpa using hδ)
    (fun x hx y _ ↦ by
      rw [Finset.mem_singleton] at hx; subst hx
      fin_cases y <;> norm_num)
    (fun x hx ↦ by
      rw [Finset.mem_singleton] at hx; subst hx
      simp [walk3Matrix, Fin.sum_univ_three]
      norm_num)
  simpa using h

/-- Maximal Azuma--Hoeffding bound with strictly positive drift `b = 1 / 4` and step `R = 2`
on `walk3Matrix` for `φ = ![0, 1, 3]`. -/
theorem finitePathProb_exists_abs_stopped_sub_ge_walk3Matrix_drift_le {K : ℕ} (hK : 0 < K)
    {δ : ℝ} (hδ : (K : ℝ) * (1 / 4 : ℝ) ≤ δ) :
    finitePathProb walk3Matrix K 1 {ω : Fin (K + 1) → Fin 3 |
      ∃ t : Fin (K + 1), δ ≤ |stoppedValue {1} t ω (![0, 1, 3] : Fin 3 → ℝ) - 1|} ≤
      2 * Real.exp (-(δ - (K : ℝ) * (1 / 4 : ℝ)) ^ 2 / (8 * (K : ℝ))) := by
  have h := finitePathProb_exists_abs_stopped_sub_ge_le isStochasticMatrix_walk3Matrix
    ({1} : Finset (Fin 3)) (![0, 1, 3] : Fin 3 → ℝ) (R := 2) (b := 1 / 4)
    (by norm_num) (by norm_num) hK 1 hδ
    (fun x hx y _ ↦ by
      rw [Finset.mem_singleton] at hx; subst hx
      fin_cases y <;> norm_num)
    (fun x hx ↦ by
      rw [Finset.mem_singleton] at hx; subst hx
      simp [walk3Matrix, Fin.sum_univ_three]
      norm_num)
  have h1 : (![0, 1, 3] : Fin 3 → ℝ) 1 = 1 := rfl
  have h8 : 2 * (K : ℝ) * (2 : ℝ) ^ 2 = 8 * (K : ℝ) := by ring
  simpa [h1, h8] using h

/-- Three-state stochastic matrix with an absorbing state `1` inside `D = {1, 2}` while
state `2` hits `Γ = {0}` with probability `1 / 2`. -/
noncomputable def absorbingMidMatrix (x y : Fin 3) : ℝ :=
  if x = 2 then
    if y = 0 ∨ y = 2 then (1 / 2 : ℝ) else 0
  else if x = y then 1 else 0

/-- `absorbingMidMatrix` is row-stochastic. -/
theorem isStochasticMatrix_absorbingMidMatrix :
    Kernel.IsStochasticMatrix absorbingMidMatrix := by
  rw [isStochasticMatrix_iff_finite]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · unfold absorbingMidMatrix; split_ifs <;> norm_num
  · fin_cases x <;> simp [absorbingMidMatrix, Fin.sum_univ_three]; norm_num

/-- Negative/sharpness witness: if the hitting probability lower bound `p₀ = 1 / 2` fails at the
absorbing state `1 ∈ D \ Γ`, then the `1`-step avoidance probability equals
`1 > (1 - 1 / 2) ^ 1`. -/
theorem absorbingMidMatrix_stay_in_sdiff_gt :
    (1 - (1 / 2 : ℝ)) ^ 1 <
      finitePathProb absorbingMidMatrix 1 1
        {ω : Fin 2 → Fin 3 | ∀ t : Fin 2, ω t ∈ ({1, 2} : Finset (Fin 3)) ∧
          ω t ∉ ({0} : Finset (Fin 3))} := by
  rw [finitePathProb_eq_expect_ite, finitePathExpect_succ_cons]
  have heq1 : finitePathExpect absorbingMidMatrix 0 1 (fun ω' ↦
      if ∀ t : Fin 2,
        Fin.cons (α := fun _ ↦ Fin 3) 1 ω' t ∈ ({1, 2} : Finset (Fin 3)) ∧
        Fin.cons (α := fun _ ↦ Fin 3) 1 ω' t ∉ ({0} : Finset (Fin 3))
      then 1 else 0) = 1 := by
    rw [finitePathExpect_zero_horizon]
    have hmem : ∀ t : Fin 2,
        Fin.cons (α := fun _ ↦ Fin 3) 1 (fun _ ↦ 1) t ∈ ({1, 2} : Finset (Fin 3)) ∧
        Fin.cons (α := fun _ ↦ Fin 3) 1 (fun _ ↦ 1) t ∉ ({0} : Finset (Fin 3)) := fun t ↦ by
      fin_cases t <;> simp
    split_ifs with h
    · rfl
    · exact absurd hmem h
  have hsum :
      ∑ x₁ : Fin 3, absorbingMidMatrix 1 x₁ * finitePathExpect absorbingMidMatrix 0 x₁ (fun ω' ↦
        if ∀ t : Fin 2,
          Fin.cons (α := fun _ ↦ Fin 3) 1 ω' t ∈ ({1, 2} : Finset (Fin 3)) ∧
          Fin.cons (α := fun _ ↦ Fin 3) 1 ω' t ∉ ({0} : Finset (Fin 3))
        then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 3)]
    · rw [heq1, mul_one]; simp [absorbingMidMatrix]
    · intro x₁ _ hx₁
      have h0 : absorbingMidMatrix 1 x₁ = 0 := by
        simp [absorbingMidMatrix, hx₁.symm]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  norm_num

/-- Two-state deterministic flip matrix on `Fin 2`. -/
noncomputable def flip2Matrix (x y : Fin 2) : ℝ := if x ≠ y then 1 else 0

/-- `flip2Matrix` is row-stochastic. -/
theorem isStochasticMatrix_flip2Matrix : Kernel.IsStochasticMatrix flip2Matrix := by
  rw [isStochasticMatrix_iff_finite]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · unfold flip2Matrix; split_ifs <;> norm_num
  · fin_cases x <;> simp [flip2Matrix, Fin.sum_univ_two]

/-- Sharpness witness for `stoppedPathIndex`: when `D = {0, 1}` overlaps `Γ = {0}`,
a `2`-step walk from `1` visits `0 ∈ Γ` at step `1` and returns to `1 ∈ D \ Γ` at step `2`,
so `stoppedPathIndex D` gives `1 > (1 - 1) ^ 2` while `stoppedPathIndex (D \ Γ)` gives `0`. -/
theorem flip2Matrix_stopped_mem_gt :
    (1 - (1 : ℝ)) ^ 2 <
      finitePathProb flip2Matrix 2 1
        {ω : Fin 3 → Fin 2 |
          ω (stoppedPathIndex ({0, 1} : Finset (Fin 2)) ω) ∈ ({0, 1} : Finset (Fin 2)) ∧
          ω (stoppedPathIndex ({0, 1} : Finset (Fin 2)) ω) ∉ ({0} : Finset (Fin 2))} := by
  rw [finitePathProb_eq_expect_ite, finitePathExpect_succ_cons, Fin.sum_univ_two]
  have h1 : flip2Matrix 1 1 = 0 := by simp [flip2Matrix]
  have h10 : flip2Matrix 1 0 = 1 := by simp [flip2Matrix]
  rw [h1, zero_mul, add_zero, h10, one_mul, finitePathExpect_succ_cons, Fin.sum_univ_two]
  have h00 : flip2Matrix 0 0 = 0 := by simp [flip2Matrix]
  have h01 : flip2Matrix 0 1 = 1 := by simp [flip2Matrix]
  rw [h00, zero_mul, zero_add, h01, one_mul, finitePathExpect_zero_horizon]
  have hstop : stoppedPathIndex ({0, 1} : Finset (Fin 2))
      (Fin.cons (α := fun _ ↦ Fin 2) 1
        (Fin.cons (α := fun _ ↦ Fin 2) 0 (fun _ : Fin 1 ↦ (1 : Fin 2)))) = 2 := by
    simp [stoppedPathIndex_zero]
  have hval : Fin.cons (α := fun _ ↦ Fin 2) 1
      (Fin.cons (α := fun _ ↦ Fin 2) 0 (fun _ : Fin 1 ↦ (1 : Fin 2))) 2 = 1 := rfl
  rw [hstop, hval]
  norm_num

end Witnesses

end ProbabilityTheory
