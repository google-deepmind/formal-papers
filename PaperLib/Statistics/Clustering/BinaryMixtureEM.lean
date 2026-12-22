/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Two-Component Bernoulli Product Mixtures and Population EM

Population theory for symmetric two-component Bernoulli product mixtures over arbitrary finite index
types `{ι : Type*} [Fintype ι]`, modeling conditionally independent binary observations under a
balanced binary latent class variable (the homogeneous-observer Dawid–Skene model). All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Statistics.binaryMixturePosProb`, `Statistics.binaryMixtureNegProb`: positive-class and
  negative-class conditional product weights over `{ι : Type*} [Fintype ι]`.
* `Statistics.binaryMixtureProb`: symmetric two-component Bernoulli product mixture probability mass
  function `(binaryMixturePosProb x r + binaryMixtureNegProb x r) / 2`.
* `Statistics.binaryMixturePosteriorNeg`: posterior negative-class responsibility given an
  observation vector `r : ι → Bool`.
* `Statistics.binaryMixtureEM`, `Statistics.binaryMixtureEMDrift`: population
  expectation–maximization update operator and mean-field drift `binaryMixtureEM π x - x`.
* `Statistics.BinaryMixtureEMEquilibriumConjecture`: canonical open equilibrium classification
  conjecture on `Fin n` (`3 ≤ n`) asserting that the only interior fixed points of
  `binaryMixtureEM π` are `π`, `1 - π`, and `(1 / 2, ..., 1 / 2)`.

## Main results

* `Statistics.binaryMixtureProb_compl_param`, `Statistics.binaryMixtureProb_compl_obs`,
  `Statistics.binaryMixtureProb_nonneg`, `Statistics.binaryMixtureProb_pos`,
  `Statistics.sum_binaryMixtureProb_eq_one`, `Statistics.sum_binaryMixtureProb_pair`:
  label-flip and observation-flip symmetries, positivity, normalization, and pairwise marginals.
* `Statistics.binaryMixtureProb_eq_iff`: identifiability up to global label flip `x = π` or
  `x = 1 - π` whenever `3 ≤ Fintype.card ι` and `∀ i, π i ≠ 1 / 2`.
* `Statistics.ite_binaryMixturePosteriorNeg_eq`,
  `Statistics.binaryMixtureEM_eq_sum_likelihoodFactor`: `±1` likelihood-difference representation
  for `x ∈ (0, 1)^ι`.
* `Statistics.binaryMixtureEM_mem_Ioo`, `Statistics.binaryMixtureEMDrift_eq_zero_iff`,
  `Statistics.binaryMixtureEM_congr_prob`, `Statistics.binaryMixtureEM_self`,
  `Statistics.binaryMixtureEM_compl`, `Statistics.binaryMixtureEM_const_half`: interior invariance
  of `(0, 1)^ι` and universal fixed points `π`, `1 - π`, and `(1 / 2, ..., 1 / 2)`.
* `Statistics.exists_extra_fixedPoint_fin_two`,
  `Statistics.exists_extra_fixedPoint_when_two_coords_eq_half`: sharpness counterexamples on
  `Fin 2` and on `Fin 3` with two coordinates equal to `1 / 2`.
* `Statistics.binaryMixtureEM_comp_equiv`,
  `Statistics.BinaryMixtureEMEquilibriumConjecture.eq_of_fintype`,
  `Statistics.BinaryMixtureEMEquilibriumConjecture.fixedPointSet_eq`: bijection equivariance and
  universe-polymorphic transfer of `Statistics.BinaryMixtureEMEquilibriumConjecture` to arbitrary
  `[Fintype ι] [DecidableEq ι]`.

## References

* A. P. Dawid and A. M. Skene, "Maximum likelihood estimation of observer error-rates using the EM
  algorithm", *J. Roy. Statist. Soc. Ser. C (Applied Statistics)* **28**(1) (1979), 20–28,
  `doi:10.2307/2346806`.
* A. P. Dempster, N. M. Laird, and D. B. Rubin, "Maximum likelihood from incomplete data via the
  EM algorithm", *J. Roy. Statist. Soc. Ser. B* **39**(1) (1977), 1–38,
  `doi:10.1111/j.2517-6161.1977.tb01600.x`.
* Y. Zhang, X. Chen, D. Zhou, and M. I. Jordan, "Spectral methods meet EM: a provably optimal
  algorithm for crowdsourcing", `arXiv:1406.3824` (2014), `doi:10.48550/arxiv.1406.3824`.
* Ashwin Verma, Soheil Mohajer, Behrouz Touri, *Multi-Agent Fact Checking*, arXiv:2503.02116
  (2025) (source licensed under CC BY 4.0).

## Tags

expectation-maximization, Dawid-Skene, Bernoulli mixture, identifiability, population EM
-/

public section

namespace Statistics

/-! ### Symmetric two-component Bernoulli product mixture -/

section MixtureDefs

variable {ι : Type*} [Fintype ι]

/-- Positive-class conditional product probability `∏ i, (if r i then 1 - x i else x i)` of
observing `r : ι → Bool` under coordinatewise error rates `x : ι → ℝ`. -/
@[expose] noncomputable def binaryMixturePosProb (x : ι → ℝ) (r : ι → Bool) : ℝ :=
  ∏ i : ι, if r i then 1 - x i else x i

/-- Definitional equality for `Statistics.binaryMixturePosProb`. -/
theorem binaryMixturePosProb_def (x : ι → ℝ) (r : ι → Bool) :
    binaryMixturePosProb x r = ∏ i : ι, if r i then 1 - x i else x i := by rfl

/-- Negative-class conditional product probability `∏ i, (if r i then x i else 1 - x i)` of
observing `r : ι → Bool` under coordinatewise error rates `x : ι → ℝ`. -/
@[expose] noncomputable def binaryMixtureNegProb (x : ι → ℝ) (r : ι → Bool) : ℝ :=
  ∏ i : ι, if r i then x i else 1 - x i

/-- Definitional equality for `Statistics.binaryMixtureNegProb`. -/
theorem binaryMixtureNegProb_def (x : ι → ℝ) (r : ι → Bool) :
    binaryMixtureNegProb x r = ∏ i : ι, if r i then x i else 1 - x i := by rfl

/-- Symmetric two-component Bernoulli product mixture probability mass function
`(binaryMixturePosProb x r + binaryMixtureNegProb x r) / 2`. -/
@[expose] noncomputable def binaryMixtureProb (x : ι → ℝ) (r : ι → Bool) : ℝ :=
  (binaryMixturePosProb x r + binaryMixtureNegProb x r) / 2

/-- Definitional equality for `Statistics.binaryMixtureProb`. -/
theorem binaryMixtureProb_def (x : ι → ℝ) (r : ι → Bool) :
    binaryMixtureProb x r = (binaryMixturePosProb x r + binaryMixtureNegProb x r) / 2 := by rfl

private lemma binaryMixturePosProb_compl_param (x : ι → ℝ) (r : ι → Bool) :
    binaryMixturePosProb (fun i ↦ 1 - x i) r = binaryMixtureNegProb x r :=
  Finset.prod_congr rfl fun i _ ↦ by cases r i <;> simp

private lemma binaryMixtureNegProb_compl_param (x : ι → ℝ) (r : ι → Bool) :
    binaryMixtureNegProb (fun i ↦ 1 - x i) r = binaryMixturePosProb x r :=
  Finset.prod_congr rfl fun i _ ↦ by cases r i <;> simp

private lemma binaryMixturePosProb_compl_obs (x : ι → ℝ) (r : ι → Bool) :
    binaryMixturePosProb x (fun i ↦ !r i) = binaryMixtureNegProb x r := by
  rw [binaryMixturePosProb_def, binaryMixtureNegProb_def]
  exact Finset.prod_congr rfl fun i _ ↦ by cases r i <;> rfl

private lemma binaryMixtureNegProb_compl_obs (x : ι → ℝ) (r : ι → Bool) :
    binaryMixtureNegProb x (fun i ↦ !r i) = binaryMixturePosProb x r := by
  rw [binaryMixtureNegProb_def, binaryMixturePosProb_def]
  exact Finset.prod_congr rfl fun i _ ↦ by cases r i <;> rfl

/-- Global label-flip invariance `P(1 - x, r) = P(x, r)` of `Statistics.binaryMixtureProb`. -/
@[simp]
theorem binaryMixtureProb_compl_param (x : ι → ℝ) (r : ι → Bool) :
    binaryMixtureProb (fun i ↦ 1 - x i) r = binaryMixtureProb x r := by
  rw [binaryMixtureProb_def, binaryMixtureProb_def, binaryMixturePosProb_compl_param,
    binaryMixtureNegProb_compl_param, add_comm]

/-- Global bit-flip invariance `P(x, !r) = P(x, r)` of `Statistics.binaryMixtureProb`. -/
@[simp]
theorem binaryMixtureProb_compl_obs (x : ι → ℝ) (r : ι → Bool) :
    binaryMixtureProb x (fun i ↦ !r i) = binaryMixtureProb x r := by
  rw [binaryMixtureProb_def, binaryMixtureProb_def, binaryMixturePosProb_compl_obs,
    binaryMixtureNegProb_compl_obs, add_comm]

private lemma binaryMixturePosProb_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (r : ι → Bool) : 0 ≤ binaryMixturePosProb x r :=
  Finset.prod_nonneg fun i _ ↦ by cases r i <;> simp <;> linarith [(hx i).1, (hx i).2]

private lemma binaryMixtureNegProb_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (r : ι → Bool) : 0 ≤ binaryMixtureNegProb x r :=
  Finset.prod_nonneg fun i _ ↦ by cases r i <;> simp <;> linarith [(hx i).1, (hx i).2]

private lemma binaryMixturePosProb_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i ∧ x i < 1)
    (r : ι → Bool) : 0 < binaryMixturePosProb x r :=
  Finset.prod_pos fun i _ ↦ by cases r i <;> simp <;> linarith [(hx i).1, (hx i).2]

private lemma binaryMixtureNegProb_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i ∧ x i < 1)
    (r : ι → Bool) : 0 < binaryMixtureNegProb x r :=
  Finset.prod_pos fun i _ ↦ by cases r i <;> simp <;> linarith [(hx i).1, (hx i).2]

/-- Nonnegativity of `Statistics.binaryMixtureProb` when all error rates lie in `[0, 1]`. -/
theorem binaryMixtureProb_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (r : ι → Bool) :
    0 ≤ binaryMixtureProb x r := by
  rw [binaryMixtureProb_def]
  linarith [binaryMixturePosProb_nonneg hx r, binaryMixtureNegProb_nonneg hx r]

/-- Strict positivity of `Statistics.binaryMixtureProb` when all error rates lie in `(0, 1)`. -/
theorem binaryMixtureProb_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i ∧ x i < 1) (r : ι → Bool) :
    0 < binaryMixtureProb x r := by
  rw [binaryMixtureProb_def]
  linarith [binaryMixturePosProb_pos hx r, binaryMixtureNegProb_pos hx r]

end MixtureDefs

section MixtureMarginals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_prod_bool (w : ι → Bool → ℝ) :
    (∑ r : ι → Bool, ∏ k : ι, w k (r k)) = ∏ k : ι, (w k false + w k true) := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Fintype.sum_bool, add_comm]

private lemma sum_prod_unit_bool {u : ι → Bool → ℝ} (hu : ∀ k, u k false + u k true = 1) :
    (∑ r : ι → Bool, ∏ k : ι, u k (r k)) = 1 := by
  rw [sum_prod_bool]
  exact Finset.prod_eq_one fun k _ ↦ hu k

private lemma sum_filter_single_prod_unit_bool {u : ι → Bool → ℝ}
    (hu : ∀ k, u k false + u k true = 1) (i : ι) :
    (∑ r : ι → Bool, if r i = true then ∏ k : ι, u k (r k) else 0) = u i true := by
  let w : ι → Bool → ℝ := fun k b ↦ if k = i then (if b = true then u k true else 0) else u k b
  have hpoint : ∀ r : ι → Bool,
      (if r i = true then ∏ k : ι, u k (r k) else 0) = ∏ k : ι, w k (r k) := fun r ↦ by
    by_cases hri : r i = true
    · rw [ite_eq_left hri]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rcases eq_or_ne k i with rfl | hki <;> simp [w, *]
    · rw [ite_eq_right hri, eq_comm]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, hri])
  simp_rw [hpoint]
  rw [sum_prod_bool, Finset.prod_eq_single i (fun k _ hki ↦ by simp [w, hki, hu k])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [w]

private lemma sum_filter_pair_prod_unit_bool {u : ι → Bool → ℝ}
    (hu : ∀ k, u k false + u k true = 1) {i j : ι} (hij : i ≠ j) :
    (∑ r ∈ Finset.univ.filter (fun r : ι → Bool ↦ r i = true ∧ r j = true),
        ∏ k : ι, u k (r k)) = u i true * u j true := by
  rw [Finset.sum_filter]
  let w : ι → Bool → ℝ :=
    fun k b ↦ if k = i ∨ k = j then (if b = true then u k true else 0) else u k b
  have hpoint : ∀ r : ι → Bool,
      (if r i = true ∧ r j = true then ∏ k : ι, u k (r k) else 0) =
        ∏ k : ι, w k (r k) := fun r ↦ by
    by_cases hr : r i = true ∧ r j = true
    · rw [ite_eq_left hr]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rcases eq_or_ne k i with rfl | hki
      · simp [w, hr.1]
      · rcases eq_or_ne k j with rfl | hkj <;> simp [w, hr.2, *]
    · rw [ite_eq_right hr, eq_comm]
      by_cases hri : r i = true
      · have hrj : r j ≠ true := fun hrj ↦ hr ⟨hri, hrj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [w, hrj])
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, hri])
  simp_rw [hpoint]
  rw [sum_prod_bool]
  have hsub : (∏ k : ι, (w k false + w k true)) =
      ∏ k ∈ ({i, j} : Finset ι), (w k false + w k true) := by
    refine (Finset.prod_subset (Finset.subset_univ ({i, j} : Finset ι)) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [w, hk.1, hk.2, hu k]
  rw [hsub, Finset.prod_pair hij]
  simp [w]

/-- Total probability normalization `∑ r : ι → Bool, binaryMixtureProb x r = 1`. -/
theorem sum_binaryMixtureProb_eq_one (x : ι → ℝ) :
    ∑ r : ι → Bool, binaryMixtureProb x r = 1 := by
  simp only [binaryMixtureProb_def, add_div, Finset.sum_add_distrib, ← Finset.sum_div,
    binaryMixturePosProb_def, binaryMixtureNegProb_def]
  rw [sum_prod_unit_bool (u := fun i b ↦ if b then 1 - x i else x i) (fun i ↦ by simp),
    sum_prod_unit_bool (u := fun i b ↦ if b then x i else 1 - x i) (fun i ↦ by simp)]
  norm_num

/-- Pairwise marginal probability `P(r_i = true, r_j = true)` for distinct coordinates `i ≠ j`. -/
theorem sum_binaryMixtureProb_pair (x : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    (∑ r ∈ Finset.univ.filter (fun r : ι → Bool ↦ r i = true ∧ r j = true),
        binaryMixtureProb x r) =
      (x i * x j + (1 - x i) * (1 - x j)) / 2 := by
  simp only [binaryMixtureProb_def, add_div, Finset.sum_add_distrib, ← Finset.sum_div,
    binaryMixturePosProb_def, binaryMixtureNegProb_def]
  have hpos := sum_filter_pair_prod_unit_bool
    (u := fun k b ↦ if b then 1 - x k else x k) (fun k ↦ by simp) hij
  have hneg := sum_filter_pair_prod_unit_bool
    (u := fun k b ↦ if b then x k else 1 - x k) (fun k ↦ by simp) hij
  simp only [↓reduceIte] at hpos hneg
  rw [hpos, hneg]
  ring

end MixtureMarginals

section MixtureIdentifiability

variable {ι : Type*} [Fintype ι]

/-- **Identifiability up to global label flip**: when `3 ≤ Fintype.card ι` and `π i ≠ 1 / 2` for
every coordinate `i`, the symmetric two-component Bernoulli product mixture distribution of `x`
coincides with that of `π` if and only if `x = π` or `x = fun i ↦ 1 - π i`. -/
theorem binaryMixtureProb_eq_iff (hcard : 3 ≤ Fintype.card ι) {π x : ι → ℝ}
    (hπ_half : ∀ i, π i ≠ 1 / 2) :
    (∀ r : ι → Bool, binaryMixtureProb x r = binaryMixtureProb π r) ↔
      x = π ∨ x = fun i ↦ 1 - π i := by
  classical
  constructor
  · intro hprob
    -- Step 1: Center coordinates at `1 / 2` and match off-diagonal products `u_i u_j = v_i v_j`.
    let u : ι → ℝ := fun k ↦ x k - 1 / 2
    let v : ι → ℝ := fun k ↦ π k - 1 / 2
    have hv : ∀ k, v k ≠ 0 := fun k ↦ sub_ne_zero.mpr (hπ_half k)
    have hpair : ∀ {k₁ k₂ : ι}, k₁ ≠ k₂ → u k₁ * u k₂ = v k₁ * v k₂ := fun {k₁ k₂} hne ↦ by
      have hsum : (∑ r ∈ Finset.univ.filter (fun r : ι → Bool ↦ r k₁ = true ∧ r k₂ = true),
            binaryMixtureProb x r) =
          ∑ r ∈ Finset.univ.filter (fun r : ι → Bool ↦ r k₁ = true ∧ r k₂ = true),
            binaryMixtureProb π r := Finset.sum_congr rfl fun r _ ↦ hprob r
      rw [sum_binaryMixtureProb_pair x hne, sum_binaryMixtureProb_pair π hne] at hsum
      have hx_id : u k₁ * u k₂ + 1 / 4 = (x k₁ * x k₂ + (1 - x k₁) * (1 - x k₂)) / 2 := by
        dsimp only [u]; ring
      have hπ_id : v k₁ * v k₂ + 1 / 4 = (π k₁ * π k₂ + (1 - π k₁) * (1 - π k₂)) / 2 := by
        dsimp only [v]; ring
      linarith
    -- Step 2: Use three distinct coordinates `a, b, c` to deduce `u_a = ε v_a` with `ε ∈ {1, -1}`.
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let a : ι := e ⟨0, by omega⟩
    let b : ι := e ⟨1, by omega⟩
    let c : ι := e ⟨2, by omega⟩
    have hab : a ≠ b := fun h ↦ by have := e.injective h; simp at this
    have hac : a ≠ c := fun h ↦ by have := e.injective h; simp at this
    have hbc : b ≠ c := fun h ↦ by have := e.injective h; simp at this
    have hprod_zero : (u a - v a) * (u a + v a) * (v b * v c) = 0 := by
      calc (u a - v a) * (u a + v a) * (v b * v c)
          = (u a * u b) * (u a * u c) - v a ^ 2 * (v b * v c) := by rw [← hpair hbc]; ring
        _ = (v a * v b) * (v a * v c) - v a ^ 2 * (v b * v c) := by rw [hpair hab, hpair hac]
        _ = 0 := by ring
    have hsq : (u a - v a) * (u a + v a) = 0 :=
      (mul_eq_zero.mp hprod_zero).resolve_right (mul_ne_zero (hv b) (hv c))
    obtain ⟨ε, hε, hua⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ u a = ε * v a := by
      rcases mul_eq_zero.mp hsq with hpos | hneg
      · exact ⟨1, Or.inl rfl, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    -- Step 3: Propagate the common sign `ε` from `a` to every coordinate `i`.
    have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hui : ∀ i, u i = ε * v i := fun i ↦ by
      rcases eq_or_ne i a with rfl | hia
      · exact hua
      · have hprod := hpair (Ne.symm hia)
        have hmul : v a * u i = v a * (ε * v i) := by
          calc v a * u i = (ε * ε) * v a * u i := by rw [hε_sq, one_mul]
            _ = ε * ((ε * v a) * u i) := by ring
            _ = ε * (v a * v i) := by rw [← hua, hprod]
            _ = v a * (ε * v i) := by ring
        exact mul_left_cancel₀ (hv a) hmul
    rcases hε with rfl | rfl
    · left; ext i; have hi := hui i; dsimp only [u, v] at hi; linarith
    · right; ext i; have hi := hui i; dsimp only [u, v] at hi; linarith
  · rintro (rfl | rfl)
    · exact fun _ ↦ rfl
    · exact fun r ↦ binaryMixtureProb_compl_param π r

end MixtureIdentifiability

/-! ### Population expectation–maximization operator and fixed points -/

section PosteriorDef

variable {ι : Type*} [Fintype ι]

/-- Posterior responsibility of the negative latent component given observation `r : ι → Bool`
under parameter vector `x : ι → ℝ`. -/
@[expose] noncomputable def binaryMixturePosteriorNeg (x : ι → ℝ) (r : ι → Bool) : ℝ :=
  binaryMixtureNegProb x r / (binaryMixturePosProb x r + binaryMixtureNegProb x r)

/-- Definitional equality for `Statistics.binaryMixturePosteriorNeg`. -/
theorem binaryMixturePosteriorNeg_def (x : ι → ℝ) (r : ι → Bool) :
    binaryMixturePosteriorNeg x r =
      binaryMixtureNegProb x r / (binaryMixturePosProb x r + binaryMixtureNegProb x r) := by rfl

/-- Pointwise algebraic identity expressing the posterior M-step weight in `±1`
likelihood-difference form for `x ∈ (0, 1)^ι`. -/
theorem ite_binaryMixturePosteriorNeg_eq {x : ι → ℝ} (hx : ∀ j, 0 < x j ∧ x j < 1)
    (r : ι → Bool) (i : ι) :
    (if r i then binaryMixturePosteriorNeg x r else 1 - binaryMixturePosteriorNeg x r) =
      (1 + ((binaryMixtureNegProb x r - binaryMixturePosProb x r) /
        (2 * binaryMixtureProb x r)) * (if r i then (1 : ℝ) else -1)) / 2 := by
  have hsum_ne : binaryMixturePosProb x r + binaryMixtureNegProb x r ≠ 0 :=
    (add_pos (binaryMixturePosProb_pos hx r) (binaryMixtureNegProb_pos hx r)).ne'
  rw [binaryMixturePosteriorNeg_def, binaryMixtureProb_def]
  have htwo : 2 * ((binaryMixturePosProb x r + binaryMixtureNegProb x r) / 2) =
      binaryMixturePosProb x r + binaryMixtureNegProb x r := by ring
  rw [htwo]
  cases r i <;> simp <;> field_simp [hsum_ne] <;> ring

end PosteriorDef

section PopulationEM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Population expectation–maximization update map (homogeneous Dawid–Skene M-step under population
observation law `binaryMixtureProb π`). -/
@[expose] noncomputable def binaryMixtureEM (π x : ι → ℝ) (i : ι) : ℝ :=
  ∑ r : ι → Bool,
    binaryMixtureProb π r *
      (if r i then binaryMixturePosteriorNeg x r else 1 - binaryMixturePosteriorNeg x r)

/-- Function-level definitional equality for `Statistics.binaryMixtureEM`. -/
theorem binaryMixtureEM_def (π x : ι → ℝ) :
    binaryMixtureEM π x = fun i ↦
      ∑ r : ι → Bool,
        binaryMixtureProb π r *
          (if r i then binaryMixturePosteriorNeg x r else 1 - binaryMixturePosteriorNeg x r) := by
  rfl

/-- Coordinatewise evaluation of `Statistics.binaryMixtureEM`. -/
theorem binaryMixtureEM_apply (π x : ι → ℝ) (i : ι) :
    binaryMixtureEM π x i =
      ∑ r : ι → Bool,
        binaryMixtureProb π r *
          (if r i then binaryMixturePosteriorNeg x r else 1 - binaryMixturePosteriorNeg x r) := by
  rfl

/-- Population expectation–maximization mean-field drift `binaryMixtureEM π x - x`. -/
@[expose] noncomputable def binaryMixtureEMDrift (π x : ι → ℝ) (i : ι) : ℝ :=
  binaryMixtureEM π x i - x i

/-- Function-level definitional equality for `Statistics.binaryMixtureEMDrift`. -/
theorem binaryMixtureEMDrift_def (π x : ι → ℝ) :
    binaryMixtureEMDrift π x = fun i ↦ binaryMixtureEM π x i - x i := by rfl

/-- Coordinatewise evaluation of `Statistics.binaryMixtureEMDrift`. -/
@[simp, grind =]
theorem binaryMixtureEMDrift_apply (π x : ι → ℝ) (i : ι) :
    binaryMixtureEMDrift π x i = binaryMixtureEM π x i - x i := by rfl

/-- Representation of `Statistics.binaryMixtureEM` via normalized likelihood differences and `±1`
observation signs for `x ∈ (0, 1)^ι`. -/
theorem binaryMixtureEM_eq_sum_likelihoodFactor (π : ι → ℝ) {x : ι → ℝ}
    (hx : ∀ j, 0 < x j ∧ x j < 1) (i : ι) :
    binaryMixtureEM π x i =
      ∑ r : ι → Bool,
        binaryMixtureProb π r *
          ((1 + ((binaryMixtureNegProb x r - binaryMixturePosProb x r) /
            (2 * binaryMixtureProb x r)) * (if r i then (1 : ℝ) else -1)) / 2) := by
  rw [binaryMixtureEM_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [ite_binaryMixturePosteriorNeg_eq hx r i]

/-- If `π₁` and `π₂` induce the same observation law `binaryMixtureProb`, then their population EM
operators coincide everywhere. -/
theorem binaryMixtureEM_congr_prob {π₁ π₂ : ι → ℝ}
    (hprob : ∀ r : ι → Bool, binaryMixtureProb π₁ r = binaryMixtureProb π₂ r) (x : ι → ℝ) :
    binaryMixtureEM π₁ x = binaryMixtureEM π₂ x := by
  ext i; simp only [binaryMixtureEM_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hprob r]

/-- Interior invariance of `(0, 1)^ι` under `Statistics.binaryMixtureEM` for any `π ∈ [0, 1]^ι`. -/
theorem binaryMixtureEM_mem_Ioo {π x : ι → ℝ} (hπ : ∀ j, 0 ≤ π j ∧ π j ≤ 1)
    (hx : ∀ j, 0 < x j ∧ x j < 1) (i : ι) :
    0 < binaryMixtureEM π x i ∧ binaryMixtureEM π x i < 1 := by
  -- Step 1: Bound every posterior M-step weight strictly inside `(0, 1)`.
  let w : (ι → Bool) → ℝ :=
    fun r ↦ if r i then binaryMixturePosteriorNeg x r else 1 - binaryMixturePosteriorNeg x r
  have hw_Ioo : ∀ r : ι → Bool, 0 < w r ∧ w r < 1 := fun r ↦ by
    have hP := binaryMixturePosProb_pos hx r
    have hN := binaryMixtureNegProb_pos hx r
    have hPN : 0 < binaryMixturePosProb x r + binaryMixtureNegProb x r := add_pos hP hN
    have hγ_pos : 0 < binaryMixturePosteriorNeg x r := div_pos hN hPN
    have hγ_lt : binaryMixturePosteriorNeg x r < 1 := (div_lt_one hPN).mpr (by linarith)
    dsimp only [w]
    cases r i <;> simp <;> constructor <;> linarith
  -- Step 2: Select an observation `r₀` carrying positive population probability `P(π, r₀) > 0`.
  have hp_nonneg : ∀ r : ι → Bool, 0 ≤ binaryMixtureProb π r := binaryMixtureProb_nonneg hπ
  have hp_sum : ∑ r : ι → Bool, binaryMixtureProb π r = 1 := sum_binaryMixtureProb_eq_one π
  obtain ⟨r₀, hr₀, hpr₀⟩ : ∃ r ∈ (Finset.univ : Finset (ι → Bool)), 0 < binaryMixtureProb π r := by
    by_contra! hle
    linarith [Finset.sum_nonpos fun r hr ↦ hle r hr]
  -- Step 3: Conclude `0 < binaryMixtureEM π x i` and `0 < 1 - binaryMixtureEM π x i`.
  constructor
  · rw [binaryMixtureEM_apply]
    exact lt_of_lt_of_le (mul_pos hpr₀ (hw_Ioo r₀).1)
      (Finset.single_le_sum (fun r _ ↦ mul_nonneg (hp_nonneg r) (hw_Ioo r).1.le) hr₀)
  · have hdiff_pos : 0 < ∑ r : ι → Bool, binaryMixtureProb π r * (1 - w r) :=
      lt_of_lt_of_le (mul_pos hpr₀ (by linarith [(hw_Ioo r₀).2]))
        (Finset.single_le_sum
          (fun r _ ↦ mul_nonneg (hp_nonneg r) (by linarith [(hw_Ioo r).2])) hr₀)
    have hdiff_eq : (∑ r : ι → Bool, binaryMixtureProb π r * (1 - w r)) =
        1 - binaryMixtureEM π x i := by
      calc (∑ r : ι → Bool, binaryMixtureProb π r * (1 - w r))
          = (∑ r : ι → Bool, binaryMixtureProb π r) -
              ∑ r : ι → Bool, binaryMixtureProb π r * w r := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = 1 - binaryMixtureEM π x i := by rw [hp_sum, binaryMixtureEM_apply]
    linarith

/-- Equivalence between vanishing mean-field drift and fixed points of `binaryMixtureEM`. -/
@[simp, grind =]
theorem binaryMixtureEMDrift_eq_zero_iff (π x : ι → ℝ) :
    binaryMixtureEMDrift π x = 0 ↔ binaryMixtureEM π x = x := by
  simp [funext_iff, sub_eq_zero]

/-- Self-consistency fixed point: every `π ∈ (0, 1)^ι` is a fixed point of `binaryMixtureEM π`. -/
theorem binaryMixtureEM_self {π : ι → ℝ} (hπ : ∀ i, 0 < π i ∧ π i < 1) :
    binaryMixtureEM π π = π := by
  ext i
  rw [binaryMixtureEM_apply]
  -- Step 1: Simplify `P(π, r) * w_i(π, r)` into positive and negative conditional weights.
  have hterm : ∀ r : ι → Bool,
      binaryMixtureProb π r *
          (if r i then binaryMixturePosteriorNeg π r else 1 - binaryMixturePosteriorNeg π r) =
        (if r i = true then binaryMixtureNegProb π r else 0) / 2 +
          (if (!r i) = true then binaryMixturePosProb π r else 0) / 2 := fun r ↦ by
    have hPN : (binaryMixturePosProb π r + binaryMixtureNegProb π r) ≠ 0 :=
      (add_pos (binaryMixturePosProb_pos hπ r) (binaryMixtureNegProb_pos hπ r)).ne'
    rw [binaryMixtureProb_def, binaryMixturePosteriorNeg_def]
    cases r i
    · simp; field_simp [hPN]; ring
    · simp; field_simp [hPN]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div]
  -- Step 2: Evaluate both marginal sums as `π i` via coordinate-bit-flip involution.
  have hneg : (∑ r : ι → Bool, if r i = true then binaryMixtureNegProb π r else 0) = π i := by
    simp only [binaryMixtureNegProb_def]
    simpa using sum_filter_single_prod_unit_bool
      (u := fun k b ↦ if b then π k else 1 - π k) (fun k ↦ by simp) i
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun r j ↦ !r j, invFun := fun r j ↦ !r j
      left_inv := fun r ↦ by ext j; simp, right_inv := fun r ↦ by ext j; simp }
  have hpos : (∑ r : ι → Bool, if (!r i) = true then binaryMixturePosProb π r else 0) = π i := by
    rw [← Equiv.sum_comp flip]
    have hflip : ∀ r : ι → Bool,
        (if (!(flip r i)) = true then binaryMixturePosProb π (flip r) else 0) =
          if r i = true then binaryMixtureNegProb π r else 0 := fun r ↦ by
      change (if (!(!r i)) = true then binaryMixturePosProb π (fun j ↦ !r j) else 0) = _
      rw [Bool.not_not, binaryMixturePosProb_compl_obs]
    simp_rw [hflip]; exact hneg
  rw [hneg, hpos]; ring

/-- Label-flipped fixed point: for every `π ∈ (0, 1)^ι`, `1 - π` is a fixed point of
`binaryMixtureEM π`. -/
theorem binaryMixtureEM_compl {π : ι → ℝ} (hπ : ∀ i, 0 < π i ∧ π i < 1) :
    binaryMixtureEM π (fun i ↦ 1 - π i) = fun i ↦ 1 - π i := by
  rw [binaryMixtureEM_congr_prob (fun r ↦ (binaryMixtureProb_compl_param π r).symm)]
  exact binaryMixtureEM_self fun i ↦ ⟨by linarith [(hπ i).2], by linarith [(hπ i).1]⟩

/-- Uninformative midpoint fixed point: `(1 / 2, ..., 1 / 2)` is a fixed point of
`binaryMixtureEM π` for arbitrary `π : ι → ℝ`. -/
theorem binaryMixtureEM_const_half (π : ι → ℝ) :
    binaryMixtureEM π (fun _ ↦ (1 / 2 : ℝ)) = fun _ ↦ (1 / 2 : ℝ) := by
  ext i; rw [binaryMixtureEM_apply]
  have hhalf_prob : ∀ r : ι → Bool,
      binaryMixturePosProb (fun _ : ι ↦ (1 / 2 : ℝ)) r = (1 / 2 : ℝ) ^ Fintype.card ι ∧
      binaryMixtureNegProb (fun _ : ι ↦ (1 / 2 : ℝ)) r = (1 / 2 : ℝ) ^ Fintype.card ι := fun r ↦ by
    have hfac : ∀ j : ι, (if r j then (1 : ℝ) - 1 / 2 else 1 / 2) = 1 / 2 := fun j ↦ by
      cases r j <;> norm_num
    have hfac' : ∀ j : ι, (if r j then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun j ↦ by
      cases r j <;> norm_num
    refine ⟨?_, ?_⟩
    · rw [binaryMixturePosProb_def]; simp_rw [hfac, Finset.prod_const, Finset.card_univ]
    · rw [binaryMixtureNegProb_def]; simp_rw [hfac', Finset.prod_const, Finset.card_univ]
  have hweight : ∀ r : ι → Bool,
      (if r i then binaryMixturePosteriorNeg (fun _ : ι ↦ (1 / 2 : ℝ)) r
        else 1 - binaryMixturePosteriorNeg (fun _ : ι ↦ (1 / 2 : ℝ)) r) = 1 / 2 := fun r ↦ by
    obtain ⟨hP, hN⟩ := hhalf_prob r
    have hpow_ne : ((1 / 2 : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpost : binaryMixturePosteriorNeg (fun _ : ι ↦ (1 / 2 : ℝ)) r = 1 / 2 := by
      rw [binaryMixturePosteriorNeg_def, hP, hN]; field_simp [hpow_ne]; ring
    rw [hpost]; cases r i <;> norm_num
  simp_rw [hweight, ← Finset.sum_mul, sum_binaryMixtureProb_eq_one, one_mul]

end PopulationEM

/-! ### Sharpness counterexamples for `card ι = 2` and `π_i = 1 / 2` -/

section SharpnessCounterexamples

private lemma ne_of_coord_zero_ne {n : ℕ} [NeZero n] {f g : Fin n → ℝ} (h : f 0 ≠ g 0) :
    f ≠ g := fun hfg ↦ h (congr_fun hfg 0)

/-- **Sharpness of `3 ≤ card ι`**: on `Fin 2`, `π = ![1 / 4, 1 / 4]` satisfies
`π i ∈ (0, 1) \ {1 / 2}`, yet `x = ![1 / 6, 5 / 16] ∈ (0, 1)^2` is an interior fixed point of
`binaryMixtureEM π` distinct from `π`, `1 - π`, and `(1 / 2, 1 / 2)`. -/
theorem exists_extra_fixedPoint_fin_two :
    ∃ π x : Fin 2 → ℝ,
      (∀ i, 0 < π i ∧ π i < 1 ∧ π i ≠ 1 / 2) ∧
      (∀ i, 0 < x i ∧ x i < 1) ∧
      binaryMixtureEM π x = x ∧
      x ≠ π ∧ x ≠ (fun i ↦ 1 - π i) ∧ x ≠ (fun _ ↦ (1 / 2 : ℝ)) := by
  let π : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  let x : Fin 2 → ℝ := ![1 / 6, 5 / 16]
  have hπ : ∀ i, 0 < π i ∧ π i < 1 ∧ π i ≠ 1 / 2 := fun i ↦ by fin_cases i <;> norm_num [π]
  have hx : ∀ i, 0 < x i ∧ x i < 1 := fun i ↦ by fin_cases i <;> norm_num [x]
  have hprob : ∀ r : Fin 2 → Bool, binaryMixtureProb π r = binaryMixtureProb x r := fun r ↦ by
    simp only [binaryMixtureProb_def, binaryMixturePosProb_def, binaryMixtureNegProb_def,
      Fin.prod_univ_two]
    dsimp [π, x]; cases r 0 <;> cases r 1 <;> norm_num
  refine ⟨π, x, hπ, hx, (binaryMixtureEM_congr_prob hprob x).trans (binaryMixtureEM_self hx),
    ne_of_coord_zero_ne (by norm_num [π, x]),
    ne_of_coord_zero_ne (by norm_num [π, x]),
    ne_of_coord_zero_ne (by norm_num [x])⟩

/-- **Sharpness of `π_i ≠ 1 / 2`**: on `Fin 3`, `π = ![1 / 4, 1 / 2, 1 / 2] ∈ (0, 1)^3` has two
coordinates equal to `1 / 2`, and `x = ![1 / 3, 1 / 2, 1 / 2] ∈ (0, 1)^3` is an interior fixed
point of `binaryMixtureEM π` distinct from `π`, `1 - π`, and `(1 / 2, 1 / 2, 1 / 2)`. -/
theorem exists_extra_fixedPoint_when_two_coords_eq_half :
    ∃ π x : Fin 3 → ℝ,
      (∀ i, 0 < π i ∧ π i < 1) ∧
      π 0 ≠ 1 / 2 ∧ π 1 = 1 / 2 ∧ π 2 = 1 / 2 ∧
      (∀ i, 0 < x i ∧ x i < 1) ∧
      binaryMixtureEM π x = x ∧
      x ≠ π ∧ x ≠ (fun i ↦ 1 - π i) ∧ x ≠ (fun _ ↦ (1 / 2 : ℝ)) := by
  let π : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 2]
  let x : Fin 3 → ℝ := ![1 / 3, 1 / 2, 1 / 2]
  have hπ : ∀ i, 0 < π i ∧ π i < 1 := fun i ↦ by fin_cases i <;> norm_num [π]
  have hx : ∀ i, 0 < x i ∧ x i < 1 := fun i ↦ by fin_cases i <;> norm_num [x]
  have hprob : ∀ r : Fin 3 → Bool, binaryMixtureProb π r = binaryMixtureProb x r := fun r ↦ by
    simp only [binaryMixtureProb_def, binaryMixturePosProb_def, binaryMixtureNegProb_def,
      Fin.prod_univ_three]
    dsimp [π, x]; cases r 0 <;> cases r 1 <;> cases r 2 <;> norm_num
  refine ⟨π, x, hπ, by norm_num [π], rfl, rfl, hx,
    (binaryMixtureEM_congr_prob hprob x).trans (binaryMixtureEM_self hx),
    ne_of_coord_zero_ne (by norm_num [π, x]),
    ne_of_coord_zero_ne (by norm_num [π, x]),
    ne_of_coord_zero_ne (by norm_num [x])⟩

end SharpnessCounterexamples

/-! ### Population EM equilibrium classification conjecture and polymorphic transfer -/

section EquilibriumConjecture

/-- Conjecture that for `n ≥ 3` coordinates and true error rates `π_i ∈ (0, 1) \ {1 / 2}`, the
only interior fixed points `x ∈ (0, 1)^n` of the symmetric two-component Bernoulli product
mixture population EM operator `binaryMixtureEM π` are `π`, `1 - π`, and the uninformative
midpoint `(1 / 2, ..., 1 / 2)`. -/
@[expose] def BinaryMixtureEMEquilibriumConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ ⦃π x : Fin n → ℝ⦄,
    (∀ i, 0 < π i ∧ π i < 1 ∧ π i ≠ 1 / 2) →
    (∀ i, 0 < x i ∧ x i < 1) →
    binaryMixtureEM π x = x →
    x = π ∨ x = (fun i ↦ 1 - π i) ∨ x = (fun _ ↦ (1 / 2 : ℝ))

/-- Definitional equality for `Statistics.BinaryMixtureEMEquilibriumConjecture`. -/
theorem binaryMixtureEMEquilibriumConjecture_def :
    BinaryMixtureEMEquilibriumConjecture =
      (∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ ⦃π x : Fin n → ℝ⦄,
        (∀ i, 0 < π i ∧ π i < 1 ∧ π i ≠ 1 / 2) →
        (∀ i, 0 < x i ∧ x i < 1) →
        binaryMixtureEM π x = x →
        x = π ∨ x = (fun i ↦ 1 - π i) ∨ x = (fun _ ↦ (1 / 2 : ℝ))) := by rfl

/-- Logical equivalence unfolding `Statistics.BinaryMixtureEMEquilibriumConjecture`. -/
@[simp, grind =]
theorem binaryMixtureEMEquilibriumConjecture_iff :
    BinaryMixtureEMEquilibriumConjecture ↔
      ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ ⦃π x : Fin n → ℝ⦄,
        (∀ i, 0 < π i ∧ π i < 1 ∧ π i ≠ 1 / 2) →
        (∀ i, 0 < x i ∧ x i < 1) →
        binaryMixtureEM π x = x →
        x = π ∨ x = (fun i ↦ 1 - π i) ∨ x = (fun _ ↦ (1 / 2 : ℝ)) := by rfl

/-- Equivariance of `Statistics.binaryMixtureEM` under an equivalence `e : ι ≃ κ` of finite
coordinate index types. -/
theorem binaryMixtureEM_comp_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (π x : κ → ℝ) :
    binaryMixtureEM (π ∘ e) (x ∘ e) = binaryMixtureEM π x ∘ e := by
  let eBool : (ι → Bool) ≃ (κ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have heBool_apply : ∀ (r : ι → Bool) (i : ι), eBool r (e i) = r i := fun r i ↦ by
    simp [eBool, Equiv.arrowCongr]
  have hpos : ∀ (y : κ → ℝ) (r : ι → Bool),
      binaryMixturePosProb (y ∘ e) r = binaryMixturePosProb y (eBool r) := fun y r ↦ by
    rw [binaryMixturePosProb_def, binaryMixturePosProb_def, ← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [heBool_apply, Function.comp_apply]
  have hneg : ∀ (y : κ → ℝ) (r : ι → Bool),
      binaryMixtureNegProb (y ∘ e) r = binaryMixtureNegProb y (eBool r) := fun y r ↦ by
    rw [binaryMixtureNegProb_def, binaryMixtureNegProb_def, ← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [heBool_apply, Function.comp_apply]
  have hprob : ∀ r : ι → Bool, binaryMixtureProb (π ∘ e) r = binaryMixtureProb π (eBool r) :=
    fun r ↦ by rw [binaryMixtureProb_def, binaryMixtureProb_def, hpos, hneg]
  have hpost : ∀ r : ι → Bool,
      binaryMixturePosteriorNeg (x ∘ e) r = binaryMixturePosteriorNeg x (eBool r) :=
    fun r ↦ by rw [binaryMixturePosteriorNeg_def, binaryMixturePosteriorNeg_def, hpos, hneg]
  ext i
  rw [Function.comp_apply, binaryMixtureEM_apply, binaryMixtureEM_apply, ← Equiv.sum_comp eBool]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hprob, hpost, heBool_apply]

/-- Universe-polymorphic transfer of `Statistics.BinaryMixtureEMEquilibriumConjecture` to an
arbitrary finite index type `{ι : Type*} [Fintype ι] [DecidableEq ι]` with `3 ≤ Fintype.card ι`. -/
theorem BinaryMixtureEMEquilibriumConjecture.eq_of_fintype
    (hConj : BinaryMixtureEMEquilibriumConjecture) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 3 ≤ Fintype.card ι) {π x : ι → ℝ}
    (hπ : ∀ i, 0 < π i ∧ π i < 1 ∧ π i ≠ 1 / 2)
    (hx : ∀ i, 0 < x i ∧ x i < 1) (hfix : binaryMixtureEM π x = x) :
    x = π ∨ x = (fun i ↦ 1 - π i) ∨ x = (fun _ ↦ (1 / 2 : ℝ)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfix' : binaryMixtureEM (π ∘ e) (x ∘ e) = x ∘ e := by
    rw [binaryMixtureEM_comp_equiv e π x, hfix]
  have hcancel : ∀ {f g : ι → ℝ}, f ∘ e = g ∘ e → f = g := fun {f g} hfg ↦ by
    ext i; simpa using congr_fun hfg (e.symm i)
  rcases hConj hcard (fun j ↦ hπ (e j)) (fun j ↦ hx (e j)) hfix' with h1 | h2 | h3
  · exact Or.inl (hcancel h1)
  · exact Or.inr (Or.inl (hcancel h2))
  · exact Or.inr (Or.inr (hcancel h3))

/-- Under `Statistics.BinaryMixtureEMEquilibriumConjecture`, for any `[Fintype ι] [DecidableEq ι]`
with `3 ≤ Fintype.card ι` and `π_i ∈ (0, 1) \ {1 / 2}`, the interior fixed-point set of
`binaryMixtureEM π` equals `{π, fun i ↦ 1 - π i, fun _ ↦ 1 / 2}`. -/
theorem BinaryMixtureEMEquilibriumConjecture.fixedPointSet_eq
    (hConj : BinaryMixtureEMEquilibriumConjecture) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 3 ≤ Fintype.card ι) {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i ∧ π i < 1 ∧ π i ≠ 1 / 2) :
    {x : ι → ℝ | (∀ i, 0 < x i ∧ x i < 1) ∧ binaryMixtureEM π x = x} =
      {π, fun i ↦ 1 - π i, fun _ ↦ (1 / 2 : ℝ)} := by
  have hπ_Ioo : ∀ i, 0 < π i ∧ π i < 1 := fun i ↦ ⟨(hπ i).1, (hπ i).2.1⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hfix⟩ ↦ hConj.eq_of_fintype hcard hπ hx hfix, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨hπ_Ioo, binaryMixtureEM_self hπ_Ioo⟩
  · exact ⟨fun i ↦ ⟨by linarith [(hπ i).2.1], by linarith [(hπ i).1]⟩, binaryMixtureEM_compl hπ_Ioo⟩
  · exact ⟨fun _ ↦ by norm_num, binaryMixtureEM_const_half π⟩

end EquilibriumConjecture

end Statistics
