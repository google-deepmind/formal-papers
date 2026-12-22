/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete-Time Linear Time-Varying Perturbations and Schur Recurrences

This module develops discrete-time state transition matrices on `ℤ`, Kreisselmeier's exponential
stability theorem for slowly time-varying linear systems with small-in-average perturbations, and
elementary linear-factor bounds for scalar Schur difference equations. All results are proved
unconditionally under standard Lean axioms:

1. **Discrete-time state transition matrix (`Dynamics.discreteTransition`)**: forward product
   $\Phi_A(t, \tau) = A(t - 1) \cdots A(\tau)$ for $t \ge \tau$ on `ℤ`, with `@[simp]` base/step
   equations, forward cocycle identity `Dynamics.discreteTransition_mul`, trajectory representation
   `Dynamics.discreteTransition_mulVec`, and a block-product perturbation estimate
   `Dynamics.norm_discreteTransition_add_mul_pow_le`.
2. **Kreisselmeier's LTV stability theorem (`Dynamics.kreisselmeierGainBound`,
   `Dynamics.kreisselmeier_discreteTransition_bound`,
   `Dynamics.exists_kreisselmeier_discreteTransition_bound`)**: if $A(t)$ satisfies uniform
   frozen-time decay $\|A(t)^k\| \le \gamma_1 \sigma^k$, variations $\|A(k+1) - A(k)\|$ and
   perturbations $\|\Delta(k)\|$ satisfy quadratic-root average bounds with coefficients
   $(\alpha_0, \alpha_1, \alpha_2)$ and $(\beta_0, \beta_1, \beta_2)$, and
   $\alpha_2 + \beta_2 / N < (\rho / \gamma_1^{1/N} - \sigma) / (N \gamma_1)$ for some
   $\rho \in (\sigma, 1)$ and $N \ge 1$, then for all $t \ge \tau \ge t_0$,
   $\|\Phi_{A+\Delta}(t, \tau)\| \le \overline{\gamma} \rho^{t - \tau}$, where
   $\overline{\gamma} = [(\gamma_1 + \sum_{i=0}^2 \beta_i) / \rho]^N
   \max\{1, \sup_{j \ge 1} q(j)^{jN}\}$.
3. **Scalar Schur difference-operator bounds (`Dynamics.exists_bound_of_schur_recurrence`,
   `Dynamics.tendsto_zero_of_schur_recurrence_tendsto_zero`)**: exponential growth bounds and
   asymptotic decay to zero for scalar recurrences whose characteristic polynomial has all
   complex roots inside an open disk.

## Main definitions

- `Dynamics.discreteTransition`: forward state transition matrix on `ℤ`.
- `Dynamics.kreisselmeierBlockRatio`: block contraction ratio $q(j)$ in Kreisselmeier's LTV
  stability bound.
- `Dynamics.kreisselmeierGainBound`: explicit prefactor-and-supremum constant $\overline{\gamma}$.

## Main results

- `Dynamics.discreteTransition_self`, `Dynamics.discreteTransition_succ`,
  `Dynamics.discreteTransition_succ_right`, `Dynamics.discreteTransition_mul`,
  `Dynamics.discreteTransition_mulVec`, `Dynamics.norm_discreteTransition_add_mul_pow_le`.
- `Dynamics.bddAbove_kreisselmeierBlockTerm`, `Dynamics.kreisselmeierGainBound_pos`,
  `Dynamics.kreisselmeier_discreteTransition_bound`,
  `Dynamics.exists_kreisselmeier_discreteTransition_bound`.
- `Dynamics.exists_bound_of_schur_recurrence`,
  `Dynamics.tendsto_zero_of_schur_recurrence_tendsto_zero`.

## References

- G. Kreisselmeier, *Adaptive control of a class of slowly time-varying plants*,
  Systems & Control Letters **8** (1986), no. 2, 97–103.
- P. A. Ioannou and J. Sun, *Robust Adaptive Control*, Prentice-Hall, 1996
  (discrete-time Kreisselmeier LTV stability lemma and Schur recurrence decay).
* Mohamad T. Shahab, *Adaptive Control with Set-Point Tracking and Linear-like Closed-loop
  Behavior*, arXiv:2508.12225 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Polynomial
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Dynamics

/-! ### 1. Discrete-Time State Transition Matrix on `ℤ` -/

section TransitionMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Forward state transition matrix $\Phi_A(t, \tau) = A(t - 1) \cdots A(\tau)$ for $t \ge \tau$
on $\mathbb{Z}$ (and $1$ for $t < \tau$). -/
@[expose] def discreteTransition (A : ℤ → Matrix n n ℝ) (t τ : ℤ) : Matrix n n ℝ :=
  if τ ≤ t then Nat.rec (1 : Matrix n n ℝ) (fun m acc ↦ A (τ + m) * acc) (t - τ).toNat else 1

/-- Definitional unfolding of `Dynamics.discreteTransition`. -/
theorem discreteTransition_def (A : ℤ → Matrix n n ℝ) (t τ : ℤ) :
    discreteTransition A t τ =
      if τ ≤ t then Nat.rec (1 : Matrix n n ℝ) (fun m acc ↦ A (τ + m) * acc) (t - τ).toNat
      else 1 :=
  rfl

/-- At equal times `t = τ`, the state transition matrix is the identity matrix. -/
@[simp, grind =]
lemma discreteTransition_self (A : ℤ → Matrix n n ℝ) (τ : ℤ) :
    discreteTransition A τ τ = 1 := by
  simp [discreteTransition]

private lemma discreteTransition_of_le (A : ℤ → Matrix n n ℝ) {t τ : ℤ} (h : τ ≤ t) :
    discreteTransition A t τ =
      Nat.rec (1 : Matrix n n ℝ) (fun m acc ↦ A (τ + m) * acc) (t - τ).toNat := by
  simp only [discreteTransition, h, ↓reduceIte]

/-- One-step forward transition law: $\Phi_A(t + 1, \tau) = A(t) \Phi_A(t, \tau)$ for
$\tau \le t$. -/
@[simp, grind =]
lemma discreteTransition_succ (A : ℤ → Matrix n n ℝ) {t τ : ℤ} (h : τ ≤ t) :
    discreteTransition A (t + 1) τ = A t * discreteTransition A t τ := by
  have h1 : τ ≤ t + 1 := by omega
  rw [discreteTransition_of_le A h1, discreteTransition_of_le A h]
  have hk : (t + 1 - τ).toNat = (t - τ).toNat + 1 := by omega
  have hadd : τ + ((t - τ).toNat : ℤ) = t := by omega
  have hstep : Nat.rec (1 : Matrix n n ℝ) (fun m acc ↦ A (τ + m) * acc) ((t - τ).toNat + 1) =
      A (τ + ((t - τ).toNat : ℤ)) *
        Nat.rec (1 : Matrix n n ℝ) (fun m acc ↦ A (τ + m) * acc) (t - τ).toNat := rfl
  rw [hk, hstep, hadd]

/-- Right-splitting transition law: $\Phi_A(t + 1, \tau) = \Phi_A(t + 1, \tau + 1) A(\tau)$ for
$\tau \le t$. -/
lemma discreteTransition_succ_right (A : ℤ → Matrix n n ℝ) {t τ : ℤ} (h : τ ≤ t) :
    discreteTransition A (t + 1) τ = discreteTransition A (t + 1) (τ + 1) * A τ := by
  have hrec : ∀ k : ℕ, ∀ s : ℤ,
      discreteTransition A (s + (k + 1 : ℕ)) s =
        discreteTransition A (s + (k + 1 : ℕ)) (s + 1) * A s := by
    intro k
    induction k with
    | zero =>
      intro s
      simp [discreteTransition_succ A le_rfl]
    | succ k ih =>
      intro s
      have hs1 : s ≤ s + ((k + 1 : ℕ) : ℤ) := by omega
      have hs2 : s + 1 ≤ s + ((k + 1 : ℕ) : ℤ) := by omega
      have heq : s + ((k + 2 : ℕ) : ℤ) = (s + ((k + 1 : ℕ) : ℤ)) + 1 := by omega
      rw [heq, discreteTransition_succ A hs1, discreteTransition_succ A hs2, ih s,
        Matrix.mul_assoc]
  have h1 : t + 1 = τ + (((t - τ).toNat + 1 : ℕ) : ℤ) := by omega
  rw [h1]
  exact hrec (t - τ).toNat τ

/-- Semigroup cocycle property: $\Phi_A(t, s) \Phi_A(s, \tau) = \Phi_A(t, \tau)$ for
$\tau \le s \le t$. -/
lemma discreteTransition_mul (A : ℤ → Matrix n n ℝ) {t s τ : ℤ} (hst : τ ≤ s) (hts : s ≤ t) :
    discreteTransition A t s * discreteTransition A s τ = discreteTransition A t τ := by
  have hrec : ∀ k : ℕ, discreteTransition A (s + k) s * discreteTransition A s τ =
      discreteTransition A (s + k) τ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : s ≤ s + (k : ℤ) := by omega
      have h2 : τ ≤ s + (k : ℤ) := by omega
      have heq : s + ((k + 1 : ℕ) : ℤ) = (s + (k : ℤ)) + 1 := by omega
      rw [heq, discreteTransition_succ A h1, discreteTransition_succ A h2, Matrix.mul_assoc, ih]
  have ht : t = s + ((t - s).toNat : ℤ) := by omega
  rw [ht]
  exact hrec (t - s).toNat

/-- State trajectory representation: if $x(s + 1) = A(s) x(s)$ for all $s \ge \tau$, then
$x(t) = \Phi_A(t, \tau) x(\tau)$ for all $t \ge \tau$. -/
theorem discreteTransition_mulVec (A : ℤ → Matrix n n ℝ) (x : ℤ → n → ℝ) (τ : ℤ)
    (hx : ∀ s ≥ τ, x (s + 1) = A s *ᵥ x s) {t : ℤ} (ht : τ ≤ t) :
    x t = discreteTransition A t τ *ᵥ x τ := by
  have hrec : ∀ k : ℕ, x (τ + k) = discreteTransition A (τ + k) τ *ᵥ x τ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : τ ≤ τ + (k : ℤ) := by omega
      have heq : τ + ((k + 1 : ℕ) : ℤ) = (τ + (k : ℤ)) + 1 := by omega
      rw [heq, hx _ hk, discreteTransition_succ A hk, ih, Matrix.mulVec_mulVec]
  have ht' : t = τ + ((t - τ).toNat : ℤ) := by omega
  rw [ht']
  exact hrec (t - τ).toNat

/-- Block-product perturbation bound: if $\|M^p\| \le \gamma_1 \sigma^p$ for all $p \in \mathbb{N}$,
then for every $s \in \mathbb{Z}$ and $m, p \in \mathbb{N}$,
$\|\Phi_{A + \Delta}(s + m, s) M^p\| \le \gamma_1 \sigma^p \prod_{k=0}^{m-1}
(\sigma + \gamma_1 \|(A(s + k) - M) + \Delta(s + k)\|)$. -/
theorem norm_discreteTransition_add_mul_pow_le (A Δ : ℤ → Matrix n n ℝ) (M : Matrix n n ℝ)
    {γ₁ σ : ℝ} (hσ : 0 ≤ σ) (hM : ∀ p : ℕ, ‖M ^ p‖ ≤ γ₁ * σ ^ p) (s : ℤ) (m p : ℕ) :
    ‖discreteTransition (fun k ↦ A k + Δ k) (s + m) s * M ^ p‖ ≤
      γ₁ * σ ^ p * ∏ k ∈ Finset.range m, (σ + γ₁ * ‖(A (s + k) - M) + Δ (s + k)‖) := by
  induction m generalizing s p with
  | zero =>
    simpa using hM p
  | succ m ih =>
    have hsm : s ≤ s + (m : ℤ) := by omega
    have heq1 : s + ((m + 1 : ℕ) : ℤ) = (s + (m : ℤ)) + 1 := by omega
    have heq2 : (s + (m : ℤ)) + 1 = (s + 1) + (m : ℤ) := by omega
    rw [heq1, discreteTransition_succ_right (fun k ↦ A k + Δ k) hsm, heq2]
    set Φ := discreteTransition (fun k ↦ A k + Δ k) ((s + 1) + m) (s + 1)
    set E := (A s - M) + Δ s
    have hdecomp : Φ * (A s + Δ s) * M ^ p = Φ * M ^ (p + 1) + (Φ * M ^ 0) * E * M ^ p := by
      have hAs : A s + Δ s = M + E := by simp only [E]; abel
      rw [hAs, pow_zero, Matrix.mul_one, pow_succ']
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have hnorm : ‖Φ * (A s + Δ s) * M ^ p‖ ≤
        ‖Φ * M ^ (p + 1)‖ + ‖Φ * M ^ 0‖ * ‖E‖ * ‖M ^ p‖ := by
      calc ‖Φ * (A s + Δ s) * M ^ p‖
          = ‖Φ * M ^ (p + 1) + (Φ * M ^ 0) * E * M ^ p‖ := by rw [hdecomp]
        _ ≤ ‖Φ * M ^ (p + 1)‖ + ‖(Φ * M ^ 0) * E * M ^ p‖ := norm_add_le _ _
        _ ≤ ‖Φ * M ^ (p + 1)‖ + ‖Φ * M ^ 0‖ * ‖E‖ * ‖M ^ p‖ := by
            gcongr
            exact (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have h1 := ih (s + 1) (p + 1)
    have h2 := ih (s + 1) 0
    have h3 := hM p
    have hprod_nonneg :
        0 ≤ ∏ k ∈ Finset.range m, (σ + γ₁ * ‖(A (s + 1 + k) - M) + Δ (s + 1 + k)‖) := by
      refine Finset.prod_nonneg fun k _ ↦ ?_
      have hγ₁ : 0 ≤ γ₁ := by simpa using hM 0 |>.trans' (norm_nonneg _)
      exact add_nonneg hσ (mul_nonneg hγ₁ (norm_nonneg _))
    have hcomb : ‖Φ * (A s + Δ s) * M ^ p‖ ≤
        γ₁ * σ ^ p * ((σ + γ₁ * ‖E‖) *
          ∏ k ∈ Finset.range m, (σ + γ₁ * ‖(A (s + 1 + k) - M) + Δ (s + 1 + k)‖)) := by
      calc ‖Φ * (A s + Δ s) * M ^ p‖
          ≤ ‖Φ * M ^ (p + 1)‖ + ‖Φ * M ^ 0‖ * ‖E‖ * ‖M ^ p‖ := hnorm
        _ ≤ γ₁ * σ ^ (p + 1) *
              ∏ k ∈ Finset.range m, (σ + γ₁ * ‖(A (s + 1 + k) - M) + Δ (s + 1 + k)‖) +
            (γ₁ * σ ^ 0 *
              ∏ k ∈ Finset.range m, (σ + γ₁ * ‖(A (s + 1 + k) - M) + Δ (s + 1 + k)‖)) *
              ‖E‖ * (γ₁ * σ ^ p) := by
            refine add_le_add h1 ?_
            refine mul_le_mul ?_ h3 (norm_nonneg _) ?_
            · exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
            · exact mul_nonneg (mul_nonneg (by simpa using (norm_nonneg _).trans (hM 0))
                hprod_nonneg) (norm_nonneg _)
        _ = γ₁ * σ ^ p * ((σ + γ₁ * ‖E‖) *
              ∏ k ∈ Finset.range m, (σ + γ₁ * ‖(A (s + 1 + k) - M) + Δ (s + 1 + k)‖)) := by
            rw [pow_succ, pow_zero, mul_one]
            ring
    refine hcomb.trans_eq ?_
    congr 1
    rw [Finset.prod_range_succ']
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk : s + ((k + 1 : ℕ) : ℤ) = s + 1 + (k : ℤ) := by omega
      rw [hk]
    · simp [E]

end TransitionMatrix

/-! ### 2. Kreisselmeier's LTV Stability Theorem -/

section Kreisselmeier

private lemma l2_opNorm_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

private lemma prod_le_div_card_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / s.card) ^ s.card := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have ham := Real.geom_mean_le_arith_mean s (fun _ ↦ (1 : ℝ)) f
    (fun _ _ ↦ zero_le_one) (by simpa using hcard_pos) hf
  simp only [Real.rpow_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at ham
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg hf) _) ham s.card
  rwa [← Real.rpow_natCast _ s.card, ← Real.rpow_mul (Finset.prod_nonneg hf),
    inv_mul_cancel₀ hcard_pos.ne', Real.rpow_one] at hpow

/-- Block contraction ratio in Kreisselmeier's LTV stability bound for block index `j ≥ 1`. -/
@[expose] def kreisselmeierBlockRatio (σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ) (N j : ℕ) : ℝ :=
  (γ₁ ^ ((N : ℝ)⁻¹) / ρ) *
    (σ + γ₁ * ((N * α₀ + β₀) * ((j * N : ℕ) : ℝ) ^ (-1 : ℝ) +
      (N * α₁ + β₁) * ((j * N : ℕ) : ℝ) ^ ((-1 : ℝ) / 2) +
      (N * α₂ + β₂)))

/-- Definitional unfolding of `Dynamics.kreisselmeierBlockRatio`. -/
theorem kreisselmeierBlockRatio_def (σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ) (N j : ℕ) :
    kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j =
      (γ₁ ^ ((N : ℝ)⁻¹) / ρ) *
        (σ + γ₁ * ((N * α₀ + β₀) * ((j * N : ℕ) : ℝ) ^ (-1 : ℝ) +
          (N * α₁ + β₁) * ((j * N : ℕ) : ℝ) ^ ((-1 : ℝ) / 2) +
          (N * α₂ + β₂))) :=
  rfl

private lemma kreisselmeierBlockRatio_nonneg {σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ}
    (hσ : 0 ≤ σ) (hγ₁ : 0 ≤ γ₁) (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hρ : 0 < ρ) (N j : ℕ) :
    0 ≤ kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j := by
  rw [kreisselmeierBlockRatio_def]
  positivity

private lemma tendsto_kreisselmeierBlockRatio {σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ} {N : ℕ}
    (hN : 0 < N) :
    Tendsto (fun j : ℕ ↦ kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) atTop
      (𝓝 ((γ₁ ^ ((N : ℝ)⁻¹) / ρ) * (σ + γ₁ * (N * α₂ + β₂)))) := by
  have hcast : Tendsto (fun j : ℕ ↦ ((j * N : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    exact tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_right N hab)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hN⟩
  have hr0 : Tendsto (fun j : ℕ ↦ ((j * N : ℕ) : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop zero_lt_one).comp hcast
  have hr1 : Tendsto (fun j : ℕ ↦ ((j * N : ℕ) : ℝ) ^ ((-1 : ℝ) / 2)) atTop (𝓝 0) := by
    rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num]
    exact (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hcast
  have hsum : Tendsto
      (fun j : ℕ ↦ (N * α₀ + β₀) * ((j * N : ℕ) : ℝ) ^ (-1 : ℝ) +
        (N * α₁ + β₁) * ((j * N : ℕ) : ℝ) ^ ((-1 : ℝ) / 2) +
        (N * α₂ + β₂))
      atTop (𝓝 (N * α₂ + β₂)) := by
    simpa using ((hr0.const_mul ((N : ℝ) * α₀ + β₀)).add
      (hr1.const_mul ((N : ℝ) * α₁ + β₁))).add (tendsto_const_nhds (x := (N : ℝ) * α₂ + β₂))
  exact ((hsum.const_mul γ₁).const_add σ).const_mul (γ₁ ^ ((N : ℝ)⁻¹) / ρ)

/-- Under Kreisselmeier's asymptotic smallness condition
$\alpha_2 + \beta_2 / N < (\rho / \gamma_1^{1/N} - \sigma) / (N \gamma_1)$, the sequence
$j \mapsto q(j)^{jN}$ is bounded above on $\mathbb{N}$. -/
theorem bddAbove_kreisselmeierBlockTerm {σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ} {N : ℕ}
    (hσ : 0 ≤ σ) (hγ₁ : 1 < γ₁) (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hρ : 0 < ρ) (hN : 0 < N)
    (hcond : α₂ + β₂ / N < (ρ / γ₁ ^ ((N : ℝ)⁻¹) - σ) / (N * γ₁)) :
    BddAbove (Set.range fun j : ℕ ↦
      (kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N)) := by
  set L := (γ₁ ^ ((N : ℝ)⁻¹) / ρ) * (σ + γ₁ * (N * α₂ + β₂))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hγ₁_pos : 0 < γ₁ := zero_lt_one.trans hγ₁
  have hroot_pos : 0 < γ₁ ^ ((N : ℝ)⁻¹) := Real.rpow_pos_of_pos hγ₁_pos _
  have hL_lt : L < 1 := by
    have h1 : N * α₂ + β₂ < (ρ / γ₁ ^ ((N : ℝ)⁻¹) - σ) / γ₁ := by
      have hm := mul_lt_mul_of_pos_left hcond hNpos
      have hne : (N : ℝ) ≠ 0 := hNpos.ne'
      calc (N : ℝ) * α₂ + β₂ = (N : ℝ) * (α₂ + β₂ / N) := by field_simp
        _ < (N : ℝ) * ((ρ / γ₁ ^ ((N : ℝ)⁻¹) - σ) / ((N : ℝ) * γ₁)) := hm
        _ = (ρ / γ₁ ^ ((N : ℝ)⁻¹) - σ) / γ₁ := by field_simp
    have h2 : σ + γ₁ * (N * α₂ + β₂) < ρ / γ₁ ^ ((N : ℝ)⁻¹) := by
      have hm := mul_lt_mul_of_pos_left h1 hγ₁_pos
      rw [mul_div_cancel₀ _ hγ₁_pos.ne'] at hm
      linarith
    have hm := mul_lt_mul_of_pos_left h2 (div_pos hroot_pos hρ)
    have hdiv : (γ₁ ^ ((N : ℝ)⁻¹) / ρ) * (ρ / γ₁ ^ ((N : ℝ)⁻¹)) = 1 := by field_simp
    rwa [hdiv] at hm
  have hlim := tendsto_kreisselmeierBlockRatio (σ := σ) (γ₁ := γ₁) (α₀ := α₀) (α₁ := α₁)
    (α₂ := α₂) (β₀ := β₀) (β₁ := β₁) (β₂ := β₂) (ρ := ρ) hN
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hL_lt))
  set f : ℕ → ℝ := fun j ↦ (kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N)
  refine ⟨max 1 ((Finset.range (J + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos J)⟩ f), ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases hj : j < J + 1
  · exact le_max_of_le_right (Finset.le_sup' f (Finset.mem_range.mpr hj))
  · have hj' : J ≤ j := by omega
    have hq_nonneg := kreisselmeierBlockRatio_nonneg hσ hγ₁_pos.le hα₀ hα₁ hα₂ hβ₀ hβ₁ hβ₂ hρ N j
    have hq_le : kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j ≤ 1 := (hJ j hj').le
    exact le_max_of_le_left (pow_le_one₀ hq_nonneg hq_le)

/-- Explicit prefactor-and-supremum constant in Kreisselmeier's LTV stability bound:
$\overline{\gamma} = \left[\frac{\gamma_1 + \sum_{i=0}^2 \beta_i}{\rho}\right]^N
\max\bigl\{1, \sup_{j \ge 1} q(j)^{jN}\bigr\}$. -/
@[expose] def kreisselmeierGainBound (σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ) (N : ℕ) : ℝ :=
  ((γ₁ + β₀ + β₁ + β₂) / ρ) ^ N *
    max 1 (⨆ j : ℕ+, (kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N : ℕ))

/-- Definitional unfolding of `Dynamics.kreisselmeierGainBound`. -/
theorem kreisselmeierGainBound_def (σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ) (N : ℕ) :
    kreisselmeierGainBound σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N =
      ((γ₁ + β₀ + β₁ + β₂) / ρ) ^ N *
        max 1 (⨆ j : ℕ+,
          (kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N : ℕ)) :=
  rfl

/-- Positivity of `Dynamics.kreisselmeierGainBound`. -/
theorem kreisselmeierGainBound_pos {σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ}
    (hγ₁ : 1 < γ₁) (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hρ : 0 < ρ) (N : ℕ) :
    0 < kreisselmeierGainBound σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N := by
  rw [kreisselmeierGainBound_def]
  have h1 : 0 < (γ₁ + β₀ + β₁ + β₂) / ρ := by positivity
  have h2 : 0 < max 1
      (⨆ j : ℕ+, (kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N : ℕ)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact mul_pos (pow_pos h1 N) h2

private lemma sum_sub_frozen_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℤ → Matrix n n ℝ) (s : ℤ) (k N : ℕ) (hk : k < N) :
    ‖A (s + k) - A s‖ ≤ ∑ u ∈ Finset.range N, ‖A (s + (u + 1 : ℕ)) - A (s + u)‖ := by
  have htele : A (s + k) - A s =
      ∑ u ∈ Finset.range k, (A (s + (u + 1 : ℕ)) - A (s + u)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.lt_of_succ_lt hk)]
      abel
  rw [htele]
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le)
    (fun _ _ _ ↦ norm_nonneg _)

private lemma sum_Ico_add_nat {α : Type*} [AddCommMonoid α] (f : ℤ → α) (τ : ℤ) (m : ℕ) :
    ∑ k ∈ Finset.Ico τ (τ + (m : ℤ)), f k = ∑ k ∈ Finset.range m, f (τ + (k : ℤ)) := by
  have hIco : Finset.Ico τ (τ + (m : ℤ)) =
      (Finset.range m).image (fun k : ℕ ↦ τ + (k : ℤ)) := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun h ↦ ⟨(z - τ).toNat, by omega, by omega⟩,
      fun ⟨k, hk, hkz⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIco, Finset.sum_image (fun _ _ _ _ hab ↦ by omega)]

private lemma sum_range_mul {α : Type*} [AddCommMonoid α] (g : ℕ → α) (m N : ℕ) :
    ∑ x ∈ Finset.range (m * N), g x =
      ∑ b ∈ Finset.range m, ∑ k ∈ Finset.range N, g (b * N + k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **Kreisselmeier's LTV Exponential Stability Theorem**:
Let $x(t+1) = [A(t) + \Delta(t)] x(t)$ on $\mathbb{Z}$ with $t \ge t_0$. Suppose
$\sigma \in (0, 1)$, $\gamma_1 > 1$, $\alpha_i, \beta_i \ge 0$ ($i = 0, 1, 2$),
$\rho \in (\sigma, 1)$, and $N \ge 1$ satisfy:
1. $\|A(t)^k\| \le \gamma_1 \sigma^k$ for all $t \ge t_0$ and $k \in \mathbb{N}$;
2. $\sum_{k=\tau}^{t-1} \|A(k+1) - A(k)\| \le \alpha_0 + \alpha_1 (t - \tau)^{1/2} +
   \alpha_2 (t - \tau)$ and $\sum_{k=\tau}^{t-1} \|\Delta(k)\| \le \beta_0 +
   \beta_1 (t - \tau)^{1/2} + \beta_2 (t - \tau)$ for all $t > \tau \ge t_0$;
3. $\alpha_2 + \beta_2 / N < (\rho / \gamma_1^{1/N} - \sigma) / (N \gamma_1)$.
Then for all $t \ge \tau \ge t_0$,
$\|\Phi_{A + \Delta}(t, \tau)\| \le \overline{\gamma} \rho^{t - \tau}$, where
$\overline{\gamma} = \bigl[(\gamma_1 + \sum_{i=0}^2 \beta_i) / \rho\bigr]^N
\max\bigl\{1, \sup_{j \ge 1} q(j)^{jN}\bigr\}$. -/
theorem kreisselmeier_discreteTransition_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : ℤ → Matrix n n ℝ) (t₀ : ℤ)
    {σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ} {N : ℕ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hγ₁ : 1 < γ₁)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hA_pow : ∀ t ≥ t₀, ∀ k : ℕ, ‖A t ^ k‖ ≤ γ₁ * σ ^ k)
    (hA_var : ∀ t τ : ℤ, t₀ ≤ τ → τ < t →
      ∑ k ∈ Finset.Ico τ t, ‖A (k + 1) - A k‖ ≤
        α₀ + α₁ * ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + α₂ * ((t - τ : ℤ) : ℝ))
    (hΔ_sum : ∀ t τ : ℤ, t₀ ≤ τ → τ < t →
      ∑ k ∈ Finset.Ico τ t, ‖Δ k‖ ≤
        β₀ + β₁ * ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + β₂ * ((t - τ : ℤ) : ℝ))
    (hρ : ρ ∈ Set.Ioo σ 1) (hN : 0 < N)
    (hcond : α₂ + β₂ / N < (ρ / γ₁ ^ ((N : ℝ)⁻¹) - σ) / (N * γ₁))
    {t τ : ℤ} (ht₀ : t₀ ≤ τ) (hτt : τ ≤ t) :
    ‖discreteTransition (fun k ↦ A k + Δ k) t τ‖ ≤
      kreisselmeierGainBound σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N * ρ ^ (t - τ) := by
  set F : ℤ → Matrix n n ℝ := fun k ↦ A k + Δ k
  have hσ_pos : 0 < σ := hσ.1
  have hσ_lt : σ < 1 := hσ.2
  have hρ_pos : 0 < ρ := hσ_pos.trans hρ.1
  have hρ_lt : ρ < 1 := hρ.2
  have hγ₁_pos : 0 < γ₁ := zero_lt_one.trans hγ₁
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbdd := bddAbove_kreisselmeierBlockTerm hσ_pos.le hγ₁ hα₀ hα₁ hα₂ hβ₀ hβ₁ hβ₂ hρ_pos hN hcond
  set S_sup := max 1
    (⨆ j : ℕ+, (kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N : ℕ))
  have hS_ge_one : 1 ≤ S_sup := le_max_left _ _
  have hS_ge_j : ∀ j : ℕ+,
      (kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N : ℕ) ≤ S_sup := by
    intro j
    refine le_max_of_le_right
      (le_ciSup (f := fun j : ℕ+ ↦
        (kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N : ℕ)) ?_ j)
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, by rintro _ ⟨j', rfl⟩; exact hM ⟨j', rfl⟩⟩
  -- Step 1: single-step bound for `s ≥ t₀`: `‖F s‖ ≤ γ₁ + β₀ + β₁ + β₂`
  have hF_step : ∀ s ≥ t₀, ‖F s‖ ≤ γ₁ + β₀ + β₁ + β₂ := by
    intro s hs
    have hA1 : ‖A s‖ ≤ γ₁ * σ := by simpa using hA_pow s hs 1
    have hA1' : ‖A s‖ ≤ γ₁ := hA1.trans (mul_le_of_le_one_right hγ₁_pos.le hσ_lt.le)
    have hΔ1 : ‖Δ s‖ ≤ β₀ + β₁ + β₂ := by
      have h := hΔ_sum (s + 1) s hs (by omega)
      have hIco : Finset.Ico s (s + 1) = {s} := by
        ext z
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hIco, Finset.sum_singleton] at h
      simpa using h
    calc ‖F s‖ = ‖A s + Δ s‖ := rfl
      _ ≤ ‖A s‖ + ‖Δ s‖ := norm_add_le _ _
      _ ≤ γ₁ + (β₀ + β₁ + β₂) := add_le_add hA1' hΔ1
      _ = γ₁ + β₀ + β₁ + β₂ := by ring
  -- Step 2: remainder bound for `r ≤ N` steps from `s ≥ t₀`:
  have hrem_bound : ∀ (s : ℤ) (r : ℕ), t₀ ≤ s → r ≤ N →
      ‖discreteTransition F (s + r) s‖ ≤ ((γ₁ + β₀ + β₁ + β₂) / ρ) ^ N * ρ ^ (r : ℤ) := by
    intro s r hs hrN
    have hstep_pow : ‖discreteTransition F (s + r) s‖ ≤ (γ₁ + β₀ + β₁ + β₂) ^ r := by
      induction r with
      | zero =>
        simp only [CharP.cast_eq_zero, add_zero, discreteTransition_self, pow_zero]
        exact l2_opNorm_one_le
      | succ r ih =>
        have hsr : s ≤ s + (r : ℤ) := by omega
        have heq : s + ((r + 1 : ℕ) : ℤ) = (s + (r : ℤ)) + 1 := by omega
        rw [heq, discreteTransition_succ F hsr, pow_succ']
        exact (norm_mul_le _ _).trans
          (mul_le_mul (hF_step (s + r) (by omega)) (ih (Nat.le_of_succ_le hrN))
            (norm_nonneg _) (by positivity))
    have hbase_ge_one : 1 ≤ (γ₁ + β₀ + β₁ + β₂) / ρ := by
      rw [one_le_div hρ_pos]
      linarith
    have hr_mono : ((γ₁ + β₀ + β₁ + β₂) / ρ) ^ r ≤ ((γ₁ + β₀ + β₁ + β₂) / ρ) ^ N :=
      pow_le_pow_right₀ hbase_ge_one hrN
    have hr_eq : (γ₁ + β₀ + β₁ + β₂) ^ r = ((γ₁ + β₀ + β₁ + β₂) / ρ) ^ r * ρ ^ (r : ℤ) := by
      rw [div_pow, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero r hρ_pos.ne')]
    calc ‖discreteTransition F (s + r) s‖
        ≤ (γ₁ + β₀ + β₁ + β₂) ^ r := hstep_pow
      _ = ((γ₁ + β₀ + β₁ + β₂) / ρ) ^ r * ρ ^ (r : ℤ) := hr_eq
      _ ≤ ((γ₁ + β₀ + β₁ + β₂) / ρ) ^ N * ρ ^ (r : ℤ) :=
          mul_le_mul_of_nonneg_right hr_mono (zpow_nonneg hρ_pos.le _)
  -- Step 3: macro-block bound for `j : ℕ` blocks of size `N` from `τ`:
  have hblock_bound : ∀ j : ℕ,
      ‖discreteTransition F (τ + ((j * N : ℕ) : ℤ)) τ‖ ≤ S_sup * ρ ^ ((j * N : ℕ) : ℤ) := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj_ne
    · simp only [zero_mul, CharP.cast_eq_zero, add_zero, discreteTransition_self, zpow_zero,
        mul_one]
      exact l2_opNorm_one_le.trans hS_ge_one
    have hj_pos : 0 < j := Nat.pos_of_ne_zero hj_ne
    have hjN_pos : 0 < j * N := Nat.mul_pos hj_pos hN
    have hjN_real_pos : (0 : ℝ) < ((j * N : ℕ) : ℝ) := Nat.cast_pos.mpr hjN_pos
    -- Split `Φ(τ + j*N, τ)` into `j` blocks of length `N`:
    have hsplit_blocks : ∀ m : ℕ,
        ‖discreteTransition F (τ + ((m * N : ℕ) : ℤ)) τ‖ ≤
          ∏ b ∈ Finset.range m, ‖discreteTransition F (τ + ((b * N : ℕ) : ℤ) + N)
            (τ + ((b * N : ℕ) : ℤ))‖ := by
      intro m
      induction m with
      | zero =>
        simp only [zero_mul, CharP.cast_eq_zero, add_zero, discreteTransition_self,
          Finset.range_zero, Finset.prod_empty]
        exact l2_opNorm_one_le
      | succ m ih =>
        have hle1 : τ ≤ τ + ((m * N : ℕ) : ℤ) := by omega
        have hle2 : τ + ((m * N : ℕ) : ℤ) ≤ τ + ((m * N : ℕ) : ℤ) + N := by omega
        have heq : τ + (((m + 1) * N : ℕ) : ℤ) = τ + ((m * N : ℕ) : ℤ) + N := by
          push_cast; ring
        rw [heq, ← discreteTransition_mul F hle1 hle2, Finset.prod_range_succ]
        calc ‖discreteTransition F (τ + ((m * N : ℕ) : ℤ) + N) (τ + ((m * N : ℕ) : ℤ)) *
                discreteTransition F (τ + ((m * N : ℕ) : ℤ)) τ‖
            ≤ ‖discreteTransition F (τ + ((m * N : ℕ) : ℤ) + N) (τ + ((m * N : ℕ) : ℤ))‖ *
                ‖discreteTransition F (τ + ((m * N : ℕ) : ℤ)) τ‖ := norm_mul_le _ _
          _ ≤ ‖discreteTransition F (τ + ((m * N : ℕ) : ℤ) + N) (τ + ((m * N : ℕ) : ℤ))‖ *
                (∏ b ∈ Finset.range m,
                  ‖discreteTransition F (τ + ((b * N : ℕ) : ℤ) + N) (τ + ((b * N : ℕ) : ℤ))‖) :=
              mul_le_mul_of_nonneg_left ih (norm_nonneg _)
          _ = (∏ b ∈ Finset.range m,
                ‖discreteTransition F (τ + ((b * N : ℕ) : ℤ) + N) (τ + ((b * N : ℕ) : ℤ))‖) *
                ‖discreteTransition F (τ + ((m * N : ℕ) : ℤ) + N) (τ + ((m * N : ℕ) : ℤ))‖ :=
              mul_comm _ _
    -- Apply `norm_discreteTransition_add_mul_pow_le` with `p = 0` on each block `b`:
    have hper_block : ∀ b : ℕ,
        ‖discreteTransition F (τ + ((b * N : ℕ) : ℤ) + N) (τ + ((b * N : ℕ) : ℤ))‖ ≤
          γ₁ * ∏ k ∈ Finset.range N,
            (σ + γ₁ * (‖A (τ + ((b * N : ℕ) : ℤ) + k) - A (τ + ((b * N : ℕ) : ℤ))‖ +
              ‖Δ (τ + ((b * N : ℕ) : ℤ) + k)‖)) := by
      intro b
      set sb := τ + ((b * N : ℕ) : ℤ)
      have hsb : t₀ ≤ sb := by omega
      have hraw := norm_discreteTransition_add_mul_pow_le A Δ (A sb) hσ_pos.le (hA_pow sb hsb)
        sb N 0
      simp only [pow_zero, mul_one] at hraw
      refine hraw.trans (mul_le_mul_of_nonneg_left ?_ hγ₁_pos.le)
      gcongr with k _
      exact norm_add_le _ _
    -- Combine across `(b, k) ∈ Finset.range j ×ˢ Finset.range N` and apply AM-GM:
    set E : ℕ × ℕ → ℝ := fun p ↦
      ‖A (τ + ((p.1 * N : ℕ) : ℤ) + p.2) - A (τ + ((p.1 * N : ℕ) : ℤ))‖ +
        ‖Δ (τ + ((p.1 * N : ℕ) : ℤ) + p.2)‖
    set S_prod := Finset.range j ×ˢ Finset.range N
    have hS_prod_ne : S_prod.Nonempty :=
      ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj_pos, Finset.mem_range.mpr hN⟩⟩
    have hS_prod_card : S_prod.card = j * N := by simp [S_prod]
    have hprod_collapse :
        (∏ b ∈ Finset.range j, γ₁ * ∏ k ∈ Finset.range N, (σ + γ₁ * E (b, k))) =
          γ₁ ^ j * ∏ p ∈ S_prod, (σ + γ₁ * E p) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← Finset.prod_product']
    have hamgm := prod_le_div_card_pow S_prod hS_prod_ne (fun p ↦ σ + γ₁ * E p)
      (fun p _ ↦ add_nonneg hσ_pos.le (mul_nonneg hγ₁_pos.le (by positivity)))
    rw [hS_prod_card] at hamgm
    -- Bound the sum `∑ p ∈ S_prod, E p`:
    have hsum_E : ∑ p ∈ S_prod, E p ≤
        (N * α₀ + β₀) + (N * α₁ + β₁) * ((j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 2) +
          (N * α₂ + β₂) * ((j * N : ℕ) : ℝ) := by
      dsimp only [S_prod]
      rw [Finset.sum_product]
      have hA_part : ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range N,
          ‖A (τ + ((b * N : ℕ) : ℤ) + k) - A (τ + ((b * N : ℕ) : ℤ))‖ ≤
            N * (α₀ + α₁ * ((j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 2) + α₂ * ((j * N : ℕ) : ℝ)) := by
        have h1 : ∀ b ∈ Finset.range j, ∑ k ∈ Finset.range N,
            ‖A (τ + ((b * N : ℕ) : ℤ) + k) - A (τ + ((b * N : ℕ) : ℤ))‖ ≤
              (N : ℝ) * ∑ u ∈ Finset.range N,
                ‖A (τ + ((b * N : ℕ) : ℤ) + (u + 1 : ℕ)) -
                  A (τ + ((b * N : ℕ) : ℤ) + u)‖ := by
          intro b _
          calc ∑ k ∈ Finset.range N,
                  ‖A (τ + ((b * N : ℕ) : ℤ) + k) - A (τ + ((b * N : ℕ) : ℤ))‖
              ≤ ∑ _k ∈ Finset.range N, ∑ u ∈ Finset.range N,
                  ‖A (τ + ((b * N : ℕ) : ℤ) + (u + 1 : ℕ)) -
                    A (τ + ((b * N : ℕ) : ℤ) + u)‖ :=
                Finset.sum_le_sum fun k hk ↦
                  sum_sub_frozen_le A (τ + ((b * N : ℕ) : ℤ)) k N (Finset.mem_range.mp hk)
            _ = (N : ℝ) * ∑ u ∈ Finset.range N,
                  ‖A (τ + ((b * N : ℕ) : ℤ) + (u + 1 : ℕ)) -
                    A (τ + ((b * N : ℕ) : ℤ) + u)‖ := by
                simp [Finset.sum_const, nsmul_eq_mul]
        have h2 : (∑ b ∈ Finset.range j, ∑ u ∈ Finset.range N,
            ‖A (τ + ((b * N : ℕ) : ℤ) + (u + 1 : ℕ)) - A (τ + ((b * N : ℕ) : ℤ) + u)‖) =
              ∑ k ∈ Finset.Ico τ (τ + ((j * N : ℕ) : ℤ)), ‖A (k + 1) - A k‖ := by
          rw [sum_Ico_add_nat (fun k ↦ ‖A (k + 1) - A k‖) τ (j * N), sum_range_mul]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          have ha1 : τ + ((b * N : ℕ) : ℤ) + ((u + 1 : ℕ) : ℤ) =
              τ + ((b * N + u : ℕ) : ℤ) + 1 := by push_cast; ring
          have ha2 : τ + ((b * N : ℕ) : ℤ) + (u : ℤ) = τ + ((b * N + u : ℕ) : ℤ) := by
            push_cast; ring
          rw [ha1, ha2]
        calc ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range N,
                ‖A (τ + ((b * N : ℕ) : ℤ) + k) - A (τ + ((b * N : ℕ) : ℤ))‖
            ≤ ∑ b ∈ Finset.range j, (N : ℝ) * ∑ u ∈ Finset.range N,
                ‖A (τ + ((b * N : ℕ) : ℤ) + (u + 1 : ℕ)) -
                  A (τ + ((b * N : ℕ) : ℤ) + u)‖ :=
              Finset.sum_le_sum h1
          _ = (N : ℝ) * ∑ b ∈ Finset.range j, ∑ u ∈ Finset.range N,
                ‖A (τ + ((b * N : ℕ) : ℤ) + (u + 1 : ℕ)) -
                  A (τ + ((b * N : ℕ) : ℤ) + u)‖ :=
              (Finset.mul_sum _ _ _).symm
          _ = (N : ℝ) * ∑ k ∈ Finset.Ico τ (τ + ((j * N : ℕ) : ℤ)), ‖A (k + 1) - A k‖ := by
              rw [h2]
          _ ≤ (N : ℝ) * (α₀ + α₁ * ((j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 2) + α₂ * ((j * N : ℕ) : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
              have hlt : τ < τ + ((j * N : ℕ) : ℤ) := by omega
              have hv := hA_var (τ + ((j * N : ℕ) : ℤ)) τ ht₀ hlt
              simpa [add_sub_cancel_left] using hv
      have hΔ_part : ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range N,
          ‖Δ (τ + ((b * N : ℕ) : ℤ) + k)‖ ≤
            β₀ + β₁ * ((j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 2) + β₂ * ((j * N : ℕ) : ℝ) := by
        have h2 : (∑ b ∈ Finset.range j, ∑ k ∈ Finset.range N, ‖Δ (τ + ((b * N : ℕ) : ℤ) + k)‖) =
            ∑ m ∈ Finset.Ico τ (τ + ((j * N : ℕ) : ℤ)), ‖Δ m‖ := by
          rw [sum_Ico_add_nat (fun m ↦ ‖Δ m‖) τ (j * N), sum_range_mul]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          congr 2
          push_cast
          ring
        rw [h2]
        have hlt : τ < τ + ((j * N : ℕ) : ℤ) := by omega
        have hd := hΔ_sum (τ + ((j * N : ℕ) : ℤ)) τ ht₀ hlt
        simpa [add_sub_cancel_left] using hd
      simp_rw [E, Finset.sum_add_distrib]
      linarith
    -- Divide `∑ p ∈ S_prod, (σ + γ₁ * E p)` by `j * N` and match `kreisselmeierBlockRatio`:
    have hmean_le :
        (∑ p ∈ S_prod, (σ + γ₁ * E p)) / ((j * N : ℕ) : ℝ) ≤
          σ + γ₁ * ((N * α₀ + β₀) * ((j * N : ℕ) : ℝ) ^ (-1 : ℝ) +
            (N * α₁ + β₁) * ((j * N : ℕ) : ℝ) ^ ((-1 : ℝ) / 2) +
            (N * α₂ + β₂)) := by
      have hsum_split : (∑ p ∈ S_prod, (σ + γ₁ * E p)) =
          ((j * N : ℕ) : ℝ) * σ + γ₁ * ∑ p ∈ S_prod, E p := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hS_prod_card, nsmul_eq_mul,
          ← Finset.mul_sum]
      rw [hsum_split, add_div, mul_div_cancel_left₀ _ hjN_real_pos.ne', mul_div_assoc]
      gcongr
      have hr_m1 : ((j * N : ℕ) : ℝ) ^ ((-1 : ℝ) / 2) =
          ((j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / ((j * N : ℕ) : ℝ) := by
        rw [show (-1 : ℝ) / 2 = (1 : ℝ) / 2 - 1 by norm_num, Real.rpow_sub hjN_real_pos,
          Real.rpow_one]
      rw [Real.rpow_neg_one, hr_m1]
      calc (∑ p ∈ S_prod, E p) / ((j * N : ℕ) : ℝ)
          ≤ ((N * α₀ + β₀) + (N * α₁ + β₁) * ((j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 2) +
              (N * α₂ + β₂) * ((j * N : ℕ) : ℝ)) / ((j * N : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hsum_E hjN_real_pos.le
        _ = (N * α₀ + β₀) * (((j * N : ℕ) : ℝ))⁻¹ +
              (N * α₁ + β₁) * (((j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / ((j * N : ℕ) : ℝ)) +
              (N * α₂ + β₂) := by
            field_simp [hjN_real_pos.ne']
    have hpow_mean :
        γ₁ ^ j * ((∑ p ∈ S_prod, (σ + γ₁ * E p)) / ((j * N : ℕ) : ℝ)) ^ (j * N) ≤
          (kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N) *
            ρ ^ ((j * N : ℕ) : ℤ) := by
      have hγ₁_pow : γ₁ ^ j = (γ₁ ^ ((N : ℝ)⁻¹)) ^ (j * N) := by
        rw [pow_mul', ← Real.rpow_natCast (γ₁ ^ ((N : ℝ)⁻¹)) N,
          ← Real.rpow_mul hγ₁_pos.le, inv_mul_cancel₀ hN_pos.ne', Real.rpow_one]
      calc γ₁ ^ j * ((∑ p ∈ S_prod, (σ + γ₁ * E p)) / ((j * N : ℕ) : ℝ)) ^ (j * N)
          = (γ₁ ^ ((N : ℝ)⁻¹) *
              ((∑ p ∈ S_prod, (σ + γ₁ * E p)) / ((j * N : ℕ) : ℝ))) ^ (j * N) := by
            rw [hγ₁_pow, ← mul_pow]
        _ ≤ (γ₁ ^ ((N : ℝ)⁻¹) *
              (σ + γ₁ * ((N * α₀ + β₀) * ((j * N : ℕ) : ℝ) ^ (-1 : ℝ) +
                (N * α₁ + β₁) * ((j * N : ℕ) : ℝ) ^ ((-1 : ℝ) / 2) +
                (N * α₂ + β₂)))) ^ (j * N) := by
            gcongr
        _ = (kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N) *
              ρ ^ ((j * N : ℕ) : ℤ) := by
            rw [kreisselmeierBlockRatio_def, zpow_natCast, ← mul_pow]
            congr 1
            field_simp
    calc ‖discreteTransition F (τ + ((j * N : ℕ) : ℤ)) τ‖
        ≤ ∏ b ∈ Finset.range j, ‖discreteTransition F (τ + ((b * N : ℕ) : ℤ) + N)
            (τ + ((b * N : ℕ) : ℤ))‖ := hsplit_blocks j
      _ ≤ ∏ b ∈ Finset.range j, γ₁ * ∏ k ∈ Finset.range N, (σ + γ₁ * E (b, k)) := by
          gcongr with b _
          exact hper_block b
      _ = γ₁ ^ j * ∏ p ∈ S_prod, (σ + γ₁ * E p) := hprod_collapse
      _ ≤ γ₁ ^ j * ((∑ p ∈ S_prod, (σ + γ₁ * E p)) / ((j * N : ℕ) : ℝ)) ^ (j * N) :=
          mul_le_mul_of_nonneg_left hamgm (pow_nonneg hγ₁_pos.le j)
      _ ≤ (kreisselmeierBlockRatio σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N j) ^ (j * N) *
            ρ ^ ((j * N : ℕ) : ℤ) := hpow_mean
      _ ≤ S_sup * ρ ^ ((j * N : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right (hS_ge_j ⟨j, hj_pos⟩) (zpow_nonneg hρ_pos.le _)
  -- Step 4: write `t - τ = j * N + r` with `r < N` and combine Step 2 & Step 3:
  set d := (t - τ).toNat
  set j := d / N
  set r := d % N
  have hr_lt : r < N := Nat.mod_lt d hN
  have hd_eq : d = j * N + r := by rw [mul_comm]; exact (Nat.div_add_mod d N).symm
  have ht_eq : t = τ + ((j * N : ℕ) : ℤ) + (r : ℤ) := by omega
  have hle1 : τ ≤ τ + ((j * N : ℕ) : ℤ) := by omega
  have hle2 : τ + ((j * N : ℕ) : ℤ) ≤ τ + ((j * N : ℕ) : ℤ) + (r : ℤ) := by omega
  rw [ht_eq, ← discreteTransition_mul F hle1 hle2]
  have h1 := hrem_bound (τ + ((j * N : ℕ) : ℤ)) r (by omega) hr_lt.le
  have h2 := hblock_bound j
  have hexp : τ + ((j * N : ℕ) : ℤ) + (r : ℤ) - τ = (r : ℤ) + ((j * N : ℕ) : ℤ) := by omega
  rw [hexp, zpow_add₀ hρ_pos.ne', kreisselmeierGainBound_def]
  calc ‖discreteTransition F (τ + ((j * N : ℕ) : ℤ) + (r : ℤ)) (τ + ((j * N : ℕ) : ℤ)) *
          discreteTransition F (τ + ((j * N : ℕ) : ℤ)) τ‖
      ≤ ‖discreteTransition F (τ + ((j * N : ℕ) : ℤ) + (r : ℤ)) (τ + ((j * N : ℕ) : ℤ))‖ *
          ‖discreteTransition F (τ + ((j * N : ℕ) : ℤ)) τ‖ := norm_mul_le _ _
    _ ≤ (((γ₁ + β₀ + β₁ + β₂) / ρ) ^ N * ρ ^ (r : ℤ)) * (S_sup * ρ ^ ((j * N : ℕ) : ℤ)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = ((γ₁ + β₀ + β₁ + β₂) / ρ) ^ N * S_sup * (ρ ^ (r : ℤ) * ρ ^ ((j * N : ℕ) : ℤ)) := by
        ring

/-- Existential form of Kreisselmeier's LTV exponential stability theorem: under the hypotheses of
`Dynamics.kreisselmeier_discreteTransition_bound`, there exists $\overline{\gamma} > 0$ such
that $\|\Phi_{A + \Delta}(t, \tau)\| \le \overline{\gamma} \rho^{t - \tau}$ for all
$t \ge \tau \ge t_0$. -/
theorem exists_kreisselmeier_discreteTransition_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : ℤ → Matrix n n ℝ) (t₀ : ℤ)
    {σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ : ℝ} {N : ℕ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hγ₁ : 1 < γ₁)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hA_pow : ∀ t ≥ t₀, ∀ k : ℕ, ‖A t ^ k‖ ≤ γ₁ * σ ^ k)
    (hA_var : ∀ t τ : ℤ, t₀ ≤ τ → τ < t →
      ∑ k ∈ Finset.Ico τ t, ‖A (k + 1) - A k‖ ≤
        α₀ + α₁ * ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + α₂ * ((t - τ : ℤ) : ℝ))
    (hΔ_sum : ∀ t τ : ℤ, t₀ ≤ τ → τ < t →
      ∑ k ∈ Finset.Ico τ t, ‖Δ k‖ ≤
        β₀ + β₁ * ((t - τ : ℤ) : ℝ) ^ ((1 : ℝ) / 2) + β₂ * ((t - τ : ℤ) : ℝ))
    (hρ : ρ ∈ Set.Ioo σ 1) (hN : 0 < N)
    (hcond : α₂ + β₂ / N < (ρ / γ₁ ^ ((N : ℝ)⁻¹) - σ) / (N * γ₁)) :
    ∃ γ_bar > 0, ∀ t τ : ℤ, t₀ ≤ τ → τ ≤ t →
      ‖discreteTransition (fun k ↦ A k + Δ k) t τ‖ ≤ γ_bar * ρ ^ (t - τ) :=
  ⟨kreisselmeierGainBound σ γ₁ α₀ α₁ α₂ β₀ β₁ β₂ ρ N,
    kreisselmeierGainBound_pos hγ₁ hβ₀ hβ₁ hβ₂ (hσ.1.trans hρ.1) N,
    fun _ _ ht₀ hτt ↦ kreisselmeier_discreteTransition_bound A Δ t₀ hσ hγ₁ hα₀ hα₁ hα₂
      hβ₀ hβ₁ hβ₂ hA_pow hA_var hΔ_sum hρ hN hcond ht₀ hτt⟩

end Kreisselmeier

/-! ### 3. Scalar Schur Difference-Operator Bounds and Asymptotic Decay -/

section SchurRecurrence

private lemma sum_range_pow_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ j ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have htele : (1 - r) * ∑ j ∈ Finset.range k, r ^ j = 1 - r ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hle1 : (1 - r) * ∑ j ∈ Finset.range k, r ^ j ≤ 1 := by
    rw [htele]
    exact sub_le_self 1 (pow_nonneg hr0 k)
  rw [inv_eq_one_div, le_div_iff₀ h1r, mul_comm]
  exact hle1

private noncomputable def shiftEval (P : Polynomial ℂ) (x : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x (k + i)

private lemma shiftEval_one (x : ℕ → ℂ) (k : ℕ) : shiftEval 1 x k = x k := by
  simp [shiftEval]

private lemma shiftEval_C_mul (c : ℂ) (P : Polynomial ℂ) (x : ℕ → ℂ) (k : ℕ) :
    shiftEval (C c * P) x k = c * shiftEval P x k := by
  by_cases hc : c = 0
  · subst hc; simp [shiftEval]
  · simp only [shiftEval, natDegree_C_mul hc, coeff_C_mul, Finset.mul_sum, mul_assoc]

private lemma shiftEval_X_sub_mul (w : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (x : ℕ → ℂ) (k : ℕ) :
    shiftEval ((X - C w) * P) x k = shiftEval P x (k + 1) - w * shiftEval P x k := by
  have hdeg : ((X - C w) * P).natDegree = P.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero w) hP, natDegree_X_sub_C]
    ring
  simp only [shiftEval, hdeg]
  have hcoeff : ∀ i : ℕ, ((X - C w) * P).coeff i =
      (if i = 0 then 0 else P.coeff (i - 1)) - w * P.coeff i := by
    intro i
    rw [sub_mul, coeff_sub, coeff_C_mul]
    cases i with
    | zero => simp
    | succ n => simp [coeff_X_mul]
  simp_rw [hcoeff, sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ i ∈ Finset.range (P.natDegree + 1 + 1),
      (if i = 0 then (0 : ℂ) else P.coeff (i - 1)) * x (k + i)) =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x (k + 1 + i) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring_nf
  have h2 : (∑ i ∈ Finset.range (P.natDegree + 1 + 1), w * P.coeff i * x (k + i)) =
      w * ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x (k + i) := by
    rw [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero,
      zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]

private lemma shiftEval_first_order (w : ℂ) (Q : Polynomial ℂ) (x : ℕ → ℂ) (k : ℕ) :
    shiftEval Q (fun m ↦ x (m + 1) - w * x m) k =
      shiftEval Q x (k + 1) - w * shiftEval Q x k := by
  simp only [shiftEval, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadd : k + i + 1 = k + 1 + i := by omega
  rw [hadd]
  ring

private lemma norm_first_order_recurrence_le {w : ℂ} {y v : ℕ → ℂ}
    (hyv : ∀ k : ℕ, y (k + 1) - w * y k = v k) {B : ℝ} (hv : ∀ k : ℕ, ‖v k‖ ≤ B) (k : ℕ) :
    ‖y k‖ ≤ ‖w‖ ^ k * ‖y 0‖ + B * ∑ j ∈ Finset.range k, ‖w‖ ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hyk : y (k + 1) = w * y k + v k := by rw [← hyv k]; ring
    have hpow_j : (∑ j ∈ Finset.range k, ‖w‖ * ‖w‖ ^ j) =
        ∑ j ∈ Finset.range k, ‖w‖ ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ (pow_succ' ‖w‖ j).symm
    calc ‖y (k + 1)‖ = ‖w * y k + v k‖ := by rw [hyk]
      _ ≤ ‖w * y k‖ + ‖v k‖ := norm_add_le _ _
      _ = ‖w‖ * ‖y k‖ + ‖v k‖ := by rw [norm_mul]
      _ ≤ ‖w‖ * (‖w‖ ^ k * ‖y 0‖ + B * ∑ j ∈ Finset.range k, ‖w‖ ^ j) + B := by
          gcongr
          exact hv k
      _ = ‖w‖ ^ (k + 1) * ‖y 0‖ + B * (∑ j ∈ Finset.range k, ‖w‖ ^ (j + 1) + 1) := by
          rw [mul_add, ← mul_assoc, ← pow_succ', mul_left_comm ‖w‖ B _, Finset.mul_sum, hpow_j]
          ring
      _ = ‖w‖ ^ (k + 1) * ‖y 0‖ + B * ∑ j ∈ Finset.range (k + 1), ‖w‖ ^ j := by
          congr 2
          rw [Finset.sum_range_succ', pow_zero, add_comm]

private lemma exists_bound_of_first_order_recurrence {w : ℂ} (hw : ‖w‖ < 1)
    {y v : ℕ → ℂ} (hyv : ∀ k : ℕ, y (k + 1) - w * y k = v k) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ k : ℕ, ‖v k‖ ≤ B) :
    ∀ k : ℕ, ‖y k‖ ≤ ‖y 0‖ + B / (1 - ‖w‖) := by
  intro k
  have hw_le : ‖w‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hw.le
  have hsum_le : ∑ j ∈ Finset.range k, ‖w‖ ^ j ≤ (1 - ‖w‖)⁻¹ :=
    sum_range_pow_le_inv_one_sub (norm_nonneg _) hw k
  calc ‖y k‖ ≤ ‖w‖ ^ k * ‖y 0‖ + B * ∑ j ∈ Finset.range k, ‖w‖ ^ j :=
        norm_first_order_recurrence_le hyv hv k
    _ ≤ 1 * ‖y 0‖ + B * (1 - ‖w‖)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_right hw_le (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hsum_le hB)
    _ = ‖y 0‖ + B / (1 - ‖w‖) := by rw [one_mul, div_eq_mul_inv]

private lemma tendsto_zero_of_first_order_recurrence {w : ℂ} (hw : ‖w‖ < 1)
    {y v : ℕ → ℂ} (hyv : ∀ k : ℕ, y (k + 1) - w * y k = v k)
    (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hv ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hv ((1 - ‖w‖) * ε / 2)
    (div_pos (mul_pos (sub_pos.mpr hw) hε) zero_lt_two)
  have hpow : Tendsto (fun m : ℕ ↦ ‖w‖ ^ m * ‖y K‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hw).mul_const ‖y K‖
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (by positivity)
  refine ⟨K + M, fun k hk ↦ ?_⟩
  have hk_eq : k = K + (k - K) := by omega
  let z : ℕ → ℂ := fun m ↦ y (K + m)
  let u : ℕ → ℂ := fun m ↦ v (K + m)
  have hzu : ∀ m : ℕ, z (m + 1) - w * z m = u m := fun m ↦ by
    simpa [z, u, add_assoc] using hyv (K + m)
  have hu_le : ∀ m : ℕ, ‖u m‖ ≤ (1 - ‖w‖) * ε / 2 := fun m ↦ by
    have hlt := hK (K + m) (by omega)
    simpa [u, dist_zero_right] using hlt.le
  have h1 : ‖w‖ ^ (k - K) * ‖y K‖ < ε / 2 := by
    have hm := hM (k - K) (by omega)
    simpa [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (norm_nonneg _))] using hm
  have h2 : ((1 - ‖w‖) * ε / 2) * ∑ j ∈ Finset.range (k - K), ‖w‖ ^ j ≤ ε / 2 := by
    have hsum_le := sum_range_pow_le_inv_one_sub (norm_nonneg w) hw (k - K)
    calc ((1 - ‖w‖) * ε / 2) * ∑ j ∈ Finset.range (k - K), ‖w‖ ^ j
        ≤ ((1 - ‖w‖) * ε / 2) * (1 - ‖w‖)⁻¹ :=
          mul_le_mul_of_nonneg_left hsum_le
            (div_pos (mul_pos (sub_pos.mpr hw) hε) zero_lt_two).le
      _ = ε / 2 := by field_simp
  rw [dist_zero_right]
  calc ‖y k‖ = ‖z (k - K)‖ := by simp [z, ← hk_eq]
    _ ≤ ‖w‖ ^ (k - K) * ‖y K‖ + ((1 - ‖w‖) * ε / 2) * ∑ j ∈ Finset.range (k - K), ‖w‖ ^ j := by
        simpa [z] using norm_first_order_recurrence_le hzu hu_le (k - K)
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h1 h2
    _ = ε := add_halves ε

private lemma prod_X_sub_C_ne_zero (m : Multiset ℂ) :
    (m.map fun z ↦ X - C z).prod ≠ 0 := by
  refine Multiset.prod_ne_zero fun hq ↦ ?_
  obtain ⟨z, _, hz⟩ := Multiset.mem_map.mp hq
  exact X_sub_C_ne_zero z hz

private lemma exists_bound_of_complex_poly_recurrence (P : Polynomial ℂ) (hP : P ≠ 0)
    (hroots : ∀ w ∈ P.roots, ‖w‖ < 1) (x : ℕ → ℂ) (hx : ∀ k : ℕ, shiftEval P x k = 0) :
    ∃ C ≥ 0, ∀ k : ℕ, ‖x k‖ ≤ C := by
  have hprod := (IsAlgClosed.splits P).eq_prod_roots
  have hc_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hmult : ∀ m : Multiset ℂ, (∀ w ∈ m, ‖w‖ < 1) →
      ∀ y : ℕ → ℂ, (∀ k : ℕ, shiftEval (m.map fun w ↦ X - C w).prod y k = 0) →
        ∃ C ≥ 0, ∀ k : ℕ, ‖y k‖ ≤ C := by
    intro m
    induction m using Multiset.induction with
    | empty =>
      intro _ y hy
      refine ⟨0, le_rfl, fun k ↦ ?_⟩
      have hk := hy k
      simp only [Multiset.map_zero, Multiset.prod_zero, shiftEval_one] at hk
      simp [hk]
    | cons w m ih =>
      intro hm y hy
      have hw : ‖w‖ < 1 := hm w (Multiset.mem_cons_self _ _)
      have hm' : ∀ z ∈ m, ‖z‖ < 1 := fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz)
      set Q : Polynomial ℂ := (m.map fun z ↦ X - C z).prod
      have hQ_ne : Q ≠ 0 := prod_X_sub_C_ne_zero m
      let u : ℕ → ℂ := fun k ↦ y (k + 1) - w * y k
      have hu_zero : ∀ k : ℕ, shiftEval Q u k = 0 := by
        intro k
        have h1 := hy k
        rw [Multiset.map_cons, Multiset.prod_cons, shiftEval_X_sub_mul w Q hQ_ne y k] at h1
        exact (shiftEval_first_order w Q y k).trans h1
      obtain ⟨B, hB, huB⟩ := ih hm' u hu_zero
      exact ⟨‖y 0‖ + B / (1 - ‖w‖), add_nonneg (norm_nonneg _) (div_nonneg hB (sub_pos.mpr hw).le),
        fun k ↦ exists_bound_of_first_order_recurrence hw (fun _ ↦ rfl) hB huB k⟩
  refine hmult P.roots hroots x fun k ↦ ?_
  have hk := hx k
  rw [hprod, shiftEval_C_mul, mul_eq_zero] at hk
  exact hk.resolve_left hc_ne

private lemma tendsto_zero_of_complex_poly_recurrence (P : Polynomial ℂ) (hP : P ≠ 0)
    (hroots : ∀ w ∈ P.roots, ‖w‖ < 1) (x : ℕ → ℂ)
    (hx : Tendsto (fun k : ℕ ↦ shiftEval P x k) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  have hprod := (IsAlgClosed.splits P).eq_prod_roots
  have hc_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hmult : ∀ m : Multiset ℂ, (∀ w ∈ m, ‖w‖ < 1) →
      ∀ y : ℕ → ℂ, Tendsto (fun k : ℕ ↦ shiftEval (m.map fun w ↦ X - C w).prod y k) atTop (𝓝 0) →
        Tendsto y atTop (𝓝 0) := by
    intro m
    induction m using Multiset.induction with
    | empty =>
      intro _ y hy
      simpa [shiftEval_one] using hy
    | cons w m ih =>
      intro hm y hy
      have hw : ‖w‖ < 1 := hm w (Multiset.mem_cons_self _ _)
      have hm' : ∀ z ∈ m, ‖z‖ < 1 := fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz)
      set Q : Polynomial ℂ := (m.map fun z ↦ X - C z).prod
      have hQ_ne : Q ≠ 0 := prod_X_sub_C_ne_zero m
      let u : ℕ → ℂ := fun k ↦ y (k + 1) - w * y k
      have hu_lim : Tendsto u atTop (𝓝 0) := by
        refine ih hm' u ?_
        refine hy.congr fun k ↦ ?_
        rw [Multiset.map_cons, Multiset.prod_cons, shiftEval_X_sub_mul w Q hQ_ne y k,
          shiftEval_first_order w Q y k]
      exact tendsto_zero_of_first_order_recurrence hw (fun _ ↦ rfl) hu_lim
  refine hmult P.roots hroots x ?_
  have hlim : Tendsto (fun k : ℕ ↦ P.leadingCoeff⁻¹ * shiftEval P x k) atTop
      (𝓝 (P.leadingCoeff⁻¹ * 0)) :=
    hx.const_mul P.leadingCoeff⁻¹
  rw [mul_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  have hk_eq : shiftEval P x k =
      P.leadingCoeff * shiftEval (P.roots.map fun w ↦ X - C w).prod x k := by
    rw [← shiftEval_C_mul, ← hprod]
  rw [hk_eq, inv_mul_cancel_left₀ hc_ne]

/-- **Scalar Schur Recurrence Exponential Bound**: if a nonzero polynomial $P \in \mathbb{R}[X]$
has all complex roots in $\{z \in \mathbb{C} : \|z\| < r_1\}$ with $r_1 > 0$, then every real
sequence $y : \mathbb{N} \to \mathbb{R}$ solving $\sum_{i=0}^{\deg P} P_i y(k + i) = 0$
for all $k \in \mathbb{N}$ obeys $|y(k)| \le C r_1^k$ for some $C \ge 0$. -/
theorem exists_bound_of_schur_recurrence (P : Polynomial ℝ) (hP : P ≠ 0)
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hroots : ∀ z : ℂ, P.eval₂ Complex.ofRealHom z = 0 → ‖z‖ < r₁)
    (y : ℕ → ℝ)
    (hy : ∀ k : ℕ, ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * y (k + i) = 0) :
    ∃ C ≥ 0, ∀ k : ℕ, |y k| ≤ C * r₁ ^ k := by
  let r₁C : ℂ := (r₁ : ℂ)
  have hr₁C_ne : r₁C ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  let Pℂ : Polynomial ℂ := P.map Complex.ofRealHom
  let Q : Polynomial ℂ := Pℂ.comp (C r₁C * X)
  have hPℂ_ne : Pℂ ≠ 0 := Polynomial.map_ne_zero hP
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev : ∀ z : ℂ, Pℂ.eval z = 0 := fun z ↦ by
      have hz := congr_arg (fun p : Polynomial ℂ ↦ p.eval (r₁C⁻¹ * z)) h0
      simp only [Q, eval_comp, eval_mul, eval_C, eval_X, eval_zero] at hz
      have hmul : r₁C * (r₁C⁻¹ * z) = z := by field_simp [hr₁C_ne]
      rwa [hmul] at hz
    exact hPℂ_ne (Polynomial.funext fun z ↦ by simpa [eval_zero] using hev z)
  have hQ_roots : ∀ w ∈ Q.roots, ‖w‖ < 1 := by
    intro w hw
    have hev : P.eval₂ Complex.ofRealHom (r₁C * w) = 0 := by
      have hqw := (mem_roots hQ_ne).mp hw
      simpa [Q, Pℂ, eval_comp, eval_map] using hqw
    have hlt := hroots (r₁C * w) hev
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁.le] at hlt
    exact (lt_div_iff₀' hr₁).mpr hlt |>.trans_eq (div_self hr₁.ne')
  let x : ℕ → ℂ := fun k ↦ ((y k : ℂ)) / r₁C ^ k
  have hx : ∀ k : ℕ, shiftEval Q x k = 0 := by
    intro k
    have hdegQ : Q.natDegree = Pℂ.natDegree := by
      rw [natDegree_comp, natDegree_C_mul_X _ hr₁C_ne, mul_one]
    have hdegP : Pℂ.natDegree = P.natDegree :=
      natDegree_map_eq_of_injective Complex.ofReal_injective P
    simp only [shiftEval, hdegQ, hdegP]
    have hcoeffQ : ∀ i : ℕ, Q.coeff i = Pℂ.coeff i * r₁C ^ i := by
      intro i
      dsimp only [Q]
      induction Pℂ using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
      | monomial n a =>
        rw [coeff_monomial_apply, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
          mul_pow, ← map_pow, ← mul_assoc, ← map_mul, C_mul_X_pow_eq_monomial,
          coeff_monomial_apply]
        split_ifs with hin
        · subst hin; ring
        · simp
    simp_rw [hcoeffQ]
    have hterm : ∀ i : ℕ, Pℂ.coeff i * r₁C ^ i * x (k + i) =
        ((P.coeff i * y (k + i) : ℝ) : ℂ) / r₁C ^ k := by
      intro i
      have hcoef : Pℂ.coeff i = ((P.coeff i : ℝ) : ℂ) := coeff_map Complex.ofRealHom i
      rw [hcoef]
      simp only [x, pow_add]
      push_cast
      field_simp [hr₁C_ne]
    simp_rw [hterm, ← Finset.sum_div, ← Complex.ofReal_sum, hy k, Complex.ofReal_zero, zero_div]
  obtain ⟨C, hC, hxC⟩ := exists_bound_of_complex_poly_recurrence Q hQ_ne hQ_roots x hx
  refine ⟨C, hC, fun k ↦ ?_⟩
  have hk := hxC k
  have hr₁C_norm : ‖r₁C‖ = r₁ := by simp [r₁C, Real.norm_of_nonneg hr₁.le]
  simp only [x, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, hr₁C_norm] at hk
  exact (div_le_iff₀ (pow_pos hr₁ k)).mp hk

/-- **Scalar Schur Recurrence Asymptotic Decay**: if a nonzero real polynomial $P \in \mathbb{R}[X]$
has all complex roots strictly inside $\{z \in \mathbb{C} : \|z\| < 1\}$, then any
sequence $y : \mathbb{Z} \to \mathbb{R}$ such that
$\sum_{i=0}^{\deg P} P_i y(t - \deg P + i) \to 0$ as $t \to \infty$ satisfies $y(t) \to 0$ as
$t \to \infty$. -/
theorem tendsto_zero_of_schur_recurrence_tendsto_zero (P : Polynomial ℝ) (hP : P ≠ 0)
    (hroots : ∀ z : ℂ, P.eval₂ Complex.ofRealHom z = 0 → ‖z‖ < 1)
    (t₀ : ℤ) (y : ℤ → ℝ)
    (hy : Tendsto (fun k : ℕ ↦
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * y (t₀ + k + i)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ y (t₀ + k)) atTop (𝓝 0) := by
  let Pℂ : Polynomial ℂ := P.map Complex.ofRealHom
  have hPℂ_ne : Pℂ ≠ 0 := Polynomial.map_ne_zero hP
  have hPℂ_roots : ∀ w ∈ Pℂ.roots, ‖w‖ < 1 := fun w hw ↦
    hroots w (by simpa [Pℂ, eval_map] using (mem_roots hPℂ_ne).mp hw)
  let x : ℕ → ℂ := fun k ↦ (y (t₀ + k) : ℂ)
  have hx : Tendsto (fun k : ℕ ↦ shiftEval Pℂ x k) atTop (𝓝 0) := by
    have hdegP : Pℂ.natDegree = P.natDegree :=
      natDegree_map_eq_of_injective Complex.ofReal_injective P
    have hlim : Tendsto (fun k : ℕ ↦
        ((∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * y (t₀ + k + i) : ℝ) : ℂ))
        atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hy
    rw [Complex.ofReal_zero] at hlim
    refine hlim.congr fun k ↦ ?_
    have hcoef : ∀ i : ℕ, Pℂ.coeff i = ((P.coeff i : ℝ) : ℂ) :=
      fun i ↦ coeff_map Complex.ofRealHom i
    simp only [shiftEval, hdegP, x, hcoef, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadd : (t₀ + (k : ℤ) + (i : ℤ)) = t₀ + ((k + i : ℕ) : ℤ) := by omega
    rw [hadd]
  have hx0 := tendsto_zero_of_complex_poly_recurrence Pℂ hPℂ_ne hPℂ_roots x hx
  have hre : Tendsto (fun k : ℕ ↦ (x k).re) atTop (𝓝 (0 : ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hx0
  simpa [x] using hre

end SchurRecurrence

end Dynamics
