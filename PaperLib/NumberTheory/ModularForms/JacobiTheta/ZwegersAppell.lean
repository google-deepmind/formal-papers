/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.AppellLerch.Basic
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.AppellLerchTheta
public import PaperLib.NumberTheory.ModularForms.MordellIntegral
public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic

import PaperLib.NumberTheory.ModularForms.AppellLerch.ThetaModular

/-!
# Zwegers Modular Completion of Kac–Wakimoto Appell–Lerch Functions

This module defines Zwegers' non-holomorphic modular completions $\widetilde{\Phi}^{[m, s]}$
(`PaperLib.ModularForm.appellPhiTilde`) and $\widetilde{\Psi}^{[M, m; s; \varepsilon]}_{j, k}$
(`PaperLib.ModularForm.appellPsiTilde`) of the Kac–Wakimoto level-$m$ Appell–Lerch mock theta
functions ($m = M_0 / 2$ for $M_0 \in \mathbb{N}$) using `ModularForm.appellPhi`,
`ModularForm.appellPsi`, `PaperLib.UpperHalfPlane.kacWakimotoTheta`, and
`ModularForm.zwegersR` under standard Lean axioms.

It proves degenerate vanishing and elliptic $t$-factorizations, vanishing of
`PaperLib.ModularForm.zwegersPhiCorr` at the holomorphic levels $m = 1$ ($M_0 = 2$,
$s \in \mathbb{Z}$) and $m = 1/2$ ($M_0 = 1$, $2s \in \mathbb{Z}$), the resulting identifications
with `ModularForm.appellPhi`, `ModularForm.appellPsi`, and Dedekind-eta Jacobi-theta quotients,
and spectral shift invariance $\widetilde{\Phi}^{[m, s+1]} = \widetilde{\Phi}^{[m, s]}$ for all
$M_0 > 0$ and $s \in \mathbb{R}$.

## Main definitions

* `PaperLib.ModularForm.zwegersPhiCorrTerm`: $a$-th summand of Zwegers' non-holomorphic correction
  for $\widetilde{\Phi}^{[m, s]}$ with $m = M_0 / 2 > 0$.
* `PaperLib.ModularForm.zwegersPhiCorr`: Zwegers' non-holomorphic correction
  $R^{[M_0/2, s]}(\tau, z_1, z_2, t)$.
* `PaperLib.ModularForm.appellPhiTilde`: completed Kac–Wakimoto Appell–Lerch function
  $\widetilde{\Phi}^{[M_0/2, s]}(\tau, z_1, z_2, t)$.
* `PaperLib.ModularForm.appellPsiTilde`: higher-level completed Appell–Lerch function
  $\widetilde{\Psi}^{[M, M_0/2; s; \varepsilon]}_{j, k}(\tau, z_1, z_2, t)$.

## Main results

* `PaperLib.ModularForm.zwegersPhiCorr_zero`,
  `PaperLib.ModularForm.zwegersPhiCorr_eq_exp_mul_zero`,
  `PaperLib.ModularForm.appellPhiTilde_eq_exp_mul_zero`,
  `PaperLib.ModularForm.appellPsiTilde_eq_exp_mul_zero`: degenerate vanishing at $M_0 = 0$ and
  elliptic $t$-factorizations.
* `PaperLib.ModularForm.zwegersPhiCorr_two_int`, `PaperLib.ModularForm.appellPhiTilde_two_int`,
  `PaperLib.ModularForm.appellPsiTilde_two_int`,
  `PaperLib.ModularForm.appellPhiTilde_two_int_eq_theta_quot`,
  `PaperLib.ModularForm.appellPsiTilde_two_int_eq_theta_quot`: vanishing of the non-holomorphic
  correction, identifications with uncompleted functions, and Dedekind-eta / Jacobi-theta quotient
  evaluations at $m = 1$ ($M_0 = 2$) and $s \in \mathbb{Z}$.
* `PaperLib.ModularForm.zwegersPhiCorr_one_half_int`,
  `PaperLib.ModularForm.appellPhiTilde_one_half_int`,
  `PaperLib.ModularForm.appellPsiTilde_one_half_int`: vanishing of the non-holomorphic correction
  and identifications with uncompleted functions at $m = 1/2$ ($M_0 = 1$) and $2s \in \mathbb{Z}$.
* `PaperLib.ModularForm.appellPhiTilde_add_one`, `PaperLib.ModularForm.appellPhiTilde_add_int`,
  `PaperLib.ModularForm.appellPsiTilde_add_one`: spectral shift invariance under $s \mapsto s + 1$
  and $s \mapsto s + n$ ($n \in \mathbb{Z}$) away from lattice poles.

## References

* S. P. Zwegers, *Mock Theta Functions* (2002), PhD thesis, Universiteit Utrecht.
* V. G. Kac and M. Wakimoto, *Representations of affine superalgebras and mock theta functions*
  (2014), Transformation Groups 19, 387-455.
* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter Set Topology ModularForm
open UpperHalfPlane hiding I
open scoped ModularForm Real UpperHalfPlane

namespace PaperLib.ModularForm

open PaperLib.UpperHalfPlane (kacWakimotoTheta kacWakimotoTheta_def scalePos coe_scalePos)
open PaperLib.UpperHalfPlane (kacWakimotoTheta_add_two_mul kacWakimotoTheta_index_add_two_mul_int)

/-! ### 1. Definitions and Elliptic $t$-Factorization -/

/-- Summand $a \in \{0, \dots, M_0 - 1\}$ of Zwegers' non-holomorphic correction for
$\widetilde{\Phi}^{[m, s]}$ with $m = M_0 / 2 > 0$. -/
def zwegersPhiCorrTerm (m s : ℝ) (hm : 0 < m) (τ : ℍ) (z₁ z₂ : ℂ) (a : ℕ) : ℂ :=
  let k : ℝ := s + (a : ℝ)
  cexp (π * I * ((k - m : ℝ) : ℂ) * (z₁ - z₂) -
      π * I * ((k - m : ℝ) : ℂ) ^ 2 / (2 * (m : ℂ)) * (τ : ℂ)) *
    (kacWakimotoTheta k m τ (z₁ + z₂) - kacWakimotoTheta (-k) m τ (z₁ + z₂)) *
    zwegersR ((m : ℂ) * (z₁ - z₂) + 1 / 2 - ((k - m : ℝ) : ℂ) * (τ : ℂ))
      (scalePos (2 * m) (mul_pos two_pos hm) τ)

/-- Defining formula for `PaperLib.ModularForm.zwegersPhiCorrTerm`. -/
theorem zwegersPhiCorrTerm_def (m s : ℝ) (hm : 0 < m) (τ : ℍ) (z₁ z₂ : ℂ) (a : ℕ) :
    zwegersPhiCorrTerm m s hm τ z₁ z₂ a =
      let k : ℝ := s + (a : ℝ)
      cexp (π * I * ((k - m : ℝ) : ℂ) * (z₁ - z₂) -
          π * I * ((k - m : ℝ) : ℂ) ^ 2 / (2 * (m : ℂ)) * (τ : ℂ)) *
        (kacWakimotoTheta k m τ (z₁ + z₂) - kacWakimotoTheta (-k) m τ (z₁ + z₂)) *
        zwegersR ((m : ℂ) * (z₁ - z₂) + 1 / 2 - ((k - m : ℝ) : ℂ) * (τ : ℂ))
          (scalePos (2 * m) (mul_pos two_pos hm) τ) := by
  rw [zwegersPhiCorrTerm]

/-- Zwegers' non-holomorphic correction $R^{[M_0/2, s]}(\tau, z_1, z_2, t)$
for $\Phi^{[M_0/2, s]}$. -/
def zwegersPhiCorr (M₀ : ℕ) (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) : ℂ :=
  let m : ℝ := (M₀ : ℝ) / 2
  if hm : 0 < m then
    (I / 2) * cexp (-2 * π * I * (m : ℂ) * t) *
      ∑ a ∈ Finset.range M₀, zwegersPhiCorrTerm m s hm τ z₁ z₂ a
  else 0

/-- Defining formula for `PaperLib.ModularForm.zwegersPhiCorr`. -/
theorem zwegersPhiCorr_def (M₀ : ℕ) (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    zwegersPhiCorr M₀ s τ z₁ z₂ t =
      let m : ℝ := (M₀ : ℝ) / 2
      if hm : 0 < m then
        (I / 2) * cexp (-2 * π * I * (m : ℂ) * t) *
          ∑ a ∈ Finset.range M₀, zwegersPhiCorrTerm m s hm τ z₁ z₂ a
      else 0 := by
  rw [zwegersPhiCorr]

/-- Zwegers' modular completion $\widetilde{\Phi}^{[M_0/2, s]}(\tau, z_1, z_2, t)$. -/
def appellPhiTilde (M₀ : ℕ) (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) : ℂ :=
  appellPhi ((M₀ : ℝ) / 2) s (τ : ℂ) z₁ z₂ t + zwegersPhiCorr M₀ s τ z₁ z₂ t

/-- Defining formula for `PaperLib.ModularForm.appellPhiTilde`. -/
theorem appellPhiTilde_def (M₀ : ℕ) (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhiTilde M₀ s τ z₁ z₂ t =
      appellPhi ((M₀ : ℝ) / 2) s (τ : ℂ) z₁ z₂ t + zwegersPhiCorr M₀ s τ z₁ z₂ t := by
  rw [appellPhiTilde]

/-- Zwegers' modular completion
$\widetilde{\Psi}^{[M, M_0/2; s; \varepsilon]}_{j, k}(\tau, z_1, z_2, t)$. -/
def appellPsiTilde (M M₀ : ℕ) (hM : 0 < M) (s ε j k : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) : ℂ :=
  let m : ℝ := (M₀ : ℝ) / 2
  cexp (2 * π * I * ((m : ℂ) / M) * (j * k) * (τ : ℂ) +
      2 * π * I * ((m : ℂ) / M) * (k * z₁ + j * z₂)) *
    appellPhiTilde M₀ s (scalePos (M : ℝ) (Nat.cast_pos.mpr hM) τ)
      (z₁ + j * (τ : ℂ) + ε) (z₂ + k * (τ : ℂ) - ε) (t / M)

/-- Defining formula for `PaperLib.ModularForm.appellPsiTilde`. -/
theorem appellPsiTilde_def (M M₀ : ℕ) (hM : 0 < M) (s ε j k : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPsiTilde M M₀ hM s ε j k τ z₁ z₂ t =
      let m : ℝ := (M₀ : ℝ) / 2
      cexp (2 * π * I * ((m : ℂ) / M) * (j * k) * (τ : ℂ) +
          2 * π * I * ((m : ℂ) / M) * (k * z₁ + j * z₂)) *
        appellPhiTilde M₀ s (scalePos (M : ℝ) (Nat.cast_pos.mpr hM) τ)
          (z₁ + j * (τ : ℂ) + ε) (z₂ + k * (τ : ℂ) - ε) (t / M) := by
  rw [appellPsiTilde]

/-- Vanishing of `zwegersPhiCorr` at $M_0 = 0$. -/
@[simp]
theorem zwegersPhiCorr_zero (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    zwegersPhiCorr 0 s τ z₁ z₂ t = 0 := by
  simp [zwegersPhiCorr_def]

/-- Factoring out the elliptic variable $t$ from `zwegersPhiCorr`. -/
theorem zwegersPhiCorr_eq_exp_mul_zero (M₀ : ℕ) (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    zwegersPhiCorr M₀ s τ z₁ z₂ t =
      cexp (-2 * π * I * ((M₀ : ℂ) / 2) * t) * zwegersPhiCorr M₀ s τ z₁ z₂ 0 := by
  rw [zwegersPhiCorr_def, zwegersPhiCorr_def]; dsimp only
  split_ifs with hm
  · simp only [mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    ring
  · simp

/-- Factoring out the elliptic variable $t$ from `appellPhiTilde`. -/
theorem appellPhiTilde_eq_exp_mul_zero (M₀ : ℕ) (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhiTilde M₀ s τ z₁ z₂ t =
      cexp (-2 * π * I * ((M₀ : ℂ) / 2) * t) * appellPhiTilde M₀ s τ z₁ z₂ 0 := by
  rw [appellPhiTilde_def, appellPhiTilde_def, appellPhi_eq_exp_mul_zero ((M₀ : ℝ) / 2),
    zwegersPhiCorr_eq_exp_mul_zero]
  push_cast; ring

/-- Factoring out the elliptic variable $t$ from `appellPsiTilde`. -/
theorem appellPsiTilde_eq_exp_mul_zero {M : ℕ} (M₀ : ℕ) (hM : 0 < M) (s ε j k : ℝ)
    (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPsiTilde M M₀ hM s ε j k τ z₁ z₂ t =
      cexp (-2 * π * I * (((M₀ : ℂ) / 2) / M) * t) *
        appellPsiTilde M M₀ hM s ε j k τ z₁ z₂ 0 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [appellPsiTilde_def, appellPsiTilde_def, appellPhiTilde_eq_exp_mul_zero M₀ s _ _ _ (t / M),
    zero_div]
  dsimp only
  rw [show cexp (-2 * π * I * ((M₀ : ℂ) / 2) * (t / M)) =
      cexp (-2 * π * I * (((M₀ : ℂ) / 2) / M) * t) by congr 1; field_simp [hM0]]
  ring

/-! ### 2. Vanishing of the Completion at $m = 1$ and $m = 1/2$ -/

private lemma kacWakimotoTheta_eq_neg_of_two_mul_eq (k : ℝ) {m : ℝ} (hm : 0 < m) (p : ℤ)
    (hp : 2 * k = 2 * m * (p : ℝ)) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta k m τ z = kacWakimotoTheta (-k) m τ z := by
  have hk : k = -k + 2 * m * (p : ℝ) := by linarith
  conv_lhs => rw [hk]
  exact kacWakimotoTheta_index_add_two_mul_int (-k) hm p τ z

private lemma zwegersPhiCorr_eq_zero_of_forall {M₀ : ℕ} (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ)
    (h : ∀ a ∈ Finset.range M₀, ∃ p : ℤ, 2 * (s + (a : ℝ)) = 2 * ((M₀ : ℝ) / 2) * (p : ℝ)) :
    zwegersPhiCorr M₀ s τ z₁ z₂ t = 0 := by
  rw [zwegersPhiCorr_def]; dsimp only
  split_ifs with hm
  · suffices ∑ a ∈ Finset.range M₀,
        zwegersPhiCorrTerm ((M₀ : ℝ) / 2) s hm τ z₁ z₂ a = 0 by simp [this]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨p, hp⟩ := h a ha
    have hθ := kacWakimotoTheta_eq_neg_of_two_mul_eq (s + a) hm p hp τ (z₁ + z₂)
    rw [zwegersPhiCorrTerm_def]; dsimp only; rw [hθ, sub_self, mul_zero, zero_mul]
  · rfl

/-- Vanishing of Zwegers' non-holomorphic correction $R^{[1, s]}$ for all $s \in \mathbb{Z}$. -/
theorem zwegersPhiCorr_two_int (s : ℤ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    zwegersPhiCorr 2 (s : ℝ) τ z₁ z₂ t = 0 :=
  zwegersPhiCorr_eq_zero_of_forall (s : ℝ) τ z₁ z₂ t fun a _ ↦ ⟨s + a, by norm_num⟩

/-- At level $m = 1$ ($M_0 = 2$) and $s \in \mathbb{Z}$, $\widetilde{\Phi}^{[1, s]}$ coincides with
$\Phi^{[1, s]}$. -/
theorem appellPhiTilde_two_int (s : ℤ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhiTilde 2 (s : ℝ) τ z₁ z₂ t = appellPhi 1 (s : ℝ) (τ : ℂ) z₁ z₂ t := by
  rw [appellPhiTilde_def, zwegersPhiCorr_two_int, add_zero,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num]

/-- At level $m = 1$ ($M_0 = 2$) and $s \in \mathbb{Z}$,
$\widetilde{\Psi}^{[M, 1; s; \varepsilon]}_{j, k}$ coincides with
$\Psi^{[M, 1; s; \varepsilon]}_{j, k}$. -/
theorem appellPsiTilde_two_int {M : ℕ} (hM : 0 < M) (s : ℤ) (ε j k : ℝ)
    (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPsiTilde M 2 hM (s : ℝ) ε j k τ z₁ z₂ t =
      appellPsi M 1 (s : ℝ) ε j k (τ : ℂ) z₁ z₂ t := by
  rw [appellPsiTilde_def, appellPsi_def, appellPhiTilde_two_int, coe_scalePos]
  dsimp only
  rw [show (((2 : ℕ) : ℝ) / 2 : ℝ) = 1 by norm_num, Complex.ofReal_one, Complex.ofReal_natCast]

/-- Exact Dedekind-eta and Jacobi-theta quotient evaluation of $\widetilde{\Phi}^{[1, s]}$ for
$s \in \mathbb{Z}$ away from lattice poles. -/
theorem appellPhiTilde_two_int_eq_theta_quot (s : ℤ) (τ : ℍ) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ ∉ τ.periodPair.lattice) (hz₂ : z₂ ∉ τ.periodPair.lattice) :
    appellPhiTilde 2 (s : ℝ) τ z₁ z₂ t =
      -I * cexp (-2 * π * I * t) *
        (η (τ : ℂ) ^ 3 * jacobiTheta11 (τ : ℂ) (z₁ + z₂) /
          (jacobiTheta11 (τ : ℂ) z₁ * jacobiTheta11 (τ : ℂ) z₂)) := by
  rw [appellPhiTilde_two_int]
  exact appellPhi_one_int_eq_eta_cube_mul_jacobiTheta11 τ.im_pos s z₁ z₂ t hz₁ hz₂

/-- Exact Dedekind-eta and Jacobi-theta quotient evaluation of
$\widetilde{\Psi}^{[M, 1; s; \varepsilon]}_{j, k}$ for $s \in \mathbb{Z}$ away from poles. -/
theorem appellPsiTilde_two_int_eq_theta_quot {M : ℕ} (hM : 0 < M) (s : ℤ) (ε j k : ℝ)
    (τ : ℍ) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * (τ : ℂ) + ε ∉
      (scalePos (M : ℝ) (Nat.cast_pos.mpr hM) τ).periodPair.lattice)
    (hz₂ : z₂ + k * (τ : ℂ) - ε ∉
      (scalePos (M : ℝ) (Nat.cast_pos.mpr hM) τ).periodPair.lattice) :
    appellPsiTilde M 2 hM (s : ℝ) ε j k τ z₁ z₂ t =
      -I * cexp (2 * π * I * (j * k * (τ : ℂ) + k * z₁ + j * z₂ - t) / M) *
        (η (M * (τ : ℂ)) ^ 3 * jacobiTheta11 (M * (τ : ℂ)) (z₁ + z₂ + (j + k) * (τ : ℂ)) /
          (jacobiTheta11 (M * (τ : ℂ)) (z₁ + j * (τ : ℂ) + ε) *
            jacobiTheta11 (M * (τ : ℂ)) (z₂ + k * (τ : ℂ) - ε))) := by
  have hτM : scalePos (M : ℝ) (Nat.cast_pos.mpr hM) τ =
      ⟨(M : ℂ) * (τ : ℂ), im_natCast_mul_pos hM τ.im_pos⟩ := by
    ext; simp [coe_scalePos]
  rw [appellPsiTilde_two_int]
  exact appellPsi_one_int_eq hM s ε j k τ.im_pos z₁ z₂ t (hτM ▸ hz₁) (hτM ▸ hz₂)

/-- Vanishing of Zwegers' non-holomorphic correction $R^{[1/2, s]}$ for $2s \in \mathbb{Z}$. -/
theorem zwegersPhiCorr_one_half_int {s : ℝ} (hs : ∃ n : ℤ, 2 * s = n) (τ : ℍ) (z₁ z₂ t : ℂ) :
    zwegersPhiCorr 1 s τ z₁ z₂ t = 0 := by
  obtain ⟨n, hn⟩ := hs
  exact zwegersPhiCorr_eq_zero_of_forall s τ z₁ z₂ t fun a _ ↦
    ⟨n + 2 * a, by norm_num; linarith⟩

/-- At level $m = 1/2$ ($M_0 = 1$) and $2s \in \mathbb{Z}$, $\widetilde{\Phi}^{[1/2, s]}$
coincides with $\Phi^{[1/2, s]}$. -/
theorem appellPhiTilde_one_half_int {s : ℝ} (hs : ∃ n : ℤ, 2 * s = n) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhiTilde 1 s τ z₁ z₂ t = appellPhi (1 / 2) s (τ : ℂ) z₁ z₂ t := by
  rw [appellPhiTilde_def, zwegersPhiCorr_one_half_int hs, add_zero,
    show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num]

/-- At level $m = 1/2$ ($M_0 = 1$) and $2s \in \mathbb{Z}$,
$\widetilde{\Psi}^{[M, 1/2; s; \varepsilon]}_{j, k}$ coincides with
$\Psi^{[M, 1/2; s; \varepsilon]}_{j, k}$. -/
theorem appellPsiTilde_one_half_int {M : ℕ} (hM : 0 < M) {s : ℝ} (hs : ∃ n : ℤ, 2 * s = n)
    (ε j k : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPsiTilde M 1 hM s ε j k τ z₁ z₂ t =
      appellPsi M (1 / 2) s ε j k (τ : ℂ) z₁ z₂ t := by
  rw [appellPsiTilde_def, appellPsi_def, appellPhiTilde_one_half_int hs, coe_scalePos]
  dsimp only
  rw [show (((1 : ℕ) : ℝ) / 2 : ℝ) = 1 / 2 by norm_num, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_natCast]

/-! ### 3. Spectral Shift Invariance $\widetilde{\Phi}^{[m, s+1]} = \widetilde{\Phi}^{[m, s]}$ -/

private lemma zwegersPhiCorr_sub_add_one {M₀ : ℕ} (hM₀ : 0 < M₀) (s : ℝ) (τ : ℍ)
    (z₁ z₂ t : ℂ) :
    zwegersPhiCorr M₀ s τ z₁ z₂ t - zwegersPhiCorr M₀ (s + 1) τ z₁ z₂ t =
      -(cexp (-2 * π * I * (((M₀ : ℝ) / 2 : ℝ) : ℂ) * t) *
        cexp (π * I * (s : ℂ) * (z₁ - z₂) -
          π * I * (s : ℂ) ^ 2 / (2 * (((M₀ : ℝ) / 2 : ℝ) : ℂ)) * (τ : ℂ)) *
        (kacWakimotoTheta s ((M₀ : ℝ) / 2) τ (z₁ + z₂) -
          kacWakimotoTheta (-s) ((M₀ : ℝ) / 2) τ (z₁ + z₂))) := by
  set m : ℝ := (M₀ : ℝ) / 2
  have hm : 0 < m := by positivity
  have hM₀C : (M₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM₀.ne'
  rw [zwegersPhiCorr_def, zwegersPhiCorr_def]; dsimp only
  split_ifs with hm'
  swap; · exact absurd hm hm'
  have hshift (a : ℕ) : zwegersPhiCorrTerm m (s + 1) hm' τ z₁ z₂ a =
      zwegersPhiCorrTerm m s hm' τ z₁ z₂ (a + 1) := by
    simp only [zwegersPhiCorrTerm_def, Nat.cast_add, Nat.cast_one]
    have hs : s + 1 + (a : ℝ) = s + ((a : ℝ) + 1) := by ring
    simp only [hs]
  have htele :
      (∑ a ∈ Finset.range M₀, zwegersPhiCorrTerm m s hm' τ z₁ z₂ a) -
        (∑ a ∈ Finset.range M₀, zwegersPhiCorrTerm m (s + 1) hm' τ z₁ z₂ a) =
        zwegersPhiCorrTerm m s hm' τ z₁ z₂ 0 - zwegersPhiCorrTerm m s hm' τ z₁ z₂ M₀ := by
    simp_rw [hshift, ← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub' (fun a ↦ zwegersPhiCorrTerm m s hm' τ z₁ z₂ a) M₀
  have hθ₁ : kacWakimotoTheta (s + (M₀ : ℝ)) m τ (z₁ + z₂) =
      kacWakimotoTheta s m τ (z₁ + z₂) := by
    rw [show s + (M₀ : ℝ) = s + 2 * m by simp [m]; ring]
    exact kacWakimotoTheta_add_two_mul s hm.ne' τ (z₁ + z₂)
  have hθ₂ : kacWakimotoTheta (-(s + (M₀ : ℝ))) m τ (z₁ + z₂) =
      kacWakimotoTheta (-s) m τ (z₁ + z₂) := by
    rw [show -(s + (M₀ : ℝ)) = -s + 2 * m * (-1 : ℤ) by simp [m]; ring]
    exact kacWakimotoTheta_index_add_two_mul_int (-s) hm (-1) τ (z₁ + z₂)
  set τ' : ℍ := scalePos (2 * m) (mul_pos two_pos hm') τ
  set u₀ : ℂ := (m : ℂ) * (z₁ - z₂) + 1 / 2 - ((s + (M₀ : ℝ) - m : ℝ) : ℂ) * (τ : ℂ)
  have hu : (m : ℂ) * (z₁ - z₂) + 1 / 2 - ((s - m : ℝ) : ℂ) * (τ : ℂ) = u₀ + (τ' : ℂ) := by
    rw [coe_scalePos]; dsimp [u₀]; push_cast [m]; ring
  set E₀ : ℂ := cexp (π * I * ((s - m : ℝ) : ℂ) * (z₁ - z₂) -
    π * I * ((s - m : ℝ) : ℂ) ^ 2 / (2 * (m : ℂ)) * (τ : ℂ))
  set E₁ : ℂ := cexp (π * I * ((s + (M₀ : ℝ) - m : ℝ) : ℂ) * (z₁ - z₂) -
    π * I * ((s + (M₀ : ℝ) - m : ℝ) : ℂ) ^ 2 / (2 * (m : ℂ)) * (τ : ℂ))
  have hE₁ : -(E₀ * cexp (2 * π * I * u₀ + π * I * (τ' : ℂ))) = E₁ := by
    dsimp [E₀, E₁, u₀]; rw [coe_scalePos, ← Complex.exp_add,
      show (π * I * ((s - m : ℝ) : ℂ) * (z₁ - z₂) -
          π * I * ((s - m : ℝ) : ℂ) ^ 2 / (2 * (m : ℂ)) * (τ : ℂ)) +
          (2 * π * I * ((m : ℂ) * (z₁ - z₂) + 1 / 2 - ((s + (M₀ : ℝ) - m : ℝ) : ℂ) * (τ : ℂ)) +
            π * I * (((2 * m : ℝ) : ℂ) * (τ : ℂ))) =
        π * I + (π * I * ((s + (M₀ : ℝ) - m : ℝ) : ℂ) * (z₁ - z₂) -
          π * I * ((s + (M₀ : ℝ) - m : ℝ) : ℂ) ^ 2 / (2 * (m : ℂ)) * (τ : ℂ)) by
        push_cast [m]; field_simp [hM₀C]; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hE₂ : (I / 2) * (E₀ * (2 * cexp (π * I * u₀ + 3 * π * I * (τ' : ℂ) / 4))) =
      -cexp (π * I * (s : ℂ) * (z₁ - z₂) - π * I * (s : ℂ) ^ 2 / (2 * (m : ℂ)) * (τ : ℂ)) := by
    rw [coe_scalePos, mul_left_comm E₀ 2, ← mul_assoc, show (I / 2) * 2 = I by ring]
    dsimp [E₀, u₀]
    rw [← Complex.exp_add, show (π * I * ((s - m : ℝ) : ℂ) * (z₁ - z₂) -
        π * I * ((s - m : ℝ) : ℂ) ^ 2 / (2 * (m : ℂ)) * (τ : ℂ)) +
        (π * I * ((m : ℂ) * (z₁ - z₂) + 1 / 2 - ((s + (M₀ : ℝ) - m : ℝ) : ℂ) * (τ : ℂ)) +
          3 * π * I * (((2 * m : ℝ) : ℂ) * (τ : ℂ)) / 4) =
      π / 2 * I + (π * I * (s : ℂ) * (z₁ - z₂) -
        π * I * (s : ℂ) ^ 2 / (2 * (m : ℂ)) * (τ : ℂ)) by
      push_cast [m]; field_simp [hM₀C]; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← mul_assoc, I_mul_I, neg_one_mul]
  have hterm : zwegersPhiCorrTerm m s hm' τ z₁ z₂ 0 - zwegersPhiCorrTerm m s hm' τ z₁ z₂ M₀ =
      (kacWakimotoTheta s m τ (z₁ + z₂) - kacWakimotoTheta (-s) m τ (z₁ + z₂)) *
        (E₀ * (2 * cexp (π * I * u₀ + 3 * π * I * (τ' : ℂ) / 4))) := by
    rw [zwegersPhiCorrTerm_def, zwegersPhiCorrTerm_def]
    simp only [Nat.cast_zero, add_zero]
    rw [hθ₁, hθ₂, hu, zwegersR_add_tau u₀ τ']
    change E₀ * _ * (-cexp (2 * π * I * u₀ + π * I * (τ' : ℂ)) * zwegersR u₀ τ' +
        2 * cexp (π * I * u₀ + 3 * π * I * (τ' : ℂ) / 4)) -
      E₁ * _ * zwegersR u₀ τ' = _
    linear_combination
      (kacWakimotoTheta s m τ (z₁ + z₂) - kacWakimotoTheta (-s) m τ (z₁ + z₂)) *
        zwegersR u₀ τ' * hE₁
  change (I / 2) * cexp (-2 * π * I * (m : ℂ) * t) *
      (∑ a ∈ Finset.range M₀, zwegersPhiCorrTerm m s hm' τ z₁ z₂ a) -
    (I / 2) * cexp (-2 * π * I * (m : ℂ) * t) *
      (∑ a ∈ Finset.range M₀, zwegersPhiCorrTerm m (s + 1) hm' τ z₁ z₂ a) = _
  rw [← mul_sub, htele, hterm]
  linear_combination cexp (-2 * π * I * (m : ℂ) * t) *
    (kacWakimotoTheta s m τ (z₁ + z₂) - kacWakimotoTheta (-s) m τ (z₁ + z₂)) * hE₂

/-- Spectral shift invariance of $\widetilde{\Phi}^{[M_0/2, s]}$ under $s \mapsto s + 1$ for
all $M_0 > 0$, $s \in \mathbb{R}$, and $(z_1, z_2)$ away from lattice poles. -/
theorem appellPhiTilde_add_one {M₀ : ℕ} (hM₀ : 0 < M₀) (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ ∉ τ.periodPair.lattice) (hz₂ : z₂ ∉ τ.periodPair.lattice) :
    appellPhiTilde M₀ (s + 1) τ z₁ z₂ t = appellPhiTilde M₀ s τ z₁ z₂ t := by
  have hm : (0 : ℝ) < (M₀ : ℝ) / 2 := by positivity
  have hz₁' := (forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice τ.im_pos z₁).mpr hz₁
  have hz₂' := (forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice τ.im_pos z₂).mpr hz₂
  have h1 := PaperLib.UpperHalfPlane.appellPhiSeries_sub_add_one hm s τ.im_pos z₁ z₂ t hz₁' hz₂'
  have h2 := zwegersPhiCorr_sub_add_one hM₀ s τ z₁ z₂ t
  rw [appellPhiTilde_def, appellPhiTilde_def]
  change PaperLib.UpperHalfPlane.appellPhiSeries 1 ((M₀ : ℝ) / 2) (s + 1) (τ : ℂ) z₁ z₂ t + _ =
    PaperLib.UpperHalfPlane.appellPhiSeries 1 ((M₀ : ℝ) / 2) s (τ : ℂ) z₁ z₂ t + _
  linear_combination -h1 - h2

/-- Integer spectral shift invariance
$\widetilde{\Phi}^{[M_0/2, s + n]} = \widetilde{\Phi}^{[M_0/2, s]}$ for $M_0 > 0$,
$s \in \mathbb{R}$, $n \in \mathbb{Z}$ away from lattice poles. -/
theorem appellPhiTilde_add_int {M₀ : ℕ} (hM₀ : 0 < M₀) (s : ℝ) (n : ℤ) (τ : ℍ) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ ∉ τ.periodPair.lattice) (hz₂ : z₂ ∉ τ.periodPair.lattice) :
    appellPhiTilde M₀ (s + (n : ℝ)) τ z₁ z₂ t = appellPhiTilde M₀ s τ z₁ z₂ t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    simpa [add_assoc] using (appellPhiTilde_add_one hM₀ (s + k) τ z₁ z₂ t hz₁ hz₂).trans ih
  | pred k ih =>
    have hstep := appellPhiTilde_add_one hM₀ (s - k - 1) τ z₁ z₂ t hz₁ hz₂
    rw [show s - (k : ℝ) - 1 + 1 = s - (k : ℝ) by ring] at hstep
    rw [show s + ((-(k : ℤ) : ℤ) : ℝ) = s - (k : ℝ) by push_cast; ring] at ih
    rw [show s + ((-(k : ℤ) - 1 : ℤ) : ℝ) = s - (k : ℝ) - 1 by push_cast; ring]
    exact hstep.symm.trans ih

/-- Spectral shift invariance of $\widetilde{\Psi}^{[M, M_0/2; s; \varepsilon]}_{j, k}$ under
$s \mapsto s + 1$ for $M, M_0 > 0$ away from lattice poles. -/
theorem appellPsiTilde_add_one {M M₀ : ℕ} (hM : 0 < M) (hM₀ : 0 < M₀) (s ε j k : ℝ)
    (τ : ℍ) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * (τ : ℂ) + ε ∉
      (scalePos (M : ℝ) (Nat.cast_pos.mpr hM) τ).periodPair.lattice)
    (hz₂ : z₂ + k * (τ : ℂ) - ε ∉
      (scalePos (M : ℝ) (Nat.cast_pos.mpr hM) τ).periodPair.lattice) :
    appellPsiTilde M M₀ hM (s + 1) ε j k τ z₁ z₂ t =
      appellPsiTilde M M₀ hM s ε j k τ z₁ z₂ t := by
  rw [appellPsiTilde_def, appellPsiTilde_def, appellPhiTilde_add_one hM₀ s _ _ _ _ hz₁ hz₂]

end PaperLib.ModularForm

end
