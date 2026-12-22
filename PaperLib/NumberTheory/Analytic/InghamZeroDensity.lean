/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

import PaperLib.NumberTheory.Analytic.CarlsonTypeII
import PaperLib.NumberTheory.Analytic.MollifiedZetaDetection
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletPower
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment

/-!
# Carlson–Ingham Sublinear Zero-Density Estimate for the Riemann Zeta Function

This module establishes the classical Carlson–Ingham zero-density estimate for the Riemann zeta
function in the critical strip `1/2 ≤ σ ≤ 1`, together with its consequence that no vertical
arithmetic progression strictly to the right of `Re s = 1/2` consists entirely of zeros of
`riemannZeta`.

All proofs are carried out unconditionally under standard Lean axioms by combining the global
zero-count bound `N(0, T) ≪ T log T`, parity-bucket `1`-separated zero reduction, the mollified
Mellin zero-detection dichotomy (`MollifiedZetaDetection`), the mean-value theorem for Dirichlet
polynomials (`DirichletMeanValue`), and the fourth-power moment of `riemannZeta` on `Re s = 1/2`
(`ZetaFourthMoment`).

## Main results

- `RiemannZeta.exists_carlson_zero_density`: there exist absolute constants `C > 0` and `B ≥ 0`
  such that for every `T ≥ 3` and every `1/2 ≤ σ ≤ 1`,
  `N(σ, T) ≤ C * T^((3 - 4*σ + 2*σ^2) / (2 - σ)) * (Real.log T)^B`.
- `RiemannZeta.not_forall_riemannZeta_sub_mul_I_eq_zero`: for any `ρ : ℂ` with `1 / 2 < ρ.re` and
  any nonzero `τ : ℝ`, it is not the case that `riemannZeta (ρ - n * τ * I) = 0` for all `n : ℕ`.

## References

* F. Carlson, *Über die Nullstellen der Dirichletschen Reihen und der Riemannschen
  $\zeta$-Funktion*, Ark. Mat. Astron. Fys. 15 (1920), no. 20, 1--28.
* A. E. Ingham, *On the estimation of $N(\sigma, T)$*, Quart. J. Math. Oxford Ser. 11 (1940),
  291--292.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), American Mathematical Society
  Colloquium Publications 53, Providence, RI, Ch. 10, ISBN 978-0-8218-3633-0.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory* (2007),
  Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, Cambridge, Ch. 9,
  ISBN 978-0-521-84903-6.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function* (1986), 2nd ed.,
  Oxford University Press, Oxford, Ch. 9, ISBN 0-19-853369-1.
* Juan Manzur, Waleed Noor, *A Hardy-space operator acting on $ζ$-zeros*, arXiv:2610.03568
  (2026) (source licensed under CC BY 4.0).

## Tags

Riemann zeta function, zero-density estimate, Carlson-Ingham, analytic number theory
-/

public section

open scoped Real Topology ArithmeticFunction ArithmeticFunction.Moebius
open Complex Filter MeasureTheory Set Finset

namespace RiemannZeta

private lemma zetaZeroCount_eq_sum (σ T : ℝ) :
    zetaZeroCount σ T = ∑ ρ ∈ zetaZerosInBox σ T, zetaZeroOrder ρ := rfl

/-! ### Section 1: Carlson–Ingham Exponent Identities and Boundary Estimates -/

private lemma carlsonExponent_eq_one_sub {σ : ℝ} (hσ : σ ≠ 2) :
    (3 - 4 * σ + 2 * σ ^ 2) / (2 - σ) = 1 - (2 * σ - 1) * (1 - σ) / (2 - σ) := by
  have h2 : 2 - σ ≠ 0 := sub_ne_zero.mpr hσ.symm
  field_simp [h2]; ring

private lemma carlsonExponent_bounds {σ : ℝ} (hlo : (1 / 2 : ℝ) ≤ σ) (hhi : σ ≤ 1) :
    0 ≤ (3 - 4 * σ + 2 * σ ^ 2) / (2 - σ) ∧ (3 - 4 * σ + 2 * σ ^ 2) / (2 - σ) ≤ 1 := by
  have hnum_nn : 0 ≤ 3 - 4 * σ + 2 * σ ^ 2 := by nlinarith [sq_nonneg (σ - 1)]
  refine ⟨div_nonneg hnum_nn (by linarith), ?_⟩
  rw [carlsonExponent_eq_one_sub (by linarith)]
  have hprod_nn : 0 ≤ (2 * σ - 1) * (1 - σ) / (2 - σ) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

private lemma carlson_exponent_identities {T σ : ℝ} (hT : 1 ≤ T)
    (_hlo : (1 / 2 : ℝ) ≤ σ) (hhi : σ ≤ 1) :
    let X : ℝ := T ^ ((1 - σ) / (2 - σ))
    T * X ^ (1 - 2 * σ) = T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) ∧
    X ^ (2 - 2 * σ) ≤ T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) ∧
    T * X ^ (2 * (1 / 2 - σ)) = T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) := by
  intro X
  have hT_pos : 0 < T := by linarith
  have h2σ : 2 - σ ≠ 0 := by linarith
  have hpow_mul : ∀ b : ℝ, X ^ b = T ^ ((1 - σ) / (2 - σ) * b) := fun b ↦ by
    dsimp only [X]; rw [← Real.rpow_mul hT_pos.le]
  have hid1 : T * X ^ (1 - 2 * σ) = T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) := by
    rw [hpow_mul]
    conv_lhs => arg 1; rw [← Real.rpow_one T]
    rw [← Real.rpow_add hT_pos]
    congr 1; field_simp [h2σ]; ring
  have hle2 : X ^ (2 - 2 * σ) ≤ T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) := by
    rw [hpow_mul]
    refine Real.rpow_le_rpow_of_exponent_le hT ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith : 0 < 2 - σ)]
    nlinarith
  have hid3 : T * X ^ (2 * (1 / 2 - σ)) = T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) := by
    rw [show 2 * (1 / 2 - σ) = 1 - 2 * σ by ring]; exact hid1
  exact ⟨hid1, hle2, hid3⟩

private lemma carlsonExponent_ge_one_sub_of_near_boundary {T σ : ℝ} (hT : 3 ≤ T)
    (hlo : (1 / 2 : ℝ) ≤ σ) (hhi : σ ≤ 1)
    (hnear : σ ≤ 1 / 2 + 1 / Real.log T ∨ 1 - 10 / Real.log T ≤ σ) :
    1 - 10 / Real.log T ≤ (3 - 4 * σ + 2 * σ ^ 2) / (2 - σ) := by
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  rw [carlsonExponent_eq_one_sub (by linarith)]
  have hdiv_le : (2 * σ - 1) * (1 - σ) / (2 - σ) ≤ (2 * σ - 1) * (1 - σ) :=
    div_le_self (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rcases hnear with hleft | hright
  · have h1 : 2 * σ - 1 ≤ 2 / Real.log T := by
      have : 2 * (1 / Real.log T) = 2 / Real.log T := by ring
      linarith
    have h2' : (2 * σ - 1) * (1 - σ) ≤ 2 / Real.log T := by
      nlinarith [show (0 : ℝ) ≤ 1 - σ by linarith, show (1 - σ : ℝ) ≤ 1 by linarith]
    have h3 : 2 / Real.log T ≤ 10 / Real.log T :=
      div_le_div_of_nonneg_right (by norm_num) hlog_pos.le
    linarith
  · have h1 : 1 - σ ≤ 10 / Real.log T := by linarith
    have h2' : (2 * σ - 1) * (1 - σ) ≤ 10 / Real.log T :=
      (mul_le_of_le_one_left (by linarith) (by linarith)).trans h1
    linarith

private lemma exists_carlson_boundary_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T → ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 1 →
      (σ ≤ 1 / 2 + 1 / Real.log T ∨ 1 - 10 / Real.log T ≤ σ) →
      (zetaZeroCount σ T : ℝ) ≤
        C * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * Real.log T := by
  obtain ⟨C₀, hC₀, hzero⟩ := exists_zetaZeroCount_zero_le
  refine ⟨C₀ * Real.exp 10, by positivity, fun T hT σ hlo hhi hnear ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hanti : (zetaZeroCount σ T : ℝ) ≤ (zetaZeroCount 0 T : ℝ) := by
    exact_mod_cast zetaZeroCount_anti_left (by linarith : (0 : ℝ) ≤ σ)
  have hN0 : (zetaZeroCount σ T : ℝ) ≤ C₀ * T * Real.log T := hanti.trans (hzero T (by linarith))
  have hexp_ge := carlsonExponent_ge_one_sub_of_near_boundary hT hlo hhi hnear
  have hT_eq : T = Real.exp 10 * T ^ (1 - 10 / Real.log T) := by
    rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_add]
    have harg : 10 + Real.log T * (1 - 10 / Real.log T) = Real.log T := by
      field_simp [hlog_pos.ne']; ring
    rw [harg, Real.exp_log hT_pos]
  have hrpow_le : T ^ (1 - 10 / Real.log T) ≤ T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge
  calc (zetaZeroCount σ T : ℝ) ≤ C₀ * T * Real.log T := hN0
    _ = (C₀ * Real.exp 10) * T ^ (1 - 10 / Real.log T) * Real.log T := by
        have h1 : C₀ * T = (C₀ * Real.exp 10) * T ^ (1 - 10 / Real.log T) := by
          conv_lhs => rw [hT_eq]
          ring
        rw [h1]
    _ ≤ (C₀ * Real.exp 10) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * Real.log T := by gcongr

/-! ### Section 2: Type I Large-Values Bound on the Mollified Dirichlet Polynomial -/

private lemma log_two_mul_cube_le {T M : ℝ} (hT : Real.exp 200 ≤ T)
    (hM_ge1 : 1 ≤ M) (hM_le : M ≤ T ^ (1 / 3 : ℝ) * (Real.log T) ^ 2 + 1) :
    (1 + Real.log (2 * M)) ^ 3 ≤ 8 * (Real.log T) ^ 3 := by
  have hT_pos : 0 < T := (Real.exp_pos 200).trans_le hT
  have hT_ge1 : 1 ≤ T := by linarith [Real.add_one_le_exp 200]
  have hlogT_ge : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  have h2MT : 2 * M ≤ T := by
    have hT23 : T ^ (2 / 3 : ℝ) * 4 ≤ T := by
      have h4 : (4 : ℝ) ≤ T ^ (1 / 3 : ℝ) := by
        have : Real.exp 60 ≤ T ^ (1 / 3 : ℝ) := by
          rw [Real.rpow_def_of_pos hT_pos]; exact Real.exp_le_exp.mpr (by linarith)
        linarith [Real.add_one_le_exp 60]
      calc T ^ (2 / 3 : ℝ) * 4 ≤ T ^ (2 / 3 : ℝ) * T ^ (1 / 3 : ℝ) := by gcongr
        _ = T := by rw [← Real.rpow_add hT_pos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num,
            Real.rpow_one]
    have hlog2_T13 : (Real.log T) ^ 2 ≤ T ^ (1 / 3 : ℝ) := by
      have hstep : Real.log T / 18 ≤ Real.exp (Real.log T / 18) := by
        linarith [Real.add_one_le_exp (Real.log T / 18)]
      have hpow6 : (Real.log T / 18) ^ 6 ≤ T ^ (1 / 3 : ℝ) := by
        have h1' := pow_le_pow_left₀ (by positivity) hstep 6
        have h2' : (Real.exp (Real.log T / 18)) ^ 6 = T ^ (1 / 3 : ℝ) := by
          rw [← Real.exp_natCast_mul, Real.rpow_def_of_pos hT_pos]; congr 1; push_cast; ring
        linarith
      have hL4 : (18 : ℝ) ^ 6 ≤ (Real.log T) ^ 4 := by
        have h1' : (200 : ℝ) ^ 4 ≤ (Real.log T) ^ 4 := pow_le_pow_left₀ (by norm_num) hlogT_ge 4
        norm_num at h1' ⊢; linarith
      have hmul := mul_le_mul_of_nonneg_right hL4 (sq_nonneg (Real.log T))
      have hdiv :
          (Real.log T / 18) ^ 6 = (Real.log T) ^ 4 * (Real.log T) ^ 2 / (18 : ℝ) ^ 6 := by ring
      have h6 : (Real.log T) ^ 2 ≤ (Real.log T / 18) ^ 6 := by
        rw [hdiv, le_div_iff₀ (by norm_num : (0 : ℝ) < (18 : ℝ) ^ 6)]; linarith
      exact h6.trans hpow6
    have h1' : T ^ (1 / 3 : ℝ) * (Real.log T) ^ 2 ≤ T ^ (2 / 3 : ℝ) := by
      calc T ^ (1 / 3 : ℝ) * (Real.log T) ^ 2 ≤ T ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ) := by gcongr
        _ = T ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    have hT23_ge1 : (1 : ℝ) ≤ T ^ (2 / 3 : ℝ) := Real.one_le_rpow hT_ge1 (by norm_num)
    linarith
  have hlog_le : 1 + Real.log (2 * M) ≤ 2 * Real.log T := by
    have h1 := Real.log_le_log (by positivity) h2MT
    linarith
  have hlog_nn : 0 ≤ 1 + Real.log (2 * M) := by
    have h1 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * M)
    linarith
  calc (1 + Real.log (2 * M)) ^ 3 ≤ (2 * Real.log T) ^ 3 := pow_le_pow_left₀ hlog_nn hlog_le 3
    _ = 8 * (Real.log T) ^ 3 := by ring

private lemma carlson_type_I_dyadic_factor_le {T σ M : ℝ} (hT : Real.exp 200 ≤ T)
    (hσ_lo : (1 / 2 : ℝ) ≤ σ) (hσ_hi : σ ≤ 1)
    (hM_lo_bound : T ^ ((1 - σ) / (2 - σ)) / 2 ≤ M)
    (hM_hi_bound : M ≤ T ^ ((1 - σ) / (2 - σ)) * (Real.log T) ^ 2 + 1) :
    (T + M) * (M ^ (-2 * σ) * (2 * M)) ≤
      32 * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 2 := by
  have hT_pos : 0 < T := (Real.exp_pos 200).trans_le hT
  have hT_ge1 : 1 ≤ T := by linarith [Real.add_one_le_exp 200]
  have hlogT_ge : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  set X : ℝ := T ^ ((1 - σ) / (2 - σ))
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hT_pos _
  have hX_ge1 : 1 ≤ X := Real.one_le_rpow hT_ge1 (div_nonneg (by linarith) (by linarith))
  have hM_pos : 0 < M := by linarith
  obtain ⟨hid1, hle2, _⟩ := carlson_exponent_identities hT_ge1 hσ_lo hσ_hi
  have hM_comb : M ^ (-2 * σ) * (2 * M) = 2 * M ^ (1 - 2 * σ) := by
    have h1m : M = M ^ (1 : ℝ) := (Real.rpow_one _).symm
    calc M ^ (-2 * σ) * (2 * M)
        = 2 * (M ^ (-2 * σ) * M ^ (1 : ℝ)) := by (conv_lhs => arg 2; rw [h1m]); ring
      _ = 2 * M ^ (-2 * σ + 1) := by rw [← Real.rpow_add hM_pos]
      _ = 2 * M ^ (1 - 2 * σ) := by ring_nf
  have hM_lo : M ^ (1 - 2 * σ) ≤ 2 * X ^ (1 - 2 * σ) := by
    calc M ^ (1 - 2 * σ) ≤ (X / 2) ^ (1 - 2 * σ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hM_lo_bound (by linarith)
      _ = (2 : ℝ) ^ (2 * σ - 1) * X ^ (1 - 2 * σ) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_comm]
          ring_nf
      _ ≤ 2 * X ^ (1 - 2 * σ) := by
          have h2p : (2 : ℝ) ^ (2 * σ - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          rw [Real.rpow_one] at h2p; gcongr
  have hM2_hi : M * M ^ (1 - 2 * σ) ≤
      2 * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 2 := by
    have hM_pow2 : M * M ^ (1 - 2 * σ) = M ^ (2 - 2 * σ) := by
      have h1m : M = M ^ (1 : ℝ) := (Real.rpow_one _).symm
      conv_lhs => arg 1; rw [h1m]
      rw [← Real.rpow_add hM_pos]; ring_nf
    have hMU : M ≤ 2 * X * (Real.log T) ^ 2 := by
      have h2 : (1 : ℝ) ≤ X * (Real.log T) ^ 2 := by nlinarith
      linarith
    rw [hM_pow2]
    calc M ^ (2 - 2 * σ) ≤ (2 * X * (Real.log T) ^ 2) ^ (2 - 2 * σ) :=
          Real.rpow_le_rpow hM_pos.le hMU (by linarith)
      _ = ((2 * (Real.log T) ^ 2) ^ (2 - 2 * σ)) * X ^ (2 - 2 * σ) := by
          rw [show 2 * X * (Real.log T) ^ 2 = (2 * (Real.log T) ^ 2) * X by ring,
            Real.mul_rpow (by positivity) hX_pos.le]
      _ ≤ (2 * (Real.log T) ^ 2) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) := by
          have hbase : 1 ≤ 2 * (Real.log T) ^ 2 := by nlinarith
          have hp : (2 * (Real.log T) ^ 2) ^ (2 - 2 * σ) ≤ (2 * (Real.log T) ^ 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
          rw [Real.rpow_one] at hp
          gcongr
      _ = 2 * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 2 := by ring
  rw [hM_comb]
  have hT_part : T * (2 * M ^ (1 - 2 * σ)) ≤
      4 * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 2 := by
    have hlog2_ge1 : (1 : ℝ) ≤ (Real.log T) ^ 2 := by nlinarith
    calc T * (2 * M ^ (1 - 2 * σ))
        ≤ T * (2 * (2 * X ^ (1 - 2 * σ))) := by gcongr
      _ = 4 * (T * X ^ (1 - 2 * σ)) := by ring
      _ = 4 * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) := by rw [hid1]
      _ ≤ 4 * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 2 := by
          nlinarith [Real.rpow_pos_of_pos hT_pos ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ))]
  calc (T + M) * (2 * M ^ (1 - 2 * σ))
      = T * (2 * M ^ (1 - 2 * σ)) + 2 * (M * M ^ (1 - 2 * σ)) := by ring
    _ ≤ 4 * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 2 +
          2 * (2 * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 2) := by linarith
    _ ≤ 32 * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 2 := by
        have : 0 ≤ T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 2 := by positivity
        linarith

private lemma exists_carlson_type_I_card_le :
    ∃ C_I : ℝ, 0 < C_I ∧
      ∀ T σ : ℝ, Real.exp 200 ≤ T →
        (1 / 2 + 1 / Real.log T : ℝ) < σ → σ < 1 - 10 / Real.log T →
        let X : ℝ := T ^ ((1 - σ) / (2 - σ))
        let X₀ : ℕ := Nat.floor X
        let U : ℕ := Nat.ceil (X * (Real.log T) ^ 2)
        ∀ S₁ : Finset ℂ,
          (∀ ρ₁ ∈ S₁, ∀ ρ₂ ∈ S₁, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
          (∀ ρ ∈ S₁, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
          (∀ ρ ∈ S₁, (1 / 4 : ℝ) ≤
            ‖∑ n ∈ Finset.Ioc X₀ U,
              (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / X) : ℂ)) * (n : ℂ) ^ (-ρ)‖) →
          (S₁.card : ℝ) ≤
            C_I * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 8 := by
  obtain ⟨Cmv, hCmv, hmv⟩ := exists_sum_norm_dyadic_dirichletSum_sq_le
  refine ⟨2048 * (4 * Real.exp 4) * (2 * Cmv) * 64, by positivity, ?_⟩
  intro T σ hT hσ_lo hσ_hi X X₀ U S₁ hsep hbox hI
  -- Step 1: Scale bounds and dyadic block count L ≪ log T
  obtain ⟨hX_pos, hX_ge16, _, hX_T, hX₀1, hX₀_half, _, _, hX₀_U, hU_T⟩ :=
    carlson_scale_bounds hT hσ_lo hσ_hi
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT
  have hT_ge3 : (3 : ℝ) ≤ T := by linarith [Real.add_one_le_exp 200]
  have hlogT_ge : (200 : ℝ) ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  have hlogT_pos : 0 < Real.log T := by linarith
  have hσ_lo' : (1 / 2 : ℝ) ≤ σ := by have := div_pos zero_lt_one hlogT_pos; linarith
  have hσ_hi' : σ ≤ 1 := by have := div_pos (by norm_num : (0 : ℝ) < 10) hlogT_pos; linarith
  let L : ℕ := Nat.log 2 U + 1
  have hL_pos : 1 ≤ L := Nat.succ_pos _
  have hL_le : (L : ℝ) ≤ 3 * Real.log T := by
    have h2log : (2 : ℝ) ^ (Nat.log 2 U) ≤ T := by
      have hU_ne0 : U ≠ 0 := by have : 1 ≤ U := hX₀1.trans hX₀_U; omega
      have h1 : 2 ^ Nat.log 2 U ≤ U := Nat.pow_log_le_self 2 hU_ne0
      have h2 : ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast h1
      push_cast at h2; exact h2.trans hU_T
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.log 2 + Real.log 2 = Real.log 4 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h2 : (1 : ℝ) ≤ Real.log 4 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      linarith
    have hnat_le : (Nat.log 2 U : ℝ) ≤ 2 * Real.log T := by
      have h1 := Real.log_le_log (by positivity) h2log
      rw [Real.log_pow] at h1
      nlinarith
    have hL_cast : (L : ℝ) = (Nat.log 2 U : ℝ) + 1 := by dsimp only [L]; push_cast; ring
    linarith
  -- Step 2: Dyadic decomposition of (X₀, U] and pigeonhole selection of a block M = 2^k X₀
  let b : ℕ → ℂ := fun n ↦
    if n ≤ U then mollifierConv X₀ n * (Real.exp (-(n : ℝ) / X) : ℂ) else 0
  let blockSum : ℕ → ℂ → ℂ := fun k ρ ↦
    ∑ m ∈ Finset.Ioc (2 ^ k * X₀) (2 * (2 ^ k * X₀)), b m * (m : ℂ) ^ (-ρ)
  have hcover : ∀ ρ ∈ S₁, ∃ k ∈ Finset.range L, 1 / (4 * (L : ℝ)) ≤ ‖blockSum k ρ‖ := by
    intro ρ hρ
    have hdisj : (Finset.range L : Set ℕ).PairwiseDisjoint
        (fun k ↦ Finset.Ioc (2 ^ k * X₀) (2 * (2 ^ k * X₀))) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_Ioc] at hm1 hm2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
        have : 2 * (2 ^ k₁ * X₀) = 2 ^ (k₁ + 1) * X₀ := by ring
        nlinarith
      · have hpow : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
        have : 2 * (2 ^ k₂ * X₀) = 2 ^ (k₂ + 1) * X₀ := by ring
        nlinarith
    have hX₀_pos : 1 ≤ X₀ := hX₀1
    have hsub : Finset.Ioc X₀ U ⊆
        (Finset.range L).biUnion (fun k ↦ Finset.Ioc (2 ^ k * X₀) (2 * (2 ^ k * X₀))) := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [Finset.mem_biUnion]
      let k : ℕ := Nat.log 2 ((n - 1) / X₀)
      have hq_pos : (n - 1) / X₀ ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨by omega, by omega⟩
      have hk_lo : 2 ^ k ≤ (n - 1) / X₀ := Nat.pow_log_le_self 2 hq_pos
      have hk_hi : (n - 1) / X₀ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hk_ltL : k ∈ Finset.range L := by
        rw [Finset.mem_range]
        have hq_le : (n - 1) / X₀ ≤ U := (Nat.div_le_self _ _).trans (by omega)
        have hlog_le : k ≤ Nat.log 2 U := Nat.log_mono_right hq_le
        dsimp only [L]; omega
      refine ⟨k, hk_ltL, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · have h1 : 2 ^ k * X₀ ≤ (n - 1) / X₀ * X₀ := Nat.mul_le_mul_right X₀ hk_lo
        have h2 : (n - 1) / X₀ * X₀ ≤ n - 1 := Nat.div_mul_le_self (n - 1) X₀
        omega
      · have h1 : n - 1 < 2 ^ (k + 1) * X₀ := (Nat.div_lt_iff_lt_mul (by omega)).mp hk_hi
        have h2 : 2 ^ (k + 1) * X₀ = 2 * (2 ^ k * X₀) := by ring
        omega
    have hsum_eq : ∑ n ∈ Finset.Ioc X₀ U,
        (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / X) : ℂ)) * (n : ℂ) ^ (-ρ) =
        ∑ k ∈ Finset.range L, blockSum k ρ := by
      rw [← Finset.sum_biUnion hdisj, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.mem_Ioc] at hn; simp [b, hn.2]
      · intro n hn hnot
        rw [Finset.mem_biUnion] at hn
        obtain ⟨k, _, hkm⟩ := hn
        rw [Finset.mem_Ioc] at hkm
        have hX₀_le : X₀ ≤ 2 ^ k * X₀ := Nat.le_mul_of_pos_left X₀ (Nat.pow_pos (by norm_num))
        rw [Finset.mem_Ioc] at hnot
        have hgtU : ¬ n ≤ U := by omega
        simp [b, hgtU]
    have h14 : (1 / 4 : ℝ) ≤ ∑ k ∈ Finset.range L, ‖blockSum k ρ‖ := by
      have h := hI ρ hρ
      rw [hsum_eq] at h
      exact h.trans (norm_sum_le _ _)
    by_contra hall
    push Not at hall
    have hlt_sum : ∑ k ∈ Finset.range L, ‖blockSum k ρ‖ <
        ∑ _k ∈ Finset.range L, (1 / (4 * (L : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt_sum
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod : (L : ℝ) * (1 / (4 * (L : ℝ))) = 1 / 4 := by field_simp [hL_ne]
    linarith
  have hsum_fib : S₁.card ≤
      ∑ k ∈ Finset.range L, (S₁.filter fun ρ ↦ 1 / (4 * (L : ℝ)) ≤ ‖blockSum k ρ‖).card := by
    calc S₁.card = ∑ _ρ ∈ S₁, 1 := by simp
      _ ≤ ∑ ρ ∈ S₁, ∑ k ∈ Finset.range L,
            if 1 / (4 * (L : ℝ)) ≤ ‖blockSum k ρ‖ then 1 else 0 := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          obtain ⟨k, hk, hbk⟩ := hcover ρ hρ
          calc 1 = if 1 / (4 * (L : ℝ)) ≤ ‖blockSum k ρ‖ then 1 else 0 := by split_ifs; rfl
            _ ≤ ∑ k ∈ Finset.range L,
                  if 1 / (4 * (L : ℝ)) ≤ ‖blockSum k ρ‖ then 1 else 0 :=
                Finset.single_le_sum
                  (f := fun k ↦ if 1 / (4 * (L : ℝ)) ≤ ‖blockSum k ρ‖ then 1 else 0)
                  (fun _ _ ↦ Nat.zero_le _) hk
      _ = ∑ k ∈ Finset.range L,
            (S₁.filter fun ρ ↦ 1 / (4 * (L : ℝ)) ≤ ‖blockSum k ρ‖).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.card_filter]
  obtain ⟨k, _, hk_max⟩ : ∃ k ∈ Finset.range L,
      (S₁.card : ℝ) ≤ (L : ℝ) *
        ((S₁.filter fun ρ ↦ 1 / (4 * (L : ℝ)) ≤ ‖blockSum k ρ‖).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ k ∈ Finset.range L,
        ((S₁.filter fun ρ ↦ 1 / (4 * (L : ℝ)) ≤ ‖blockSum k ρ‖).card : ℝ) <
        ∑ _k ∈ Finset.range L, ((S₁.card : ℝ) / (L : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun k hk ↦ ?_
      rw [lt_div_iff₀' (by positivity : (0 : ℝ) < (L : ℝ))]
      exact hno k hk
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod : (L : ℝ) * ((S₁.card : ℝ) / (L : ℝ)) = (S₁.card : ℝ) := by field_simp [hL_ne]
    have hcast : (S₁.card : ℝ) ≤ ∑ k ∈ Finset.range L,
        ((S₁.filter fun ρ ↦ 1 / (4 * (L : ℝ)) ≤ ‖blockSum k ρ‖).card : ℝ) := by
      exact_mod_cast hsum_fib
    linarith
  -- Step 3: Large-values bound on the selected block via Montgomery–Vaughan
  set M : ℕ := 2 ^ k * X₀
  have hM_ge1 : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by norm_num)) hX₀1
  have hM_ge_X₀ : X₀ ≤ M := Nat.le_mul_of_pos_left X₀ (Nat.pow_pos (by norm_num))
  by_cases hne_empty : (S₁.filter fun ρ ↦ 1 / (4 * (L : ℝ)) ≤ ‖blockSum k ρ‖).Nonempty
  · have hM_le_U : M ≤ U := by
      obtain ⟨ρ, hρ⟩ := hne_empty
      rw [Finset.mem_filter] at hρ
      by_contra hgtU
      have hzero_sum : blockSum k ρ = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_Ioc] at hm
        have : ¬ m ≤ U := by omega
        simp [b, this]
      rw [hzero_sum, norm_zero] at hρ
      have : 0 < 1 / (4 * (L : ℝ)) := by positivity
      linarith
    set S_sub := S₁.filter fun ρ ↦ 1 / (4 * (L : ℝ)) ≤ ‖blockSum k ρ‖
    set V : ℝ := 1 / (4 * (L : ℝ))
    have hV_pos : 0 < V := by positivity
    have hlv := card_large_values_shift_le (M := M) hM_ge1 hV_pos
      (A := 2 * Cmv * (T + (M : ℝ))) (B := 0) (by positivity) le_rfl
      (b := b) (S := S_sub)
      (fun ρ hρ ↦ by
        have h := hbox ρ (Finset.mem_of_mem_filter ρ hρ)
        exact ⟨h.1, by linarith [h.2.1]⟩)
      (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
      (fun j ↦ by
        intro a_j V_j G_j S_j
        rw [zero_mul, add_zero]
        have hVj_pos : 0 < V_j := by dsimp only [V_j]; positivity
        have hS_im : ∀ t ∈ S_j.image Complex.im, |t| ≤ T := by
          intro t ht
          obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ht
          exact (hbox ρ (Finset.mem_of_mem_filter ρ (Finset.mem_of_mem_filter ρ hρ))).2.2
        have hS_inj : Set.InjOn Complex.im (S_j : Set ℂ) := by
          intro ρ₁ hρ₁ ρ₂ hρ₂ him
          by_contra hne
          have h1 := hsep ρ₁ (Finset.mem_of_mem_filter ρ₁ (Finset.mem_of_mem_filter ρ₁ hρ₁))
            ρ₂ (Finset.mem_of_mem_filter ρ₂ (Finset.mem_of_mem_filter ρ₂ hρ₂)) hne
          rw [him, sub_self, abs_zero] at h1; linarith
        have hS_pair : ((S_j.image Complex.im : Finset ℝ) : Set ℝ).Pairwise
            (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|) := by
          intro t₁ ht₁ t₂ ht₂ hne
          obtain ⟨ρ₁, hρ₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₁)
          obtain ⟨ρ₂, hρ₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₂)
          exact hsep ρ₁ (Finset.mem_of_mem_filter ρ₁ (Finset.mem_of_mem_filter ρ₁ hρ₁))
            ρ₂ (Finset.mem_of_mem_filter ρ₂ (Finset.mem_of_mem_filter ρ₂ hρ₂))
            (fun h ↦ hne (congrArg Complex.im h))
        have hmv_j := hmv M a_j T (S_j.image Complex.im) hM_ge1 (by linarith) hS_im hS_pair
        have hsum_eq : ∑ t ∈ S_j.image Complex.im,
            ‖∑ m ∈ Finset.Ioc M (2 * M), a_j m * (m : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 =
            ∑ ρ ∈ S_j, ‖∑ m ∈ Finset.Ioc M (2 * M), a_j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖ ^ 2 :=
          Finset.sum_image hS_inj
        have hlow : (S_j.card : ℝ) * V_j ^ 2 ≤
            ∑ ρ ∈ S_j, ‖∑ m ∈ Finset.Ioc M (2 * M), a_j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖ ^ 2 := by
          calc (S_j.card : ℝ) * V_j ^ 2 = ∑ _ρ ∈ S_j, V_j ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ ρ ∈ S_j,
                  ‖∑ m ∈ Finset.Ioc M (2 * M), a_j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖ ^ 2 := by
                refine Finset.sum_le_sum fun ρ hρ ↦ ?_
                exact pow_le_pow_left₀ hVj_pos.le (Finset.mem_filter.mp hρ).2 2
        have htot : (S_j.card : ℝ) * V_j ^ 2 ≤ 2 * Cmv * (T + (M : ℝ)) * G_j := by
          calc (S_j.card : ℝ) * V_j ^ 2
              ≤ Cmv * (T + (M : ℝ)) * G_j := hlow.trans (hsum_eq ▸ hmv_j)
            _ ≤ 2 * Cmv * (T + (M : ℝ)) * G_j := by
                nlinarith [mul_pos hCmv (by positivity : 0 < T + (M : ℝ))]
        rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hVj_pos)]
        exact htot)
    dsimp only at hlv
    rw [mul_zero, zero_mul, add_zero] at hlv
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hG₀_le : ∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) ≤
        (M : ℝ) ^ (-2 * σ) * ((2 * (M : ℝ)) * (1 + Real.log (2 * (M : ℝ))) ^ 3) := by
      have h1 : ∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) ≤
          (M : ℝ) ^ (-2 * σ) * ∑ m ∈ Finset.Icc 1 (2 * M), (iterDivCount 4 m : ℝ) := by
        rw [Finset.mul_sum]
        calc ∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
            ≤ ∑ m ∈ Finset.Ioc M (2 * M), (M : ℝ) ^ (-2 * σ) * (iterDivCount 4 m : ℝ) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              rw [Finset.mem_Ioc] at hm
              have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
              have hbm : ‖b m‖ ≤ (iterDivCount 2 m : ℝ) := by
                dsimp only [b]; split_ifs
                · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
                  have hexp1 : Real.exp (-(m : ℝ) / X) ≤ 1 :=
                    Real.exp_le_one_iff.mpr
                      (div_nonpos_of_nonpos_of_nonneg
                        (neg_nonpos.mpr (Nat.cast_nonneg m)) hX_pos.le)
                  have hconv := norm_mollifierConv_le_iterDivCount X₀ m
                  nlinarith [norm_nonneg (mollifierConv X₀ m)]
                · simp
              have hbm4 : ‖b m‖ ^ 2 ≤ (iterDivCount 4 m : ℝ) := by
                have hc := pow_le_pow_left₀ (norm_nonneg _) hbm 2
                have hd : (iterDivCount 2 m : ℝ) ^ 2 ≤ (iterDivCount 4 m : ℝ) := by
                  rw [sq]; exact_mod_cast iterDivCount_mul_iterDivCount_le 2 2 m
                linarith
              have hmpow : (m : ℝ) ^ (-2 * σ) ≤ (M : ℝ) ^ (-2 * σ) :=
                Real.rpow_le_rpow_of_nonpos hM_pos (by exact_mod_cast hm.1.le) (by linarith)
              calc ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
                  ≤ (iterDivCount 4 m : ℝ) * (M : ℝ) ^ (-2 * σ) := by gcongr
                _ = (M : ℝ) ^ (-2 * σ) * (iterDivCount 4 m : ℝ) := by ring
          _ ≤ ∑ m ∈ Finset.Icc 1 (2 * M), (M : ℝ) ^ (-2 * σ) * (iterDivCount 4 m : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun m hm ↦ by rw [Finset.mem_Ioc] at hm; rw [Finset.mem_Icc]; omega)
                (fun _ _ _ ↦ by positivity)
      have h2 := sum_iterDivCount_le 4 (by norm_num) (2 * M) (by omega)
      norm_num at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hMU : (M : ℝ) ≤ X * (Real.log T) ^ 2 + 1 :=
      (Nat.cast_le.mpr hM_le_U).trans (Nat.ceil_lt_add_one (by positivity)).le
    have hlog2M : (1 + Real.log (2 * (M : ℝ))) ^ 3 ≤ 8 * (Real.log T) ^ 3 :=
      log_two_mul_cube_le hT (by exact_mod_cast hM_ge1)
        (hMU.trans (by have := (carlson_scale_bounds hT hσ_lo hσ_hi).2.2.1; gcongr))
    have hTM_main : (T + (M : ℝ)) * ((M : ℝ) ^ (-2 * σ) * (2 * (M : ℝ))) ≤
        32 * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 2 :=
      carlson_type_I_dyadic_factor_le hT hσ_lo' hσ_hi'
        (hX₀_half.trans (Nat.cast_le.mpr hM_ge_X₀)) hMU
    have hLV_le : (L : ℝ) / V ^ 2 ≤ 432 * (Real.log T) ^ 3 := by
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (L : ℝ) / V ^ 2 = 16 * (L : ℝ) ^ 3 := by dsimp only [V]; field_simp [hL_ne]; ring
      rw [heq]
      calc 16 * (L : ℝ) ^ 3 ≤ 16 * (3 * Real.log T) ^ 3 := by gcongr
        _ = 432 * (Real.log T) ^ 3 := by ring
    calc (S₁.card : ℝ)
        ≤ (L : ℝ) * (S_sub.card : ℝ) := hk_max
      _ ≤ (L : ℝ) * ((4 * Real.exp 4) * (2 * Cmv * (T + (M : ℝ))) *
            ((∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)) / V ^ 2)) := by
          gcongr
      _ = ((L : ℝ) / V ^ 2) * (4 * Real.exp 4) * (2 * Cmv) *
            ((T + (M : ℝ)) * ∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)) := by ring
      _ ≤ (432 * (Real.log T) ^ 3) * (4 * Real.exp 4) * (2 * Cmv) *
            ((T + (M : ℝ)) * ((M : ℝ) ^ (-2 * σ) *
              ((2 * (M : ℝ)) * (1 + Real.log (2 * (M : ℝ))) ^ 3))) := by
          gcongr
      _ ≤ (432 * (Real.log T) ^ 3) * (4 * Real.exp 4) * (2 * Cmv) *
            (((T + (M : ℝ)) * ((M : ℝ) ^ (-2 * σ) * (2 * (M : ℝ)))) * (8 * (Real.log T) ^ 3)) := by
          have h1 : (T + (M : ℝ)) * ((M : ℝ) ^ (-2 * σ) *
                ((2 * (M : ℝ)) * (1 + Real.log (2 * (M : ℝ))) ^ 3)) =
              ((T + (M : ℝ)) * ((M : ℝ) ^ (-2 * σ) * (2 * (M : ℝ)))) *
                (1 + Real.log (2 * (M : ℝ))) ^ 3 := by ring
          rw [h1]; gcongr
      _ ≤ (432 * (Real.log T) ^ 3) * (4 * Real.exp 4) * (2 * Cmv) *
            ((32 * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 2) *
              (8 * (Real.log T) ^ 3)) := by gcongr
      _ ≤ (2048 * (4 * Real.exp 4) * (2 * Cmv) * 64) *
            T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 8 := by
          have hpos : 0 ≤ (4 * Real.exp 4) * (2 * Cmv) *
              T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 8 := by positivity
          have heq1 : (432 * (Real.log T) ^ 3) * (4 * Real.exp 4) * (2 * Cmv) *
                ((32 * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 2) *
                  (8 * (Real.log T) ^ 3)) =
              (432 * 256) * ((4 * Real.exp 4) * (2 * Cmv) *
                T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 8) := by ring
          have heq2 : (2048 * (4 * Real.exp 4) * (2 * Cmv) * 64) *
                T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 8 =
              (2048 * 64) * ((4 * Real.exp 4) * (2 * Cmv) *
                T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 8) := by ring
          rw [heq1, heq2]; exact mul_le_mul_of_nonneg_right (by norm_num) hpos
  · rw [Finset.not_nonempty_iff_eq_empty] at hne_empty
    rw [hne_empty, Finset.card_empty, Nat.cast_zero, mul_zero] at hk_max
    have : (S₁.card : ℝ) = 0 := le_antisymm hk_max (Nat.cast_nonneg _)
    rw [this]; positivity

/-! ### Section 3: Carlson–Ingham Zero-Density Theorem and Vertical Arithmetic Progressions -/

/-- **Carlson–Ingham Zero-Density Estimate**: there exist absolute constants `C > 0` and `B ≥ 0`
such that for every `T ≥ 3` and every `1/2 ≤ σ ≤ 1`,
`N(σ, T) ≤ C * T^((3 - 4*σ + 2*σ^2) / (2 - σ)) * (Real.log T)^B`. -/
theorem exists_carlson_zero_density :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 3 ≤ T → (1 / 2 : ℝ) ≤ σ → σ ≤ 1 →
      (zetaZeroCount σ T : ℝ) ≤
        C * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ B := by
  classical
  obtain ⟨C₀, hC₀, hzero⟩ := exists_zetaZeroCount_zero_le
  obtain ⟨Cb, hCb, hbound_b⟩ := exists_carlson_boundary_bound
  obtain ⟨Csep, hCsep, hsep_red⟩ := exists_separated_zero_reduction
  obtain ⟨T₀, C_II, hT₀, hC_II, hdet⟩ := exists_carlson_zero_detection
  have hT₀_pos : 0 < T₀ := (Real.exp_pos 200).trans_le hT₀
  obtain ⟨C_I, hC_I, htype1⟩ := exists_carlson_type_I_card_le
  obtain ⟨C_II_card, hC_II_card, htype2⟩ := exists_carlson_type_II_card_le C_II hC_II
  set C_tot : ℝ := C₀ * T₀ + Cb + 2 * C₀ + 2 * Csep * (C_I + C_II_card)
  have hC_pos : 0 < 2 * Csep * (C_I + C_II_card) := by positivity
  refine ⟨C_tot, 9, by positivity, by norm_num, fun T σ hT hlo hhi ↦ ?_⟩
  have hlogT_ge1 : (1 : ℝ) ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hTexp_ge1 : (1 : ℝ) ≤ T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) :=
    Real.one_le_rpow (by linarith) (carlsonExponent_bounds hlo hhi).1
  have hlog_mon : ∀ k : ℕ, k ≤ 9 → (Real.log T) ^ k ≤ (Real.log T) ^ (9 : ℝ) := fun k hk ↦ by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlogT_ge1 (by exact_mod_cast hk)
  -- Step 1: Small T < T₀ and boundary σ regimes
  by_cases hT_small : T < T₀
  · have hanti : (zetaZeroCount σ T : ℝ) ≤ (zetaZeroCount 0 T : ℝ) := by
      exact_mod_cast zetaZeroCount_anti_left (by linarith : (0 : ℝ) ≤ σ)
    have h1 := hanti.trans (hzero T (by linarith))
    have hlog1 : Real.log T ≤ (Real.log T) ^ (9 : ℝ) := by simpa using hlog_mon 1 (by norm_num)
    calc (zetaZeroCount σ T : ℝ) ≤ C₀ * T * Real.log T := h1
      _ ≤ C₀ * (T₀ * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ))) * (Real.log T) ^ (9 : ℝ) := by
          gcongr; nlinarith
      _ = (C₀ * T₀) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ (9 : ℝ) := by ring
      _ ≤ C_tot * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ (9 : ℝ) := by
          gcongr; dsimp only [C_tot]; linarith
  · push Not at hT_small
    have hT_exp : Real.exp 200 ≤ T := hT₀.trans hT_small
    by_cases hnear : σ ≤ 1 / 2 + 1 / Real.log T ∨ 1 - 10 / Real.log T ≤ σ
    · have h1 := hbound_b T hT σ hlo hhi hnear
      have hlog1 : Real.log T ≤ (Real.log T) ^ (9 : ℝ) := by simpa using hlog_mon 1 (by norm_num)
      calc (zetaZeroCount σ T : ℝ)
          ≤ Cb * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * Real.log T := h1
        _ ≤ Cb * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ (9 : ℝ) := by gcongr
        _ ≤ C_tot * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ (9 : ℝ) := by
            gcongr; dsimp only [C_tot]; linarith [mul_pos hC₀ hT₀_pos]
    · push Not at hnear
      -- Step 2: Interior σ regime — split into low-height and high-height zeros
      obtain ⟨hσ_lo, hσ_hi⟩ := hnear
      set Z : Finset ℂ := zetaZerosInBox σ T
      set Z_lo : Finset ℂ := Z.filter fun ρ ↦ |ρ.im| < (Real.log T) ^ 2
      set Z_hi : Finset ℂ := Z.filter fun ρ ↦ (Real.log T) ^ 2 ≤ |ρ.im|
      have hZ_split : (zetaZeroCount σ T : ℝ) =
          (∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ)) + ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ) := by
        have hnat := (Finset.sum_filter_add_sum_filter_not Z
          (fun ρ ↦ |ρ.im| < (Real.log T) ^ 2) zetaZeroOrder).symm
        have hnot_eq : Z.filter (fun ρ ↦ ¬ |ρ.im| < (Real.log T) ^ 2) = Z_hi := by
          ext ρ; simp [Z_hi, not_lt]
        rw [hnot_eq] at hnat
        have hcast : (zetaZeroCount σ T : ℝ) =
            ((∑ ρ ∈ Z_lo, zetaZeroOrder ρ + ∑ ρ ∈ Z_hi, zetaZeroOrder ρ : ℕ) : ℝ) := by
          rw [zetaZeroCount_eq_sum]; exact_mod_cast hnat
        push_cast at hcast; exact hcast
      have hlo_bd : ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤
          (2 * C₀) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ (9 : ℝ) := by
        set H : ℝ := (Real.log T) ^ 2
        have hH_ge2 : 2 ≤ H := by
          have h200 : (200 : ℝ) ≤ Real.log T := by
            have := Real.log_le_log (Real.exp_pos 200) hT_exp; rwa [Real.log_exp] at this
          dsimp only [H]; nlinarith
        have hsub_box : Z_lo ⊆ zetaZerosInBox 0 H := by
          intro ρ hρ; rw [Finset.mem_filter] at hρ
          obtain ⟨hζ, _, hre_hi, _⟩ := mem_zetaZerosInBox.mp hρ.1
          exact mem_zetaZerosInBox.mpr ⟨hζ, (by linarith : (0 : ℝ) ≤ ρ.re), hre_hi, hρ.2.le⟩
        have hsum_le : ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤ (zetaZeroCount 0 H : ℝ) := by
          rw [zetaZeroCount_eq_sum]; exact_mod_cast Finset.sum_le_sum_of_subset hsub_box
        have hlogH : Real.log H ≤ 2 * Real.log T := by
          dsimp only [H]; rw [Real.log_pow]; push_cast; gcongr
          exact Real.log_le_self (by positivity)
        have hlog3 : (Real.log T) ^ (3 : ℕ) ≤ (Real.log T) ^ (9 : ℝ) := hlog_mon 3 (by norm_num)
        calc ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤ (zetaZeroCount 0 H : ℝ) := hsum_le
          _ ≤ C₀ * H * Real.log H := hzero H hH_ge2
          _ ≤ C₀ * (Real.log T) ^ 2 * (2 * Real.log T) := by gcongr
          _ = (2 * C₀) * 1 * (Real.log T) ^ (3 : ℕ) := by ring
          _ ≤ (2 * C₀) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ (9 : ℝ) := by
              gcongr
      have hZhi_ok : ∀ ρ ∈ Z_hi, riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T := by
        intro ρ hρ; rw [Finset.mem_filter] at hρ
        obtain ⟨hζ, hre_lo, hre_hi, him⟩ := mem_zetaZerosInBox.mp hρ.1
        exact ⟨hζ, by linarith, hre_hi, him⟩
      obtain ⟨S₁, S₂, hS₁Z, hS₂Z, hsep₁, hsep₂, hred⟩ := hsep_red T Z_hi hT hZhi_ok
      let X : ℝ := T ^ ((1 - σ) / (2 - σ))
      let X₀ : ℕ := Nat.floor X
      let U : ℕ := Nat.ceil (X * (Real.log T) ^ 2)
      have hS_bound : ∀ S : Finset ℂ, S ⊆ Z_hi →
          (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
          (S.card : ℝ) ≤
            (C_I + C_II_card) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 8 := by
        intro S hSZ hsepS
        let P_I : ℂ → Prop := fun ρ ↦
          (1 / 4 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc X₀ U,
            (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / X) : ℂ)) * (n : ℂ) ^ (-ρ)‖
        let S_I := S.filter P_I
        let S_II := S.filter (fun ρ ↦ ¬ P_I ρ)
        have hboxS : ∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T := by
          intro ρ hρ
          have hmem_box := Finset.mem_of_mem_filter ρ (hSZ hρ)
          obtain ⟨_, hre_lo, hre_hi, him⟩ := mem_zetaZerosInBox.mp hmem_box
          exact ⟨hre_lo, hre_hi, him⟩
        have hSI_bd := htype1 T σ hT_exp hσ_lo hσ_hi S_I
          (fun ρ₁ h1 ρ₂ h2 hne ↦ hsepS ρ₁ (Finset.mem_of_mem_filter ρ₁ h1)
            ρ₂ (Finset.mem_of_mem_filter ρ₂ h2) hne)
          (fun ρ hρ ↦ hboxS ρ (Finset.mem_of_mem_filter ρ hρ))
          (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
        have hSII_bd := htype2 T σ hT_exp hσ_lo hσ_hi S_II
          (fun ρ₁ h1 ρ₂ h2 hne ↦ hsepS ρ₁ (Finset.mem_of_mem_filter ρ₁ h1)
            ρ₂ (Finset.mem_of_mem_filter ρ₂ h2) hne)
          (fun ρ hρ ↦ hboxS ρ (Finset.mem_of_mem_filter ρ hρ))
          (fun ρ hρ ↦ by
            have hmf := Finset.mem_filter.mp hρ
            have hmem := Finset.mem_filter.mp (hSZ hmf.1)
            obtain ⟨hζ, hre_lo, _, him⟩ := mem_zetaZerosInBox.mp hmem.1
            exact (hdet T σ hT_small hσ_lo hσ_hi ρ hζ hre_lo hmem.2 him).resolve_left hmf.2)
        have hlog68 : (Real.log T) ^ (6 : ℕ) ≤ (Real.log T) ^ (8 : ℕ) :=
          pow_le_pow_right₀ hlogT_ge1 (by norm_num)
        have hSII_bd8 : (S_II.card : ℝ) ≤
            C_II_card * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 8 :=
          hSII_bd.trans (by gcongr)
        have hcard_eq : (S.card : ℝ) = (S_I.card : ℝ) + (S_II.card : ℝ) := by
          exact_mod_cast (Finset.card_filter_add_card_filter_not P_I).symm
        calc (S.card : ℝ) = (S_I.card : ℝ) + (S_II.card : ℝ) := hcard_eq
          _ ≤ C_I * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 8 +
                C_II_card * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 8 :=
              add_le_add hSI_bd hSII_bd8
          _ = (C_I + C_II_card) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) *
                (Real.log T) ^ 8 := by ring
      have hlog9 : (Real.log T) ^ (9 : ℕ) ≤ (Real.log T) ^ (9 : ℝ) := hlog_mon 9 (by norm_num)
      have hhi_bd : ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ) ≤
          (2 * Csep * (C_I + C_II_card)) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) *
            (Real.log T) ^ (9 : ℝ) := by
        have h1 := hS_bound S₁ hS₁Z hsep₁
        have h2 := hS_bound S₂ hS₂Z hsep₂
        have hsumS : (S₁.card : ℝ) + (S₂.card : ℝ) ≤
            (2 * (C_I + C_II_card)) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) *
              (Real.log T) ^ 8 := by
          calc (S₁.card : ℝ) + (S₂.card : ℝ)
              ≤ (C_I + C_II_card) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 8 +
                  (C_I + C_II_card) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) *
                    (Real.log T) ^ 8 := add_le_add h1 h2
            _ = (2 * (C_I + C_II_card)) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) *
                  (Real.log T) ^ 8 := by ring
        calc ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ)
            ≤ Csep * Real.log T * ((S₁.card : ℝ) + (S₂.card : ℝ)) := hred
          _ ≤ Csep * Real.log T *
                ((2 * (C_I + C_II_card)) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) *
                  (Real.log T) ^ 8) := by gcongr
          _ = (2 * Csep * (C_I + C_II_card)) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) *
                (Real.log T) ^ (9 : ℕ) := by ring
          _ ≤ (2 * Csep * (C_I + C_II_card)) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) *
                (Real.log T) ^ (9 : ℝ) := by gcongr
      calc (zetaZeroCount σ T : ℝ)
          = (∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ)) + ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ) := hZ_split
        _ ≤ (2 * C₀) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ (9 : ℝ) +
              (2 * Csep * (C_I + C_II_card)) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) *
                (Real.log T) ^ (9 : ℝ) := add_le_add hlo_bd hhi_bd
        _ = (2 * C₀ + 2 * Csep * (C_I + C_II_card)) *
              T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ (9 : ℝ) := by ring
        _ ≤ C_tot * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ (9 : ℝ) := by
            gcongr; dsimp only [C_tot]; linarith [mul_pos hC₀ hT₀_pos]

/-- No infinite vertical arithmetic progression `{ρ - n * τ * I : n ∈ ℕ}` strictly to the right
of `Re s = 1/2` consists entirely of zeros of `riemannZeta`. -/
theorem not_forall_riemannZeta_sub_mul_I_eq_zero {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ ∀ n : ℕ, riemannZeta (ρ - (n : ℂ) * (τ : ℂ) * I) = 0 := by
  intro hall
  -- Step 1: Establish σ ∈ (1/2, 1) and choose sufficiently large height T = exp R
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h; push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h (by simpa using hall 0)
  set σ : ℝ := ρ.re
  set θ : ℝ := (3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)
  have hθ_eq : θ = 1 - (2 * σ - 1) * (1 - σ) / (2 - σ) := carlsonExponent_eq_one_sub (by linarith)
  have hδ_pos : 0 < 1 - θ := by
    rw [hθ_eq, sub_sub_cancel]; exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  set δ : ℝ := 1 - θ
  obtain ⟨C, B, hC, _, hdens⟩ := exists_carlson_zero_density
  set k : ℕ := Nat.ceil B
  have hτ_pos : 0 < |τ| := abs_pos.mpr hτ
  set R : ℝ :=
    max 200 (4 * |τ| * C * ((k + 1).factorial : ℝ) / δ ^ (k + 1) + 4 * |ρ.im| + 4)
  have hR_200 : 200 ≤ R := le_max_left _ _
  set T : ℝ := Real.exp R
  have hT_ge3 : (3 : ℝ) ≤ T := by
    have : Real.exp 200 ≤ T := Real.exp_le_exp.mpr hR_200
    linarith [Real.add_one_le_exp 200]
  have hT_geR : R ≤ T := by linarith [Real.add_one_le_exp R]
  have hR_big : 4 * |τ| * C * ((k + 1).factorial : ℝ) / δ ^ (k + 1) ≤ R := by
    have := le_max_right 200
      (4 * |τ| * C * ((k + 1).factorial : ℝ) / δ ^ (k + 1) + 4 * |ρ.im| + 4)
    linarith [abs_nonneg ρ.im]
  have hT_im : 2 * |ρ.im| ≤ T := by
    have := le_max_right 200
      (4 * |τ| * C * ((k + 1).factorial : ℝ) / δ ^ (k + 1) + 4 * |ρ.im| + 4)
    have hnonneg : 0 ≤ 4 * |τ| * C * ((k + 1).factorial : ℝ) / δ ^ (k + 1) := by positivity
    linarith
  -- Step 2: Lower bound N(σ, T) from the vertical arithmetic progression of zeros
  set N : ℕ := Nat.floor ((T - |ρ.im|) / |τ|)
  let z : ℕ → ℂ := fun n ↦ ρ - (n : ℂ) * (τ : ℂ) * I
  have hz_inj : Function.Injective z := by
    intro n₁ n₂ heq
    have him := congrArg Complex.im heq
    simp only [z, sub_im, mul_im, mul_re, natCast_re, ofReal_re, mul_zero, natCast_im, ofReal_im,
      I_re, I_im, mul_one, sub_zero, zero_add] at him
    exact Nat.cast_injective (mul_right_cancel₀ hτ (by linarith))
  have hz_mem : ∀ n ∈ Finset.range (N + 1), z n ∈ zetaZerosInBox σ T := by
    intro n hn
    rw [Finset.mem_range] at hn
    refine mem_zetaZerosInBox.mpr ⟨hall n, ?_, ?_, ?_⟩
    · simp [z, σ]
    · simp [z]; linarith
    · have him_eq : (z n).im = ρ.im - (n : ℝ) * τ := by simp [z, mul_im]
      have hn_le : (n : ℝ) ≤ (T - |ρ.im|) / |τ| :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hn)).trans
          (Nat.floor_le (div_nonneg (by linarith [abs_nonneg ρ.im]) hτ_pos.le))
      have hnτ : (n : ℝ) * |τ| ≤ T - |ρ.im| := (le_div_iff₀ hτ_pos).mp hn_le
      rw [him_eq]
      calc |ρ.im - (n : ℝ) * τ| ≤ |ρ.im| + |(n : ℝ) * τ| := abs_sub _ _
        _ = |ρ.im| + (n : ℝ) * |τ| := by rw [abs_mul, Nat.abs_cast]
        _ ≤ T := by linarith
  have hlow_count : (N + 1 : ℝ) ≤ (zetaZeroCount σ T : ℝ) := by
    have h1 : N + 1 ≤ ∑ n ∈ Finset.range (N + 1), zetaZeroOrder (z n) := by
      calc N + 1 = ∑ _n ∈ Finset.range (N + 1), 1 := by simp
        _ ≤ ∑ n ∈ Finset.range (N + 1), zetaZeroOrder (z n) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have hz1 : z n ≠ 1 := fun h ↦ by
              have hre := congrArg Complex.re h; simp [z] at hre; linarith
            exact zetaZeroOrder_pos_of_eq_zero (hall n) hz1
    have h2 : ∑ n ∈ Finset.range (N + 1), zetaZeroOrder (z n) ≤
        ∑ w ∈ zetaZerosInBox σ T, zetaZeroOrder w := by
      rw [← Finset.sum_image (fun _ _ _ _ h ↦ hz_inj h)]
      exact Finset.sum_le_sum_of_subset fun w hw ↦ by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw; exact hz_mem n hn
    rw [zetaZeroCount_eq_sum]; exact_mod_cast h1.trans h2
  have hlow_T : T / (2 * |τ|) ≤ (N + 1 : ℝ) := by
    have hfl : (T - |ρ.im|) / |τ| - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
    rw [div_le_iff₀ (by positivity)]
    rw [div_sub_one hτ_pos.ne', div_lt_iff₀ hτ_pos] at hfl
    nlinarith
  -- Step 3: Upper bound N(σ, T) from Carlson–Ingham density and derive contradiction
  have hhi_T : C * T ^ θ * (Real.log T) ^ B ≤ T / (4 * |τ|) := by
    have hlogT : Real.log T = R := Real.log_exp R
    have hRk : R ^ B ≤ R ^ k := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil B)
    have hsum_exp : (δ * R) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (δ * R) :=
      (Finset.single_le_sum (f := fun i : ℕ ↦ (δ * R) ^ i / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))).trans
        (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ δ * R) (k + 2))
    have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hR_exp : R ^ k * Real.exp (-δ * R) ≤ ((k + 1).factorial : ℝ) / (δ ^ (k + 1) * R) := by
      have h1 : (δ * R) ^ (k + 1) ≤ ((k + 1).factorial : ℝ) * Real.exp (δ * R) := by
        simpa [mul_comm] using (div_le_iff₀ hfac_pos).mp hsum_exp
      rw [mul_pow, pow_succ' R k] at h1
      rw [le_div_iff₀ (by positivity)]
      calc R ^ k * Real.exp (-δ * R) * (δ ^ (k + 1) * R)
          = (δ ^ (k + 1) * (R * R ^ k)) * Real.exp (-δ * R) := by ring
        _ ≤ (((k + 1).factorial : ℝ) * Real.exp (δ * R)) * Real.exp (-δ * R) := by gcongr
        _ = ((k + 1).factorial : ℝ) := by
            rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    have hT_split : T ^ θ = T * Real.exp (-δ * R) := by
      dsimp only [T]; rw [← Real.exp_mul, ← Real.exp_add]; congr 1; dsimp only [δ]; ring
    rw [hlogT, hT_split]
    have hC_R : C * (((k + 1).factorial : ℝ) / (δ ^ (k + 1) * R)) ≤ 1 / (4 * |τ|) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hR_big; nlinarith
    calc C * (T * Real.exp (-δ * R)) * R ^ B
        ≤ C * (T * Real.exp (-δ * R)) * R ^ k := by gcongr
      _ = T * (C * (R ^ k * Real.exp (-δ * R))) := by ring
      _ ≤ T * (C * (((k + 1).factorial : ℝ) / (δ ^ (k + 1) * R))) := by gcongr
      _ ≤ T * (1 / (4 * |τ|)) := by gcongr
      _ = T / (4 * |τ|) := by ring
  have hup := hdens T σ hT_ge3 (by linarith) (by linarith)
  have hcontr : T / (2 * |τ|) ≤ T / (4 * |τ|) := hlow_T.trans (hlow_count.trans (hup.trans hhi_T))
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcontr; nlinarith

end RiemannZeta
