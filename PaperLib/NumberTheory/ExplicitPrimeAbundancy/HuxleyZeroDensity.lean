module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletPower
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HuxleyLargeValues
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroDetection
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment

/-!
# Huxley's Zero-Density Theorem for the Riemann Zeta Function

This module proves Huxley's zero-density estimate `N(σ, T) ≪ T^((12/5)(1 - σ)) (log T)^B` for
`1/2 ≤ σ ≤ 1` and `T ≥ 3`, combining the Type I powered dyadic Dirichlet polynomial bounds
(`DirichletMeanValue`, `HuxleyLargeValues`, `DirichletPower`) with the Type II fourth-moment
bound and separated zero reduction (`ZetaZeroMoment`, `ZeroDetection`).
-/

open scoped Real
open Complex Filter MeasureTheory Set

namespace RiemannZeta

/-! ### Section 3: Type I Zero Count via Powered Dyadic Dirichlet Polynomials -/

/-- For `T ≥ exp 200`, `(Real.log T) ^ 2 ≤ T ^ (1 / 5) / 2`. -/
private lemma two_mul_log_sq_le_rpow_fifth {T : ℝ} (hT : Real.exp 200 ≤ T) :
    2 * (Real.log T) ^ 2 ≤ T ^ (1 / 5 : ℝ) := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT
  have hL : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  have hstep : Real.log T / 30 ≤ Real.exp (Real.log T / 30) := by
    linarith [Real.add_one_le_exp (Real.log T / 30)]
  have hpow6 : (Real.log T / 30) ^ 6 ≤ T ^ (1 / 5 : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hstep 6
    have h2 : (Real.exp (Real.log T / 30)) ^ 6 = T ^ (1 / 5 : ℝ) := by
      rw [← Real.exp_natCast_mul, Real.rpow_def_of_pos hT_pos]
      congr 1; push_cast; ring
    linarith
  have h6 : 2 * (Real.log T) ^ 2 ≤ (Real.log T / 30) ^ 6 := by
    have hL4 : 2 * (30 : ℝ) ^ 6 ≤ (Real.log T) ^ 4 := by
      have h1 : (200 : ℝ) ^ 4 ≤ (Real.log T) ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
      norm_num at h1 ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_right hL4 (sq_nonneg (Real.log T))
    have hdiv : (Real.log T / 30) ^ 6 = (Real.log T) ^ 4 * (Real.log T) ^ 2 / (30 : ℝ) ^ 6 := by
      ring
    rw [hdiv, le_div_iff₀ (by norm_num : (0 : ℝ) < (30 : ℝ) ^ 6)]
    linarith
  linarith

/-- Single powered dyadic block `(M, 2M]` large-values bound for `1`-separated zeros in `[σ, 1]`
when `T^(4/5) ≤ M ≤ 2^22 * T^(6/5) * (log T)^4`. Combines `DirichletMeanValue` (`σ ≤ 3/4`)
and `HuxleyLargeValues` (`3/4 < σ ≤ 1`) via `DirichletPower.card_large_values_shift_le`. -/
private lemma exists_type_I_dyadic_pow_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T σ : ℝ) (k M : ℕ) (f : ℕ → ℂ) (S : Finset ℂ),
      Real.exp 200 ≤ T → (7 / 12 : ℝ) < σ → σ ≤ 1 →
      1 ≤ k → k ≤ 20 → 1 ≤ M →
      T ^ (4 / 5 : ℝ) ≤ (M : ℝ) →
      (M : ℝ) ≤ (2 : ℝ) ^ 22 * T ^ (6 / 5 : ℝ) * (Real.log T) ^ 4 →
      (∀ n, ‖f n‖ ≤ (iterDivCount 2 n : ℝ)) →
      (∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ ρ ∈ S, (20 * (12 * Real.log T) ^ 20)⁻¹ ≤
        ‖∑ m ∈ Finset.Ioc M (2 * M), dirichletPow f k m * (m : ℂ) ^ (-ρ)‖) →
      (S.card : ℝ) ≤ C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4930 : ℕ) := by
  obtain ⟨Cmv, hCmv, hmv⟩ := exists_sum_norm_dyadic_dirichletSum_sq_le
  obtain ⟨Chux, hChux, hhux⟩ := exists_huxley_large_values_le
  set K_V : ℝ := 20 * (12 : ℝ) ^ 20
  obtain ⟨K_G, hK_G_eq⟩ : ∃ K_G : ℝ, K_G = 2 * (4 : ℝ) ^ 1600 := ⟨_, rfl⟩
  have hK_G_pos : 0 < K_G := by rw [hK_G_eq]; positivity
  set C_A : ℝ := (4 * Real.exp 4) * Cmv * K_G * K_V ^ 2 * ((2 : ℝ) ^ 22 + 1)
  set C_B1 : ℝ := (4 * Real.exp 4) * Chux * K_G * K_V ^ 2 * (2 : ℝ) ^ 22
  set C_B2 : ℝ := (64 * Real.exp 64) * Chux * K_G ^ 3 * K_V ^ 6
  refine ⟨max C_A (C_B1 + C_B2), by positivity,
    fun T σ k M f S hT hσ_lo hσ_hi hk1 hk20 hM1 hM_lo hM_hi hf hS hsep hlarge ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT
  have hT_ge2 : 2 ≤ T := by linarith [Real.add_one_le_exp 200]
  have hlogT_ge : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  have hlogT_ge1 : 1 ≤ Real.log T := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  set V : ℝ := (20 * (12 * Real.log T) ^ 20)⁻¹
  have hV_pos : 0 < V := by positivity
  have hV_inv : V⁻¹ = K_V * (Real.log T) ^ 20 := by
    dsimp only [V, K_V]; rw [inv_inv, mul_pow]; ring
  -- Bound `2 * M ≤ T^3` so `1 + log (2 * M) ≤ 4 * log T`.
  have h2M_le_T3 : (2 * M : ℝ) ≤ T ^ (3 : ℕ) := by
    have hlog4 : (Real.log T) ^ 4 ≤ T ^ (2 / 5 : ℝ) := by
      have h1 := two_mul_log_sq_le_rpow_fifth hT
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (T ^ (1 / 5 : ℝ)) ^ 2 = T ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num
      nlinarith
    have h223 : (2 : ℝ) ^ 23 ≤ T ^ (7 / 5 : ℝ) := by
      have h1 : (2 : ℝ) ^ 23 ≤ Real.exp 280 := by
        have hstep : (70 : ℝ) ≤ Real.exp 70 := by linarith [Real.add_one_le_exp (70 : ℝ)]
        have he : (70 : ℝ) ^ 4 ≤ Real.exp 280 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 70) hstep 4
          have hex : (Real.exp 70) ^ 4 = Real.exp 280 := by
            rw [← Real.exp_natCast_mul]; congr 1; norm_num
          linarith
        have hnum : (2 : ℝ) ^ 23 ≤ (70 : ℝ) ^ 4 := by norm_num
        linarith
      have h2 : Real.exp 280 ≤ T ^ (7 / 5 : ℝ) := by
        rw [Real.rpow_def_of_pos hT_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    calc (2 * M : ℝ) ≤ 2 * ((2 : ℝ) ^ 22 * T ^ (6 / 5 : ℝ) * (Real.log T) ^ 4) := by linarith
      _ = (2 : ℝ) ^ 23 * T ^ (6 / 5 : ℝ) * (Real.log T) ^ 4 := by ring
      _ ≤ T ^ (7 / 5 : ℝ) * T ^ (6 / 5 : ℝ) * T ^ (2 / 5 : ℝ) := by gcongr
      _ = T ^ (3 : ℕ) := by
          rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_natCast]
          congr 1; norm_num
  have hlog2M : 1 + Real.log (2 * M : ℝ) ≤ 4 * Real.log T := by
    have h1 : Real.log (2 * M : ℝ) ≤ 3 * Real.log T := by
      calc Real.log (2 * M : ℝ) ≤ Real.log (T ^ (3 : ℕ)) :=
            Real.log_le_log (by positivity) h2M_le_T3
        _ = 3 * Real.log T := by rw [Real.log_pow]; push_cast; rfl
    linarith
  -- Bound `G₀ = ∑ m ∈ Ioc M (2*M), ‖dirichletPow f k m‖^2 * m^(-2σ)`.
  set b : ℕ → ℂ := dirichletPow f k
  set G₀ : ℝ := ∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
  have hG₀_le : G₀ ≤ K_G * (Real.log T) ^ 1600 * (M : ℝ) ^ (1 - 2 * σ) := by
    have hpow_le : (1 + Real.log (2 * M : ℝ)) ^ (4 * k ^ 2 - 1) ≤ (4 * Real.log T) ^ 1600 := by
      have hk2 : k ^ 2 ≤ 400 := by nlinarith
      have hexp_le : 4 * k ^ 2 - 1 ≤ 1600 := by omega
      have h1 : 1 ≤ 1 + Real.log (2 * M : ℝ) := by
        have : (1 : ℝ) ≤ (2 * M : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
        linarith [Real.log_nonneg this]
      calc (1 + Real.log (2 * M : ℝ)) ^ (4 * k ^ 2 - 1)
          ≤ (1 + Real.log (2 * M : ℝ)) ^ 1600 := pow_le_pow_right₀ h1 hexp_le
        _ ≤ (4 * Real.log T) ^ 1600 := pow_le_pow_left₀ (by linarith) hlog2M 1600
    have hsum_b := sum_norm_sq_dirichletPow_le hf hk1 hM1
    calc G₀ ≤ ∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2 * (M : ℝ) ^ (-2 * σ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Ioc] at hm
          have hle : (m : ℝ) ^ (-2 * σ) ≤ (M : ℝ) ^ (-2 * σ) :=
            Real.rpow_le_rpow_of_nonpos hM_pos (by exact_mod_cast hm.1.le) (by linarith)
          exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = (∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2) * (M : ℝ) ^ (-2 * σ) :=
          (Finset.sum_mul ..).symm
      _ ≤ ((2 * M : ℝ) * (1 + Real.log (2 * M : ℝ)) ^ (4 * k ^ 2 - 1)) * (M : ℝ) ^ (-2 * σ) :=
          mul_le_mul_of_nonneg_right hsum_b (by positivity)
      _ ≤ ((2 * M : ℝ) * (4 * Real.log T) ^ 1600) * (M : ℝ) ^ (-2 * σ) := by gcongr
      _ = (2 * (4 : ℝ) ^ 1600) * (Real.log T) ^ 1600 * ((M : ℝ) * (M : ℝ) ^ (-2 * σ)) := by
          rw [mul_pow]; ac_rfl
      _ = K_G * (Real.log T) ^ 1600 * (M : ℝ) ^ (1 - 2 * σ) := by
          rw [hK_G_eq]
          rw [show (M : ℝ) * (M : ℝ) ^ (-2 * σ) = (M : ℝ) ^ (1 - 2 * σ) by
            rw [show (1 - 2 * σ : ℝ) = -2 * σ + 1 by ring, Real.rpow_add_one hM_pos.ne', mul_comm]]
  -- Common bound on `M^(2 - 2σ)` for all `σ ∈ (7/12, 1]`.
  have hM_2m2s : (M : ℝ) ^ (2 - 2 * σ) ≤
      (2 : ℝ) ^ 22 * (Real.log T) ^ 4 * T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
    have he_nn : 0 ≤ 2 - 2 * σ := by linarith
    have he_le1 : 2 - 2 * σ ≤ 1 := by linarith
    have hfac_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 22 * (Real.log T) ^ 4 := by
      have h1 : 1 ≤ (Real.log T) ^ 4 := one_le_pow₀ hlogT_ge1
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 22 := by norm_num
      nlinarith
    calc (M : ℝ) ^ (2 - 2 * σ)
        ≤ ((2 : ℝ) ^ 22 * (Real.log T) ^ 4 * T ^ (6 / 5 : ℝ)) ^ (2 - 2 * σ) :=
          Real.rpow_le_rpow hM_pos.le (by linarith) he_nn
      _ = ((2 : ℝ) ^ 22 * (Real.log T) ^ 4) ^ (2 - 2 * σ) *
            (T ^ (6 / 5 : ℝ)) ^ (2 - 2 * σ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ ((2 : ℝ) ^ 22 * (Real.log T) ^ 4) ^ (1 : ℝ) *
            T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
          rw [← Real.rpow_mul hT_pos.le,
            show (6 / 5 : ℝ) * (2 - 2 * σ) = (12 / 5 : ℝ) * (1 - σ) by ring]
          gcongr
      _ = (2 : ℝ) ^ 22 * (Real.log T) ^ 4 * T ^ ((12 / 5 : ℝ) * (1 - σ)) := by rw [Real.rpow_one]
  -- Helper: injectivity of `Complex.im` on any subset `S' ⊆ S` and `1`-separation of `S'.image im`.
  have him_inj : ∀ S' : Finset ℂ, S' ⊆ S →
      (S'.image Complex.im).card = S'.card ∧
      (∀ t ∈ S'.image Complex.im, |t| ≤ T) ∧
      (∀ t₁ ∈ S'.image Complex.im, ∀ t₂ ∈ S'.image Complex.im, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) := by
    intro S' hS'
    refine ⟨Finset.card_image_of_injOn fun ρ₁ h₁ ρ₂ h₂ heq ↦ ?_, fun t ht ↦ ?_,
      fun t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
    · by_contra hne
      have := hsep ρ₁ (hS' h₁) ρ₂ (hS' h₂) hne
      rw [heq, sub_self, abs_zero] at this; linarith
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ht
      exact (hS ρ (hS' hρ)).2.2
    · obtain ⟨ρ₁, hρ₁, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨ρ₂, hρ₂, rfl⟩ := Finset.mem_image.mp ht₂
      exact hsep ρ₁ (hS' hρ₁) ρ₂ (hS' hρ₂) fun h ↦ hne (congrArg Complex.im h)
  -- Case split on `σ ≤ 3/4` (Ingham via `DirichletMeanValue`) vs `3/4 < σ` (Huxley).
  rcases le_or_gt σ (3 / 4 : ℝ) with hσ_mid | hσ_mid
  · -- Case A: `7/12 < σ ≤ 3/4`.
    have hshift := card_large_values_shift_le (M := M) hM1 (σ := σ) (V := V)
      (A := Cmv * (T + (M : ℝ))) (B := 0) hV_pos (by positivity) le_rfl (b := b) (S := S)
      (fun ρ hρ ↦ ⟨(hS ρ hρ).1, by linarith [(hS ρ hρ).2.1]⟩) hlarge (fun j ↦ ?_)
    · simp only [mul_zero, zero_mul, add_zero] at hshift
      have hT_M : T * (M : ℝ) ^ (1 - 2 * σ) ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
        have h1 : (M : ℝ) ^ (1 - 2 * σ) ≤ (T ^ (4 / 5 : ℝ)) ^ (1 - 2 * σ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hM_lo (by linarith)
        rw [← Real.rpow_mul hT_pos.le] at h1
        calc T * (M : ℝ) ^ (1 - 2 * σ)
            ≤ T * T ^ ((4 / 5 : ℝ) * (1 - 2 * σ)) := mul_le_mul_of_nonneg_left h1 hT_pos.le
          _ = T ^ ((4 / 5 : ℝ) * (1 - 2 * σ) + 1) := by
              rw [Real.rpow_add_one hT_pos.ne', mul_comm]
          _ ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hM_mul : (M : ℝ) * (M : ℝ) ^ (1 - 2 * σ) = (M : ℝ) ^ (2 - 2 * σ) := by
        rw [show (2 - 2 * σ : ℝ) = (1 - 2 * σ) + 1 by ring, Real.rpow_add_one hM_pos.ne', mul_comm]
      have hTM_sum : (T + (M : ℝ)) * (M : ℝ) ^ (1 - 2 * σ) ≤
          ((2 : ℝ) ^ 22 + 1) * (Real.log T) ^ 4 * T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
        rw [add_mul, hM_mul]
        have hlog4 : 1 ≤ (Real.log T) ^ 4 := one_le_pow₀ hlogT_ge1
        have hT12_nn : 0 ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) := by positivity
        nlinarith
      have hlog_mono : (Real.log T) ^ 1644 ≤ (Real.log T) ^ 4930 :=
        pow_le_pow_right₀ hlogT_ge1 (by norm_num)
      calc (S.card : ℝ)
          ≤ (4 * Real.exp 4) * (Cmv * (T + (M : ℝ))) * (G₀ / V ^ 2) := hshift
        _ = (4 * Real.exp 4) * Cmv * (T + (M : ℝ)) * G₀ * (V⁻¹) ^ 2 := by
            rw [div_eq_mul_inv, inv_pow]; ring
        _ ≤ (4 * Real.exp 4) * Cmv * (T + (M : ℝ)) *
              (K_G * (Real.log T) ^ 1600 * (M : ℝ) ^ (1 - 2 * σ)) *
              (K_V * (Real.log T) ^ 20) ^ 2 := by
            rw [hV_inv]; gcongr
        _ = (4 * Real.exp 4) * Cmv * K_G * K_V ^ 2 *
              ((T + (M : ℝ)) * (M : ℝ) ^ (1 - 2 * σ)) * (Real.log T) ^ 1640 := by ring
        _ ≤ (4 * Real.exp 4) * Cmv * K_G * K_V ^ 2 *
              (((2 : ℝ) ^ 22 + 1) * (Real.log T) ^ 4 * T ^ ((12 / 5 : ℝ) * (1 - σ))) *
              (Real.log T) ^ 1640 := by gcongr
        _ = C_A * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 1644 := by dsimp only [C_A]; ring
        _ ≤ C_A * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4930 := by gcongr
        _ ≤ max C_A (C_B1 + C_B2) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4930 := by
            gcongr; exact le_max_left _ _
    · -- Slice `j` via `DirichletMeanValue`.
      dsimp only
      set a_j : ℕ → ℂ := fun m ↦
        b m * (m : ℂ) ^ (-(σ : ℂ)) * ((Real.log ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) ^ j
      set V_j : ℝ := (j.factorial : ℝ) / (2 : ℝ) ^ (j + 1) * V
      set S_j : Finset ℂ := S.filter fun ρ ↦
        V_j ≤ ‖∑ m ∈ Finset.Ioc M (2 * M), a_j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖
      have hV_j_pos : 0 < V_j := by
        dsimp only [V_j]; exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
          (by positivity)) hV_pos
      obtain ⟨hcard_j, hT_j, hsep_j⟩ := him_inj S_j (Finset.filter_subset _ S)
      have hmv_j := hmv M a_j T (S_j.image Complex.im) hM1 hT_ge2 hT_j
        (fun t₁ ht₁ t₂ ht₂ hne ↦ hsep_j t₁ ht₁ t₂ ht₂ hne)
      have hlb : (S_j.card : ℝ) * V_j ^ 2 ≤
          ∑ t ∈ S_j.image Complex.im,
            ‖∑ m ∈ Finset.Ioc M (2 * M), a_j m * (m : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
        have hcard_eq_lhs : (S_j.card : ℝ) * V_j ^ 2 = ∑ _t ∈ S_j.image Complex.im, V_j ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_j]
        rw [hcard_eq_lhs]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ht
        exact pow_le_pow_left₀ hV_j_pos.le (Finset.mem_filter.mp hρ).2 2
      have hdiv : (S_j.card : ℝ) ≤
          Cmv * (T + (M : ℝ)) * ((∑ m ∈ Finset.Ioc M (2 * M), ‖a_j m‖ ^ 2) / V_j ^ 2) := by
        rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hV_j_pos)]
        exact hlb.trans hmv_j
      simpa only [zero_mul, add_zero] using hdiv
  · -- Case B: `3/4 < σ ≤ 1`.
    have hshift := card_large_values_shift_le (M := M) hM1 (σ := σ) (V := V)
      (A := Chux * (Real.log T) ^ 2 * (M : ℝ))
      (B := Chux * (Real.log T) ^ 2 * (M : ℝ) * T)
      hV_pos (by positivity) (by positivity) (b := b) (S := S)
      (fun ρ hρ ↦ ⟨(hS ρ hρ).1, by linarith [(hS ρ hρ).2.1]⟩) hlarge (fun j ↦ ?_)
    · have hM_mul : (M : ℝ) * (M : ℝ) ^ (1 - 2 * σ) = (M : ℝ) ^ (2 - 2 * σ) := by
        rw [show (2 - 2 * σ : ℝ) = (1 - 2 * σ) + 1 by ring, Real.rpow_add_one hM_pos.ne', mul_comm]
      have hterm1 : (4 * Real.exp 4) * (Chux * (Real.log T) ^ 2 * (M : ℝ)) * (G₀ / V ^ 2) ≤
          C_B1 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4930 := by
        have hlog_mono : (Real.log T) ^ 1646 ≤ (Real.log T) ^ 4930 :=
          pow_le_pow_right₀ hlogT_ge1 (by norm_num)
        calc (4 * Real.exp 4) * (Chux * (Real.log T) ^ 2 * (M : ℝ)) * (G₀ / V ^ 2)
            = (4 * Real.exp 4) * Chux * (Real.log T) ^ 2 * (M : ℝ) * G₀ * (V⁻¹) ^ 2 := by
              rw [div_eq_mul_inv, inv_pow]; ring
          _ ≤ (4 * Real.exp 4) * Chux * (Real.log T) ^ 2 * (M : ℝ) *
                (K_G * (Real.log T) ^ 1600 * (M : ℝ) ^ (1 - 2 * σ)) *
                (K_V * (Real.log T) ^ 20) ^ 2 := by
              rw [hV_inv]; gcongr
          _ = (4 * Real.exp 4) * Chux * K_G * K_V ^ 2 *
                ((M : ℝ) * (M : ℝ) ^ (1 - 2 * σ)) * (Real.log T) ^ 1642 := by ring
          _ ≤ (4 * Real.exp 4) * Chux * K_G * K_V ^ 2 *
                ((2 : ℝ) ^ 22 * (Real.log T) ^ 4 * T ^ ((12 / 5 : ℝ) * (1 - σ))) *
                (Real.log T) ^ 1642 := by rw [hM_mul]; gcongr
          _ = C_B1 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 1646 := by
              dsimp only [C_B1]; ring
          _ ≤ C_B1 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4930 := by gcongr
      have hterm2 : (64 * Real.exp 64) * (Chux * (Real.log T) ^ 2 * (M : ℝ) * T) *
          (G₀ ^ 3 / V ^ 6) ≤ C_B2 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4930 := by
        have hM_4m6s : T * ((M : ℝ) * ((M : ℝ) ^ (1 - 2 * σ)) ^ 3) ≤
            T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
          have hpow : (M : ℝ) * ((M : ℝ) ^ (1 - 2 * σ)) ^ 3 = (M : ℝ) ^ (4 - 6 * σ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le,
              show (4 - 6 * σ : ℝ) = (1 - 2 * σ) * (3 : ℕ) + 1 by push_cast; ring,
              Real.rpow_add_one hM_pos.ne', mul_comm]
          rw [hpow]
          have h1 : (M : ℝ) ^ (4 - 6 * σ) ≤ (T ^ (4 / 5 : ℝ)) ^ (4 - 6 * σ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hM_lo (by linarith)
          rw [← Real.rpow_mul hT_pos.le] at h1
          calc T * (M : ℝ) ^ (4 - 6 * σ)
              ≤ T * T ^ ((4 / 5 : ℝ) * (4 - 6 * σ)) := mul_le_mul_of_nonneg_left h1 hT_pos.le
            _ = T ^ ((4 / 5 : ℝ) * (4 - 6 * σ) + 1) := by
                rw [Real.rpow_add_one hT_pos.ne', mul_comm]
            _ ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hlog_mono : (Real.log T) ^ 4922 ≤ (Real.log T) ^ 4930 :=
          pow_le_pow_right₀ hlogT_ge1 (by norm_num)
        have hG₀_nn : 0 ≤ G₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
        calc (64 * Real.exp 64) * (Chux * (Real.log T) ^ 2 * (M : ℝ) * T) * (G₀ ^ 3 / V ^ 6)
            = (64 * Real.exp 64) * Chux * (Real.log T) ^ 2 * (M : ℝ) * T * G₀ ^ 3 * (V⁻¹) ^ 6 := by
              rw [div_eq_mul_inv, inv_pow]; ring
          _ ≤ (64 * Real.exp 64) * Chux * (Real.log T) ^ 2 * (M : ℝ) * T *
                (K_G * (Real.log T) ^ 1600 * (M : ℝ) ^ (1 - 2 * σ)) ^ 3 *
                (K_V * (Real.log T) ^ 20) ^ 6 := by
              rw [hV_inv]
              have hG3 := pow_le_pow_left₀ hG₀_nn hG₀_le 3
              gcongr
          _ = C_B2 * (T * ((M : ℝ) * ((M : ℝ) ^ (1 - 2 * σ)) ^ 3)) * (Real.log T) ^ 4922 := by
              dsimp only [C_B2]; ring
          _ ≤ C_B2 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4922 := by gcongr
          _ ≤ C_B2 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4930 := by gcongr
      have hS_le : (S.card : ℝ) ≤
          (4 * Real.exp 4) * (Chux * (Real.log T) ^ 2 * (M : ℝ)) * (G₀ / V ^ 2) +
          (64 * Real.exp 64) * (Chux * (Real.log T) ^ 2 * (M : ℝ) * T) * (G₀ ^ 3 / V ^ 6) :=
        hshift
      calc (S.card : ℝ)
          ≤ (C_B1 + C_B2) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4930 := by linarith
        _ ≤ max C_A (C_B1 + C_B2) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4930 := by
            gcongr; exact le_max_right _ _
    · -- Slice `j` via `HuxleyLargeValues`.
      dsimp only
      set a_j : ℕ → ℂ := fun m ↦
        b m * (m : ℂ) ^ (-(σ : ℂ)) * ((Real.log ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) ^ j
      set V_j : ℝ := (j.factorial : ℝ) / (2 : ℝ) ^ (j + 1) * V
      set S_j : Finset ℂ := S.filter fun ρ ↦
        V_j ≤ ‖∑ m ∈ Finset.Ioc M (2 * M), a_j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖
      have hV_j_pos : 0 < V_j := by
        dsimp only [V_j]; exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
          (by positivity)) hV_pos
      obtain ⟨hcard_j, hT_j, hsep_j⟩ := him_inj S_j (Finset.filter_subset _ S)
      have hhux_j := hhux T M a_j (S_j.image Complex.im) V_j hT_ge2 hM1 hV_j_pos hT_j hsep_j
        (fun t ht ↦ by
          obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ht
          exact (Finset.mem_filter.mp hρ).2)
      rw [hcard_j] at hhux_j
      calc (S_j.card : ℝ)
          ≤ Chux * (Real.log T) ^ 2 *
              ((∑ m ∈ Finset.Ioc M (2 * M), ‖a_j m‖ ^ 2) * (M : ℝ) / V_j ^ 2 +
               (∑ m ∈ Finset.Ioc M (2 * M), ‖a_j m‖ ^ 2) ^ 3 * (M : ℝ) * T / V_j ^ 6) := hhux_j
        _ = Chux * (Real.log T) ^ 2 * (M : ℝ) *
              ((∑ m ∈ Finset.Ioc M (2 * M), ‖a_j m‖ ^ 2) / V_j ^ 2) +
            Chux * (Real.log T) ^ 2 * (M : ℝ) * T *
              ((∑ m ∈ Finset.Ioc M (2 * M), ‖a_j m‖ ^ 2) ^ 3 / V_j ^ 6) := by ring

/-- Partition of `Finset.Ioc A (A * 2^L)` into `L` disjoint dyadic intervals
`Finset.Ioc (A * 2^j) (2 * (A * 2^j))`. -/
private lemma sum_Ioc_dyadic_split {β : Type*} [AddCommMonoid β] (f : ℕ → β) (A L : ℕ) :
    ∑ n ∈ Finset.Ioc A (A * 2 ^ L), f n =
      ∑ j ∈ Finset.range L, ∑ n ∈ Finset.Ioc (A * 2 ^ j) (2 * (A * 2 ^ j)), f n := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hle1 : A ≤ A * 2 ^ L := Nat.le_mul_of_pos_right A (by positivity)
    have hle2 : A * 2 ^ L ≤ A * 2 ^ (L + 1) :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L))
    have heq : 2 * (A * 2 ^ L) = A * 2 ^ (L + 1) := by ring
    rw [heq, Finset.sum_Ioc_consecutive f hle1 hle2]

/-- Type I cardinality bound on `(X₀, U]`: any `1`-separated set of Type I zeros in `[σ, 1]`
with `|ρ.im| ≤ T` has cardinality `≤ C * T^((12/5)(1 - σ)) * (Real.log T)^4931`. -/
private lemma exists_type_I_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T σ : ℝ) (S : Finset ℂ),
      Real.exp 200 ≤ T → (7 / 12 : ℝ) < σ → σ ≤ 1 →
      let X : ℝ := T ^ (1 / 20 : ℝ)
      let Y : ℝ := T ^ (3 / 5 : ℝ)
      let X₀ : ℕ := Nat.floor X
      let U : ℕ := Nat.ceil (Y * (Real.log T) ^ 2)
      (∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ ρ ∈ S, (1 / 4 : ℝ) ≤
        ‖∑ n ∈ Finset.Ioc X₀ U,
          (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ)‖) →
      (S.card : ℝ) ≤ C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4931 : ℕ) := by
  classical
  obtain ⟨Cpow, hCpow, hpow_bd⟩ := exists_type_I_dyadic_pow_card_le
  refine ⟨60 * Cpow, by positivity, ?_⟩
  intro T σ S hT hσ_lo hσ_hi X Y X₀ U hS hsep hI
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT
  have hT_ge2 : 2 ≤ T := by linarith [Real.add_one_le_exp 200]
  have hlogT_ge : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  have hlogT_pos : 0 < Real.log T := by linarith
  have hY_pos : 0 < Y := by positivity
  -- Lower bound `T^(1/25) ≤ X₀` and upper bound `U ≤ T` and `U ≤ 2 * Y * (log T)^2`.
  have hX_ge : Real.exp 10 ≤ X := by
    dsimp only [X]; rw [Real.rpow_def_of_pos hT_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have hX_ge4 : 4 ≤ X := by linarith [Real.add_one_le_exp 10]
  have hX₀_ge1 : 1 ≤ X₀ := Nat.le_floor (by norm_num; linarith)
  have hX₀_rpow : T ^ (1 / 25 : ℝ) ≤ (X₀ : ℝ) := by
    have hT100 : 2 ≤ T ^ (1 / 100 : ℝ) := by
      have h1 : Real.exp 2 ≤ T ^ (1 / 100 : ℝ) := by
        rw [Real.rpow_def_of_pos hT_pos]; exact Real.exp_le_exp.mpr (by linarith)
      linarith [Real.add_one_le_exp 2]
    have hX_half : X / 2 ≤ (X₀ : ℝ) := by
      have h1 : X - 1 < (X₀ : ℝ) := Nat.sub_one_lt_floor X
      linarith
    have hmul : T ^ (1 / 25 : ℝ) * 2 ≤ X := by
      calc T ^ (1 / 25 : ℝ) * 2 ≤ T ^ (1 / 25 : ℝ) * T ^ (1 / 100 : ℝ) := by gcongr
        _ = T ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    linarith
  have hYlog_ge1 : 1 ≤ Y * (Real.log T) ^ 2 := by
    have h1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : 1 ≤ (Real.log T) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hU_le_2Y : (U : ℝ) ≤ 2 * Y * (Real.log T) ^ 2 := by
    have h1 : (U : ℝ) < Y * (Real.log T) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hU_le_T : (U : ℝ) ≤ T := by
    have h1 := two_mul_log_sq_le_rpow_fifth hT
    calc (U : ℝ) ≤ Y * (2 * (Real.log T) ^ 2) := by linarith
      _ ≤ Y * T ^ (1 / 5 : ℝ) := by gcongr
      _ = T ^ (4 / 5 : ℝ) := by dsimp only [Y]; rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = T := Real.rpow_one T
  -- Dyadic partition of `(X₀, U]` into `J` active blocks `Ioc (X₀ * 2^j) (2 * (X₀ * 2^j))`.
  set L : ℕ := Nat.log 2 U + 1
  have hL_le : (L : ℝ) ≤ 3 * Real.log T := by
    have hU_pos : 1 ≤ U := Nat.le_ceil _ |> fun h ↦ by
      have : (1 : ℝ) ≤ (U : ℝ) := hYlog_ge1.trans h; exact_mod_cast this
    have h2pow : (2 : ℝ) ^ (Nat.log 2 U) ≤ (U : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_nat : (Nat.log 2 U : ℝ) * Real.log 2 ≤ Real.log T := by
      have h1 : Real.log ((2 : ℝ) ^ (Nat.log 2 U)) ≤ Real.log T :=
        Real.log_le_log (by positivity) (h2pow.trans hU_le_T)
      rwa [Real.log_pow] at h1
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnat_le : (Nat.log 2 U : ℝ) ≤ 2 * Real.log T := by nlinarith
    dsimp only [L]; push_cast; linarith
  have hU_lt_X₀L : U ≤ X₀ * 2 ^ L := by
    have h1 : U < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two U
    have h2 : 2 ^ L ≤ X₀ * 2 ^ L := Nat.le_mul_of_pos_left _ hX₀_ge1
    omega
  set g : ℕ → ℂ := fun n ↦ if n ∈ Finset.Ioc X₀ U then
    mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ) else 0
  have hg_bd : ∀ n, ‖g n‖ ≤ (iterDivCount 2 n : ℝ) := fun n ↦ by
    dsimp only [g]
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp1 : Real.exp (-(n : ℝ) / Y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) hY_pos.le)
      calc ‖mollifierConv X₀ n‖ * Real.exp (-(n : ℝ) / Y)
          ≤ ‖mollifierConv X₀ n‖ * 1 := mul_le_mul_of_nonneg_left hexp1 (norm_nonneg _)
        _ = ‖mollifierConv X₀ n‖ := mul_one _
        _ ≤ (iterDivCount 2 n : ℝ) := norm_mollifierConv_le_iterDivCount X₀ n
    · simp only [norm_zero]; exact Nat.cast_nonneg _
  set J : Finset ℕ := (Finset.range L).filter fun j ↦ X₀ * 2 ^ j < U
  have hJ_card : (J.card : ℝ) ≤ 3 * Real.log T :=
    (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans
      (le_of_eq (Finset.card_range L)))).trans hL_le
  -- Show the `(X₀, U]` sum equals `∑ j ∈ J, D_j(ρ)`.
  have hsum_eq_J : ∀ ρ : ℂ,
      ∑ n ∈ Finset.Ioc X₀ U,
        (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ) =
      ∑ j ∈ J, ∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ) := by
    intro ρ
    have h1 : ∑ n ∈ Finset.Ioc X₀ U,
        (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ) =
        ∑ n ∈ Finset.Ioc X₀ (X₀ * 2 ^ L), g n * (n : ℂ) ^ (-ρ) := by
      have hsub : Finset.Ioc X₀ U ⊆ Finset.Ioc X₀ (X₀ * 2 ^ L) :=
        Finset.Ioc_subset_Ioc_right hU_lt_X₀L
      rw [← Finset.sum_subset hsub (fun n _ hn ↦ by simp only [g, hn, ↓reduceIte, zero_mul])]
      refine Finset.sum_congr rfl fun n hn ↦ by simp only [g, hn, ↓reduceIte]
    rw [h1, sum_Ioc_dyadic_split (fun n ↦ g n * (n : ℂ) ^ (-ρ)) X₀ L]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_).symm
    rw [Finset.mem_filter] at hnot
    have hge : U ≤ X₀ * 2 ^ j := not_lt.mp fun hlt ↦ hnot ⟨hj, hlt⟩
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Ioc] at hn
    have hnot_mem : n ∉ Finset.Ioc X₀ U := fun h ↦ by rw [Finset.mem_Ioc] at h; omega
    simp only [g, hnot_mem, ↓reduceIte, zero_mul]
  -- Pigeonhole over `j ∈ J`: every `ρ ∈ S` has a dyadic block with `‖D_j(ρ)‖ ≥ 1 / (12 * log T)`.
  set Sj : ℕ → Finset ℂ := fun j ↦ S.filter fun ρ ↦
    (12 * Real.log T)⁻¹ ≤
      ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ)‖
  have hS_cov : S ⊆ J.biUnion Sj := by
    intro ρ hρ
    have h14 := hI ρ hρ
    rw [hsum_eq_J ρ] at h14
    have htri := (norm_sum_le J _).trans' h14
    by_contra hnone
    rw [Finset.mem_biUnion] at hnone
    push Not at hnone
    have hlt_all : ∀ j ∈ J,
        ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ)‖ <
          (12 * Real.log T)⁻¹ := fun j hj ↦ by
      have hnot := hnone j hj
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      exact hnot hρ
    rcases J.eq_empty_or_nonempty with hJ0 | hJne
    · rw [hJ0, Finset.sum_empty] at htri; linarith
    · have hlt_sum : ∑ j ∈ J,
          ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ)‖ <
          (J.card : ℝ) * (12 * Real.log T)⁻¹ := by
        calc ∑ j ∈ J,
              ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ)‖
            < ∑ _j ∈ J, (12 * Real.log T)⁻¹ := Finset.sum_lt_sum_of_nonempty hJne hlt_all
          _ = (J.card : ℝ) * (12 * Real.log T)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hle14 : (J.card : ℝ) * (12 * Real.log T)⁻¹ ≤ 1 / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
      linarith
  -- Bound each `(Sj j).card` by raising to power `k ∈ [2, 20]` and splitting into `k` subblocks.
  have hSj_bd : ∀ j ∈ J, ((Sj j).card : ℝ) ≤
      20 * Cpow * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4930 : ℕ) := by
    intro j hj
    set N : ℕ := X₀ * 2 ^ j
    have hN_ge_X₀ : X₀ ≤ N := Nat.le_mul_of_pos_right X₀ (by positivity)
    have hN_ge1 : 1 ≤ N := hX₀_ge1.trans hN_ge_X₀
    have hN_lt_U : N < U := (Finset.mem_filter.mp hj).2
    have hN_rpow_lo : T ^ (1 / 25 : ℝ) ≤ (N : ℝ) :=
      hX₀_rpow.trans (by exact_mod_cast hN_ge_X₀)
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ T ^ (1 / 25 : ℝ) := by
        have : Real.exp 8 ≤ T ^ (1 / 25 : ℝ) := by
          rw [Real.rpow_def_of_pos hT_pos]; exact Real.exp_le_exp.mpr (by linarith)
        linarith [Real.add_one_le_exp 8]
      linarith
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    -- Pick `k ∈ [2, 20]` so `T^(4/5) ≤ N^k` and `2^(k-1) * N^k ≤ 2^22 * T^(6/5) * (log T)^4`.
    have hexists_k : ∃ k : ℕ, 2 ≤ k ∧ k ≤ 20 ∧
        T ^ (4 / 5 : ℝ) ≤ ((N : ℝ) ^ k) ∧
        (2 : ℝ) ^ (k - 1) * ((N : ℝ) ^ k) ≤
          (2 : ℝ) ^ 22 * T ^ (6 / 5 : ℝ) * (Real.log T) ^ 4 := by
      rcases le_or_gt (T ^ (2 / 5 : ℝ)) (N : ℝ) with hN_big | hN_small
      · refine ⟨2, le_rfl, by norm_num, ?_, ?_⟩
        · calc T ^ (4 / 5 : ℝ) = (T ^ (2 / 5 : ℝ)) ^ (2 : ℕ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num
            _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hN_big 2
        · have hN_le : (N : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) * (Real.log T) ^ 2 :=
            (by exact_mod_cast hN_lt_U.le : (N : ℝ) ≤ (U : ℝ)).trans hU_le_2Y
          have hN2 : (N : ℝ) ^ 2 ≤ 4 * T ^ (6 / 5 : ℝ) * (Real.log T) ^ 4 := by
            have h1 := pow_le_pow_left₀ (by positivity) hN_le 2
            have hT65 : (T ^ (3 / 5 : ℝ)) ^ 2 = T ^ (6 / 5 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num
            calc (N : ℝ) ^ 2 ≤ (2 * T ^ (3 / 5 : ℝ) * (Real.log T) ^ 2) ^ 2 := h1
              _ = 4 * (T ^ (3 / 5 : ℝ)) ^ 2 * (Real.log T) ^ 4 := by ring
              _ = 4 * T ^ (6 / 5 : ℝ) * (Real.log T) ^ 4 := by rw [hT65]
          have h8 : (2 : ℝ) ^ (2 - 1) * 4 ≤ (2 : ℝ) ^ 22 := by norm_num
          have hnn : 0 ≤ T ^ (6 / 5 : ℝ) * (Real.log T) ^ 4 := by positivity
          nlinarith
      · set k : ℕ := Nat.ceil ((4 / 5 : ℝ) * Real.log T / Real.log (N : ℝ))
        have hlogN_lt : Real.log (N : ℝ) < (2 / 5 : ℝ) * Real.log T := by
          have h1 := Real.log_lt_log (by positivity) hN_small
          rwa [Real.log_rpow hT_pos] at h1
        have hlogN_ge : (1 / 25 : ℝ) * Real.log T ≤ Real.log (N : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hN_rpow_lo
          rwa [Real.log_rpow hT_pos] at h1
        have hq_gt2 : 2 < (4 / 5 : ℝ) * Real.log T / Real.log (N : ℝ) := by
          rw [lt_div_iff₀ hlogN_pos]; linarith
        have hq_le20 : (4 / 5 : ℝ) * Real.log T / Real.log (N : ℝ) ≤ 20 := by
          rw [div_le_iff₀ hlogN_pos]; linarith
        have hk_ge2 : 2 ≤ k := by
          have h1 : (2 : ℝ) < (k : ℝ) := hq_gt2.trans_le (Nat.le_ceil _)
          have h2 : (2 : ℕ) < k := by exact_mod_cast h1
          omega
        have hk_le20 : k ≤ 20 := Nat.ceil_le.mpr hq_le20
        have hk_lo : T ^ (4 / 5 : ℝ) ≤ (N : ℝ) ^ k := by
          rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_log (pow_pos (by positivity : (0 : ℝ) < N) k),
            Real.log_pow]
          refine Real.exp_le_exp.mpr ?_
          have h1 : (4 / 5 : ℝ) * Real.log T / Real.log (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
          rw [div_le_iff₀ hlogN_pos] at h1
          linarith
        have hk_hi : (N : ℝ) ^ k ≤ T ^ (6 / 5 : ℝ) := by
          have hkm1_lt : ((k - 1 : ℕ) : ℝ) < (4 / 5 : ℝ) * Real.log T / Real.log (N : ℝ) := by
            have h1 : (k : ℝ) < (4 / 5 : ℝ) * Real.log T / Real.log (N : ℝ) + 1 :=
              Nat.ceil_lt_add_one (by positivity)
            have h2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            linarith
          have hNkm1 : (N : ℝ) ^ (k - 1) ≤ T ^ (4 / 5 : ℝ) := by
            rw [Real.rpow_def_of_pos hT_pos,
              ← Real.exp_log (pow_pos (by positivity : (0 : ℝ) < N) (k - 1)), Real.log_pow]
            refine Real.exp_le_exp.mpr ?_
            rw [lt_div_iff₀ hlogN_pos] at hkm1_lt
            linarith
          have hk_eq : k = (k - 1) + 1 := by omega
          calc (N : ℝ) ^ k = (N : ℝ) ^ (k - 1) * (N : ℝ) := by
                conv_lhs => rw [hk_eq, pow_succ]
            _ ≤ T ^ (4 / 5 : ℝ) * T ^ (2 / 5 : ℝ) :=
                mul_le_mul hNkm1 hN_small.le (by positivity) (by positivity)
            _ = T ^ (6 / 5 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
        refine ⟨k, hk_ge2, hk_le20, hk_lo, ?_⟩
        have h2pow : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ 22 :=
          pow_le_pow_right₀ one_le_two (by omega)
        have hlog4 : 1 ≤ (Real.log T) ^ 4 := one_le_pow₀ (by linarith)
        calc (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ k
            ≤ (2 : ℝ) ^ 22 * T ^ (6 / 5 : ℝ) :=
              mul_le_mul h2pow hk_hi (by positivity) (by positivity)
          _ ≤ (2 : ℝ) ^ 22 * T ^ (6 / 5 : ℝ) * (Real.log T) ^ 4 := by
              have hnn : 0 ≤ (2 : ℝ) ^ 22 * T ^ (6 / 5 : ℝ) := by positivity
              nlinarith
    obtain ⟨k, hk2, hk20, hNk_lo, hNk_hi⟩ := hexists_k
    set g_j : ℕ → ℂ := fun n ↦ if n ∈ Finset.Ioc N (2 * N) then g n else 0
    have hgj_supp : ∀ n, n ∉ Finset.Ioc N (2 * N) → g_j n = 0 := fun n hn ↦ by
      simp only [g_j, hn, ↓reduceIte]
    have hgj_bd : ∀ n, ‖g_j n‖ ≤ (iterDivCount 2 n : ℝ) := fun n ↦ by
      dsimp only [g_j]; split_ifs
      · exact hg_bd n
      · simp only [norm_zero]; exact Nat.cast_nonneg _
    -- Split `(N^k, (2*N)^k]` into `k` dyadic subblocks `M_r = N^k * 2^r`.
    set Sjr : ℕ → Finset ℂ := fun r ↦ (Sj j).filter fun ρ ↦
      (20 * (12 * Real.log T) ^ 20)⁻¹ ≤
        ‖∑ m ∈ Finset.Ioc (N ^ k * 2 ^ r) (2 * (N ^ k * 2 ^ r)),
          dirichletPow g_j k m * (m : ℂ) ^ (-ρ)‖
    have hSj_cov : Sj j ⊆ (Finset.range k).biUnion Sjr := by
      intro ρ hρ
      have hD_lo : (12 * Real.log T)⁻¹ ≤
          ‖∑ n ∈ Finset.Ioc N (2 * N), g_j n * (n : ℂ) ^ (-ρ)‖ := by
        have h1 := (Finset.mem_filter.mp hρ).2
        have heq : ∑ n ∈ Finset.Ioc N (2 * N), g_j n * (n : ℂ) ^ (-ρ) =
            ∑ n ∈ Finset.Ioc N (2 * N), g n * (n : ℂ) ^ (-ρ) :=
          Finset.sum_congr rfl fun n hn ↦ by simp only [g_j, hn, ↓reduceIte]
        rwa [heq]
      have hpow_lo : ((12 * Real.log T)⁻¹) ^ k ≤
          ‖∑ r ∈ Finset.range k, ∑ m ∈ Finset.Ioc (N ^ k * 2 ^ r) (2 * (N ^ k * 2 ^ r)),
            dirichletPow g_j k m * (m : ℂ) ^ (-ρ)‖ := by
        have h1 : ((12 * Real.log T)⁻¹) ^ k ≤
            ‖(∑ n ∈ Finset.Ioc N (2 * N), g_j n * (n : ℂ) ^ (-ρ)) ^ k‖ := by
          rw [norm_pow]; exact pow_le_pow_left₀ (by positivity) hD_lo k
        rw [dirichletPow_eval hgj_supp (by omega : 1 ≤ k) ρ] at h1
        have hmul_pow : (2 * N) ^ k = N ^ k * 2 ^ k := by ring
        rw [hmul_pow, sum_Ioc_dyadic_split (fun m ↦ dirichletPow g_j k m * (m : ℂ) ^ (-ρ))
          (N ^ k) k] at h1
        exact h1
      have htri := hpow_lo.trans (norm_sum_le (Finset.range k) _)
      by_contra hnone
      rw [Finset.mem_biUnion] at hnone
      push Not at hnone
      have hlt_all : ∀ r ∈ Finset.range k,
          ‖∑ m ∈ Finset.Ioc (N ^ k * 2 ^ r) (2 * (N ^ k * 2 ^ r)),
            dirichletPow g_j k m * (m : ℂ) ^ (-ρ)‖ < (20 * (12 * Real.log T) ^ 20)⁻¹ :=
        fun r hr ↦ by
          have hnot := hnone r hr
          rw [Finset.mem_filter] at hnot; push Not at hnot; exact hnot hρ
      have hkne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      have hsum_lt : ∑ r ∈ Finset.range k,
          ‖∑ m ∈ Finset.Ioc (N ^ k * 2 ^ r) (2 * (N ^ k * 2 ^ r)),
            dirichletPow g_j k m * (m : ℂ) ^ (-ρ)‖ <
          (k : ℝ) * (20 * (12 * Real.log T) ^ 20)⁻¹ := by
        calc _ < ∑ _r ∈ Finset.range k, (20 * (12 * Real.log T) ^ 20)⁻¹ :=
              Finset.sum_lt_sum_of_nonempty hkne hlt_all
          _ = (k : ℝ) * (20 * (12 * Real.log T) ^ 20)⁻¹ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcomp : (k : ℝ) * (20 * (12 * Real.log T) ^ 20)⁻¹ ≤ ((12 * Real.log T)⁻¹) ^ k := by
        have hk20R : (k : ℝ) ≤ 20 := by exact_mod_cast hk20
        have h12 : (1 : ℝ) ≤ 12 * Real.log T := by linarith
        have hpow_mono : (12 * Real.log T) ^ k ≤ (12 * Real.log T) ^ 20 :=
          pow_le_pow_right₀ h12 hk20
        rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have h1 : (k : ℝ) * (12 * Real.log T) ^ k ≤ 20 * (12 * Real.log T) ^ 20 :=
          mul_le_mul hk20R hpow_mono (by positivity) (by norm_num)
        calc (k : ℝ) ≤ (k : ℝ) * ((12 * Real.log T) ^ k * ((12 * Real.log T) ^ k)⁻¹) := by
              rw [mul_inv_cancel₀ (by positivity), mul_one]
          _ = ((k : ℝ) * (12 * Real.log T) ^ k) * ((12 * Real.log T) ^ k)⁻¹ := by ring
          _ ≤ (20 * (12 * Real.log T) ^ 20) * ((12 * Real.log T) ^ k)⁻¹ := by gcongr
          _ = ((12 * Real.log T) ^ k)⁻¹ * (20 * (12 * Real.log T) ^ 20) := mul_comm _ _
      linarith
    have hSjr_bd : ∀ r ∈ Finset.range k,
        ((Sjr r).card : ℝ) ≤ Cpow * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4930 : ℕ) := by
      intro r hr
      have hr_lt : r < k := Finset.mem_range.mp hr
      set M : ℕ := N ^ k * 2 ^ r
      have hM1 : 1 ≤ M := Nat.mul_pos (Nat.pow_pos hN_ge1) (by positivity)
      have hM_lo : T ^ (4 / 5 : ℝ) ≤ (M : ℝ) := by
        have h1 : (N : ℝ) ^ k ≤ (M : ℝ) := by
          dsimp only [M]; push_cast
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)
        exact hNk_lo.trans h1
      have hM_hi : (M : ℝ) ≤ (2 : ℝ) ^ 22 * T ^ (6 / 5 : ℝ) * (Real.log T) ^ 4 := by
        have h1 : (M : ℝ) ≤ (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ k := by
          dsimp only [M]; push_cast
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)
        exact h1.trans hNk_hi
      have hSjr_sub : Sjr r ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      exact hpow_bd T σ k M g_j (Sjr r) hT hσ_lo hσ_hi (by omega) hk20 hM1 hM_lo hM_hi hgj_bd
        (fun ρ hρ ↦ hS ρ (hSjr_sub hρ))
        (fun ρ₁ h₁ ρ₂ h₂ hne ↦ hsep ρ₁ (hSjr_sub h₁) ρ₂ (hSjr_sub h₂) hne)
        (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
    have hcard_bi : ((Sj j).card : ℝ) ≤ ∑ r ∈ Finset.range k, ((Sjr r).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.card_le_card hSj_cov).trans Finset.card_biUnion_le
    calc ((Sj j).card : ℝ)
        ≤ ∑ r ∈ Finset.range k, ((Sjr r).card : ℝ) := hcard_bi
      _ ≤ ∑ _r ∈ Finset.range k,
            (Cpow * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4930 : ℕ)) :=
          Finset.sum_le_sum hSjr_bd
      _ = (k : ℝ) * (Cpow * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4930 : ℕ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 20 * (Cpow * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4930 : ℕ)) := by
          gcongr; exact_mod_cast hk20
      _ = 20 * Cpow * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4930 : ℕ) := by ring
  -- Sum over `j ∈ J`.
  have hcard_S : (S.card : ℝ) ≤ ∑ j ∈ J, ((Sj j).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.card_le_card hS_cov).trans Finset.card_biUnion_le
  calc (S.card : ℝ)
      ≤ ∑ j ∈ J, ((Sj j).card : ℝ) := hcard_S
    _ ≤ ∑ _j ∈ J, (20 * Cpow * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4930 : ℕ)) :=
        Finset.sum_le_sum hSj_bd
    _ = (J.card : ℝ) *
          (20 * Cpow * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4930 : ℕ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * Real.log T) *
          (20 * Cpow * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4930 : ℕ)) := by gcongr
    _ = (60 * Cpow) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4931 : ℕ) := by
        rw [pow_succ]; ring

/-! ### Section 4: Huxley's Zero-Density Theorem -/

public section

/-- **Huxley's zero-density theorem** (Huxley 1972): there exist absolute constants `C > 0` and
`B ≥ 0` such that for all `T ≥ 3` and all `1/2 ≤ σ ≤ 1`,
`N(σ, T) ≤ C * T^((12/5)(1 - σ)) * (Real.log T)^B`. -/
theorem exists_huxley_zero_density :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ T : ℝ, 3 ≤ T → ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 1 →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ B := by
  classical
  obtain ⟨C₀, hC₀, hzero⟩ := exists_zetaZeroCount_zero_le
  obtain ⟨Csep, hCsep, hsep_red⟩ := exists_separated_zero_reduction
  obtain ⟨T₀, C_II, hT₀_exp, hC_II, hdich⟩ := exists_zero_detection_dichotomy
  obtain ⟨C_I, hC_I, htypeI⟩ := exists_type_I_card_le
  obtain ⟨C_2, hC_2, htypeII⟩ := exists_type_II_card_le C_II hC_II
  set B : ℕ := 5000
  have hlog3_ge1 : 1 ≤ Real.log 3 := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  set M₀ : ℝ := (zetaZeroCount 0 T₀ : ℝ)
  set C_all : ℝ := max (M₀ + 1) (max C₀ (2 * C₀ + 2 * Csep * (C_I + C_2)))
  refine ⟨C_all, (B : ℝ), by positivity, Nat.cast_nonneg B, fun T hT σ hσ_lo hσ_hi ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := hlog3_ge1.trans (Real.log_le_log (by norm_num) hT)
  have hT_rpow_ge1 : 1 ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hlogB_ge1 : 1 ≤ (Real.log T) ^ (B : ℝ) := by
    rw [Real.rpow_natCast]; exact one_le_pow₀ hlogT_ge1
  -- Case 1: bounded height `T < T₀`.
  rcases lt_or_ge T T₀ with hT_lt | hT_ge
  · have hle : (zetaZeroCount σ T : ℝ) ≤ M₀ := by
      have h1 : zetaZeroCount σ T ≤ zetaZeroCount 0 T := zetaZeroCount_anti_left (by linarith)
      have h2 : zetaZeroCount 0 T ≤ zetaZeroCount 0 T₀ := zetaZeroCount_mono_right hT_lt.le
      dsimp only [M₀]
      exact_mod_cast h1.trans h2
    have hM₀_le : M₀ ≤ C_all := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    have hprod_ge1 : 1 ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) :=
      one_le_mul_of_one_le_of_one_le hT_rpow_ge1 hlogB_ge1
    have hC_nn : 0 ≤ C_all := by positivity
    nlinarith
  -- Case 2: `1/2 ≤ σ ≤ 7/12` (follows from global `N(0, T) ≪ T log T`).
  rcases le_or_gt σ (7 / 12 : ℝ) with hσ_small | hσ_big
  · have hanti : (zetaZeroCount σ T : ℝ) ≤ (zetaZeroCount 0 T : ℝ) := by
      exact_mod_cast zetaZeroCount_anti_left (by linarith : (0 : ℝ) ≤ σ)
    have h1 : (zetaZeroCount σ T : ℝ) ≤ C₀ * T * Real.log T :=
      hanti.trans (hzero T (by linarith))
    have hT_le : T ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
      conv_lhs => rw [← Real.rpow_one T]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hlog_le : Real.log T ≤ (Real.log T) ^ (B : ℝ) := by
      rw [Real.rpow_natCast]
      conv_lhs => rw [← pow_one (Real.log T)]
      exact pow_le_pow_right₀ hlogT_ge1 (by dsimp only [B]; omega)
    have hC₀_le : C₀ ≤ C_all := (le_max_left _ _).trans (le_max_right _ _)
    calc (zetaZeroCount σ T : ℝ) ≤ C₀ * T * Real.log T := h1
      _ ≤ C_all * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) := by gcongr
  -- Case 3: `T₀ ≤ T` and `7/12 < σ ≤ 1`.
  have hT_exp : Real.exp 200 ≤ T := hT₀_exp.trans hT_ge
  have hlogT_ge200 : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT_exp; rwa [Real.log_exp] at this
  -- Split `zetaZerosInBox σ T` into low height `|ρ.im| < (log T)^2` and high height `≥ (log T)^2`.
  set Z : Finset ℂ := zetaZerosInBox σ T
  set Z_lo : Finset ℂ := Z.filter fun ρ ↦ |ρ.im| < (Real.log T) ^ 2
  set Z_hi : Finset ℂ := Z.filter fun ρ ↦ ¬ |ρ.im| < (Real.log T) ^ 2
  have hZ_split : (zetaZeroCount σ T : ℝ) =
      (∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ)) + ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ) := by
    have h1 : zetaZeroCount σ T = ∑ ρ ∈ Z, zetaZeroOrder ρ := rfl
    rw [h1, Nat.cast_sum]
    simpa [Z_lo, Z_hi] using (Finset.sum_filter_add_sum_filter_not Z
      (fun ρ ↦ |ρ.im| < (Real.log T) ^ 2) (fun ρ ↦ (zetaZeroOrder ρ : ℝ))).symm
  -- Bound `Z_lo` using `exists_zetaZeroCount_zero_le`.
  have hZ_lo_bd : ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤ 2 * C₀ * (Real.log T) ^ 3 := by
    have hsub : Z_lo ⊆ zetaZerosInBox 0 ((Real.log T) ^ 2) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hζ, hre_lo, hre_hi, _⟩ := mem_zetaZerosInBox.mp hρ.1
      exact mem_zetaZerosInBox.mpr ⟨hζ, by linarith, hre_hi, hρ.2.le⟩
    have hle1 : ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤
        (zetaZeroCount 0 ((Real.log T) ^ 2) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast Finset.sum_le_sum_of_subset hsub
    have hlogsq_ge2 : 2 ≤ (Real.log T) ^ 2 := by nlinarith
    have hloglog : Real.log ((Real.log T) ^ 2) ≤ 2 * Real.log T := by
      rw [Real.log_pow]
      push_cast
      have h1 : Real.log (Real.log T) ≤ Real.log T := by
        have := Real.add_one_le_exp (Real.log T)
        have hpos : 0 < Real.log T := by linarith
        linarith [Real.log_le_sub_one_of_pos hpos]
      linarith
    calc ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ)
        ≤ C₀ * (Real.log T) ^ 2 * Real.log ((Real.log T) ^ 2) :=
          hle1.trans (hzero ((Real.log T) ^ 2) hlogsq_ge2)
      _ ≤ C₀ * (Real.log T) ^ 2 * (2 * Real.log T) := by gcongr
      _ = 2 * C₀ * (Real.log T) ^ 3 := by ring
  -- Bound `Z_hi` via `exists_separated_zero_reduction` + Type I / Type II dichotomy.
  have hZ_hi_mem : ∀ ρ ∈ Z_hi, riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T := by
    intro ρ hρ
    obtain ⟨hζ, hre_lo, hre_hi, him⟩ := mem_zetaZerosInBox.mp (Finset.filter_subset _ Z hρ)
    exact ⟨hζ, by linarith, hre_hi, him⟩
  obtain ⟨S₁, S₂, hS₁, hS₂, hsep₁, hsep₂, hhi_bd⟩ := hsep_red T Z_hi hT hZ_hi_mem
  have hsep_card_bd : ∀ S : Finset ℂ, S ⊆ Z_hi →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (S.card : ℝ) ≤ (C_I + C_2) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4931 : ℕ) := by
    intro S hSZ hsepS
    set X : ℝ := T ^ (1 / 20 : ℝ)
    set Y : ℝ := T ^ (3 / 5 : ℝ)
    set X₀ : ℕ := Nat.floor X
    set U : ℕ := Nat.ceil (Y * (Real.log T) ^ 2)
    set S_I : Finset ℂ := S.filter fun ρ ↦ (1 / 4 : ℝ) ≤
      ‖∑ n ∈ Finset.Ioc X₀ U,
        (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ)‖
    set S_II : Finset ℂ := S.filter fun ρ ↦ (1 / 4 : ℝ) ≤
      C_II * Y ^ (1 / 2 - ρ.re) * Real.sqrt X *
        ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|)
    have hcov : S ⊆ S_I ∪ S_II := by
      intro ρ hρ
      have hρ_hi := hSZ hρ
      rw [Finset.mem_filter] at hρ_hi
      obtain ⟨hζ, hre_lo, _, him_hi⟩ := mem_zetaZerosInBox.mp hρ_hi.1
      have him_lo : (Real.log T) ^ 2 ≤ |ρ.im| := not_lt.mp hρ_hi.2
      rcases hdich T hT_ge ρ hζ (by linarith) him_lo him_hi with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, h2⟩)
    have hSI_bd : (S_I.card : ℝ) ≤
        C_I * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4931 : ℕ) :=
      htypeI T σ S_I hT_exp hσ_big hσ_hi
        (fun ρ hρ ↦ by
          have hmem := (Finset.filter_subset _ Z (hSZ (Finset.filter_subset _ S hρ)))
          obtain ⟨_, hre_lo, hre_hi, him⟩ := mem_zetaZerosInBox.mp hmem
          exact ⟨hre_lo, hre_hi, him⟩)
        (fun ρ₁ h₁ ρ₂ h₂ hne ↦
          hsepS ρ₁ (Finset.filter_subset _ S h₁) ρ₂ (Finset.filter_subset _ S h₂) hne)
        (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
    have hSII_bd : (S_II.card : ℝ) ≤
        C_2 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4 :=
      htypeII T σ S_II hT_exp hσ_big hσ_hi
        (fun ρ hρ ↦ by
          have hmem := (Finset.filter_subset _ Z (hSZ (Finset.filter_subset _ S hρ)))
          obtain ⟨_, hre_lo, _, him⟩ := mem_zetaZerosInBox.mp hmem
          exact ⟨hre_lo, him⟩)
        (fun ρ₁ h₁ ρ₂ h₂ hne ↦
          hsepS ρ₁ (Finset.filter_subset _ S h₁) ρ₂ (Finset.filter_subset _ S h₂) hne)
        (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
    have hSII_mono : (Real.log T) ^ 4 ≤ (Real.log T) ^ (4931 : ℕ) :=
      pow_le_pow_right₀ hlogT_ge1 (by norm_num)
    have hcard_u : (S.card : ℝ) ≤ (S_I.card : ℝ) + (S_II.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le S_I S_II)
    have hSII_bd' : (S_II.card : ℝ) ≤
        C_2 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4931 : ℕ) :=
      hSII_bd.trans (by gcongr)
    linarith
  have hS₁_bd := hsep_card_bd S₁ hS₁ hsep₁
  have hS₂_bd := hsep_card_bd S₂ hS₂ hsep₂
  have hZ_hi_bd : ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ) ≤
      2 * Csep * (C_I + C_2) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4932 : ℕ) := by
    calc ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ)
        ≤ Csep * Real.log T * ((S₁.card : ℝ) + (S₂.card : ℝ)) := hhi_bd
      _ ≤ Csep * Real.log T *
            (2 * (C_I + C_2) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4931 : ℕ)) := by
          gcongr; linarith
      _ = 2 * Csep * (C_I + C_2) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (4932 : ℕ) := by
          rw [show (4932 : ℕ) = 4931 + 1 from rfl, pow_succ]; ring
  have hlog3_leB : (Real.log T) ^ 3 ≤ (Real.log T) ^ (B : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_right₀ hlogT_ge1 (by dsimp only [B]; omega)
  have hlog4932_leB : (Real.log T) ^ (4932 : ℕ) ≤ (Real.log T) ^ (B : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_right₀ hlogT_ge1 (by dsimp only [B]; omega)
  have hlo_final : ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤
      2 * C₀ * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) := by
    calc ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤ 2 * C₀ * (Real.log T) ^ 3 := hZ_lo_bd
      _ ≤ 2 * C₀ * (T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ)) := by
          gcongr
          calc (Real.log T) ^ 3 = 1 * (Real.log T) ^ 3 := (one_mul _).symm
            _ ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) := by gcongr
      _ = 2 * C₀ * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) := by ring
  have hhi_final : ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ) ≤
      2 * Csep * (C_I + C_2) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) :=
    hZ_hi_bd.trans (by gcongr)
  have hC_ge : 2 * C₀ + 2 * Csep * (C_I + C_2) ≤ C_all :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [hZ_split]
  calc (∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ)) + ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ)
      ≤ (2 * C₀ + 2 * Csep * (C_I + C_2)) *
          T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) := by linarith
    _ ≤ C_all * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) := by gcongr

end

end RiemannZeta
