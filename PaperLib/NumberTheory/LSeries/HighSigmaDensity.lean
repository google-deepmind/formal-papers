module

public import PaperLib.NumberTheory.LSeries.DirichletConvexity
public import PaperLib.NumberTheory.RiemannHypothesis.DensityHypothesis

import PaperLib.NumberTheory.LFunctions.InghamDichotomy
import PaperLib.NumberTheory.LFunctions.InghamZeroDetection
import PaperLib.NumberTheory.LSeries.DirichletLargeValues
import PaperLib.NumberTheory.LSeries.DivisorPowerBounds
import PaperLib.NumberTheory.LSeries.FourthLargeValues
import PaperLib.NumberTheory.LSeries.HighSigmaDichotomy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

/-!
# Fixed-Modulus High-Sigma Zero-Density Estimates for Dirichlet $L$-Functions

This module establishes two unconditional fixed-modulus zero-density estimates near the $1$-line
for complex Dirichlet $L$-functions modulo $l \ge 1$, under standard Lean axioms:

1. **Fourth-moment high-$\sigma$ zero-density estimate**
  (`PaperLib.DirichletCharacter.exists_zeroDensitySum_fourthMoment_le`): for every $\varepsilon >
  0$,
   there exists $C > 0$ such that for all $l \ge 1$, $7 / 8 \le \sigma \le 1$, and $T \ge 1$,
   \[
     \sum_{\chi \bmod l} N(\sigma, T, \chi)
       \le C \, (l T)^{\frac{8}{3}(1 - \sigma) + \varepsilon}.
   \]
2. **Convexity-absorption $\varepsilon$-free high-$\sigma$ zero-density estimate**
  (`PaperLib.DirichletCharacter.exists_zeroDensitySum_convexity_le`): there exists an absolute
  exponent
   $B_0 \in \mathbb{N}$ such that for every $E_0 \ge 1$ there exists $C > 0$ with
   \[
     \sum_{\chi \bmod l} N(\sigma, T, \chi)
     \le C \, (\log(l T + 2))^{B_0} \, (l T)^{\frac{8}{3}(1 - \sigma)}
   \]
   for all $l \ge 1$, $99 / 100 \le \sigma \le 1$, $T \ge 1$, and
   `eulerFactorHalf l ≤ E₀`.

Both theorems combine the dichotomy and Class~II fourth-moment bound of
`PaperLib.NumberTheory.LSeries.HighSigmaDichotomy` with dyadic powering from
`PaperLib.NumberTheory.LSeries.DivisorPowerBounds` and the large-values bounds of
`PaperLib.DirichletCharacter.exists_large_values_fourthMoment_le` and
`PaperLib.DirichletCharacter.exists_large_values_convexity_le`.

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory intervalIntegral DirichletCharacter PaperLib
open scoped Topology

namespace PaperLib.DirichletCharacter

/-! ### Section 4: Type I bounds via dyadic powering and large-values estimates -/

private lemma norm_inghamCoeff_le_log {Q : ℝ} (hQ : 16 ≤ Q) {n : ℕ}
    (hn : n ∈ Finset.Ioc ⌈Q ^ (1 / 20 : ℝ)⌉₊ ⌊Q ^ (81 / 100 : ℝ)⌋₊) :
    ‖inghamCoeff ⌈Q ^ (1 / 20 : ℝ)⌉₊ (Q ^ (4 / 5 : ℝ)) n‖ ≤
      4 * Real.exp 2 * Real.log (Q + 2) * (n.divisors.card : ℝ) := by
  have hQ1 : 1 ≤ Q := by linarith
  have hY1 : 1 ≤ Q ^ (4 / 5 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  have hYQ : Q ^ (4 / 5 : ℝ) ≤ Q :=
    (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)).trans_eq (Real.rpow_one Q)
  have hn1 : 1 ≤ n := by
    have hX1 : 1 ≤ ⌈Q ^ (1 / 20 : ℝ)⌉₊ :=
      Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos (by linarith) _)
    exact le_trans hX1 (Finset.mem_Ioc.mp hn).1.le
  rw [inghamCoeff_def, norm_mul]
  have hW := norm_inghamSmoothingWeight_div_le_log hY1 hn1
  have hlogY : Real.log (2 * Q ^ (4 / 5 : ℝ)) ≤ 2 * Real.log (Q + 2) :=
    (Real.log_le_log (by positivity) (by linarith)).trans (log_two_mul_le_two_mul_log_add_two hQ1)
  calc ‖∑ d ∈ n.divisors.filter (· ≤ ⌈Q ^ (1 / 20 : ℝ)⌉₊), (ArithmeticFunction.moebius d : ℂ)‖ *
        ‖inghamSmoothingWeight ((n : ℝ) / Q ^ (4 / 5 : ℝ))‖
      ≤ (n.divisors.card : ℝ) * (2 * Real.exp 2 * Real.log (2 * Q ^ (4 / 5 : ℝ))) :=
        mul_le_mul (norm_inghamCoeff_divisor_part_le _ n) hW (norm_nonneg _) (Nat.cast_nonneg _)
    _ ≤ (n.divisors.card : ℝ) * (2 * Real.exp 2 * (2 * Real.log (Q + 2))) := by gcongr
    _ = 4 * Real.exp 2 * Real.log (Q + 2) * (n.divisors.card : ℝ) := by ring

private lemma exists_typeI_fourthMoment_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C_I > (0 : ℝ), ∀ {l : ℕ} [NeZero l] {σ T : ℝ} (R : DirichletCharacter ℂ l → Finset ℂ),
      1 ≤ T → 16 ≤ (l : ℝ) * T → 7 / 8 ≤ σ → σ < 1 →
      (∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ χ, ∀ ρ ∈ R χ,
        let Q : ℝ := (l : ℝ) * T
        1 / 4 ≤ ‖∑ n ∈ Finset.Ioc ⌈Q ^ (1 / 20 : ℝ)⌉₊ ⌊Q ^ (81 / 100 : ℝ)⌋₊,
          inghamCoeff ⌈Q ^ (1 / 20 : ℝ)⌉₊ (Q ^ (4 / 5 : ℝ)) n * χ n * (n : ℂ) ^ (-ρ)‖) →
      ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤
        C_I * ((l : ℝ) * T) ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2) := by
  obtain ⟨C_lv, hC_lv, hlv⟩ := exists_large_values_fourthMoment_le (ε := ε / 4) (by linarith)
  obtain ⟨C_log, hC_log, hlog_bd⟩ := exists_log_add_two_pow_le_rpow 3361 (δ := ε / 4) (by linarith)
  let C_G : ℝ := 2 * (4 * Real.exp 2) ^ 28 * (18 : ℝ) ^ 784
  let C_V : ℝ := 14 * (12 : ℝ) ^ 14
  have hCG_pos : 0 < C_G := by dsimp only [C_G]; positivity
  have hCV_pos : 0 < C_V := by dsimp only [C_V]; positivity
  let K_blk : ℝ := C_G * (2 : ℝ) ^ 14 * C_V ^ 2 + C_G ^ 4 * C_V ^ 8
  let C_I : ℝ := 42 * C_lv * K_blk * C_log
  refine ⟨C_I, by dsimp only [C_I, K_blk]; positivity,
    fun {l} _ {σ T} R hT hQ16 hσ_lo hσ_hi hbox hsep hlarge ↦ ?_⟩
  set Q : ℝ := (l : ℝ) * T
  have hQ1 : 1 ≤ Q := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hlog1 : 1 ≤ Real.log (Q + 2) := one_le_log_add_two hQ1
  set B : ℝ := C_lv * Q ^ (ε / 4) * K_blk * (Real.log (Q + 2)) ^ 3360 *
    Q ^ ((8 / 3 : ℝ) * (1 - σ))
  have hdyad := dyadic_cover_pow_pigeonhole (Q := Q) (σ := σ) (B := B)
    (fun n ↦ inghamCoeff ⌈Q ^ (1 / 20 : ℝ)⌉₊ (Q ^ (4 / 5 : ℝ)) n) R hQ16 (by linarith)
    (by dsimp only [B, K_blk]; positivity)
    (fun n hn ↦ norm_inghamCoeff_le_log hQ16 hn) hlarge fun N b R_sub V_k hN1 hN_lo hN_hi hVk_lo
      hsub hlarge_sub hG_bd ↦ by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hVk_pos : 0 < V_k := lt_of_lt_of_le (by positivity) hVk_lo
    have hVk_inv : V_k⁻¹ ≤ C_V * (Real.log (Q + 2)) ^ 14 := by
      have h1 := inv_anti₀ (by positivity) hVk_lo
      rwa [inv_inv] at h1
    have hlv_bd := hlv b R_sub hT hN1 (by linarith) hσ_hi.le hVk_pos
      (fun χ ρ hρ ↦ let h := hbox χ ρ (hsub χ hρ); ⟨h.1, h.2.1.le, h.2.2⟩)
      (fun χ ρ₁ h₁ ρ₂ h₂ ↦ hsep χ ρ₁ (hsub χ h₁) ρ₂ (hsub χ h₂)) hlarge_sub
    dsimp only at hlv_bd
    set G : ℝ := ∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
    have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hterm1 : G * (N : ℝ) / V_k ^ 2 ≤
        C_G * (2 : ℝ) ^ 14 * C_V ^ 2 * (Real.log (Q + 2)) ^ 3360 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
      have hN_pow : (N : ℝ) ^ (1 - 2 * σ) * (N : ℝ) = (N : ℝ) ^ (2 - 2 * σ) := by
        calc (N : ℝ) ^ (1 - 2 * σ) * (N : ℝ)
            = (N : ℝ) ^ (1 - 2 * σ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 - 2 * σ) + 1) := (Real.rpow_add hN_pos _ _).symm
          _ = (N : ℝ) ^ (2 - 2 * σ) := by congr 1; ring
      have hN2 : (N : ℝ) ^ (2 - 2 * σ) ≤ (2 : ℝ) ^ 14 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
        have h2p : ((2 : ℝ) ^ 14) ^ (2 - 2 * σ) ≤ (2 : ℝ) ^ 14 := by
          calc ((2 : ℝ) ^ 14) ^ (2 - 2 * σ)
              ≤ ((2 : ℝ) ^ 14) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = (2 : ℝ) ^ 14 := Real.rpow_one _
        calc (N : ℝ) ^ (2 - 2 * σ)
            ≤ ((2 : ℝ) ^ 14 * Q ^ (4 / 3 : ℝ)) ^ (2 - 2 * σ) :=
              Real.rpow_le_rpow hN_pos.le hN_hi (by linarith)
          _ = ((2 : ℝ) ^ 14) ^ (2 - 2 * σ) * (Q ^ (4 / 3 : ℝ)) ^ (2 - 2 * σ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ 14) ^ (2 - 2 * σ) * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
              rw [← Real.rpow_mul hQ_pos.le]; congr 2; ring
          _ ≤ (2 : ℝ) ^ 14 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by gcongr
      have hVk2 : (V_k ^ 2)⁻¹ ≤ C_V ^ 2 * (Real.log (Q + 2)) ^ 28 := by
        rw [← inv_pow]
        calc (V_k⁻¹) ^ 2 ≤ (C_V * (Real.log (Q + 2)) ^ 14) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hVk_inv 2
          _ = C_V ^ 2 * (Real.log (Q + 2)) ^ 28 := by rw [mul_pow, ← pow_mul]
      have hL840 : (Real.log (Q + 2)) ^ 812 * (Real.log (Q + 2)) ^ 28 ≤
          (Real.log (Q + 2)) ^ 3360 := by
        rw [← pow_add]; exact pow_le_pow_right₀ hlog1 (by norm_num)
      rw [div_eq_mul_inv]
      calc G * (N : ℝ) * (V_k ^ 2)⁻¹
          ≤ (C_G * (Real.log (Q + 2)) ^ 812 * (N : ℝ) ^ (1 - 2 * σ)) * (N : ℝ) *
              (C_V ^ 2 * (Real.log (Q + 2)) ^ 28) := by gcongr
        _ = C_G * C_V ^ 2 * ((Real.log (Q + 2)) ^ 812 * (Real.log (Q + 2)) ^ 28) *
              ((N : ℝ) ^ (1 - 2 * σ) * (N : ℝ)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ ≤ C_G * C_V ^ 2 * (Real.log (Q + 2)) ^ 3360 *
              ((2 : ℝ) ^ 14 * Q ^ ((8 / 3 : ℝ) * (1 - σ))) := by
            rw [hN_pow]; gcongr
        _ = C_G * (2 : ℝ) ^ 14 * C_V ^ 2 * (Real.log (Q + 2)) ^ 3360 *
              Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
    have hterm2 : G ^ 4 * (N : ℝ) ^ 2 * Q / V_k ^ 8 ≤
        C_G ^ 4 * C_V ^ 8 * (Real.log (Q + 2)) ^ 3360 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
      have hG4 : G ^ 4 ≤ C_G ^ 4 * (Real.log (Q + 2)) ^ 3248 * (N : ℝ) ^ (4 - 8 * σ) := by
        have hNp : ((N : ℝ) ^ (1 - 2 * σ)) ^ 4 = (N : ℝ) ^ (4 - 8 * σ) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
        calc G ^ 4 ≤ (C_G * (Real.log (Q + 2)) ^ 812 * (N : ℝ) ^ (1 - 2 * σ)) ^ 4 :=
              pow_le_pow_left₀ hG_nn hG_bd 4
          _ = C_G ^ 4 * ((Real.log (Q + 2)) ^ 812) ^ 4 * ((N : ℝ) ^ (1 - 2 * σ)) ^ 4 := by
              rw [mul_pow, mul_pow]
          _ = C_G ^ 4 * (Real.log (Q + 2)) ^ 3248 * (N : ℝ) ^ (4 - 8 * σ) := by
              rw [← pow_mul, hNp]
      have hNQ : (N : ℝ) ^ (4 - 8 * σ) * (N : ℝ) ^ 2 * Q ≤ Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
        have hN6 : (N : ℝ) ^ (4 - 8 * σ) * (N : ℝ) ^ 2 = (N : ℝ) ^ (6 - 8 * σ) := by
          rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]; congr 1; push_cast; ring
        have hN_dec : (N : ℝ) ^ (6 - 8 * σ) ≤ (Q ^ (2 / 3 : ℝ)) ^ (6 - 8 * σ) := by
          rw [show (6 - 8 * σ : ℝ) = -(8 * σ - 6) by ring, Real.rpow_neg hN_pos.le,
            Real.rpow_neg (Real.rpow_nonneg hQ_pos.le _)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hQ_pos _) _)
            (Real.rpow_le_rpow (Real.rpow_nonneg hQ_pos.le _) hN_lo (by linarith))
        calc (N : ℝ) ^ (4 - 8 * σ) * (N : ℝ) ^ 2 * Q
            = (N : ℝ) ^ (6 - 8 * σ) * Q := by rw [hN6]
          _ ≤ (Q ^ (2 / 3 : ℝ)) ^ (6 - 8 * σ) * Q := by gcongr
          _ = Q ^ ((2 / 3 : ℝ) * (6 - 8 * σ)) * Q ^ (1 : ℝ) := by
              rw [← Real.rpow_mul hQ_pos.le, Real.rpow_one]
          _ = Q ^ ((2 / 3 : ℝ) * (6 - 8 * σ) + 1) := (Real.rpow_add hQ_pos _ _).symm
          _ ≤ Q ^ ((8 / 3 : ℝ) * (1 - σ)) :=
              Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have hVk8 : (V_k ^ 8)⁻¹ ≤ C_V ^ 8 * (Real.log (Q + 2)) ^ 112 := by
        rw [← inv_pow]
        calc (V_k⁻¹) ^ 8 ≤ (C_V * (Real.log (Q + 2)) ^ 14) ^ 8 :=
              pow_le_pow_left₀ (by positivity) hVk_inv 8
          _ = C_V ^ 8 * (Real.log (Q + 2)) ^ 112 := by rw [mul_pow, ← pow_mul]
      have hL3360 : (Real.log (Q + 2)) ^ 3248 * (Real.log (Q + 2)) ^ 112 =
          (Real.log (Q + 2)) ^ 3360 := by rw [← pow_add]
      rw [div_eq_mul_inv]
      calc G ^ 4 * (N : ℝ) ^ 2 * Q * (V_k ^ 8)⁻¹
          ≤ (C_G ^ 4 * (Real.log (Q + 2)) ^ 3248 * (N : ℝ) ^ (4 - 8 * σ)) * (N : ℝ) ^ 2 * Q *
              (C_V ^ 8 * (Real.log (Q + 2)) ^ 112) := by gcongr
        _ = C_G ^ 4 * C_V ^ 8 * ((Real.log (Q + 2)) ^ 3248 * (Real.log (Q + 2)) ^ 112) *
              ((N : ℝ) ^ (4 - 8 * σ) * (N : ℝ) ^ 2 * Q) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ ≤ C_G ^ 4 * C_V ^ 8 * (Real.log (Q + 2)) ^ 3360 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
            rw [hL3360]; gcongr
    calc ∑ χ : DirichletCharacter ℂ l, ((R_sub χ).card : ℝ)
        ≤ C_lv * Q ^ (ε / 4) * (G * (N : ℝ) / V_k ^ 2 + G ^ 4 * (N : ℝ) ^ 2 * Q / V_k ^ 8) :=
          hlv_bd
      _ ≤ C_lv * Q ^ (ε / 4) *
            (C_G * (2 : ℝ) ^ 14 * C_V ^ 2 * (Real.log (Q +
              2)) ^ 3360 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) +
              C_G ^ 4 * C_V ^ 8 * (Real.log (Q + 2)) ^ 3360 * Q ^ ((8 / 3 : ℝ) * (1 - σ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      _ = B := by dsimp only [B, K_blk]; rw [← add_mul, ← add_mul]; simp only [mul_assoc]
  have hL3361 : Real.log (Q + 2) * (Real.log (Q + 2)) ^ 3360 = (Real.log (Q + 2)) ^ 3361 := by
    rw [← pow_succ']
  have hQ_comb : Q ^ (ε / 4) * Q ^ (ε / 4) * Q ^ ((8 / 3 : ℝ) * (1 - σ)) =
      Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2) := by
    rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]; congr 1; ring
  calc ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ)
      ≤ 42 * Real.log (Q + 2) * B := hdyad
    _ = (42 * C_lv * K_blk) * (Real.log (Q + 2) * (Real.log (Q + 2)) ^ 3360) *
          (Q ^ (ε / 4) * Q ^ ((8 / 3 : ℝ) * (1 - σ))) := by
        dsimp only [B]; ac_rfl
    _ ≤ (42 * C_lv * K_blk) * (C_log * Q ^ (ε / 4)) *
          (Q ^ (ε / 4) * Q ^ ((8 / 3 : ℝ) * (1 - σ))) := by
        rw [hL3361]; gcongr; exact hlog_bd Q hQ1
    _ = C_I * (Q ^ (ε / 4) * Q ^ (ε / 4) * Q ^ ((8 / 3 : ℝ) * (1 - σ))) := by
        dsimp only [C_I]; ac_rfl
    _ = C_I * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2) := by rw [hQ_comb]

private lemma exists_typeI_convexity_bound :
    ∃ C_I > (0 : ℝ), ∀ E₀ : ℝ, 1 ≤ E₀ → ∃ Q₁ : ℝ, 16 ≤ Q₁ ∧
      ∀ {l : ℕ} [NeZero l] {σ T : ℝ} (R : DirichletCharacter ℂ l → Finset ℂ),
        1 ≤ T → Q₁ ≤ (l : ℝ) * T → 99 / 100 ≤ σ → σ < 1 → eulerFactorHalf l ≤ E₀ →
        (∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
        (∀ χ, ∀ ρ ∈ R χ,
          let Q : ℝ := (l : ℝ) * T
          1 / 4 ≤ ‖∑ n ∈ Finset.Ioc ⌈Q ^ (1 / 20 : ℝ)⌉₊ ⌊Q ^ (81 / 100 : ℝ)⌋₊,
            inghamCoeff ⌈Q ^ (1 / 20 : ℝ)⌉₊ (Q ^ (4 / 5 : ℝ)) n * χ n * (n : ℂ) ^ (-ρ)‖) →
        ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤
          C_I * (Real.log ((l : ℝ) * T + 2)) ^ 841 * ((l : ℝ) * T) ^ ((8 / 3 : ℝ) * (1 - σ)) := by
  obtain ⟨C₀_lv, C₁_lv, hC₀_lv, hC₁_lv, hlv⟩ := exists_large_values_convexity_le
  obtain ⟨C_abs, hC_abs, habs_log⟩ := exists_log_add_two_pow_le_rpow 840 (δ :=
    3 / 100) (by norm_num)
  let C_G : ℝ := 2 * (4 * Real.exp 2) ^ 28 * (18 : ℝ) ^ 784
  let C_V : ℝ := 14 * (12 : ℝ) ^ 14
  have hCG_pos : 0 < C_G := by dsimp only [C_G]; positivity
  have hCV_pos : 0 < C_V := by dsimp only [C_V]; positivity
  let C_I : ℝ := 42 * C₁_lv * C_G * (2 : ℝ) ^ 14 * C_V ^ 2
  refine ⟨C_I, by dsimp only [C_I]; positivity, fun E₀ hE₀ ↦ ?_⟩
  let A_abs : ℝ := 2 * C₀_lv * E₀ * C_G * C_V ^ 2 * C_abs
  have hA_pos : 0 < A_abs := by dsimp only [A_abs]; positivity
  let Q₁ : ℝ := max 16 (A_abs ^ (100 / 3 : ℝ))
  refine ⟨Q₁, le_max_left _ _,
    fun {l} _ {σ T} R hT hQQ₁ hσ_lo hσ_hi hE_le hbox hsep hlarge ↦ ?_⟩
  set Q : ℝ := (l : ℝ) * T
  have hQ16 : 16 ≤ Q := (le_max_left _ _).trans hQQ₁
  have hQ1 : 1 ≤ Q := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hlog1 : 1 ≤ Real.log (Q + 2) := one_le_log_add_two hQ1
  set B : ℝ := C₁_lv * C_G * (2 : ℝ) ^ 14 * C_V ^ 2 * (Real.log (Q + 2)) ^ 840 *
    Q ^ ((8 / 3 : ℝ) * (1 - σ))
  have hdyad := dyadic_cover_pow_pigeonhole (Q := Q) (σ := σ) (B := B)
    (fun n ↦ inghamCoeff ⌈Q ^ (1 / 20 : ℝ)⌉₊ (Q ^ (4 / 5 : ℝ)) n) R hQ16 (by linarith)
    (by dsimp only [B]; positivity)
    (fun n hn ↦ norm_inghamCoeff_le_log hQ16 hn) hlarge fun N b R_sub V_k hN1 hN_lo hN_hi hVk_lo
      hsub hlarge_sub hG_bd ↦ by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hVk_pos : 0 < V_k := lt_of_lt_of_le (by positivity) hVk_lo
    have hVk_inv : V_k⁻¹ ≤ C_V * (Real.log (Q + 2)) ^ 14 := by
      have h1 := inv_anti₀ (by positivity) hVk_lo
      rwa [inv_inv] at h1
    have hVk2 : (V_k ^ 2)⁻¹ ≤ C_V ^ 2 * (Real.log (Q + 2)) ^ 28 := by
      rw [← inv_pow]
      calc (V_k⁻¹) ^ 2 ≤ (C_V * (Real.log (Q + 2)) ^ 14) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hVk_inv 2
        _ = C_V ^ 2 * (Real.log (Q + 2)) ^ 28 := by rw [mul_pow, ← pow_mul]
    set G : ℝ := ∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
    have hL840 : (Real.log (Q + 2)) ^ 812 * (Real.log (Q + 2)) ^ 28 =
        (Real.log (Q + 2)) ^ 840 := by rw [← pow_add]
    have habs : C₀_lv * eulerFactorHalf l * G * Real.sqrt (N : ℝ) * Q ^ (13 / 50 : ℝ) ≤
        V_k ^ 2 / 2 := by
      have hN_sqrt : (N : ℝ) ^ (1 - 2 * σ) * Real.sqrt (N : ℝ) ≤ Q ^ (-(32 / 100 : ℝ)) := by
        have hmul : (N : ℝ) ^ (1 - 2 * σ) * Real.sqrt (N : ℝ) = (N : ℝ) ^ (3 / 2 - 2 * σ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]; congr 1; ring
        rw [hmul]
        have hdec : (N : ℝ) ^ (3 / 2 - 2 * σ) ≤ (Q ^ (2 / 3 : ℝ)) ^ (3 / 2 - 2 * σ) := by
          rw [show (3 / 2 - 2 * σ : ℝ) = -(2 * σ - 3 / 2) by ring, Real.rpow_neg hN_pos.le,
            Real.rpow_neg (Real.rpow_nonneg hQ_pos.le _)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hQ_pos _) _)
            (Real.rpow_le_rpow (Real.rpow_nonneg hQ_pos.le _) hN_lo (by linarith))
        calc (N : ℝ) ^ (3 / 2 - 2 * σ) ≤ (Q ^ (2 / 3 : ℝ)) ^ (3 / 2 - 2 * σ) := hdec
          _ = Q ^ ((2 / 3 : ℝ) * (3 / 2 - 2 * σ)) := (Real.rpow_mul hQ_pos.le _ _).symm
          _ ≤ Q ^ (-(32 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have hA_le_Q : A_abs ≤ Q ^ (3 / 100 : ℝ) := by
        have h1 : A_abs ^ (100 / 3 : ℝ) ≤ Q := (le_max_right _ _).trans hQQ₁
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 100)
        rw [← Real.rpow_mul hA_pos.le] at h2
        norm_num at h2; exact h2
      have hQ_comb : Q ^ (3 / 100 : ℝ) * Q ^ (-(32 / 100 : ℝ)) * Q ^ (13 / 50 : ℝ) =
          Q ^ (-(3 / 100 : ℝ)) := by
        rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]; congr 1; norm_num
      have hE_nn : 0 ≤ eulerFactorHalf l := (eulerFactorHalf_pos l).le
      have hprod1 : (2 * (V_k ^ 2)⁻¹) *
          (C₀_lv * eulerFactorHalf l * G * Real.sqrt (N : ℝ) * Q ^ (13 / 50 : ℝ)) ≤ 1 := by
        calc (2 * (V_k ^ 2)⁻¹) *
              (C₀_lv * eulerFactorHalf l * G * Real.sqrt (N : ℝ) * Q ^ (13 / 50 : ℝ))
            ≤ (2 * (C_V ^ 2 * (Real.log (Q + 2)) ^ 28)) *
                (C₀_lv * E₀ * (C_G * (Real.log (Q + 2)) ^ 812 * (N : ℝ) ^ (1 - 2 * σ)) *
                  Real.sqrt (N : ℝ) * Q ^ (13 / 50 : ℝ)) := by gcongr
          _ = (2 * C₀_lv * E₀ * C_G * C_V ^ 2) *
                ((Real.log (Q + 2)) ^ 812 * (Real.log (Q + 2)) ^ 28) *
                ((N : ℝ) ^ (1 - 2 * σ) * Real.sqrt (N : ℝ)) * Q ^ (13 / 50 : ℝ) := by
              ac_rfl
          _ ≤ (2 * C₀_lv * E₀ * C_G * C_V ^ 2) * (C_abs * Q ^ (3 / 100 : ℝ)) *
                Q ^ (-(32 / 100 : ℝ)) * Q ^ (13 / 50 : ℝ) := by
              rw [hL840]; gcongr; exact habs_log Q hQ1
          _ = A_abs * (Q ^ (3 / 100 : ℝ) * Q ^ (-(32 / 100 : ℝ)) * Q ^ (13 / 50 : ℝ)) := by
              dsimp only [A_abs]; ac_rfl
          _ = A_abs * Q ^ (-(3 / 100 : ℝ)) := by rw [hQ_comb]
          _ ≤ Q ^ (3 / 100 : ℝ) * Q ^ (-(3 / 100 : ℝ)) := by gcongr
          _ = 1 := by rw [← Real.rpow_add hQ_pos]; norm_num
      have hV2_pos : 0 < V_k ^ 2 := sq_pos_of_pos hVk_pos
      have hrew : (2 * (V_k ^ 2)⁻¹) *
          (C₀_lv * eulerFactorHalf l * G * Real.sqrt (N : ℝ) * Q ^ (13 / 50 : ℝ)) =
          (C₀_lv * eulerFactorHalf l * G * Real.sqrt (N : ℝ) * Q ^ (13 / 50 : ℝ)) /
            (V_k ^ 2 / 2) := by field_simp [hV2_pos.ne']
      rw [hrew, div_le_one (by linarith)] at hprod1
      exact hprod1
    have hlv_bd := hlv b R_sub hT hN1 (by linarith) hσ_hi.le hVk_pos
      (fun χ ρ hρ ↦ let h := hbox χ ρ (hsub χ hρ); ⟨h.1, h.2.1.le, h.2.2⟩)
      (fun χ ρ₁ h₁ ρ₂ h₂ ↦ hsep χ ρ₁ (hsub χ h₁) ρ₂ (hsub χ h₂)) hlarge_sub habs
    have hN_pow : (N : ℝ) ^ (1 - 2 * σ) * (N : ℝ) = (N : ℝ) ^ (2 - 2 * σ) := by
      calc (N : ℝ) ^ (1 - 2 * σ) * (N : ℝ)
          = (N : ℝ) ^ (1 - 2 * σ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 - 2 * σ) + 1) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ (2 - 2 * σ) := by congr 1; ring
    have hN2 : (N : ℝ) ^ (2 - 2 * σ) ≤ (2 : ℝ) ^ 14 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
      have h2p : ((2 : ℝ) ^ 14) ^ (2 - 2 * σ) ≤ (2 : ℝ) ^ 14 := by
        calc ((2 : ℝ) ^ 14) ^ (2 - 2 * σ)
            ≤ ((2 : ℝ) ^ 14) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (2 : ℝ) ^ 14 := Real.rpow_one _
      calc (N : ℝ) ^ (2 - 2 * σ)
          ≤ ((2 : ℝ) ^ 14 * Q ^ (4 / 3 : ℝ)) ^ (2 - 2 * σ) :=
            Real.rpow_le_rpow hN_pos.le hN_hi (by linarith)
        _ = ((2 : ℝ) ^ 14) ^ (2 - 2 * σ) * (Q ^ (4 / 3 : ℝ)) ^ (2 - 2 * σ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ 14) ^ (2 - 2 * σ) * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
            rw [← Real.rpow_mul hQ_pos.le]; congr 2; ring
        _ ≤ (2 : ℝ) ^ 14 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by gcongr
    calc ∑ χ : DirichletCharacter ℂ l, ((R_sub χ).card : ℝ)
        ≤ C₁_lv * (G * (N : ℝ) / V_k ^ 2) := hlv_bd
      _ = C₁_lv * (G * (N : ℝ) * (V_k ^ 2)⁻¹) := by rw [div_eq_mul_inv]
      _ ≤ C₁_lv * ((C_G * (Real.log (Q + 2)) ^ 812 * (N : ℝ) ^ (1 - 2 * σ)) * (N : ℝ) *
            (C_V ^ 2 * (Real.log (Q + 2)) ^ 28)) := by gcongr
      _ = C₁_lv * C_G * C_V ^ 2 * ((Real.log (Q + 2)) ^ 812 * (Real.log (Q + 2)) ^ 28) *
            ((N : ℝ) ^ (1 - 2 * σ) * (N : ℝ)) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
      _ ≤ C₁_lv * C_G * C_V ^ 2 * (Real.log (Q + 2)) ^ 840 *
            ((2 : ℝ) ^ 14 * Q ^ ((8 / 3 : ℝ) * (1 - σ))) := by
          rw [hL840, hN_pow]; gcongr
      _ = B := by dsimp only [B]; simp only [mul_assoc, mul_left_comm, mul_comm]
  have hL841 : Real.log (Q + 2) * (Real.log (Q + 2)) ^ 840 = (Real.log (Q + 2)) ^ 841 := by
    rw [← pow_succ']
  calc ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ)
      ≤ 42 * Real.log (Q + 2) * B := hdyad
    _ = C_I * (Real.log (Q + 2) * (Real.log (Q + 2)) ^ 840) * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
        dsimp only [B, C_I]; simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = C_I * (Real.log (Q + 2)) ^ 841 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by rw [hL841]

/-! ### Section 5: Unit-bucket reduction and high-sigma zero-density theorems -/

private lemma exists_sum_zeroDensityOrder_floor_bucket_le :
    ∃ C_u > (0 : ℝ),
      ∀ {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) {σ T : ℝ} {S : Finset ℂ} (k : ℤ),
        0 < σ → 1 ≤ T →
        (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ ⌊ρ.im⌋ = k) →
        S.Nonempty →
        ((∑ ρ ∈ S, zeroDensityOrder χ ρ : ℕ) : ℝ) ≤ C_u * Real.log ((l : ℝ) * (T + 4)) := by
  obtain ⟨C_dir, hC_dir, hdir⟩ := exists_dirichletZeroCount_unit_band_le
  obtain ⟨C_ζ, hC_ζ, hζ⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨max (2 * C_dir) C_ζ, by positivity, fun {l} _ χ {σ T S} k hσ hT hS_cond ⟨ρ₀, hρ₀⟩ ↦ ?_⟩
  obtain ⟨_, _, _, hρ₀_im, hρ₀_k⟩ := hS_cond ρ₀ hρ₀
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (NeZero.pos l)
  have hk_abs : |(k : ℝ)| ≤ T + 1 := by
    have h1 := abs_le.mp hρ₀_im
    have hlo : (k : ℝ) ≤ ρ₀.im := hρ₀_k ▸ Int.floor_le ρ₀.im
    have hhi : ρ₀.im < (k : ℝ) + 1 := hρ₀_k ▸ Int.lt_floor_add_one ρ₀.im
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlog_ge : Real.log 2 ≤ Real.log ((l : ℝ) * (T + 4)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hlog_nn : 0 ≤ Real.log ((l : ℝ) * (T + 4)) := (Real.log_pos one_lt_two).le.trans hlog_ge
  by_cases hχ : χ = 1
  · subst hχ
    have hsub : S ⊆ RiemannZeta.zetaZerosInClosedBall
        ((2 : ℂ) + (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I) 4 := by
      intro ρ hρ
      obtain ⟨hL, hre_lo, hre_hi, _, hρ_k⟩ := hS_cond ρ hρ
      have h0 : 0 < ρ.re := hσ.trans_le hre_lo
      have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hre_hi
      have hζ_zero : riemannZeta ρ = 0 := by
        rw [← changeLevel_one (one_dvd l)] at hL
        rw [← LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))]
        exact (LFunction_changeLevel_eq_zero_iff (1 : DirichletCharacter ℂ 1) (one_dvd l)
          h0.ne' (.inr hρ1)).mp hL
      refine RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨?_, (RiemannZeta.riemannZeta₁_eq_zero_iff
        hρ1).mpr hζ_zero⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hk_lo : (k : ℝ) ≤ ρ.im := hρ_k ▸ Int.floor_le ρ.im
      have hk_hi : ρ.im < (k : ℝ) + 1 := hρ_k ▸ Int.lt_floor_add_one ρ.im
      have hre : |(ρ - ((2 : ℂ) + (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I)).re| ≤ 2 := by
        simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have him : |(ρ - ((2 : ℂ) + (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I)).im| ≤ 1 := by
        simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
          mul_one, zero_add, add_zero]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    have hsum_eq : ∑ ρ ∈ S, zeroDensityOrder (1 : DirichletCharacter ℂ l) ρ =
        ∑ ρ ∈ S, RiemannZeta.zetaZeroOrder ρ :=
      Finset.sum_congr rfl fun ρ hρ ↦ by
        obtain ⟨_, hre_lo, hre_hi, _, _⟩ := hS_cond ρ hρ
        exact zeroDensityOrder_one_eq_zetaZeroOrder l (hσ.trans_le hre_lo) hre_hi
    have harg_le : |(k : ℝ) + 1 / 2| + 2 ≤ (l : ℝ) * (T + 4) := by
      have h1 : |(k : ℝ) + 1 / 2| ≤ |(k : ℝ)| + 1 / 2 := (abs_add_le _ _).trans (by norm_num)
      nlinarith
    calc ((∑ ρ ∈ S, zeroDensityOrder (1 : DirichletCharacter ℂ l) ρ : ℕ) : ℝ)
        ≤ C_ζ * Real.log (|(k : ℝ) + 1 / 2| + 2) := by
          rw [hsum_eq]
          exact (Nat.cast_le.mpr (Finset.sum_le_sum_of_subset hsub)).trans (hζ ((k : ℝ) + 1 / 2))
      _ ≤ C_ζ * Real.log ((l : ℝ) * (T + 4)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) harg_le) hC_ζ.le
      _ ≤ max (2 * C_dir) C_ζ * Real.log ((l : ℝ) * (T + 4)) := by gcongr; exact le_max_right _ _
  · let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    set q₀ : ℕ := χ.conductor
    set χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
    have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ hχ <| by
      rw [← χ.changeLevel_primitiveCharacter]
      exact (changeLevel_eq_one_iff χ.conductor_dvd_level).mpr h1
    have hq₀_le : (q₀ : ℝ) ≤ (l : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos l) χ.conductor_dvd_level)
    have hsub : S ⊆ dirichletZeroFinset χ₀ ((k : ℝ) - 1) ((k : ℝ) + 1) := by
      intro ρ hρ
      obtain ⟨hL, hre_lo, hre_hi, _, hρ_k⟩ := hS_cond ρ hρ
      have h0 : 0 < ρ.re := hσ.trans_le hre_lo
      have hL₀ : χ₀.LFunction ρ = 0 := by
        rw [← χ.changeLevel_primitiveCharacter] at hL
        exact (LFunction_changeLevel_eq_zero_iff χ₀ χ.conductor_dvd_level h0.ne'
          (.inl hχ₀_ne)).mp hL
      have hk_lo : (k : ℝ) ≤ ρ.im := hρ_k ▸ Int.floor_le ρ.im
      have hk_hi : ρ.im < (k : ℝ) + 1 := hρ_k ▸ Int.lt_floor_add_one ρ.im
      exact (mem_dirichletZeroFinset hχ₀_ne).mpr ⟨hL₀, h0, hre_hi, by linarith, by linarith⟩
    have hsum_eq : ∑ ρ ∈ S, zeroDensityOrder χ ρ = ∑ ρ ∈ S, dirichletZeroOrder χ₀ ρ :=
      Finset.sum_congr rfl fun ρ hρ ↦ by
        have h0 : 0 < ρ.re := hσ.trans_le (hS_cond ρ hρ).2.1
        rw [← χ.changeLevel_primitiveCharacter, zeroDensityOrder_changeLevel _ _ h0,
          zeroDensityOrder_of_ne_one hχ₀_ne ρ]
    have hlog_bd : Real.log ((q₀ : ℝ) * (|(k : ℝ)| + 4)) ≤ 2 * Real.log ((l : ℝ) * (T + 4)) := by
      have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₀)
      have hmul : (q₀ : ℝ) * (|(k : ℝ)| + 4) ≤ 2 * ((l : ℝ) * (T + 4)) := by
        calc (q₀ : ℝ) * (|(k : ℝ)| + 4) ≤ (l : ℝ) * (2 * (T + 4)) :=
              mul_le_mul hq₀_le (by linarith) (by positivity) (by positivity)
          _ = 2 * ((l : ℝ) * (T + 4)) := by ring
      calc Real.log ((q₀ : ℝ) * (|(k : ℝ)| + 4))
          ≤ Real.log (2 * ((l : ℝ) * (T + 4))) := Real.log_le_log (by positivity) hmul
        _ = Real.log 2 + Real.log ((l : ℝ) * (T + 4)) :=
            Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log ((l : ℝ) * (T + 4)) := by linarith
    have hcnt : ((∑ ρ ∈ S, zeroDensityOrder χ ρ : ℕ) : ℝ) ≤
        C_dir * Real.log ((q₀ : ℝ) * (|(k : ℝ)| + 4)) := by
      rw [hsum_eq]
      exact (Nat.cast_le.mpr ((Finset.sum_le_sum_of_subset hsub).trans_eq
        (dirichletZeroCount_def χ₀ _ _).symm)).trans
        (hdir χ₀ χ.primitiveCharacter_isPrimitive hχ₀_ne (k : ℝ))
    calc ((∑ ρ ∈ S, zeroDensityOrder χ ρ : ℕ) : ℝ)
        ≤ C_dir * Real.log ((q₀ : ℝ) * (|(k : ℝ)| + 4)) := hcnt
      _ ≤ C_dir * (2 * Real.log ((l : ℝ) * (T + 4))) := by gcongr
      _ = (2 * C_dir) * Real.log ((l : ℝ) * (T + 4)) := by ring
      _ ≤ max (2 * C_dir) C_ζ * Real.log ((l : ℝ) * (T + 4)) := by gcongr; exact le_max_left _ _

private lemma exists_zeroDensitySum_reduction :
    ∃ C_low C_buck : ℝ, 0 < C_low ∧ 0 < C_buck ∧
      ∀ {l : ℕ} [NeZero l] {σ T B : ℝ},
        0 < σ → σ < 1 → 1 ≤ T → 0 ≤ B →
        (∀ R : DirichletCharacter ℂ l → Finset ℂ,
          (∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0 ∧
            (χ ≠ 1 ∨ 2 * Real.log (2 * ((l : ℝ) * T)) + 4 ≤ |ρ.im|)) →
          (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
          ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤ B) →
        zeroDensitySum l σ T ≤
          C_low * (Real.log ((l : ℝ) * T + 2)) ^ 2 +
            C_buck * Real.log ((l : ℝ) * T + 2) * B := by
  classical
  obtain ⟨C_u, hC_u, hu_bd⟩ := exists_sum_zeroDensityOrder_floor_bucket_le
  obtain ⟨C_one, hC_one, hone_bd⟩ := exists_zeroDensityCount_le_log
  refine ⟨108 * C_one, 6 * C_u, by positivity, by positivity,
    fun {l} _ {σ T B} hσ_pos _ hT hB hsep_bd ↦ ?_⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (NeZero.pos l)
  set Q : ℝ := (l : ℝ) * T
  have hQ1 : 1 ≤ Q := by dsimp only [Q]; nlinarith
  have hlog1 : 1 ≤ Real.log (Q + 2) := one_le_log_add_two hQ1
  let L₀ : ℝ := 2 * Real.log (2 * Q) + 4
  have hL₀_nn : 0 ≤ L₀ := by dsimp only [L₀]; linarith [Real.log_nonneg (by linarith : 1 ≤ 2 * Q)]
  have hlow : (zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ : ℝ) ≤
      108 * C_one * (Real.log (Q + 2)) ^ 2 := by
    have hchg := zeroDensityCount_changeLevel (one_dvd l) (1 : DirichletCharacter ℂ 1) σ L₀
    rw [changeLevel_one] at hchg
    have h1 := hone_bd (1 : DirichletCharacter ℂ 1) σ L₀ hσ_pos hL₀_nn
    rw [← hchg] at h1
    have hlog2 := log_two_mul_le_two_mul_log_add_two hQ1
    have hL₀1 : L₀ + 1 ≤ 9 * Real.log (Q + 2) := by dsimp only [L₀]; linarith
    have hL₀4 : Real.log (((1 : ℕ) : ℝ) * (L₀ + 4)) ≤ 12 * Real.log (Q + 2) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < ((1 : ℕ) : ℝ) * (L₀ + 4))
      simp only [Nat.cast_one, one_mul] at this ⊢; dsimp only [L₀] at this ⊢; linarith
    have hlog4_nn : 0 ≤ Real.log (((1 : ℕ) : ℝ) * (L₀ + 4)) :=
      Real.log_nonneg (by simp only [Nat.cast_one, one_mul]; linarith)
    calc (zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ : ℝ)
        ≤ C_one * (L₀ + 1) * Real.log (((1 : ℕ) : ℝ) * (L₀ + 4)) := h1
      _ ≤ C_one * (9 * Real.log (Q + 2)) * (12 * Real.log (Q + 2)) := by gcongr
      _ = 108 * C_one * (Real.log (Q + 2)) ^ 2 := by ring
  let S : DirichletCharacter ℂ l → Finset ℂ := fun χ ↦
    (zeroDensityFinset χ σ T).filter fun ρ ↦ χ ≠ 1 ∨ L₀ ≤ |ρ.im|
  have hsum_split : zeroDensitySum l σ T ≤
      (zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ : ℝ) +
        ∑ χ : DirichletCharacter ℂ l, ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ) := by
    have h_each : ∀ χ : DirichletCharacter ℂ l,
        (zeroDensityCount χ σ T : ℝ) ≤
          (if χ = 1 then (zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ : ℝ) else 0) +
            ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ) := fun χ ↦ by
      by_cases hχ : χ = 1
      · subst hχ; simp only [↓reduceIte]
        have hsub : zeroDensityFinset (1 : DirichletCharacter ℂ l) σ T ⊆
            zeroDensityFinset (1 : DirichletCharacter ℂ l) σ L₀ ∪ S 1 := fun ρ hρ ↦ by
          by_cases him : L₀ ≤ |ρ.im|
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, Or.inr him⟩)
          · obtain ⟨hL, h0, h1, hre, _⟩ := mem_zeroDensityFinset.mp hρ
            exact Finset.mem_union_left _
              (mem_zeroDensityFinset.mpr ⟨hL, h0, h1, hre, (not_le.mp him).le⟩)
        have hnat : zeroDensityCount (1 : DirichletCharacter ℂ l) σ T ≤
            zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ +
              ∑ ρ ∈ S 1, zeroDensityOrder (1 : DirichletCharacter ℂ l) ρ := by
          rw [zeroDensityCount_def, zeroDensityCount_def]
          have h1 := Finset.sum_le_sum_of_subset
            (f := zeroDensityOrder (1 : DirichletCharacter ℂ l)) hsub
          have h2 := Finset.sum_union_inter
            (s₁ := zeroDensityFinset (1 : DirichletCharacter ℂ l) σ L₀)
            (s₂ := S 1) (f := zeroDensityOrder (1 : DirichletCharacter ℂ l))
          omega
        exact_mod_cast hnat
      · simp only [hχ, ↓reduceIte, zero_add]
        rw [zeroDensityCount_def, show S χ = zeroDensityFinset χ σ T by ext ρ; simp [S, hχ]]
    calc zeroDensitySum l σ T = ∑ χ, (zeroDensityCount χ σ T : ℝ) := zeroDensitySum_def l σ T
      _ ≤ ∑ χ, ((if χ = 1 then (zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ : ℝ) else 0) +
            ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ)) := Finset.sum_le_sum fun χ _ ↦ h_each χ
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
  let Kset : DirichletCharacter ℂ l → Finset ℤ := fun χ ↦ (S χ).image fun ρ ↦ ⌊ρ.im⌋
  let Bkt : DirichletCharacter ℂ l → ℤ → Finset ℂ := fun χ k ↦ (S χ).filter fun ρ ↦ ⌊ρ.im⌋ = k
  let rep : DirichletCharacter ℂ l → ℤ → ℂ :=
    fun χ k ↦ if h : (Bkt χ k).Nonempty then h.choose else 0
  have hrep_mem : ∀ χ k, k ∈ Kset χ → rep χ k ∈ Bkt χ k := fun χ k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨ρ, hρ, hρ_eq⟩
    have hne : (Bkt χ k).Nonempty := ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hρ_eq⟩⟩
    dsimp only [rep]; split_ifs; exact hne.choose_spec
  let R_mod : ℤ → DirichletCharacter ℂ l → Finset ℂ := fun r χ ↦
    ((Kset χ).filter fun k ↦ k % 3 = r).image (rep χ)
  have hS_part : ∀ χ : DirichletCharacter ℂ l,
      ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ) ≤
        C_u * Real.log ((l : ℝ) * (T + 4)) *
          ∑ r ∈ ({0, 1, 2} : Finset ℤ), ((R_mod r χ).card : ℝ) := fun χ ↦ by
    have hdisj_k : (Kset χ : Set ℤ).PairwiseDisjoint (Bkt χ) := fun _ _ _ _ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro ρ h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hbiU_k : (Kset χ).biUnion (Bkt χ) = S χ := by
      ext ρ; simp only [Kset, Bkt, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨⌊ρ.im⌋, ⟨ρ, h, rfl⟩, h, rfl⟩⟩
    have hK_part : Kset χ = ({0, 1, 2} : Finset ℤ).biUnion fun r ↦
        (Kset χ).filter fun k ↦ k % 3 = r := by
      ext k; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter]
      exact ⟨fun hk ↦ ⟨k % 3, (by
          have := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3)
          omega), hk, rfl⟩,
        fun ⟨_, _, hk, _⟩ ↦ hk⟩
    have hdisj_r : (({0, 1, 2} : Finset ℤ) : Set ℤ).PairwiseDisjoint
        fun r ↦ (Kset χ).filter fun k ↦ k % 3 = r := fun _ _ _ _ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro k h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard_eq : ∀ r : ℤ,
        ((R_mod r χ).card : ℝ) = (((Kset χ).filter fun k ↦ k % 3 = r).card : ℝ) := fun r ↦ by
      have hinj : Set.InjOn (rep χ) ↑((Kset χ).filter fun k ↦ k % 3 = r) :=
        fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have h1 := hrep_mem χ k₁ (Finset.mem_filter.mp hk₁).1
        have h2 := hrep_mem χ k₂ (Finset.mem_filter.mp hk₂).1
        rw [heq] at h1; exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      dsimp only [R_mod]; rw [Finset.card_image_of_injOn hinj]
    have hbucket : ∀ k ∈ Kset χ,
        ((∑ ρ ∈ Bkt χ k, zeroDensityOrder χ ρ : ℕ) : ℝ) ≤ C_u * Real.log ((l : ℝ) * (T + 4)) := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨ρ₀, hρ₀, hρ₀_k⟩
      refine hu_bd χ k hσ_pos hT (fun ρ hρ ↦ ?_) ⟨ρ₀, Finset.mem_filter.mpr ⟨hρ₀, hρ₀_k⟩⟩
      rcases Finset.mem_filter.mp hρ with ⟨hρS, hρk⟩
      obtain ⟨hL, _, h1, hre, him⟩ := mem_zeroDensityFinset.mp (Finset.mem_filter.mp hρS).1
      exact ⟨hL, hre, h1, him, hρk⟩
    calc ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ)
        = ∑ k ∈ Kset χ, ((∑ ρ ∈ Bkt χ k, zeroDensityOrder χ ρ : ℕ) : ℝ) := by
          rw [← hbiU_k, Finset.sum_biUnion hdisj_k, Nat.cast_sum]
      _ ≤ ∑ _k ∈ Kset χ, (C_u * Real.log ((l : ℝ) * (T + 4))) := Finset.sum_le_sum hbucket
      _ = C_u * Real.log ((l : ℝ) * (T + 4)) * ((Kset χ).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = C_u * Real.log ((l : ℝ) * (T + 4)) *
            ∑ r ∈ ({0, 1, 2} : Finset ℤ), ((R_mod r χ).card : ℝ) := by
          congr 1; conv_lhs => rw [hK_part, Finset.card_biUnion hdisj_r, Nat.cast_sum]
          exact Finset.sum_congr rfl fun r _ ↦ (hcard_eq r).symm
  have hR_mod : ∀ r ∈ ({0, 1, 2} : Finset ℤ),
      ∑ χ : DirichletCharacter ℂ l, ((R_mod r χ).card : ℝ) ≤ B := fun r _ ↦ by
    refine hsep_bd (R_mod r) (fun χ ρ hρ ↦ ?_) (fun χ ρ₁ hρ₁ ρ₂ hρ₂ hne ↦ ?_)
    · rcases Finset.mem_image.mp hρ with ⟨k, hk_f, rfl⟩
      have hρS := (Finset.mem_filter.mp (hrep_mem χ k (Finset.mem_filter.mp hk_f).1)).1
      obtain ⟨hρF, hcond⟩ := Finset.mem_filter.mp hρS
      obtain ⟨hL, _, h1, hre, him⟩ := mem_zeroDensityFinset.mp hρF
      exact ⟨hre, h1, him, hL, hcond⟩
    · rcases Finset.mem_image.mp hρ₁ with ⟨k₁, hk₁_f, rfl⟩
      rcases Finset.mem_image.mp hρ₂ with ⟨k₂, hk₂_f, rfl⟩
      have hne_k : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
      have hk₁_r : k₁ % 3 = r := (Finset.mem_filter.mp hk₁_f).2
      have hk₂_r : k₂ % 3 = r := (Finset.mem_filter.mp hk₂_f).2
      have hfl₁ : ⌊(rep χ k₁).im⌋ = k₁ :=
        (Finset.mem_filter.mp (hrep_mem χ k₁ (Finset.mem_filter.mp hk₁_f).1)).2
      have hfl₂ : ⌊(rep χ k₂).im⌋ = k₂ :=
        (Finset.mem_filter.mp (hrep_mem χ k₂ (Finset.mem_filter.mp hk₂_f).1)).2
      have hlo₁ : (k₁ : ℝ) ≤ (rep χ k₁).im := by
        simpa only [hfl₁] using Int.floor_le (rep χ k₁).im
      have hhi₁ : (rep χ k₁).im < (k₁ : ℝ) + 1 := by
        simpa only [hfl₁] using Int.lt_floor_add_one (rep χ k₁).im
      have hlo₂ : (k₂ : ℝ) ≤ (rep χ k₂).im := by
        simpa only [hfl₂] using Int.floor_le (rep χ k₂).im
      have hhi₂ : (rep χ k₂).im < (k₂ : ℝ) + 1 := by
        simpa only [hfl₂] using Int.lt_floor_add_one (rep χ k₂).im
      rcases (show k₁ + 3 ≤ k₂ ∨ k₂ + 3 ≤ k₁ by omega) with h | h
      · refine le_abs.mpr (Or.inr ?_)
        have : (k₁ : ℝ) + 3 ≤ (k₂ : ℝ) := by exact_mod_cast h
        linarith
      · refine le_abs.mpr (Or.inl ?_)
        have : (k₂ : ℝ) + 3 ≤ (k₁ : ℝ) := by exact_mod_cast h
        linarith
  have hlog_nn : 0 ≤ Real.log ((l : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
  have hmain : ∑ χ : DirichletCharacter ℂ l, ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ) ≤
      6 * C_u * Real.log (Q + 2) * B := by
    calc ∑ χ, ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ)
        ≤ ∑ χ, C_u * Real.log ((l : ℝ) * (T + 4)) *
            ∑ r ∈ ({0, 1, 2} : Finset ℤ), ((R_mod r χ).card : ℝ) :=
          Finset.sum_le_sum fun χ _ ↦ hS_part χ
      _ = C_u * Real.log ((l : ℝ) * (T + 4)) *
            ∑ r ∈ ({0, 1, 2} : Finset ℤ), ∑ χ, ((R_mod r χ).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ C_u * Real.log ((l : ℝ) * (T + 4)) * ∑ _r ∈ ({0, 1, 2} : Finset ℤ), B := by
          gcongr with r hr; exact hR_mod r hr
      _ = 3 * C_u * Real.log ((l : ℝ) * (T + 4)) * B := by
          rw [Finset.sum_const, show ({0, 1, 2} : Finset ℤ).card = 3 by decide, nsmul_eq_mul]; ring
      _ ≤ 3 * C_u * (2 * Real.log (Q + 2)) * B := by
          gcongr; exact log_mul_add_four_le_two_mul_log_add_two hT
      _ = 6 * C_u * Real.log (Q + 2) * B := by ring
  exact hsum_split.trans (add_le_add hlow hmain)

/-- **Fixed-modulus fourth-moment high-$\sigma$ zero-density estimate** for Dirichlet $L$-functions:
for every $\varepsilon > 0$, there exists $C > 0$ such that for all $l \ge 1$,
$7 / 8 \le \sigma \le 1$, and $T \ge 1$,
$\sum_{\chi \bmod l} N(\sigma, T, \chi) \le C (l T)^{\frac{8}{3}(1 - \sigma) + \varepsilon}$. -/
theorem exists_zeroDensitySum_fourthMoment_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (l : ℕ) [NeZero l] (σ T : ℝ),
      7 / 8 ≤ σ → σ ≤ 1 → 1 ≤ T →
        zeroDensitySum l σ T ≤ C * ((l : ℝ) * T) ^ ((8 / 3 : ℝ) * (1 - σ) + ε) := by
  classical
  obtain ⟨A₀, B₀, Q₀, hA₀, hB₀, hQ₀, hdich⟩ := highSigma_zero_dichotomy
  obtain ⟨C_II, hC_II, hII_bd⟩ := exists_typeII_one_separated_bound A₀ B₀ hA₀ hB₀
  obtain ⟨C_I, hC_I, hI_bd⟩ := exists_typeI_fourthMoment_bound hε
  obtain ⟨C_low, C_buck, hC_low, hC_buck, hred⟩ := exists_zeroDensitySum_reduction
  obtain ⟨C_log, hC_log, hlog_bd⟩ := exists_zeroDensitySum_le_log
  obtain ⟨C_L2, hC_L2, hL2⟩ := exists_log_add_two_pow_le_rpow 2 (δ := ε) hε
  obtain ⟨C_L1, hC_L1, hL1⟩ := exists_log_add_two_pow_le_rpow 1 (δ := ε / 2) (by linarith)
  set C_small : ℝ := C_log * Q₀ * Real.log (5 * Q₀)
  set C_main : ℝ := C_low * C_L2 + C_buck * C_L1 * (C_I + C_II)
  have hlog5Q : 0 < Real.log (5 * Q₀) := Real.log_pos (by linarith)
  refine ⟨C_small + C_main, by positivity, fun l _ σ T hσ_lo hσ_hi hT ↦ ?_⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (NeZero.pos l)
  set Q : ℝ := (l : ℝ) * T
  have hQ1 : 1 ≤ Q := by dsimp only [Q]; nlinarith
  have hexp_nn : 0 ≤ (8 / 3 : ℝ) * (1 - σ) + ε := by linarith
  rcases eq_or_lt_of_le hσ_hi with rfl | hσ_lt
  · rw [zeroDensitySum_one_eq_zero]; positivity
  by_cases hQ_small : Q < Q₀
  · have hsum := hlog_bd l σ T (by linarith) hT
    have h5Q : (l : ℝ) * (T + 4) ≤ 5 * Q₀ := by dsimp only [Q] at hQ_small; nlinarith
    have hlog_nn : 0 ≤ Real.log ((l : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
    calc zeroDensitySum l σ T ≤ C_log * (l : ℝ) * T * Real.log ((l : ℝ) * (T + 4)) := hsum
      _ = C_log * Q * Real.log ((l : ℝ) * (T + 4)) := by dsimp only [Q]; ring
      _ ≤ C_log * Q₀ * Real.log (5 * Q₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ_small.le hC_log.le)
            (Real.log_le_log (by positivity) h5Q) hlog_nn (by positivity)
      _ = C_small * 1 := by dsimp only [C_small]; ring
      _ ≤ C_small * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hQ1 hexp_nn) (by positivity)
      _ ≤ (C_small + C_main) * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε) := by
          gcongr; exact le_add_of_nonneg_right (by positivity)
  have hQQ₀ : Q₀ ≤ Q := le_of_not_gt hQ_small
  have hQ16 : 16 ≤ Q := hQ₀.trans hQQ₀
  set B_sep : ℝ := (C_I + C_II) * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2)
  have hsep : ∀ R : DirichletCharacter ℂ l → Finset ℂ,
      (∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0 ∧
        (χ ≠ 1 ∨ 2 * Real.log (2 * Q) + 4 ≤ |ρ.im|)) →
      (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤ B_sep := by
    intro R hR_cond hR_sep
    set R₁ : DirichletCharacter ℂ l → Finset ℂ := fun χ ↦
      (R χ).filter fun ρ ↦ 1 / 4 ≤ ‖∑ n ∈ Finset.Ioc ⌈Q ^ (1 / 20 : ℝ)⌉₊ ⌊Q ^ (81 / 100 : ℝ)⌋₊,
        inghamCoeff ⌈Q ^ (1 / 20 : ℝ)⌉₊ (Q ^ (4 / 5 : ℝ)) n * χ n * (n : ℂ) ^ (-ρ)‖
    set R₂ : DirichletCharacter ℂ l → Finset ℂ := fun χ ↦ (R χ).filter fun ρ ↦ ρ ∉ R₁ χ
    have hsplit : ∑ χ, ((R χ).card : ℝ) ≤ ∑ χ, ((R₁ χ).card : ℝ) + ∑ χ, ((R₂ χ).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun χ _ ↦ ?_
      have hsub : R χ ⊆ R₁ χ ∪ R₂ χ := fun ρ hρ ↦ by
        by_cases h1 : ρ ∈ R₁ χ
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, h1⟩)
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 : ∑ χ, ((R₁ χ).card : ℝ) ≤ C_I * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2) :=
      hI_bd R₁ hT hQ16 hσ_lo hσ_lt
        (fun χ ρ hρ ↦ let h := hR_cond χ ρ (Finset.mem_filter.mp hρ).1; ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun χ ρ₁ h₁ ρ₂ h₂ ↦ hR_sep χ ρ₁ (Finset.mem_filter.mp h₁).1 ρ₂
          (Finset.mem_filter.mp h₂).1)
        (fun χ ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
    have h2 : ∑ χ, ((R₂ χ).card : ℝ) ≤ C_II :=
      hII_bd R₂ hT hσ_lo hσ_lt
        (fun χ ρ hρ ↦ (hR_cond χ ρ (Finset.mem_filter.mp hρ).1).2.2.1)
        (fun χ ρ₁ h₁ ρ₂ h₂ ↦ hR_sep χ ρ₁ (Finset.mem_filter.mp h₁).1 ρ₂
          (Finset.mem_filter.mp h₂).1)
        fun χ ρ hρ ↦ by
          obtain ⟨hρR, hnot1⟩ := Finset.mem_filter.mp hρ
          obtain ⟨hre1, hre2, him, hL, hcond⟩ := hR_cond χ ρ hρR
          exact (hdich χ hT hQQ₀ hσ_lo hre1 hre2 him hL hcond).resolve_left fun h ↦
            hnot1 (Finset.mem_filter.mpr ⟨hρR, h⟩)
    have hQge1 : 1 ≤ Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2) := Real.one_le_rpow hQ1 (by linarith)
    calc ∑ χ, ((R χ).card : ℝ) ≤ ∑ χ, ((R₁ χ).card : ℝ) + ∑ χ, ((R₂ χ).card : ℝ) := hsplit
      _ ≤ C_I * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2) + C_II * 1 := by linarith
      _ ≤ C_I * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2) +
            C_II * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2) := by gcongr
      _ = B_sep := by dsimp only [B_sep]; ring
  have hQε : Q ^ ε ≤ Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hQprod : Q ^ (ε / 2) * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2) =
      Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have hL1' : Real.log (Q + 2) ≤ C_L1 * Q ^ (ε / 2) := by simpa only [pow_one] using hL1 Q hQ1
  calc zeroDensitySum l σ T
      ≤ C_low * (Real.log (Q + 2)) ^ 2 + C_buck * Real.log (Q + 2) * B_sep :=
        hred (by linarith) hσ_lt hT (by dsimp only [B_sep]; positivity) hsep
    _ ≤ C_low * (C_L2 * Q ^ ε) + C_buck * (C_L1 * Q ^ (ε / 2)) * B_sep := by
        gcongr; exact hL2 Q hQ1
    _ ≤ C_low * (C_L2 * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε)) +
          C_buck * C_L1 * (C_I + C_II) * (Q ^ (ε / 2) * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2)) := by
        dsimp only [B_sep]; refine add_le_add (by gcongr) (le_of_eq (by ring))
    _ = C_main * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε) := by rw [hQprod]; dsimp only [C_main]; ring
    _ ≤ (C_small + C_main) * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε) := by
        gcongr; exact le_add_of_nonneg_left (by positivity)

/-- **Fixed-modulus convexity-absorption high-$\sigma$ zero-density estimate** ($\varepsilon$-free)
for Dirichlet $L$-functions: there exists an absolute exponent $B_0 \in \mathbb{N}$ such that for
every $E_0 \ge 1$ there exists $C > 0$ with
$\sum_{\chi \bmod l} N(\sigma, T, \chi) \le C (\log(l T + 2))^{B_0} (l T)^{\frac{8}{3}(1 - \sigma)}$
for all $l \ge 1$, $99 / 100 \le \sigma \le 1$, $T \ge 1$, and `eulerFactorHalf l ≤ E₀`. -/
theorem exists_zeroDensitySum_convexity_le :
    ∃ B₀ : ℕ, ∀ E₀ : ℝ, 1 ≤ E₀ → ∃ C > (0 : ℝ), ∀ (l : ℕ) [NeZero l] (σ T : ℝ),
      99 / 100 ≤ σ → σ ≤ 1 → 1 ≤ T → eulerFactorHalf l ≤ E₀ →
        zeroDensitySum l σ T ≤
          C * (Real.log ((l : ℝ) * T + 2)) ^ B₀ * ((l : ℝ) * T) ^ ((8 / 3 : ℝ) * (1 - σ)) := by
  classical
  obtain ⟨A₀, B₀_s, Q₀, hA₀, hB₀, hQ₀, hdich⟩ := highSigma_zero_dichotomy
  obtain ⟨C_II, hC_II, hII_bd⟩ := exists_typeII_one_separated_bound A₀ B₀_s hA₀ hB₀
  obtain ⟨C_I, hC_I, hI_bd⟩ := exists_typeI_convexity_bound
  obtain ⟨C_low, C_buck, hC_low, hC_buck, hred⟩ := exists_zeroDensitySum_reduction
  obtain ⟨C_log, hC_log, hlog_bd⟩ := exists_zeroDensitySum_le_log
  refine ⟨842, fun E₀ hE₀ ↦ ?_⟩
  obtain ⟨Q₁, hQ₁16, hI_E⟩ := hI_bd E₀ hE₀
  set Q_th : ℝ := max Q₀ Q₁
  have hQ_th16 : 16 ≤ Q_th := hQ₀.trans (le_max_left Q₀ Q₁)
  set C_small : ℝ := C_log * Q_th * Real.log (5 * Q_th)
  set C_main : ℝ := C_low + C_buck * (C_I + C_II)
  have hlog5Q : 0 < Real.log (5 * Q_th) := Real.log_pos (by linarith)
  refine ⟨C_small + C_main, by positivity, fun l _ σ T hσ_lo hσ_hi hT hE_le ↦ ?_⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (NeZero.pos l)
  set Q : ℝ := (l : ℝ) * T
  have hQ1 : 1 ≤ Q := by dsimp only [Q]; nlinarith
  have hlog1 : 1 ≤ Real.log (Q + 2) := one_le_log_add_two hQ1
  have hQpow_ge1 : 1 ≤ Q ^ ((8 / 3 : ℝ) * (1 - σ)) := Real.one_le_rpow hQ1 (by linarith)
  have hL842_ge1 : 1 ≤ (Real.log (Q + 2)) ^ 842 := one_le_pow₀ hlog1
  rcases eq_or_lt_of_le hσ_hi with rfl | hσ_lt
  · rw [zeroDensitySum_one_eq_zero]; positivity
  by_cases hQ_small : Q < Q_th
  · have hsum := hlog_bd l σ T (by linarith) hT
    have h5Q : (l : ℝ) * (T + 4) ≤ 5 * Q_th := by dsimp only [Q] at hQ_small; nlinarith
    have hlog_nn : 0 ≤ Real.log ((l : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
    have hprod_ge1 : 1 ≤ (Real.log (Q + 2)) ^ 842 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by nlinarith
    calc zeroDensitySum l σ T ≤ C_log * (l : ℝ) * T * Real.log ((l : ℝ) * (T + 4)) := hsum
      _ = C_log * Q * Real.log ((l : ℝ) * (T + 4)) := by dsimp only [Q]; ring
      _ ≤ C_log * Q_th * Real.log (5 * Q_th) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ_small.le hC_log.le)
            (Real.log_le_log (by positivity) h5Q) hlog_nn (by positivity)
      _ = C_small * 1 := by dsimp only [C_small]; ring
      _ ≤ C_small * ((Real.log (Q + 2)) ^ 842 * Q ^ ((8 / 3 : ℝ) * (1 - σ))) :=
          mul_le_mul_of_nonneg_left hprod_ge1 (by positivity)
      _ ≤ (C_small + C_main) * ((Real.log (Q + 2)) ^ 842 * Q ^ ((8 / 3 : ℝ) * (1 - σ))) := by
          gcongr; exact le_add_of_nonneg_right (by positivity)
      _ = (C_small + C_main) * (Real.log (Q + 2)) ^ 842 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
          simp only [mul_assoc]
  have hQQ_th : Q_th ≤ Q := le_of_not_gt hQ_small
  have hQQ₀ : Q₀ ≤ Q := (le_max_left Q₀ Q₁).trans hQQ_th
  have hQQ₁ : Q₁ ≤ Q := (le_max_right Q₀ Q₁).trans hQQ_th
  set B_sep : ℝ := (C_I + C_II) * (Real.log (Q + 2)) ^ 841 * Q ^ ((8 / 3 : ℝ) * (1 - σ))
  have hsep : ∀ R : DirichletCharacter ℂ l → Finset ℂ,
      (∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0 ∧
        (χ ≠ 1 ∨ 2 * Real.log (2 * Q) + 4 ≤ |ρ.im|)) →
      (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤ B_sep := by
    intro R hR_cond hR_sep
    set R₁ : DirichletCharacter ℂ l → Finset ℂ := fun χ ↦
      (R χ).filter fun ρ ↦ 1 / 4 ≤ ‖∑ n ∈ Finset.Ioc ⌈Q ^ (1 / 20 : ℝ)⌉₊ ⌊Q ^ (81 / 100 : ℝ)⌋₊,
        inghamCoeff ⌈Q ^ (1 / 20 : ℝ)⌉₊ (Q ^ (4 / 5 : ℝ)) n * χ n * (n : ℂ) ^ (-ρ)‖
    set R₂ : DirichletCharacter ℂ l → Finset ℂ := fun χ ↦ (R χ).filter fun ρ ↦ ρ ∉ R₁ χ
    have hsplit : ∑ χ, ((R χ).card : ℝ) ≤ ∑ χ, ((R₁ χ).card : ℝ) + ∑ χ, ((R₂ χ).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun χ _ ↦ ?_
      have hsub : R χ ⊆ R₁ χ ∪ R₂ χ := fun ρ hρ ↦ by
        by_cases h1 : ρ ∈ R₁ χ
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, h1⟩)
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 : ∑ χ, ((R₁ χ).card : ℝ) ≤
        C_I * (Real.log (Q + 2)) ^ 841 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) :=
      hI_E R₁ hT hQQ₁ hσ_lo hσ_lt hE_le
        (fun χ ρ hρ ↦ let h := hR_cond χ ρ (Finset.mem_filter.mp hρ).1; ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun χ ρ₁ h₁ ρ₂ h₂ ↦ hR_sep χ ρ₁ (Finset.mem_filter.mp h₁).1 ρ₂
          (Finset.mem_filter.mp h₂).1)
        (fun χ ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
    have h2 : ∑ χ, ((R₂ χ).card : ℝ) ≤ C_II :=
      hII_bd R₂ hT (by linarith) hσ_lt
        (fun χ ρ hρ ↦ (hR_cond χ ρ (Finset.mem_filter.mp hρ).1).2.2.1)
        (fun χ ρ₁ h₁ ρ₂ h₂ ↦ hR_sep χ ρ₁ (Finset.mem_filter.mp h₁).1 ρ₂
          (Finset.mem_filter.mp h₂).1)
        fun χ ρ hρ ↦ by
          obtain ⟨hρR, hnot1⟩ := Finset.mem_filter.mp hρ
          obtain ⟨hre1, hre2, him, hL, hcond⟩ := hR_cond χ ρ hρR
          exact (hdich χ hT hQQ₀ (by linarith) hre1 hre2 him hL hcond).resolve_left fun h ↦
            hnot1 (Finset.mem_filter.mpr ⟨hρR, h⟩)
    have hL841_ge1 : 1 ≤ (Real.log (Q + 2)) ^ 841 := one_le_pow₀ hlog1
    have hprod_ge1 : 1 ≤ (Real.log (Q + 2)) ^ 841 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by nlinarith
    calc ∑ χ, ((R χ).card : ℝ) ≤ ∑ χ, ((R₁ χ).card : ℝ) + ∑ χ, ((R₂ χ).card : ℝ) := hsplit
      _ ≤ C_I * (Real.log (Q + 2)) ^ 841 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) + C_II * 1 := by linarith
      _ ≤ C_I * (Real.log (Q + 2)) ^ 841 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) +
            C_II * ((Real.log (Q + 2)) ^ 841 * Q ^ ((8 / 3 : ℝ) * (1 - σ))) := by gcongr
      _ = B_sep := by dsimp only [B_sep]; rw [← mul_assoc C_II, ← add_mul, ← add_mul]
  have hL2_le : (Real.log (Q + 2)) ^ 2 ≤ (Real.log (Q + 2)) ^ 842 :=
    pow_le_pow_right₀ hlog1 (by norm_num)
  have hL842 : Real.log (Q + 2) * (Real.log (Q + 2)) ^ 841 = (Real.log (Q + 2)) ^ 842 := by
    rw [← pow_succ']
  calc zeroDensitySum l σ T
      ≤ C_low * (Real.log (Q + 2)) ^ 2 + C_buck * Real.log (Q + 2) * B_sep :=
        hred (by linarith) hσ_lt hT (by dsimp only [B_sep]; positivity) hsep
    _ ≤ C_low * ((Real.log (Q + 2)) ^ 842 * Q ^ ((8 / 3 : ℝ) * (1 - σ))) +
          C_buck * (C_I + C_II) * (Real.log (Q + 2) * (Real.log (Q + 2)) ^ 841) *
            Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
        refine add_le_add ?_ (le_of_eq ?_)
        · calc C_low * (Real.log (Q + 2)) ^ 2 = C_low * ((Real.log (Q + 2)) ^ 2 * 1) := by ring
            _ ≤ C_low * ((Real.log (Q + 2)) ^ 842 * Q ^ ((8 / 3 : ℝ) * (1 - σ))) := by gcongr
        · dsimp only [B_sep]; ring
    _ = C_main * (Real.log (Q + 2)) ^ 842 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
        rw [hL842]; dsimp only [C_main]; rw [← mul_assoc C_low, ← add_mul, ← add_mul]
    _ ≤ (C_small + C_main) * (Real.log (Q + 2)) ^ 842 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
        gcongr; exact le_add_of_nonneg_left (by positivity)

end PaperLib.DirichletCharacter
