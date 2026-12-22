module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeOutlierAux

/-!
# Large-Real-Part Eigenvalue Exclusion (`λ < 4`)

This file proves `edge_no_eigenvalues_ge_four`: for any `D > 0`, with probability at least
`1 - N ^ (-D)`, every eigenvalue `λ_i` of `E.mat g` satisfies `λ_i < 4`.

The argument combines the pointwise estimates from `EdgeOutlierAux` with:
- **Region 3** (`λ_i ≥ E_max := 5 N^(1 / 200)`): ruled out directly by `weak_edge_local_law`
  at `z = λ_i + i N^(-1 + 1 / 200)`.
- **Region 2** (`4 ≤ λ_i < E_max`): ruled out by a single `strong_dobrushin_step_large_re` +
  `largeRe_fluctAvg_pt_prob` pass on a 1D grid of spacing `N^(-6)` at `η₂ = N^(-3 / 4)`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open PaperLib.Probability.RandomMatrixUniversality
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- Part A of Region 2: bound `‖vbar(z₀)‖ ≤ 8 N^(-13 / 50)` at a grid point `z₀ = ⟨E_re, η₂⟩`. -/
private theorem largeRe_vbar_bound {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    (hN1000 : 1000 ≤ N) (hg_supp : g ∈ supportEvent E)
    (hB_op : ‖E.B‖ ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 8))
    (hc3N : c₃ / (N : ℝ) ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 100))
    (hN_dob : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * (N : ℝ))
    (hΛ_c0 : 2 * (N : ℝ) ^ (-(3 / 50 : ℝ)) ≤ min c₁ (1 / 2) / 10000)
    (h1800 : 1800 * (N : ℝ) ^ (-(11 / 200 : ℝ)) ≤ 1)
    (h576 : 576 * (N : ℝ) ^ (-(1 : ℝ) / 6 + 3 / 50) ≤ 1)
    (h91 : 91 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 50) ≤ 1)
    (hN_sq_b : 180 * 432 ^ 2 * (N : ℝ) ^ (-stage2Delta ε) ≤ 1)
    (hCB0 : (2 * (C_M + c₃ + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 3 * c₂ + 2250 * c₂ +
        2 * C_v + 3 * C_M) + 2352 + (12 + 112507 * (768 / min c₁ (1 / 2)) ^ 2) *
        ((C_M + c₃ + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 3 * c₂ + 2250 * c₂ +
          2 * C_v + 3 * C_M) + Real.sqrt C_M + 6) ^ 2 + 50001 * (62 + 3 * c₃) ^ 2) *
        (N : ℝ) ^ (-(1 / 25 : ℝ)) ≤ 1)
    {E_re : ℝ} (hre4 : 4 ≤ E_re) (hre_hi : E_re ≤ 5 * (N : ℝ) ^ ((1 : ℝ) / 200))
    (hap1 : ∀ a b : Fin N, E_re * ‖E.res g ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ a b -
      blockResolvent E.B ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ a b‖ ≤ 1 / 50)
    (hap2 : ∀ a b : Fin N, ‖E.res g ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ a b -
      blockResolvent E.B ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ a b‖ ≤ 2 * (N : ℝ) ^ (-(3 : ℝ) / 50))
    (hldi : g ∈ StrongPointLdi E ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ (5 * (N : ℝ) ^ (-(3 : ℝ) / 50))
      (4 / E_re) (7 * (N : ℝ) ^ (-(3 : ℝ) / 50))
      ((N : ℝ) ^ (-(3 : ℝ) / 20)) ((N : ℝ) ^ (-(3 : ℝ) / 20))
      ((N : ℝ) ^ (-(3 : ℝ) / 20)) ((N : ℝ) ^ (-(3 : ℝ) / 20)))
    (hfl : ‖(N : ℂ)⁻¹ * ∑ k ∈ (blockVerts E.T)ᶜ,
      rowFluct E k (fun g' ↦ (E.res g' ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ k k)⁻¹) g‖ ≤
        (N : ℝ) ^ (-(13 : ℝ) / 50)) :
    ‖(N : ℂ)⁻¹ * ∑ k : Fin N,
      (E.res g ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ k k -
        blockResolvent E.B ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ k k)‖ ≤
      8 * (N : ℝ) ^ (-(13 : ℝ) / 50) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hc₂ : 0 < c₂ := E.hc₁.trans_le E.hc₁₂
  set c₀ : ℝ := min c₁ (1 / 2)
  set η₂ : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 4)
  set IG₂ : ℝ := 5 * (N : ℝ) ^ (-(3 : ℝ) / 50)
  set τ₂ : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 20)
  set z₀ : ℂ := ⟨E_re, η₂⟩
  have hη₂_pos : 0 < η₂ := by dsimp only [η₂]; positivity
  have hIG_div : IG₂ / ((N : ℝ) * η₂) = 5 * (N : ℝ) ^ (-(31 : ℝ) / 100) :=
    (largeRe_eta2_ident hN1000).2.1
  have hrt_IG : Real.sqrt (IG₂ / ((N : ℝ) * η₂)) ≤ 3 * (N : ℝ) ^ (-(31 : ℝ) / 200) :=
    (largeRe_eta2_ident hN1000).2.2
  have hB_le8 : ‖E.B‖ ≤ 1 / 8 := hB_op.trans (min_le_right _ _)
  have hsh := largeRe_schur_at_pt E hN1000 hg_supp hB_le8 h1800 h576 h91 hN_sq_b
    hre4 hre_hi hap1 hap2 hldi
  have hΛ_c0' : 2 * (N : ℝ) ^ (-(3 : ℝ) / 50) ≤ c₀ / 10000 := by
    simpa only [show -(3 : ℝ) / 50 = -(3 / 50 : ℝ) by ring] using hΛ_c0
  set ε_det_j : ℝ := C_M / N + c₃ / N +
    c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
    12 * c₂ / (N * E_re) + 90 * c₂ * E_re * IG₂ / (N * η₂) +
    8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / E_re +
    (C_M / N) * Real.sqrt (IG₂ / (N * η₂))
  set ε_F_j : ℝ := 2 * (N : ℝ) ^ (-stage2DiagExp ε) + τ₂ + τ₂ + 2 * τ₂
  set ε_R_j : ℝ := ε_det_j + Real.sqrt C_M / N + ε_F_j
  set S_j : ℝ := ε_F_j + 56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) + 3 * c₃ / N
  have hεdet_nn : 0 ≤ ε_det_j := by
    have := E.hC_B; have := E.hC_M; have := E.hC_v; have := E.hc₃
    dsimp only [ε_det_j, IG₂, η₂]; positivity
  have hεF_nn : 0 ≤ ε_F_j := by dsimp only [ε_F_j, τ₂]; positivity
  have hεR_nn : 0 ≤ ε_R_j := by dsimp only [ε_R_j]; positivity
  have hdob := strong_dobrushin_step_large_re E hB_op hc3N hN_dob (z := z₀) hre4 hη₂_pos
    hεR_nn hεdet_nn hεF_nn (fun a b ↦ (hap2 a b).trans hΛ_c0') hsh.1
    (fun k hk ↦ (hsh.2.1 k hk).1) (fun k hk ↦ (hsh.2.1 k hk).2) hfl
  set C_det2 : ℝ := C_M + c₃ + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 3 * c₂ +
    2250 * c₂ + 2 * C_v + 3 * C_M
  set C_R2 : ℝ := C_det2 + Real.sqrt C_M + 6
  set C_B0 : ℝ := 2 * C_det2 + 2352 + (12 + 112507 * (768 / c₀) ^ 2) * C_R2 ^ 2 +
    50001 * (62 + 3 * c₃) ^ 2
  have hdet_le : ε_det_j ≤ C_det2 * (N : ℝ) ^ (-(3 : ℝ) / 10) := by
    have h1N : 1 / (N : ℝ) ≤ (N : ℝ) ^ (-(3 : ℝ) / 10) := by
      rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h23 : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤ (N : ℝ) ^ (-(3 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [lt_min E.hε zero_lt_one])
    have h24 : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) ≤ (N : ℝ) ^ (-(3 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [lt_min E.hε zero_lt_one])
    have t1 : C_M / N ≤ C_M * (N : ℝ) ^ (-(3 : ℝ) / 10) := by
      rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left h1N E.hC_M.le
    have t2 : c₃ / N ≤ c₃ * (N : ℝ) ^ (-(3 : ℝ) / 10) := by
      rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left h1N E.hc₃
    have t3 : c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
        (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤
        c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) * (N : ℝ) ^ (-(3 : ℝ) / 10) :=
      mul_le_mul_of_nonneg_left h23 (by have := E.hC_B; positivity)
    have t4 : 12 * c₂ / (N * E_re) ≤ 3 * c₂ * (N : ℝ) ^ (-(3 : ℝ) / 10) := by
      calc 12 * c₂ / (N * E_re) ≤ 12 * c₂ / (N * 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hre4 hNpos.le)
        _ = 3 * c₂ * (1 / N) := by ring
        _ ≤ 3 * c₂ * (N : ℝ) ^ (-(3 : ℝ) / 10) := mul_le_mul_of_nonneg_left h1N (by positivity)
    have t5 : 90 * c₂ * E_re * IG₂ / (N * η₂) ≤ 2250 * c₂ * (N : ℝ) ^ (-(3 : ℝ) / 10) := by
      calc 90 * c₂ * E_re * IG₂ / (N * η₂) = 90 * c₂ * E_re * (IG₂ / (N * η₂)) := by ring
        _ ≤ 90 * c₂ * (5 * (N : ℝ) ^ ((1 : ℝ) / 200)) * (5 * (N : ℝ) ^ (-(31 : ℝ) / 100)) := by
            rw [hIG_div]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hre_hi (by positivity)) (by positivity)
        _ = 2250 * c₂ * (N : ℝ) ^ (-(61 : ℝ) / 200) := by
            rw [show 90 * c₂ * (5 * (N : ℝ) ^ ((1 : ℝ) / 200)) * (5 * (N : ℝ) ^ (-(31 : ℝ) / 100)) =
              2250 * c₂ * ((N : ℝ) ^ ((1 : ℝ) / 200) * (N : ℝ) ^ (-(31 : ℝ) / 100)) by ring,
              ← Real.rpow_add hNpos]; congr 2; norm_num
        _ ≤ 2250 * c₂ * (N : ℝ) ^ (-(3 : ℝ) / 10) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by positivity)
    have t6 : 8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / E_re ≤
        2 * C_v * (N : ℝ) ^ (-(3 : ℝ) / 10) := by
      have := E.hC_v
      calc _ ≤ 8 * C_v * (N : ℝ) ^ (-(3 : ℝ) / 10) / 4 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h24 (by positivity))
              (by norm_num) hre4
        _ = 2 * C_v * (N : ℝ) ^ (-(3 : ℝ) / 10) := by ring
    have t7 : (C_M / N) * Real.sqrt (IG₂ / (N * η₂)) ≤ 3 * C_M * (N : ℝ) ^ (-(3 : ℝ) / 10) := by
      have hrt_le1 : Real.sqrt (IG₂ / (N * η₂)) ≤ 3 :=
        hrt_IG.trans (by
          have : (N : ℝ) ^ (-(31 : ℝ) / 200) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
          linarith)
      calc (C_M / N) * Real.sqrt (IG₂ / (N * η₂))
          ≤ (C_M * (N : ℝ) ^ (-(3 : ℝ) / 10)) * 3 :=
            mul_le_mul t1 hrt_le1 (Real.sqrt_nonneg _) (by have := E.hC_M; positivity)
        _ = 3 * C_M * (N : ℝ) ^ (-(3 : ℝ) / 10) := by ring
    dsimp only [ε_det_j, C_det2]; linarith only [t1, t2, t3, t4, t5, t6, t7]
  have hτ2_sq : τ₂ ^ 2 = (N : ℝ) ^ (-(3 : ℝ) / 10) := by
    dsimp only [τ₂]; rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
    congr 1; push_cast; norm_num
  have hδ₂_pos : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min E.hε zero_lt_one; positivity
  have hF_le : ε_F_j ≤ 6 * τ₂ := by
    have : (N : ℝ) ^ (-stage2DiagExp ε) ≤ τ₂ :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by rw [stage2DiagExp_def]; linarith)
    dsimp only [ε_F_j]; linarith
  have hR_le : ε_R_j ≤ C_R2 * τ₂ := by
    have h1' : (N : ℝ) ^ (-(3 : ℝ) / 10) ≤ τ₂ :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h2' : Real.sqrt C_M / N ≤ Real.sqrt C_M * τ₂ := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left (by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (Real.sqrt_nonneg _)
    have hCdet_nn : 0 ≤ C_det2 := by
      have := E.hC_B; have := E.hC_M; have := E.hC_v; have := E.hc₃; dsimp only [C_det2]; positivity
    have hdet2 := hdet_le.trans (mul_le_mul_of_nonneg_left h1' hCdet_nn)
    dsimp only [ε_R_j, C_R2]; linarith only [hdet2, h2', hF_le]
  have hS_le : S_j ≤ (62 + 3 * c₃) * τ₂ := by
    have h1' : (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) ≤ τ₂ :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [lt_min E.hε zero_lt_one])
    have h2' : 3 * c₃ / N ≤ 3 * c₃ * τ₂ := by
      have := E.hc₃; rw [show 3 * c₃ / (N : ℝ) = 3 * c₃ * (1 / N) by ring]
      exact mul_le_mul_of_nonneg_left (by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by positivity)
    dsimp only [S_j]; linarith only [hF_le, h1', h2']
  have h24_le : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) ≤ (N : ℝ) ^ (-(3 : ℝ) / 10) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [lt_min E.hε zero_lt_one])
  have hR2 : ε_R_j ^ 2 ≤ C_R2 ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 10) := by
    rw [← hτ2_sq, ← mul_pow]; exact pow_le_pow_left₀ hεR_nn hR_le 2
  have hS2 : S_j ^ 2 ≤ (62 + 3 * c₃) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 10) := by
    have := E.hc₃; rw [← hτ2_sq, ← mul_pow]
    exact pow_le_pow_left₀ (by dsimp only [S_j, ε_F_j, τ₂]; positivity) hS_le 2
  have hCB0_le : C_B0 * (N : ℝ) ^ (-(3 : ℝ) / 10) ≤ (N : ℝ) ^ (-(13 : ℝ) / 50) := by
    have hCB0' : C_B0 * (N : ℝ) ^ (-(1 : ℝ) / 25) ≤ 1 := by
      simpa only [show -(1 : ℝ) / 25 = -(1 / 25 : ℝ) by ring] using hCB0
    calc C_B0 * (N : ℝ) ^ (-(3 : ℝ) / 10)
        = (C_B0 * (N : ℝ) ^ (-(1 : ℝ) / 25)) * (N : ℝ) ^ (-(13 : ℝ) / 50) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; norm_num
      _ ≤ 1 * (N : ℝ) ^ (-(13 : ℝ) / 50) := mul_le_mul_of_nonneg_right hCB0' (by positivity)
      _ = (N : ℝ) ^ (-(13 : ℝ) / 50) := one_mul _
  have hrest : 2 * ε_det_j + 12 * ε_R_j ^ 2 +
      2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) +
      112507 * (768 / c₀) ^ 2 * ε_R_j ^ 2 + 50001 * S_j ^ 2 ≤
      C_B0 * (N : ℝ) ^ (-(3 : ℝ) / 10) := by
    have hcoeff : 0 ≤ 12 + 112507 * (768 / c₀) ^ 2 := by positivity
    have hRbd := mul_le_mul_of_nonneg_left hR2 hcoeff
    rw [add_mul, ← mul_assoc] at hRbd
    have h2det : 2 * ε_det_j ≤ 2 * C_det2 * (N : ℝ) ^ (-(3 : ℝ) / 10) := by
      linarith only [hdet_le]
    have h24' : 2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) ≤
        2352 * (N : ℝ) ^ (-(3 : ℝ) / 10) := by linarith only [h24_le]
    have hS2' : 50001 * S_j ^ 2 ≤
        50001 * (62 + 3 * c₃) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 10) := by linarith only [hS2]
    have hrhs : C_B0 * (N : ℝ) ^ (-(3 : ℝ) / 10) =
        2 * C_det2 * (N : ℝ) ^ (-(3 : ℝ) / 10) + 2352 * (N : ℝ) ^ (-(3 : ℝ) / 10) +
        (12 + 112507 * (768 / c₀) ^ 2) * C_R2 ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 10) +
        50001 * (62 + 3 * c₃) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 10) := by
      dsimp only [C_B0]; ring
    rw [hrhs]
    linarith only [h2det, h24', hRbd, hS2']
  refine hdob.trans ?_
  dsimp only [S_j] at hrest
  linarith only [hrest, hCB0_le]

/-- Part B of Region 2: Lipschitz transfer from `z₀` to `⟨λ_i, η₂⟩` contradicts
`im_avg_trace_ge_of_eigenvalue`. -/
private theorem largeRe_contradiction_region2 {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    (hN1000 : 1000 ≤ N) (hB_le8 : ‖E.B‖ ≤ 1 / 8)
    (hfinal_lt : (16 + 3 * C_B) * (N : ℝ) ^ (-(1 / 100 : ℝ)) < 1)
    {i : Fin N} {E_re : ℝ} (hge4 : 4 ≤ (E.isHermitian_mat g).eigenvalues i)
    (hdist_re : |(E.isHermitian_mat g).eigenvalues i - E_re| ≤ (N : ℝ) ^ (-6 : ℤ))
    (hB₀_le : ‖(N : ℂ)⁻¹ * ∑ k : Fin N,
      (E.res g ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ k k -
        blockResolvent E.B ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ k k)‖ ≤
      8 * (N : ℝ) ^ (-(13 : ℝ) / 50)) : False := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set η₂ : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 4)
  set z₀ : ℂ := ⟨E_re, η₂⟩
  set lam := (E.isHermitian_mat g).eigenvalues i
  set z : ℂ := ⟨lam, η₂⟩
  have hη₂_pos : 0 < η₂ := by dsimp only [η₂]; positivity
  have hNη₂ : (N : ℝ) * η₂ = (N : ℝ) ^ ((1 : ℝ) / 4) := (largeRe_eta2_ident hN1000).1
  have hdist : ‖z - z₀‖ ≤ 2 * (N : ℝ) ^ (-6 : ℤ) := by
    have h1' := Complex.norm_le_abs_re_add_abs_im (z - z₀)
    simp only [z, z₀, Complex.sub_re, Complex.sub_im, sub_self, abs_zero, add_zero] at h1'
    have hnn : (0 : ℝ) ≤ (N : ℝ) ^ (-6 : ℤ) := by positivity
    linarith
  have hη₂_inv : 1 / η₂ ≤ (N : ℝ) := by
    dsimp only [η₂]; rw [one_div, ← Real.rpow_neg hNpos.le]
    conv_rhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hv_lip : ‖((N : ℂ)⁻¹ * ∑ k : Fin N, (E.res g z k k - blockResolvent E.B z k k)) -
      ((N : ℂ)⁻¹ * ∑ k : Fin N, (E.res g z₀ k k - blockResolvent E.B z₀ k k))‖ ≤
      6 * (N : ℝ) ^ (-3 : ℤ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, _‖
        ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (6 * (N : ℝ) ^ (-3 : ℤ)) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
            lip_res_sub_blockResolvent_B E g hη₂_pos hη₂_inv le_rfl le_rfl hdist k k))
          (by positivity)
      _ = 6 * (N : ℝ) ^ (-3 : ℤ) := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
  have htr_split : (N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z =
      ((N : ℂ)⁻¹ * ∑ k : Fin N, (E.res g z k k - blockResolvent E.B z k k)) +
      (N : ℂ)⁻¹ * ∑ k : Fin N,
        (blockResolvent E.B z k k - resolventTransform (semicircleReal 0 1) z) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr E.hN.ne'
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hsum : ∑ k : Fin N, ((E.res g z k k - blockResolvent E.B z k k) +
        (blockResolvent E.B z k k - resolventTransform (semicircleReal 0 1) z)) =
        (∑ k : Fin N, E.res g z k k) - (N : ℂ) * resolventTransform (semicircleReal 0 1) z := by
      simp only [sub_add_sub_cancel, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, mul_sub]; field_simp [hNne]
  have him_m : (resolventTransform (semicircleReal 0 1) z).im ≤ (N : ℝ) ^ (-(13 : ℝ) / 50) := by
    have h1' := im_resolventTransform_le_div_re_sq (z := z) (by linarith) hη₂_pos
    have h16 : (4 : ℝ) ≤ lam ^ 2 := by nlinarith only [hge4]
    have h416 : 4 * η₂ / lam ^ 2 ≤ η₂ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [h16, hη₂_pos]
    exact (h1'.trans h416).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hB_tr := norm_avg_blockResolvent_B_sub_le E (hB_le8.trans (by norm_num)) hη₂_pos (z := z)
  have hN3_le : 6 * (N : ℝ) ^ (-3 : ℤ) ≤ 6 * (N : ℝ) ^ (-(13 : ℝ) / 50) := by
    rw [show (N : ℝ) ^ (-3 : ℤ) = (N : ℝ) ^ (-3 : ℝ) by norm_cast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by norm_num)
  have h23_le : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤ (N : ℝ) ^ (-(13 : ℝ) / 50) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [lt_min E.hε zero_lt_one])
  have hv_z : ‖(N : ℂ)⁻¹ * ∑ k : Fin N, (E.res g z k k - blockResolvent E.B z k k)‖ ≤
      14 * (N : ℝ) ^ (-(13 : ℝ) / 50) := by
    have htri := norm_add_le
      ((N : ℂ)⁻¹ * ∑ k : Fin N, (E.res g z₀ k k - blockResolvent E.B z₀ k k))
      (((N : ℂ)⁻¹ * ∑ k : Fin N, (E.res g z k k - blockResolvent E.B z k k)) -
        ((N : ℂ)⁻¹ * ∑ k : Fin N, (E.res g z₀ k k - blockResolvent E.B z₀ k k)))
    rw [add_sub_cancel] at htri
    linarith only [htri, hB₀_le, hv_lip, hN3_le]
  have him_sN : ((N : ℂ)⁻¹ * (E.res g z).trace).im ≤
      (16 + 3 * C_B) * (N : ℝ) ^ (-(13 : ℝ) / 50) := by
    have hsub : ((N : ℂ)⁻¹ * (E.res g z).trace).im -
        (resolventTransform (semicircleReal 0 1) z).im ≤
        ‖(N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z‖ := by
      have := (le_abs_self _).trans (Complex.abs_im_le_norm
        ((N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z))
      simpa [Complex.sub_im] using this
    have hnorm := (htr_split ▸ norm_add_le _ _ :
      ‖(N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z‖ ≤ _)
    have hC_B := E.hC_B
    have hB_tr2 : (7 / 3) * C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤
        3 * C_B * (N : ℝ) ^ (-(13 : ℝ) / 50) := by
      nlinarith only [h23_le, hC_B, Real.rpow_nonneg hNpos.le (-(13 : ℝ) / 50)]
    linarith only [hsub, hnorm, hv_z, hB_tr, hB_tr2, him_m,
      Real.rpow_nonneg hNpos.le (-(13 : ℝ) / 50)]
  have hlow := im_avg_trace_ge_of_eigenvalue E.hN (E.isHermitian_mat g) i hη₂_pos
  rw [← E.res_def] at hlow
  have hinv_Nη₂ : 1 / ((N : ℝ) * η₂) = (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [hNη₂, one_div, ← Real.rpow_neg hNpos.le]; congr 1; ring
  have hfinal_lt' : (16 + 3 * C_B) * (N : ℝ) ^ (-(1 : ℝ) / 100) < 1 := by
    simpa only [show -(1 : ℝ) / 100 = -(1 / 100 : ℝ) by ring] using hfinal_lt
  have hlt : (16 + 3 * C_B) * (N : ℝ) ^ (-(13 : ℝ) / 50) < (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    calc (16 + 3 * C_B) * (N : ℝ) ^ (-(13 : ℝ) / 50)
        = ((16 + 3 * C_B) * (N : ℝ) ^ (-(1 : ℝ) / 100)) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; norm_num
      _ < 1 * (N : ℝ) ^ (-(1 : ℝ) / 4) := mul_lt_mul_of_pos_right hfinal_lt' (by positivity)
      _ = (N : ℝ) ^ (-(1 : ℝ) / 4) := one_mul _
  linarith only [hlow, him_sN, hinv_Nη₂, hlt]

/-- Deterministic Region-3 (`lam ≥ 5 N^(1 / 200)`) contradiction from the weak local law. -/
private theorem largeRe_contradiction_region3 {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    (hN1000 : 1000 ≤ N) (hB_le8 : ‖E.B‖ ≤ 1 / 8) {i : Fin N}
    (hbig : 5 * (N : ℝ) ^ ((1 : ℝ) / 200) ≤ (E.isHermitian_mat g).eigenvalues i)
    (hclose : ∀ k : Fin N, (E.isHermitian_mat g).eigenvalues i *
      ‖E.res g ⟨(E.isHermitian_mat g).eigenvalues i, (N : ℝ) ^ (-1 + (1 : ℝ) / 200)⟩ k k -
        blockResolvent E.B
          ⟨(E.isHermitian_mat g).eigenvalues i, (N : ℝ) ^ (-1 + (1 : ℝ) / 200)⟩ k k‖ ≤
        1 / 50) : False := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set lam := (E.isHermitian_mat g).eigenvalues i
  set η₃ : ℝ := (N : ℝ) ^ (-1 + (1 : ℝ) / 200)
  have hη₃_pos : 0 < η₃ := by dsimp only [η₃]; positivity
  have hlam4 : 4 ≤ lam := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) := Real.one_le_rpow hN1 (by norm_num)
    linarith
  have hM_op := l2_opNorm_blockResolvent_le_div_re E.hB_herm hB_le8 (z := ⟨lam, η₃⟩)
    (by linarith) hη₃_pos
  have hdiag (k : Fin N) : ‖E.res g ⟨lam, η₃⟩ k k‖ ≤ 4 / lam := by
    have h1' : ‖blockResolvent E.B ⟨lam, η₃⟩ k k‖ ≤ 3 / lam :=
      (Matrix.norm_apply_le_l2_opNorm _ k k).trans hM_op
    have h2' : ‖E.res g ⟨lam, η₃⟩ k k - blockResolvent E.B ⟨lam, η₃⟩ k k‖ ≤ 1 / (50 * lam) := by
      have := hclose k; rw [le_div_iff₀ (by positivity)]; linarith
    have htri := norm_add_le (E.res g ⟨lam, η₃⟩ k k - blockResolvent E.B ⟨lam, η₃⟩ k k)
      (blockResolvent E.B ⟨lam, η₃⟩ k k)
    rw [sub_add_cancel] at htri
    have hfrac : 1 / (50 * lam) + 3 / lam ≤ 4 / lam := by
      have heq : 1 / (50 * lam) + 3 / lam = (151 / 50) / lam := by
        field_simp [(by linarith : lam ≠ 0)]; ring
      rw [heq]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
    linarith only [htri, h1', h2', hfrac]
  have htr_le : ((N : ℂ)⁻¹ * (E.res g ⟨lam, η₃⟩).trace).im ≤ 4 / lam := by
    have h1' : ((N : ℂ)⁻¹ * (E.res g ⟨lam, η₃⟩).trace).im ≤
        ‖(N : ℂ)⁻¹ * (E.res g ⟨lam, η₃⟩).trace‖ :=
      (le_abs_self _).trans (Complex.abs_im_le_norm _)
    refine h1'.trans ?_
    rw [Matrix.trace, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, E.res g ⟨lam, η₃⟩ k k‖
        ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (4 / lam) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hdiag k)) (by positivity)
      _ = 4 / lam := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
  have hlow := im_avg_trace_ge_of_eigenvalue E.hN (E.isHermitian_mat g) i hη₃_pos
  rw [← E.res_def] at hlow
  have hNη₃ : 1 / ((N : ℝ) * η₃) = (N : ℝ) ^ (-(1 : ℝ) / 200) := by
    dsimp only [η₃]
    rw [show (N : ℝ) * (N : ℝ) ^ (-1 + (1 : ℝ) / 200) =
      (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-1 + (1 : ℝ) / 200) by rw [Real.rpow_one],
      ← Real.rpow_add hNpos, one_div, ← Real.rpow_neg hNpos.le]
    congr 1; norm_num
  have h4lam : 4 / lam ≤ (4 / 5) * (N : ℝ) ^ (-(1 : ℝ) / 200) := by
    calc 4 / lam ≤ 4 / (5 * (N : ℝ) ^ ((1 : ℝ) / 200)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hbig
      _ = (4 / 5) * (N : ℝ) ^ (-(1 : ℝ) / 200) := by
          rw [show -(1 : ℝ) / 200 = -((1 : ℝ) / 200) by ring, Real.rpow_neg hNpos.le]; ring
  have hpos : (0 : ℝ) < (N : ℝ) ^ (-(1 : ℝ) / 200) := by positivity
  linarith only [hlow, htr_le, hNη₃, h4lam, hpos]

/-- Fixed-`N` core of `edge_no_eigenvalues_ge_four`. -/
private theorem largeRe_for_fixed_N {N p m r : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 D D_in D_L : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hN1000 : 1000 ≤ N) (hp1 : 1 ≤ p) (hm1 : 1 ≤ m) (hr1 : 1 ≤ r)
    (hp_exp : D + 20 ≤ 3 * (p : ℝ) / 100)
    (hD_in_eq : D_in = D + 80 * (p : ℝ) ^ 2 + 25 * (p : ℝ) + 20)
    (hD_L_eq : D_L = D_in + 12)
    (hm_exp : D_L ≤ (m : ℝ) / 200) (hr_exp : D_L ≤ (2 : ℝ) ^ (r - 1) / 200)
    (hN_dob : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * (N : ℝ))
    (hc3N : c₃ / (N : ℝ) ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 100))
    (hB_op : ‖E.B‖ ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 8))
    (hN_CB : C_B + C_M ≤ (N : ℝ))
    (hN_CU : 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M ≤ (N : ℝ))
    (hN_p1 : 600 * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) ≤ (N : ℝ))
    (hN_p2 : ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ)) ≤ (N : ℝ))
    (hCgood_le : (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) *
      ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
      ((1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M) ^ (2 * p)) * ((300 : ℝ) ^ (2 * p)) *
      (2 ^ (2 * p)) *
      ((1280 * (2 * (p : ℝ) + 1) * max 1 (max (2 * C_v) (4 * C_4))) ^ (8 * p + 1))) ≤
      (N : ℝ) ^ (5 : ℝ))
    (hΛ_c0 : 2 * (N : ℝ) ^ (-(3 / 50 : ℝ)) ≤ min c₁ (1 / 2) / 10000)
    (h1800 : 1800 * (N : ℝ) ^ (-(11 / 200 : ℝ)) ≤ 1)
    (h576 : 576 * (N : ℝ) ^ (-(1 : ℝ) / 6 + 3 / 50) ≤ 1)
    (h91 : 91 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 50) ≤ 1)
    (hN_sq_b : 180 * 432 ^ 2 * (N : ℝ) ^ (-stage2Delta ε) ≤ 1)
    (hN_small : ((2 * (p : ℝ)) + 1) ^ 2 * (16384 * (N : ℝ) ^ (-(7 / 50 : ℝ))) ≤ 1 / 300)
    (hN_b2 : 23040 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 7 / 50) ≤ 1)
    (hO_Φ : (1 + 3 * Real.sqrt C_M) * (15 / 2) * (N : ℝ) ^ (-(1 / 200 : ℝ)) ≤ 1)
    (h6_Φ : 6 * (N : ℝ) ^ (-(1 / 100 : ℝ)) ≤ 1)
    (hL_c : 8 * (m : ℝ) * (3 * Real.sqrt (2 * C_v) + 21) ≤ (N : ℝ) ^ ((1 : ℝ) / 400))
    (hM_c : 8 * (m : ℝ) * (3 * Real.sqrt (2 * C_v * C_M) + 9 * Real.sqrt C_M) ≤
      (N : ℝ) ^ ((1 : ℝ) / 400))
    (hQ_c : quadLdiConst r * (6 * C_v + 36 * Real.sqrt (2 * C_v) + 9) ≤ (N : ℝ) ^ ((1 : ℝ) / 400))
    (hD_c : 8 * (m : ℝ) * (2 * Real.sqrt C_4 + 18) ≤ (N : ℝ) ^ ((1 : ℝ) / 400))
    (hCB0 : (2 * (C_M + c₃ + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 3 * c₂ + 2250 * c₂ +
        2 * C_v + 3 * C_M) + 2352 + (12 + 112507 * (768 / min c₁ (1 / 2)) ^ 2) *
        ((C_M + c₃ + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 3 * c₂ + 2250 * c₂ +
          2 * C_v + 3 * C_M) + Real.sqrt C_M + 6) ^ 2 + 50001 * (62 + 3 * c₃) ^ 2) *
        (N : ℝ) ^ (-(1 / 25 : ℝ)) ≤ 1)
    (hfinal_lt : (16 + 3 * C_B) * (N : ℝ) ^ (-(1 / 100 : ℝ)) < 1)
    {Ωw : Set (Fin N × Fin N → ℝ)} (hΩw_m : MeasurableSet Ωw)
    (hΩw_prob : (Measure.pi E.ν).real Ωwᶜ ≤ (N : ℝ) ^ (-D_in))
    (hΩw_good : ∀ g ∈ Ωw, ∀ z : ℂ, 3 / 2 ≤ z.re → (N : ℝ) ^ (-1 + (1 : ℝ) / 200) ≤ z.im →
      z.im ≤ 2 →
      (∀ i j : Fin N, z.re * ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖ ≤ 1 / 50) ∧
      (∀ i j : Fin N, ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 400) *
          (((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4) + (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2))) ∧
      ‖(N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 400) *
          (((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4) + (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2))) :
    ∃ Ω : Set (Fin N × Fin N → ℝ),
      MeasurableSet Ω ∧
      (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) ∧
      ∀ g ∈ Ω, ∀ i : Fin N, (E.isHermitian_mat g).eigenvalues i < 4 := by
  let _ := E.hν_prob
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN1000r : (1000 : ℝ) ≤ N := by exact_mod_cast hN1000
  have hδ₂_pos : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min E.hε zero_lt_one; positivity
  let Ω₀ : Set (Fin N × Fin N → ℝ) := Ωw ∩ supportEvent E
  have hΩ₀_m : MeasurableSet Ω₀ := hΩw_m.inter (measurableSet_supportEvent E)
  have hΩ₀_prob : (Measure.pi E.ν).real Ω₀ᶜ ≤ (N : ℝ) ^ (-D_in) := by
    rw [show Ω₀ᶜ = Ωwᶜ ∪ (supportEvent E)ᶜ from Set.compl_inter _ _]
    refine (measureReal_union_le _ _).trans ?_
    rw [prob_compl_supportEvent E, add_zero]; exact hΩw_prob
  have hB_le8 : ‖E.B‖ ≤ 1 / 8 := hB_op.trans (min_le_right _ _)
  set η₂ : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 4)
  have hη₂_pos : 0 < η₂ := by dsimp only [η₂]; positivity
  have hη₂_lo : (N : ℝ) ^ (-1 + (1 : ℝ) / 200) ≤ η₂ :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hη₂_hi : η₂ ≤ 2 :=
    (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)).trans (by norm_num)
  set E_max : ℝ := 5 * (N : ℝ) ^ ((1 : ℝ) / 200)
  have hEmax_ge4 : 4 ≤ E_max := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) := Real.one_le_rpow hN1 (by norm_num)
    dsimp only [E_max]; linarith
  have hEmax_le5N : E_max ≤ 5 * (N : ℝ) := by
    have : (N : ℝ) ^ ((1 : ℝ) / 200) ≤ (N : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    dsimp only [E_max]; linarith
  set h : ℝ := (N : ℝ) ^ (-6 : ℤ)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  set KE : ℕ := Nat.ceil ((E_max - 4) / h)
  have hKE_card : ((KE + 1 : ℕ) : ℝ) ≤ 6 * (N : ℝ) ^ 7 := by
    have hc : (KE : ℝ) ≤ (E_max - 4) / h + 1 :=
      (Nat.ceil_lt_add_one (a := (E_max - 4) / h) (div_nonneg (by linarith) hh_pos.le)).le
    have hinv : 1 / h = (N : ℝ) ^ 6 := by
      dsimp only [h]; rw [one_div, _root_.zpow_neg, inv_inv]; norm_cast
    have hdiv : (E_max - 4) / h ≤ 5 * (N : ℝ) ^ 7 := by
      rw [div_eq_mul_inv, ← one_div, hinv]
      have : (E_max - 4) * (N : ℝ) ^ 6 ≤ (5 * (N : ℝ)) * (N : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith only [this, show (5 * (N : ℝ)) * (N : ℝ) ^ 6 = 5 * (N : ℝ) ^ 7 by ring]
    have h2 : (2 : ℝ) ≤ (N : ℝ) ^ 7 := by
      have hN6 : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ hN1
      have hpow : (N : ℝ) ^ 7 = (N : ℝ) * (N : ℝ) ^ 6 := by ring
      nlinarith only [hN1000r, hN6, hpow]
    push_cast; linarith only [hc, hdiv, h2]
  let zG (j : Fin (KE + 1)) : ℂ := ⟨natGrid 4 E_max h j.val, η₂⟩
  have hzG_re (j : Fin (KE + 1)) : 4 ≤ (zG j).re ∧ (zG j).re ≤ E_max :=
    natGrid_mem hEmax_ge4 hh_pos.le j.val
  set IG₂ : ℝ := 5 * (N : ℝ) ^ (-(3 : ℝ) / 50)
  set Moff₂ : ℝ := 7 * (N : ℝ) ^ (-(3 : ℝ) / 50)
  set τ₂ : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 20)
  set t₂ : ℝ := (N : ℝ) ^ (-(13 : ℝ) / 50)
  let Ω_ldi : Set (Fin N × Fin N → ℝ) :=
    ⋂ j : Fin (KE + 1), StrongPointLdi E (zG j) IG₂ (4 / (zG j).re) Moff₂ τ₂ τ₂ τ₂ τ₂
  let Ω' : Set (Fin N × Fin N → ℝ) := Ω₀ ∩ Ω_ldi
  have hΩ'_m : MeasurableSet Ω' := hΩ₀_m.inter
    (MeasurableSet.iInter fun j ↦ measurableSet_strongPointLdi E hη₂_pos.ne' _ _ _ _ _ _ _)
  have hΩ'_prob : (Measure.pi E.ν).real Ω'ᶜ ≤ 2 * (N : ℝ) ^ (-D_in) := by
    have hLdi_pt (j : Fin (KE + 1)) :
        (Measure.pi E.ν).real (StrongPointLdi E (zG j) IG₂ (4 / (zG j).re) Moff₂ τ₂ τ₂ τ₂ τ₂)ᶜ ≤
          33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L) := by
      have hre := hzG_re j
      have hprob := prob_compl_strongPointLdi_le E (z := zG j) hη₂_pos
        (by dsimp only [IG₂]; positivity : 0 ≤ IG₂)
        (div_nonneg (by norm_num) (by linarith [hre.1]) : (0 : ℝ) ≤ 4 / (zG j).re)
        (by dsimp only [Moff₂]; positivity : 0 ≤ Moff₂)
        (by dsimp only [τ₂]; positivity : 0 < τ₂)
        (by dsimp only [τ₂]; positivity : 0 < τ₂)
        (by dsimp only [τ₂]; positivity : 0 < τ₂)
        (by dsimp only [τ₂]; positivity : 0 < τ₂) hm1 hr1
      have h4 := largeRe_ldi_four_terms hN1000 E.hε E.hC_M E.hC_v E.hC_4 hr1 hm_exp hr_exp
        hL_c hM_c hQ_c hD_c hre.1
      have hN_le_N2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN1]
      calc _ ≤ 3 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L) + 18 * (N : ℝ) * (N : ℝ) ^ (-D_L) +
            9 * (N : ℝ) * (N : ℝ) ^ (-D_L) + 3 * (N : ℝ) * (N : ℝ) ^ (-D_L) :=
          hprob.trans (add_le_add (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left h4.1 (by positivity))
            (mul_le_mul_of_nonneg_left h4.2.1 (by positivity)))
            (mul_le_mul_of_nonneg_left h4.2.2.1 (by positivity)))
            (mul_le_mul_of_nonneg_left h4.2.2.2 (by positivity)))
        _ ≤ 33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L) := by
            nlinarith only [hN_le_N2, Real.rpow_nonneg hNpos.le (-D_L)]
    have hcompl : Ω'ᶜ = Ω₀ᶜ ∪ ⋃ j : Fin (KE + 1),
        (StrongPointLdi E (zG j) IG₂ (4 / (zG j).re) Moff₂ τ₂ τ₂ τ₂ τ₂)ᶜ := by
      ext g; simp only [Ω', Ω_ldi, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_iUnion, not_and, not_forall]; tauto
    rw [hcompl]
    have h1' := measureReal_union_le (μ := Measure.pi E.ν) Ω₀ᶜ
      (⋃ j : Fin (KE + 1), (StrongPointLdi E (zG j) IG₂ (4 / (zG j).re) Moff₂ τ₂ τ₂ τ₂ τ₂)ᶜ)
    have h2' : (Measure.pi E.ν).real (⋃ j : Fin (KE + 1),
          (StrongPointLdi E (zG j) IG₂ (4 / (zG j).re) Moff₂ τ₂ τ₂ τ₂ τ₂)ᶜ) ≤
        ((KE + 1 : ℕ) : ℝ) * (33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L)) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc ∑ j : Fin (KE + 1), _ ≤ ∑ _j : Fin (KE + 1), (33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L)) :=
            Finset.sum_le_sum fun j _ ↦ hLdi_pt j
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hterm : ((KE + 1 : ℕ) : ℝ) * (33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L)) ≤
        (N : ℝ) ^ (-D_in) := by
      calc _ ≤ (6 * (N : ℝ) ^ 7) * (33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L)) :=
            mul_le_mul_of_nonneg_right hKE_card (by positivity)
        _ = (198 * (N : ℝ) ^ (-3 : ℝ)) * (N : ℝ) ^ (-D_in) := by
            have h9 : (N : ℝ) ^ 9 = (N : ℝ) ^ (9 : ℝ) := by norm_cast
            calc (6 * (N : ℝ) ^ 7) * (33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L))
                = 198 * ((N : ℝ) ^ 9 * (N : ℝ) ^ (-D_L)) := by ring
              _ = 198 * (N : ℝ) ^ (9 + (-D_L)) := by rw [h9, ← Real.rpow_add hNpos]
              _ = 198 * (N : ℝ) ^ (-3 + (-D_in)) := by rw [hD_L_eq]; congr 2; ring
              _ = (198 * (N : ℝ) ^ (-3 : ℝ)) * (N : ℝ) ^ (-D_in) := by
                  rw [Real.rpow_add hNpos]; ring
        _ ≤ 1 * (N : ℝ) ^ (-D_in) := mul_le_mul_of_nonneg_right (by
            rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hNpos.le,
              mul_inv_le_iff₀ (by positivity)]
            have hN3 : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ 3 := by norm_cast
            have hN2 : (1000000 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN1000r]
            rw [hN3]; nlinarith only [hN1000r, hN2]) (by positivity)
        _ = (N : ℝ) ^ (-D_in) := one_mul _
    linarith only [h1', hΩ₀_prob, h2', hterm]
  have hΩ₀_ap : ∀ g ∈ Ω₀, ∀ j : Fin (KE + 1),
      (∀ a b : Fin N, (zG j).re * ‖E.res g (zG j) a b - blockResolvent E.B (zG j) a b‖ ≤ 1 / 50) ∧
      (∀ a b : Fin N,
        ‖E.res g (zG j) a b - blockResolvent E.B (zG j) a b‖ ≤ 2 * (N : ℝ) ^ (-(3 : ℝ) / 50)) := by
    intro g ⟨hgw, hgs⟩ j
    have hre := hzG_re j
    have hwg := hΩw_good g hgw (zG j) (by linarith [hre.1]) hη₂_lo hη₂_hi
    rw [blockTotal_eq_B_of_mem_support E hgs] at hwg
    have hNη₂ : (N : ℝ) * η₂ = (N : ℝ) ^ ((1 : ℝ) / 4) := (largeRe_eta2_ident hN1000).1
    have hbd : (N : ℝ) ^ ((1 : ℝ) / 400) *
        (((N : ℝ) * η₂) ^ (-(1 : ℝ) / 4) + (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2)) ≤
        2 * (N : ℝ) ^ (-(3 : ℝ) / 50) := by
      have ht1 : ((N : ℝ) * η₂) ^ (-(1 : ℝ) / 4) = (N : ℝ) ^ (-(1 : ℝ) / 16) := by
        rw [hNη₂, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
      have ht2 : (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2) ≤ (N : ℝ) ^ (-(1 : ℝ) / 16) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      calc _ ≤ (N : ℝ) ^ ((1 : ℝ) / 400) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 16)) :=
            mul_le_mul_of_nonneg_left (by rw [ht1]; linarith) (by positivity)
        _ = 2 * (N : ℝ) ^ (-(3 : ℝ) / 50) := by
            rw [mul_left_comm, ← Real.rpow_add hNpos]; congr 2; norm_num
    exact ⟨hwg.1, fun a b ↦ (hwg.2.1 a b).trans hbd⟩
  let FlGood (j : Fin (KE + 1)) : Set (Fin N × Fin N → ℝ) :=
    {g | ‖((N : ℂ)⁻¹) * ∑ i ∈ (blockVerts E.T)ᶜ,
        rowFluct E i (fun g' ↦ (E.res g' (zG j) i i)⁻¹) g‖ ≤ t₂}
  let Ω : Set (Fin N × Fin N → ℝ) := Ω' ∩ ⋂ j : Fin (KE + 1), FlGood j
  have hFl_m (j : Fin (KE + 1)) : MeasurableSet (FlGood j) := by
    have hsum : StronglyMeasurable (fun g ↦ ∑ i ∈ (blockVerts E.T)ᶜ,
        rowFluct E i (fun g' ↦ (E.res g' (zG j) i i)⁻¹) g) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ by
        have hcont : Continuous (fun g' ↦ (E.res g' (zG j) i i)⁻¹) := by
          simpa only [minorRes_empty] using
            continuous_inv_minorRes E hη₂_pos (Finset.notMem_empty i)
        exact stronglyMeasurable_rowFluct E i hcont.stronglyMeasurable
    exact measurableSet_le
      ((stronglyMeasurable_const.fun_mul hsum).norm.measurable) measurable_const
  have hΩ_m : MeasurableSet Ω := hΩ'_m.inter (MeasurableSet.iInter hFl_m)
  have hFl_prob (j : Fin (KE + 1)) :
      (Measure.pi E.ν).real (FlGood j)ᶜ ≤ (N : ℝ) ^ (-(D + 15)) + 2 * (N : ℝ) ^ (-(D + 20)) := by
    have hre := hzG_re j
    have hcompl_eq : (FlGood j)ᶜ = {g | t₂ < ‖((N : ℂ)⁻¹) * ∑ i ∈ (blockVerts E.T)ᶜ,
        rowFluct E i (fun g' ↦ (E.res g' (zG j) i i)⁻¹) g‖} := by ext g; simp [FlGood]
    rw [hcompl_eq]
    have hsh (g : Fin N × Fin N → ℝ) (hg : g ∈ Ω') :=
      largeRe_schur_at_pt E hN1000 hg.1.2 hB_le8 h1800 h576 h91 hN_sq_b hre.1 hre.2
        (hΩ₀_ap g hg.1 j).1 (hΩ₀_ap g hg.1 j).2 (by
          have := hg.2; simp only [Ω_ldi, Set.mem_iInter] at this; exact this j)
    exact largeRe_fluctAvg_pt_prob E hN1000 hp1 hp_exp hD_in_eq hB_le8 hN_CB hN_CU hN_p1 hN_p2
      hCgood_le hN_small hN_b2 hO_Φ h6_Φ hre.1 hre.2 hΩ'_m hΩ'_prob (fun _ hg ↦ hg.1.2)
      (fun g hg ↦ (hΩ₀_ap g hg.1 j).1) (fun g hg i hi ↦ ((hsh g hg).2.1 i hi).1)
      (fun g hg ↦ (hsh g hg).2.2)
  have hΩ_prob : (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) := by
    have hcompl : Ωᶜ = Ω'ᶜ ∪ ⋃ j : Fin (KE + 1), (FlGood j)ᶜ := by
      ext g; simp only [Ω, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_iUnion, not_and, not_forall]; tauto
    rw [hcompl]
    have h1' := measureReal_union_le (μ := Measure.pi E.ν) Ω'ᶜ (⋃ j : Fin (KE + 1), (FlGood j)ᶜ)
    have h2' : (Measure.pi E.ν).real (⋃ j : Fin (KE + 1), (FlGood j)ᶜ) ≤
        ((KE + 1 : ℕ) : ℝ) * ((N : ℝ) ^ (-(D + 15)) + 2 * (N : ℝ) ^ (-(D + 20))) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc ∑ j : Fin (KE + 1), _ ≤ ∑ _j : Fin (KE + 1),
              ((N : ℝ) ^ (-(D + 15)) + 2 * (N : ℝ) ^ (-(D + 20))) :=
            Finset.sum_le_sum fun j _ ↦ hFl_prob j
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hterm1 : 2 * (N : ℝ) ^ (-D_in) ≤ (1 / 4) * (N : ℝ) ^ (-D) := by
      have hexp : -D_in ≤ -D - 20 := by
        have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        rw [hD_in_eq]; nlinarith only [hp_nn]
      calc 2 * (N : ℝ) ^ (-D_in) ≤ 2 * (N : ℝ) ^ (-D - 20) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hexp) (by norm_num)
        _ = (2 * (N : ℝ) ^ (-20 : ℝ)) * (N : ℝ) ^ (-D) := by
            rw [show -D - 20 = -20 + (-D) by ring, Real.rpow_add hNpos]; ring
        _ ≤ (1 / 4) * (N : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right (by
            rw [show (-20 : ℝ) = -(20 : ℝ) by norm_num, Real.rpow_neg hNpos.le,
              mul_inv_le_iff₀ (by positivity)]
            have h8 : (8 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
            have h20 := h8.trans
              (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) ≤ 20))
            linarith) (by positivity)
    have hterm2 : ((KE + 1 : ℕ) : ℝ) * ((N : ℝ) ^ (-(D + 15)) + 2 * (N : ℝ) ^ (-(D + 20))) ≤
        (3 / 4) * (N : ℝ) ^ (-D) := by
      have hsum_le : (N : ℝ) ^ (-(D + 15)) + 2 * (N : ℝ) ^ (-(D + 20)) ≤
          3 * (N : ℝ) ^ (-(D + 15)) := by
        have := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : -(D + 20) ≤ -(D + 15))
        linarith
      calc _ ≤ (6 * (N : ℝ) ^ 7) * (3 * (N : ℝ) ^ (-(D + 15))) :=
            mul_le_mul hKE_card hsum_le (by positivity) (by positivity)
        _ = (18 * (N : ℝ) ^ (-8 : ℝ)) * (N : ℝ) ^ (-D) := by
            have h7 : (N : ℝ) ^ 7 = (N : ℝ) ^ (7 : ℝ) := by norm_cast
            calc (6 * (N : ℝ) ^ 7) * (3 * (N : ℝ) ^ (-(D + 15)))
                = 18 * ((N : ℝ) ^ (7 : ℝ) * (N : ℝ) ^ (-(D + 15))) := by rw [h7]; ring
              _ = 18 * (N : ℝ) ^ (-8 + (-D)) := by rw [← Real.rpow_add hNpos]; congr 2; ring
              _ = (18 * (N : ℝ) ^ (-8 : ℝ)) * (N : ℝ) ^ (-D) := by rw [Real.rpow_add hNpos]; ring
        _ ≤ (3 / 4) * (N : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right (by
            rw [show (-8 : ℝ) = -(8 : ℝ) by norm_num, Real.rpow_neg hNpos.le,
              mul_inv_le_iff₀ (by positivity)]
            have h24 : (24 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
            have h8 := h24.trans
              (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) ≤ 8))
            linarith) (by positivity)
    linarith only [h1', hΩ'_prob, h2', hterm1, hterm2]
  refine ⟨Ω, hΩ_m, hΩ_prob, fun g hg i ↦ ?_⟩
  by_contra hge4; push Not at hge4
  by_cases hbig : E_max ≤ (E.isHermitian_mat g).eigenvalues i
  · have hη₃_hi : (N : ℝ) ^ (-1 + (1 : ℝ) / 200) ≤ 2 :=
      (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)).trans (by norm_num)
    have hwg := hΩw_good g hg.1.1.1
      ⟨(E.isHermitian_mat g).eigenvalues i, (N : ℝ) ^ (-1 + (1 : ℝ) / 200)⟩
      (by linarith) le_rfl hη₃_hi
    rw [blockTotal_eq_B_of_mem_support E hg.1.1.2] at hwg
    exact largeRe_contradiction_region3 E g hN1000 hB_le8 hbig (fun k ↦ hwg.1 k k)
  · push Not at hbig
    obtain ⟨j_nat, hj_le, hj_dist⟩ := exists_natGrid_close hh_pos hge4 hbig.le
    let j : Fin (KE + 1) := ⟨j_nat, Nat.lt_succ_of_le hj_le⟩
    have hre := hzG_re j
    have hap := hΩ₀_ap g hg.1.1 j
    have hldi : g ∈ StrongPointLdi E (zG j) IG₂ (4 / (zG j).re) Moff₂ τ₂ τ₂ τ₂ τ₂ := by
      have := hg.1.2; simp only [Ω_ldi, Set.mem_iInter] at this; exact this j
    have hfl : ‖(N : ℂ)⁻¹ * ∑ k ∈ (blockVerts E.T)ᶜ,
        rowFluct E k (fun g' ↦ (E.res g' (zG j) k k)⁻¹) g‖ ≤ t₂ := by
      have := hg.2; simp only [Set.mem_iInter, FlGood] at this; exact this j
    have hv := largeRe_vbar_bound E g hN1000 hg.1.1.2 hB_op hc3N hN_dob hΛ_c0 h1800 h576 h91
      hN_sq_b hCB0 hre.1 hre.2 hap.1 hap.2 hldi hfl
    exact largeRe_contradiction_region2 E g hN1000 hB_le8 hfinal_lt hge4 hj_dist hv

public section

/-- With probability at least `1 - N ^ (-D)`, every eigenvalue of `E.mat g` is strictly less
than `4`. -/
theorem edge_no_eigenvalues_ge_four
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε)
    (hC_B : 0 < C_B) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hC_4 : 0 < C_4) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
      ∃ Ω : Set (Fin N × Fin N → ℝ),
        MeasurableSet Ω ∧
        (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) ∧
        ∀ g ∈ Ω, ∀ i : Fin N, (E.isHermitian_mat g).eigenvalues i < 4 := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set c₀ : ℝ := min c₁ (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc₁ (by norm_num)
  have hδ₂_pos : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min hε zero_lt_one; positivity
  have hstage1_pos : 0 < stage1OffExp ε := by
    rw [stage1OffExp_def]; have := lt_min hε zero_lt_one; positivity
  set p : ℕ := Nat.ceil (100 * (D + 20) / 3) + 1
  have hp1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
  have hp_exp : D + 20 ≤ 3 * (p : ℝ) / 100 := by
    have h1 : 100 * (D + 20) / 3 ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    linarith
  set D_in : ℝ := D + 80 * (p : ℝ) ^ 2 + 25 * (p : ℝ) + 20
  have hD_in : 0 < D_in := by dsimp only [D_in]; positivity
  set D_L : ℝ := D_in + 12
  set m : ℕ := Nat.ceil (200 * D_L) + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_exp : D_L ≤ (m : ℝ) / 200 := by
    have h1 : 200 * D_L ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    linarith
  set r : ℕ := Nat.ceil (200 * D_L) + 1
  have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have hr_exp : D_L ≤ (2 : ℝ) ^ (r - 1) / 200 := by
    have h1 : ((r - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := r - 1)).le
    have h2 : 200 * D_L ≤ ((r - 1 : ℕ) : ℝ) := by
      have : r - 1 = Nat.ceil (200 * D_L) := Nat.add_sub_cancel _ 1
      rw [this]; exact Nat.le_ceil _
    linarith
  obtain ⟨N_w, hweak⟩ := weak_edge_local_law hc₁ hc₁₂ hc₃ hε hC_B hC_M hC_v hC_4
    (by norm_num : (0 : ℝ) < 1 / 200) (by norm_num : (1 : ℝ) / 200 < 1)
    (by norm_num : (0 : ℝ) < 1 / 400) hD_in
  set C_U : ℝ := 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M
  set C_H : ℝ := max 1 (max (2 * C_v) (4 * C_4))
  set C_good_p : ℝ := (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) *
    ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (C_U ^ (2 * p)) * ((300 : ℝ) ^ (2 * p)) * (2 ^ (2 * p)) *
    ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1)))
  set C_det2 : ℝ := C_M + c₃ + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 3 * c₂ +
    2250 * c₂ + 2 * C_v + 3 * C_M
  set C_R2 : ℝ := C_det2 + Real.sqrt C_M + 6
  set C_B0 : ℝ := 2 * C_det2 + 2352 + (12 + 112507 * (768 / c₀) ^ 2) * C_R2 ^ 2 +
    50001 * (62 + 3 * c₃) ^ 2
  have hEv1 : ∀ᶠ N : ℕ in Filter.atTop,
      max N_w 1000 ≤ N ∧
      4 * (c₃ + c₀) ≤ c₀ * (N : ℝ) ∧
      c₃ / (N : ℝ) ≤ min (c₀ / 10 ^ 7) (1 / 100) ∧
      C_B * (N : ℝ) ^ (-stage1OffExp ε) ≤ min (c₀ / 10 ^ 7) (1 / 8) ∧
      C_B + C_M ≤ (N : ℝ) ∧ C_U ≤ (N : ℝ) ∧
      600 * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) ≤ (N : ℝ) ∧
      ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ)) ≤ (N : ℝ) ∧
      C_good_p ≤ (N : ℝ) ^ (5 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max N_w 1000),
      eventually_mul_rpow_neg_le (α := 1) (C := 4 * (c₃ + c₀) / c₀) (B := 1)
        zero_lt_one zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1) (C := c₃) (B := min (c₀ / 10 ^ 7) (1 / 100)) zero_lt_one
        (lt_min (by positivity) (by norm_num)),
      eventually_mul_rpow_neg_le (α := stage1OffExp ε) (C := C_B) (B := min (c₀ / 10 ^ 7) (1 / 8))
        hstage1_pos (lt_min (by positivity) (by norm_num)),
      eventually_mul_rpow_neg_le (α := 1) (C := C_B + C_M) (B := 1) zero_lt_one zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1) (C := C_U) (B := 1) zero_lt_one zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1)
        (C := 600 * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1)) (B := 1) zero_lt_one zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1)
        (C := ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ))) (B := 1) zero_lt_one zero_lt_one,
      eventually_mul_rpow_neg_le (α := 5) (C := C_good_p) (B := 1) (by norm_num) zero_lt_one]
      with N hmax h1 h2 h3 h4 h5 h6 h7 h8
    have hNpos : (0 : ℝ) < N := by
      have : 1000 ≤ N := (le_max_right _ _).trans hmax; exact_mod_cast (by omega : 0 < N)
    refine ⟨hmax, ?_, ?_, h3, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Real.rpow_neg_one, mul_inv_le_iff₀ hNpos, div_le_iff₀ hc₀_pos] at h1; linarith
    · simpa only [Real.rpow_neg_one, ← div_eq_mul_inv] using h2
    · rw [Real.rpow_neg_one, mul_inv_le_iff₀ hNpos] at h4; linarith
    · rw [Real.rpow_neg_one, mul_inv_le_iff₀ hNpos] at h5; linarith
    · rw [Real.rpow_neg_one, mul_inv_le_iff₀ hNpos] at h6; linarith
    · rw [Real.rpow_neg_one, mul_inv_le_iff₀ hNpos] at h7; linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h8; linarith
  have hEv2 : ∀ᶠ N : ℕ in Filter.atTop,
      2 * (N : ℝ) ^ (-(3 / 50 : ℝ)) ≤ c₀ / 10000 ∧
      1800 * (N : ℝ) ^ (-(11 / 200 : ℝ)) ≤ 1 ∧
      576 * (N : ℝ) ^ (-(1 : ℝ) / 6 + 3 / 50) ≤ 1 ∧
      91 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 50) ≤ 1 ∧
      180 * 432 ^ 2 * (N : ℝ) ^ (-stage2Delta ε) ≤ 1 ∧
      ((2 * (p : ℝ)) + 1) ^ 2 * (16384 * (N : ℝ) ^ (-(7 / 50 : ℝ))) ≤ 1 / 300 ∧
      23040 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 7 / 50) ≤ 1 ∧
      (1 + 3 * Real.sqrt C_M) * (15 / 2) * (N : ℝ) ^ (-(1 / 200 : ℝ)) ≤ 1 ∧
      6 * (N : ℝ) ^ (-(1 / 100 : ℝ)) ≤ 1 := by
    filter_upwards [
      eventually_mul_rpow_neg_le (α := 3 / 50) (C := 2) (B := c₀ / 10000)
        (by norm_num) (by positivity),
      eventually_mul_rpow_neg_le (α := 11 / 200) (C := 1800) (B := 1) (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1 / 6 - 3 / 50) (C := 576) (B := 1)
        (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1 / 3 - 3 / 50) (C := 91) (B := 1) (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le (α := stage2Delta ε) (C := 180 * 432 ^ 2) (B := 1)
        hδ₂_pos zero_lt_one,
      eventually_mul_rpow_neg_le (α := 7 / 50) (C := ((2 * (p : ℝ)) + 1) ^ 2 * 16384) (B := 1 / 300)
        (by norm_num) (by norm_num),
      eventually_mul_rpow_neg_le (α := 1 / 3 - 7 / 50) (C := 23040) (B := 1)
        (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1 / 200) (C := (1 + 3 * Real.sqrt C_M) * (15 / 2)) (B := 1)
        (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1 / 100) (C := 6) (B := 1) (by norm_num) zero_lt_one]
      with N h1 h2 h3 h4 hsq h5 h6 h7 h8
    refine ⟨h1, h2, ?_, ?_, hsq, ?_, ?_, h7, h8⟩
    · simpa only [show -((1 : ℝ) / 6 - 3 / 50) = -(1 : ℝ) / 6 + 3 / 50 by ring] using h3
    · simpa only [show -((1 : ℝ) / 3 - 3 / 50) = -(1 : ℝ) / 3 + 3 / 50 by ring] using h4
    · simpa only [mul_assoc] using h5
    · simpa only [show -((1 : ℝ) / 3 - 7 / 50) = -(1 : ℝ) / 3 + 7 / 50 by ring] using h6
  have hEv3 : ∀ᶠ N : ℕ in Filter.atTop,
      8 * (m : ℝ) * (3 * Real.sqrt (2 * C_v) + 21) ≤ (N : ℝ) ^ ((1 : ℝ) / 400) ∧
      8 * (m : ℝ) * (3 * Real.sqrt (2 * C_v * C_M) + 9 * Real.sqrt C_M) ≤
        (N : ℝ) ^ ((1 : ℝ) / 400) ∧
      quadLdiConst r * (6 * C_v + 36 * Real.sqrt (2 * C_v) + 9) ≤ (N : ℝ) ^ ((1 : ℝ) / 400) ∧
      8 * (m : ℝ) * (2 * Real.sqrt C_4 + 18) ≤ (N : ℝ) ^ ((1 : ℝ) / 400) ∧
      C_B0 * (N : ℝ) ^ (-(1 / 25 : ℝ)) ≤ 1 ∧
      (16 + 3 * C_B) * (N : ℝ) ^ (-(1 / 100 : ℝ)) < 1 := by
    filter_upwards [Filter.eventually_ge_atTop 2,
      eventually_mul_rpow_neg_le (α := 1 / 400) (C := 8 * (m : ℝ) * (3 * Real.sqrt (2 * C_v) + 21))
        (B := 1) (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1 / 400)
        (C := 8 * (m : ℝ) * (3 * Real.sqrt (2 * C_v * C_M) + 9 * Real.sqrt C_M))
        (B := 1) (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1 / 400)
        (C := quadLdiConst r * (6 * C_v + 36 * Real.sqrt (2 * C_v) + 9))
        (B := 1) (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1 / 400) (C := 8 * (m : ℝ) * (2 * Real.sqrt C_4 + 18))
        (B := 1) (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1 / 25) (C := C_B0) (B := 1) (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1 / 100) (C := 16 + 3 * C_B) (B := 1 / 2)
        (by norm_num) (by norm_num)] with N hN2 h1 h2 h3 h4 h5 h6
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine ⟨?_, ?_, ?_, ?_, h5, by linarith⟩
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h1; linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h2; linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h3; linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h4; linarith
  have hAll : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
        ∃ Ω : Set (Fin N × Fin N → ℝ),
          MeasurableSet Ω ∧
          (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) ∧
          ∀ g ∈ Ω, ∀ i : Fin N, (E.isHermitian_mat g).eigenvalues i < 4 := by
    filter_upwards [hEv1, hEv2, hEv3] with N h1 h2 h3 E
    rcases h1 with ⟨hN_max, hN_dob, hc3N, hB_supp, hN_CB, hN_CU, hN_p1, hN_p2, hCgood_le⟩
    rcases h2 with ⟨hΛ_c0, h1800, h576, h91, hN_sq_b, hN_small, hN_b2, hO_Φ, h6_Φ⟩
    rcases h3 with ⟨hL_c, hM_c, hQ_c, hD_c, hCB0, hfinal_lt⟩
    obtain ⟨Ωw, hΩw_m, hΩw_prob, hΩw_good⟩ := hweak N ((le_max_left _ _).trans hN_max) E
    exact largeRe_for_fixed_N E ((le_max_right _ _).trans hN_max) hp1 hm1 hr1 hp_exp rfl rfl
      hm_exp hr_exp hN_dob hc3N (E.hB_op.trans hB_supp) hN_CB hN_CU hN_p1 hN_p2 hCgood_le
      hΛ_c0 h1800 h576 h91 hN_sq_b hN_small hN_b2 hO_Φ h6_Φ hL_c hM_c hQ_c hD_c hCB0 hfinal_lt
      hΩw_m hΩw_prob hΩw_good
  exact Filter.eventually_atTop.mp hAll

end

end ProbabilityTheory
