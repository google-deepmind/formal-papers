module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeLocalBootstrap

/-!
# Uniform Weak Edge Local Semicircle Law (`weak_edge_local_law`)

Assembles the deterministic three-zone resolvent bootstrap (`EdgeLocalBootstrap.lean`) on a
polynomial grid in `{z : ℂ | 3 / 2 ≤ z.re ∧ N ^ (-1 + γ) ≤ z.im ∧ z.im ≤ 2}` with the
high-probability support, row-`ℓ²`, and per-point large-deviation events (`EdgeLocalLdi.lean`,
`EdgeLocalSchur.lean`) to prove the uniform weak edge local semicircle law `weak_edge_local_law`.

## Main Results

* `ProbabilityTheory.weak_edge_local_law`: for every `0 < c₁ ≤ c₂`, `0 ≤ c₃`, `0 < ε`, positive
  moment bounds `C_B, C_M, C_v, C_4`, `0 < γ < 1`, `0 < δ`, and `0 < D`, there exists `N₀` such
  that for every `N ≥ N₀` and every `EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4`, there is a
  measurable event `Ω` with `(Measure.pi E.ν).real Ωᶜ ≤ N ^ (-D)` on which the uniform closeness,
  entrywise, and averaged-trace semicircle bounds hold simultaneously for all `z` with
  `3 / 2 ≤ z.re` and `N ^ (-1 + γ) ≤ z.im ≤ 2`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-! ### Section 1: Per-Point LDI Probability Bound -/

/-- Simplified polynomial upper bound on `(Measure.pi E.ν).real (PointGoodLdi E z τ_L τ_Q τ_D)ᶜ`
at a single grid point `z` with `3 / 2 ≤ z.re` and `0 < z.im ≤ 2`. -/
private lemma prob_compl_pointGoodLdi_grid_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 ζ D : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hm_exp : D + 25 ≤ (m : ℝ) * ζ) (hr_exp : D + 25 ≤ (2 : ℝ) ^ (r - 1) * ζ)
    (hL_c : 8 * (m : ℝ) * (Real.sqrt (6 * C_v) + 9) ≤ (N : ℝ) ^ (ζ / 2))
    (hQ_c : quadLdiConst r * (4 * C_v + 6 * Real.sqrt (6 * C_v) + 27) ≤ (N : ℝ) ^ (ζ / 2))
    (hD_c : 8 * (m : ℝ) * (12 * Real.sqrt C_4 + 54) ≤ (N : ℝ) ^ (ζ / 2))
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) (hz2 : z.im ≤ 2) :
    let ψ (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
    let ψO (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
    (Measure.pi E.ν).real
      (PointGoodLdi E z ((N : ℝ) ^ ζ * ψO z.im) ((N : ℝ) ^ ζ * ψ z.im)
        ((N : ℝ) ^ ζ * ψ z.im))ᶜ ≤
      15 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25)) := by
  intro ψ ψO
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast E.hN
  have hC_v := E.hC_v; have hC_4 := E.hC_4
  have hδ2 : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min E.hε zero_lt_one; positivity
  have hψ_pos : 0 < ψ z.im := by dsimp only [ψ]; positivity
  have hψO_pos : 0 < ψO z.im := by dsimp only [ψO]; positivity
  have hprob := prob_compl_pointGoodLdi_le E (by linarith) hz
    (τ_L := (N : ℝ) ^ ζ * ψO z.im) (τ_Q := (N : ℝ) ^ ζ * ψ z.im) (τ_D := (N : ℝ) ^ ζ * ψ z.im)
    (by positivity) (by positivity) (by positivity) hm hr
  have h4re : 4 / z.re ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hhalf : (N : ℝ) ^ (ζ / 2) / (N : ℝ) ^ ζ = (N : ℝ) ^ (-(ζ / 2)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]; congr 1; ring
  have hpow_2m : ((N : ℝ) ^ (-(ζ / 2))) ^ (2 * m) ≤ (N : ℝ) ^ (-(D + 25)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
    push_cast; linarith only [hm_exp]
  have hpow_2r : ((N : ℝ) ^ (-(ζ / 2))) ^ (2 ^ r) ≤ (N : ℝ) ^ (-(D + 25)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
    have h2r : ((2 ^ r : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (r - 1) := by
      have : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
      exact_mod_cast this
    rw [h2r]; linarith only [hr_exp]
  have hdiag_le : (N : ℝ) ^ (-2 * stage2OffExp ε) ≤ (N : ℝ) ^ (-stage2DiagExp ε) := by
    refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
    rw [stage2OffExp_def, stage2DiagExp_def]; linarith only [hδ2]
  have hL_rat : 8 * (m : ℝ) * (Real.sqrt (2 * C_v * (4 / z.re) / (N * z.im)) +
      3 * (N : ℝ) ^ (-stage2OffExp ε) * (4 / z.re)) / ((N : ℝ) ^ ζ * ψO z.im) ≤
      (N : ℝ) ^ (-(ζ / 2)) := by
    have hs : Real.sqrt (2 * C_v * (4 / z.re) / (N * z.im)) ≤
        Real.sqrt (6 * C_v) * (1 / Real.sqrt (N * z.im)) := by
      have h1 : 2 * C_v * (4 / z.re) / (N * z.im) ≤ (6 * C_v) / (N * z.im) :=
        div_le_div_of_nonneg_right (by nlinarith [h4re, hC_v]) (by positivity)
      exact (Real.sqrt_le_sqrt h1).trans_eq (by
        rw [Real.sqrt_div (by positivity), div_eq_mul_one_div])
    have hb : 3 * (N : ℝ) ^ (-stage2OffExp ε) * (4 / z.re) ≤ 9 * (N : ℝ) ^ (-stage2OffExp ε) := by
      have := mul_le_mul_of_nonneg_left h4re
        (show (0 : ℝ) ≤ 3 * (N : ℝ) ^ (-stage2OffExp ε) by positivity)
      linarith only [this]
    have hnum : Real.sqrt (2 * C_v * (4 / z.re) / (N * z.im)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * (4 / z.re) ≤ (Real.sqrt (6 * C_v) + 9) * ψO z.im := by
      dsimp only [ψO]
      have ha : 0 ≤ Real.sqrt (6 * C_v) * (N : ℝ) ^ (-stage2OffExp ε) := by positivity
      have hb' : 0 ≤ 9 * (1 / Real.sqrt (N * z.im)) := by positivity
      linarith only [hs, hb, ha, hb']
    rw [← hhalf]
    calc 8 * (m : ℝ) * (Real.sqrt (2 * C_v * (4 / z.re) / (N * z.im)) +
            3 * (N : ℝ) ^ (-stage2OffExp ε) * (4 / z.re)) / ((N : ℝ) ^ ζ * ψO z.im)
        ≤ (8 * (m : ℝ) * (Real.sqrt (6 * C_v) + 9) * ψO z.im) / ((N : ℝ) ^ ζ * ψO z.im) :=
          div_le_div_of_nonneg_right (by
            have := mul_le_mul_of_nonneg_left hnum (by positivity : (0 : ℝ) ≤ 8 * (m : ℝ))
            linarith only [this]) (by positivity)
      _ = (8 * (m : ℝ) * (Real.sqrt (6 * C_v) + 9)) / (N : ℝ) ^ ζ := by
          field_simp [hψO_pos.ne']
      _ ≤ (N : ℝ) ^ (ζ / 2) / (N : ℝ) ^ ζ := div_le_div_of_nonneg_right hL_c (by positivity)
  have hQ_rat : quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N))
      (3 * (N : ℝ) ^ (-stage2OffExp ε)) (Real.sqrt ((N : ℝ) * (4 / z.re) / z.im))
      (Real.sqrt ((4 / z.re) / z.im)) (Real.sqrt ((4 / z.re) / z.im)) (4 / z.re) /
      ((N : ℝ) ^ ζ * ψ z.im) ≤ (N : ℝ) ^ (-(ζ / 2)) := by
    rw [quadLdiScale_def]
    have hσ2 : Real.sqrt (2 * C_v / N) ^ 2 = 2 * C_v / N := Real.sq_sqrt (by positivity)
    have ht1 : Real.sqrt (2 * C_v / N) ^ 2 * Real.sqrt ((N : ℝ) * (4 / z.re) / z.im) ≤
        4 * C_v * (1 / Real.sqrt (N * z.im)) := by
      rw [hσ2]
      have hF : Real.sqrt ((N : ℝ) * (4 / z.re) / z.im) ≤ 2 * (N : ℝ) / Real.sqrt (N * z.im) := by
        have h1 : (N : ℝ) * (4 / z.re) / z.im ≤ (4 * (N : ℝ) ^ 2) / (N * z.im) := by
          have heq : (4 * (N : ℝ) ^ 2) / (N * z.im) = (N : ℝ) * 4 / z.im := by
            field_simp [hNpos.ne', hz.ne']
          rw [heq]; exact div_le_div_of_nonneg_right (by nlinarith [h4re, hNpos]) hz.le
        calc Real.sqrt ((N : ℝ) * (4 / z.re) / z.im)
            ≤ Real.sqrt ((4 * (N : ℝ) ^ 2) / (N * z.im)) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt ((2 * (N : ℝ)) ^ 2) / Real.sqrt (N * z.im) := by
              rw [Real.sqrt_div (by positivity)]; congr 2; ring
          _ = 2 * (N : ℝ) / Real.sqrt (N * z.im) := by rw [Real.sqrt_sq (by positivity)]
      calc (2 * C_v / N) * Real.sqrt ((N : ℝ) * (4 / z.re) / z.im)
          ≤ (2 * C_v / N) * (2 * (N : ℝ) / Real.sqrt (N * z.im)) :=
            mul_le_mul_of_nonneg_left hF (by positivity)
        _ = 4 * C_v * (1 / Real.sqrt (N * z.im)) := by field_simp [hNpos.ne']; ring
    have ht2 : Real.sqrt (2 * C_v / N) * (3 * (N : ℝ) ^ (-stage2OffExp ε)) *
        (Real.sqrt ((4 / z.re) / z.im) + Real.sqrt ((4 / z.re) / z.im)) ≤
        6 * Real.sqrt (6 * C_v) * (1 / Real.sqrt (N * z.im)) := by
      have hR : Real.sqrt ((4 / z.re) / z.im) ≤ Real.sqrt (3 / z.im) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h4re hz.le)
      have hb1 : (N : ℝ) ^ (-stage2OffExp ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNge1
        (by rw [stage2OffExp_def]; linarith only [hδ2])
      have hprod : Real.sqrt (2 * C_v / N) * Real.sqrt (3 / z.im) =
          Real.sqrt (6 * C_v) * (1 / Real.sqrt (N * z.im)) := by
        rw [← Real.sqrt_mul (by positivity),
          show (2 * C_v / N) * (3 / z.im) = (6 * C_v) / (N * z.im) by ring,
          Real.sqrt_div (by positivity), div_eq_mul_one_div]
      calc Real.sqrt (2 * C_v / N) * (3 * (N : ℝ) ^ (-stage2OffExp ε)) *
            (Real.sqrt ((4 / z.re) / z.im) + Real.sqrt ((4 / z.re) / z.im))
          ≤ Real.sqrt (2 * C_v / N) * (3 * 1) * (2 * Real.sqrt (3 / z.im)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb1 (by norm_num)) (Real.sqrt_nonneg _))
              (by linarith only [hR]) (by positivity) (by positivity)
        _ = 6 * (Real.sqrt (2 * C_v / N) * Real.sqrt (3 / z.im)) := by ring
        _ = 6 * Real.sqrt (6 * C_v) * (1 / Real.sqrt (N * z.im)) := by rw [hprod]; ring
    have ht3 : (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 * (4 / z.re) ≤
        27 * (N : ℝ) ^ (-stage2DiagExp ε) := by
      have hsq : (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 = 9 * (N : ℝ) ^ (-2 * stage2OffExp ε) := by
        rw [mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num,
          ← Real.rpow_natCast ((N : ℝ) ^ (-stage2OffExp ε)), ← Real.rpow_mul hNpos.le]
        congr 2; push_cast; ring
      rw [hsq]
      calc 9 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / z.re)
          ≤ 9 * (N : ℝ) ^ (-stage2DiagExp ε) * 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiag_le (by norm_num)) h4re
              (by positivity) (by positivity)
        _ = 27 * (N : ℝ) ^ (-stage2DiagExp ε) := by ring
    have hnum : Real.sqrt (2 * C_v / N) ^ 2 * Real.sqrt ((N : ℝ) * (4 / z.re) / z.im) +
        Real.sqrt (2 * C_v / N) * (3 * (N : ℝ) ^ (-stage2OffExp ε)) *
          (Real.sqrt ((4 / z.re) / z.im) + Real.sqrt ((4 / z.re) / z.im)) +
        (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 * (4 / z.re) ≤
        (4 * C_v + 6 * Real.sqrt (6 * C_v) + 27) * ψ z.im := by
      dsimp only [ψ]
      have ha : 0 ≤ (4 * C_v + 6 * Real.sqrt (6 * C_v)) * (N : ℝ) ^ (-stage2DiagExp ε) := by
        positivity
      have hb : 0 ≤ 27 * (1 / Real.sqrt (N * z.im)) := by positivity
      linarith only [ht1, ht2, ht3, ha, hb]
    have hqc_nn : 0 ≤ quadLdiConst r := (quadLdiConst_pos r).le
    rw [← hhalf]
    calc _ ≤ (quadLdiConst r * (4 * C_v + 6 * Real.sqrt (6 * C_v) + 27) * ψ z.im) /
            ((N : ℝ) ^ ζ * ψ z.im) :=
          div_le_div_of_nonneg_right (by
            have := mul_le_mul_of_nonneg_left hnum hqc_nn; linarith only [this]) (by positivity)
      _ = quadLdiConst r * (4 * C_v + 6 * Real.sqrt (6 * C_v) + 27) / (N : ℝ) ^ ζ := by
          field_simp [hψ_pos.ne']
      _ ≤ (N : ℝ) ^ (ζ / 2) / (N : ℝ) ^ ζ := div_le_div_of_nonneg_right hQ_c (by positivity)
  have hD_rat : 8 * (m : ℝ) * (2 * Real.sqrt C_4 * (4 / z.re) / Real.sqrt N +
      18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / z.re)) / ((N : ℝ) ^ ζ * ψ z.im) ≤
      (N : ℝ) ^ (-(ζ / 2)) := by
    have hinvN : 1 / Real.sqrt N ≤ 2 * (1 / Real.sqrt (N * z.im)) := by
      have hsq : Real.sqrt (N * z.im) ≤ 2 * Real.sqrt N := by
        have h4 : (2 : ℝ) * Real.sqrt N = Real.sqrt (4 * N) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [h4]; exact Real.sqrt_le_sqrt (by nlinarith [hz2, hNpos])
      have hdiv : 1 / Real.sqrt N * Real.sqrt (N * z.im) ≤ 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith only [hsq]
      rw [mul_one_div]; exact (le_div_iff₀ (by positivity)).mpr hdiv
    have hd1 : 2 * Real.sqrt C_4 * (4 / z.re) / Real.sqrt N ≤
        12 * Real.sqrt C_4 * (1 / Real.sqrt (N * z.im)) := by
      calc 2 * Real.sqrt C_4 * (4 / z.re) / Real.sqrt N
          = (2 * Real.sqrt C_4 * (4 / z.re)) * (1 / Real.sqrt N) := by ring
        _ ≤ (2 * Real.sqrt C_4 * 3) * (2 * (1 / Real.sqrt (N * z.im))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h4re (by positivity)) hinvN
              (by positivity) (by positivity)
        _ = 12 * Real.sqrt C_4 * (1 / Real.sqrt (N * z.im)) := by ring
    have hd2 : 18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / z.re) ≤
        54 * (N : ℝ) ^ (-stage2DiagExp ε) := by
      calc 18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / z.re)
          ≤ 18 * (N : ℝ) ^ (-stage2DiagExp ε) * 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiag_le (by norm_num)) h4re
              (by positivity) (by positivity)
        _ = 54 * (N : ℝ) ^ (-stage2DiagExp ε) := by ring
    have hnum : 2 * Real.sqrt C_4 * (4 / z.re) / Real.sqrt N +
        18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / z.re) ≤
        (12 * Real.sqrt C_4 + 54) * ψ z.im := by
      dsimp only [ψ]
      have ha : 0 ≤ 12 * Real.sqrt C_4 * (N : ℝ) ^ (-stage2DiagExp ε) := by positivity
      have hb : 0 ≤ 54 * (1 / Real.sqrt (N * z.im)) := by positivity
      linarith only [hd1, hd2, ha, hb]
    rw [← hhalf]
    calc _ ≤ (8 * (m : ℝ) * (12 * Real.sqrt C_4 + 54) * ψ z.im) / ((N : ℝ) ^ ζ * ψ z.im) :=
          div_le_div_of_nonneg_right (by
            have := mul_le_mul_of_nonneg_left hnum (by positivity : (0 : ℝ) ≤ 8 * (m : ℝ))
            linarith only [this]) (by positivity)
      _ = 8 * (m : ℝ) * (12 * Real.sqrt C_4 + 54) / (N : ℝ) ^ ζ := by
          field_simp [hψ_pos.ne']
      _ ≤ (N : ℝ) ^ (ζ / 2) / (N : ℝ) ^ ζ := div_le_div_of_nonneg_right hD_c (by positivity)
  have hL_term : (8 * (m : ℝ) * (Real.sqrt (2 * C_v * (4 / z.re) / (N * z.im)) +
      3 * (N : ℝ) ^ (-stage2OffExp ε) * (4 / z.re)) / ((N : ℝ) ^ ζ * ψO z.im)) ^ (2 * m) ≤
      (N : ℝ) ^ (-(D + 25)) :=
    (pow_le_pow_left₀ (by positivity) hL_rat (2 * m)).trans hpow_2m
  have hQ_term : (quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N))
      (3 * (N : ℝ) ^ (-stage2OffExp ε)) (Real.sqrt ((N : ℝ) * (4 / z.re) / z.im))
      (Real.sqrt ((4 / z.re) / z.im)) (Real.sqrt ((4 / z.re) / z.im)) (4 / z.re) /
      ((N : ℝ) ^ ζ * ψ z.im)) ^ (2 ^ r) ≤ (N : ℝ) ^ (-(D + 25)) :=
    (pow_le_pow_left₀ (div_nonneg (mul_nonneg (quadLdiConst_pos r).le (quadLdiScale_nonneg
      (Real.sqrt_nonneg _) (by positivity) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (by positivity))) (by positivity)) hQ_rat (2 ^ r)).trans hpow_2r
  have hD_term : (8 * (m : ℝ) * (2 * Real.sqrt C_4 * (4 / z.re) / Real.sqrt N +
      18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / z.re)) / ((N : ℝ) ^ ζ * ψ z.im)) ^ (2 * m) ≤
      (N : ℝ) ^ (-(D + 25)) :=
    (pow_le_pow_left₀ (by positivity) hD_rat (2 * m)).trans hpow_2m
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith [hNge1]
  have hp_nn : 0 ≤ (N : ℝ) ^ (-(D + 25)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hL_term (by positivity : (0 : ℝ) ≤ 3 * (N : ℝ) ^ 2)
  have h2 := (mul_le_mul_of_nonneg_left hQ_term (by positivity : (0 : ℝ) ≤ 9 * (N : ℝ))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le_sq (by norm_num)) hp_nn)
  have h3 := (mul_le_mul_of_nonneg_left hD_term (by positivity : (0 : ℝ) ≤ 3 * (N : ℝ))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le_sq (by norm_num)) hp_nn)
  have h15 : 3 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25)) +
      9 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25)) +
      3 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25)) =
      15 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25)) := by ring
  exact hprob.trans (by linarith only [h1, h2, h3, h15])

/-! ### Section 2: Final Dominance and Union-Bound Helpers -/

/-- Absorbs all error terms from `grid_bootstrap_extend` into
`N ^ δ * ((N * η) ^ (-1 / 4) + N ^ (-1 / 6 - stage2Delta ε / 2))`. -/
private lemma weak_edge_local_law_final_dom {N : ℕ} {c₁ ε C_B δ ζ ηmin : ℝ}
    (hN : 0 < N) (hc₁ : 0 < c₁) (hε : 0 < ε) (hC_B : 0 < C_B) (hζ : 0 < ζ)
    (hηmin_pos : 0 < ηmin) (hη_inv : 1 / ηmin ≤ (N : ℝ))
    (hfin_c : (48 + 2 * (768 / min c₁ (1 / 2) + 24) + 16 + 12 + 2 +
      2 * ((C_B + 28) + 2 * (2 * C_B + 756))) * (N : ℝ) ^ (2 * ζ - δ) ≤ 1) :
    ∀ η : ℝ, ηmin ≤ η → η ≤ 2 →
      let c₀ := min c₁ (1 / 2)
      let ψ (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
      let ψO (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
      let B (y : ℝ) : ℝ := (N : ℝ) ^ (3 * ζ) * ψ y
      48 * Real.sqrt (B η) + 2 * (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ η) +
        16 * ((N : ℝ) ^ (2 * ζ) * ψO η) + 6 * (N : ℝ) ^ (-3 : ℤ) +
        (N : ℝ) ^ (-(5 : ℝ) / 6) +
        ((C_B + 28) + 2 * (2 * C_B + 756)) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤
        (N : ℝ) ^ δ * ((N * η) ^ (-(1 : ℝ) / 4) +
          (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2)) := by
  intro η hη_lo hη_hi c₀ ψ ψO B
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc₀_pos : 0 < c₀ := lt_min hc₁ (by norm_num)
  have hδ2 : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min hε zero_lt_one; positivity
  have hη_pos : 0 < η := hηmin_pos.trans_le hη_lo
  set W : ℝ := (N * η) ^ (-(1 : ℝ) / 4) + (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2)
  have hW_pos : 0 < W := by dsimp only [W]; positivity
  have hNη_ge1 : (1 : ℝ) ≤ N * η := by
    have h1 : 1 / η ≤ N := (div_le_div_of_nonneg_left zero_le_one hηmin_pos hη_lo).trans hη_inv
    rw [div_le_iff₀ hη_pos] at h1; linarith
  have hN2ζ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * ζ) := Real.one_le_rpow hNge1 (by positivity)
  have hNη_12 : 1 / Real.sqrt (N * η) ≤ (N * η) ^ (-(1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hNη_ge1 (by norm_num)
  have hsqrt_ψ : Real.sqrt (ψ η) ≤ W := by
    have h1 : Real.sqrt (1 / Real.sqrt (N * η)) = (N * η) ^ (-(1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by positivity),
        ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have h2 : Real.sqrt ((N : ℝ) ^ (-stage2DiagExp ε)) =
        (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le, stage2DiagExp_def]
      congr 1; ring
    have hadd : Real.sqrt (1 / Real.sqrt (N * η) + (N : ℝ) ^ (-stage2DiagExp ε)) ≤
        Real.sqrt (1 / Real.sqrt (N * η)) + Real.sqrt ((N : ℝ) ^ (-stage2DiagExp ε)) := by
      rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      nlinarith [Real.sqrt_nonneg (1 / Real.sqrt (N * η)),
        Real.sqrt_nonneg ((N : ℝ) ^ (-stage2DiagExp ε))]
    dsimp only [ψ, W]; linarith only [hadd, h1, h2]
  have htB : Real.sqrt (B η) ≤ (N : ℝ) ^ (2 * ζ) * W := by
    have h1 : Real.sqrt ((N : ℝ) ^ (3 * ζ)) ≤ (N : ℝ) ^ (2 * ζ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
    dsimp only [B]; rw [Real.sqrt_mul (by positivity)]
    exact mul_le_mul h1 hsqrt_ψ (Real.sqrt_nonneg _) (by positivity)
  have htψ : ψ η ≤ W := by
    have hd : (N : ℝ) ^ (-stage2DiagExp ε) ≤ (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 (by rw [stage2DiagExp_def]; linarith only [hδ2])
    dsimp only [ψ, W]; linarith only [hNη_12, hd]
  have htψO : ψO η ≤ W := by
    have ho : (N : ℝ) ^ (-stage2OffExp ε) ≤ (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 (by rw [stage2OffExp_def]; linarith only [hδ2])
    dsimp only [ψO, W]; linarith only [hNη_12, ho]
  have hN_half_le : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * W := by
    have h1 : (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) ≤ (N * η) ^ (-(1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hη_hi, hNpos]) (by norm_num)
    have h2 : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) := by
      rw [Real.mul_rpow (by norm_num) hNpos.le]
      have h24 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-(1 : ℝ) / 4) := by
        have hlt : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
            (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 4 ≤ 1)
        rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by norm_num),
          ← div_eq_mul_inv, one_le_div (by positivity)]
        exact hlt
      have hN4 : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
      calc (N : ℝ) ^ (-(1 : ℝ) / 2) = 1 * (N : ℝ) ^ (-(1 : ℝ) / 2) := (one_mul _).symm
        _ ≤ (2 * (2 : ℝ) ^ (-(1 : ℝ) / 4)) * (N : ℝ) ^ (-(1 : ℝ) / 4) :=
            mul_le_mul h24 hN4 (by positivity) (by positivity)
        _ = 2 * ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
    have hW_ge : (N * η) ^ (-(1 : ℝ) / 4) ≤ W := le_add_of_nonneg_right (by positivity)
    linarith only [h1, h2, hW_ge]
  have ht3 : (N : ℝ) ^ (-3 : ℤ) ≤ 2 * ((N : ℝ) ^ (2 * ζ) * W) := by
    have h1 : (N : ℝ) ^ (-3 : ℤ) ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [show (N : ℝ) ^ (-3 : ℤ) = (N : ℝ) ^ (-3 : ℝ) by norm_cast]
      exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
    exact h1.trans (hN_half_le.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hW_pos.le hN2ζ_ge1) (by norm_num)))
  have ht56 : (N : ℝ) ^ (-(5 : ℝ) / 6) ≤ 2 * ((N : ℝ) ^ (2 * ζ) * W) :=
    (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)).trans
      (hN_half_le.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hW_pos.le hN2ζ_ge1) (by norm_num)))
  have ht23 : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤ 2 * ((N : ℝ) ^ (2 * ζ) * W) :=
    (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith [lt_min hε zero_lt_one])).trans
      (hN_half_le.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hW_pos.le hN2ζ_ge1) (by norm_num)))
  set C_fin : ℝ := 48 + 2 * (768 / c₀ + 24) + 16 + 12 + 2 +
    2 * ((C_B + 28) + 2 * (2 * C_B + 756))
  have hsum :
      48 * Real.sqrt (B η) + 2 * (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ η) +
        16 * ((N : ℝ) ^ (2 * ζ) * ψO η) + 6 * (N : ℝ) ^ (-3 : ℤ) +
        (N : ℝ) ^ (-(5 : ℝ) / 6) +
        ((C_B + 28) + 2 * (2 * C_B + 756)) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤
      C_fin * ((N : ℝ) ^ (2 * ζ) * W) := by
    have ha := mul_le_mul_of_nonneg_left htB (by norm_num : (0 : ℝ) ≤ 48)
    have hb := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htψ (show (0 : ℝ) ≤ (N : ℝ) ^ (2 * ζ) by positivity))
      (show (0 : ℝ) ≤ 2 * (768 / c₀ + 24) by positivity)
    have hc := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htψO (show (0 : ℝ) ≤ (N : ℝ) ^ (2 * ζ) by positivity))
      (by norm_num : (0 : ℝ) ≤ 16)
    have hd := mul_le_mul_of_nonneg_left ht3 (by norm_num : (0 : ℝ) ≤ 6)
    have he := mul_le_mul_of_nonneg_left ht23
      (show (0 : ℝ) ≤ (C_B + 28) + 2 * (2 * C_B + 756) by positivity)
    have hsum_eq : 48 * ((N : ℝ) ^ (2 * ζ) * W) +
        2 * (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * W) +
        16 * ((N : ℝ) ^ (2 * ζ) * W) + 6 * (2 * ((N : ℝ) ^ (2 * ζ) * W)) +
        2 * ((N : ℝ) ^ (2 * ζ) * W) +
        ((C_B + 28) + 2 * (2 * C_B + 756)) * (2 * ((N : ℝ) ^ (2 * ζ) * W)) =
        C_fin * ((N : ℝ) ^ (2 * ζ) * W) := by dsimp only [C_fin]; ring
    linarith only [ha, hb, hc, hd, ht56, he, hsum_eq]
  calc _ ≤ C_fin * ((N : ℝ) ^ (2 * ζ) * W) := hsum
    _ = (C_fin * (N : ℝ) ^ (2 * ζ - δ)) * ((N : ℝ) ^ δ * W) := by
        have : (N : ℝ) ^ (2 * ζ - δ) * (N : ℝ) ^ δ = (N : ℝ) ^ (2 * ζ) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        have heq : C_fin * ((N : ℝ) ^ (2 * ζ) * W) =
            C_fin * ((N : ℝ) ^ (2 * ζ - δ) * (N : ℝ) ^ δ * W) := by rw [this]
        rw [heq]; ring
    _ ≤ 1 * ((N : ℝ) ^ δ * W) := mul_le_mul_of_nonneg_right hfin_c (by positivity)
    _ = (N : ℝ) ^ δ * W := one_mul _

/-- Union-bound probability estimate `(Measure.pi E.ν).real Ωᶜ ≤ N ^ (-D)` for the intersection of
`supportEvent`, `RowL2Bdd`, and the Zone 2 / Zone 1 grid `PointGoodLdi` events. -/
private lemma weak_edge_local_law_prob {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 ζ D ηmin : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hE_top_ge : (16 : ℝ) ≤ 4000 * (N : ℝ) ^ ((5 : ℝ) / 6))
    (hηmin_pos : 0 < ηmin) (hηmin_le2 : ηmin ≤ 2)
    {m r m_row : ℕ} (hm1 : 1 ≤ m) (hr1 : 1 ≤ r) (hm_row1 : 1 ≤ m_row)
    (hm_exp : D + 25 ≤ (m : ℝ) * ζ) (hr_exp : D + 25 ≤ (2 : ℝ) ^ (r - 1) * ζ)
    (hm_row_exp : D + 5 ≤ (m_row : ℝ) / 3)
    (hL_c : 8 * (m : ℝ) * (Real.sqrt (6 * C_v) + 9) ≤ (N : ℝ) ^ (ζ / 2))
    (hQ_c : quadLdiConst r * (4 * C_v + 6 * Real.sqrt (6 * C_v) + 27) ≤ (N : ℝ) ^ (ζ / 2))
    (hD_c : 8 * (m : ℝ) * (12 * Real.sqrt C_4 + 54) ≤ (N : ℝ) ^ (ζ / 2))
    (hrow_c : 8 * (m_row : ℝ) * (2 * Real.sqrt C_4 + 18) ≤ (N : ℝ) ^ ((1 : ℝ) / 6))
    (hgrid_p : (300000 : ℝ) * (N : ℝ) ^ (-10 : ℝ) ≤ 1 / 2)
    (hrow_p : (3 : ℝ) * (N : ℝ) ^ (-4 : ℝ) ≤ 1 / 2) :
    let h := (N : ℝ) ^ (-6 : ℤ)
    let E_top := 4000 * (N : ℝ) ^ ((5 : ℝ) / 6)
    let K₂ := Nat.ceil ((E_top - 16) / h)
    let K₁ := Nat.ceil ((16 - 3 / 2) / h)
    let Kη := Nat.ceil ((2 - ηmin) / h)
    let ψ (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
    let ψO (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
    let Ω_Z2 : Set (Fin N × Fin N → ℝ) :=
      ⋂ (j : Fin (K₂ + 1)) (k : Fin (Kη + 1)),
        let ηk := natGrid ηmin 2 h k.val
        PointGoodLdi E ⟨natGrid 16 E_top h j.val, ηk⟩
          ((N : ℝ) ^ ζ * ψO ηk) ((N : ℝ) ^ ζ * ψ ηk) ((N : ℝ) ^ ζ * ψ ηk)
    let Ω_Z1 : Set (Fin N × Fin N → ℝ) :=
      ⋂ (j : Fin (K₁ + 1)) (k : Fin (Kη + 1)),
        let ηk := natGrid ηmin 2 h k.val
        PointGoodLdi E ⟨natGrid (3 / 2) 16 h j.val, ηk⟩
          ((N : ℝ) ^ ζ * ψO ηk) ((N : ℝ) ^ ζ * ψ ηk) ((N : ℝ) ^ ζ * ψ ηk)
    (Measure.pi E.ν).real (supportEvent E ∩ RowL2Bdd E ∩ Ω_Z2 ∩ Ω_Z1)ᶜ ≤ (N : ℝ) ^ (-D) := by
  intro h E_top K₂ K₁ Kη ψ ψO Ω_Z2 Ω_Z1
  let _ := E.hν_prob
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast E.hN
  have hh_pos : 0 < h := by positivity
  have hC_4 := E.hC_4
  have hδ2 : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min E.hε zero_lt_one; positivity
  have hcompl_sub : (supportEvent E ∩ RowL2Bdd E ∩ Ω_Z2 ∩ Ω_Z1)ᶜ ⊆
      (supportEvent E)ᶜ ∪ (RowL2Bdd E)ᶜ ∪ Ω_Z2ᶜ ∪ Ω_Z1ᶜ := by
    intro g hg
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, not_and_or, Set.mem_union] at hg ⊢
    tauto
  have hP0 : (Measure.pi E.ν).real (supportEvent E)ᶜ = 0 := prob_compl_supportEvent E
  have hP_row : (Measure.pi E.ν).real (RowL2Bdd E)ᶜ ≤ (1 / 2) * (N : ℝ) ^ (-D) := by
    have h1 := prob_compl_rowL2Bdd_le E hm_row1
    have hsq_le : 1 / Real.sqrt N ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
    have h2off_le : (N : ℝ) ^ (-2 * stage2OffExp ε) ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
      rw [stage2OffExp_def]; linarith only [hδ2]
    have hbase : 8 * (m_row : ℝ) * (2 * Real.sqrt C_4 / Real.sqrt N +
        18 * (N : ℝ) ^ (-2 * stage2OffExp ε)) ≤ (N : ℝ) ^ (-(1 : ℝ) / 6) := by
      have hsum : 2 * Real.sqrt C_4 / Real.sqrt N + 18 * (N : ℝ) ^ (-2 * stage2OffExp ε) ≤
          (2 * Real.sqrt C_4 + 18) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
        rw [div_eq_mul_one_div]
        have ha := mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt C_4)
        have hb := mul_le_mul_of_nonneg_left h2off_le (by norm_num : (0 : ℝ) ≤ 18)
        linarith only [ha, hb]
      calc 8 * (m_row : ℝ) * (2 * Real.sqrt C_4 / Real.sqrt N +
            18 * (N : ℝ) ^ (-2 * stage2OffExp ε))
          ≤ (8 * (m_row : ℝ) * (2 * Real.sqrt C_4 + 18)) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
            have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 8 * (m_row : ℝ))
            linarith only [this]
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ (-(1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hrow_c (by positivity)
        _ = (N : ℝ) ^ (-(1 : ℝ) / 6) := by rw [← Real.rpow_add hNpos]; congr 1; ring
    have hpow : (8 * (m_row : ℝ) * (2 * Real.sqrt C_4 / Real.sqrt N +
        18 * (N : ℝ) ^ (-2 * stage2OffExp ε))) ^ (2 * m_row) ≤ (N : ℝ) ^ (-(D + 5)) := by
      calc _ ≤ ((N : ℝ) ^ (-(1 : ℝ) / 6)) ^ (2 * m_row) :=
            pow_le_pow_left₀ (by positivity) hbase _
        _ = (N : ℝ) ^ (-(1 : ℝ) / 6 * ((2 * m_row : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        _ ≤ (N : ℝ) ^ (-(D + 5)) := Real.rpow_le_rpow_of_exponent_le hNge1
            (by push_cast; linarith only [hm_row_exp])
    have heq_row : (N : ℝ) * (N : ℝ) ^ (-(D + 5)) = (N : ℝ) ^ (-4 : ℝ) * (N : ℝ) ^ (-D) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
    calc (Measure.pi E.ν).real (RowL2Bdd E)ᶜ
        ≤ 3 * (N : ℝ) * (N : ℝ) ^ (-(D + 5)) :=
          h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = (3 * (N : ℝ) ^ (-4 : ℝ)) * (N : ℝ) ^ (-D) := by linarith only [heq_row]
      _ ≤ (1 / 2) * (N : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right hrow_p (by positivity)
  have hP_Z2 : (Measure.pi E.ν).real Ω_Z2ᶜ ≤
      ((K₂ + 1 : ℕ) : ℝ) * ((Kη + 1 : ℕ) : ℝ) * (15 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25))) := by
    have hsub : Ω_Z2ᶜ ⊆ ⋃ p : Fin (K₂ + 1) × Fin (Kη + 1),
        (let ηk := natGrid ηmin 2 h p.2.val
        PointGoodLdi E ⟨natGrid 16 E_top h p.1.val, ηk⟩
          ((N : ℝ) ^ ζ * ψO ηk) ((N : ℝ) ^ ζ * ψ ηk) ((N : ℝ) ^ ζ * ψ ηk))ᶜ := by
      intro g hg
      simp only [Ω_Z2, Set.mem_compl_iff, Set.mem_iInter, not_forall] at hg
      rcases hg with ⟨j, k, hjk⟩
      exact Set.mem_iUnion.mpr ⟨(j, k), hjk⟩
    calc (Measure.pi E.ν).real Ω_Z2ᶜ
        ≤ (Measure.pi E.ν).real _ := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ p : Fin (K₂ + 1) × Fin (Kη + 1),
            (Measure.pi E.ν).real (let ηk := natGrid ηmin 2 h p.2.val
              PointGoodLdi E ⟨natGrid 16 E_top h p.1.val, ηk⟩
                ((N : ℝ) ^ ζ * ψO ηk) ((N : ℝ) ^ ζ * ψ ηk) ((N : ℝ) ^ ζ * ψ ηk))ᶜ :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : Fin (K₂ + 1) × Fin (Kη + 1), (15 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25))) :=
          Finset.sum_le_sum fun p _ ↦
            prob_compl_pointGoodLdi_grid_le E hm1 hr1 hm_exp hr_exp hL_c hQ_c hD_c
              (by linarith [(natGrid_mem hE_top_ge hh_pos.le p.1.val).1])
              (hηmin_pos.trans_le (natGrid_mem hηmin_le2 hh_pos.le p.2.val).1)
              (natGrid_mem hηmin_le2 hh_pos.le p.2.val).2
      _ = ((K₂ + 1 : ℕ) : ℝ) * ((Kη + 1 : ℕ) : ℝ) *
            (15 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25))) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
  have hP_Z1 : (Measure.pi E.ν).real Ω_Z1ᶜ ≤
      ((K₁ + 1 : ℕ) : ℝ) * ((Kη + 1 : ℕ) : ℝ) * (15 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25))) := by
    have hsub : Ω_Z1ᶜ ⊆ ⋃ p : Fin (K₁ + 1) × Fin (Kη + 1),
        (let ηk := natGrid ηmin 2 h p.2.val
        PointGoodLdi E ⟨natGrid (3 / 2) 16 h p.1.val, ηk⟩
          ((N : ℝ) ^ ζ * ψO ηk) ((N : ℝ) ^ ζ * ψ ηk) ((N : ℝ) ^ ζ * ψ ηk))ᶜ := by
      intro g hg
      simp only [Ω_Z1, Set.mem_compl_iff, Set.mem_iInter, not_forall] at hg
      rcases hg with ⟨j, k, hjk⟩
      exact Set.mem_iUnion.mpr ⟨(j, k), hjk⟩
    calc (Measure.pi E.ν).real Ω_Z1ᶜ
        ≤ (Measure.pi E.ν).real _ := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ p : Fin (K₁ + 1) × Fin (Kη + 1),
            (Measure.pi E.ν).real (let ηk := natGrid ηmin 2 h p.2.val
              PointGoodLdi E ⟨natGrid (3 / 2) 16 h p.1.val, ηk⟩
                ((N : ℝ) ^ ζ * ψO ηk) ((N : ℝ) ^ ζ * ψ ηk) ((N : ℝ) ^ ζ * ψ ηk))ᶜ :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : Fin (K₁ + 1) × Fin (Kη + 1), (15 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25))) :=
          Finset.sum_le_sum fun p _ ↦
            prob_compl_pointGoodLdi_grid_le E hm1 hr1 hm_exp hr_exp hL_c hQ_c hD_c
              (natGrid_mem (by norm_num : (3 / 2 : ℝ) ≤ 16) hh_pos.le p.1.val).1
              (hηmin_pos.trans_le (natGrid_mem hηmin_le2 hh_pos.le p.2.val).1)
              (natGrid_mem hηmin_le2 hh_pos.le p.2.val).2
      _ = ((K₁ + 1 : ℕ) : ℝ) * ((Kη + 1 : ℕ) : ℝ) *
            (15 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25))) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
  have hh_inv : h⁻¹ = (N : ℝ) ^ 6 := by
    dsimp only [h]; rw [← _root_.zpow_neg, show -(-6 : ℤ) = ((6 : ℕ) : ℤ) by norm_num, zpow_natCast]
  have hK2_le : ((K₂ + 1 : ℕ) : ℝ) ≤ 4500 * (N : ℝ) ^ 7 := by
    have hceil : (K₂ : ℝ) < (E_top - 16) / h + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) hh_pos.le)
    have hdiv : (E_top - 16) / h ≤ 4000 * (N : ℝ) ^ 7 := by
      have hN56 : (N : ℝ) ^ ((5 : ℝ) / 6) ≤ (N : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num : (5 : ℝ) / 6 ≤ 1)
      calc (E_top - 16) / h ≤ (4000 * (N : ℝ)) / h :=
            div_le_div_of_nonneg_right (by dsimp only [E_top]; linarith) hh_pos.le
        _ = 4000 * (N : ℝ) ^ 7 := by rw [div_eq_mul_inv, hh_inv]; ring
    have hN7 : (2 : ℝ) ≤ 500 * (N : ℝ) ^ 7 := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ hNge1; linarith
    push_cast; linarith only [hceil, hdiv, hN7]
  have hK1_le : ((K₁ + 1 : ℕ) : ℝ) ≤ 20 * (N : ℝ) ^ 6 := by
    have hceil : (K₁ : ℝ) < (16 - 3 / 2) / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiv : (16 - 3 / 2) / h = (29 / 2) * (N : ℝ) ^ 6 := by
      rw [div_eq_mul_inv, hh_inv]; ring
    have hN6 : (2 : ℝ) ≤ (11 / 2) * (N : ℝ) ^ 6 := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ hNge1; linarith
    push_cast; linarith only [hceil, hdiv, hN6]
  have hKη_le : ((Kη + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) ^ 6 := by
    have hceil : (Kη : ℝ) < (2 - ηmin) / h + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) hh_pos.le)
    have hdiv : (2 - ηmin) / h ≤ 2 * (N : ℝ) ^ 6 := by
      calc (2 - ηmin) / h ≤ 2 / h := div_le_div_of_nonneg_right (by linarith) hh_pos.le
        _ = 2 * (N : ℝ) ^ 6 := by rw [div_eq_mul_inv, hh_inv]
    have hN6 : (2 : ℝ) ≤ 2 * (N : ℝ) ^ 6 := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ hNge1; linarith
    push_cast; linarith only [hceil, hdiv, hN6]
  have hgrid_tot : (Measure.pi E.ν).real Ω_Z2ᶜ + (Measure.pi E.ν).real Ω_Z1ᶜ ≤
      (1 / 2) * (N : ℝ) ^ (-D) := by
    have hN67 : (N : ℝ) ^ 6 ≤ (N : ℝ) ^ 7 := by
      have : (N : ℝ) ^ 7 = (N : ℝ) ^ 6 * (N : ℝ) := by ring
      nlinarith [pow_nonneg hNpos.le 6, hNge1]
    have hcard : (((K₂ + 1 : ℕ) : ℝ) + ((K₁ + 1 : ℕ) : ℝ)) * ((Kη + 1 : ℕ) : ℝ) ≤
        20000 * (N : ℝ) ^ 13 := by
      have hsum : ((K₂ + 1 : ℕ) : ℝ) + ((K₁ + 1 : ℕ) : ℝ) ≤ 5000 * (N : ℝ) ^ 7 := by
        linarith only [hK2_le, hK1_le, hN67]
      calc _ ≤ (5000 * (N : ℝ) ^ 7) * (4 * (N : ℝ) ^ 6) :=
            mul_le_mul hsum hKη_le (by positivity) (by positivity)
        _ = 20000 * (N : ℝ) ^ 13 := by ring
    have hpt_nn : 0 ≤ 15 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25)) := by positivity
    have heq13 : (N : ℝ) ^ 13 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25))) =
        (N : ℝ) ^ (-10 : ℝ) * (N : ℝ) ^ (-D) := by
      rw [show (N : ℝ) ^ 13 = (N : ℝ) ^ (13 : ℝ) by norm_cast,
        show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1; ring
    calc (Measure.pi E.ν).real Ω_Z2ᶜ + (Measure.pi E.ν).real Ω_Z1ᶜ
        ≤ (((K₂ + 1 : ℕ) : ℝ) + ((K₁ + 1 : ℕ) : ℝ)) * ((Kη + 1 : ℕ) : ℝ) *
            (15 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25))) := by linarith only [hP_Z2, hP_Z1]
      _ ≤ (20000 * (N : ℝ) ^ 13) * (15 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 25))) :=
          mul_le_mul_of_nonneg_right hcard hpt_nn
      _ = (300000 * (N : ℝ) ^ (-10 : ℝ)) * (N : ℝ) ^ (-D) := by linarith only [heq13]
      _ ≤ (1 / 2) * (N : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right hgrid_p (by positivity)
  calc (Measure.pi E.ν).real (supportEvent E ∩ RowL2Bdd E ∩ Ω_Z2 ∩ Ω_Z1)ᶜ
      ≤ (Measure.pi E.ν).real ((supportEvent E)ᶜ ∪ (RowL2Bdd E)ᶜ ∪ Ω_Z2ᶜ ∪ Ω_Z1ᶜ) :=
        measureReal_mono hcompl_sub (measure_ne_top _ _)
    _ ≤ (Measure.pi E.ν).real ((supportEvent E)ᶜ ∪ (RowL2Bdd E)ᶜ ∪ Ω_Z2ᶜ) +
          (Measure.pi E.ν).real Ω_Z1ᶜ := measureReal_union_le _ _
    _ ≤ (Measure.pi E.ν).real ((supportEvent E)ᶜ ∪ (RowL2Bdd E)ᶜ) +
          (Measure.pi E.ν).real Ω_Z2ᶜ + (Measure.pi E.ν).real Ω_Z1ᶜ :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ (Measure.pi E.ν).real (supportEvent E)ᶜ + (Measure.pi E.ν).real (RowL2Bdd E)ᶜ +
          (Measure.pi E.ν).real Ω_Z2ᶜ + (Measure.pi E.ν).real Ω_Z1ᶜ :=
        add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
    _ ≤ (N : ℝ) ^ (-D) := by linarith only [hP0, hP_row, hgrid_tot]

/-! ### Section 3: Main Theorem (`weak_edge_local_law`) -/

/-- **Uniform weak edge local semicircle law** for generalized Wigner ensembles satisfying
`EdgeEnsembleHyp`: for any `0 < γ < 1`, `δ > 0`, and `D > 0`, there is a threshold `N₀` such that
for all `N ≥ N₀` and any `EdgeEnsembleHyp`, there exists a measurable event `Ω` of probability at
least `1 - N ^ (-D)` on which the uniform closeness, entrywise, and averaged-trace semicircle
estimates hold simultaneously across `{z : ℂ | 3 / 2 ≤ z.re ∧ N ^ (-1 + γ) ≤ z.im ≤ 2}`. -/
theorem weak_edge_local_law
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ δ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (_hc₃ : 0 ≤ c₃) (hε : 0 < ε)
    (hC_B : 0 < C_B) (_hC_M : 0 < C_M) (_hC_v : 0 < C_v) (_hC_4 : 0 < C_4)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ) (_hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
      ∃ Ω : Set (Fin N × Fin N → ℝ),
        MeasurableSet Ω ∧
        (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) ∧
        ∀ g ∈ Ω, ∀ z : ℂ, 3 / 2 ≤ z.re → (N : ℝ) ^ (-1 + γ) ≤ z.im → z.im ≤ 2 →
          (∀ i j : Fin N, z.re * ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖ ≤ 1 / 50) ∧
          (∀ i j : Fin N, ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖ ≤
            (N : ℝ) ^ δ * ((N * z.im) ^ (-(1 : ℝ) / 4) +
              (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2))) ∧
          ‖(N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z‖ ≤
            (N : ℝ) ^ δ * ((N * z.im) ^ (-(1 : ℝ) / 4) +
              (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2)) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set c₀ : ℝ := min c₁ (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc₁ (by norm_num)
  have hδ2 : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min hε zero_lt_one; positivity
  have hstage1_pos : 0 < stage1OffExp ε := by
    rw [stage1OffExp_def]; have := lt_min hε zero_lt_one; positivity
  set ζ : ℝ := min (δ / 8) (min (γ / 16) (min (stage2Delta ε / 8) (1 / 128)))
  have hζ : 0 < ζ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hζ_δ : ζ ≤ δ / 8 := min_le_left _ _
  have hζ_γ : ζ ≤ γ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hζ_2 : ζ ≤ stage2Delta ε / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hζ_128 : ζ ≤ 1 / 128 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set m : ℕ := Nat.ceil ((D + 25) / ζ) + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_exp : D + 25 ≤ (m : ℝ) * ζ := by
    have h1 : (D + 25) / ζ ≤ (m : ℝ) := by
      have := Nat.le_ceil ((D + 25) / ζ); push_cast [m]; linarith
    exact (div_le_iff₀ hζ).mp h1
  set r : ℕ := Nat.ceil ((D + 25) / ζ) + 1
  have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have hr_exp : D + 25 ≤ (2 : ℝ) ^ (r - 1) * ζ := by
    have hpow : ((r - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
      have hnat : r - 1 ≤ 2 ^ (r - 1) := (Nat.lt_two_pow_self (n := r - 1)).le
      exact_mod_cast hnat
    have h1 : (D + 25) / ζ ≤ ((r - 1 : ℕ) : ℝ) := by
      have : r - 1 = Nat.ceil ((D + 25) / ζ) := Nat.add_sub_cancel _ 1
      rw [this]; exact Nat.le_ceil _
    exact (div_le_iff₀ hζ).mp (h1.trans hpow)
  set m_row : ℕ := Nat.ceil (3 * (D + 5)) + 1
  have hm_row1 : 1 ≤ m_row := Nat.succ_le_succ (Nat.zero_le _)
  have hm_row_exp : D + 5 ≤ (m_row : ℝ) / 3 := by
    have h1 : 3 * (D + 5) ≤ (m_row : ℝ) := by
      have := Nat.le_ceil (3 * (D + 5)); push_cast [m_row]; linarith
    linarith
  set C_R_all : ℝ := (C_M + Real.sqrt C_M) + 2 + c₃ +
    c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 12 * c₂ + 360 * c₂ + 8 * C_v +
    2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (3 * C_M) + C_M * Real.sqrt 3 + 2
  set C_B_all : ℝ := 19 * ((24 + 2500 * (3 * 768 / c₀) ^ 2 + 6 * (768 / c₀) ^ 2) + 3 * c₃ + 56)
  set C_fin : ℝ := 48 + 2 * (768 / c₀ + 24) + 16 + 12 + 2 +
    2 * ((C_B + 28) + 2 * (2 * C_B + 756))
  set C_const : ℝ := max (max C_R_all (Real.sqrt (3 * C_M) + 1)) (max C_B_all
    (max (8 * (m : ℝ) * (Real.sqrt (6 * C_v) + 9))
      (max (quadLdiConst r * (4 * C_v + 6 * Real.sqrt (6 * C_v) + 27))
        (8 * (m : ℝ) * (12 * Real.sqrt C_4 + 54)))))
  have hEv1 : ∀ᶠ N : ℕ in Filter.atTop,
      2 ≤ N ∧
      (16 : ℝ) ≤ 4000 * (N : ℝ) ^ ((5 : ℝ) / 6) ∧
      (N : ℝ) ^ (-1 + γ) ≤ 2 ∧
      (N : ℝ) ^ (-6 : ℤ) ≤ (N : ℝ) ^ (-1 + γ) / 4 ∧
      4 * (c₃ + c₀) ≤ c₀ * N ∧
      c₃ / N ≤ min (c₀ / 10 ^ 7) (1 / 100) := by
    filter_upwards [Filter.eventually_ge_atTop 2,
      eventually_mul_rpow_neg_le (α := (5 : ℝ) / 6) (C := 16) (B := 4000)
        (by norm_num) (by norm_num),
      eventually_mul_rpow_neg_le (α := 1 - γ) (C := 1) (B := 2) (by linarith) (by norm_num),
      eventually_mul_rpow_neg_le (α := 5 + γ) (C := 4) (B := 1) (by linarith) (by norm_num),
      eventually_mul_rpow_neg_le (α := 1) (C := 4 * (c₃ + c₀)) (B := c₀) zero_lt_one hc₀_pos,
      eventually_mul_rpow_neg_le (α := 1) (C := c₃) (B := min (c₀ / 10 ^ 7) (1 / 100)) zero_lt_one
        (lt_min (by positivity) (by norm_num))] with N hN2 h1 h2 h3 h4 h5
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine ⟨hN2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h1; linarith
    · simpa only [one_mul, show -(1 - γ) = -1 + γ by ring] using h2
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      have hmul : (N : ℝ) ^ (-6 : ℤ) * 4 =
          (4 * (N : ℝ) ^ (-(5 + γ))) * (N : ℝ) ^ (-1 + γ) := by
        rw [show (N : ℝ) ^ (-6 : ℤ) = (N : ℝ) ^ (-6 : ℝ) by norm_cast,
          mul_assoc, ← Real.rpow_add hNpos, mul_comm _ 4]
        congr 2; ring
      rw [hmul]
      exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq (one_mul _)
    · rw [Real.rpow_neg_one, mul_inv_le_iff₀ hNpos] at h4; linarith
    · rwa [Real.rpow_neg_one, ← div_eq_mul_inv] at h5
  have hEv2 : ∀ᶠ N : ℕ in Filter.atTop,
      C_B * (N : ℝ) ^ (-stage1OffExp ε) + 9 * (N : ℝ) ^ (-stage2OffExp ε) ≤
        min (c₀ / 10 ^ 7) (1 / 8) ∧
      C_B * (N : ℝ) ^ (-stage1OffExp ε) + C_M / Real.sqrt N ≤ (N : ℝ) ^ ((5 : ℝ) / 6) ∧
      C_const ≤ (N : ℝ) ^ (ζ / 2) ∧
      4000 * (N : ℝ) ^ ((5 : ℝ) / 6) * (6 * (N : ℝ) ^ (-3 : ℤ)) ≤ 1 / 200 ∧
      8 * (m_row : ℝ) * (2 * Real.sqrt C_4 + 18) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) ∧
      (300000 : ℝ) * (N : ℝ) ^ (-10 : ℝ) ≤ 1 / 2 ∧
      (3 : ℝ) * (N : ℝ) ^ (-4 : ℝ) ≤ 1 / 2 := by
    have hM_min : 0 < min (c₀ / 10 ^ 7) (1 / 8) := lt_min (by positivity) (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop 2,
      eventually_mul_rpow_neg_le (α := stage1OffExp ε) (C := C_B)
        (B := min (c₀ / 10 ^ 7) (1 / 8) / 2) hstage1_pos (by positivity),
      eventually_mul_rpow_neg_le (α := stage2OffExp ε) (C := 9)
        (B := min (c₀ / 10 ^ 7) (1 / 8) / 2) (by rw [stage2OffExp_def]; linarith) (by positivity),
      eventually_mul_rpow_neg_le (α := stage1OffExp ε + 5 / 6) (C := C_B) (B := 1 / 2)
        (by positivity) (by norm_num),
      eventually_mul_rpow_neg_le (α := (4 : ℝ) / 3) (C := C_M) (B := 1 / 2)
        (by norm_num) (by norm_num),
      eventually_mul_rpow_neg_le (α := ζ / 2) (C := C_const) (B := 1) (by positivity) zero_lt_one,
      eventually_mul_rpow_neg_le (α := (13 : ℝ) / 6) (C := 24000) (B := 1 / 200)
        (by norm_num) (by norm_num),
      eventually_mul_rpow_neg_le (α := (1 : ℝ) / 6)
        (C := 8 * (m_row : ℝ) * (2 * Real.sqrt C_4 + 18)) (B := 1) (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le (α := 10) (C := 300000) (B := 1 / 2) (by norm_num) (by norm_num),
      eventually_mul_rpow_neg_le (α := 4) (C := 3) (B := 1 / 2) (by norm_num) (by norm_num)]
      with N hN2 h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine ⟨by linarith, ?_, ?_, ?_, ?_, h8, h9⟩
    · have h3' : C_B * (N : ℝ) ^ (-stage1OffExp ε) ≤ (1 / 2) * (N : ℝ) ^ ((5 : ℝ) / 6) := by
        have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 6))
        rw [mul_assoc, ← Real.rpow_add hNpos] at this
        simpa only [show -(stage1OffExp ε + 5 / 6) + 5 / 6 = -stage1OffExp ε by ring] using this
      have h4' : C_M / Real.sqrt N ≤ (1 / 2) * (N : ℝ) ^ ((5 : ℝ) / 6) := by
        have := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 6))
        rw [mul_assoc, ← Real.rpow_add hNpos, show -((4 : ℝ) / 3) + 5 / 6 = -((1 : ℝ) / 2) by ring,
          Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at this
        exact this
      linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h5; linarith
    · convert h6 using 1
      rw [show (N : ℝ) ^ (-3 : ℤ) = (N : ℝ) ^ (-3 : ℝ) by norm_cast]
      have : 4000 * (N : ℝ) ^ ((5 : ℝ) / 6) * (6 * (N : ℝ) ^ (-3 : ℝ)) =
          24000 * ((N : ℝ) ^ ((5 : ℝ) / 6) * (N : ℝ) ^ (-3 : ℝ)) := by ring
      rw [this, ← Real.rpow_add hNpos]; congr 2; ring
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h7; linarith
  have hEv3 : ∀ᶠ N : ℕ in Filter.atTop,
      let ηmin := (N : ℝ) ^ (-1 + γ)
      let ψ (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
      let ψO (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
      let B (y : ℝ) : ℝ := (N : ℝ) ^ (3 * ζ) * ψ y
      14 * ((N : ℝ) ^ (2 * ζ) * ψ ηmin) + 24 * ((N : ℝ) ^ (2 * ζ) * ψO ηmin) ≤ 1 / 100 ∧
      (N : ℝ) ^ (2 * ζ) * ψ ηmin ≤ 1 ∧
      B ηmin ≤ 1 / 1000000 ∧
      24 * Real.sqrt (B ηmin) + (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ ηmin) +
        8 * ((N : ℝ) ^ (2 * ζ) * ψO ηmin) + 6 * (N : ℝ) ^ (-3 : ℤ) ≤
        min (c₀ / 10000) (1 / 800) ∧
      14 * ((N : ℝ) ^ (2 * ζ) * ψ 2) + 24 * ((N : ℝ) ^ (2 * ζ) * ψO 2) ≤
        16 * min (c₀ / 10000) (1 / 800) ∧
      8 * (N : ℝ) ^ (-3 : ℤ) ≤ Real.sqrt (B 2) ∧
      C_fin * (N : ℝ) ^ (2 * ζ - δ) ≤ 1 := by
    set β : ℝ := min (γ / 4) (1 / 16)
    have hβ : 0 < β := lt_min (by positivity) (by norm_num)
    have hβ_γ : β ≤ γ / 4 := min_le_left _ _
    have hβ_16 : β ≤ 1 / 16 := min_le_right _ _
    set A_thr : ℝ := min (min (c₀ / 10000) (1 / 800)) (1 / 100)
    have hA_thr : 0 < A_thr := lt_min (lt_min (by positivity) (by norm_num)) (by norm_num)
    set M_lin : ℝ := 2 * (768 / c₀ + 24) + 48
    filter_upwards [Filter.eventually_ge_atTop 2,
      eventually_mul_rpow_neg_le (α := β) (C := 2) (B := 1 / 1000000) hβ (by norm_num),
      eventually_mul_rpow_neg_le (α := β / 2) (C := 24 * Real.sqrt 2) (B := A_thr / 3)
        (by positivity) (by positivity),
      eventually_mul_rpow_neg_le (α := β) (C := M_lin) (B := A_thr / 3) hβ (by positivity),
      eventually_mul_rpow_neg_le (α := 3) (C := 6) (B := A_thr / 3) (by norm_num) (by positivity),
      eventually_mul_rpow_neg_le (α := (11 : ℝ) / 4) (C := 16) (B := 1) (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le (α := δ - 2 * ζ) (C := C_fin) (B := 1) (by linarith) zero_lt_one]
      with N hN2 h1 h2 h3 h4 h5 h6
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    set ηmin := (N : ℝ) ^ (-1 + γ)
    set ψ : ℝ → ℝ := fun y ↦ 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
    set ψO : ℝ → ℝ := fun y ↦ 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
    set B : ℝ → ℝ := fun y ↦ (N : ℝ) ^ (3 * ζ) * ψ y
    have hNη : (N : ℝ) * ηmin = (N : ℝ) ^ γ := by
      dsimp only [ηmin]; conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hinv_sq : 1 / Real.sqrt (N * ηmin) = (N : ℝ) ^ (-(γ / 2)) := by
      rw [hNη, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le, one_div, ← Real.rpow_neg hNpos.le]
      congr 1; ring
    have hB_le : B ηmin ≤ 2 * (N : ℝ) ^ (-β) := by
      dsimp only [B, ψ]; rw [hinv_sq, mul_add, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      have ha : (N : ℝ) ^ (3 * ζ + -(γ / 2)) ≤ (N : ℝ) ^ (-β) :=
        Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
      have hb : (N : ℝ) ^ (3 * ζ + -stage2DiagExp ε) ≤ (N : ℝ) ^ (-β) :=
        Real.rpow_le_rpow_of_exponent_le hNge1 (by rw [stage2DiagExp_def]; linarith)
      linarith only [ha, hb]
    have hψO_le : (N : ℝ) ^ (2 * ζ) * ψO ηmin ≤ 2 * (N : ℝ) ^ (-β) := by
      dsimp only [ψO]; rw [hinv_sq, mul_add, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      have ha : (N : ℝ) ^ (2 * ζ + -(γ / 2)) ≤ (N : ℝ) ^ (-β) :=
        Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
      have hb : (N : ℝ) ^ (2 * ζ + -stage2OffExp ε) ≤ (N : ℝ) ^ (-β) :=
        Real.rpow_le_rpow_of_exponent_le hNge1 (by rw [stage2OffExp_def]; linarith)
      linarith only [ha, hb]
    have hψ_le_ψO : ψ ηmin ≤ ψO ηmin := add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hNge1
      (by rw [stage2DiagExp_def, stage2OffExp_def]; linarith))
    have hψ_le : (N : ℝ) ^ (2 * ζ) * ψ ηmin ≤ 2 * (N : ℝ) ^ (-β) :=
      (mul_le_mul_of_nonneg_left hψ_le_ψO (by positivity)).trans hψO_le
    have hη2 : ηmin ≤ 2 := by
      have : (N : ℝ) ^ (-1 + γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNge1 (by linarith)
      linarith
    have hψ2_le : (N : ℝ) ^ (2 * ζ) * ψ 2 ≤ 2 * (N : ℝ) ^ (-β) := by
      have hle : ψ 2 ≤ ψ ηmin := add_le_add (one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hη2 hNpos.le))) le_rfl
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hψ_le
    have hψO2_le : (N : ℝ) ^ (2 * ζ) * ψO 2 ≤ 2 * (N : ℝ) ^ (-β) := by
      have hle : ψO 2 ≤ ψO ηmin := add_le_add (one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hη2 hNpos.le))) le_rfl
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hψO_le
    have hsqrtB : 24 * Real.sqrt (B ηmin) ≤ A_thr / 3 := by
      calc 24 * Real.sqrt (B ηmin) ≤ 24 * Real.sqrt (2 * (N : ℝ) ^ (-β)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB_le) (by norm_num)
        _ = 24 * Real.sqrt 2 * (N : ℝ) ^ (-(β / 2)) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ (-β)),
              ← Real.rpow_mul hNpos.le]
            ring_nf
        _ ≤ A_thr / 3 := h2
    have hlin_b : (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ ηmin) +
        8 * ((N : ℝ) ^ (2 * ζ) * ψO ηmin) ≤ A_thr / 3 := by
      have h1' := mul_le_mul_of_nonneg_left hψ_le (show (0 : ℝ) ≤ 768 / c₀ + 24 by positivity)
      have h2' := mul_le_mul_of_nonneg_left hψO_le (by norm_num : (0 : ℝ) ≤ 8)
      have h3' : ((768 / c₀ + 24) * 2 + 8 * 2) * (N : ℝ) ^ (-β) ≤ M_lin * (N : ℝ) ^ (-β) :=
        mul_le_mul_of_nonneg_right (by dsimp only [M_lin]; linarith) (by positivity)
      linarith only [h1', h2', h3', h3]
    have hlin_2 : 14 * ((N : ℝ) ^ (2 * ζ) * ψ ηmin) +
        24 * ((N : ℝ) ^ (2 * ζ) * ψO ηmin) ≤ A_thr / 3 := by
      have h1' := mul_le_mul_of_nonneg_left hψ_le (by norm_num : (0 : ℝ) ≤ 14)
      have h2' := mul_le_mul_of_nonneg_left hψO_le (by norm_num : (0 : ℝ) ≤ 24)
      have h3' : (14 * 2 + 24 * 2) * (N : ℝ) ^ (-β) ≤ M_lin * (N : ℝ) ^ (-β) :=
        mul_le_mul_of_nonneg_right (by
          dsimp only [M_lin]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 768) hc₀_pos.le])
          (by positivity)
      linarith only [h1', h2', h3', h3]
    have hlin_top : 14 * ((N : ℝ) ^ (2 * ζ) * ψ 2) +
        24 * ((N : ℝ) ^ (2 * ζ) * ψO 2) ≤ A_thr / 3 := by
      have h1' := mul_le_mul_of_nonneg_left hψ2_le (by norm_num : (0 : ℝ) ≤ 14)
      have h2' := mul_le_mul_of_nonneg_left hψO2_le (by norm_num : (0 : ℝ) ≤ 24)
      have h3' : (14 * 2 + 24 * 2) * (N : ℝ) ^ (-β) ≤ M_lin * (N : ℝ) ^ (-β) :=
        mul_le_mul_of_nonneg_right (by
          dsimp only [M_lin]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 768) hc₀_pos.le])
          (by positivity)
      linarith only [h1', h2', h3', h3]
    have hN3_le : 6 * (N : ℝ) ^ (-3 : ℤ) ≤ A_thr / 3 := by
      simpa only [show (N : ℝ) ^ (-3 : ℤ) = (N : ℝ) ^ (-3 : ℝ) by norm_cast] using h4
    have hB2_low : 8 * (N : ℝ) ^ (-3 : ℤ) ≤ Real.sqrt (B 2) := by
      have h1_low : (1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ Real.sqrt (B 2) := by
        have hN3ζ : (1 : ℝ) ≤ (N : ℝ) ^ (3 * ζ) := Real.one_le_rpow hNge1 (by positivity)
        have hB2_ge : (1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ B 2 := by
          have hsq2 : Real.sqrt (N * 2) ≤ 2 * Real.sqrt N := by
            have h4 : (2 : ℝ) * Real.sqrt N = Real.sqrt (4 * N) := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            rw [h4]; exact Real.sqrt_le_sqrt (by linarith)
          have hinv2 : (1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 / Real.sqrt (N * 2) := by
            rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hNpos.le,
              ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_eq_mul_one_div,
              show (1 / 2 : ℝ) * (1 / Real.sqrt N) = 1 / (2 * Real.sqrt N) by ring]
            exact one_div_le_one_div_of_le (by positivity) hsq2
          exact (hinv2.trans (le_add_of_nonneg_right (by positivity))).trans
            (le_mul_of_one_le_left (by positivity) hN3ζ)
        have hsq_half : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        calc (1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 4)
            ≤ Real.sqrt (1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right hsq_half (by positivity)
          _ = Real.sqrt ((1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ (-(1 : ℝ) / 2)),
                ← Real.rpow_mul hNpos.le]
              congr 2; ring
          _ ≤ Real.sqrt (B 2) := Real.sqrt_le_sqrt hB2_ge
      have h8 : 8 * (N : ℝ) ^ (-3 : ℤ) ≤ (1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
        rw [show (N : ℝ) ^ (-3 : ℤ) = (N : ℝ) ^ (-3 : ℝ) by norm_cast]
        have := mul_le_mul_of_nonneg_right h5
          (by positivity : (0 : ℝ) ≤ (1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 4))
        have hadd : (N : ℝ) ^ (-((11 : ℝ) / 4)) * (N : ℝ) ^ (-(1 : ℝ) / 4) =
            (N : ℝ) ^ (-3 : ℝ) := by rw [← Real.rpow_add hNpos]; congr 1; ring
        have heq : 16 * (N : ℝ) ^ (-((11 : ℝ) / 4)) * ((1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 4)) =
            8 * (N : ℝ) ^ (-3 : ℝ) := by
          rw [show 16 * (N : ℝ) ^ (-((11 : ℝ) / 4)) * ((1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 4)) =
            8 * ((N : ℝ) ^ (-((11 : ℝ) / 4)) * (N : ℝ) ^ (-(1 : ℝ) / 4)) by ring, hadd]
        linarith only [this, heq]
      exact h8.trans h1_low
    have hA_le1 : A_thr ≤ min (c₀ / 10000) (1 / 800) := min_le_left _ _
    have hA_le2 : A_thr ≤ 1 / 100 := min_le_right _ _
    refine ⟨by linarith only [hlin_2, hA_le2, hA_thr],
      hψ_le.trans (h1.trans (by norm_num)),
      hB_le.trans h1,
      by linarith only [hsqrtB, hlin_b, hN3_le, hA_le1],
      by linarith only [hlin_top, hA_le1, hA_thr],
      hB2_low, ?_⟩
    simpa only [show -(δ - 2 * ζ) = 2 * ζ - δ by ring] using h6
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hEv1.and (hEv2.and hEv3))
  refine ⟨N₀, fun N hN E ↦ ?_⟩
  obtain ⟨⟨hN2, hE_top_ge, hηmin_le2, hh_le_η, hN_dob, hc3N⟩,
    ⟨hB_supp, hH_supp, hC_all, hstep_2, hrow_c, hgrid_p, hrow_p⟩,
    ⟨hsmall_2, hψ_le1, hB_le6, hsmall_1_3, hsmall_1_4, hsmall_1_5, hfin_c⟩⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast E.hN
  set ηmin : ℝ := (N : ℝ) ^ (-1 + γ)
  have hηmin_pos : 0 < ηmin := by positivity
  have hη_inv : 1 / ηmin ≤ (N : ℝ) := by
    dsimp only [ηmin]
    rw [one_div, ← Real.rpow_neg hNpos.le]
    conv_rhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
  set h : ℝ := (N : ℝ) ^ (-6 : ℤ)
  have hh_pos : 0 < h := by positivity
  set E_top : ℝ := 4000 * (N : ℝ) ^ ((5 : ℝ) / 6)
  set K₂ : ℕ := Nat.ceil ((E_top - 16) / h)
  set K₁ : ℕ := Nat.ceil ((16 - 3 / 2) / h)
  set Kη : ℕ := Nat.ceil ((2 - ηmin) / h)
  set ψ : ℝ → ℝ := fun y ↦ 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
  set ψO : ℝ → ℝ := fun y ↦ 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
  let Ω_Z2 : Set (Fin N × Fin N → ℝ) :=
    ⋂ (j : Fin (K₂ + 1)) (k : Fin (Kη + 1)),
      let ηk := natGrid ηmin 2 h k.val
      PointGoodLdi E ⟨natGrid 16 E_top h j.val, ηk⟩
        ((N : ℝ) ^ ζ * ψO ηk) ((N : ℝ) ^ ζ * ψ ηk) ((N : ℝ) ^ ζ * ψ ηk)
  let Ω_Z1 : Set (Fin N × Fin N → ℝ) :=
    ⋂ (j : Fin (K₁ + 1)) (k : Fin (Kη + 1)),
      let ηk := natGrid ηmin 2 h k.val
      PointGoodLdi E ⟨natGrid (3 / 2) 16 h j.val, ηk⟩
        ((N : ℝ) ^ ζ * ψO ηk) ((N : ℝ) ^ ζ * ψ ηk) ((N : ℝ) ^ ζ * ψ ηk)
  let Ω : Set (Fin N × Fin N → ℝ) := supportEvent E ∩ RowL2Bdd E ∩ Ω_Z2 ∩ Ω_Z1
  have hmeas_Ω : MeasurableSet Ω := by
    refine (((measurableSet_supportEvent E).inter (measurableSet_rowL2Bdd E)).inter ?_).inter ?_
    · exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦
        measurableSet_pointGoodLdi E
          (z := ⟨natGrid 16 E_top h j.val, natGrid ηmin 2 h k.val⟩)
          (hηmin_pos.trans_le (natGrid_mem hηmin_le2 hh_pos.le k.val).1).ne' _ _ _
    · exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦
        measurableSet_pointGoodLdi E
          (z := ⟨natGrid (3 / 2) 16 h j.val, natGrid ηmin 2 h k.val⟩)
          (hηmin_pos.trans_le (natGrid_mem hηmin_le2 hh_pos.le k.val).1).ne' _ _ _
  have hNζ_half_le : (N : ℝ) ^ (ζ / 2) ≤ (N : ℝ) ^ ζ :=
    Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
  have hC_R : C_R_all ≤ (N : ℝ) ^ ζ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hC_all.trans hNζ_half_le)
  have hC_O : Real.sqrt (3 * C_M) + 1 ≤ (N : ℝ) ^ ζ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (hC_all.trans hNζ_half_le)
  have hB_bound : C_B_all ≤ (N : ℝ) ^ ζ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hC_all.trans hNζ_half_le)
  have hL_c : 8 * (m : ℝ) * (Real.sqrt (6 * C_v) + 9) ≤ (N : ℝ) ^ (ζ / 2) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hC_all
  have hQ_c : quadLdiConst r * (4 * C_v + 6 * Real.sqrt (6 * C_v) + 27) ≤ (N : ℝ) ^ (ζ / 2) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hC_all
  have hD_c : 8 * (m : ℝ) * (12 * Real.sqrt C_4 + 54) ≤ (N : ℝ) ^ (ζ / 2) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hC_all
  have hprob_Ω : (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) :=
    weak_edge_local_law_prob E hE_top_ge hηmin_pos hηmin_le2 hm1 hr1 hm_row1 hm_exp hr_exp
      hm_row_exp hL_c hQ_c hD_c hrow_c hgrid_p hrow_p
  have hfinal_dom := weak_edge_local_law_final_dom E.hN hc₁ hε hC_B hζ hηmin_pos hη_inv hfin_c
  refine ⟨Ω, hmeas_Ω, hprob_Ω, fun g hg ↦ ?_⟩
  rcases hg with ⟨⟨⟨hg_supp, hg_row⟩, hg_Z2⟩, hg_Z1⟩
  have hB_op : ‖E.blockTotal g‖ ≤ min (c₀ / 10 ^ 7) (1 / 8) :=
    (l2_opNorm_blockTotal_le hg_supp).trans hB_supp
  have hH_op : ‖E.mat g‖ ≤ 4 * (N : ℝ) ^ ((5 : ℝ) / 6) :=
    (l2_opNorm_mat_le_of_support hg_supp).trans (by linarith only [hH_supp])
  have hZ2_ldi : ∀ (j : Fin (K₂ + 1)) (k : Fin (Kη + 1)),
      let ηk := natGrid ηmin 2 h k.val
      g ∈ PointGoodLdi E ⟨natGrid 16 E_top h j.val, ηk⟩
        ((N : ℝ) ^ ζ * ψO ηk) ((N : ℝ) ^ ζ * ψ ηk) ((N : ℝ) ^ ζ * ψ ηk) := fun j k ↦ by
    simp only [Ω_Z2, Set.mem_iInter] at hg_Z2; exact hg_Z2 j k
  have hZ1_ldi : ∀ (j : Fin (K₁ + 1)) (k : Fin (Kη + 1)),
      let ηk := natGrid ηmin 2 h k.val
      g ∈ PointGoodLdi E ⟨natGrid (3 / 2) 16 h j.val, ηk⟩
        ((N : ℝ) ^ ζ * ψO ηk) ((N : ℝ) ^ ζ * ψ ηk) ((N : ℝ) ^ ζ * ψ ηk) := fun j k ↦ by
    simp only [Ω_Z1, Set.mem_iInter] at hg_Z1; exact hg_Z1 j k
  exact grid_bootstrap_extend E hN2 hg_supp hg_row hB_op hH_op hc3N hN_dob hζ hE_top_ge
    hηmin_pos hηmin_le2 hη_inv hh_le_η hC_R hC_O hB_bound hsmall_2 hstep_2
    ⟨hψ_le1, hB_le6, hsmall_1_3, hsmall_1_4, hsmall_1_5⟩ hfinal_dom hZ2_ldi hZ1_ldi

end

end ProbabilityTheory
