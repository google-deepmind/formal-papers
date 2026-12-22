module

public import PaperLib.Probability.RandomMatrixUniversality.StrongLocalCore

/-!
# Strong Local Semicircle Law Stage-0 and Grid-to-Box Transfer

Under standard Lean axioms, stage-0 weak-to-strong initialization (`strongLocal_stage0_bad_le`)
and continuous
grid-to-box transfer (`strongLocal_grid_to_box`) exporting simultaneously entrywise, universal
averaged, and sharp outside-spectrum averaged resolvent bounds on `|z.re| ≤ E₀, ηm ≤ z.im ≤ η₀`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

private lemma sq_add3_le (x y w : ℝ) : (x + y + w) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - w), sq_nonneg (w - x)]

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma grid_caseA_bound {RK A₁ u B D : ℝ} (hR : 0 ≤ RK) (hA₁ : 1 ≤ A₁) (hu : 0 ≤ u)
    (hB : 0 < B) (hD : 0 < D) (hsm : D ≤ 4 * Real.sqrt RK)
    (hR2 : RK ≤ 4 * A₁ * u * Real.sqrt RK + A₁ * (u ^ 2 + B ^ 2)) :
    5 * Real.sqrt RK ≤ 2880 * A₁ ^ 2 * (u + B ^ 2 / D) := by
  have hsqR : Real.sqrt RK ≤ 6 * A₁ * (u + B) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Real.sq_sqrt hR]
    have hamgm : 4 * A₁ * u * Real.sqrt RK ≤ RK / 2 + 8 * A₁ ^ 2 * u ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt RK - 4 * A₁ * u), Real.mul_self_sqrt hR]
    have hA12 : A₁ ≤ A₁ ^ 2 := by nlinarith
    have h1 : RK ≤ 18 * A₁ ^ 2 * u ^ 2 + 2 * A₁ * B ^ 2 := by
      have : A₁ * u ^ 2 ≤ A₁ ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hA12 (sq_nonneg u)
      linarith
    have hB12 : 2 * A₁ * B ^ 2 ≤ 36 * A₁ ^ 2 * B ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)
    nlinarith [sq_nonneg u, sq_nonneg B, mul_nonneg hu hB.le]
  rcases le_or_gt B u with hBu | huB
  · have : 5 * Real.sqrt RK ≤ 60 * A₁ * u := by nlinarith
    nlinarith [div_nonneg (sq_nonneg B) hD.le]
  · have hB_le : B ≤ 48 * A₁ * (B ^ 2 / D) := by
      rw [mul_div_assoc', le_div_iff₀ hD]
      have hD48 : D ≤ 48 * A₁ * B := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hD48 hB.le]
    have : 5 * Real.sqrt RK ≤ 60 * A₁ * B := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hB_le (by positivity : 0 ≤ 60 * A₁)
    nlinarith [div_nonneg (sq_nonneg B) hD.le]

private lemma grid_to_box_avg_univ {Sz Szg Im_zg D_z D_zg RK Q Nη8 u B lip Nζ Nηg_inv : ℝ}
    (hB : 0 < B) (hu : 0 < u) (hIm : 0 ≤ Im_zg) (hNηg : 0 < Nηg_inv)
    (hQ1 : 1 ≤ Q) (hNη8 : 1 ≤ Nη8) (h1N : 1 ≤ Nζ) (hRnn : 0 ≤ RK)
    (hDzp : 0 < D_z) (hDgp : 0 < D_zg) (h2im : 2 * Im_zg ≤ D_zg)
    (hsD_ge : D_z / 2 ≤ D_zg) (hNη_inv : Nηg_inv ≤ 2 * u) (hlip_u : lip ≤ u / 2)
    (huR : u / 2 ≤ Real.sqrt RK) (hSz : Sz ≤ Szg + lip)
    (hg5 : Szg ≤ 5 * Real.sqrt RK) (hgD : Szg ≤ 20 * RK / D_zg)
    (hRK_le : RK ≤ 3 * Q * (Im_zg * Nηg_inv + 16 * Nη8 * u ^ 2 + B ^ 2))
    (hC2 : 2880 * (48 * Q * Nη8) ^ 2 * 2 ≤ Nζ / 2) :
    Sz ≤ Nζ * (u + B ^ 2 / D_z) := by
  set A₁ : ℝ := 48 * Q * Nη8
  have hA₁1 : 1 ≤ A₁ := by dsimp only [A₁]; nlinarith
  have hRA₁ : RK ≤ A₁ * (Im_zg * Nηg_inv + u ^ 2 + B ^ 2) := by
    refine hRK_le.trans ?_
    have h1 : 3 * Q ≤ A₁ := by dsimp only [A₁]; nlinarith
    have h2 : 3 * Q * (16 * Nη8) = A₁ := by dsimp only [A₁]; ring
    nlinarith [mul_nonneg hIm hNηg.le, sq_nonneg u, sq_nonneg B]
  have hmain : Szg ≤ 2880 * A₁ ^ 2 * (u + B ^ 2 / D_zg) := by
    rcases le_or_gt D_zg (4 * Real.sqrt RK) with hsm | hbg
    · have hR2 : RK ≤ 4 * A₁ * u * Real.sqrt RK + A₁ * (u ^ 2 + B ^ 2) := by
        have him4 : Im_zg * Nηg_inv ≤ 4 * u * Real.sqrt RK := by
          have h1 : Im_zg ≤ 2 * Real.sqrt RK := by linarith
          calc Im_zg * Nηg_inv ≤ (2 * Real.sqrt RK) * (2 * u) :=
                mul_le_mul h1 hNη_inv hNηg.le (by positivity)
            _ = 4 * u * Real.sqrt RK := by ring
        nlinarith [hRA₁]
      exact hg5.trans (grid_caseA_bound hRnn hA₁1 hu.le hB hDgp hsm hR2)
    · refine hgD.trans ?_
      have h1 : 20 * RK / D_zg ≤ 20 * A₁ * (Im_zg * Nηg_inv / D_zg) +
          20 * A₁ * (u ^ 2 / D_zg) + 20 * A₁ * (B ^ 2 / D_zg) := by
        have hnum := mul_le_mul_of_nonneg_left hRA₁ (by norm_num : (0 : ℝ) ≤ 20)
        have hdiv := div_le_div_of_nonneg_right hnum hDgp.le
        refine hdiv.trans_eq ?_; ring
      have ht1 : Im_zg * Nηg_inv / D_zg ≤ u := by
        rw [div_le_iff₀ hDgp]
        calc Im_zg * Nηg_inv ≤ (D_zg / 2) * (2 * u) :=
              mul_le_mul (by linarith) hNη_inv hNηg.le (by positivity)
          _ = u * D_zg := by ring
      have ht2 : u ^ 2 / D_zg ≤ u := by rw [div_le_iff₀ hDgp]; nlinarith
      have hA12 : A₁ ≤ A₁ ^ 2 := by nlinarith
      have h1a := mul_le_mul_of_nonneg_left ht1 (by linarith : 0 ≤ 20 * A₁)
      have h1b := mul_le_mul_of_nonneg_left ht2 (by linarith : 0 ≤ 20 * A₁)
      nlinarith [div_nonneg (sq_nonneg B) hDgp.le]
  have hDtr : B ^ 2 / D_zg ≤ 2 * (B ^ 2 / D_z) := by
    rw [mul_div_assoc', div_le_div_iff₀ hDgp hDzp]; nlinarith [sq_nonneg B]
  have htri : Sz ≤ 2880 * A₁ ^ 2 * 2 * (u + B ^ 2 / D_z) + lip := by
    nlinarith [div_nonneg (sq_nonneg B) hDzp.le]
  have hA_bd : 2880 * A₁ ^ 2 * 2 * (u + B ^ 2 / D_z) ≤ (Nζ / 2) * (u + B ^ 2 / D_z) :=
    mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hL_bd : lip ≤ (Nζ / 2) * (u + B ^ 2 / D_z) := by
    nlinarith [div_nonneg (sq_nonneg B) hDzp.le]
  linarith

private lemma grid_to_box_avg_out {Sz Szg Im_zg D_zg RK Q Nη8 B lip Nζ N ηg zim κ E₀ ηt : ℝ}
    (hNp : 0 < N) (hηgp : 0 < ηg) (hz : 0 < zim) (hκp : 0 < κ) (hQnn : 0 ≤ Q)
    (hNη8 : 1 ≤ Nη8) (h1N : 1 ≤ Nζ) (hη_half : zim / 2 ≤ ηg) (hκE : κ ≤ E₀ + ηt)
    (hIm_nn : 0 ≤ Im_zg) (him_g : Im_zg ≤ 3 * zim / Real.sqrt (κ + zim))
    (hDg_lo : Real.sqrt ((κ + zim) / 2) ≤ D_zg) (hSz : Sz ≤ Szg + lip)
    (hgD : Szg ≤ 20 * RK / D_zg)
    (hRK_le : RK ≤ 3 * Q * (Im_zg / (N * ηg) + 16 * Nη8 * (N * zim)⁻¹ ^ 2 + B ^ 2))
    (hhs_N : lip ≤ N⁻¹ / (4 * (E₀ + ηt))) (hC3 : 2000 * Q * Nη8 ≤ Nζ / 2) :
    Sz ≤ Nζ * ((N * κ)⁻¹ + ((N * zim) ^ 2 * Real.sqrt κ)⁻¹ + B ^ 2 / Real.sqrt κ) := by
  have hrt_p : 0 < Real.sqrt ((κ + zim) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hrt_eq : Real.sqrt ((κ + zim) / 2) = Real.sqrt (κ + zim) / Real.sqrt 2 :=
    Real.sqrt_div (by linarith) 2
  have hstep : 20 * RK / D_zg ≤
      60 * Q * (Im_zg / (N * ηg) + 16 * Nη8 * (N * zim)⁻¹ ^ 2 + B ^ 2) /
        Real.sqrt ((κ + zim) / 2) :=
    div_le_div₀ (by positivity) (by linarith [hRK_le]) hrt_p hDg_lo
  have ht1 : Im_zg / (N * ηg) / Real.sqrt ((κ + zim) / 2) ≤ 12 * (N * κ)⁻¹ := by
    have h1 : Im_zg / (N * ηg) ≤ 6 / (N * Real.sqrt (κ + zim)) := by
      calc Im_zg / (N * ηg)
          ≤ (3 * zim / Real.sqrt (κ + zim)) / (N * (zim / 2)) :=
            div_le_div₀ (by positivity) him_g (by positivity)
              (mul_le_mul_of_nonneg_left hη_half hNp.le)
        _ = 6 / (N * Real.sqrt (κ + zim)) := by
            field_simp [hNp.ne', hz.ne', (Real.sqrt_pos.mpr (by linarith : 0 < κ + zim)).ne']
            ring
    calc Im_zg / (N * ηg) / Real.sqrt ((κ + zim) / 2)
        ≤ (6 / (N * Real.sqrt (κ + zim))) / (Real.sqrt (κ + zim) / Real.sqrt 2) := by
          rw [← hrt_eq]; exact div_le_div_of_nonneg_right h1 hrt_p.le
      _ = 6 * Real.sqrt 2 / (N * (κ + zim)) := by
          have hsq := Real.mul_self_sqrt (by linarith : 0 ≤ κ + zim)
          field_simp [hNp.ne', (Real.sqrt_pos.mpr (by linarith : 0 < κ + zim)).ne',
            (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; nlinarith
      _ ≤ 12 * (N * κ)⁻¹ := by
          rw [← div_eq_mul_inv]
          exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (by nlinarith)
  have hrt_κ : Real.sqrt κ / Real.sqrt 2 ≤ Real.sqrt ((κ + zim) / 2) := by
    rw [hrt_eq]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg 2)
  have ht2 : (N * zim)⁻¹ ^ 2 / Real.sqrt ((κ + zim) / 2) ≤
      2 * ((N * zim) ^ 2 * Real.sqrt κ)⁻¹ := by
    refine (div_le_div_of_nonneg_left (sq_nonneg _)
      (div_pos (Real.sqrt_pos.mpr hκp) (Real.sqrt_pos.mpr zero_lt_two)) hrt_κ).trans ?_
    rw [div_div_eq_mul_div, inv_pow, div_eq_mul_inv, mul_inv, mul_comm _ (Real.sqrt 2), mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq2 (by positivity)
  have ht3 : B ^ 2 / Real.sqrt ((κ + zim) / 2) ≤ 2 * (B ^ 2 / Real.sqrt κ) := by
    refine (div_le_div_of_nonneg_left (sq_nonneg _)
      (div_pos (Real.sqrt_pos.mpr hκp) (Real.sqrt_pos.mpr zero_lt_two)) hrt_κ).trans ?_
    rw [div_div_eq_mul_div, mul_comm (B ^ 2), mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hsq2 (by positivity)
  have hdiv_g : 20 * RK / D_zg ≤
      2000 * Q * Nη8 * ((N * κ)⁻¹ + ((N * zim) ^ 2 * Real.sqrt κ)⁻¹ + B ^ 2 / Real.sqrt κ) := by
    refine hstep.trans ?_
    rw [mul_div_assoc, add_div, add_div, mul_div_assoc (16 * _), mul_add, mul_add, mul_add,
      mul_add]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · have h1 := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 60 * Q)
      have hc : 720 * Q ≤ 2000 * Q * Nη8 := by nlinarith
      exact h1.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq' (by ring))
    · have h2 := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ 60 * Q * (16 * Nη8))
      have hc : 1920 * Q * Nη8 ≤ 2000 * Q * Nη8 := by nlinarith
      rw [← mul_assoc]
      calc 60 * Q * (16 * Nη8) * ((N * zim)⁻¹ ^ 2 / Real.sqrt ((κ + zim) / 2))
          ≤ 60 * Q * (16 * Nη8) * (2 * ((N * zim) ^ 2 * Real.sqrt κ)⁻¹) := h2
        _ = 1920 * Q * Nη8 * ((N * zim) ^ 2 * Real.sqrt κ)⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    · have h3 := mul_le_mul_of_nonneg_left ht3 (by positivity : 0 ≤ 60 * Q)
      have hc : 120 * Q ≤ 2000 * Q * Nη8 := by nlinarith
      calc 60 * Q * (B ^ 2 / Real.sqrt ((κ + zim) / 2))
          ≤ 60 * Q * (2 * (B ^ 2 / Real.sqrt κ)) := h3
        _ = 120 * Q * (B ^ 2 / Real.sqrt κ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  have hA_bd : 2000 * Q * Nη8 *
      ((N * κ)⁻¹ + ((N * zim) ^ 2 * Real.sqrt κ)⁻¹ + B ^ 2 / Real.sqrt κ) ≤
      (Nζ / 2) * ((N * κ)⁻¹ + ((N * zim) ^ 2 * Real.sqrt κ)⁻¹ + B ^ 2 / Real.sqrt κ) :=
    mul_le_mul_of_nonneg_right hC3 (by positivity)
  have hL_bd : lip ≤
      (Nζ / 2) * ((N * κ)⁻¹ + ((N * zim) ^ 2 * Real.sqrt κ)⁻¹ + B ^ 2 / Real.sqrt κ) := by
    have hEη : 0 < E₀ + ηt := hκp.trans_le hκE
    have h1 : N⁻¹ / (4 * (E₀ + ηt)) ≤ (N * κ)⁻¹ / 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv N κ, mul_assoc]
      have h2 : (4 * (E₀ + ηt))⁻¹ ≤ κ⁻¹ * 2⁻¹ := by
        rw [← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]; linarith
      exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hNp.le)
    have h2 : (N * κ)⁻¹ ≤ (N * κ)⁻¹ + ((N * zim) ^ 2 * Real.sqrt κ)⁻¹ + B ^ 2 / Real.sqrt κ := by
      linarith [show 0 ≤ ((N * zim) ^ 2 * Real.sqrt κ)⁻¹ + B ^ 2 / Real.sqrt κ by positivity]
    have h3 := mul_le_mul (by linarith [h1N] : (1 / 2 : ℝ) ≤ Nζ / 2) h2 (by positivity)
      (by positivity)
    linarith [hhs_N.trans h1]
  linarith

private lemma grid_to_box_entrywise {Ez Ezg Im_z Im_zg Φ_u N_val z_im ηg ηm ηt hs B QK Nη16 Nζ : ℝ}
    (hNp : 0 < N_val) (hz : 0 < z_im) (hηm : 0 < ηm) (hηt1 : 1 ≤ ηt) (hB : 0 < B)
    (h1N : 1 ≤ Nζ) (hNη16 : 1 ≤ Nη16) (hImz : 0 < Im_z) (hη_half : z_im / 2 ≤ ηg)
    (hhs : 0 ≤ hs) (hQK : 0 ≤ QK) (hlip_u : 4 * hs / ηm ^ 2 ≤ (N_val * z_im)⁻¹ / 2)
    (him_g : Im_zg ≤ Im_z + 2 * hs / ηm ^ 2)
    (hΦu : Φ_u ≤ Real.sqrt (Im_zg / (N_val * ηg)) + 4 * Nη16 * (N_val * z_im)⁻¹ + B)
    (hEz : Ez ≤ Ezg + 4 * hs / ηm ^ 2) (hgE : Ezg ≤ QK * Φ_u)
    (hC1 : 4 * (ηt + 2) * QK * Nη16 ≤ Nζ / 2) :
    Ez ≤ Nζ * (Real.sqrt (Im_z / (N_val * z_im)) + (N_val * z_im)⁻¹ + B) := by
  have hsq_g : Real.sqrt (Im_zg / (N_val * ηg)) ≤
      2 * Real.sqrt (Im_z / (N_val * z_im)) + (N_val * z_im)⁻¹ := by
    have hdiv : Im_zg / (N_val * ηg) ≤ 2 * (Im_z / (N_val * z_im)) + (N_val * z_im)⁻¹ ^ 2 := by
      have h1 : Im_zg / (N_val * ηg) ≤ (Im_z + 2 * hs / ηm ^ 2) / (N_val * (z_im / 2)) :=
        div_le_div₀ (by positivity) him_g (by positivity) (mul_le_mul_of_nonneg_left hη_half hNp.le)
      refine h1.trans ?_; rw [add_div]; refine add_le_add ?_ ?_
      · rw [show N_val * (z_im / 2) = (N_val * z_im) / 2 by ring, div_div_eq_mul_div,
          mul_comm _ 2, mul_div_assoc]
      · have h2 : (2 * hs / ηm ^ 2) / (N_val * (z_im / 2)) =
            (4 * hs / ηm ^ 2) * (N_val * z_im)⁻¹ := by field_simp [hNp.ne', hz.ne']; ring
        have hlu : 4 * hs / ηm ^ 2 ≤ (N_val * z_im)⁻¹ := by
          linarith [show (0 : ℝ) ≤ (N_val * z_im)⁻¹ by positivity]
        rw [h2, sq (N_val * z_im)⁻¹]; exact mul_le_mul_of_nonneg_right hlu (by positivity)
    refine (Real.sqrt_le_sqrt hdiv).trans ((sqrt_add_le (by positivity) (sq_nonneg _)).trans
      (add_le_add ?_ ?_))
    · rw [Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
        (Real.sqrt_nonneg _)
    · rw [Real.sqrt_sq (by positivity)]
  have hΦ2 : Φ_u ≤ 4 * (ηt + 2) * Nη16 *
      (Real.sqrt (Im_z / (N_val * z_im)) + (N_val * z_im)⁻¹ + B) := by
    have h1 : Φ_u ≤ 2 * Real.sqrt (Im_z / (N_val * z_im)) +
        (1 + 4 * Nη16) * (N_val * z_im)⁻¹ + B := by linarith
    refine h1.trans ?_
    have hC2 : 2 ≤ 4 * (ηt + 2) * Nη16 := by nlinarith
    have hC5 : 1 + 4 * Nη16 ≤ 4 * (ηt + 2) * Nη16 := by nlinarith
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC2 (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hC5 (by positivity))) (le_mul_of_one_le_left hB.le (by linarith))
  have htot : QK * Φ_u ≤ (Nζ / 2) * (Real.sqrt (Im_z / (N_val * z_im)) + (N_val * z_im)⁻¹ + B) :=
    (mul_le_mul_of_nonneg_left hΦ2 hQK).trans
      ((mul_le_mul_of_nonneg_right (by linarith [hC1] : QK * (4 * (ηt + 2) * Nη16) ≤ Nζ / 2)
        (by positivity)).trans_eq' (by ring))
  have hlip_b : 4 * hs / ηm ^ 2 ≤
      (Nζ / 2) * (Real.sqrt (Im_z / (N_val * z_im)) + (N_val * z_im)⁻¹ + B) := by
    have h1 : (N_val * z_im)⁻¹ ≤ Real.sqrt (Im_z / (N_val * z_im)) + (N_val * z_im)⁻¹ + B := by
      linarith [Real.sqrt_nonneg (Im_z / (N_val * z_im))]
    nlinarith [show (0 : ℝ) ≤ (N_val * z_im)⁻¹ by positivity]
  linarith

/-- Stage-0 probabilistic bad-event bound for initializing the strong local law bootstrap. -/
theorem strongLocal_stage0_bad_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ B ηm ηt hs Rop M₀ Λm r Ψ₀ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hB : 0 < B) (hB1 : B ≤ 1) (hbd : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B)
    (hM₀ : 1 ≤ M₀) (hηm : 0 < ηm) (hNη : 1 ≤ (N : ℝ) * ηm) (hηt1 : 1 ≤ ηt) (hh : 0 ≤ hs)
    (hRop : 0 ≤ Rop) (hNα : (c₃ + 2 * min c₁ (1 / 2)) / (N : ℝ) ≤ min c₁ (1 / 2) / 2)
    (hc₃N : c₃ / (N : ℝ) ≤ 1) (hΛn : 0 ≤ Λm) (hΛl : Λm ≤ min (min c₁ (1 / 2) / 48) ((4 * M₀)⁻¹))
    (htΛ : (Rop + 1) / ηt ^ 2 ≤ Λm) (htD : (Rop + 1) / ηt ^ 2 ≤ ηt / 2)
    (hsΛ : 2 * hs / ηm ^ 2 ≤ Λm / 2) (hsD : 2 * hs / ηm ^ 2 ≤ ηm / 4) (hr : 1 ≤ r)
    {Eg ηg : ℕ → ℝ} {ME Mη : ℕ} (hη0 : ηg 0 = ηt) (hηr : ∀ j ≤ Mη, ηm ≤ ηg j ∧ ηg j ≤ ηt)
    (hηd : ∀ j < Mη, ηg (j + 1) ≤ ηg j ∧ ηg j - ηg (j + 1) ≤ hs)
    (hm_lo : ∀ k ≤ ME, ∀ j ≤ Mη,
      M₀⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) (⟨Eg k, ηg j⟩ : ℂ)‖)
    (hΨc : 100 * (c₂ + 1) * M₀ * r ^ 2 * (Real.sqrt (2 / ((N : ℝ) * ηm)) + B + (N : ℝ)⁻¹) ≤ Ψ₀)
    (hclose : let W₀ := (16 / min c₁ (1 / 2)) * (Ψ₀ + 2 * c₃ / (N : ℝ))
      let R₀ := 2 * Ψ₀ + W₀ * Ψ₀ + 2 * W₀ ^ 2 + 2 * (c₃ / (N : ℝ)) * W₀ + 4 * (c₃ / (N : ℝ))
      max (5 * Real.sqrt R₀ + W₀) Ψ₀ ≤ Λm / 2) :
    P.real {ω | ∃ k ≤ ME, ∃ j ≤ Mη, ∃ a b : Fin N,
      Λm < ‖(H ω - (⟨Eg k, ηg j⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨Eg k, ηg j⟩ else 0)‖} ≤
      P.real {ω | Rop < ‖H ω‖} +
        ((ME : ℝ) + 1) * ((Mη : ℝ) + 1) * (16 * (N : ℝ) ^ 2 * Real.exp (-r / 40)) := by
  obtain ⟨hc₁, hc₁₂, hc₃, hherm, _, hind, _, _, hrow, hlo, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set S : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω, ‖H ω a b‖ ^ 2 ∂P
  have hSn (a b : Fin N) : 0 ≤ S a b := integral_nonneg fun _ ↦ sq_nonneg _
  have hSs (a b : Fin N) : S a b = S b a := integral_congr_ae (ae_of_all P fun ω ↦ by
    dsimp only; rw [← (hherm ω).apply a b, Complex.star_def, Complex.norm_conj])
  set W₀ := (16 / min c₁ (1 / 2)) * (Ψ₀ + 2 * c₃ / (N : ℝ))
  set R₀ := 2 * Ψ₀ + W₀ * Ψ₀ + 2 * W₀ ^ 2 + 2 * (c₃ / (N : ℝ)) * W₀ + 4 * (c₃ / (N : ℝ))
  have hΨ₀n : 0 ≤ Ψ₀ := le_trans (by positivity) hΨc
  have hαp : 0 < min c₁ (1 / 2) := lt_min hc₁ (by norm_num)
  have hW₀n : 0 ≤ W₀ := by positivity
  have hR₀n : 0 ≤ R₀ := by positivity
  let idx := Fin (ME + 1) × Fin (Mη + 1)
  let Bconc (p : idx) : Set Ω := let z : ℂ := ⟨Eg p.1.val, ηg p.2.val⟩
    let Γ := (resolventTransform (semicircleReal 0 1) z).im + 2 * Λm
    let Ψc := 100 * (c₂ + 1) * M₀ * r ^ 2 * (Real.sqrt (Γ / ((N : ℝ) * z.im)) + B + (N : ℝ)⁻¹)
    {ω | (∀ a b : Fin N, ‖(H ω - z • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤ Λm) ∧
      ((∃ i : Fin N, Ψc < ‖goeWignerSchurError (H ω) S z i‖) ∨
        (∃ a b : Fin N, a ≠ b ∧ Ψc < ‖(H ω - z • 1)⁻¹ a b‖))}
  have hsub : {ω | ∃ k ≤ ME, ∃ j ≤ Mη, ∃ a b : Fin N,
      Λm < ‖(H ω - (⟨Eg k, ηg j⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨Eg k, ηg j⟩ else 0)‖} ⊆
      {ω | Rop < ‖H ω‖} ∪ ⋃ p : idx, Bconc p := by
    intro ω hω; by_contra hnot; simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨hop, hpts⟩ := hnot; simp only [mem_ofPred_eq, not_lt] at hop
    obtain ⟨k, hk, j, hj, a, b, hbad⟩ := hω
    have hclose' : max (5 * Real.sqrt R₀ + W₀) Ψ₀ ≤ Λm / 2 := hclose
    have hboot := strongLocal_vertical_bootstrap_opNorm (E := Eg k) (Wfn := fun _ ↦ W₀)
      (Rfn := fun _ ↦ R₀) (Ψfn := fun _ ↦ Ψ₀) hN (hherm ω) hηm hηt1 hh hRop hop htΛ htD
      hsΛ hsD hη0 hηr hηd (fun _ _ ↦ hR₀n) (fun _ _ ↦ le_rfl) (fun _ _ ↦ hclose')
      (fun j' hj' hΛ ↦ by
        let p : idx := (⟨k, Nat.lt_succ_of_le hk⟩, ⟨j', Nat.lt_succ_of_le hj'⟩)
        have hnc := hpts p; dsimp only [Bconc, mem_ofPred_eq] at hnc; push Not at hnc
        obtain ⟨hZ, hO⟩ := hnc hΛ; set z : ℂ := ⟨Eg k, ηg j'⟩
        have hz : 0 < z.im := hηm.trans_le (hηr j' hj').1
        have hΓ2 : (resolventTransform (semicircleReal 0 1) z).im + 2 * Λm ≤ 2 := by
          have h1 : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 :=
            ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
              (tw_norm_resTrans_sc_lt_one₁ hz).le
          have h2 : Λm ≤ 1 / 4 := (hΛl.trans (min_le_right _ _)).trans
            ((inv_anti₀ (by norm_num) (by linarith : (4 : ℝ) ≤ 4 * M₀)).trans_eq (by norm_num))
          linarith
        have hsq_le : Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + 2 * Λm) /
            ((N : ℝ) * z.im)) ≤ Real.sqrt (2 / ((N : ℝ) * ηm)) :=
          Real.sqrt_le_sqrt (div_le_div₀ zero_le_two hΓ2 (by positivity)
            (mul_le_mul_of_nonneg_left (hηr j' hj').1 (Nat.cast_nonneg N)))
        have hΨle : 100 * (c₂ + 1) * M₀ * r ^ 2 *
            (Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + 2 * Λm) /
              ((N : ℝ) * z.im)) + B + (N : ℝ)⁻¹) ≤ Ψ₀ :=
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hΨc
        have hZ' (i : Fin N) : ‖goeWignerSchurError (H ω) S z i‖ ≤ Ψ₀ := (hZ i).trans hΨle
        have hZa : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, goeWignerSchurError (H ω) S z i‖ ≤ Ψ₀ := by
          have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ hZ' i)) (by positivity)).trans (by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hNp.ne'])
        have hres := strongLocal_avg_residual_le_of_schur hN (hherm ω) hSs hc₁ hc₃ hc₃N hrow hlo
          hSn hz hNα hΛn (hΛl.trans (min_le_left _ _)) (fun i ↦ by simpa using hΛ i i) hZ' hZa
        exact ⟨hres.1, fun a' b' hab ↦ (hO a' b' hab).trans hΨle, hres.2⟩) j hj
    linarith [hboot.1 a b, hclose']
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl ((measureReal_iUnion_fintype_le _).trans ?_))
  refine (Finset.sum_le_sum (g := fun _ : idx ↦ 16 * (N : ℝ) ^ 2 * Real.exp (-r / 40)) fun p _ ↦
    strongLocal_point_bad_le hN hW hreal hB hB1 hbd hM₀
      (hηm.trans_le (hηr p.2.val (Nat.lt_succ_iff.mp p.2.isLt)).1)
      (hNη.trans (mul_le_mul_of_nonneg_left (hηr p.2.val (Nat.lt_succ_iff.mp p.2.isLt)).1
        (Nat.cast_nonneg N)))
      (hm_lo p.1.val (Nat.lt_succ_iff.mp p.1.isLt) p.2.val (Nat.lt_succ_iff.mp p.2.isLt)) hΛn
      (hΛl.trans (min_le_right _ _)) hr).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]; push_cast; rfl

/-- Transfer entrywise and averaged resolvent bounds from a discrete grid to the full domain
`|z.re| ≤ E₀`, `ηm ≤ z.im ≤ η₀`, including the sharp outside-spectrum (`2 < |z.re|`) bound. -/
theorem strongLocal_grid_to_box {N K ME Mη : ℕ} (hN : 0 < N) (hK1 : 1 ≤ K)
    {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E₀ η₀ ηm ηt hs B ζ γ : ℝ} (hE₀ : 0 < E₀)
    (hηm : 0 < ηm) (hη0t : η₀ ≤ ηt) (hηmt : ηm ≤ ηt) (hηt1 : 1 ≤ ηt) (hNη : 1 ≤ (N : ℝ) * ηm)
    (hB : 0 < B) (hhs : 0 < hs) (hγ : 0 < γ) (hζ : 0 < ζ)
    (h2K : ((2 : ℝ) ^ K)⁻¹ ≤ ζ / 16)
    (hhs_η : 2 * hs ≤ ηm / 4)
    (hhs_lip : 4 * hs / ηm ^ 2 ≤ ηm / (4 * Real.sqrt (E₀ + ηt)))
    (hhs_sD : 4 * hs / ηm ^ 2 ≤ ηm / 4)
    (hhs_N : 4 * hs / ηm ^ 2 ≤ (N : ℝ)⁻¹ / (4 * (E₀ + ηt)))
    (hME : 2 * E₀ / hs ≤ (ME : ℝ)) (hMη : (ηt - ηm) / hs ≤ (Mη : ℝ))
    (hC1 : 4 * (ηt + 2) * (N : ℝ) ^ (3 * (K : ℝ) * γ) * ((N : ℝ) * ηt) ^ (ζ / 16) ≤
      (N : ℝ) ^ ζ / 2)
    (hC2 : 2880 * (48 * (N : ℝ) ^ ((6 * (K : ℝ) - 2) * γ) * ((N : ℝ) * ηt) ^ (ζ / 8)) ^ 2 * 2 ≤
      (N : ℝ) ^ ζ / 2)
    (hC3 : 2000 * (N : ℝ) ^ ((6 * (K : ℝ) - 2) * γ) * ((N : ℝ) * ηt) ^ (ζ / 8) ≤
      (N : ℝ) ^ ζ / 2)
    (h1N : 1 ≤ (N : ℝ) ^ ζ)
    (hgrid : ∀ k ≤ ME, ∀ j ≤ Mη,
      let Eg := min E₀ (-E₀ + (k : ℝ) * hs)
      let ηg := max ηm (ηt - (j : ℝ) * hs)
      let z : ℂ := ⟨Eg, ηg⟩
      let Φ := Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * ηg)) +
        ((N : ℝ) * ηg)⁻¹ + B
      let ΨK := (N : ℝ) ^ ((3 * (K : ℝ) - 2) * γ) * (Φ + ((N : ℝ) * ηg) ^ (-(1 - ((2 : ℝ) ^ K)⁻¹)))
      let RK := (N : ℝ) ^ (2 * γ) * ΨK ^ 2
      (∀ a b : Fin N, ‖(A - z • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
        (N : ℝ) ^ (3 * (K : ℝ) * γ) * (Φ + ((N : ℝ) * ηg) ^ (-(1 - ((2 : ℝ) ^ K)⁻¹)))) ∧
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt RK ∧
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z‖ ≤
        20 * RK / ‖semicircleStabilityDenom 0 1 z‖) :
    ∀ z : ℂ, |z.re| ≤ E₀ → ηm ≤ z.im → z.im ≤ η₀ →
      (∀ a b : Fin N, ‖(A - z • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
        (N : ℝ) ^ ζ * (Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im /
          ((N : ℝ) * z.im)) + ((N : ℝ) * z.im)⁻¹ + B)) ∧
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ ζ * (((N : ℝ) * z.im)⁻¹ + B ^ 2 / ‖semicircleStabilityDenom 0 1 z‖) ∧
      (2 < |z.re| →
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
          resolventTransform (semicircleReal 0 1) z‖ ≤
          (N : ℝ) ^ ζ * ((((N : ℝ) * (|z.re| - 2))⁻¹) +
            (((N : ℝ) * z.im) ^ 2 * Real.sqrt (|z.re| - 2))⁻¹ +
            B ^ 2 / Real.sqrt (|z.re| - 2))) := by
  intro z hre hηlo hηhi
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hz : 0 < z.im := hηm.trans_le hηlo
  have hzηt : z.im ≤ ηt := hηhi.trans hη0t
  set k : ℕ := Nat.floor ((z.re + E₀) / hs)
  set j : ℕ := Nat.floor ((ηt - z.im) / hs)
  have hk_le : k ≤ ME := Nat.floor_le_of_le (((div_le_div_iff_of_pos_right hhs).mpr
    (by linarith [(abs_le.mp hre).2])).trans hME)
  have hj_le : j ≤ Mη := Nat.floor_le_of_le (((div_le_div_iff_of_pos_right hhs).mpr
    (by linarith)).trans hMη)
  set Eg : ℝ := min E₀ (-E₀ + (k : ℝ) * hs)
  set ηg : ℝ := max ηm (ηt - (j : ℝ) * hs)
  set zg : ℂ := ⟨Eg, ηg⟩
  have hEk : |z.re - Eg| ≤ hs := by
    have hfl1 : (k : ℝ) ≤ (z.re + E₀) / hs :=
      Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hre).1]) hhs.le)
    have hfl2 : (z.re + E₀) / hs < (k : ℝ) + 1 := Nat.lt_floor_add_one ((z.re + E₀) / hs)
    have h1 : (k : ℝ) * hs ≤ z.re + E₀ := (le_div_iff₀ hhs).mp hfl1
    have h2 : z.re + E₀ < ((k : ℝ) + 1) * hs := (div_lt_iff₀ hhs).mp hfl2
    have hEg_eq : Eg = -E₀ + (k : ℝ) * hs := min_eq_right (by linarith [(abs_le.mp hre).2])
    rw [hEg_eq, abs_le]; constructor <;> linarith
  have hηj : |z.im - ηg| ≤ hs := by
    have hfl1 : (j : ℝ) ≤ (ηt - z.im) / hs :=
      Nat.floor_le (div_nonneg (by linarith) hhs.le)
    have hfl2 : (ηt - z.im) / hs < (j : ℝ) + 1 := Nat.lt_floor_add_one ((ηt - z.im) / hs)
    have h1 : (j : ℝ) * hs ≤ ηt - z.im := (le_div_iff₀ hhs).mp hfl1
    have h2 : ηt - z.im < ((j : ℝ) + 1) * hs := (div_lt_iff₀ hhs).mp hfl2
    have hηg_eq : ηg = ηt - (j : ℝ) * hs := max_eq_right (by linarith)
    rw [hηg_eq, abs_le]; constructor <;> linarith
  have hηg_lo : ηm ≤ ηg := le_max_left _ _
  have hηg_hi : ηg ≤ ηt := max_le hηmt (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
  have hηgp : 0 < ηg := hηm.trans_le hηg_lo
  have hη_half : z.im / 2 ≤ ηg := by linarith [(abs_le.mp hηj).2]
  have hdist : ‖z - zg‖ ≤ 2 * hs := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    simp only [zg, sub_re, sub_im]; linarith)
  have hlip := strongLocal_resolvent_lip_transfer hN hA hηm (by positivity : 0 ≤ 2 * hs) hηg_lo
    hηlo hdist
  have h24 : 2 * (2 * hs) / ηm ^ 2 = 4 * hs / ηm ^ 2 := by ring
  rw [h24] at hlip
  obtain ⟨hgE, hg5, hgD⟩ := hgrid k hk_le j hj_le
  set Φ := Real.sqrt ((resolventTransform (semicircleReal 0 1) zg).im / ((N : ℝ) * ηg)) +
    ((N : ℝ) * ηg)⁻¹ + B
  set ΨK := (N : ℝ) ^ ((3 * (K : ℝ) - 2) * γ) * (Φ + ((N : ℝ) * ηg) ^ (-(1 - ((2 : ℝ) ^ K)⁻¹)))
  set RK := (N : ℝ) ^ (2 * γ) * ΨK ^ 2
  have hNηg1 : 1 ≤ (N : ℝ) * ηg := hNη.trans (mul_le_mul_of_nonneg_left hηg_lo hNp.le)
  have hNηt1 : 1 ≤ (N : ℝ) * ηt := hNηg1.trans (mul_le_mul_of_nonneg_left hηg_hi hNp.le)
  have hNηt_ge1 : 1 ≤ ((N : ℝ) * ηt) ^ (ζ / 16) := Real.one_le_rpow hNηt1 (by positivity)
  have hNηt_sq : (((N : ℝ) * ηt) ^ (ζ / 16)) ^ 2 = ((N : ℝ) * ηt) ^ (ζ / 8) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num; ring
  have huK : ((N : ℝ) * ηg) ^ (-(1 - ((2 : ℝ) ^ K)⁻¹)) ≤
      ((N : ℝ) * ηt) ^ (ζ / 16) * ((N : ℝ) * ηg)⁻¹ := by
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg_one]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hηg_hi hNp.le)
      (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hNηt1 h2K)
  have hNη_inv : ((N : ℝ) * ηg)⁻¹ ≤ 2 * ((N : ℝ) * z.im)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), show 2 * ((N : ℝ) * z.im)⁻¹ * ((N : ℝ) * ηg) =
      2 * ηg / z.im by field_simp [hNp.ne', hz.ne'], one_le_div hz]; linarith
  have hΦu : Φ + ((N : ℝ) * ηg) ^ (-(1 - ((2 : ℝ) ^ K)⁻¹)) ≤
      Real.sqrt ((resolventTransform (semicircleReal 0 1) zg).im / ((N : ℝ) * ηg)) +
        4 * ((N : ℝ) * ηt) ^ (ζ / 16) * ((N : ℝ) * z.im)⁻¹ + B := by
    have h1 : ((N : ℝ) * ηg)⁻¹ + ((N : ℝ) * ηg) ^ (-(1 - ((2 : ℝ) ^ K)⁻¹)) ≤
        4 * ((N : ℝ) * ηt) ^ (ζ / 16) * ((N : ℝ) * z.im)⁻¹ := by
      have h4 := mul_le_mul_of_nonneg_left hNη_inv
        (by positivity : 0 ≤ 1 + ((N : ℝ) * ηt) ^ (ζ / 16))
      have h5 : (1 + ((N : ℝ) * ηt) ^ (ζ / 16)) * (2 * ((N : ℝ) * z.im)⁻¹) ≤
          4 * ((N : ℝ) * ηt) ^ (ζ / 16) * ((N : ℝ) * z.im)⁻¹ := by
        have := mul_le_mul_of_nonneg_right
          (by linarith : 1 + ((N : ℝ) * ηt) ^ (ζ / 16) ≤ 2 * ((N : ℝ) * ηt) ^ (ζ / 16))
          (by positivity : 0 ≤ 2 * ((N : ℝ) * z.im)⁻¹)
        linarith
      linarith [huK, show ((N : ℝ) * ηg)⁻¹ + ((N : ℝ) * ηt) ^ (ζ / 16) * ((N : ℝ) * ηg)⁻¹ =
        (1 + ((N : ℝ) * ηt) ^ (ζ / 16)) * ((N : ℝ) * ηg)⁻¹ by ring]
    dsimp only [Φ]; linarith
  have hQ : (N : ℝ) ^ (2 * γ) * ((N : ℝ) ^ ((3 * (K : ℝ) - 2) * γ)) ^ 2 =
      (N : ℝ) ^ ((6 * (K : ℝ) - 2) * γ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNp.le, ← Real.rpow_add hNp]
    congr 1; push_cast; ring
  have hRK_le : RK ≤ 3 * (N : ℝ) ^ ((6 * (K : ℝ) - 2) * γ) *
      ((resolventTransform (semicircleReal 0 1) zg).im / ((N : ℝ) * ηg) +
        16 * ((N : ℝ) * ηt) ^ (ζ / 8) * ((N : ℝ) * z.im)⁻¹ ^ 2 + B ^ 2) := by
    dsimp only [RK, ΨK]; rw [mul_pow, ← mul_assoc, hQ, mul_assoc (3 : ℝ), mul_comm (3 : ℝ),
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNp.le _)
    have hnn : 0 ≤ Φ + ((N : ℝ) * ηg) ^ (-(1 - ((2 : ℝ) ^ K)⁻¹)) := by
      dsimp only [Φ]; positivity
    refine (pow_le_pow_left₀ hnn hΦu 2).trans ((sq_add3_le _ _ _).trans_eq ?_)
    rw [Real.sq_sqrt (div_nonneg (im_resolventTransform_semicircleReal_pos hηgp).le
      (by positivity)), mul_pow, mul_pow, hNηt_sq]; ring
  have hlip_u : 4 * hs / ηm ^ 2 ≤ ((N : ℝ) * z.im)⁻¹ / 2 := by
    have h1 : (N : ℝ)⁻¹ / (4 * (E₀ + ηt)) ≤ ((N : ℝ) * z.im)⁻¹ / 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv (N : ℝ) z.im, mul_assoc]
      have h2 : (4 * (E₀ + ηt))⁻¹ ≤ z.im⁻¹ * 2⁻¹ := by
        rw [← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]; linarith
      exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hNp.le)
    exact hhs_N.trans h1
  have hmg_sub : ‖resolventTransform (semicircleReal 0 1) zg -
      resolventTransform (semicircleReal 0 1) z‖ ≤ 2 * hs / ηm ^ 2 :=
    (tw_norm_resTrans_sc_sub_le₁ hηgp hz).trans
      ((div_le_div_of_nonneg_right (by simpa [norm_sub_rev] using hdist)
        (mul_pos hηgp hz).le).trans (div_le_div_of_nonneg_left (by positivity)
          (sq_pos_of_pos hηm) (by rw [sq]; exact mul_le_mul hηg_lo hηlo hηm.le hηgp.le)))
  have hsD_ge : ‖semicircleStabilityDenom 0 1 z‖ / 2 ≤ ‖semicircleStabilityDenom 0 1 zg‖ := by
    have hDim : z.im ≤ ‖semicircleStabilityDenom 0 1 z‖ := (by
      rw [semicircleStabilityDenom_def]; simp
      linarith [im_resolventTransform_semicircleReal_pos hz]
      : z.im ≤ (semicircleStabilityDenom 0 1 z).im).trans
      ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hdiff : ‖semicircleStabilityDenom 0 1 z - semicircleStabilityDenom 0 1 zg‖ ≤ ηm / 2 := by
      simp only [semicircleStabilityDenom_def, NNReal.coe_one, Complex.ofReal_one,
        Complex.ofReal_zero, sub_zero, mul_one]
      rw [show (2 * resolventTransform (semicircleReal 0 1) z + z) -
          (2 * resolventTransform (semicircleReal 0 1) zg + zg) =
          (z - zg) - 2 * (resolventTransform (semicircleReal 0 1) zg -
            resolventTransform (semicircleReal 0 1) z) by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
      linarith [hdist, hmg_sub, hhs_η, hhs_sD, show 2 * (2 * hs / ηm ^ 2) = 4 * hs / ηm ^ 2 by ring]
    linarith [norm_sub_norm_le (semicircleStabilityDenom 0 1 z) (semicircleStabilityDenom 0 1 zg)]
  refine ⟨fun a b ↦ ?_, ?_, fun hre2 ↦ ?_⟩
  · have him_g : (resolventTransform (semicircleReal 0 1) zg).im ≤
        (resolventTransform (semicircleReal 0 1) z).im + 2 * hs / ηm ^ 2 := by
      have h1 := (abs_le.mp ((Complex.abs_im_le_norm _).trans hmg_sub)).2
      rw [Complex.sub_im] at h1; linarith
    have hEz : ‖(A - z • 1)⁻¹ a b -
          (if a = b then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
        ‖(A - zg • 1)⁻¹ a b -
          (if a = b then resolventTransform (semicircleReal 0 1) zg else 0)‖ +
        4 * hs / ηm ^ 2 := by
      linarith [norm_sub_norm_le ((A - z • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) z else 0))
        ((A - zg • 1)⁻¹ a b - (if a = b then resolventTransform (semicircleReal 0 1) zg else 0)),
        hlip.1 a b]
    exact grid_to_box_entrywise hNp hz hηm hηt1 hB h1N hNηt_ge1
      (im_resolventTransform_semicircleReal_pos hz) hη_half hhs.le (Real.rpow_nonneg hNp.le _)
      hlip_u him_g hΦu hEz (hgE a b) hC1
  · have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hKge1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1
    have hQ1 : 1 ≤ (N : ℝ) ^ ((6 * (K : ℝ) - 2) * γ) :=
      Real.one_le_rpow hN1 (mul_nonneg (by linarith) hγ.le)
    have hRnn : 0 ≤ RK := by dsimp only [RK]; positivity
    have huR : ((N : ℝ) * z.im)⁻¹ / 2 ≤ Real.sqrt RK := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hRnn]
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * γ) * ((N : ℝ) ^ ((3 * (K : ℝ) - 2) * γ)) ^ 2 := by
        rw [hQ]; exact hQ1
      have h4 : ((N : ℝ) * z.im)⁻¹ / 2 ≤ Φ + ((N : ℝ) * ηg) ^ (-(1 - ((2 : ℝ) ^ K)⁻¹)) := by
        have hη2 : ηg ≤ 2 * z.im := by linarith [(abs_le.mp hηj).1]
        have h5 : ((N : ℝ) * z.im)⁻¹ / 2 ≤ ((N : ℝ) * ηg)⁻¹ := by
          rw [le_inv_comm₀ (by positivity) (by positivity), inv_div, div_inv_eq_mul]
          have := mul_le_mul_of_nonneg_left hη2 hNp.le; linarith
        dsimp only [Φ]
        linarith [Real.sqrt_nonneg ((resolventTransform (semicircleReal 0 1) zg).im /
          ((N : ℝ) * ηg)), Real.rpow_nonneg (by positivity : 0 ≤ (N : ℝ) * ηg)
            (-(1 - ((2 : ℝ) ^ K)⁻¹))]
      dsimp only [RK, ΨK]; rw [mul_pow, ← mul_assoc]
      have := mul_le_mul h3 (pow_le_pow_left₀ (by positivity) h4 2) (sq_nonneg _) (by positivity)
      linarith
    have hSz : ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
          resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - zg • 1)⁻¹ i i) -
          resolventTransform (semicircleReal 0 1) zg‖ + 4 * hs / ηm ^ 2 := by
      linarith [norm_sub_norm_le
        (((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) - resolventTransform (semicircleReal 0 1) z)
        (((N : ℂ)⁻¹ * ∑ i : Fin N, (A - zg • 1)⁻¹ i i) -
          resolventTransform (semicircleReal 0 1) zg), hlip.2]
    exact grid_to_box_avg_univ hB (by positivity) (im_resolventTransform_semicircleReal_pos hηgp).le
      (by positivity) hQ1 (Real.one_le_rpow hNηt1 (by positivity)) h1N hRnn
      (norm_semicircleStabilityDenom_pos (a := 0) (v := 1) hz)
      (norm_semicircleStabilityDenom_pos (a := 0) (v := 1) hηgp)
      (two_mul_im_resolventTransform_le_norm_stabilityDenom Eg hηgp)
      hsD_ge hNη_inv hlip_u huR hSz hg5 hgD
      (by simpa only [div_eq_mul_inv] using hRK_le) hC2
  · set κ : ℝ := |z.re| - 2; have hκp : 0 < κ := sub_pos.mpr hre2
    have hκz : κ + z.im ≤ E₀ + ηt := by linarith
    have him_out : (resolventTransform (semicircleReal 0 1) z).im ≤
        2 * z.im / Real.sqrt (κ + z.im) := by
      have h := im_resolventTransform_semicircleReal_outside_le (E := z.re) (η := z.im) hre2.le hz
      rwa [Complex.eta] at h
    have him_g : (resolventTransform (semicircleReal 0 1) zg).im ≤
        3 * z.im / Real.sqrt (κ + z.im) := by
      have h1 := (abs_le.mp ((Complex.abs_im_le_norm _).trans hmg_sub)).2
      rw [Complex.sub_im] at h1
      have h2 : 2 * hs / ηm ^ 2 ≤ z.im / Real.sqrt (κ + z.im) := by
        have h3 : 2 * hs / ηm ^ 2 ≤ ηm / Real.sqrt (E₀ + ηt) := by
          have h4 : ηm / (4 * Real.sqrt (E₀ + ηt)) ≤ ηm / Real.sqrt (E₀ + ηt) :=
            div_le_div_of_nonneg_left hηm.le (Real.sqrt_pos.mpr (by linarith))
              (by linarith [Real.sqrt_nonneg (E₀ + ηt)])
          have h5 : 2 * hs / ηm ^ 2 ≤ 4 * hs / ηm ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
          exact (h5.trans hhs_lip).trans h4
        exact h3.trans (div_le_div₀ hz.le hηlo (Real.sqrt_pos.mpr (by linarith))
          (Real.sqrt_le_sqrt hκz))
      linarith [show 2 * z.im / Real.sqrt (κ + z.im) + z.im / Real.sqrt (κ + z.im) =
        3 * z.im / Real.sqrt (κ + z.im) by ring]
    have hDg_lo : Real.sqrt ((κ + z.im) / 2) ≤ ‖semicircleStabilityDenom 0 1 zg‖ := by
      refine (Real.sqrt_le_sqrt ?_).trans (norm_semicircleStabilityDenom_ge Eg hηgp)
      have h1 : |z.re| - |Eg| ≤ hs := (abs_sub_abs_le_abs_sub z.re Eg).trans hEk
      have h2 : κ - hs ≤ |(|Eg| - 2)| := (by linarith : κ - hs ≤ |Eg| - 2).trans (le_abs_self _)
      have h3 : z.im - hs ≤ ηg := by linarith [(abs_le.mp hηj).2]
      linarith
    have hSz : ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
          resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - zg • 1)⁻¹ i i) -
          resolventTransform (semicircleReal 0 1) zg‖ + 4 * hs / ηm ^ 2 := by
      linarith [norm_sub_norm_le
        (((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) - resolventTransform (semicircleReal 0 1) z)
        (((N : ℂ)⁻¹ * ∑ i : Fin N, (A - zg • 1)⁻¹ i i) -
          resolventTransform (semicircleReal 0 1) zg), hlip.2]
    exact grid_to_box_avg_out hNp hηgp hz hκp (Real.rpow_nonneg hNp.le _)
      (Real.one_le_rpow hNηt1 (by positivity)) h1N hη_half (by linarith)
      (im_resolventTransform_semicircleReal_pos hηgp).le him_g hDg_lo hSz hgD hRK_le hhs_N hC3


end ProbabilityTheory
end
