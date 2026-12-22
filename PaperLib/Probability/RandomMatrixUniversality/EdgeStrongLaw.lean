module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeStrongBootstrap
public import PaperLib.Probability.RandomMatrixUniversality.EdgeLargeRe

/-!
# Strong Edge Local Semicircle Law and Upper Edge Rigidity

This file is the top-level entry point for the strong edge local semicircle law and upper-edge
rigidity theorem for the Stage-2 sparse / block-decomposed Wigner ensemble `EdgeEnsembleHyp`:

1. `blockTotal_eq_B_of_support`: on `supportEvent E`, `E.blockTotal g = E.B`.
2. `strong_grid_to_domain`: continuous Lipschitz extension from the `N^(-6)`-spaced 2D grid on
   `[3 / 2, 4] × [N ^ (-1 + γ), 2]` to the full continuous rectangle.
3. `min_edgeControl_le_explicit`: deterministic comparison between
   `min (edgeControl N ε z) ((edgeControl N ε z)² / √(|z.re - 2| + z.im))` and
   `1 / (N * z.im) + min (N^(-1/3 - δ₂)) (N^(-2/3 - 2 δ₂) / √(|z.re - 2| + z.im))`.
4. `strong_edge_local_law`: sharp entrywise (in-block and off-block) and quadratic averaged-trace
   strong local semicircle law on `[3 / 2, 4] × [N ^ (-1 + γ), 2]`.
5. `strong_edge_local_law_explicit`: companion form with the explicit averaged-trace error
   `N ^ δ * (1 / (N * z.im) + min (N^(-1/3 - δ₂)) (N^(-2/3 - 2 δ₂) / √(|z.re - 2| + z.im)))`.
6. `edge_upper_rigidity`: with probability `≥ 1 - N ^ (-D)`, every eigenvalue of `E.mat g`
   satisfies `λ_i ≤ 2 + N ^ (-2 / 3 + γ)`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-- On `supportEvent E`, all block-coordinate entries of `g` vanish, so `E.blockTotal g = E.B`. -/
theorem blockTotal_eq_B_of_support {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    {E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4} {g : Fin N × Fin N → ℝ}
    (hg : g ∈ supportEvent E) : E.blockTotal g = E.B :=
  blockTotal_eq_B_of_mem_support E hg

/-- Deterministic comparison showing that the sharp quadratic averaged-trace control
`min Ψ (Ψ² / √(|z.re - 2| + z.im))` dominates the explicit form
`1 / (N * z.im) + min (N^(-1/3 - δ₂)) (N^(-2/3 - 2 δ₂) / √(|z.re - 2| + z.im))`
up to a factor of `10`. -/
theorem min_edgeControl_le_explicit {N : ℕ} (hN : 0 < N) {ε : ℝ} {z : ℂ}
    (hre : 3 / 2 ≤ z.re) (hre4 : z.re ≤ 4) (hz : 0 < z.im) (hz2 : z.im ≤ 2) :
    min (edgeControl N ε z) ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) ≤
      10 * (1 / ((N : ℝ) * z.im) +
        min ((N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε))
          ((N : ℝ) ^ (-(2 : ℝ) / 3 - 2 * stage2Delta ε) / Real.sqrt (|z.re - 2| + z.im))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set κ : ℝ := Real.sqrt (|z.re - 2| + z.im)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_im_le : m.im ≤ (3 / 2) * κ := by
    have ha_sq : semicircleStabilityDenom 0 1 z ^ 2 = z ^ 2 - 4 := by
      simpa using semicircleStabilityDenom_sq (a := 0) (v := 1) hz
    have hnorm_a2 : ‖semicircleStabilityDenom 0 1 z‖ ^ 2 ≤ 9 * (|z.re - 2| + z.im) := by
      rw [← norm_pow, ha_sq, show z ^ 2 - 4 = (z - 2) * (z + 2) by ring, norm_mul]
      have h1 : ‖z - 2‖ ≤ |z.re - 2| + z.im := by
        have := Complex.norm_le_abs_re_add_abs_im (z - 2)
        simpa [abs_of_pos hz] using this
      have h2 : ‖z + 2‖ ≤ 9 := by
        have := Complex.norm_le_abs_re_add_abs_im (z + 2)
        simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat,
          add_zero] at this
        rw [abs_of_pos (by linarith : 0 < z.re + 2), abs_of_pos hz] at this
        linarith
      exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hnorm_a : ‖semicircleStabilityDenom 0 1 z‖ ≤ 3 * κ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    have him_a : 2 * m.im ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
      have h1 : 2 * m.im ≤ (semicircleStabilityDenom 0 1 z).im := by
        rw [semicircleStabilityDenom_def]
        simp only [NNReal.coe_one, ofReal_one, mul_one, ofReal_zero, sub_zero,
          Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
        linarith
      exact h1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    linarith
  set u : ℝ := 1 / ((N : ℝ) * z.im)
  set d : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε)
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd_sq : d ^ 2 = (N : ℝ) ^ (-(2 : ℝ) / 3 - 2 * stage2Delta ε) := by
    dsimp only [d]; rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
    congr 1; push_cast; ring
  have hΨ_eq : edgeControl N ε z = Real.sqrt (m.im * u) + u + d := by
    rw [edgeControl_def, edgePsi_def]; dsimp only [m, u, d]; ring_nf
  by_cases hcase : u ≤ κ
  · by_cases hdκ : d ≤ d ^ 2 / κ
    · have hmin_eq : min d (d ^ 2 / κ) = d := min_eq_left hdκ
      have hd_gt : κ ≤ d := by
        rw [le_div_iff₀ hκ_pos, sq] at hdκ
        exact le_of_mul_le_mul_left hdκ hd_pos
      have hrt_le : Real.sqrt (m.im * u) ≤ 2 * (u + d) := by
        have h1 : m.im * u ≤ (3 / 2) * d * u := by nlinarith only [hm_im_le, hd_gt, hu_pos]
        have h2 : (3 / 2) * d * u ≤ (2 * (u + d)) ^ 2 := by
          nlinarith [sq_nonneg (u - d), hu_pos, hd_pos]
        exact (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq (Real.sqrt_sq (by positivity))
      refine (min_le_left _ _).trans ?_
      rw [← hd_sq, hmin_eq, hΨ_eq]; linarith
    · push Not at hdκ
      refine (min_le_right _ _).trans ?_
      have hΨ2 : (edgeControl N ε z) ^ 2 ≤ 3 * (m.im * u + u ^ 2 + d ^ 2) := by
        rw [hΨ_eq]
        have hrt : Real.sqrt (m.im * u) ^ 2 = m.im * u := Real.sq_sqrt (by positivity)
        nlinarith only [sq_nonneg (Real.sqrt (m.im * u) - u), sq_nonneg (u - d),
          sq_nonneg (Real.sqrt (m.im * u) - d), hrt]
      have ht1 : m.im * u / κ ≤ (3 / 2) * u := by
        rw [div_le_iff₀ hκ_pos]; nlinarith only [hm_im_le, hu_pos]
      have ht2 : u ^ 2 / κ ≤ u := by
        rw [div_le_iff₀ hκ_pos, sq]; nlinarith only [hcase, hu_pos]
      have hmain : (edgeControl N ε z) ^ 2 / κ ≤ (15 / 2) * u + 3 * (d ^ 2 / κ) := by
        calc (edgeControl N ε z) ^ 2 / κ ≤ 3 * (m.im * u + u ^ 2 + d ^ 2) / κ :=
              div_le_div_of_nonneg_right hΨ2 hκ_pos.le
          _ = 3 * (m.im * u / κ) + 3 * (u ^ 2 / κ) + 3 * (d ^ 2 / κ) := by ring
          _ ≤ (15 / 2) * u + 3 * (d ^ 2 / κ) := by linarith only [ht1, ht2]
      rw [← hd_sq, min_eq_right hdκ.le]
      have : 0 ≤ d ^ 2 / κ := by positivity
      linarith only [hmain, hu_pos, this]
  · push Not at hcase
    refine (min_le_left _ _).trans ?_
    have hrt_le : Real.sqrt (m.im * u) ≤ 2 * u := by
      have h1 : m.im * u ≤ (3 / 2) * u ^ 2 := by nlinarith only [hm_im_le, hcase, hu_pos]
      have h2 : (3 / 2) * u ^ 2 ≤ (2 * u) ^ 2 := by nlinarith [sq_nonneg u]
      exact (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq (Real.sqrt_sq (by positivity))
    by_cases hd_u : d ≤ u
    · have hmin_nn : 0 ≤ min d (d ^ 2 / κ) := le_min hd_pos.le (by positivity)
      rw [← hd_sq, hΨ_eq]; linarith only [hrt_le, hd_u, hu_pos, hmin_nn]
    · push Not at hd_u
      have hdκ : d ≤ d ^ 2 / κ := by
        rw [le_div_iff₀ hκ_pos, sq]; nlinarith only [hcase, hd_u, hd_pos]
      rw [← hd_sq, min_eq_left hdκ, hΨ_eq]; linarith only [hrt_le, hu_pos, hd_pos]

/-- Continuous Lipschitz extension from the `N^(-6)`-spaced 2D grid on `[3 / 2, 4] × [ηmin, 2]`
to every point `z` in the continuous rectangle `[3 / 2, 4] × [N ^ (-1 + γ), 2]`. -/
theorem strong_grid_to_domain {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ δ : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hg_supp : g ∈ supportEvent E)
    (hN16 : 16 ≤ N) (hγ : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ)
    (hB_le4 : ‖E.B‖ ≤ 1 / 4)
    (hηmin_le2 : (N : ℝ) ^ (-1 + γ) ≤ 2)
    (hh_le_η : (N : ℝ) ^ (-6 : ℤ) ≤ (N : ℝ) ^ (-1 + γ) / 4)
    (hC_dom : 19000 + 25 * C_B ≤ (N : ℝ) ^ (δ / 2))
    (hN_lip : 1000 * (N : ℝ) ^ (-1 : ℝ) ≤ 1)
    (hgrid :
      let h : ℝ := (N : ℝ) ^ (-6 : ℤ)
      let ηmin : ℝ := (N : ℝ) ^ (-1 + γ)
      let KE : ℕ := Nat.ceil ((4 - 3 / 2 : ℝ) / h)
      let Kη : ℕ := Nat.ceil ((2 - ηmin) / h)
      ∀ (j : Fin (KE + 1)) (k : Fin (Kη + 1)),
        let z : ℂ := ⟨natGrid (3 / 2) 4 h j.val, natGrid ηmin 2 h k.val⟩
        let vbar : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z i i - blockResolvent E.B z i i)
        (∀ a b : Fin N, twoStepAdj E.T a b →
          ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ (N : ℝ) ^ (δ / 2) * edgeControl N ε z) ∧
        (∀ a b : Fin N, ¬ twoStepAdj E.T a b →
          ‖E.res g z a b‖ ≤ (N : ℝ) ^ (δ / 2) * edgeControl N ε z + (16 / z.re ^ 2) *
            ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖) ∧
        ‖vbar‖ ≤ 35 * (N : ℝ) ^ (δ / 2) * edgeControl N ε z ∧
        ‖vbar‖ ≤ 1050 * (N : ℝ) ^ (δ / 2) * (edgeControl N ε z) ^ 2 /
          ‖semicircleStabilityDenom 0 1 z‖) :
    ∀ z : ℂ, 3 / 2 ≤ z.re → z.re ≤ 4 → (N : ℝ) ^ (-1 + γ) ≤ z.im → z.im ≤ 2 →
      (∀ i j : Fin N, twoStepAdj E.T i j →
        ‖E.res g z i j - blockResolvent E.B z i j‖ ≤ (N : ℝ) ^ δ * edgeControl N ε z) ∧
      (∀ i j : Fin N, ¬ twoStepAdj E.T i j →
        ‖E.res g z i j‖ ≤ (N : ℝ) ^ δ * edgeControl N ε z + (16 / z.re ^ 2) *
          ∑ a ∈ comp E.T i, ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖) ∧
      ‖(N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ δ * min (edgeControl N ε z)
          ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) := by
  intro z hre hre4 hη_lo hη_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set h : ℝ := (N : ℝ) ^ (-6 : ℤ)
  set ηmin : ℝ := (N : ℝ) ^ (-1 + γ)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hηmin_pos : 0 < ηmin := by dsimp only [ηmin]; positivity
  have hz_pos : 0 < z.im := hηmin_pos.trans_le hη_lo
  have hη_inv : 1 / ηmin ≤ (N : ℝ) := by
    dsimp only [ηmin]; rw [one_div, ← Real.rpow_neg hNpos.le]
    conv_rhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  obtain ⟨j_nat, hj_le, hj_dist⟩ := exists_natGrid_close hh_pos hre hre4
  obtain ⟨k_nat, hk_le, hk_dist⟩ := exists_natGrid_close hh_pos hη_lo hη_hi
  let j_fin : Fin (Nat.ceil ((4 - 3 / 2 : ℝ) / h) + 1) := ⟨j_nat, Nat.lt_succ_of_le hj_le⟩
  let k_fin : Fin (Nat.ceil ((2 - ηmin) / h) + 1) := ⟨k_nat, Nat.lt_succ_of_le hk_le⟩
  set z₀ : ℂ := ⟨natGrid (3 / 2) 4 h j_fin.val, natGrid ηmin 2 h k_fin.val⟩
  have hz₀_re := natGrid_mem (a := 3 / 2) (b := 4) (by norm_num) hh_pos.le j_fin.val
  have hz₀_im := natGrid_mem (a := ηmin) (b := 2) hηmin_le2 hh_pos.le k_fin.val
  have hz₀_pos : 0 < z₀.im := hηmin_pos.trans_le hz₀_im.1
  have hdist : ‖z - z₀‖ ≤ 2 * (N : ℝ) ^ (-6 : ℤ) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (z - z₀)
    simp only [Complex.sub_re, Complex.sub_im] at h1
    dsimp only [z₀, j_fin, k_fin, h] at hj_dist hk_dist h1 ⊢
    linarith
  have hΨ_pos : 0 < edgeControl N ε z := edgeControl_pos E.hN ε hz_pos
  have hΨ_ge1 : 1 / ((N : ℝ) * z.im) ≤ edgeControl N ε z := by
    rw [edgeControl_def, edgePsi_def]
    have := Real.sqrt_nonneg ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))
    have : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by positivity
    linarith
  have hΨ_ge2 : (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ edgeControl N ε z := by
    rw [edgeControl_def, edgePsi_def]
    have := Real.sqrt_nonneg ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))
    have : 0 ≤ 1 / ((N : ℝ) * z.im) := by positivity
    linarith
  have hΨ_ge_12N : 1 / (2 * (N : ℝ)) ≤ edgeControl N ε z :=
    (one_div_le_one_div_of_le (by positivity) (by nlinarith [hη_hi])).trans hΨ_ge1
  have hΨ_close : edgeControl N ε z₀ ≤ 3 * edgeControl N ε z := by
    have h1N_le : (1 : ℝ) / N ≤ ηmin := by
      dsimp only [ηmin]; rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact edgeControl_le_three_mul_of_close (by omega) (h1N_le.trans hη_lo)
      (h1N_le.trans hz₀_im.1) hdist
  have hN3_le_Ψ : 6 * (N : ℝ) ^ (-3 : ℤ) ≤ edgeControl N ε z := by
    have h1 : 6 * (N : ℝ) ^ (-3 : ℤ) ≤ 1 / (2 * (N : ℝ)) := by
      rw [show (N : ℝ) ^ (-3 : ℤ) = (N : ℝ) ^ (-3 : ℝ) by norm_cast,
        show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hNpos.le,
        one_div, mul_inv_le_iff₀ (by positivity)]
      have hN3 : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ 3 := by norm_cast
      rw [hN3]; field_simp [hNpos.ne']
      have hN16r : (16 : ℝ) ≤ N := by exact_mod_cast hN16
      nlinarith
    exact h1.trans hΨ_ge_12N
  have hN3_le_Ψ2 : 6 * (N : ℝ) ^ (-3 : ℤ) ≤
      (edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im) := by
    have hrt_le : Real.sqrt (|z.re - 2| + z.im) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : |z.re - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hrt_pos : 0 < Real.sqrt (|z.re - 2| + z.im) := Real.sqrt_pos.mpr (by positivity)
    have hsq : (1 / (2 * (N : ℝ))) ^ 2 ≤ (edgeControl N ε z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hΨ_ge_12N 2
    have h1 : 6 * (N : ℝ) ^ (-3 : ℤ) ≤ (1 / (2 * (N : ℝ))) ^ 2 / 2 := by
      rw [show (N : ℝ) ^ (-3 : ℤ) = (N : ℝ) ^ (-3 : ℝ) by norm_cast,
        show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hNpos.le]
      have hN3 : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ 3 := by norm_cast
      rw [hN3, mul_inv_le_iff₀ (by positivity)]
      have hN1000 : (1000 : ℝ) ≤ N := by
        rw [Real.rpow_neg_one, mul_inv_le_iff₀ hNpos] at hN_lip; linarith
      field_simp [hNpos.ne']; nlinarith
    exact h1.trans (div_le_div₀ (sq_nonneg _) hsq hrt_pos hrt_le)
  have hNδ_split : (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) = (N : ℝ) ^ δ := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hNδ2_ge1 : 1 ≤ (N : ℝ) ^ (δ / 2) := Real.one_le_rpow hN1 (by linarith)
  have hg_pt := hgrid j_fin k_fin
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · have hlip := lip_res_sub_blockResolvent_B E g hηmin_pos hη_inv hη_lo hz₀_im.1 hdist a b
    have htri : ‖E.res g z a b - blockResolvent E.B z a b‖ ≤
        ‖E.res g z₀ a b - blockResolvent E.B z₀ a b‖ +
        ‖(E.res g z a b - blockResolvent E.B z a b) -
          (E.res g z₀ a b - blockResolvent E.B z₀ a b)‖ := by
      have := norm_add_le (E.res g z₀ a b - blockResolvent E.B z₀ a b)
        ((E.res g z a b - blockResolvent E.B z a b) - (E.res g z₀ a b - blockResolvent E.B z₀ a b))
      rwa [add_sub_cancel] at this
    calc ‖E.res g z a b - blockResolvent E.B z a b‖
        ≤ (N : ℝ) ^ (δ / 2) * (3 * edgeControl N ε z) + edgeControl N ε z := by
          have h1 := (hg_pt.1 a b hab).trans (mul_le_mul_of_nonneg_left hΨ_close (by positivity))
          linarith only [htri, h1, hlip, hN3_le_Ψ]
      _ ≤ (19000 + 25 * C_B) * ((N : ℝ) ^ (δ / 2) * edgeControl N ε z) := by
          have hC_B := E.hC_B
          have hprod : 0 < (N : ℝ) ^ (δ / 2) * edgeControl N ε z := mul_pos (by positivity) hΨ_pos
          have hle : edgeControl N ε z ≤ (N : ℝ) ^ (δ / 2) * edgeControl N ε z :=
            le_mul_of_one_le_left hΨ_pos.le hNδ2_ge1
          nlinarith only [hle, hC_B, hprod]
      _ ≤ (N : ℝ) ^ (δ / 2) * ((N : ℝ) ^ (δ / 2) * edgeControl N ε z) :=
          mul_le_mul_of_nonneg_right hC_dom (by positivity)
      _ = (N : ℝ) ^ δ * edgeControl N ε z := by rw [← mul_assoc, hNδ_split]
  · have hM0 : blockResolvent E.B z a b = 0 :=
      blockResolvent_apply_eq_zero_of_not_rel (equivalence_twoStepAdj_of_goodGraph E.hT)
        E.hB_herm (fun _ _ hxy ↦ E.b_eq_zero_of_not_twoStepAdj hxy) hz_pos hab
    have hM0' : blockResolvent E.B z₀ a b = 0 :=
      blockResolvent_apply_eq_zero_of_not_rel (equivalence_twoStepAdj_of_goodGraph E.hT)
        E.hB_herm (fun _ _ hxy ↦ E.b_eq_zero_of_not_twoStepAdj hxy) hz₀_pos hab
    have hlip := lip_res_sub_blockResolvent_B E g hηmin_pos hη_inv hη_lo hz₀_im.1 hdist a b
    rw [hM0, hM0', sub_zero, sub_zero] at hlip
    have htri : ‖E.res g z a b‖ ≤ ‖E.res g z₀ a b‖ + ‖E.res g z a b - E.res g z₀ a b‖ := by
      have := norm_add_le (E.res g z₀ a b) (E.res g z a b - E.res g z₀ a b)
      rwa [add_sub_cancel] at this
    have hsum_X : ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖ ≤ 27 := by
      have hca : ((comp E.T a).card : ℝ) ≤ 3 := by
        exact_mod_cast card_comp_le_three_of_goodGraph E.hT a
      have hcb : ((comp E.T b).card : ℝ) ≤ 3 := by
        exact_mod_cast card_comp_le_three_of_goodGraph E.hT b
      calc ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖
          ≤ ∑ _x ∈ comp E.T a, ∑ _y ∈ comp E.T b, (3 : ℝ) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
              (norm_hermOfCoord_le_of_support hg_supp x y).trans (by
                have h1 : (N : ℝ) ^ (-stage2OffExp ε) ≤ 1 :=
                  Real.rpow_le_one_of_one_le_of_nonpos hN1
                    (by rw [stage2OffExp_def, stage2Delta_def]; linarith [lt_min E.hε zero_lt_one])
                linarith)
        _ = ((comp E.T a).card : ℝ) * (((comp E.T b).card : ℝ) * 3) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * (3 * 3) :=
            mul_le_mul hca (mul_le_mul_of_nonneg_right hcb (by norm_num)) (by positivity)
              (by norm_num)
        _ = 27 := by norm_num
    have hcoef_diff : 16 / z₀.re ^ 2 - 16 / z.re ^ 2 ≤ 30 * (N : ℝ) ^ (-6 : ℤ) := by
      have h1 : 16 / z₀.re ^ 2 - 16 / z.re ^ 2 =
          16 * ((z.re - z₀.re) * (z.re + z₀.re)) / (z₀.re ^ 2 * z.re ^ 2) := by
        field_simp [(by linarith : z₀.re ≠ 0), (by linarith : z.re ≠ 0)]; ring
      rw [h1]
      have hnum : 16 * ((z.re - z₀.re) * (z.re + z₀.re)) ≤ 128 * h := by
        have hre_d : z.re - z₀.re ≤ h := (abs_le.mp hj_dist).2
        have hre_sum : z.re + z₀.re ≤ 8 := by linarith only [hre4, hz₀_re.2]
        nlinarith only [hre_d, hre_sum, hz₀_re.1, hre, hh_pos]
      have hden : (81 / 16 : ℝ) ≤ z₀.re ^ 2 * z.re ^ 2 := by
        have h1' : (9 / 4 : ℝ) ≤ z₀.re ^ 2 := by nlinarith only [hz₀_re.1]
        have h2' : (9 / 4 : ℝ) ≤ z.re ^ 2 := by nlinarith only [hre]
        nlinarith only [h1', h2']
      calc _ ≤ (128 * h) / (81 / 16) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hden
        _ ≤ 30 * h := by linarith only [hh_pos]
    have hX_err : (16 / z₀.re ^ 2 - 16 / z.re ^ 2) *
        ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖ ≤ edgeControl N ε z := by
      have hsum_nn : 0 ≤ ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h1 : (16 / z₀.re ^ 2 - 16 / z.re ^ 2) *
          ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖ ≤ 810 * (N : ℝ) ^ (-6 : ℤ) := by
        nlinarith only [hcoef_diff, hsum_X, hsum_nn, hh_pos]
      have h2 : 810 * (N : ℝ) ^ (-6 : ℤ) ≤ 6 * (N : ℝ) ^ (-3 : ℤ) := by
        have h16 : (135 : ℝ) ≤ (N : ℝ) ^ (3 : ℤ) := by
          have h16r : (16 : ℝ) ≤ N := by exact_mod_cast hN16
          have h2' : (256 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [h16r]
          have h3 : (N : ℝ) ^ (3 : ℤ) = (N : ℝ) ^ 3 := by norm_cast
          rw [h3]; nlinarith only [h16r, h2']
        have hmul : (N : ℝ) ^ (-6 : ℤ) * (N : ℝ) ^ (3 : ℤ) = (N : ℝ) ^ (-3 : ℤ) := by
          rw [← zpow_add₀ hNpos.ne']; norm_num
        nlinarith only [zpow_pos hNpos (-6 : ℤ), h16, hmul]
      exact h1.trans (h2.trans hN3_le_Ψ)
    have h2 := (hg_pt.2.1 a b hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hΨ_close (by positivity)) le_rfl)
    have hsplit_X : (16 / z₀.re ^ 2) * ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖ =
        (16 / z.re ^ 2) * ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖ +
        (16 / z₀.re ^ 2 - 16 / z.re ^ 2) *
          ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖ := by
      ring
    have hcomb : ‖E.res g z a b‖ ≤
        ((N : ℝ) ^ (δ / 2) * (3 * edgeControl N ε z) + 2 * edgeControl N ε z) +
        (16 / z.re ^ 2) * ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖ := by
      linarith only [htri, h2, hlip, hN3_le_Ψ, hsplit_X, hX_err]
    refine hcomb.trans (add_le_add ?_ le_rfl)
    have hC_B := E.hC_B
    calc (N : ℝ) ^ (δ / 2) * (3 * edgeControl N ε z) + 2 * edgeControl N ε z
        ≤ (19000 + 25 * C_B) * ((N : ℝ) ^ (δ / 2) * edgeControl N ε z) := by
          have hprod : 0 < (N : ℝ) ^ (δ / 2) * edgeControl N ε z := mul_pos (by positivity) hΨ_pos
          have hle : edgeControl N ε z ≤ (N : ℝ) ^ (δ / 2) * edgeControl N ε z :=
            le_mul_of_one_le_left hΨ_pos.le hNδ2_ge1
          nlinarith only [hle, hC_B, hprod]
      _ ≤ (N : ℝ) ^ (δ / 2) * ((N : ℝ) ^ (δ / 2) * edgeControl N ε z) :=
          mul_le_mul_of_nonneg_right hC_dom (by positivity)
      _ = (N : ℝ) ^ δ * edgeControl N ε z := by rw [← mul_assoc, hNδ_split]
  · set vbar : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z i i - blockResolvent E.B z i i)
    set vbar₀ : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z₀ i i - blockResolvent E.B z₀ i i)
    have htr_split : (N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z =
        vbar + (N : ℂ)⁻¹ * ∑ k : Fin N,
          (blockResolvent E.B z k k - resolventTransform (semicircleReal 0 1) z) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr E.hN.ne'
      dsimp only [vbar]
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hsum : ∑ k : Fin N, ((E.res g z k k - blockResolvent E.B z k k) +
          (blockResolvent E.B z k k - resolventTransform (semicircleReal 0 1) z)) =
          (∑ k : Fin N, E.res g z k k) - (N : ℂ) * resolventTransform (semicircleReal 0 1) z := by
        simp only [sub_add_sub_cancel, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hsum, mul_sub]; field_simp [hNne]
    have hv_lip : ‖vbar - vbar₀‖ ≤ 6 * (N : ℝ) ^ (-3 : ℤ) := by
      have hrew : vbar - vbar₀ = (N : ℂ)⁻¹ * ∑ i : Fin N,
          ((E.res g z i i - blockResolvent E.B z i i) -
            (E.res g z₀ i i - blockResolvent E.B z₀ i i)) := by
        dsimp only [vbar, vbar₀]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, _‖
          ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (6 * (N : ℝ) ^ (-3 : ℤ)) := mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
              lip_res_sub_blockResolvent_B E g hηmin_pos hη_inv hη_lo hz₀_im.1 hdist i i))
            (by positivity)
        _ = 6 * (N : ℝ) ^ (-3 : ℤ) := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
    have hB_tr := norm_avg_blockResolvent_B_sub_le E hB_le4 hz_pos
    have h23_le_Ψ2 : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤ (edgeControl N ε z) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hΨ_ge2 2
      rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le] at hsq
      refine (Real.rpow_le_rpow_of_exponent_le hN1 ?_).trans hsq
      rw [stage2Delta_def]; push_cast; linarith [lt_min E.hε zero_lt_one]
    have h23_le_Ψ : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤ edgeControl N ε z :=
      (Real.rpow_le_rpow_of_exponent_le hN1 (by
        rw [stage2Delta_def]; linarith [lt_min E.hε zero_lt_one])).trans hΨ_ge2
    have hrt_le2 : Real.sqrt (|z.re - 2| + z.im) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : |z.re - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hrt_pos : 0 < Real.sqrt (|z.re - 2| + z.im) := Real.sqrt_pos.mpr (by positivity)
    have hrt_comp : Real.sqrt (|z.re - 2| + z.im) ≤ 2 * ‖semicircleStabilityDenom 0 1 z₀‖ := by
      have h1 := sqrt_abs_re_sub_two_add_im_le_norm_stabilityDenom hz₀_re.1 hz₀_pos
      have h2 : |z.re - 2| + z.im ≤ 4 * (|z₀.re - 2| + z₀.im) := by
        have hd1 : |z.re - 2| - |z₀.re - 2| ≤ h := by
          calc |z.re - 2| - |z₀.re - 2| ≤ |(z.re - 2) - (z₀.re - 2)| := abs_sub_abs_le_abs_sub _ _
            _ = |z.re - z₀.re| := by ring_nf
            _ ≤ h := hj_dist
        have hd2 : z.im - z₀.im ≤ h := (abs_le.mp hk_dist).2
        have hh_z0 : h ≤ z₀.im / 4 :=
          hh_le_η.trans (div_le_div_of_nonneg_right hz₀_im.1 (by norm_num))
        linarith [abs_nonneg (z₀.re - 2), hz₀_pos]
      calc Real.sqrt (|z.re - 2| + z.im) ≤ Real.sqrt (4 * (|z₀.re - 2| + z₀.im)) :=
            Real.sqrt_le_sqrt h2
        _ = 2 * Real.sqrt (|z₀.re - 2| + z₀.im) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
        _ ≤ 2 * ‖semicircleStabilityDenom 0 1 z₀‖ := mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hv_tri : ‖vbar‖ ≤ ‖vbar₀‖ + ‖vbar - vbar₀‖ := by
      have := norm_add_le vbar₀ (vbar - vbar₀); rwa [add_sub_cancel] at this
    rw [htr_split, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ δ)]
    refine (norm_add_le _ _).trans (le_min ?_ ?_)
    · have h1 : ‖vbar₀‖ ≤ 105 * (N : ℝ) ^ (δ / 2) * edgeControl N ε z := by
        have := hg_pt.2.2.1.trans (mul_le_mul_of_nonneg_left hΨ_close (by positivity))
        linarith
      have hC_B := E.hC_B
      calc ‖vbar‖ + ‖(N : ℂ)⁻¹ * ∑ k : Fin N,
              (blockResolvent E.B z k k - resolventTransform (semicircleReal 0 1) z)‖
          ≤ 105 * (N : ℝ) ^ (δ / 2) * edgeControl N ε z + edgeControl N ε z +
              (7 / 3) * C_B * edgeControl N ε z := by
            have hB1 := hB_tr.trans (mul_le_mul_of_nonneg_left h23_le_Ψ (by positivity))
            linarith only [hv_tri, h1, hv_lip, hN3_le_Ψ, hB1]
        _ ≤ (19000 + 25 * C_B) * ((N : ℝ) ^ (δ / 2) * edgeControl N ε z) := by
            have hprod : 0 < (N : ℝ) ^ (δ / 2) * edgeControl N ε z :=
              mul_pos (by positivity) hΨ_pos
            have hle : edgeControl N ε z ≤ (N : ℝ) ^ (δ / 2) * edgeControl N ε z :=
              le_mul_of_one_le_left hΨ_pos.le hNδ2_ge1
            nlinarith only [hle, hC_B, hprod]
        _ ≤ (N : ℝ) ^ (δ / 2) * ((N : ℝ) ^ (δ / 2) * edgeControl N ε z) :=
            mul_le_mul_of_nonneg_right hC_dom (by positivity)
        _ = (N : ℝ) ^ δ * edgeControl N ε z := by rw [← mul_assoc, hNδ_split]
    · have ha₀_pos : 0 < ‖semicircleStabilityDenom 0 1 z₀‖ :=
        (Real.sqrt_pos.mpr (by positivity)).trans_le
          (sqrt_abs_re_sub_two_add_im_le_norm_stabilityDenom hz₀_re.1 hz₀_pos)
      have h1 : ‖vbar₀‖ ≤ 18900 * (N : ℝ) ^ (δ / 2) *
          ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) := by
        have hΨ2 : (edgeControl N ε z₀) ^ 2 ≤ 9 * (edgeControl N ε z) ^ 2 := by
          have := pow_le_pow_left₀ (edgeControl_pos E.hN ε hz₀_pos).le hΨ_close 2
          linarith
        have hdiv : 1 / ‖semicircleStabilityDenom 0 1 z₀‖ ≤ 2 / Real.sqrt (|z.re - 2| + z.im) := by
          rw [div_le_div_iff₀ ha₀_pos hrt_pos]; linarith
        calc ‖vbar₀‖ ≤ (1050 * (N : ℝ) ^ (δ / 2) * (edgeControl N ε z₀) ^ 2) *
                (1 / ‖semicircleStabilityDenom 0 1 z₀‖) := by
              simpa only [mul_one_div] using hg_pt.2.2.2
          _ ≤ (1050 * (N : ℝ) ^ (δ / 2) * (9 * (edgeControl N ε z) ^ 2)) *
                (2 / Real.sqrt (|z.re - 2| + z.im)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hΨ2 (by positivity)) hdiv (by positivity)
                (by positivity)
          _ = 18900 * (N : ℝ) ^ (δ / 2) *
                ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) := by ring
      have hB2 : (7 / 3) * C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤
          (14 / 3) * C_B * ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) := by
        have h1' : (edgeControl N ε z) ^ 2 ≤
            2 * ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) := by
          rw [mul_div_assoc', le_div_iff₀ hrt_pos]
          exact (mul_le_mul_of_nonneg_left hrt_le2 (sq_nonneg _)).trans_eq (mul_comm _ _)
        have hC_B := E.hC_B
        nlinarith only [h23_le_Ψ2, h1', hC_B]
      have hC_B := E.hC_B
      have hq_pos : 0 < (edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im) := by positivity
      calc ‖vbar‖ + ‖(N : ℂ)⁻¹ * ∑ k : Fin N,
              (blockResolvent E.B z k k - resolventTransform (semicircleReal 0 1) z)‖
          ≤ 18900 * (N : ℝ) ^ (δ / 2) *
              ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) +
            ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) +
            (14 / 3) * C_B * ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) := by
            linarith only [hv_tri, h1, hv_lip, hN3_le_Ψ2, hB_tr, hB2]
        _ ≤ (19000 + 25 * C_B) * ((N : ℝ) ^ (δ / 2) *
              ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im))) := by
            have hq_prod : 0 < (N : ℝ) ^ (δ / 2) *
                ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) :=
              mul_pos (by positivity) hq_pos
            have hq_le : (edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im) ≤
                (N : ℝ) ^ (δ / 2) * ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) :=
              le_mul_of_one_le_left hq_pos.le hNδ2_ge1
            nlinarith only [hq_le, hC_B, hq_prod]
        _ ≤ (N : ℝ) ^ (δ / 2) * ((N : ℝ) ^ (δ / 2) *
              ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im))) :=
            mul_le_mul_of_nonneg_right hC_dom (by positivity)
        _ = (N : ℝ) ^ δ * ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) := by
            rw [← mul_assoc, hNδ_split]

/-- **Strong Edge Local Semicircle Law** on `[3 / 2, 4] × [N ^ (-1 + γ), 2]`:
for any `γ ∈ (0, 1)`, `δ > 0`, and `D > 0`, there exists `N₀` such that for all `N ≥ N₀` and any
Stage-2 ensemble `E`, with probability at least `1 - N ^ (-D)`, simultaneously for all
`z ∈ [3 / 2, 4] × [N ^ (-1 + γ), 2]`:
1. In-block entrywise bound: `‖G_{ij} - M_{ij}‖ ≤ N ^ δ * edgeControl N ε z`;
2. Off-block entrywise bound:
   `‖G_{ij}‖ ≤ N ^ δ * edgeControl N ε z + (16 / z.re²) * ∑_{a ∈ C_i, b ∈ C_j} ‖X_{ab}‖`;
3. Sharp averaged-trace bound:
   `‖s_N(z) - m_sc(z)‖ ≤ N ^ δ * min Ψ (Ψ² / √(|z.re - 2| + z.im))`. -/
theorem strong_edge_local_law
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ δ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε)
    (hC_B : 0 < C_B) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hC_4 : 0 < C_4)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
      ∃ Ω : Set (Fin N × Fin N → ℝ),
        MeasurableSet Ω ∧
        (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) ∧
        ∀ g ∈ Ω, ∀ z : ℂ,
          3 / 2 ≤ z.re → z.re ≤ 4 → (N : ℝ) ^ (-1 + γ) ≤ z.im → z.im ≤ 2 →
          (∀ i j : Fin N, twoStepAdj E.T i j →
            ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖ ≤
              (N : ℝ) ^ δ * edgeControl N ε z) ∧
          (∀ i j : Fin N, ¬ twoStepAdj E.T i j →
            ‖E.res g z i j‖ ≤
              (N : ℝ) ^ δ * edgeControl N ε z +
                (16 / z.re ^ 2) * ∑ a ∈ comp E.T i, ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖) ∧
          ‖(N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z‖ ≤
            (N : ℝ) ^ δ * min (edgeControl N ε z)
              ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) := by
  set ρ₀ : ℝ := min (γ / 8) (1 / 12)
  have hρ₀_pos : 0 < ρ₀ := lt_min (by positivity) (by norm_num)
  have hδ₂_pos : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min hε zero_lt_one; positivity
  have hstage1_pos : 0 < stage1OffExp ε := by
    rw [stage1OffExp_def]; have := lt_min hε zero_lt_one; positivity
  set ζ : ℝ := min (min (ρ₀ / 20) (stage2Delta ε / 20)) (min (1 / 30) (δ / 64))
  have hζ_pos : 0 < ζ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by norm_num) (by positivity))
  have hζ_ρ : ζ ≤ ρ₀ / 20 := (min_le_left _ _).trans (min_le_left _ _)
  have hζ_δ : ζ ≤ stage2Delta ε / 20 := (min_le_left _ _).trans (min_le_right _ _)
  have hζ_30 : 10 * ζ ≤ 1 / 3 := by
    have : ζ ≤ 1 / 30 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hζ_64 : ζ ≤ δ / 64 := (min_le_right _ _).trans (min_le_right _ _)
  set K : ℕ := Nat.ceil (4 / δ) + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  set β_of : ℕ → ℝ := fun s ↦ Nat.rec (1 / 3) (fun _ b ↦ b / 2 + 5 * ζ) s
  have hβ_closed : ∀ s : ℕ, β_of s ≤ (1 / 3) * ((1 / 2 : ℝ) ^ s) + 10 * ζ := by
    intro s; induction s with
    | zero => have h0 : β_of 0 = 1 / 3 := rfl; rw [h0, pow_zero, mul_one]; linarith
    | succ s ih =>
      have heq : β_of (s + 1) = β_of s / 2 + 5 * ζ := rfl
      rw [heq, pow_succ]; linarith
  have hpow_le : ((1 / 2 : ℝ) ^ (K - 1)) ≤ δ / 4 := by
    have h1 : ((K - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K - 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := K - 1)).le
    have h2 : 4 / δ ≤ ((K - 1 : ℕ) : ℝ) := by
      have : K - 1 = Nat.ceil (4 / δ) := Nat.add_sub_cancel _ 1
      rw [this]; exact Nat.le_ceil _
    have h3 : 4 / δ ≤ (2 : ℝ) ^ (K - 1) := h2.trans h1
    rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
    rwa [inv_div]
  have hβ_prev : β_of (K - 1) + 6 * ζ ≤ δ / 2 := by
    have h1 := hβ_closed (K - 1)
    linarith only [h1, hpow_le, hζ_64, hδ]
  have hβ_K : β_of K ≤ δ / 2 := by
    have h1 : β_of K = β_of (K - 1) / 2 + 5 * ζ := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega]
    have h2 := hβ_closed (K - 1)
    linarith only [h1, h2, hpow_le, hζ_64, hδ]
  have hiter := strong_grid_iter_K hc₁ hc₁₂ hc₃ hε hC_B hC_M hC_v hC_4 hγ hγ1 hζ_pos hζ_ρ hζ_δ
    hζ_30 hD K
  have hAll : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
        ∃ Ω : Set (Fin N × Fin N → ℝ),
          MeasurableSet Ω ∧
          (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) ∧
          ∀ g ∈ Ω, ∀ z : ℂ,
            3 / 2 ≤ z.re → z.re ≤ 4 → (N : ℝ) ^ (-1 + γ) ≤ z.im → z.im ≤ 2 →
            (∀ i j : Fin N, twoStepAdj E.T i j →
              ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖ ≤
                (N : ℝ) ^ δ * edgeControl N ε z) ∧
            (∀ i j : Fin N, ¬ twoStepAdj E.T i j →
              ‖E.res g z i j‖ ≤
                (N : ℝ) ^ δ * edgeControl N ε z +
                  (16 / z.re ^ 2) * ∑ a ∈ comp E.T i, ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖) ∧
            ‖(N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z‖ ≤
              (N : ℝ) ^ δ * min (edgeControl N ε z)
                ((edgeControl N ε z) ^ 2 / Real.sqrt (|z.re - 2| + z.im)) := by
    filter_upwards [hiter, Filter.eventually_ge_atTop 1000,
      eventually_mul_rpow_neg_le (α := stage1OffExp ε) (C := C_B) (B := 1 / 4)
        hstage1_pos (by norm_num),
      eventually_mul_rpow_neg_le (α := 1 - γ) (C := 1) (B := 2) (by linarith) (by norm_num),
      eventually_mul_rpow_neg_le (α := 5 + γ) (C := 4) (B := 1) (by linarith) zero_lt_one,
      eventually_mul_rpow_neg_le (α := δ / 2) (C := 19000 + 25 * C_B) (B := 1) (by positivity)
        zero_lt_one]
      with N hiterN hN1000 hB4 hη2 hhh hCdom E
    have hN16 : 16 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hηmin_le2 : (N : ℝ) ^ (-1 + γ) ≤ 2 := by
      simpa only [one_mul, show -(1 - γ) = -1 + γ by ring] using hη2
    have hh_le_η : (N : ℝ) ^ (-6 : ℤ) ≤ (N : ℝ) ^ (-1 + γ) / 4 := by
      rw [show (N : ℝ) ^ (-6 : ℤ) = (N : ℝ) ^ (-6 : ℝ) by norm_cast, le_div_iff₀ (by norm_num)]
      calc (N : ℝ) ^ (-6 : ℝ) * 4 = (4 * (N : ℝ) ^ (-(5 + γ))) * (N : ℝ) ^ (-1 + γ) := by
            rw [mul_comm _ (4 : ℝ), mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ 1 * (N : ℝ) ^ (-1 + γ) := mul_le_mul_of_nonneg_right hhh (by positivity)
        _ = (N : ℝ) ^ (-1 + γ) := one_mul _
    have hC_dom : 19000 + 25 * C_B ≤ (N : ℝ) ^ (δ / 2) := by
      rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at hCdom; linarith
    have hN_lip : 1000 * (N : ℝ) ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one, mul_inv_le_iff₀ hNpos]
      have : (1000 : ℝ) ≤ N := by exact_mod_cast hN1000
      linarith
    obtain ⟨Ω, hΩ_m, hΩ_supp, hΩ_prob, hΩ_grid⟩ := hiterN E
    refine ⟨Ω, hΩ_m, hΩ_prob, fun g hg z hre hre4 hη_lo hη_hi ↦ ?_⟩
    have hgs : g ∈ supportEvent E := hΩ_supp hg
    have hdom := strong_grid_to_domain E hgs hN16 hγ hγ1 hδ (E.hB_op.trans hB4) hηmin_le2 hh_le_η
      hC_dom hN_lip (fun j k ↦ by
        have hgjk := hΩ_grid g hg j k
        have hv := hgjk.2.2.2.2 hK1
        set z_jk : ℂ := ⟨natGrid (3 / 2) 4 ((N : ℝ) ^ (-6 : ℤ)) j.val,
          natGrid ((N : ℝ) ^ (-1 + γ)) 2 ((N : ℝ) ^ (-6 : ℤ)) k.val⟩
        have hΨ_nn : 0 ≤ edgeControl N ε z_jk :=
          (edgeControl_pos E.hN ε (lt_of_lt_of_le (by positivity)
            (natGrid_mem hηmin_le2 (by positivity) k.val).1)).le
        have hΛ_le : min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ (β_of K) * edgeControl N ε z_jk) ≤
            (N : ℝ) ^ (δ / 2) * edgeControl N ε z_jk :=
          (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hN1 hβ_K) hΨ_nn)
        have hσ_le : min ((N : ℝ) ^ (-2 * ρ₀))
            ((N : ℝ) ^ (β_of (K - 1) / 2) * edgeControl N ε z_jk) ≤
            (N : ℝ) ^ (β_of (K - 1) / 2) * edgeControl N ε z_jk := min_le_right _ _
        have hv1 : 35 * (N : ℝ) ^ (3 * ζ) *
            min ((N : ℝ) ^ (-2 * ρ₀)) ((N : ℝ) ^ (β_of (K - 1) / 2) * edgeControl N ε z_jk) ≤
            35 * (N : ℝ) ^ (δ / 2) * edgeControl N ε z_jk := by
          calc _ ≤ 35 * (N : ℝ) ^ (3 * ζ) * ((N : ℝ) ^ (β_of (K - 1) / 2) * edgeControl N ε z_jk) :=
                mul_le_mul_of_nonneg_left hσ_le (by positivity)
            _ = 35 * (N : ℝ) ^ (β_of (K - 1) / 2 + 3 * ζ) * edgeControl N ε z_jk := by
                rw [mul_assoc, ← mul_assoc ((N : ℝ) ^ (3 * ζ)), ← Real.rpow_add hNpos, mul_assoc]
                congr 3; ring
            _ ≤ 35 * (N : ℝ) ^ (δ / 2) * edgeControl N ε z_jk :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hN1 (by
                    have hnn : 0 ≤ β_of (K - 1) := by
                      clear hβ_prev hβ_K hΛ_le hσ_le hv hgjk
                      induction (K - 1) with
                      | zero => norm_num [β_of]
                      | succ s ih =>
                        have : β_of (s + 1) = β_of s / 2 + 5 * ζ := rfl
                        linarith
                    linarith)) (by norm_num)) hΨ_nn
        have hv2 : 1050 * (N : ℝ) ^ (6 * ζ) *
            (min ((N : ℝ) ^ (-2 * ρ₀)) ((N : ℝ) ^ (β_of (K - 1) / 2) * edgeControl N ε z_jk)) ^ 2 /
            ‖semicircleStabilityDenom 0 1 z_jk‖ ≤
            1050 * (N : ℝ) ^ (δ / 2) * (edgeControl N ε z_jk) ^ 2 /
            ‖semicircleStabilityDenom 0 1 z_jk‖ := by
          refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
          have hσ2 : (min ((N : ℝ) ^ (-2 * ρ₀))
              ((N : ℝ) ^ (β_of (K - 1) / 2) * edgeControl N ε z_jk)) ^ 2 ≤
              (N : ℝ) ^ (β_of (K - 1)) * (edgeControl N ε z_jk) ^ 2 := by
            have h1 := pow_le_pow_left₀ (le_min (by positivity) (by positivity)) hσ_le 2
            rwa [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le,
              show β_of (K - 1) / 2 * (2 : ℕ) = β_of (K - 1) by push_cast; ring] at h1
          calc _ ≤ 1050 * (N : ℝ) ^ (6 * ζ) *
                ((N : ℝ) ^ (β_of (K - 1)) * (edgeControl N ε z_jk) ^ 2) :=
                mul_le_mul_of_nonneg_left hσ2 (by positivity)
            _ = 1050 * (N : ℝ) ^ (β_of (K - 1) + 6 * ζ) * (edgeControl N ε z_jk) ^ 2 := by
                rw [mul_assoc, ← mul_assoc ((N : ℝ) ^ (6 * ζ)), ← Real.rpow_add hNpos, mul_assoc]
                congr 3; ring
            _ ≤ 1050 * (N : ℝ) ^ (δ / 2) * (edgeControl N ε z_jk) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hN1 hβ_prev) (by norm_num)) (sq_nonneg _)
        exact ⟨fun a b hab ↦ (hgjk.2.2.1 a b hab).trans hΛ_le,
          fun a b hab ↦ (hgjk.2.2.2.1 a b hab).trans (add_le_add hΛ_le le_rfl),
          hv.1.trans hv1, hv.2.trans hv2⟩) z hre hre4 hη_lo hη_hi
    rw [blockTotal_eq_B_of_support hgs]
    exact hdom
  exact Filter.eventually_atTop.mp hAll

/-- Companion form of `strong_edge_local_law` with the explicit averaged-trace error bound
`N ^ δ * (1 / (N * z.im) + min (N^(-1/3 - δ₂)) (N^(-2/3 - 2 δ₂) / √(|z.re - 2| + z.im)))`. -/
theorem strong_edge_local_law_explicit
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ δ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε)
    (hC_B : 0 < C_B) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hC_4 : 0 < C_4)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
      ∃ Ω : Set (Fin N × Fin N → ℝ),
        MeasurableSet Ω ∧
        (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) ∧
        ∀ g ∈ Ω, ∀ z : ℂ,
          3 / 2 ≤ z.re → z.re ≤ 4 → (N : ℝ) ^ (-1 + γ) ≤ z.im → z.im ≤ 2 →
          ‖(N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z‖ ≤
            (N : ℝ) ^ δ * (1 / ((N : ℝ) * z.im) +
              min ((N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε))
                ((N : ℝ) ^ (-(2 : ℝ) / 3 - 2 * stage2Delta ε) /
                  Real.sqrt (|z.re - 2| + z.im))) := by
  obtain ⟨N₁, hstrong⟩ := strong_edge_local_law hc₁ hc₁₂ hc₃ hε hC_B hC_M hC_v hC_4
    hγ hγ1 (by positivity : 0 < δ / 2) hD
  have hEv : ∀ᶠ N : ℕ in Filter.atTop, N₁ ≤ N ∧ 10 ≤ (N : ℝ) ^ (δ / 2) := by
    filter_upwards [Filter.eventually_ge_atTop (max N₁ 2),
      eventually_mul_rpow_neg_le (α := δ / 2) (C := 10) (B := 1) (by positivity) zero_lt_one]
      with N hN h10
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine ⟨(le_max_left _ _).trans hN, ?_⟩
    rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h10; linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨N₀, fun N hN E ↦ ?_⟩
  obtain ⟨hN1, h10⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  obtain ⟨Ω, hΩ_m, hΩ_prob, hΩ_good⟩ := hstrong N hN1 E
  refine ⟨Ω, hΩ_m, hΩ_prob, fun g hg z hre hre4 hη_lo hη_hi ↦ ?_⟩
  have hz_pos : 0 < z.im := lt_of_lt_of_le (by positivity) hη_lo
  have h1 := (hΩ_good g hg z hre hre4 hη_lo hη_hi).2.2
  have h2 := min_edgeControl_le_explicit (ε := ε) E.hN hre hre4 hz_pos hη_hi
  have hnn : 0 ≤ 1 / ((N : ℝ) * z.im) + min ((N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε))
      ((N : ℝ) ^ (-(2 : ℝ) / 3 - 2 * stage2Delta ε) / Real.sqrt (|z.re - 2| + z.im)) := by
    have : 0 ≤ min ((N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε))
        ((N : ℝ) ^ (-(2 : ℝ) / 3 - 2 * stage2Delta ε) / Real.sqrt (|z.re - 2| + z.im)) :=
      le_min (by positivity) (by positivity)
    positivity
  calc _ ≤ (N : ℝ) ^ (δ / 2) * (10 * (1 / ((N : ℝ) * z.im) +
          min ((N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε))
            ((N : ℝ) ^ (-(2 : ℝ) / 3 - 2 * stage2Delta ε) / Real.sqrt (|z.re - 2| + z.im)))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = ((N : ℝ) ^ (δ / 2) * 10) * _ := by ring
    _ ≤ ((N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2)) * _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10 (by positivity)) hnn
    _ = (N : ℝ) ^ δ * _ := by rw [← Real.rpow_add hNpos]; congr 2; ring

/-- **Upper Edge Rigidity**: for any `γ > 0` and `D > 0`, with probability at least `1 - N ^ (-D)`,
every eigenvalue of `E.mat g` satisfies `λ_i ≤ 2 + N ^ (-2 / 3 + γ)`. -/
theorem edge_upper_rigidity
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε)
    (hC_B : 0 < C_B) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hC_4 : 0 < C_4)
    (hγ : 0 < γ) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
      ∃ Ω : Set (Fin N × Fin N → ℝ),
        MeasurableSet Ω ∧
        (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) ∧
        ∀ g ∈ Ω, ∀ i : Fin N,
          (E.isHermitian_mat g).eigenvalues i ≤ 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by
  set γ' : ℝ := min γ (1 / 4)
  have hγ'_pos : 0 < γ' := lt_min hγ (by norm_num)
  have hγ'_le : γ' ≤ 1 / 4 := min_le_right _ _
  have hγ'_le_γ : γ' ≤ γ := min_le_left _ _
  set γ_s : ℝ := 1 / 3 - γ' / 4
  have hγs_pos : 0 < γ_s := by dsimp only [γ_s]; linarith
  have hγs_lt1 : γ_s < 1 := by dsimp only [γ_s]; linarith
  obtain ⟨N₁, hstrong⟩ := strong_edge_local_law hc₁ hc₁₂ hc₃ hε hC_B hC_M hC_v hC_4
    hγs_pos hγs_lt1 (by positivity : 0 < γ' / 16) (by positivity : 0 < D + 1)
  obtain ⟨N₂, hge4⟩ := edge_no_eigenvalues_ge_four hc₁ hc₁₂ hc₃ hε hC_B hC_M hC_v hC_4
    (by positivity : 0 < D + 1)
  have hEv : ∀ᶠ N : ℕ in Filter.atTop,
      max (max N₁ N₂) 4 ≤ N ∧
      18 * (N : ℝ) ^ (-(3 : ℝ) * γ' / 16) < 1 := by
    filter_upwards [Filter.eventually_ge_atTop (max (max N₁ N₂) 4),
      eventually_mul_rpow_neg_le (α := 3 * γ' / 16) (C := 18) (B := 1 / 2)
        (by positivity) (by norm_num)] with N hN h18
    refine ⟨hN, ?_⟩
    have : -(3 * γ' / 16) = -(3 : ℝ) * γ' / 16 := by ring
    rw [this] at h18; linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨N₀, fun N hN E ↦ ?_⟩
  let _ := E.hν_prob
  obtain ⟨hNmax, h18⟩ := hN₀ N hN
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hNmax
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hNmax
  have hN4 : 4 ≤ N := (le_max_right _ _).trans hNmax
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨Ω₁, hΩ₁_m, hΩ₁_prob, hΩ₁_good⟩ := hstrong N hN1 E
  obtain ⟨Ω₂, hΩ₂_m, hΩ₂_prob, hΩ₂_good⟩ := hge4 N hN2 E
  refine ⟨Ω₁ ∩ Ω₂, hΩ₁_m.inter hΩ₂_m, ?_, fun g ⟨hg₁, hg₂⟩ i ↦ ?_⟩
  · rw [Set.compl_inter]
    refine (measureReal_union_le _ _).trans ?_
    have h2 : 2 * (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) := by
      calc 2 * (N : ℝ) ^ (-(D + 1)) = (2 * (N : ℝ) ^ (-1 : ℝ)) * (N : ℝ) ^ (-D) := by
            rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ 1 * (N : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right (by
            rw [Real.rpow_neg_one, mul_inv_le_iff₀ hNpos]
            have : (4 : ℝ) ≤ N := by exact_mod_cast hN4
            linarith) (by positivity)
        _ = (N : ℝ) ^ (-D) := one_mul _
    linarith only [hΩ₁_prob, hΩ₂_prob, h2]
  · have hlt4 : (E.isHermitian_mat g).eigenvalues i < 4 := hΩ₂_good g hg₂ i
    have hpow_mono : (N : ℝ) ^ (-(2 : ℝ) / 3 + γ') ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    refine le_trans ?_ (add_le_add le_rfl hpow_mono)
    by_contra hgt; push Not at hgt
    set lam := (E.isHermitian_mat g).eigenvalues i
    set η₁ : ℝ := (N : ℝ) ^ (-1 + γ_s)
    have hη₁_eq : η₁ = (N : ℝ) ^ (-(2 : ℝ) / 3 - γ' / 4) := by
      dsimp only [η₁, γ_s]; congr 1; ring
    have hη₁_pos : 0 < η₁ := by dsimp only [η₁]; positivity
    have hη₁_hi : η₁ ≤ 2 :=
      (Real.rpow_le_one_of_one_le_of_nonpos hN1r
        (by dsimp only [γ_s]; linarith)).trans (by norm_num)
    have hNη₁ : 1 / ((N : ℝ) * η₁) = (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 4) := by
      rw [hη₁_eq, one_div,
        show (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - γ' / 4) =
          (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - γ' / 4) by rw [Real.rpow_one],
        ← Real.rpow_add hNpos, ← Real.rpow_neg hNpos.le]
      congr 1; ring
    set z : ℂ := ⟨lam, η₁⟩
    have hlam2_ge : (N : ℝ) ^ (-(2 : ℝ) / 3 + γ') ≤ lam - 2 := by linarith
    have hlam2_pos : 0 < lam - 2 := lt_of_lt_of_le (by positivity) hlam2_ge
    have hη₁_sq : η₁ ^ 2 ≤ lam - 2 := by
      calc η₁ ^ 2 = (N : ℝ) ^ (-(4 : ℝ) / 3 - γ' / 2) := by
            rw [hη₁_eq, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
            congr 1; push_cast; ring
        _ ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ') := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
        _ ≤ lam - 2 := hlam2_ge
    have him_m : (resolventTransform (semicircleReal 0 1) z).im ≤
        2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - 3 * γ' / 4) := by
      have h1 := im_resolventTransform_le_outside_edge (z := z) (by linarith) hη₁_pos hη₁_sq
      have hrt : (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 2) ≤ Real.sqrt (3 * (lam - 2)) := by
        refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt (by linarith), ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
        have heq : (-(1 : ℝ) / 3 + γ' / 2) * (2 : ℕ) = -(2 : ℝ) / 3 + γ' := by push_cast; ring
        rw [heq]; linarith
      calc (resolventTransform (semicircleReal 0 1) z).im
          ≤ lam * η₁ / (2 * Real.sqrt (3 * (lam - 2))) := h1
        _ ≤ 4 * η₁ / (2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 2)) :=
            div_le_div₀ (by positivity) (by nlinarith [hlt4, hη₁_pos]) (by positivity)
              (mul_le_mul_of_nonneg_left hrt (by norm_num))
        _ = 2 * (η₁ / (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 2)) := by ring
        _ = 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - 3 * γ' / 4) := by
            rw [hη₁_eq, ← Real.rpow_sub hNpos]; congr 2; ring
    have hΨ_le : edgeControl N ε z ≤ 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 4) := by
      rw [edgeControl_def, edgePsi_def]
      have ht1 : Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * η₁)) ≤
          2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 4) := by
        have h1 : (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * η₁) ≤
            (2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 4)) ^ 2 := by
          calc (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * η₁)
              = (resolventTransform (semicircleReal 0 1) z).im * (1 / ((N : ℝ) * η₁)) := by ring
            _ ≤ (2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - 3 * γ' / 4)) *
                  (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 4) := by
                rw [hNη₁]; exact mul_le_mul_of_nonneg_right him_m (by positivity)
            _ = 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - γ' / 2) := by
                rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
            _ ≤ 4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ' / 2) := mul_le_mul (by norm_num)
                (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)) (by positivity) (by norm_num)
            _ = (2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 4)) ^ 2 := by
                rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
                norm_num; congr 2; ring
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
      have ht3 : (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 4) := by
        have : 0 < stage2Delta ε := by
          rw [stage2Delta_def]; have := lt_min hε zero_lt_one; positivity
        exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
      change Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * η₁)) +
        1 / ((N : ℝ) * η₁) + (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ _
      rw [hNη₁]; linarith only [ht1, ht3]
    have htr_bd := (hΩ₁_good g hg₁ z (by linarith) hlt4.le le_rfl hη₁_hi).2.2
    have hdiff_le : ‖(N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z‖ ≤
        16 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 16) := by
      have hrt : (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 2) ≤ Real.sqrt (|lam - 2| + η₁) := by
        refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((N : ℝ) ^ _),
          ← Real.rpow_mul hNpos.le, abs_of_pos hlam2_pos]
        have heq : (-(1 : ℝ) / 3 + γ' / 2) * (2 : ℕ) = -(2 : ℝ) / 3 + γ' := by push_cast; ring
        rw [heq]; linarith
      have hΨ2 : (edgeControl N ε z) ^ 2 ≤ 16 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ' / 2) := by
        have h1 := pow_le_pow_left₀ (edgeControl_pos E.hN ε hη₁_pos).le hΨ_le 2
        rwa [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le,
          show (-(1 : ℝ) / 3 + γ' / 4) * (2 : ℕ) = -(2 : ℝ) / 3 + γ' / 2 by push_cast; ring,
          show (4 : ℝ) ^ 2 = 16 by norm_num] at h1
      calc _ ≤ (N : ℝ) ^ (γ' / 16) * ((edgeControl N ε z) ^ 2 / Real.sqrt (|lam - 2| + η₁)) :=
            htr_bd.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
        _ ≤ (N : ℝ) ^ (γ' / 16) * (16 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ' / 2) /
              (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hΨ2 (by positivity) hrt)
              (by positivity)
        _ = 16 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 16) := by
            rw [mul_div_assoc, ← Real.rpow_sub hNpos, mul_left_comm, ← Real.rpow_add hNpos]
            congr 2; ring
    have him_m2 : (resolventTransform (semicircleReal 0 1) z).im ≤
        2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 16) :=
      him_m.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)) (by norm_num))
    have him_sN : ((N : ℂ)⁻¹ * (E.res g z).trace).im ≤ 18 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 16) := by
      have hsub : ((N : ℂ)⁻¹ * (E.res g z).trace).im -
          (resolventTransform (semicircleReal 0 1) z).im ≤
          ‖(N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z‖ := by
        have := (le_abs_self _).trans (Complex.abs_im_le_norm
          ((N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z))
        simpa [Complex.sub_im] using this
      linarith only [hsub, hdiff_le, him_m2]
    have hlow := im_avg_trace_ge_of_eigenvalue E.hN (E.isHermitian_mat g) i hη₁_pos
    rw [← E.res_def] at hlow
    have hlt : 18 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 16) < (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 4) := by
      calc 18 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 16)
          = (18 * (N : ℝ) ^ (-(3 : ℝ) * γ' / 16)) * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 4) := by
            rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
        _ < 1 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 4) :=
            mul_lt_mul_of_pos_right h18 (by positivity)
        _ = (N : ℝ) ^ (-(1 : ℝ) / 3 + γ' / 4) := one_mul _
    linarith only [hlow, him_sN, hNη₁, hlt]

end

end ProbabilityTheory
