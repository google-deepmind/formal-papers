module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeStrongIter

/-!
# Auxiliary Pointwise & Fluctuation-Averaging Estimates for Large Real Part (`Re z ≥ 4`)

This file provides the single-point deterministic and probabilistic ingredients used by
`EdgeLargeRe` to rule out eigenvalues `λ ≥ 4`:
- `im_avg_trace_ge_of_eigenvalue`: for any Hermitian matrix `H` and eigenvalue `λ_i`,
  `1 / (N η) ≤ Im (N⁻¹ tr (H - (λ_i + i η) I)⁻¹)`.
- `largeRe_eta2_ident`: elementary `η₂ = N ^ (-3 / 4)` scale identities.
- `largeRe_ldi_four_terms`: bounds the 4 `StrongPointLdi` moment ratios at `η₂ = N ^ (-3 / 4)`.
- `largeRe_schur_at_pt`: derives the `strong_schur_bounds` outputs at `z = ⟨E_re, N^(-3/4)⟩`.
- `largeRe_fluctAvg_pt_prob`: applies `prob_fluctuation_averaging_gt_le` on `[4, 5 N^(1/200)]`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-- Lower bound on the imaginary part of the averaged resolvent trace at an eigenvalue:
if `H` is an `N × N` Hermitian matrix (`N > 0`), `i : Fin N`, and `η > 0`, then
`1 / (N * η) ≤ Im ((N : ℂ)⁻¹ * ((H - ⟨λ_i, η⟩ • 1)⁻¹).trace)`. -/
theorem im_avg_trace_ge_of_eigenvalue {N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (i : Fin N)
    {η : ℝ} (hη : 0 < η) :
    1 / ((N : ℝ) * η) ≤
      ((N : ℂ)⁻¹ *
        (H - (⟨hH.eigenvalues i, η⟩ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im := by
  set z : ℂ := ⟨hH.eigenvalues i, η⟩
  have hz_im : z.im ≠ 0 := hη.ne'
  have hz_not : z ∉ spectrum ℂ H := hH.notMem_spectrum_of_im_ne_zero hz_im
  have htr : (H - z • 1)⁻¹.trace = ∑ k : Fin N, ((hH.eigenvalues k : ℂ) - z)⁻¹ :=
    hH.trace_inv_sub_smul_one hz_not
  have hterm (k : Fin N) : (((hH.eigenvalues k : ℂ) - z)⁻¹).im =
      η / ((hH.eigenvalues k - hH.eigenvalues i) ^ 2 + η ^ 2) := by
    rw [Complex.inv_im, Complex.normSq_apply]
    simp only [z, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      zero_sub, neg_neg]
    ring
  have him_sum : ((H - z • 1)⁻¹.trace).im =
      ∑ k : Fin N, η / ((hH.eigenvalues k - hH.eigenvalues i) ^ 2 + η ^ 2) := by
    rw [htr, Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  have hsingle : η / ((hH.eigenvalues i - hH.eigenvalues i) ^ 2 + η ^ 2) ≤
      ∑ k : Fin N, η / ((hH.eigenvalues k - hH.eigenvalues i) ^ 2 + η ^ 2) :=
    Finset.single_le_sum (f := fun k ↦ η / ((hH.eigenvalues k - hH.eigenvalues i) ^ 2 + η ^ 2))
      (fun k _ ↦ by positivity) (Finset.mem_univ i)
  have hge_inv : 1 / η ≤ ((H - z • 1)⁻¹.trace).im := by
    rw [him_sum]
    refine le_trans ?_ hsingle
    rw [sub_self, zero_pow two_ne_zero, zero_add, sq, div_mul_eq_div_div, div_self hη.ne']
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [show ((N : ℂ)⁻¹ * (H - z • 1)⁻¹.trace).im = (N : ℝ)⁻¹ * ((H - z • 1)⁻¹.trace).im by
    rw [show (N : ℂ)⁻¹ = ((N : ℝ)⁻¹ : ℂ) by push_cast; rfl, Complex.mul_im]; simp]
  calc 1 / ((N : ℝ) * η) = (N : ℝ)⁻¹ * (1 / η) := by field_simp [hNpos.ne', hη.ne']
    _ ≤ (N : ℝ)⁻¹ * ((H - z • 1)⁻¹.trace).im := mul_le_mul_of_nonneg_left hge_inv (by positivity)

/-- Elementary `η₂ = N^(-3 / 4)` arithmetic identities shared by Region-2 helpers. -/
theorem largeRe_eta2_ident {N : ℕ} (hN1000 : 1000 ≤ N) :
    let η₂ : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 4)
    let IG₂ : ℝ := 5 * (N : ℝ) ^ (-(3 : ℝ) / 50)
    (N : ℝ) * η₂ = (N : ℝ) ^ ((1 : ℝ) / 4) ∧
    IG₂ / ((N : ℝ) * η₂) = 5 * (N : ℝ) ^ (-(31 : ℝ) / 100) ∧
    Real.sqrt (IG₂ / ((N : ℝ) * η₂)) ≤ 3 * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
  intro η₂ IG₂
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNη₂ : (N : ℝ) * η₂ = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp only [η₂]
    rw [show (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 4) =
      (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 4) by rw [Real.rpow_one],
      ← Real.rpow_add hNpos]
    congr 1; norm_num
  have hIG_div : IG₂ / ((N : ℝ) * η₂) = 5 * (N : ℝ) ^ (-(31 : ℝ) / 100) := by
    rw [hNη₂]; dsimp only [IG₂]; rw [mul_div_assoc, ← Real.rpow_sub hNpos]; congr 2; norm_num
  have hrt_IG : Real.sqrt (IG₂ / ((N : ℝ) * η₂)) ≤ 3 * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
    rw [hIG_div, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ (-(31 : ℝ) / 100)),
      ← Real.rpow_mul hNpos.le]
    have h5 : Real.sqrt 5 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have heq : (-(31 : ℝ) / 100) * (1 / 2) = -(31 : ℝ) / 200 := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right h5 (by positivity)
  exact ⟨hNη₂, hIG_div, hrt_IG⟩

/-- Helper bounding the 4 LDI powers at `η₂ = N^(-3/4)`, `IG₂ = 5 N^(-3/50)`,
`Moff₂ = 7 N^(-3/50)`, `τ₂ = N^(-3/20)` by `N ^ (-D_L)`. -/
theorem largeRe_ldi_four_terms {N m r : ℕ} {ε C_M C_v C_4 D_L : ℝ}
    (hN1000 : 1000 ≤ N) (hε : 0 < ε) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hC_4 : 0 < C_4)
    (hr1 : 1 ≤ r) (hm_exp : D_L ≤ (m : ℝ) / 200) (hr_exp : D_L ≤ (2 : ℝ) ^ (r - 1) / 200)
    (hL_c : 8 * (m : ℝ) * (3 * Real.sqrt (2 * C_v) + 21) ≤ (N : ℝ) ^ ((1 : ℝ) / 400))
    (hM_c : 8 * (m : ℝ) * (3 * Real.sqrt (2 * C_v * C_M) + 9 * Real.sqrt C_M) ≤
      (N : ℝ) ^ ((1 : ℝ) / 400))
    (hQ_c : quadLdiConst r * (6 * C_v + 36 * Real.sqrt (2 * C_v) + 9) ≤ (N : ℝ) ^ ((1 : ℝ) / 400))
    (hD_c : 8 * (m : ℝ) * (2 * Real.sqrt C_4 + 18) ≤ (N : ℝ) ^ ((1 : ℝ) / 400))
    {E_re : ℝ} (hre4 : 4 ≤ E_re) :
    let η₂ : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 4)
    let IG₂ : ℝ := 5 * (N : ℝ) ^ (-(3 : ℝ) / 50)
    let Moff₂ : ℝ := 7 * (N : ℝ) ^ (-(3 : ℝ) / 50)
    let τ₂ : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 20)
    (8 * (m : ℝ) * (Real.sqrt (2 * C_v * IG₂ / ((N : ℝ) * η₂)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * Moff₂) / τ₂) ^ (2 * m) ≤ (N : ℝ) ^ (-D_L) ∧
    (8 * (m : ℝ) * (Real.sqrt (2 * C_v * C_M * IG₂ / ((N : ℝ) ^ 2 * η₂)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * Real.sqrt (C_M * IG₂ / ((N : ℝ) ^ 2 * η₂))) / τ₂) ^
        (2 * m) ≤ (N : ℝ) ^ (-D_L) ∧
    (quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N))
        (3 * (N : ℝ) ^ (-stage2OffExp ε)) (Real.sqrt ((N : ℝ) * IG₂ / η₂))
        (Real.sqrt (IG₂ / η₂)) (Real.sqrt (IG₂ / η₂)) (4 / E_re) / τ₂) ^ (2 ^ r) ≤
        (N : ℝ) ^ (-D_L) ∧
    (8 * (m : ℝ) * (2 * Real.sqrt C_4 * (4 / E_re) / Real.sqrt N +
        18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / E_re)) / τ₂) ^ (2 * m) ≤
        (N : ℝ) ^ (-D_L) := by
  intro η₂ IG₂ Moff₂ τ₂
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδ₂_pos : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min hε zero_lt_one; positivity
  have hrt_IG : Real.sqrt (IG₂ / ((N : ℝ) * η₂)) ≤ 3 * (N : ℝ) ^ (-(31 : ℝ) / 200) :=
    (largeRe_eta2_ident hN1000).2.2
  have hτ₂_pos : 0 < τ₂ := by dsimp only [τ₂]; positivity
  have hratio : (N : ℝ) ^ (-(31 : ℝ) / 200) / τ₂ = (N : ℝ) ^ (-(1 : ℝ) / 200) := by
    dsimp only [τ₂]; rw [← Real.rpow_sub hNpos]; congr 1; norm_num
  have hsub400 : (N : ℝ) ^ ((1 : ℝ) / 400) * (N : ℝ) ^ (-(1 : ℝ) / 200) =
      (N : ℝ) ^ (-(1 : ℝ) / 400) := by rw [← Real.rpow_add hNpos]; congr 1; norm_num
  have hpow_m : ((N : ℝ) ^ (-(1 : ℝ) / 400)) ^ (2 * m) ≤ (N : ℝ) ^ (-D_L) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
  have hpow_r : ((N : ℝ) ^ (-(1 : ℝ) / 400)) ^ (2 ^ r) ≤ (N : ℝ) ^ (-D_L) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have h2r : ((2 ^ r : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (r - 1) := by
      have : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
      exact_mod_cast this
    rw [h2r]; linarith
  have h4re1 : 4 / E_re ≤ 1 := by rw [div_le_one (by linarith)]; exact hre4
  have hoff1 : (N : ℝ) ^ (-stage2OffExp ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by rw [stage2OffExp_def]; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hMoff_bd : 3 * (N : ℝ) ^ (-stage2OffExp ε) * Moff₂ ≤
        21 * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
      dsimp only [Moff₂]
      calc 3 * (N : ℝ) ^ (-stage2OffExp ε) * (7 * (N : ℝ) ^ (-(3 : ℝ) / 50))
          = 21 * ((N : ℝ) ^ (-stage2OffExp ε) * (N : ℝ) ^ (-(3 : ℝ) / 50)) := by ring
        _ = 21 * (N : ℝ) ^ (-stage2OffExp ε + (-(3 : ℝ) / 50)) := by rw [← Real.rpow_add hNpos]
        _ ≤ 21 * (N : ℝ) ^ (-(31 : ℝ) / 200) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (by rw [stage2OffExp_def]; linarith))
            (by norm_num)
    have h1 : Real.sqrt (2 * C_v * IG₂ / ((N : ℝ) * η₂)) ≤
        3 * Real.sqrt (2 * C_v) * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
      rw [mul_div_assoc, Real.sqrt_mul (by positivity)]
      exact (mul_le_mul_of_nonneg_left hrt_IG (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hdiv : 8 * (m : ℝ) * (Real.sqrt (2 * C_v * IG₂ / ((N : ℝ) * η₂)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * Moff₂) / τ₂ ≤ (N : ℝ) ^ (-(1 : ℝ) / 400) := by
      calc _ ≤ (8 * (m : ℝ) * (3 * Real.sqrt (2 * C_v) + 21)) *
              ((N : ℝ) ^ (-(31 : ℝ) / 200) / τ₂) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right (by nlinarith only [h1, hMoff_bd, hm_nn]) hτ₂_pos.le
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 400) * (N : ℝ) ^ (-(1 : ℝ) / 200) := by
            rw [hratio]; exact mul_le_mul_of_nonneg_right hL_c (by positivity)
        _ = (N : ℝ) ^ (-(1 : ℝ) / 400) := hsub400
    exact (pow_le_pow_left₀ (by positivity) hdiv _).trans hpow_m
  · have h1 : Real.sqrt (2 * C_v * C_M * IG₂ / ((N : ℝ) ^ 2 * η₂)) ≤
        3 * Real.sqrt (2 * C_v * C_M) * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
      rw [show 2 * C_v * C_M * IG₂ / ((N : ℝ) ^ 2 * η₂) =
        (2 * C_v * C_M / N) * (IG₂ / (N * η₂)) by ring, Real.sqrt_mul (by positivity)]
      exact (mul_le_mul (Real.sqrt_le_sqrt (div_le_self (by positivity) hN1)) hrt_IG
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
    have h2 : 3 * (N : ℝ) ^ (-stage2OffExp ε) * Real.sqrt (C_M * IG₂ / ((N : ℝ) ^ 2 * η₂)) ≤
        9 * Real.sqrt C_M * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
      rw [show C_M * IG₂ / ((N : ℝ) ^ 2 * η₂) = (C_M / N) * (IG₂ / (N * η₂)) by ring,
        Real.sqrt_mul (by positivity)]
      have hrt2 : Real.sqrt (C_M / N) * Real.sqrt (IG₂ / (N * η₂)) ≤
          3 * Real.sqrt C_M * (N : ℝ) ^ (-(31 : ℝ) / 200) :=
        (mul_le_mul (Real.sqrt_le_sqrt (div_le_self hC_M.le hN1)) hrt_IG
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
      calc _ ≤ 3 * 1 * (3 * Real.sqrt C_M * (N : ℝ) ^ (-(31 : ℝ) / 200)) :=
            mul_le_mul (by linarith) hrt2 (by positivity) (by norm_num)
        _ = 9 * Real.sqrt C_M * (N : ℝ) ^ (-(31 : ℝ) / 200) := by ring
    have hdiv : 8 * (m : ℝ) * (Real.sqrt (2 * C_v * C_M * IG₂ / ((N : ℝ) ^ 2 * η₂)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * Real.sqrt (C_M * IG₂ / ((N : ℝ) ^ 2 * η₂))) / τ₂ ≤
        (N : ℝ) ^ (-(1 : ℝ) / 400) := by
      calc _ ≤ (8 * (m : ℝ) * (3 * Real.sqrt (2 * C_v * C_M) + 9 * Real.sqrt C_M)) *
              ((N : ℝ) ^ (-(31 : ℝ) / 200) / τ₂) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right (by nlinarith only [h1, h2, hm_nn]) hτ₂_pos.le
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 400) * (N : ℝ) ^ (-(1 : ℝ) / 200) := by
            rw [hratio]; exact mul_le_mul_of_nonneg_right hM_c (by positivity)
        _ = (N : ℝ) ^ (-(1 : ℝ) / 400) := hsub400
    exact (pow_le_pow_left₀ (by positivity) hdiv _).trans hpow_m
  · have hqs : quadLdiScale (Real.sqrt (2 * C_v / N)) (3 * (N : ℝ) ^ (-stage2OffExp ε))
        (Real.sqrt ((N : ℝ) * IG₂ / η₂)) (Real.sqrt (IG₂ / η₂)) (Real.sqrt (IG₂ / η₂)) (4 / E_re) ≤
        (6 * C_v + 36 * Real.sqrt (2 * C_v) + 9) * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
      rw [quadLdiScale_def, Real.sq_sqrt (by positivity)]
      have ht1 : (2 * C_v / N) * Real.sqrt ((N : ℝ) * IG₂ / η₂) ≤
          6 * C_v * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
        have heq : (N : ℝ) * IG₂ / η₂ = (N : ℝ) ^ 2 * (IG₂ / (N * η₂)) := by field_simp [hNpos.ne']
        rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq hNpos.le]
        have : 2 * C_v / (N : ℝ) * ((N : ℝ) * Real.sqrt (IG₂ / (N * η₂))) =
            2 * C_v * Real.sqrt (IG₂ / (N * η₂)) := by field_simp [hNpos.ne']
        rw [this]; nlinarith only [hrt_IG, hC_v]
      have ht2 : Real.sqrt (2 * C_v / N) * (3 * (N : ℝ) ^ (-stage2OffExp ε)) *
          (Real.sqrt (IG₂ / η₂) + Real.sqrt (IG₂ / η₂)) ≤
          36 * Real.sqrt (2 * C_v) * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
        have hrt_prod : Real.sqrt (2 * C_v / N) * Real.sqrt (IG₂ / η₂) =
            Real.sqrt (2 * C_v) * Real.sqrt (IG₂ / (N * η₂)) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
        have h1 : Real.sqrt (2 * C_v / N) * (3 * (N : ℝ) ^ (-stage2OffExp ε)) *
            (Real.sqrt (IG₂ / η₂) + Real.sqrt (IG₂ / η₂)) =
            6 * (N : ℝ) ^ (-stage2OffExp ε) *
              (Real.sqrt (2 * C_v) * Real.sqrt (IG₂ / (N * η₂))) := by
          linear_combination 6 * (N : ℝ) ^ (-stage2OffExp ε) * hrt_prod
        rw [h1]
        calc _ ≤ 6 * (Real.sqrt (2 * C_v) * (3 * (N : ℝ) ^ (-(31 : ℝ) / 200))) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hrt_IG (Real.sqrt_nonneg _))
                (by positivity) (by norm_num)
          _ ≤ 36 * Real.sqrt (2 * C_v) * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
              have hnn := Real.rpow_nonneg hNpos.le (-(31 : ℝ) / 200)
              nlinarith only [Real.sqrt_nonneg (2 * C_v), hnn]
      have ht3 : (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 * (4 / E_re) ≤
          9 * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
        have hsq : ((N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ (N : ℝ) ^ (-(31 : ℝ) / 200) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [stage2OffExp_def]; push_cast; linarith)
        rw [mul_pow]; nlinarith only [h4re1, hsq, sq_nonneg ((N : ℝ) ^ (-stage2OffExp ε))]
      linarith only [ht1, ht2, ht3]
    have hdiv : quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N))
        (3 * (N : ℝ) ^ (-stage2OffExp ε)) (Real.sqrt ((N : ℝ) * IG₂ / η₂))
        (Real.sqrt (IG₂ / η₂)) (Real.sqrt (IG₂ / η₂)) (4 / E_re) / τ₂ ≤
        (N : ℝ) ^ (-(1 : ℝ) / 400) := by
      calc _ ≤ (quadLdiConst r * (6 * C_v + 36 * Real.sqrt (2 * C_v) + 9)) *
              ((N : ℝ) ^ (-(31 : ℝ) / 200) / τ₂) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hqs (quadLdiConst_pos r).le).trans_eq (by ring))
              hτ₂_pos.le
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 400) * (N : ℝ) ^ (-(1 : ℝ) / 200) := by
            rw [hratio]; exact mul_le_mul_of_nonneg_right hQ_c (by positivity)
        _ = (N : ℝ) ^ (-(1 : ℝ) / 400) := hsub400
    have hnn : 0 ≤ quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N))
        (3 * (N : ℝ) ^ (-stage2OffExp ε)) (Real.sqrt ((N : ℝ) * IG₂ / η₂))
        (Real.sqrt (IG₂ / η₂)) (Real.sqrt (IG₂ / η₂)) (4 / E_re) / τ₂ :=
      div_nonneg (mul_nonneg (quadLdiConst_pos r).le (quadLdiScale_nonneg (Real.sqrt_nonneg _)
        (by positivity) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (by positivity))) hτ₂_pos.le
    exact (pow_le_pow_left₀ hnn hdiv _).trans hpow_r
  · have ht1 : 2 * Real.sqrt C_4 * (4 / E_re) / Real.sqrt N ≤
        2 * Real.sqrt C_4 * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
      have h1 : 1 / Real.sqrt N ≤ (N : ℝ) ^ (-(31 : ℝ) / 200) := by
        rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hNpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      calc 2 * Real.sqrt C_4 * (4 / E_re) / Real.sqrt N
          = (2 * Real.sqrt C_4 * (4 / E_re)) * (1 / Real.sqrt N) := by ring
        _ ≤ (2 * Real.sqrt C_4) * (N : ℝ) ^ (-(31 : ℝ) / 200) :=
            mul_le_mul (by nlinarith only [h4re1, Real.sqrt_nonneg C_4]) h1
              (by positivity) (by positivity)
    have ht2 : 18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / E_re) ≤
        18 * (N : ℝ) ^ (-(31 : ℝ) / 200) := by
      have h2 : (N : ℝ) ^ (-2 * stage2OffExp ε) ≤ (N : ℝ) ^ (-(31 : ℝ) / 200) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by rw [stage2OffExp_def]; linarith)
      nlinarith only [h4re1, h2, Real.rpow_nonneg hNpos.le (-2 * stage2OffExp ε)]
    have hsum : 8 * (m : ℝ) * (2 * Real.sqrt C_4 * (4 / E_re) / Real.sqrt N +
        18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / E_re)) ≤
        (8 * (m : ℝ) * (2 * Real.sqrt C_4 + 18)) * (N : ℝ) ^ (-(31 : ℝ) / 200) :=
      (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)).trans_eq (by ring)
    have hdiv : 8 * (m : ℝ) * (2 * Real.sqrt C_4 * (4 / E_re) / Real.sqrt N +
        18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / E_re)) / τ₂ ≤
        (N : ℝ) ^ (-(1 : ℝ) / 400) := by
      calc _ ≤ (8 * (m : ℝ) * (2 * Real.sqrt C_4 + 18)) *
              ((N : ℝ) ^ (-(31 : ℝ) / 200) / τ₂) := by
            rw [← mul_div_assoc (8 * (m : ℝ) * (2 * Real.sqrt C_4 + 18))]
            exact div_le_div_of_nonneg_right hsum hτ₂_pos.le
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 400) * (N : ℝ) ^ (-(1 : ℝ) / 200) := by
            rw [hratio]; exact mul_le_mul_of_nonneg_right hD_c (by positivity)
        _ = (N : ℝ) ^ (-(1 : ℝ) / 400) := hsub400
    exact (pow_le_pow_left₀ (by positivity) hdiv _).trans hpow_m

/-- Single-point Schur + off-block bounds at `z₀ = ⟨E_re, N^(-3 / 4)⟩` from the weak a priori
bound and `StrongPointLdi`. -/
theorem largeRe_schur_at_pt {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hN1000 : 1000 ≤ N) (hg_supp : g ∈ supportEvent E) (hB_le8 : ‖E.B‖ ≤ 1 / 8)
    (h1800 : 1800 * (N : ℝ) ^ (-(11 / 200 : ℝ)) ≤ 1)
    (h576 : 576 * (N : ℝ) ^ (-(1 : ℝ) / 6 + 3 / 50) ≤ 1)
    (h91 : 91 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 50) ≤ 1)
    (hN_sq_b : 180 * 432 ^ 2 * (N : ℝ) ^ (-stage2Delta ε) ≤ 1)
    {E_re : ℝ} (hre4 : 4 ≤ E_re) (hre_hi : E_re ≤ 5 * (N : ℝ) ^ ((1 : ℝ) / 200))
    (hap1 : ∀ a b : Fin N, E_re * ‖E.res g ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ a b -
      blockResolvent E.B ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ a b‖ ≤ 1 / 50)
    (hap2 : ∀ a b : Fin N, ‖E.res g ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ a b -
      blockResolvent E.B ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ a b‖ ≤ 2 * (N : ℝ) ^ (-(3 : ℝ) / 50))
    (hldi : g ∈ StrongPointLdi E ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ (5 * (N : ℝ) ^ (-(3 : ℝ) / 50))
      (4 / E_re) (7 * (N : ℝ) ^ (-(3 : ℝ) / 50))
      ((N : ℝ) ^ (-(3 : ℝ) / 20)) ((N : ℝ) ^ (-(3 : ℝ) / 20))
      ((N : ℝ) ^ (-(3 : ℝ) / 20)) ((N : ℝ) ^ (-(3 : ℝ) / 20))) :
    let z : ℂ := ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩
    let IG₂ : ℝ := 5 * (N : ℝ) ^ (-(3 : ℝ) / 50)
    let τ₂ : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 20)
    let ε_det : ℝ := C_M / N + c₃ / N +
      c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
      12 * c₂ / (N * E_re) + 90 * c₂ * E_re * IG₂ / (N * z.im) +
      8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / E_re +
      (C_M / N) * Real.sqrt (IG₂ / (N * z.im))
    let ε_F : ℝ := 2 * (N : ℝ) ^ (-stage2DiagExp ε) + τ₂ + τ₂ + 2 * τ₂
    let ε_R : ℝ := ε_det + Real.sqrt C_M / N + ε_F
    (∀ i : Fin N,
      let C := comp E.T i
      let GC := (E.res g z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
        (Subtype.val : {a // a ∈ C} → Fin N)
      let MC := (blockResolvent E.B z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
        (Subtype.val : {a // a ∈ C} → Fin N)
      ∀ a b : {a // a ∈ C},
        ‖(GC⁻¹ - MC⁻¹) a b + (if a = b then ∑ k : Fin N, (E.s a.val k : ℂ) *
          (E.res g z k k - blockResolvent E.B z k k) else 0)‖ ≤ ε_R) ∧
    (∀ i : Fin N, i ∉ blockVerts E.T →
      ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_F ∧
      ‖((E.res g z i i)⁻¹ - (blockResolvent E.B z i i)⁻¹) +
        (∑ k : Fin N, (E.s i k : ℂ) * (E.res g z k k - blockResolvent E.B z k k)) -
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_det) ∧
    (∀ a b : Fin N, ¬ twoStepAdj E.T a b →
      ‖E.res g z a b‖ ≤ (12 / E_re) * (τ₂ + Real.sqrt (C_M * IG₂ / ((N : ℝ) ^ 2 * z.im))) +
        (16 / E_re ^ 2) * ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖) := by
  intro z IG₂ τ₂ ε_det ε_F ε_R
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hδ₂_pos : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min E.hε zero_lt_one; positivity
  set η₂ : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 4)
  set Λ₂ : ℝ := 2 * (N : ℝ) ^ (-(3 : ℝ) / 50)
  set Moff₂ : ℝ := 7 * (N : ℝ) ^ (-(3 : ℝ) / 50)
  have hη₂_pos : 0 < η₂ := by dsimp only [η₂]; positivity
  have hη₂_hi : η₂ ≤ 2 :=
    (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)).trans (by norm_num)
  have hIG_ge : 90 * (resolventTransform (semicircleReal 0 1) z).im + 2 * Λ₂ +
      (N : ℝ) ^ (-stage2DiagExp ε) ≤ IG₂ := by
    have him_m : (resolventTransform (semicircleReal 0 1) z).im ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      have h1' := im_resolventTransform_le_div_re_sq (z := z) (by dsimp only [z]; linarith) hη₂_pos
      have h16 : (4 : ℝ) ≤ E_re ^ 2 := by nlinarith only [hre4]
      have h416 : 4 * η₂ / E_re ^ 2 ≤ η₂ := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [h16, hη₂_pos]
      exact (h1'.trans h416).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    have hdiag_le : (N : ℝ) ^ (-stage2DiagExp ε) ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by rw [stage2DiagExp_def]; linarith)
    have h91_le : 91 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ (N : ℝ) ^ (-(3 : ℝ) / 50) := by
      calc 91 * (N : ℝ) ^ (-(1 : ℝ) / 3)
          = (91 * (N : ℝ) ^ (-(1 : ℝ) / 3 + (3 : ℝ) / 50)) * (N : ℝ) ^ (-(3 : ℝ) / 50) := by
            rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ 1 * (N : ℝ) ^ (-(3 : ℝ) / 50) := mul_le_mul_of_nonneg_right h91 (by positivity)
        _ = (N : ℝ) ^ (-(3 : ℝ) / 50) := one_mul _
    dsimp only [IG₂, Λ₂]; linarith
  have hMoff_ge : 3 * (Λ₂ + 192 * (N : ℝ) ^ (-stage2OffExp ε)) ≤ Moff₂ := by
    have h576_le : 576 * (N : ℝ) ^ (-stage2OffExp ε) ≤ (N : ℝ) ^ (-(3 : ℝ) / 50) := by
      have h1' : (N : ℝ) ^ (-stage2OffExp ε) ≤ (N : ℝ) ^ (-(1 : ℝ) / 6) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by rw [stage2OffExp_def]; linarith)
      calc 576 * (N : ℝ) ^ (-stage2OffExp ε) ≤ 576 * (N : ℝ) ^ (-(1 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_left h1' (by norm_num)
        _ = (576 * (N : ℝ) ^ (-(1 : ℝ) / 6 + (3 : ℝ) / 50)) * (N : ℝ) ^ (-(3 : ℝ) / 50) := by
            rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ 1 * (N : ℝ) ^ (-(3 : ℝ) / 50) := mul_le_mul_of_nonneg_right h576 (by positivity)
        _ = (N : ℝ) ^ (-(3 : ℝ) / 50) := one_mul _
    dsimp only [Moff₂, Λ₂]; linarith
  have h180 : 180 * z.re * Λ₂ ≤ 1 := by
    have h1800' : 1800 * (N : ℝ) ^ (-(11 : ℝ) / 200) ≤ 1 := by
      simpa only [show -(11 : ℝ) / 200 = -(11 / 200 : ℝ) by ring] using h1800
    calc 180 * z.re * Λ₂ ≤ 180 * (5 * (N : ℝ) ^ ((1 : ℝ) / 200)) * Λ₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre_hi (by norm_num))
            (by dsimp only [Λ₂]; positivity)
      _ = 1800 * (N : ℝ) ^ (-(11 : ℝ) / 200) := by
          dsimp only [Λ₂]
          rw [show 180 * (5 * (N : ℝ) ^ ((1 : ℝ) / 200)) * (2 * (N : ℝ) ^ (-(3 : ℝ) / 50)) =
            1800 * ((N : ℝ) ^ ((1 : ℝ) / 200) * (N : ℝ) ^ (-(3 : ℝ) / 50)) by ring,
            ← Real.rpow_add hNpos]; congr 2; norm_num
      _ ≤ 1 := h1800'
  have hN_sq : 180 * 432 ^ 2 * (N : ℝ) ^ (-2 * stage2OffExp ε) ≤ (N : ℝ) ^ (-stage2DiagExp ε) := by
    calc 180 * 432 ^ 2 * (N : ℝ) ^ (-2 * stage2OffExp ε)
        = (180 * 432 ^ 2 * (N : ℝ) ^ (-stage2Delta ε)) * (N : ℝ) ^ (-stage2DiagExp ε) := by
          rw [mul_assoc (180 * 432 ^ 2), ← Real.rpow_add hNpos, stage2OffExp_def, stage2DiagExp_def]
          congr 2; ring
      _ ≤ 1 * (N : ℝ) ^ (-stage2DiagExp ε) := mul_le_mul_of_nonneg_right hN_sq_b (by positivity)
      _ = (N : ℝ) ^ (-stage2DiagExp ε) := one_mul _
  have hm0 := minorOffBdd_of_strong_apriori E hg_supp hB_le8 (by dsimp only [z]; linarith)
    hη₂_pos hη₂_hi (by dsimp only [Λ₂]; positivity) h180 hN_sq hap1 (fun a b _ ↦ hap2 a b)
    (fun a b hab ↦ by
      have hM0 : blockResolvent E.B z a b = 0 :=
        blockResolvent_apply_eq_zero_of_not_rel (equivalence_twoStepAdj_of_goodGraph E.hT)
          E.hB_herm (fun _ _ hxy ↦ E.b_eq_zero_of_not_twoStepAdj hxy) hη₂_pos hab
      have h1' := hap2 a b; rw [hM0, sub_zero] at h1'
      exact h1'.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))))
  have hdiag_im (l : Fin N) : (E.res g z l l).im ≤ IG₂ := (hm0.1 l).trans hIG_ge
  have hmin_all (i : Fin N) : g ∈ MinorOffBdd E z (comp E.T i) IG₂ (4 / E_re) Moff₂ := by
    have hmi := hm0.2 i
    rw [mem_minorOffBdd_iff, mem_minorBdd_iff] at hmi ⊢
    exact ⟨⟨fun k ↦ (hmi.1.1 k).trans hIG_ge, hmi.1.2⟩,
      fun a b hab ↦ (hmi.2 a b hab).trans hMoff_ge⟩
  exact strong_schur_bounds E hg_supp hB_le8 (by dsimp only [z]; linarith) hη₂_pos hη₂_hi hap1
    (by dsimp only [IG₂]; positivity) (by dsimp only [τ₂]; positivity) hdiag_im hmin_all hldi

/-- Single-grid-point fluctuation-averaging tail bound on `[4, E_max] × {N ^ (-3 / 4)}`. -/
theorem largeRe_fluctAvg_pt_prob {N p : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 D D_in : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hN1000 : 1000 ≤ N) (hp1 : 1 ≤ p) (hp_exp : D + 20 ≤ 3 * (p : ℝ) / 100)
    (hD_in_eq : D_in = D + 80 * (p : ℝ) ^ 2 + 25 * (p : ℝ) + 20)
    (hB_le8 : ‖E.B‖ ≤ 1 / 8)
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
    (hN_small : ((2 * (p : ℝ)) + 1) ^ 2 * (16384 * (N : ℝ) ^ (-(7 / 50 : ℝ))) ≤ 1 / 300)
    (hN_b2 : 23040 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 7 / 50) ≤ 1)
    (hO_Φ : (1 + 3 * Real.sqrt C_M) * (15 / 2) * (N : ℝ) ^ (-(1 / 200 : ℝ)) ≤ 1)
    (h6_Φ : 6 * (N : ℝ) ^ (-(1 / 100 : ℝ)) ≤ 1)
    {E_re : ℝ} (hre4 : 4 ≤ E_re) (hre_hi : E_re ≤ 5 * (N : ℝ) ^ ((1 : ℝ) / 200))
    {Ω' : Set (Fin N × Fin N → ℝ)} (hΩ'_m : MeasurableSet Ω')
    (hΩ'_prob : (Measure.pi E.ν).real Ω'ᶜ ≤ 2 * (N : ℝ) ^ (-D_in))
    (hΩ'_supp : ∀ g ∈ Ω', g ∈ supportEvent E)
    (hΩ'_close : ∀ g ∈ Ω', ∀ a b : Fin N,
      E_re * ‖E.res g ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ a b -
        blockResolvent E.B ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ a b‖ ≤ 1 / 50)
    (hΩ'_Q0 : ∀ g ∈ Ω', ∀ i : Fin N, i ∉ blockVerts E.T →
      ‖rowFluct E i (fun g' ↦ (E.res g' ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ i i)⁻¹) g‖ ≤
        2 * (N : ℝ) ^ (-stage2DiagExp ε) + (N : ℝ) ^ (-(3 : ℝ) / 20) +
          (N : ℝ) ^ (-(3 : ℝ) / 20) + 2 * (N : ℝ) ^ (-(3 : ℝ) / 20))
    (hΩ'_off : ∀ g ∈ Ω', ∀ a b : Fin N, ¬ twoStepAdj E.T a b →
      ‖E.res g ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ a b‖ ≤
        (12 / E_re) * ((N : ℝ) ^ (-(3 : ℝ) / 20) +
          Real.sqrt (C_M * (5 * (N : ℝ) ^ (-(3 : ℝ) / 50)) /
            ((N : ℝ) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 4)))) +
        (16 / E_re ^ 2) * ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖) :
    (Measure.pi E.ν).real {g | (N : ℝ) ^ (-(13 : ℝ) / 50) <
        ‖((N : ℂ)⁻¹) * ∑ i ∈ (blockVerts E.T)ᶜ,
          rowFluct E i (fun g' ↦ (E.res g' ⟨E_re, (N : ℝ) ^ (-(3 : ℝ) / 4)⟩ i i)⁻¹) g‖} ≤
      (N : ℝ) ^ (-(D + 15)) + 2 * (N : ℝ) ^ (-(D + 20)) := by
  let _ := E.hν_prob
  have hN20 : 20 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hδ₂_pos : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min E.hε zero_lt_one; positivity
  set η₂ : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 4)
  set IG₂ : ℝ := 5 * (N : ℝ) ^ (-(3 : ℝ) / 50)
  set τ₂ : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 20)
  set Φ₂ : ℝ := (N : ℝ) ^ (-(7 : ℝ) / 50)
  set t₂ : ℝ := (N : ℝ) ^ (-(13 : ℝ) / 50)
  set z : ℂ := ⟨E_re, η₂⟩
  have hη₂_pos : 0 < η₂ := by dsimp only [η₂]; positivity
  have hη₂_hi : η₂ ≤ 2 :=
    (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)).trans (by norm_num)
  have hNη₂ : (N : ℝ) * η₂ = (N : ℝ) ^ ((1 : ℝ) / 4) := (largeRe_eta2_ident hN1000).1
  have hrt_IG : Real.sqrt (IG₂ / ((N : ℝ) * η₂)) ≤ 3 * (N : ℝ) ^ (-(31 : ℝ) / 200) :=
    (largeRe_eta2_ident hN1000).2.2
  have hΦ_pos : 0 < Φ₂ := by dsimp only [Φ₂]; positivity
  have hΦ_le1 : Φ₂ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hN_le_Φ : 1 / ((N : ℝ) * η₂) ≤ Φ₂ := by
    rw [hNη₂, one_div, ← Real.rpow_neg hNpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hsmall : ((2 * (p : ℝ)) + 1) ^ 2 *
      (4096 * (Φ₂ + 3 * (N : ℝ) ^ (-stage2OffExp ε))) ≤ 1 / 300 := by
    have hoff : (N : ℝ) ^ (-stage2OffExp ε) ≤ Φ₂ :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by rw [stage2OffExp_def]; linarith)
    calc _ ≤ ((2 * (p : ℝ)) + 1) ^ 2 * (4096 * (4 * Φ₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
            (by positivity)
      _ = ((2 * (p : ℝ)) + 1) ^ 2 * (16384 * (N : ℝ) ^ (-(7 / 50 : ℝ))) := by
          dsimp only [Φ₂]; rw [show -(7 : ℝ) / 50 = -(7 / 50 : ℝ) by ring]; ring
      _ ≤ 1 / 300 := hN_small
  have hb2 : 2560 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Φ₂ := by
    have h1' : ((N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [stage2OffExp_def]; push_cast; linarith)
    calc 2560 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2
        ≤ 23040 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by rw [mul_pow]; linarith
      _ = (23040 * (N : ℝ) ^ (-(1 : ℝ) / 3 + (7 : ℝ) / 50)) * Φ₂ := by
          dsimp only [Φ₂]; rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
      _ ≤ 1 * Φ₂ := mul_le_mul_of_nonneg_right hN_b2 (by positivity)
      _ = Φ₂ := one_mul _
  have hΩ'_B : ∀ g ∈ Ω', ‖E.blockTotal g‖ ≤ 1 / 8 := fun g hg ↦ by
    rw [blockTotal_eq_B_of_mem_support E (hΩ'_supp g hg)]; exact hB_le8
  have hΩ'_cl : ∀ g ∈ Ω', ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50 := fun g hg a b ↦ by
    rw [blockTotal_eq_B_of_mem_support E (hΩ'_supp g hg)]; exact hΩ'_close g hg a b
  have hΩ'_off' : ∀ g ∈ Ω', ∀ a b : Fin N, a ∉ blockVerts E.T → b ∉ blockVerts E.T → a ≠ b →
      ‖E.res g z a b‖ ≤ (16 / z.re ^ 2) * (Φ₂ + ‖hermOfCoord g a b‖) := fun g hg a b ha hb hab ↦ by
    have hCa : comp E.T a = {a} := comp_eq_singleton_of_notMem_blockVerts ha
    have hCb : comp E.T b = {b} := comp_eq_singleton_of_notMem_blockVerts hb
    have hnot : ¬ twoStepAdj E.T a b := fun h ↦ by
      have hmem : b ∈ comp E.T a := by
        rw [comp_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hCa, Finset.mem_singleton] at hmem; exact hab hmem.symm
    have hbd := hΩ'_off g hg a b hnot
    rw [hCa, hCb, Finset.sum_singleton, Finset.sum_singleton] at hbd
    have hrt : Real.sqrt (C_M * IG₂ / ((N : ℝ) ^ 2 * η₂)) ≤ 3 * Real.sqrt C_M * τ₂ := by
      have hCM := E.hC_M
      rw [show C_M * IG₂ / ((N : ℝ) ^ 2 * η₂) = (C_M / N) * (IG₂ / (N * η₂)) by ring,
        Real.sqrt_mul (by positivity)]
      have h1' : Real.sqrt (C_M / N) * Real.sqrt (IG₂ / (N * η₂)) ≤
          3 * Real.sqrt C_M * (N : ℝ) ^ (-(31 : ℝ) / 200) :=
        (mul_le_mul (Real.sqrt_le_sqrt (div_le_self hCM.le hN1)) hrt_IG
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
      have h2' : (N : ℝ) ^ (-(31 : ℝ) / 200) ≤ τ₂ :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      exact h1'.trans (mul_le_mul_of_nonneg_left h2' (by positivity))
    have hO_le : (12 / E_re) * (τ₂ + Real.sqrt (C_M * IG₂ / ((N : ℝ) ^ 2 * η₂))) ≤
        (16 / E_re ^ 2) * Φ₂ := by
      have h1' : (12 / E_re) * ((1 + 3 * Real.sqrt C_M) * τ₂) =
          (16 / E_re ^ 2) * (((3 / 4) * E_re) * (1 + 3 * Real.sqrt C_M) * τ₂) := by
        field_simp [(by linarith : E_re ≠ 0)]; ring
      have h2' : ((3 / 4) * E_re) * (1 + 3 * Real.sqrt C_M) * τ₂ ≤ Φ₂ := by
        have hcoeff : (1 + 3 * Real.sqrt C_M) * (15 / 4) * (N : ℝ) ^ (-(1 / 200 : ℝ)) ≤ 1 := by
          have hnn := Real.rpow_nonneg hNpos.le (-(1 / 200 : ℝ))
          have hcm := Real.sqrt_nonneg C_M
          nlinarith only [hO_Φ, hnn, hcm]
        calc _ ≤ ((3 / 4) * (5 * (N : ℝ) ^ ((1 : ℝ) / 200))) * (1 + 3 * Real.sqrt C_M) * τ₂ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hre_hi (by norm_num)) (by positivity))
                (by dsimp only [τ₂]; positivity)
          _ = ((1 + 3 * Real.sqrt C_M) * (15 / 4) * (N : ℝ) ^ (-(1 / 200 : ℝ))) * Φ₂ := by
              dsimp only [τ₂, Φ₂]
              have heq : (N : ℝ) ^ ((1 : ℝ) / 200) * (N : ℝ) ^ (-(3 : ℝ) / 20) =
                  (N : ℝ) ^ (-(1 / 200 : ℝ)) * (N : ℝ) ^ (-(7 : ℝ) / 50) := by
                rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; norm_num
              linear_combination (1 + 3 * Real.sqrt C_M) * (15 / 4) * heq
          _ ≤ 1 * Φ₂ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = Φ₂ := one_mul _
      calc _ ≤ (12 / E_re) * ((1 + 3 * Real.sqrt C_M) * τ₂) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (16 / E_re ^ 2) * (((3 / 4) * E_re) * (1 + 3 * Real.sqrt C_M) * τ₂) := h1'
        _ ≤ (16 / E_re ^ 2) * Φ₂ := mul_le_mul_of_nonneg_left h2' (by positivity)
    dsimp only [z] at hbd ⊢; linarith only [hbd, hO_le]
  have hΩ'_Q0' : ∀ g ∈ Ω', ∀ i : Fin N, i ∉ blockVerts E.T →
      ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ Φ₂ := fun g hg i hi ↦ by
    have h1' := hΩ'_Q0 g hg i hi
    have hd_le : (N : ℝ) ^ (-stage2DiagExp ε) ≤ τ₂ :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by rw [stage2DiagExp_def]; linarith)
    calc _ ≤ 6 * τ₂ := by linarith only [h1', hd_le]
      _ = (6 * (N : ℝ) ^ (-(1 / 100 : ℝ))) * Φ₂ := by
          dsimp only [τ₂, Φ₂]; rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; norm_num
      _ ≤ 1 * Φ₂ := mul_le_mul_of_nonneg_right h6_Φ (by positivity)
      _ = Φ₂ := one_mul _
  have hfa := prob_fluctuation_averaging_gt_le E (by linarith) hη₂_pos hη₂_hi hp1
    hΦ_pos le_rfl hN_le_Φ hΦ_le1 hsmall hb2 hΩ'_m hΩ'_B hΩ'_cl hΩ'_off' hΩ'_Q0'
    (by dsimp only [t₂]; positivity : 0 < t₂)
  have hΨ_eq : max Φ₂ (1 / Real.sqrt N) = Φ₂ := max_eq_left (by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hNpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  set C_U : ℝ := 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M
  set C_H : ℝ := max 1 (max (2 * C_v) (4 * C_4))
  have hgood_term :
      (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) * ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
        (C_U ^ (2 * p)) * ((60 * z.re) ^ (2 * p)) * (2 ^ (2 * p)) *
        ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1))) *
        (max Φ₂ (1 / Real.sqrt N)) ^ (4 * p) / t₂ ^ (2 * p) ≤
      (N : ℝ) ^ (-(D + 15)) := by
    rw [hΨ_eq]
    have h60 : (60 * z.re) ^ (2 * p) ≤ (300 : ℝ) ^ (2 * p) * (N : ℝ) ^ ((p : ℝ) / 100) := by
      have h1' : 60 * z.re ≤ 300 * (N : ℝ) ^ ((1 : ℝ) / 200) := by dsimp only [z]; linarith
      calc (60 * z.re) ^ (2 * p) ≤ (300 * (N : ℝ) ^ ((1 : ℝ) / 200)) ^ (2 * p) :=
            pow_le_pow_left₀ (by positivity) h1' _
        _ = (300 : ℝ) ^ (2 * p) * (N : ℝ) ^ ((p : ℝ) / 100) := by
            rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
            congr 2; push_cast; ring
    have hrat : Φ₂ ^ (4 * p) / t₂ ^ (2 * p) = (N : ℝ) ^ (-(p : ℝ) / 25) := by
      dsimp only [Φ₂, t₂]
      rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_natCast ((N : ℝ) ^ _),
        ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le, ← Real.rpow_sub hNpos]
      congr 1; push_cast; ring
    rw [mul_div_assoc, hrat]
    have hCU_nn : 0 ≤ C_U := by have := E.hC_v; have := E.hC_M; dsimp only [C_U]; positivity
    have hCH_nn : 0 ≤ C_H := le_trans zero_le_one (le_max_left _ _)
    have hC_le : (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) *
        ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (C_U ^ (2 * p)) * ((60 * z.re) ^ (2 * p)) *
        (2 ^ (2 * p)) * ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1))) ≤
        (N : ℝ) ^ (5 : ℝ) * (N : ℝ) ^ ((p : ℝ) / 100) := by
      calc _ ≤ (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) *
            ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (C_U ^ (2 * p)) *
            ((300 : ℝ) ^ (2 * p) * (N : ℝ) ^ ((p : ℝ) / 100)) * (2 ^ (2 * p)) *
            ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h60 (by positivity)) (by positivity)) (by positivity)
        _ = (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) *
            ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (C_U ^ (2 * p)) * ((300 : ℝ) ^ (2 * p)) *
            (2 ^ (2 * p)) * ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1))) *
            (N : ℝ) ^ ((p : ℝ) / 100) := by ring
        _ ≤ (N : ℝ) ^ (5 : ℝ) * (N : ℝ) ^ ((p : ℝ) / 100) :=
          mul_le_mul_of_nonneg_right hCgood_le (by positivity)
    calc _ ≤ ((N : ℝ) ^ (5 : ℝ) * (N : ℝ) ^ ((p : ℝ) / 100)) * (N : ℝ) ^ (-(p : ℝ) / 25) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = (N : ℝ) ^ (5 - 3 * (p : ℝ) / 100) := by
          rw [mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
      _ ≤ (N : ℝ) ^ (-(D + 15)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hbad_term :
      (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ) *
        ((max 1 η₂⁻¹) ^ (8 * p + 1) *
          (max 1 ((3 * (N : ℝ) + C_B + C_M) + ‖z‖ + (3 * (N : ℝ) + C_B + C_M) ^ 2 / η₂)) ^
            (8 * p + 2)) *
        (max (2 * ((max 1 η₂⁻¹) ^ (8 * p + 1) *
            (max 1 ((3 * (N : ℝ) + C_B + C_M) + ‖z‖ + (3 * (N : ℝ) + C_B + C_M) ^ 2 / η₂)) ^
              (8 * p + 2)))
          (max (C_U * Φ₂) (2 * (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1)))) ^
          (2 * p - 1))) * (Measure.pi E.ν).real Ω'ᶜ / t₂ ^ (2 * p) ≤
      2 * (N : ℝ) ^ (-(D + 20)) := by
    have hη₂_ge1N : 1 / (N : ℝ) ≤ η₂ := by
      rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have ht₂_ge : (1 / (2 * (N : ℝ))) ^ 2 ≤ t₂ := by
      have h1' : (1 / (2 * (N : ℝ))) ^ 2 ≤ (N : ℝ) ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hNpos.le, one_div, inv_pow]
        have hN2 : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ 2 := by norm_cast
        rw [hN2, mul_pow]; exact inv_anti₀ (by positivity) (by nlinarith only [hN1])
      exact h1'.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    have hEmax_le5N : 5 * (N : ℝ) ^ ((1 : ℝ) / 200) ≤ 5 * (N : ℝ) := by
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 200) ≤ (N : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (N : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      linarith
    have hbf := fluctAvg_bad_factor_le E.hC_B E.hC_M E.hC_v E.hC_4 hp1 (z := z)
      (by dsimp only [z]; linarith) (hre_hi.trans hEmax_le5N) hη₂_ge1N hη₂_hi hΦ_le1 ht₂_ge
      hN20 hN_CB hN_CU hN_p1 hN_p2
    rw [mul_div_right_comm]
    calc _ ≤ (N : ℝ) ^ (80 * p ^ 2 + 25 * p) * (2 * (N : ℝ) ^ (-D_in)) :=
          mul_le_mul hbf hΩ'_prob measureReal_nonneg (by positivity)
      _ = 2 * (N : ℝ) ^ (-(D + 20)) := by
          have hpow_eq : ((N : ℝ) ^ (80 * p ^ 2 + 25 * p)) =
              (N : ℝ) ^ ((80 * (p : ℝ) ^ 2 + 25 * (p : ℝ))) := by
            rw [← Real.rpow_natCast]; congr 1; push_cast; ring
          rw [mul_left_comm, hpow_eq, ← Real.rpow_add hNpos, hD_in_eq]; congr 2; ring
  exact hfa.trans (by rw [add_div]; exact add_le_add hgood_term hbad_term)

end

end ProbabilityTheory
