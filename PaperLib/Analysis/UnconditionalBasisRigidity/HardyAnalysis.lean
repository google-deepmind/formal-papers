/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.UnconditionalBasisRigidity.HardySynthesis
public import PaperLib.Analysis.UnconditionalBasisRigidity.LittlewoodPaley

/-!
# 1D Hilbert-Valued Analytic Wavelet Analysis Inequality

This module proves the 1D Hilbert-valued wavelet analysis inequality (`exists_wavelet_analysis_1D`):
for `0 < p < 1` and `N = waveletOrder p`, there exists `C > 0` independent of `M` and `L` such that
`((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicSq1D F c x) ^ (p / 2) ≤
  C * ∫ θ in 0..1, vecNorm (∑ I ∈ F, waveletPoly N I (unitCircle θ) • c I) ^ p`.

The proof splits `F` into low levels `I.level < 2` (bounded via Cauchy's formula on `|z| = 1/2` and
`HardyMaximal.vecNorm_rpow_le_three_mul_integral`) and high levels `2 ≤ I.level ≤ L` (bounded via
the derivative-weighted dual kernels `waveletDualNeg`/`waveletDualPos`,
`WaveletDecay.integral_poly_mul_star_packet_eq_deriv`, `WaveletDecay.exists_waveletDual_decay`, and
`LittlewoodPaley.integral_gLambdaSq_rpow_le`).
-/

@[expose] public section

open scoped BigOperators Real
open Complex Finset Real MeasureTheory SmoothRamp PolydiscWavelet WaveletDecay
  HardyMaximal PolydiscHardy HardyLittlewood LittlewoodPaley HardySynthesis

namespace HardyAnalysis

private lemma vecNorm_smul_eq {M : ℕ} (a : ℂ) (v : Fin M → ℂ) :
    vecNorm (a • v) = ‖a‖ * vecNorm v :=
  HardyMaximal.vecNorm_smul a v

private lemma vecNorm_add_sq_le {M : ℕ} (u v : Fin M → ℂ) :
    vecNorm (u + v) ^ 2 ≤ 2 * vecNorm u ^ 2 + 2 * vecNorm v ^ 2 := by
  have h1 := vecNorm_add_le u v
  have h2 : vecNorm (u + v) ^ 2 ≤ (vecNorm u + vecNorm v) ^ 2 :=
    pow_le_pow_left₀ (vecNorm_nonneg _) h1 2
  nlinarith [sq_nonneg (vecNorm u - vecNorm v)]

private lemma wavelet_poly_expand {M : ℕ} (N : ℕ) (F : Finset DyadicInterval)
    (c : DyadicInterval → Fin M → ℂ) {K : ℕ} (hK : ∀ I ∈ F, waveletSupportEnd I.level ≤ K) :
    let a : ℕ → Fin M → ℂ := fun k m ↦ ∑ I ∈ F, (waveletCoeff N I k : ℂ) * c I m
    ∀ (z : ℂ) (m : Fin M),
      (∑ I ∈ F, waveletPoly N I z • c I) m = ∑ k ∈ range K, a k m * z ^ k := by
  intro a z m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hrew : ∀ I ∈ F, waveletPoly N I z * c I m =
      ∑ k ∈ range K, ((waveletCoeff N I k : ℂ) * c I m) * z ^ k := fun I hI ↦ by
    rw [waveletPoly_eq_sum_of_le N I (hK I hI), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [a]; rw [Finset.sum_mul]

private lemma deriv_poly_mul_eq (K : ℕ) (a : ℕ → ℂ) (z : ℂ) :
    ∑ k ∈ range K, a k * (k : ℂ) * z ^ k =
      z * deriv (fun w : ℂ ↦ ∑ k ∈ range K, a k * w ^ k) z := by
  have hderiv : HasDerivAt (fun w : ℂ ↦ ∑ k ∈ range K, a k * w ^ k)
      (∑ k ∈ range K, a k * ((k : ℂ) * z ^ (k - 1))) z := by
    have hfun : (fun w : ℂ ↦ ∑ k ∈ range K, a k * w ^ k) =
        ∑ k ∈ range K, fun w : ℂ ↦ a k * w ^ k := by ext w; simp
    rw [hfun]
    refine HasDerivAt.sum fun k _ ↦ ?_
    exact (hasDerivAt_pow k z).const_mul (a k)
  rw [hderiv.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring

private lemma coeff_eq_integral_waveletPoly {M : ℕ} (N : ℕ) (F : Finset DyadicInterval)
    (c : DyadicInterval → Fin M → ℂ) {I : DyadicInterval} (hI : I ∈ F) (m : Fin M) :
    c I m = ∫ φ in (0 : ℝ)..1,
      (∑ J ∈ F, waveletPoly N J (unitCircle φ) • c J) m *
        star (waveletPoly N I (unitCircle φ)) := by
  have hrew : ∀ φ : ℝ,
      (∑ J ∈ F, waveletPoly N J (unitCircle φ) • c J) m *
        star (waveletPoly N I (unitCircle φ)) =
      ∑ J ∈ F, c J m *
        (waveletPoly N J (unitCircle φ) * star (waveletPoly N I (unitCircle φ))) := fun φ ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ ↦ by ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_finsetSum fun J _ ↦ by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.mul
      (((continuous_waveletPoly N J).comp continuous_unitCircle).mul
        (((continuous_waveletPoly N I).comp continuous_unitCircle).star))]
  have hterm : ∀ J ∈ F,
      ∫ φ in (0 : ℝ)..1,
        c J m * (waveletPoly N J (unitCircle φ) * star (waveletPoly N I (unitCircle φ))) =
      if J = I then c J m else 0 := fun J _ ↦ by
    rw [intervalIntegral.integral_const_mul]
    have horth := integral_waveletPoly_mul_star N J I
    change c J m * ∫ φ in (0 : ℝ)..1,
        waveletPoly N J (Complex.exp (2 * π * Complex.I * (φ : ℂ))) *
          star (waveletPoly N I (Complex.exp (2 * π * Complex.I * (φ : ℂ)))) = _
    rw [horth]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' F I, ite_eq_left hI]

private lemma taylor_coeff_eq_half_integral {K : ℕ} (a : ℕ → ℂ) {k : ℕ} (hk : k < K) :
    a k = (2 : ℂ) ^ k * ∫ φ in (0 : ℝ)..1,
      (∑ n ∈ range K, a n * ((1 / 2 : ℂ) * unitCircle φ) ^ n) *
        star (unitCircle φ ^ k) := by
  have hrew : ∀ φ : ℝ,
      (∑ n ∈ range K, a n * ((1 / 2 : ℂ) * unitCircle φ) ^ n) * star (unitCircle φ ^ k) =
      ∑ n ∈ range K, (a n * (1 / 2 : ℂ) ^ n) *
        (Complex.exp (2 * π * Complex.I * (n : ℂ) * (φ : ℂ)) *
          star (Complex.exp (2 * π * Complex.I * (k : ℂ) * (φ : ℂ)))) := fun φ ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hp1 : unitCircle φ ^ n = Complex.exp (2 * π * Complex.I * (n : ℂ) * (φ : ℂ)) := by
      change Complex.exp (2 * π * Complex.I * (φ : ℂ)) ^ n = _
      rw [← Complex.exp_natCast_mul]; congr 1; ring
    have hp2 : unitCircle φ ^ k = Complex.exp (2 * π * Complex.I * (k : ℂ) * (φ : ℂ)) := by
      change Complex.exp (2 * π * Complex.I * (φ : ℂ)) ^ k = _
      rw [← Complex.exp_natCast_mul]; congr 1; ring
    rw [mul_pow, hp1, hp2]; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_finsetSum fun n _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1]
  have hterm : ∀ n ∈ range K,
      ∫ φ in (0 : ℝ)..1, (a n * (1 / 2 : ℂ) ^ n) *
        (Complex.exp (2 * π * Complex.I * (n : ℂ) * (φ : ℂ)) *
          star (Complex.exp (2 * π * Complex.I * (k : ℂ) * (φ : ℂ)))) =
      if n = k then a n * (1 / 2 : ℂ) ^ n else 0 := fun n _ ↦ by
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_star_exp]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (range K) k, ite_eq_left (mem_range.mpr hk)]
  have hcancel : (2 : ℂ) ^ k * (1 / 2 : ℂ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  calc a k = a k * ((2 : ℂ) ^ k * (1 / 2 : ℂ) ^ k) := by rw [hcancel, mul_one]
    _ = (2 : ℂ) ^ k * (a k * (1 / 2 : ℂ) ^ k) := by ring

/-- Low-level (`I.level < 2`) wavelet analysis bound via Cauchy's formula on `|z| = 1/2` and
`vecNorm_rpow_le_three_mul_integral`. -/
private lemma exists_low_level_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M L : ℕ) (F : Finset DyadicInterval) (c : DyadicInterval → Fin M → ℂ),
      ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L),
          (dyadicSq1D (F.filter fun I ↦ I.level < 2) c x) ^ (p / 2) ≤
        C * ∫ φ in (0 : ℝ)..1,
          vecNorm (∑ I ∈ F, waveletPoly (waveletOrder p) I (unitCircle φ) • c I) ^ p := by
  set N : ℕ := waveletOrder p
  let B : DyadicInterval → ℝ := fun I ↦
    ∑ k ∈ range (waveletSupportEnd I.level), |waveletCoeff N I k| * (2 : ℝ) ^ k
  set S_lo : ℝ := ∑ I ∈ dyadicIntervalsUpTo 1, 2 * B I ^ 2
  set C : ℝ := 3 * S_lo ^ (p / 2) + 1
  have hS_lo_nn : 0 ≤ S_lo :=
    Finset.sum_nonneg fun I _ ↦ mul_nonneg zero_le_two (sq_nonneg _)
  refine ⟨C, by dsimp only [C]; linarith [Real.rpow_nonneg hS_lo_nn (p / 2)], fun M L F c ↦ ?_⟩
  let F_lo : Finset DyadicInterval := F.filter fun I ↦ I.level < 2
  let P : ℂ → Fin M → ℂ := fun z ↦ ∑ I ∈ F, waveletPoly N I z • c I
  have hP_diff : ∀ m : Fin M, Differentiable ℂ fun z ↦ P z m := fun m ↦ by
    have heq : (fun z ↦ P z m) = fun z ↦ ∑ I ∈ F, waveletPoly N I z * c I m := by
      ext z; simp [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact Differentiable.fun_sum fun I _ ↦ (differentiable_waveletPoly N I).mul_const (c I m)
  set K : ℕ := max (waveletSupportEnd 1) (F.sup fun I ↦ waveletSupportEnd I.level)
  have hK_ge : ∀ I ∈ F, waveletSupportEnd I.level ≤ K := fun I hI ↦
    le_trans (Finset.le_sup (f := fun J : DyadicInterval ↦ waveletSupportEnd J.level) hI)
      (le_max_right _ _)
  let a : ℕ → Fin M → ℂ := fun k m ↦ ∑ I ∈ F, (waveletCoeff N I k : ℂ) * c I m
  have hP_poly : ∀ (z : ℂ) (m : Fin M), P z m = ∑ k ∈ range K, a k m * z ^ k :=
    wavelet_poly_expand N F c hK_ge
  set Jp : ℝ := ∫ φ in (0 : ℝ)..1, vecNorm (P (unitCircle φ)) ^ p
  have hJp_nn : 0 ≤ Jp :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  -- Step 1: Bound `vecNorm (a k)` for each `k < K`.
  have ha_le : ∀ k < K, vecNorm (a k) ≤ (2 : ℝ) ^ k * (3 * Jp) ^ (1 / p) := by
    intro k hk
    have ha_eq : a k = ((2 : ℂ) ^ k) • fun m ↦
        ∫ φ in (0 : ℝ)..1, P ((1 / 2 : ℂ) * unitCircle φ) m * star (unitCircle φ ^ k) := by
      ext m
      simp only [Pi.smul_apply, smul_eq_mul]
      have h1 := taylor_coeff_eq_half_integral (fun n ↦ a n m) hk
      rw [h1]; congr 1
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [hP_poly ((1 / 2 : ℂ) * unitCircle φ) m]
    rw [ha_eq, vecNorm_smul_eq, norm_pow, Complex.norm_ofNat]
    have hcont_g : ∀ m : Fin M, Continuous fun φ : ℝ ↦
        P ((1 / 2 : ℂ) * unitCircle φ) m * star (unitCircle φ ^ k) := fun m ↦
      ((hP_diff m).continuous.comp (continuous_const.mul continuous_unitCircle)).mul
        ((continuous_unitCircle.pow k).star)
    have hint_le := vecNorm_integral_le zero_le_one hcont_g
    have hpt_le : ∀ φ : ℝ,
        vecNorm (fun m ↦ P ((1 / 2 : ℂ) * unitCircle φ) m * star (unitCircle φ ^ k)) ≤
          (3 * Jp) ^ (1 / p) := fun φ ↦ by
      have hsm : (fun m ↦ P ((1 / 2 : ℂ) * unitCircle φ) m * star (unitCircle φ ^ k)) =
          star (unitCircle φ ^ k) • P ((1 / 2 : ℂ) * unitCircle φ) := by
        ext m; simp [Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hsm, vecNorm_smul_eq, norm_star, norm_pow, norm_unitCircle, one_pow, one_mul]
      have hw : ‖(1 / 2 : ℂ) * unitCircle φ‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_unitCircle, mul_one]; norm_num
      have h3 := vecNorm_rpow_le_three_mul_integral hP_diff hp0 (by linarith) hw
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (vecNorm_nonneg _) _) h3
        (by positivity : (0 : ℝ) ≤ 1 / p)
      rw [← Real.rpow_mul (vecNorm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
      exact hpow
    have hint_const : ∫ φ in (0 : ℝ)..1,
        vecNorm (fun m ↦ P ((1 / 2 : ℂ) * unitCircle φ) m * star (unitCircle φ ^ k)) ≤
        (3 * Jp) ^ (1 / p) := by
      have hcont_n : Continuous fun φ : ℝ ↦
          vecNorm (fun m ↦ P ((1 / 2 : ℂ) * unitCircle φ) m * star (unitCircle φ ^ k)) :=
        continuous_vecNorm fun m ↦ hcont_g m
      have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (hcont_n.intervalIntegrable (μ := volume) 0 1)
        (continuous_const.intervalIntegrable (μ := volume) 0 1) fun φ _ ↦ hpt_le φ
      simpa using hmono
    exact mul_le_mul_of_nonneg_left (hint_le.trans hint_const) (by positivity)
  -- Step 2: Bound `vecNorm (c I)` for each `I ∈ F_lo`.
  have hc_lo : ∀ I ∈ F_lo, vecNorm (c I) ≤ B I * (3 * Jp) ^ (1 / p) := by
    intro I hIlo
    have hIF : I ∈ F := (mem_filter.mp hIlo).1
    have hI_lt : I.level < 2 := (mem_filter.mp hIlo).2
    have hK_I : waveletSupportEnd I.level ≤ K := hK_ge I hIF
    have hc_sum : c I = ∑ k ∈ range (waveletSupportEnd I.level),
        (waveletCoeff N I k : ℂ) • a k := by
      ext m
      rw [coeff_eq_integral_waveletPoly N F c hIF m]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hP_unfold : ∀ φ : ℝ,
          (∑ x ∈ F, waveletPoly N x (unitCircle φ) * c x m) = P (unitCircle φ) m := fun φ ↦ by
        simp [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hrew : ∀ φ : ℝ,
          P (unitCircle φ) m * star (waveletPoly N I (unitCircle φ)) =
          ∑ k ∈ range (waveletSupportEnd I.level),
            ((waveletCoeff N I k : ℂ) *
              (P (unitCircle φ) m * star (unitCircle φ ^ k))) := fun φ ↦ by
        rw [waveletPoly_eq_sum_of_le N I le_rfl, star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
      simp_rw [hP_unfold, hrew]
      rw [intervalIntegral.integral_finsetSum fun k _ ↦ by
        refine Continuous.intervalIntegrable ?_ 0 1
        exact continuous_const.mul
          (((hP_diff m).continuous.comp continuous_unitCircle).mul
            ((continuous_unitCircle.pow k).star))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hpk : ∫ φ in (0 : ℝ)..1, P (unitCircle φ) m * star (unitCircle φ ^ k) = a k m := by
        have hrew2 : ∀ φ : ℝ,
            P (unitCircle φ) m * star (unitCircle φ ^ k) =
            ∑ n ∈ range K, a n m *
              (Complex.exp (2 * π * Complex.I * (n : ℂ) * (φ : ℂ)) *
                star (Complex.exp (2 * π * Complex.I * (k : ℂ) * (φ : ℂ)))) := fun φ ↦ by
          rw [hP_poly (unitCircle φ) m, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hp1 : unitCircle φ ^ n = Complex.exp (2 * π * Complex.I * (n : ℂ) * (φ : ℂ)) := by
            change Complex.exp (2 * π * Complex.I * (φ : ℂ)) ^ n = _
            rw [← Complex.exp_natCast_mul]; congr 1; ring
          have hp2 : unitCircle φ ^ k = Complex.exp (2 * π * Complex.I * (k : ℂ) * (φ : ℂ)) := by
            change Complex.exp (2 * π * Complex.I * (φ : ℂ)) ^ k = _
            rw [← Complex.exp_natCast_mul]; congr 1; ring
          rw [hp1, hp2]; ring
        simp_rw [hrew2]
        rw [intervalIntegral.integral_finsetSum fun n _ ↦
          Continuous.intervalIntegrable (by fun_prop) 0 1]
        have hterm2 : ∀ n ∈ range K,
            ∫ φ in (0 : ℝ)..1, a n m *
              (Complex.exp (2 * π * Complex.I * (n : ℂ) * (φ : ℂ)) *
                star (Complex.exp (2 * π * Complex.I * (k : ℂ) * (φ : ℂ)))) =
            if n = k then a n m else 0 := fun n _ ↦ by
          rw [intervalIntegral.integral_const_mul, integral_exp_mul_star_exp]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq' (range K) k,
          ite_eq_left (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hk) hK_I))]
      exact hpk
    rw [hc_sum]
    calc vecNorm (∑ k ∈ range (waveletSupportEnd I.level), (waveletCoeff N I k : ℂ) • a k)
        ≤ ∑ k ∈ range (waveletSupportEnd I.level), vecNorm ((waveletCoeff N I k : ℂ) • a k) :=
          vecNorm_sum_le _ _
      _ = ∑ k ∈ range (waveletSupportEnd I.level), |waveletCoeff N I k| * vecNorm (a k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [vecNorm_smul_eq, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ k ∈ range (waveletSupportEnd I.level),
            |waveletCoeff N I k| * ((2 : ℝ) ^ k * (3 * Jp) ^ (1 / p)) :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (ha_le k (lt_of_lt_of_le (mem_range.mp hk) hK_I))
              (abs_nonneg _)
      _ = B I * (3 * Jp) ^ (1 / p) := by
          dsimp only [B]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  -- Step 3: Pointwise bound on `dyadicSq1D F_lo c x` for every `x : Fin (2 ^ L)`.
  have hsq_pt : ∀ x : Fin (2 ^ L),
      (dyadicSq1D F_lo c x) ^ (p / 2) ≤ 3 * S_lo ^ (p / 2) * Jp := fun x ↦ by
    have hsq_le : dyadicSq1D F_lo c x ≤ S_lo * ((3 * Jp) ^ (1 / p)) ^ 2 := by
      have hsub_lo : F_lo ⊆ dyadicIntervalsUpTo 1 := fun I hI ↦
        mem_dyadicIntervalsUpTo_iff.mpr (Nat.lt_succ_iff.mp (mem_filter.mp hI).2)
      calc dyadicSq1D F_lo c x
          ≤ ∑ I ∈ F_lo, (2 * B I ^ 2) * ((3 * Jp) ^ (1 / p)) ^ 2 := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            have hI1 : I.level ≤ 1 := Nat.lt_succ_iff.mp (mem_filter.mp hI).2
            have hinv : I.len⁻¹ ≤ 2 := by
              rw [DyadicInterval.len_def, inv_inv]
              have : 2 ^ I.level ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hI1
              exact_mod_cast this
            have hc2 : vecNorm (c I) ^ 2 ≤ B I ^ 2 * ((3 * Jp) ^ (1 / p)) ^ 2 := by
              have h1 := pow_le_pow_left₀ (vecNorm_nonneg _) (hc_lo I hI) 2
              rwa [mul_pow] at h1
            split_ifs
            · calc vecNorm (c I) ^ 2 * I.len⁻¹
                  ≤ (B I ^ 2 * ((3 * Jp) ^ (1 / p)) ^ 2) * 2 :=
                    mul_le_mul hc2 hinv (inv_nonneg.mpr I.len_nonneg) (by positivity)
                _ = (2 * B I ^ 2) * ((3 * Jp) ^ (1 / p)) ^ 2 := by ring
            · positivity
        _ = (∑ I ∈ F_lo, 2 * B I ^ 2) * ((3 * Jp) ^ (1 / p)) ^ 2 := by rw [Finset.sum_mul]
        _ ≤ S_lo * ((3 * Jp) ^ (1 / p)) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_lo fun I _ _ ↦ by positivity)
              (sq_nonneg _)
    have hpow := Real.rpow_le_rpow (dyadicSq1D_nonneg F_lo c x) hsq_le
      (by positivity : (0 : ℝ) ≤ p / 2)
    rw [Real.mul_rpow hS_lo_nn (sq_nonneg _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * Jp)] at hpow
    have hexp : 1 / p * (((2 : ℕ) : ℝ) * (p / 2)) = 1 := by
      push_cast; field_simp [hp0.ne']
    rw [hexp, Real.rpow_one] at hpow
    linarith [hpow]
  -- Average over `x : Fin (2 ^ L)`.
  have havg : ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicSq1D F_lo c x) ^ (p / 2) ≤
      3 * S_lo ^ (p / 2) * Jp := by
    calc ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicSq1D F_lo c x) ^ (p / 2)
        ≤ ((2 : ℝ) ^ L)⁻¹ * ∑ _x : Fin (2 ^ L), (3 * S_lo ^ (p / 2) * Jp) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hsq_pt x) (by positivity)
      _ = 3 * S_lo ^ (p / 2) * Jp := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  calc ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicSq1D F_lo c x) ^ (p / 2)
      ≤ 3 * S_lo ^ (p / 2) * Jp := havg
    _ ≤ C * Jp := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hJp_nn

/-- For any `θ` in `I`'s dyadic interval `[I.pos / 2^j, (I.pos + 1) / 2^j]`,
`torusDist (θ / 2) (halfCenter I) ≤ I.len / 4` and
`torusDist (1 - θ / 2) (1 - halfCenter I) ≤ I.len / 4`. -/
private lemma torusDist_half_le_quarter_len {I : DyadicInterval} {θ : ℝ}
    (hθ_lo : (I.pos.val : ℝ) / (2 ^ I.level : ℝ) ≤ θ)
    (hθ_hi : θ ≤ ((I.pos.val + 1 : ℕ) : ℝ) / (2 ^ I.level : ℝ)) :
    torusDist (θ / 2) (halfCenter I) ≤ I.len / 4 ∧
      torusDist (1 - θ / 2) (1 - halfCenter I) ≤ I.len / 4 := by
  have h1 : |θ / 2 - halfCenter I| ≤ I.len / 4 := by
    have hhc : halfCenter I = ((I.pos.val : ℝ) + 1 / 2) / (2 ^ (I.level + 1) : ℝ) := rfl
    rw [hhc, DyadicInterval.len_def, pow_succ]
    have hs : (0 : ℝ) < (2 ^ I.level : ℝ) := by positivity
    rw [abs_le]
    push_cast at hθ_hi
    have hlo : (I.pos.val : ℝ) ≤ θ * (2 ^ I.level : ℝ) := (div_le_iff₀ hs).mp hθ_lo
    have hhi : θ * (2 ^ I.level : ℝ) ≤ (I.pos.val : ℝ) + 1 := (le_div_iff₀ hs).mp hθ_hi
    constructor
    · rw [le_sub_iff_add_le]
      have : -((2 ^ I.level : ℝ)⁻¹ / 4) + ((I.pos.val : ℝ) + 1 / 2) / ((2 ^ I.level : ℝ) * 2) =
          (I.pos.val : ℝ) / ((2 ^ I.level : ℝ) * 2) := by field_simp [hs.ne']; ring
      linarith [div_le_div_of_nonneg_right hlo (by positivity : (0 : ℝ) ≤ (2 ^ I.level : ℝ) * 2),
        show θ / 2 = θ * (2 ^ I.level : ℝ) / ((2 ^ I.level : ℝ) * 2) by
          field_simp [hs.ne']]
    · have : ((I.pos.val : ℝ) + 1 / 2) / ((2 ^ I.level : ℝ) * 2) + (2 ^ I.level : ℝ)⁻¹ / 4 =
          ((I.pos.val : ℝ) + 1) / ((2 ^ I.level : ℝ) * 2) := by field_simp [hs.ne']; ring
      linarith [div_le_div_of_nonneg_right hhi (by positivity : (0 : ℝ) ≤ (2 ^ I.level : ℝ) * 2),
        show θ / 2 = θ * (2 ^ I.level : ℝ) / ((2 ^ I.level : ℝ) * 2) by
          field_simp [hs.ne']]
  have htd1 : torusDist (θ / 2) (halfCenter I) ≤ I.len / 4 :=
    le_trans (by simpa using torusDist_le_abs_sub_int (θ / 2) (halfCenter I) 0) h1
  have htd2 : torusDist (1 - θ / 2) (1 - halfCenter I) ≤ I.len / 4 := by
    have h2 := torusDist_le_abs_sub_int (1 - θ / 2) (1 - halfCenter I) 0
    simp only [Int.cast_zero, sub_zero] at h2
    have heq : |(1 - θ / 2) - (1 - halfCenter I)| = |θ / 2 - halfCenter I| := by
      rw [show (1 - θ / 2) - (1 - halfCenter I) = -(θ / 2 - halfCenter I) by ring, abs_neg]
    exact (h2.trans_eq heq).trans h1
  exact ⟨htd1, htd2⟩

/-- Single high-level (`I.level ≥ 2`) packet bound in terms of the radial-band `$g_\lambda^*$`
integral at `u = θ / 2` (for `waveletNeg`) and `u = 1 - θ / 2` (for `waveletPos`). -/
private lemma high_level_packet_sq_le {M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {C_d : ℝ} (hCd_pos : 0 < C_d)
    (hCd : ∀ (I : DyadicInterval), 2 ≤ I.level →
      ∀ r ∈ Set.Icc (1 - (2 ^ I.level : ℝ)⁻¹) (1 - (2 ^ (I.level + 1) : ℝ)⁻¹), ∀ φ : ℝ,
        ‖waveletDualNeg (waveletOrder p) I r φ‖ ≤ C_d * (2 ^ I.level : ℝ) ^ (-(1 / 2 : ℝ)) *
          (1 + (2 ^ I.level : ℝ) * torusDist φ (halfCenter I)) ^ (-(waveletOrder p : ℝ)) ∧
        ‖waveletDualPos (waveletOrder p) I r φ‖ ≤ C_d * (2 ^ I.level : ℝ) ^ (-(1 / 2 : ℝ)) *
          (1 + (2 ^ I.level : ℝ) * torusDist φ (1 - halfCenter I)) ^ (-(waveletOrder p : ℝ)))
    (F : Finset DyadicInterval) (c : DyadicInterval → Fin M → ℂ)
    {I : DyadicInterval} (hIF : I ∈ F) (hI2 : 2 ≤ I.level) {θ : ℝ}
    (hθ_lo : (I.pos.val : ℝ) / (2 ^ I.level : ℝ) ≤ θ)
    (hθ_hi : θ ≤ ((I.pos.val + 1 : ℕ) : ℝ) / (2 ^ I.level : ℝ)) :
    let N : ℕ := waveletOrder p
    let P : ℂ → Fin M → ℂ := fun z ↦ ∑ J ∈ F, waveletPoly N J z • c J
    let P' : ℂ → Fin M → ℂ := fun z m ↦ deriv (fun w ↦ P w m) z
    let lam : ℝ := (4 / p) * (2 - p) + 2
    vecNorm (c I) ^ 2 * I.len⁻¹ ≤
      8 * C_d ^ 2 * (2 : ℝ) ^ lam *
        ((∫ r in (1 - ((2 : ℝ) ^ I.level)⁻¹)..(1 - ((2 : ℝ) ^ (I.level + 1))⁻¹),
            ∫ φ in (0 : ℝ)..1,
              (1 + torusDist (θ / 2) φ / (1 - r)) ^ (-lam) *
                vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2) +
         (∫ r in (1 - ((2 : ℝ) ^ I.level)⁻¹)..(1 - ((2 : ℝ) ^ (I.level + 1))⁻¹),
            ∫ φ in (0 : ℝ)..1,
              (1 + torusDist (1 - θ / 2) φ / (1 - r)) ^ (-lam) *
                vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2)) := by
  intro N P P' lam
  set j : ℕ := I.level
  set s : ℝ := (2 ^ j : ℝ)
  have hs : 0 < s := by positivity
  have hP_diff : ∀ m : Fin M, Differentiable ℂ fun z ↦ P z m := fun m ↦ by
    have heq : (fun z ↦ P z m) = fun z ↦ ∑ J ∈ F, waveletPoly N J z * c J m := by
      ext z; simp [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact Differentiable.fun_sum fun J _ ↦ (differentiable_waveletPoly N J).mul_const (c J m)
  have hP'_diff : ∀ m : Fin M, Differentiable ℂ fun z ↦ P' z m := fun m ↦
    ((hP_diff m).contDiff.of_le le_top |>.deriv' (n := 1)).differentiable one_ne_zero
  set K : ℕ := F.sup fun J ↦ waveletSupportEnd J.level
  have hK_ge : ∀ J ∈ F, waveletSupportEnd J.level ≤ K := fun J hJ ↦
    Finset.le_sup (f := fun J : DyadicInterval ↦ waveletSupportEnd J.level) hJ
  let a : ℕ → Fin M → ℂ := fun k m ↦ ∑ J ∈ F, (waveletCoeff N J k : ℂ) * c J m
  have hP_poly : ∀ (z : ℂ) (m : Fin M), P z m = ∑ k ∈ range K, a k m * z ^ k :=
    wavelet_poly_expand N F c hK_ge
  have hP'_eq : ∀ (z : ℂ) (m : Fin M),
      ∑ k ∈ range K, a k m * (k : ℂ) * z ^ k = z * P' z m := fun z m ↦ by
    have hfun : (fun w : ℂ ↦ P w m) = fun w : ℂ ↦ ∑ k ∈ range K, a k m * w ^ k := by
      ext w; exact hP_poly w m
    dsimp only [P']; rw [hfun]; exact deriv_poly_mul_eq K (fun k ↦ a k m) z
  -- Split `c I = c_neg + c_pos` via `waveletPoly_eq_pos_add_neg`.
  let cNeg : Fin M → ℂ := fun m ↦
    ∫ φ in (0 : ℝ)..1, P (unitCircle φ) m * star (waveletNeg N I φ)
  let cPos : Fin M → ℂ := fun m ↦
    ∫ φ in (0 : ℝ)..1, P (unitCircle φ) m * star (waveletPos N I φ)
  have hc_split : c I = cNeg + cPos := by
    ext m
    rw [coeff_eq_integral_waveletPoly N F c hIF m]
    have hrew : ∀ φ : ℝ,
        P (unitCircle φ) m * star (waveletPoly N I (unitCircle φ)) =
        P (unitCircle φ) m * star (waveletNeg N I φ) +
          P (unitCircle φ) m * star (waveletPos N I φ) := fun φ ↦ by
      have h1 := waveletPoly_eq_pos_add_neg N I φ
      change P (unitCircle φ) m *
          star (waveletPoly N I (Complex.exp (2 * π * Complex.I * (φ : ℂ)))) = _
      rw [h1, star_add, mul_add, add_comm]
    change ∫ φ in (0 : ℝ)..1, P (unitCircle φ) m * star (waveletPoly N I (unitCircle φ)) = _
    simp_rw [hrew]
    rw [intervalIntegral.integral_add
      (f := fun φ ↦ P (unitCircle φ) m * star (waveletNeg N I φ))
      (g := fun φ ↦ P (unitCircle φ) m * star (waveletPos N I φ))
      ((((hP_diff m).continuous.comp continuous_unitCircle).mul
        (continuous_waveletNeg N I).star).intervalIntegrable 0 1)
      ((((hP_diff m).continuous.comp continuous_unitCircle).mul
        (continuous_waveletPos N I).star).intervalIntegrable 0 1)]
    rfl
  -- Exponent comparison: `2 * (N - 1) ≥ lam > 0`.
  have hN_ge : (8 : ℝ) / p + 8 ≤ (N : ℝ) := eight_div_add_eight_le_waveletOrder p
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    have h2p : 0 < 2 - p := by linarith
    positivity
  have hlam_le : lam ≤ 2 * ((N : ℝ) - 1) := by
    have h1 : lam = 8 / p - 2 := by dsimp only [lam]; field_simp [hp0.ne']; ring
    linarith
  have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  -- Radial band `[a_r, b_r] = [1 - 2^{-j}, 1 - 2^{-(j+1)}]`.
  set a_r : ℝ := 1 - ((2 : ℝ) ^ j)⁻¹
  set b_r : ℝ := 1 - ((2 : ℝ) ^ (j + 1))⁻¹
  have hab_len : b_r - a_r = s⁻¹ / 2 := by
    dsimp only [a_r, b_r, s]; rw [pow_succ]; field_simp; ring
  have hab_le : a_r ≤ b_r := by linarith [show (0 : ℝ) < s⁻¹ / 2 by positivity]
  have hr_pos : ∀ r ∈ Set.Icc a_r b_r, 0 < r ∧ r ≤ 1 := fun r hr ↦ by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
      have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hI2
      exact_mod_cast this
    have hinv : ((2 : ℝ) ^ j)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    have hpos2 : (0 : ℝ) < ((2 : ℝ) ^ (j + 1))⁻¹ := by positivity
    constructor <;> linarith [hr.1, hr.2]
  -- Core packet estimate for either `(cNeg, waveletDualNeg, halfCenter I, θ/2)` or mirror.
  have hpacket : ∀ (vec : Fin M → ℂ) (dualK : ℝ → ℝ → ℂ) (center u : ℝ),
      (∀ r ∈ Set.Icc a_r b_r, Continuous (dualK r)) →
      (∀ r ∈ Set.Icc a_r b_r, ∀ m : Fin M,
        vec m = ∫ φ in (0 : ℝ)..1,
          ((r : ℂ) * unitCircle φ * P' ((r : ℂ) * unitCircle φ) m) * star (dualK r φ)) →
      (∀ r ∈ Set.Icc a_r b_r, ∀ φ : ℝ,
        ‖dualK r φ‖ ≤ C_d * s ^ (-(1 / 2 : ℝ)) * (1 + s * torusDist φ center) ^ (-(N : ℝ))) →
      torusDist u center ≤ I.len / 4 →
      vecNorm vec ^ 2 * I.len⁻¹ ≤
        4 * C_d ^ 2 * (2 : ℝ) ^ lam *
          ∫ r in a_r..b_r, ∫ φ in (0 : ℝ)..1,
            (1 + torusDist u φ / (1 - r)) ^ (-lam) *
              vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2 := by
    intro vec dualK center u hdual_cont hdual_eq hdual_dec huc
    -- Pointwise-in-`r` bound for every `r ∈ [a_r, b_r]`.
    have hfix_r : ∀ r ∈ Set.Icc a_r b_r,
        vecNorm vec ^ 2 * I.len⁻¹ ≤
          2 * C_d ^ 2 * (2 : ℝ) ^ lam * s⁻¹ *
            ∫ φ in (0 : ℝ)..1,
              (1 + torusDist u φ / (1 - r)) ^ (-lam) *
                vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2 := by
      intro r hr
      have hr01 := hr_pos r hr
      have h1r_lo : s⁻¹ / 2 ≤ 1 - r := by
        have h2 := hr.2
        dsimp only [b_r] at h2
        rw [pow_succ, mul_inv] at h2
        dsimp only [s]; linarith
      have h1r_pos : 0 < 1 - r := lt_of_lt_of_le (by positivity) h1r_lo
      -- Apply `vecNorm_integral_le`.
      have hcont_int : ∀ m : Fin M, Continuous fun φ : ℝ ↦
          ((r : ℂ) * unitCircle φ * P' ((r : ℂ) * unitCircle φ) m) * star (dualK r φ) := fun m ↦
        ((continuous_const.mul continuous_unitCircle).mul
          ((hP'_diff m).continuous.comp (continuous_const.mul continuous_unitCircle))).mul
          (hdual_cont r hr).star
      have hvn1 : vecNorm vec ≤ ∫ φ in (0 : ℝ)..1,
          vecNorm (fun m ↦
            ((r : ℂ) * unitCircle φ * P' ((r : ℂ) * unitCircle φ) m) * star (dualK r φ)) := by
        have hfun : vec = fun m ↦ ∫ φ in (0 : ℝ)..1,
            ((r : ℂ) * unitCircle φ * P' ((r : ℂ) * unitCircle φ) m) * star (dualK r φ) :=
          funext (hdual_eq r hr)
        rw [hfun]; exact vecNorm_integral_le zero_le_one hcont_int
      -- Bound integrand by `C_d * s^(-1/2) * (1 + s*d)^(-1) * ((1 + s*d)^(-(N-1)) * vecNorm P')`.
      let f1 : ℝ → ℝ := fun φ ↦ (1 + s * torusDist φ center) ^ (-(1 : ℝ))
      let f2 : ℝ → ℝ := fun φ ↦
        (1 + s * torusDist φ center) ^ (-((N : ℝ) - 1)) *
          vecNorm (P' ((r : ℂ) * unitCircle φ))
      have hbase_pos : ∀ φ : ℝ, 0 < 1 + s * torusDist φ center := fun φ ↦ by
        linarith [mul_nonneg hs.le (torusDist_nonneg φ center)]
      have hf1_cont : Continuous f1 :=
        (continuous_const.add (continuous_const.mul
          (continuous_torusDist.comp (continuous_id.prodMk continuous_const)))).rpow_const
          fun φ ↦ Or.inl (hbase_pos φ).ne'
      have hf2_cont : Continuous f2 :=
        ((continuous_const.add (continuous_const.mul
          (continuous_torusDist.comp (continuous_id.prodMk continuous_const)))).rpow_const
          fun φ ↦ Or.inl (hbase_pos φ).ne').mul
          ((continuous_vecNorm fun m ↦ (hP'_diff m).continuous).comp
            (continuous_const.mul continuous_unitCircle))
      have hvn2 : vecNorm vec ≤ C_d * s ^ (-(1 / 2 : ℝ)) * ∫ φ in (0 : ℝ)..1, f1 φ * f2 φ := by
        rw [← intervalIntegral.integral_const_mul]
        refine hvn1.trans (intervalIntegral.integral_mono_on zero_le_one
          ((continuous_vecNorm hcont_int).intervalIntegrable 0 1)
          ((continuous_const.mul (hf1_cont.mul hf2_cont)).intervalIntegrable 0 1) fun φ _ ↦ ?_)
        have hsm : (fun m ↦ ((r : ℂ) * unitCircle φ * P' ((r : ℂ) * unitCircle φ) m) *
              star (dualK r φ)) =
            (((r : ℂ) * unitCircle φ) * star (dualK r φ)) • P' ((r : ℂ) * unitCircle φ) := by
          ext m; simp [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsm, vecNorm_smul_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
          hr01.1.le, norm_unitCircle, mul_one, norm_star]
        have hsplit : (1 + s * torusDist φ center) ^ (-(N : ℝ)) =
            (1 + s * torusDist φ center) ^ (-(1 : ℝ)) *
              (1 + s * torusDist φ center) ^ (-((N : ℝ) - 1)) := by
          rw [← Real.rpow_add (hbase_pos φ)]; congr 1; ring
        have hd := hdual_dec r hr φ
        calc r * ‖dualK r φ‖ * vecNorm (P' ((r : ℂ) * unitCircle φ))
            ≤ 1 * (C_d * s ^ (-(1 / 2 : ℝ)) * (1 + s * torusDist φ center) ^ (-(N : ℝ))) *
                vecNorm (P' ((r : ℂ) * unitCircle φ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hr01.2 hd (norm_nonneg _) zero_le_one) (vecNorm_nonneg _)
          _ = C_d * s ^ (-(1 / 2 : ℝ)) * (f1 φ * f2 φ) := by
              dsimp only [f1, f2]; rw [one_mul, hsplit]; ring
      -- Cauchy–Schwarz on `∫_0^1 f1 * f2`.
      have hcs : (∫ φ in (0 : ℝ)..1, f1 φ * f2 φ) ^ 2 ≤
          (∫ φ in (0 : ℝ)..1, f1 φ ^ 2) * (∫ φ in (0 : ℝ)..1, f2 φ ^ 2) := by
        have hnn : ∀ t : ℝ, 0 ≤ ∫ φ in (0 : ℝ)..1, (t * f1 φ - f2 φ) ^ 2 := fun t ↦
          intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
        have hexp : ∀ t : ℝ, ∫ φ in (0 : ℝ)..1, (t * f1 φ - f2 φ) ^ 2 =
            t ^ 2 * (∫ φ in (0 : ℝ)..1, f1 φ ^ 2) -
              2 * t * (∫ φ in (0 : ℝ)..1, f1 φ * f2 φ) +
              (∫ φ in (0 : ℝ)..1, f2 φ ^ 2) := fun t ↦ by
          have hrew : ∀ φ : ℝ, (t * f1 φ - f2 φ) ^ 2 =
              (t ^ 2 * f1 φ ^ 2 - 2 * t * (f1 φ * f2 φ)) + f2 φ ^ 2 := fun _ ↦ by ring
          simp_rw [hrew]
          rw [intervalIntegral.integral_add
            (f := fun φ ↦ t ^ 2 * f1 φ ^ 2 - 2 * t * (f1 φ * f2 φ))
            (g := fun φ ↦ f2 φ ^ 2)
            (((continuous_const.mul (hf1_cont.pow 2)).sub
              (continuous_const.mul (hf1_cont.mul hf2_cont))).intervalIntegrable 0 1)
            ((hf2_cont.pow 2).intervalIntegrable 0 1),
            intervalIntegral.integral_sub
              (f := fun φ ↦ t ^ 2 * f1 φ ^ 2) (g := fun φ ↦ 2 * t * (f1 φ * f2 φ))
              ((continuous_const.mul (hf1_cont.pow 2)).intervalIntegrable 0 1)
              ((continuous_const.mul (hf1_cont.mul hf2_cont)).intervalIntegrable 0 1),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        set A_q := ∫ φ in (0 : ℝ)..1, f1 φ ^ 2
        set B_q := ∫ φ in (0 : ℝ)..1, f1 φ * f2 φ
        set C_q := ∫ φ in (0 : ℝ)..1, f2 φ ^ 2
        have hA_nn : 0 ≤ A_q :=
          intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
        by_cases hA0 : A_q = 0
        · have hB0 : B_q = 0 := by
            by_contra hne
            have := hnn (C_q / (2 * B_q) + B_q)
            rw [hexp, hA0, mul_zero, zero_sub] at this
            have h1 := hnn (B_q)
            have h2 := hnn (-B_q)
            rw [hexp, hA0] at h1 h2
            -- Use `t = (C_q + 1) / (2 * B_q)`.
            have h3 := hnn ((C_q + 1) / (2 * B_q))
            rw [hexp, hA0] at h3
            have h4 : 2 * ((C_q + 1) / (2 * B_q)) * B_q = C_q + 1 := by field_simp [hne]
            linarith
          rw [hA0, hB0]; simp
        · have hA_pos : 0 < A_q := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          have h3 := hnn (B_q / A_q)
          rw [hexp] at h3
          have h4 : (B_q / A_q) ^ 2 * A_q - 2 * (B_q / A_q) * B_q + C_q =
              (A_q * C_q - B_q ^ 2) / A_q := by field_simp [hA_pos.ne']; ring
          rw [h4, div_nonneg_iff] at h3
          rcases h3 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      -- Bound `∫ f1^2 ≤ 2 * s⁻¹` using `integral_inv_one_add_torusDist_sq_le`.
      have hf1_sq : ∫ φ in (0 : ℝ)..1, f1 φ ^ 2 ≤ 2 * s⁻¹ := by
        have hrew : ∀ φ : ℝ, f1 φ ^ 2 = (1 + torusDist φ center / s⁻¹) ^ (-(2 : ℝ)) := fun φ ↦ by
          dsimp only [f1]
          rw [div_inv_eq_mul, mul_comm (torusDist φ center) s, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (hbase_pos φ).le]
          congr 1; norm_num
        simp_rw [hrew]
        exact integral_inv_one_add_torusDist_sq_le (inv_pos.mpr hs) center
      -- Bound `f2 φ ^ 2 ≤ 2^lam * (1 + torusDist u φ / (1 - r))^(-lam) * vecNorm(P')^2`.
      have hf2_sq : ∫ φ in (0 : ℝ)..1, f2 φ ^ 2 ≤
          (2 : ℝ) ^ lam * ∫ φ in (0 : ℝ)..1,
            (1 + torusDist u φ / (1 - r)) ^ (-lam) *
              vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        have hcontR : Continuous fun φ : ℝ ↦
            (2 : ℝ) ^ lam * ((1 + torusDist u φ / (1 - r)) ^ (-lam) *
              vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2) :=
          continuous_const.mul
            ((((continuous_const.add ((continuous_torusDist.comp
              (continuous_const.prodMk continuous_id)).div_const (1 - r))).rpow_const fun φ ↦
              Or.inl (ne_of_gt (by
                change (0 : ℝ) < 1 + torusDist u φ / (1 - r)
                linarith [div_nonneg (torusDist_nonneg u φ) h1r_pos.le]))).mul
              (((continuous_vecNorm fun m ↦ (hP'_diff m).continuous).pow 2).comp
                (continuous_const.mul continuous_unitCircle))))
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hf2_cont.pow 2).intervalIntegrable 0 1)
          (hcontR.intervalIntegrable 0 1) fun φ _ ↦ ?_
        dsimp only [f2]
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hbase_pos φ).le]
        have hexp : -((N : ℝ) - 1) * ((2 : ℕ) : ℝ) = -(2 * ((N : ℝ) - 1)) := by push_cast; ring
        rw [hexp]
        have hge1 : 1 ≤ 1 + s * torusDist φ center := by
          linarith [mul_nonneg hs.le (torusDist_nonneg φ center)]
        have hstep1 : (1 + s * torusDist φ center) ^ (-(2 * ((N : ℝ) - 1))) ≤
            (1 + s * torusDist φ center) ^ (-lam) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
        have hdist_cmp : 1 + torusDist u φ / (1 - r) ≤ 2 * (1 + s * torusDist φ center) := by
          have htri : torusDist u φ ≤ torusDist u center + torusDist φ center := by
            rw [torusDist_symm φ center]; exact torusDist_triangle u center φ
          have hdiv : torusDist u φ / (1 - r) ≤ 2 * s * torusDist u φ := by
            rw [div_le_iff₀ h1r_pos]
            have h1 : 1 ≤ 2 * s * (1 - r) := by
              have : 2 * s * (s⁻¹ / 2) = 1 := by field_simp [hs.ne']
              nlinarith
            nlinarith [torusDist_nonneg u φ]
          have hsc : s * (I.len / 4) = 1 / 4 := by
            rw [DyadicInterval.len_def]; dsimp only [s, j]; field_simp [hs.ne']
          have h2 : 2 * s * torusDist u center ≤ 1 / 2 := by nlinarith
          nlinarith
        have hstep2 : (1 + s * torusDist φ center) ^ (-lam) ≤
            (2 : ℝ) ^ lam * (1 + torusDist u φ / (1 - r)) ^ (-lam) := by
          have hpos_r : 0 < 1 + torusDist u φ / (1 - r) := by
            linarith [div_nonneg (torusDist_nonneg u φ) h1r_pos.le]
          have hle := Real.rpow_le_rpow_of_nonpos hpos_r hdist_cmp (by linarith : -lam ≤ 0)
          rw [Real.mul_rpow zero_le_two (hbase_pos φ).le] at hle
          have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg zero_le_two lam)
          rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
          exact hmul
        calc (1 + s * torusDist φ center) ^ (-(2 * ((N : ℝ) - 1))) *
              vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2
            ≤ ((2 : ℝ) ^ lam * (1 + torusDist u φ / (1 - r)) ^ (-lam)) *
                vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2 :=
              mul_le_mul_of_nonneg_right (hstep1.trans hstep2) (sq_nonneg _)
          _ = (2 : ℝ) ^ lam * ((1 + torusDist u φ / (1 - r)) ^ (-lam) *
                vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2) := by ring
      -- Assemble `vecNorm vec ^ 2 * I.len⁻¹`.
      have hvn_sq : vecNorm vec ^ 2 ≤
          C_d ^ 2 * s⁻¹ * (∫ φ in (0 : ℝ)..1, f1 φ * f2 φ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (vecNorm_nonneg _) hvn2 2
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (s ^ (-(1 / 2 : ℝ))) 2,
          ← Real.rpow_mul hs.le] at h1
        have h2 : (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 := by push_cast; ring
        rw [h2, Real.rpow_neg_one] at h1
        exact h1
      have hinv_I : I.len⁻¹ = s := by rw [DyadicInterval.len_def, inv_inv]
      rw [hinv_I]
      have hf2_nn : 0 ≤ ∫ φ in (0 : ℝ)..1, f2 φ ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
      calc vecNorm vec ^ 2 * s
          ≤ (C_d ^ 2 * s⁻¹ * (∫ φ in (0 : ℝ)..1, f1 φ * f2 φ) ^ 2) * s :=
            mul_le_mul_of_nonneg_right hvn_sq hs.le
        _ = C_d ^ 2 * (∫ φ in (0 : ℝ)..1, f1 φ * f2 φ) ^ 2 := by
            field_simp [hs.ne']
        _ ≤ C_d ^ 2 * ((∫ φ in (0 : ℝ)..1, f1 φ ^ 2) * (∫ φ in (0 : ℝ)..1, f2 φ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ ≤ C_d ^ 2 * ((2 * s⁻¹) *
              ((2 : ℝ) ^ lam * ∫ φ in (0 : ℝ)..1,
                (1 + torusDist u φ / (1 - r)) ^ (-lam) *
                  vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hf1_sq hf2_sq hf2_nn (by positivity)) (sq_nonneg _)
        _ = 2 * C_d ^ 2 * (2 : ℝ) ^ lam * s⁻¹ *
              ∫ φ in (0 : ℝ)..1,
                (1 + torusDist u φ / (1 - r)) ^ (-lam) *
                  vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2 := by ring
    -- Integrate `r` over `[a_r, b_r]` (length `s⁻¹ / 2`) and cancel `s⁻¹`.
    have hcont_r : ContinuousOn (fun r : ℝ ↦ ∫ φ in (0 : ℝ)..1,
        (1 + torusDist u φ / (1 - r)) ^ (-lam) *
          vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2) (Set.Icc a_r b_r) := by
      let dS : ℝ → ℝ := fun r ↦ max (1 - r) ((2 : ℝ) ^ (j + 1))⁻¹
      have hdS_pos : ∀ r : ℝ, 0 < dS r := fun r ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have hdS_cont : Continuous dS := (continuous_const.sub continuous_id).max continuous_const
      have hK2 : Continuous fun q : ℝ × ℝ ↦
          (1 + torusDist u q.2 / dS q.1) ^ (-lam) *
            vecNorm (P' ((q.1 : ℂ) * unitCircle q.2)) ^ 2 := by
        have hb : Continuous fun q : ℝ × ℝ ↦ 1 + torusDist u q.2 / dS q.1 :=
          continuous_const.add
            ((continuous_torusDist.comp (continuous_const.prodMk continuous_snd)).div
              (hdS_cont.comp continuous_fst) fun q ↦ (hdS_pos q.1).ne')
        refine (hb.rpow_const fun q ↦ Or.inl ?_).mul
          (((continuous_vecNorm fun m ↦ (hP'_diff m).continuous).pow 2).comp
            ((Complex.continuous_ofReal.comp continuous_fst).mul
              (continuous_unitCircle.comp continuous_snd)))
        linarith [div_nonneg (torusDist_nonneg u q.2) (hdS_pos q.1).le]
      refine (continuous_intervalIntegral_of_continuous zero_le_one hK2).continuousOn.congr ?_
      intro r hr
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      have heq : dS r = 1 - r := max_eq_left (by dsimp only [b_r] at hr; linarith [hr.2])
      rw [heq]
    have hcont_r_mul : ContinuousOn (fun r : ℝ ↦ 2 * C_d ^ 2 * (2 : ℝ) ^ lam * s⁻¹ *
        ∫ φ in (0 : ℝ)..1, (1 + torusDist u φ / (1 - r)) ^ (-lam) *
          vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2) (Set.Icc a_r b_r) :=
      continuousOn_const.mul hcont_r
    have hint_mono := intervalIntegral.integral_mono_on (μ := volume) hab_le
      (continuous_const.intervalIntegrable (μ := volume) a_r b_r)
      (hcont_r_mul.intervalIntegrable_of_Icc hab_le) hfix_r
    rw [intervalIntegral.integral_const, smul_eq_mul, hab_len,
      intervalIntegral.integral_const_mul] at hint_mono
    have hmul := mul_le_mul_of_nonneg_left hint_mono (by positivity : (0 : ℝ) ≤ 2 * s)
    have hL : 2 * s * (s⁻¹ / 2 * (vecNorm vec ^ 2 * I.len⁻¹)) =
        vecNorm vec ^ 2 * I.len⁻¹ := by
      field_simp [hs.ne']
    have hR : 2 * s * (2 * C_d ^ 2 * (2 : ℝ) ^ lam * s⁻¹ *
          ∫ r in a_r..b_r, ∫ φ in (0 : ℝ)..1,
            (1 + torusDist u φ / (1 - r)) ^ (-lam) *
              vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2) =
        4 * C_d ^ 2 * (2 : ℝ) ^ lam *
          ∫ r in a_r..b_r, ∫ φ in (0 : ℝ)..1,
            (1 + torusDist u φ / (1 - r)) ^ (-lam) *
              vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2 := by
      field_simp [hs.ne']; ring
    linarith
  -- Apply `hpacket` to `cNeg` and `cPos`.
  have huc : ∀ φ : ℝ, unitCircle φ = Complex.exp (2 * π * Complex.I * (φ : ℂ)) :=
    fun _ ↦ rfl
  have hwn : ∀ φ : ℝ, waveletNeg N I φ = packetPhase I (-1) *
      ∑ n ∈ range (waveletSupportEnd I.level), (bell N I.level (n : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (n : ℂ) *
          ((φ - halfCenter I : ℝ) : ℂ)) := fun φ ↦ by
    change (if 2 ≤ I.level then _ else _) = _; rw [ite_eq_left hI2]
  have hwp : ∀ φ : ℝ, waveletPos N I φ = packetPhase I 1 *
      ∑ n ∈ range (waveletSupportEnd I.level), (bell N I.level (n : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (n : ℂ) *
          ((φ + halfCenter I : ℝ) : ℂ)) := fun φ ↦ by
    change (if 2 ≤ I.level then _ else _) = _; rw [ite_eq_left hI2]
  have hwdn : ∀ r φ : ℝ, waveletDualNeg N I r φ = packetPhase I (-1) *
      ∑ n ∈ range (waveletSupportEnd I.level), (dualBell N I.level r (n : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (n : ℂ) *
          ((φ - halfCenter I : ℝ) : ℂ)) := fun _ _ ↦ rfl
  have hwdp : ∀ r φ : ℝ, waveletDualPos N I r φ = packetPhase I 1 *
      ∑ n ∈ range (waveletSupportEnd I.level), (dualBell N I.level r (n : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (n : ℂ) *
          ((φ + halfCenter I : ℝ) : ℂ)) := fun _ _ ↦ rfl
  have htd := torusDist_half_le_quarter_len hθ_lo hθ_hi
  have hNeg := hpacket cNeg (waveletDualNeg N I) (halfCenter I) (θ / 2)
    (fun r _ ↦ continuous_waveletDualNeg N I r)
    (fun r hr m ↦ by
      have h1 := integral_poly_mul_star_packet_eq_deriv N hI2 (hr_pos r hr).1 (-1) K
        (fun k ↦ a k m)
      have hLHS : cNeg m = ∫ φ in (0 : ℝ)..1,
          (∑ k ∈ range K, a k m * Complex.exp (2 * π * Complex.I * (φ : ℂ)) ^ k) *
            star (packetPhase I (-1) * ∑ n ∈ range (waveletSupportEnd I.level),
              (bell N I.level (n : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (n : ℂ) *
                  ((φ + -1 * halfCenter I : ℝ) : ℂ))) := by
        dsimp only [cNeg]
        refine intervalIntegral.integral_congr fun φ _ ↦ ?_
        rw [hP_poly (unitCircle φ) m, huc φ, hwn φ]
        congr 2; congr 1; congr 1; ext n; congr 3; congr 1; ring
      rw [hLHS, h1]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [← hP'_eq ((r : ℂ) * unitCircle φ) m, huc φ, hwdn r φ]
      congr 2; congr 1; congr 1; ext n; congr 3; congr 1; ring)
    (fun r hr φ ↦ (hCd I hI2 r hr φ).1) htd.1
  have hPos := hpacket cPos (waveletDualPos N I) (1 - halfCenter I) (1 - θ / 2)
    (fun r _ ↦ continuous_waveletDualPos N I r)
    (fun r hr m ↦ by
      have h1 := integral_poly_mul_star_packet_eq_deriv N hI2 (hr_pos r hr).1 1 K
        (fun k ↦ a k m)
      have hLHS : cPos m = ∫ φ in (0 : ℝ)..1,
          (∑ k ∈ range K, a k m * Complex.exp (2 * π * Complex.I * (φ : ℂ)) ^ k) *
            star (packetPhase I 1 * ∑ n ∈ range (waveletSupportEnd I.level),
              (bell N I.level (n : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (n : ℂ) *
                  ((φ + 1 * halfCenter I : ℝ) : ℂ))) := by
        dsimp only [cPos]
        refine intervalIntegral.integral_congr fun φ _ ↦ ?_
        rw [hP_poly (unitCircle φ) m, huc φ, hwp φ]
        congr 2; congr 1; congr 1; ext n; congr 3; congr 1; ring
      rw [hLHS, h1]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [← hP'_eq ((r : ℂ) * unitCircle φ) m, huc φ, hwdp r φ]
      congr 2; congr 1; congr 1; ext n; congr 3; congr 1; ring)
    (fun r hr φ ↦ (hCd I hI2 r hr φ).2) htd.2
  have hcomb : vecNorm (c I) ^ 2 * I.len⁻¹ ≤
      2 * (vecNorm cNeg ^ 2 * I.len⁻¹) + 2 * (vecNorm cPos ^ 2 * I.len⁻¹) := by
    rw [hc_split]
    have h1 := mul_le_mul_of_nonneg_right (vecNorm_add_sq_le cNeg cPos)
      (inv_nonneg.mpr I.len_nonneg)
    linarith
  linarith

/-- Pointwise bound of the high-level dyadic square function by `gLambdaSq` at `θ / 2` and
`1 - θ / 2` for every `θ` in cell `x`. -/
private lemma dyadicSq1D_hi_le_gLambdaSq {M L : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {C_d : ℝ} (hCd_pos : 0 < C_d)
    (hCd : ∀ (I : DyadicInterval), 2 ≤ I.level →
      ∀ r ∈ Set.Icc (1 - (2 ^ I.level : ℝ)⁻¹) (1 - (2 ^ (I.level + 1) : ℝ)⁻¹), ∀ φ : ℝ,
        ‖waveletDualNeg (waveletOrder p) I r φ‖ ≤ C_d * (2 ^ I.level : ℝ) ^ (-(1 / 2 : ℝ)) *
          (1 + (2 ^ I.level : ℝ) * torusDist φ (halfCenter I)) ^ (-(waveletOrder p : ℝ)) ∧
        ‖waveletDualPos (waveletOrder p) I r φ‖ ≤ C_d * (2 ^ I.level : ℝ) ^ (-(1 / 2 : ℝ)) *
          (1 + (2 ^ I.level : ℝ) * torusDist φ (1 - halfCenter I)) ^ (-(waveletOrder p : ℝ)))
    (F : Finset DyadicInterval) (hFL : ∀ I ∈ F, I.level ≤ L)
    (c : DyadicInterval → Fin M → ℂ) (x : Fin (2 ^ L)) {θ : ℝ}
    (hθ_lo : (x.val : ℝ) / (2 ^ L : ℝ) ≤ θ)
    (hθ_hi : θ ≤ ((x.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)) :
    let N : ℕ := waveletOrder p
    let P : ℂ → Fin M → ℂ := fun z ↦ ∑ J ∈ F, waveletPoly N J z • c J
    let P' : ℂ → Fin M → ℂ := fun z m ↦ deriv (fun w ↦ P w m) z
    let lam : ℝ := (4 / p) * (2 - p) + 2
    dyadicSq1D (F.filter fun I ↦ 2 ≤ I.level) c x ≤
      8 * C_d ^ 2 * (2 : ℝ) ^ lam *
        (gLambdaSq P' lam (L + 1) (θ / 2) + gLambdaSq P' lam (L + 1) (1 - θ / 2)) := by
  intro N P P' lam
  let F_hi : Finset DyadicInterval := F.filter fun I ↦ 2 ≤ I.level
  have hP_diff : ∀ m : Fin M, Differentiable ℂ fun z ↦ P z m := fun m ↦ by
    have heq : (fun z ↦ P z m) = fun z ↦ ∑ J ∈ F, waveletPoly N J z * c J m := by
      ext z; simp [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact Differentiable.fun_sum fun J _ ↦ (differentiable_waveletPoly N J).mul_const (c J m)
  have hP'_diff : ∀ m : Fin M, Differentiable ℂ fun z ↦ P' z m := fun m ↦
    ((hP_diff m).contDiff.of_le le_top |>.deriv' (n := 1)).differentiable one_ne_zero
  -- Helper: radial integrand `G u r := ∫_0^1 (1 + torusDist u φ / (1-r))^(-lam) * vecNorm(P')^2`.
  let G : ℝ → ℝ → ℝ := fun u r ↦
    ∫ φ in (0 : ℝ)..1,
      (1 + torusDist u φ / (1 - r)) ^ (-lam) * vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2
  have hG_nn : ∀ (u r : ℝ), r < 1 → 0 ≤ G u r := fun u r hr ↦
    intervalIntegral.integral_nonneg zero_le_one fun φ _ ↦
      mul_nonneg (Real.rpow_nonneg
        (by linarith [div_nonneg (torusDist_nonneg u φ) (sub_pos.mpr hr).le]) _) (sq_nonneg _)
  have hG_cont : ∀ u : ℝ, ContinuousOn (G u) (Set.Icc (1 / 2 : ℝ) (1 - ((2 : ℝ) ^ (L + 1))⁻¹)) := by
    intro u
    let dS : ℝ → ℝ := fun r ↦ max (1 - r) ((2 : ℝ) ^ (L + 1))⁻¹
    have hdS_pos : ∀ r : ℝ, 0 < dS r := fun r ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hdS_cont : Continuous dS := (continuous_const.sub continuous_id).max continuous_const
    have hK2 : Continuous fun q : ℝ × ℝ ↦
        (1 + torusDist u q.2 / dS q.1) ^ (-lam) *
          vecNorm (P' ((q.1 : ℂ) * unitCircle q.2)) ^ 2 := by
      have hb : Continuous fun q : ℝ × ℝ ↦ 1 + torusDist u q.2 / dS q.1 :=
        continuous_const.add
          ((continuous_torusDist.comp (continuous_const.prodMk continuous_snd)).div
            (hdS_cont.comp continuous_fst) fun q ↦ (hdS_pos q.1).ne')
      refine (hb.rpow_const fun q ↦ Or.inl ?_).mul
        (((continuous_vecNorm fun m ↦ (hP'_diff m).continuous).pow 2).comp
          ((Complex.continuous_ofReal.comp continuous_fst).mul
            (continuous_unitCircle.comp continuous_snd)))
      linarith [div_nonneg (torusDist_nonneg u q.2) (hdS_pos q.1).le]
    refine (continuous_intervalIntegral_of_continuous zero_le_one hK2).continuousOn.congr ?_
    intro r hr; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [show dS r = 1 - r from max_eq_left (by linarith [hr.2])]
  -- Group `F_hi.filter (·.memGrid x)` by `j = I.level ∈ Ico 2 (L + 1)`.
  by_cases hL2 : L < 2
  · have hemp : F_hi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro I hI
      have h1 := hFL I (mem_filter.mp hI).1
      have h2 := (mem_filter.mp hI).2
      omega
    change dyadicSq1D F_hi c x ≤ _
    rw [hemp, dyadicSq1D_empty]
    exact mul_nonneg (by positivity) (add_nonneg
      (gLambdaSq_nonneg P' lam (Nat.succ_pos L) _)
      (gLambdaSq_nonneg P' lam (Nat.succ_pos L) _))
  · push Not at hL2
    let act : Finset DyadicInterval := F_hi.filter fun I ↦ I.memGrid x
    have hsq_act : dyadicSq1D F_hi c x = ∑ I ∈ act, vecNorm (c I) ^ 2 * I.len⁻¹ := by
      rw [dyadicSq1D_def]
      exact (Finset.sum_filter (s := F_hi) (p := fun I ↦ I.memGrid x)
        (f := fun I ↦ vecNorm (c I) ^ 2 * I.len⁻¹)).symm
    change dyadicSq1D F_hi c x ≤ _
    rw [hsq_act]
    have hpart : act = (Finset.Ico 2 (L + 1)).biUnion fun j ↦ act.filter fun I ↦ I.level = j := by
      ext I; simp only [mem_biUnion, Finset.mem_Ico, mem_filter]
      constructor
      · intro hI
        have h1 : 2 ≤ I.level := (mem_filter.mp (mem_filter.mp hI).1).2
        have h2 : I.level ≤ L := hFL I (mem_filter.mp (mem_filter.mp hI).1).1
        exact ⟨I.level, ⟨h1, Nat.lt_succ_of_le h2⟩, hI, rfl⟩
      · rintro ⟨_, _, hI, _⟩; exact hI
    have hdisj : Set.PairwiseDisjoint (Finset.Ico 2 (L + 1) : Set ℕ)
        (fun j ↦ act.filter fun I ↦ I.level = j) := by
      intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro I h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart, Finset.sum_biUnion hdisj]
    -- For each `j ∈ Ico 2 (L + 1)`, at most one interval in `act` has level `j`.
    have hlev : ∀ j ∈ Finset.Ico 2 (L + 1),
        ∑ I ∈ act.filter (fun I ↦ I.level = j), vecNorm (c I) ^ 2 * I.len⁻¹ ≤
          8 * C_d ^ 2 * (2 : ℝ) ^ lam *
            ((∫ r in (1 - ((2 : ℝ) ^ j)⁻¹)..(1 - ((2 : ℝ) ^ (j + 1))⁻¹), G (θ / 2) r) +
             (∫ r in (1 - ((2 : ℝ) ^ j)⁻¹)..(1 - ((2 : ℝ) ^ (j + 1))⁻¹), G (1 - θ / 2) r)) := by
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hband_le : 1 - ((2 : ℝ) ^ j)⁻¹ ≤ 1 - ((2 : ℝ) ^ (j + 1))⁻¹ := by
        have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := by
          have : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ j)
          exact_mod_cast this
        have h2 : ((2 : ℝ) ^ (j + 1))⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ :=
          inv_anti₀ (by positivity) h1
        linarith
      rcases (act.filter fun I ↦ I.level = j).eq_empty_or_nonempty with hemp | ⟨I₀, hI₀⟩
      · rw [hemp, Finset.sum_empty]
        refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
        · exact intervalIntegral.integral_nonneg hband_le fun r hr ↦
            hG_nn _ r (by linarith [hr.2, show (0 : ℝ) < ((2 : ℝ) ^ (j + 1))⁻¹ by positivity])
        · exact intervalIntegral.integral_nonneg hband_le fun r hr ↦
            hG_nn _ r (by linarith [hr.2, show (0 : ℝ) < ((2 : ℝ) ^ (j + 1))⁻¹ by positivity])
      · have hsing : act.filter (fun I ↦ I.level = j) = {I₀} := by
          ext I; simp only [mem_singleton]
          refine ⟨fun hI ↦ ?_, fun h ↦ h ▸ hI₀⟩
          have hl1 : I.level = j := (mem_filter.mp hI).2
          have hl0 : I₀.level = j := (mem_filter.mp hI₀).2
          have hg1 : I.memGrid x := (mem_filter.mp (mem_filter.mp hI).1).2
          have hg0 : I₀.memGrid x := (mem_filter.mp (mem_filter.mp hI₀).1).2
          rcases I with ⟨l1, p1⟩; rcases I₀ with ⟨l0, p0⟩
          dsimp only at hl1 hl0
          subst hl1; subst hl0
          have hp : p1.val = p0.val := hg1.2.symm.trans hg0.2
          congr 1; exact Fin.ext hp
        rw [hsing, Finset.sum_singleton]
        have hI₀_act : I₀ ∈ act := (mem_filter.mp hI₀).1
        have hI₀_j : I₀.level = j := (mem_filter.mp hI₀).2
        have hI₀_F : I₀ ∈ F := (mem_filter.mp (mem_filter.mp hI₀_act).1).1
        have hI₀_grid : I₀.memGrid x := (mem_filter.mp hI₀_act).2
        -- Cell `x` is contained in `I₀`'s dyadic interval.
        have hθ_I_lo : (I₀.pos.val : ℝ) / (2 ^ I₀.level : ℝ) ≤ θ := by
          have hpow : (2 ^ I₀.level : ℝ) * (2 ^ (L - I₀.level) : ℝ) = (2 ^ L : ℝ) := by
            rw [← pow_add, Nat.add_sub_of_le hI₀_grid.1]
          have hdiv : I₀.pos.val * 2 ^ (L - I₀.level) ≤ x.val := by
            rw [← hI₀_grid.2]; exact Nat.div_mul_le_self x.val _
          have hdivR : (I₀.pos.val : ℝ) * (2 ^ (L - I₀.level) : ℝ) ≤ (x.val : ℝ) := by
            exact_mod_cast hdiv
          have h2pos : (0 : ℝ) < (2 ^ I₀.level : ℝ) := by positivity
          have hle : (I₀.pos.val : ℝ) / (2 ^ I₀.level : ℝ) ≤ (x.val : ℝ) / (2 ^ L : ℝ) := by
            rw [← hpow, div_le_div_iff₀ h2pos (by positivity)]; nlinarith
          exact hle.trans hθ_lo
        have hθ_I_hi : θ ≤ ((I₀.pos.val + 1 : ℕ) : ℝ) / (2 ^ I₀.level : ℝ) := by
          have hpow : (2 ^ I₀.level : ℝ) * (2 ^ (L - I₀.level) : ℝ) = (2 ^ L : ℝ) := by
            rw [← pow_add, Nat.add_sub_of_le hI₀_grid.1]
          have hdiv : x.val + 1 ≤ (I₀.pos.val + 1) * 2 ^ (L - I₀.level) := by
            rw [← hI₀_grid.2, Nat.add_mul, one_mul]
            exact Nat.succ_le_of_lt (Nat.lt_div_mul_add (by positivity) (a := x.val))
          have hdivR : ((x.val + 1 : ℕ) : ℝ) ≤
              ((I₀.pos.val + 1 : ℕ) : ℝ) * (2 ^ (L - I₀.level) : ℝ) := by
            exact_mod_cast hdiv
          have h2pos : (0 : ℝ) < (2 ^ I₀.level : ℝ) := by positivity
          have hle : ((x.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ) ≤
              ((I₀.pos.val + 1 : ℕ) : ℝ) / (2 ^ I₀.level : ℝ) := by
            rw [← hpow, div_le_div_iff₀ (by positivity) h2pos]; nlinarith
          exact hθ_hi.trans hle
        have hpack := high_level_packet_sq_le hp0 hp1 hCd_pos hCd F c hI₀_F
          (hI₀_j ▸ hj2) hθ_I_lo hθ_I_hi
        simpa only [hI₀_j, G, P', N, lam] using hpack
    -- Telescope radial bands `j ∈ Ico 2 (L + 1)` into `[3/4, 1 - 2^{-(L+1)}]`.
    have htele : ∀ u : ℝ,
        ∑ j ∈ Finset.Ico 2 (L + 1),
          ∫ r in (1 - ((2 : ℝ) ^ j)⁻¹)..(1 - ((2 : ℝ) ^ (j + 1))⁻¹), G u r ≤
        gLambdaSq P' lam (L + 1) u := fun u ↦ by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals_Ico
        (a := fun k : ℕ ↦ 1 - ((2 : ℝ) ^ k)⁻¹) (f := G u) (μ := volume) (m := 2) (n := L + 1)
        (by omega) fun k hk ↦ by
          have hk2 : 2 ≤ k := hk.1
          have hkL : k + 1 ≤ L + 1 := Nat.succ_le_of_lt hk.2
          have hlo : (1 / 2 : ℝ) ≤ 1 - ((2 : ℝ) ^ k)⁻¹ := by
            have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
              have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
              exact_mod_cast this
            have h2 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
              rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
            linarith
          have hhi : 1 - ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 - ((2 : ℝ) ^ (L + 1))⁻¹ := by
            have h1 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (L + 1) := by
              have : 2 ^ (k + 1) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right two_pos hkL
              exact_mod_cast this
            linarith [inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1)) h1]
          have hband : 1 - ((2 : ℝ) ^ k)⁻¹ ≤ 1 - ((2 : ℝ) ^ (k + 1))⁻¹ := by
            have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
              have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ k)
              exact_mod_cast this
            linarith [inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h1]
          exact ((hG_cont u).mono (Set.Icc_subset_Icc hlo hhi)).intervalIntegrable_of_Icc hband
      rw [hadj]
      have h34_hi : 1 - ((2 : ℝ) ^ 2)⁻¹ ≤ 1 - ((2 : ℝ) ^ (L + 1))⁻¹ := by
        have h1 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (L + 1) := by
          have : 2 ^ 2 ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right two_pos (by omega)
          exact_mod_cast this
        linarith [inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 2) h1]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (1 / 2 : ℝ)) (b := 1 - ((2 : ℝ) ^ 2)⁻¹) (c := 1 - ((2 : ℝ) ^ (L + 1))⁻¹)
        (((hG_cont u).mono (Set.Icc_subset_Icc le_rfl h34_hi)).intervalIntegrable_of_Icc
          (by norm_num))
        (((hG_cont u).mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc
          h34_hi)
      have hhead : 0 ≤ ∫ r in (1 / 2 : ℝ)..(1 - ((2 : ℝ) ^ 2)⁻¹), G u r :=
        intervalIntegral.integral_nonneg (by norm_num) fun r hr ↦ hG_nn u r (by linarith [hr.2])
      change ∫ r in (1 - ((2 : ℝ) ^ 2)⁻¹)..(1 - ((2 : ℝ) ^ (L + 1))⁻¹), G u r ≤
        ∫ r in (1 / 2 : ℝ)..(1 - ((2 : ℝ) ^ (L + 1))⁻¹), G u r
      linarith
    calc ∑ j ∈ Finset.Ico 2 (L + 1),
            ∑ I ∈ act.filter (fun I ↦ I.level = j), vecNorm (c I) ^ 2 * I.len⁻¹
        ≤ ∑ j ∈ Finset.Ico 2 (L + 1),
            8 * C_d ^ 2 * (2 : ℝ) ^ lam *
              ((∫ r in (1 - ((2 : ℝ) ^ j)⁻¹)..(1 - ((2 : ℝ) ^ (j + 1))⁻¹), G (θ / 2) r) +
               (∫ r in (1 - ((2 : ℝ) ^ j)⁻¹)..(1 - ((2 : ℝ) ^ (j + 1))⁻¹), G (1 - θ / 2) r)) :=
          Finset.sum_le_sum hlev
      _ = 8 * C_d ^ 2 * (2 : ℝ) ^ lam *
            ((∑ j ∈ Finset.Ico 2 (L + 1),
                ∫ r in (1 - ((2 : ℝ) ^ j)⁻¹)..(1 - ((2 : ℝ) ^ (j + 1))⁻¹), G (θ / 2) r) +
             (∑ j ∈ Finset.Ico 2 (L + 1),
                ∫ r in (1 - ((2 : ℝ) ^ j)⁻¹)..(1 - ((2 : ℝ) ^ (j + 1))⁻¹), G (1 - θ / 2) r)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 8 * C_d ^ 2 * (2 : ℝ) ^ lam *
            (gLambdaSq P' lam (L + 1) (θ / 2) + gLambdaSq P' lam (L + 1) (1 - θ / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add (htele (θ / 2)) (htele (1 - θ / 2))) (by positivity)

/-- **1D Hilbert-Valued Analytic Wavelet Analysis Inequality**: for `0 < p < 1` and
`N = waveletOrder p`, there exists `C > 0` independent of `M` and `L` such that the discrete
dyadic square function of any finite wavelet expansion is bounded by `C` times its `L^p(𝕋)` mean. -/
theorem exists_wavelet_analysis_1D {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M L : ℕ) (F : Finset DyadicInterval),
      (∀ I ∈ F, I.level ≤ L) →
      ∀ (c : DyadicInterval → Fin M → ℂ),
        ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicSq1D F c x) ^ (p / 2) ≤
          C * ∫ θ in (0 : ℝ)..1,
            vecNorm (∑ I ∈ F, waveletPoly (waveletOrder p) I (unitCircle θ) • c I) ^ p := by
  set N : ℕ := waveletOrder p
  obtain ⟨C_lo, hClo_pos, hClo⟩ := exists_low_level_bound hp0 hp1
  obtain ⟨C_d, hCd_pos, hCd⟩ := exists_waveletDual_decay N
  set lam : ℝ := (4 / p) * (2 - p) + 2
  set C_hi : ℝ := 2 * (8 * C_d ^ 2 * (2 : ℝ) ^ lam) ^ (p / 2) * (2 * 512 ^ 2 * 256 + 8 / p ^ 2)
  set C : ℝ := C_lo + C_hi
  have hC_pos : 0 < C := by
    have hChi_pos : 0 < C_hi := by dsimp only [C_hi]; positivity
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun M L F hFL c ↦ ?_⟩
  let F_lo : Finset DyadicInterval := F.filter fun I ↦ I.level < 2
  let F_hi : Finset DyadicInterval := F.filter fun I ↦ 2 ≤ I.level
  let P : ℂ → Fin M → ℂ := fun z ↦ ∑ I ∈ F, waveletPoly N I z • c I
  let P' : ℂ → Fin M → ℂ := fun z m ↦ deriv (fun w ↦ P w m) z
  have hP_diff : ∀ m : Fin M, Differentiable ℂ fun z ↦ P z m := fun m ↦ by
    have heq : (fun z ↦ P z m) = fun z ↦ ∑ I ∈ F, waveletPoly N I z * c I m := by
      ext z; simp [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact Differentiable.fun_sum fun I _ ↦ (differentiable_waveletPoly N I).mul_const (c I m)
  have hP'_diff : ∀ m : Fin M, Differentiable ℂ fun z ↦ P' z m := fun m ↦
    ((hP_diff m).contDiff.of_le le_top |>.deriv' (n := 1)).differentiable one_ne_zero
  -- Split `dyadicSq1D F c x = dyadicSq1D F_lo c x + dyadicSq1D F_hi c x`.
  have hsplit_sq : ∀ x : Fin (2 ^ L),
      (dyadicSq1D F c x) ^ (p / 2) ≤
        (dyadicSq1D F_lo c x) ^ (p / 2) + (dyadicSq1D F_hi c x) ^ (p / 2) := fun x ↦ by
    have heq : dyadicSq1D F c x = dyadicSq1D F_lo c x + dyadicSq1D F_hi c x := by
      rw [dyadicSq1D_def, dyadicSq1D_def, dyadicSq1D_def]
      have hdisj : Disjoint F_lo F_hi := by
        rw [Finset.disjoint_left]; intro I h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hunion : F = F_lo ∪ F_hi := by
        ext I; simp only [F_lo, F_hi, mem_union, mem_filter]
        exact ⟨fun h ↦ by
            by_cases h2 : I.level < 2
            · exact Or.inl ⟨h, h2⟩
            · exact Or.inr ⟨h, by omega⟩,
          fun h ↦ h.elim And.left And.left⟩
      conv_lhs => rw [hunion]
      exact Finset.sum_union hdisj
    rw [heq]
    exact Real.rpow_add_le_add_rpow (dyadicSq1D_nonneg F_lo c x) (dyadicSq1D_nonneg F_hi c x)
      (by positivity) (by linarith)
  -- Continuity of `gLambdaSq P' lam (L + 1)` on `ℝ`.
  have hgL_cont : Continuous (gLambdaSq P' lam (L + 1)) := by
    let b : ℝ := 1 - ((2 : ℝ) ^ (L + 1))⁻¹
    have hb_lo : (1 / 2 : ℝ) ≤ b := by
      dsimp only [b]
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
        have : 2 ^ 1 ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right two_pos (Nat.succ_pos L)
        exact_mod_cast this
      have h2 : ((2 : ℝ) ^ (L + 1))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      linarith
    let dS : ℝ → ℝ := fun r ↦ max (1 - r) ((2 : ℝ) ^ (L + 1))⁻¹
    have hdS_pos : ∀ r : ℝ, 0 < dS r := fun r ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
    let K : ℝ × ℝ → ℝ → ℝ := fun x φ ↦
      (1 + torusDist x.1 φ / dS x.2) ^ (-lam) * vecNorm (P' ((x.2 : ℂ) * unitCircle φ)) ^ 2
    have hK3 : Continuous fun q : (ℝ × ℝ) × ℝ ↦ K q.1 q.2 := by
      have hbase : Continuous fun q : (ℝ × ℝ) × ℝ ↦ 1 + torusDist q.1.1 q.2 / dS q.1.2 :=
        continuous_const.add
          ((continuous_torusDist.comp
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).div
            (((continuous_const.sub continuous_id).max continuous_const).comp
              (continuous_snd.comp continuous_fst)) fun q ↦ (hdS_pos q.1.2).ne')
      refine (hbase.rpow_const fun q ↦ Or.inl ?_).mul
        (((continuous_vecNorm fun m ↦ (hP'_diff m).continuous).pow 2).comp
          ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
            (continuous_unitCircle.comp continuous_snd)))
      linarith [div_nonneg (torusDist_nonneg q.1.1 q.2) (hdS_pos q.1.2).le]
    have hK_cont : Continuous fun x : ℝ × ℝ ↦ ∫ φ in (0 : ℝ)..1, K x φ := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      rw [continuous_iff_continuousAt]
      intro x₀
      have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        (isCompact_closedBall x₀ 1).prod isCompact_Icc
      obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hK3.continuousOn
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ B)
        (Filter.Eventually.of_forall fun x ↦
          (hK3.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ?_ (integrableOn_const (by simp))
        (Filter.Eventually.of_forall fun φ ↦
          (hK3.comp (continuous_id.prodMk continuous_const)).continuousAt)
      filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
      exact hB (x, φ) ⟨hx, Set.Ioc_subset_Icc_self hφ⟩
    have hrew : gLambdaSq P' lam (L + 1) = fun θ ↦
        ∫ r in (1 / 2 : ℝ)..b, ∫ φ in (0 : ℝ)..1, K (θ, r) φ := by
      ext θ
      change (∫ r in (1 / 2 : ℝ)..(1 - ((2 : ℝ) ^ (L + 1))⁻¹), ∫ φ in (0 : ℝ)..1,
        (1 + torusDist θ φ / (1 - r)) ^ (-lam) *
          vecNorm (P' ((r : ℂ) * unitCircle φ)) ^ 2) = _
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hb_lo] at hr
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      have hdS : dS r = 1 - r := max_eq_left (by dsimp only [b] at hr; linarith [hr.2])
      dsimp only [K]; rw [hdS]
    rw [hrew]
    exact continuous_intervalIntegral_of_continuous hb_lo hK_cont
  -- High-level bound by integrating `dyadicSq1D_hi_le_gLambdaSq` over each cell.
  have hhi_bound : ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicSq1D F_hi c x) ^ (p / 2) ≤
      C_hi * ∫ θ in (0 : ℝ)..1, vecNorm (P (unitCircle θ)) ^ p := by
    let g : ℝ → ℝ := fun u ↦ (gLambdaSq P' lam (L + 1) u) ^ (p / 2)
    have hg_cont : Continuous g := hgL_cont.rpow_const fun _ ↦ Or.inr (by positivity)
    set A_hi : ℝ := (8 * C_d ^ 2 * (2 : ℝ) ^ lam) ^ (p / 2)
    have hcell : ∀ x : Fin (2 ^ L),
        ((2 : ℝ) ^ L)⁻¹ * (dyadicSq1D F_hi c x) ^ (p / 2) ≤
          A_hi * ∫ θ in ((x.val : ℝ) / (2 ^ L : ℝ))..(((x.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)),
            (g (θ / 2) + g (1 - θ / 2)) := by
      intro x
      have hx_le : (x.val : ℝ) / (2 ^ L : ℝ) ≤ ((x.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ x.val) (by positivity)
      have hlen : ((x.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ) - (x.val : ℝ) / (2 ^ L : ℝ) =
          ((2 : ℝ) ^ L)⁻¹ := by
        push_cast; field_simp; ring
      have hpt : ∀ θ ∈ Set.Icc ((x.val : ℝ) / (2 ^ L : ℝ)) (((x.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)),
          (dyadicSq1D F_hi c x) ^ (p / 2) ≤ A_hi * (g (θ / 2) + g (1 - θ / 2)) := by
        intro θ hθ
        have h1 := dyadicSq1D_hi_le_gLambdaSq hp0 hp1 hCd_pos hCd F hFL c x hθ.1 hθ.2
        have hpow := Real.rpow_le_rpow (dyadicSq1D_nonneg F_hi c x) h1
          (by positivity : (0 : ℝ) ≤ p / 2)
        have hnn1 := gLambdaSq_nonneg P' lam (Nat.succ_pos L) (θ / 2)
        have hnn2 := gLambdaSq_nonneg P' lam (Nat.succ_pos L) (1 - θ / 2)
        rw [Real.mul_rpow (by positivity) (add_nonneg hnn1 hnn2)] at hpow
        have hsub := Real.rpow_add_le_add_rpow hnn1 hnn2 (by positivity : (0 : ℝ) ≤ p / 2)
          (by linarith : p / 2 ≤ 1)
        exact hpow.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
      have hcont_rhs : Continuous fun θ : ℝ ↦ A_hi * (g (θ / 2) + g (1 - θ / 2)) :=
        continuous_const.mul ((hg_cont.comp (continuous_id.div_const 2)).add
          (hg_cont.comp (continuous_const.sub (continuous_id.div_const 2))))
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hx_le
        (continuous_const.intervalIntegrable (μ := volume) _ _)
        (hcont_rhs.intervalIntegrable (μ := volume) _ _) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen,
        intervalIntegral.integral_const_mul] at hmono
      exact hmono
    have hsum_cells : ∑ x : Fin (2 ^ L),
          ∫ θ in ((x.val : ℝ) / (2 ^ L : ℝ))..(((x.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)),
            (g (θ / 2) + g (1 - θ / 2)) =
        ∫ θ in (0 : ℝ)..1, (g (θ / 2) + g (1 - θ / 2)) := by
      have hcont_sum : Continuous fun θ : ℝ ↦ g (θ / 2) + g (1 - θ / 2) :=
        (hg_cont.comp (continuous_id.div_const 2)).add
          (hg_cont.comp (continuous_const.sub (continuous_id.div_const 2)))
      have hfin : ∑ x : Fin (2 ^ L),
            ∫ θ in ((x.val : ℝ) / (2 ^ L : ℝ))..(((x.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)),
              (g (θ / 2) + g (1 - θ / 2)) =
          ∑ k ∈ range (2 ^ L),
            ∫ θ in ((k : ℝ) / (2 ^ L : ℝ))..(((k + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)),
              (g (θ / 2) + g (1 - θ / 2)) :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          ∫ θ in ((k : ℝ) / (2 ^ L : ℝ))..(((k + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)),
            (g (θ / 2) + g (1 - θ / 2))) (2 ^ L)
      rw [hfin]
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ (k : ℝ) / (2 ^ L : ℝ))
        (f := fun θ ↦ g (θ / 2) + g (1 - θ / 2)) (μ := volume) (n := 2 ^ L)
        fun _ _ ↦ hcont_sum.intervalIntegrable _ _
      rw [hadj]
      simp
    have hhalf_join : ∫ θ in (0 : ℝ)..1, (g (θ / 2) + g (1 - θ / 2)) =
        2 * ∫ u in (0 : ℝ)..1, g u := by
      rw [intervalIntegral.integral_add (f := fun θ ↦ g (θ / 2))
        (g := fun θ ↦ g (1 - θ / 2))
        ((hg_cont.comp (continuous_id.div_const 2)).intervalIntegrable 0 1)
        ((hg_cont.comp (continuous_const.sub (continuous_id.div_const 2))).intervalIntegrable 0 1)]
      have h1 : ∫ θ in (0 : ℝ)..1, g (θ / 2) = 2 * ∫ u in (0 : ℝ)..(1 / 2), g u := by
        have hsub := intervalIntegral.integral_comp_div (f := g) (a := (0 : ℝ)) (b := 1)
          (by norm_num : (2 : ℝ) ≠ 0)
        rw [hsub]; simp [smul_eq_mul]
      have h2 : ∫ θ in (0 : ℝ)..1, g (1 - θ / 2) = 2 * ∫ u in (1 / 2 : ℝ)..1, g u := by
        have hsub := intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1)
          (c := (-(1 / 2) : ℝ)) (d := 1) (by norm_num)
        have hrew : ∀ θ : ℝ, g (1 - θ / 2) = g (-(1 / 2) * θ + 1) := fun _ ↦ by ring_nf
        simp_rw [hrew]
        rw [hsub, intervalIntegral.integral_symm]
        have hcalc : (-(1 / 2 : ℝ))⁻¹ • -(∫ u in (-(1 / 2) * 1 + 1 : ℝ)..(-(1 / 2) * 0 + 1), g u) =
            2 * ∫ u in (1 / 2 : ℝ)..1, g u := by
          simp only [smul_eq_mul]; norm_num
        exact hcalc
      rw [h1, h2, ← mul_add,
        intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hg_cont.intervalIntegrable 0 (1 / 2)) (hg_cont.intervalIntegrable (1 / 2) 1)]
    have hgLP := integral_gLambdaSq_rpow_le hP_diff hp0 (by linarith : p < 2) (Nat.succ_pos L)
    calc ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicSq1D F_hi c x) ^ (p / 2)
        = ∑ x : Fin (2 ^ L), ((2 : ℝ) ^ L)⁻¹ * (dyadicSq1D F_hi c x) ^ (p / 2) := Finset.mul_sum ..
      _ ≤ ∑ x : Fin (2 ^ L),
            A_hi * ∫ θ in ((x.val : ℝ) / (2 ^ L : ℝ))..(((x.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)),
              (g (θ / 2) + g (1 - θ / 2)) := Finset.sum_le_sum fun x _ ↦ hcell x
      _ = A_hi * (2 * ∫ u in (0 : ℝ)..1, g u) := by
          rw [← Finset.mul_sum, hsum_cells, hhalf_join]
      _ ≤ A_hi * (2 * ((2 * 512 ^ 2 * 256 + 8 / p ^ 2) *
            ∫ φ in (0 : ℝ)..1, vecNorm (P (unitCircle φ)) ^ p)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgLP zero_le_two) (by positivity)
      _ = C_hi * ∫ θ in (0 : ℝ)..1, vecNorm (P (unitCircle θ)) ^ p := by
          dsimp only [C_hi, A_hi]; ring
  have hlo_bound := hClo M L F c
  have hsum_split :
      ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicSq1D F c x) ^ (p / 2) ≤
      ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicSq1D F_lo c x) ^ (p / 2) +
      ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicSq1D F_hi c x) ^ (p / 2) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hsplit_sq x) (by positivity)
  have hcomb : C_lo * (∫ θ in (0 : ℝ)..1, vecNorm (P (unitCircle θ)) ^ p) +
        C_hi * (∫ θ in (0 : ℝ)..1, vecNorm (P (unitCircle θ)) ^ p) =
      C * ∫ θ in (0 : ℝ)..1, vecNorm (P (unitCircle θ)) ^ p := by
    dsimp only [C]; ring
  linarith [hsum_split, hlo_bound, hhi_bound, hcomb]

end HardyAnalysis
